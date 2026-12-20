module

public import Swan.Indicator

/-!
The second Adams operation on characters. The two representations below act
on tensors in the positive and negative eigenspaces of interchange. The dual
of the composite of interchange and the tensor action is evaluated on bilinear
forms using `trace_pullFlip`.
-/

@[expose] public section

noncomputable section
namespace Swan

open scoped TensorProduct

variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]

def swapSq (V : Type*) [AddCommGroup V] [Module ℂ V] : Module.End ℂ (V ⊗[ℂ] V) :=
  (TensorProduct.comm ℂ V V).toLinearMap

@[simp] theorem swapSq_tmul (x y : V) : swapSq V (x ⊗ₜ[ℂ] y) = y ⊗ₜ[ℂ] x :=
  TensorProduct.comm_tmul ℂ V V x y

@[simp] theorem swapSq_swapSq (x : V ⊗[ℂ] V) : swapSq V (swapSq V x) = x := by
  exact (TensorProduct.comm ℂ V V).symm_apply_apply x

abbrev sqSpace (V : Type*) [AddCommGroup V] [Module ℂ V] (a : ℂ) :=
  Module.End.eigenspace (swapSq V) a

/-- Symmetric tensors. -/
abbrev SymSq (V : Type*) [AddCommGroup V] [Module ℂ V] := sqSpace V 1

/-- Alternating tensors. -/
abbrev AltSq (V : Type*) [AddCommGroup V] [Module ℂ V] := sqSpace V (-1)

variable (ρ : Representation ℂ G V)

theorem swapSq_tprod (g : G) (x : V ⊗[ℂ] V) :
    swapSq V (ρ.tprod ρ g x) = ρ.tprod ρ g (swapSq V x) := by
  have h : (swapSq V).comp (ρ.tprod ρ g) = (ρ.tprod ρ g).comp (swapSq V) := by
    ext v w
    change swapSq V (ρ.tprod ρ g (v ⊗ₜ[ℂ] w)) =
      ρ.tprod ρ g (swapSq V (v ⊗ₜ[ℂ] w))
    simp only [Representation.tprod_apply, TensorProduct.map_tmul, swapSq_tmul]
  exact LinearMap.congr_fun h x

theorem tprod_mem_sqSpace (a : ℂ) (g : G) (x : V ⊗[ℂ] V) (hx : x ∈ sqSpace V a) :
    ρ.tprod ρ g x ∈ sqSpace V a := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  rw [swapSq_tprod, hx, map_smul]

def squareRep (a : ℂ) : Representation ℂ G (sqSpace V a) where
  toFun g := (ρ.tprod ρ g).restrict (tprod_mem_sqSpace ρ a g)
  map_one' := by
    ext x
    change ρ.tprod ρ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change ρ.tprod ρ (g * h) x.val = ρ.tprod ρ g (ρ.tprod ρ h x.val)
    rw [map_mul]
    rfl

@[simp] theorem squareRep_apply (a : ℂ) (g : G) (x : sqSpace V a) :
    (squareRep ρ a g x).val = ρ.tprod ρ g x.val := rfl

abbrev symSq : Representation ℂ G (SymSq V) := squareRep ρ 1

abbrev altSq : Representation ℂ G (AltSq V) := squareRep ρ (-1)

/-- This is twice the projection onto the indicated summand. -/
private def doubleProjection (V : Type*) [AddCommGroup V] [Module ℂ V]
    (a : ℂ) (ha : a * a = 1) : V ⊗[ℂ] V →ₗ[ℂ] sqSpace V a :=
  (LinearMap.id + a • swapSq V).codRestrict (sqSpace V a) (by
    intro x
    rw [Module.End.mem_eigenspace_iff]
    change swapSq V (x + a • swapSq V x) = a • (x + a • swapSq V x)
    rw [map_add, map_smul, swapSq_swapSq, smul_add, smul_smul, ha, one_smul, add_comm])

variable [FiniteDimensional ℂ V]

/-- The transpose of the tensor endomorphism evaluates forms at the two
transformed arguments in reverse order. -/
theorem trace_tprod_swapSq (g : G) :
    LinearMap.trace ℂ _ ((ρ.tprod ρ g).comp (swapSq V)) = ρ.character (g * g) := by
  let e := TensorProduct.lift.equiv (RingHom.id ℂ) V V ℂ
  let A := (ρ.tprod ρ g).comp (swapSq V)
  have he : Module.Dual.transpose A = e.conj (pullFlip (ρ g)) := by
    ext l x y
    change l (ρ.tprod ρ g (swapSq V (x ⊗ₜ[ℂ] y))) =
      (e.conj (pullFlip (ρ g)) l) (x ⊗ₜ[ℂ] y)
    simp only [e, LinearEquiv.conj_apply_apply, TensorProduct.lift.equiv_apply,
      pullFlip_apply, TensorProduct.lift.equiv_symm_apply, swapSq_tmul,
      Representation.tprod_apply, TensorProduct.map_tmul]
  change LinearMap.trace ℂ _ A = _
  rw [← LinearMap.trace_transpose', he, LinearMap.trace_conj', trace_pullFlip]
  rw [Representation.character, map_mul ρ]

/-- The doubled projection factors through the eigenspace. Computing its
trace in either order gives both character identities at once. -/
theorem two_mul_char_squareRep (a : ℂ) (ha : a * a = 1) (g : G) :
    2 * (squareRep ρ a).character g =
      ρ.character g * ρ.character g + a * ρ.character (g * g) := by
  let P := doubleProjection V a ha
  let B := (sqSpace V a).subtype.comp (squareRep ρ a g)
  have hBP : B.comp P = ρ.tprod ρ g + a • ((ρ.tprod ρ g).comp (swapSq V)) := by
    apply LinearMap.ext
    intro x
    change ρ.tprod ρ g (x + a • swapSq V x) =
      ρ.tprod ρ g x + a • ρ.tprod ρ g (swapSq V x)
    rw [map_add, map_smul]
  have hPB : P.comp B = (2 : ℂ) • squareRep ρ a g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    let y := squareRep ρ a g x
    change y.val + a • swapSq V y.val = (2 : ℂ) • y.val
    rw [Module.End.mem_eigenspace_iff.mp y.property, smul_smul, ha, one_smul, two_smul]
  let _ : Module.Free ℂ (sqSpace V a) := Module.Free.of_divisionRing ℂ (sqSpace V a)
  have ht := LinearMap.trace_comp_comm' P B
  rw [hBP, hPB, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      trace_tprod_swapSq] at ht
  have hh : LinearMap.trace ℂ _ (ρ.tprod ρ g) = ρ.character g * ρ.character g :=
    congrFun (Representation.char_tensor ρ ρ) g
  rw [hh] at ht
  exact ht.symm

theorem char_symSq_sub_altSq (g : G) :
    (symSq ρ).character g - (altSq ρ).character g = ρ.character (g * g) := by
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [mul_sub, two_mul_char_squareRep ρ 1 (by simp),
    two_mul_char_squareRep ρ (-1) (by simp)]
  ring

theorem char_symSq_add_altSq (g : G) :
    (symSq ρ).character g + (altSq ρ).character g = ρ.character g * ρ.character g := by
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [mul_add, two_mul_char_squareRep ρ 1 (by simp),
    two_mul_char_squareRep ρ (-1) (by simp)]
  ring

theorem finrank_symSq (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Module.finrank ℂ (SymSq V) = Module.finrank ℂ (AltSq V) + Module.finrank ℂ V := by
  have h := char_symSq_sub_altSq (Representation.trivial ℂ Unit V) 1
  rw [one_mul, Representation.char_one, Representation.char_one,
      Representation.char_one, sub_eq_iff_eq_add, add_comm] at h
  exact_mod_cast h

end Swan
