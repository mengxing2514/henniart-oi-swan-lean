module

public import Swan.Schur

/-!
Invariant bilinear forms on a complex representation.  We use the transpose
on all forms and its restriction to invariants, so the same endomorphism
appears in the trace computation of the Frobenius–Schur indicator.
-/

@[expose] public section

noncomputable section
namespace Swan

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

def invForms (ρ : Representation ℂ G V) (K : Subgroup G) :
    Submodule ℂ (V →ₗ[ℂ] V →ₗ[ℂ] ℂ) where
  carrier := {B | InvForm ρ K B}
  zero_mem' := by intro g hg x y; rfl
  add_mem' := by
    intro B C hB hC g hg x y
    change B (ρ g x) (ρ g y) + C (ρ g x) (ρ g y) = B x y + C x y
    rw [hB g hg, hC g hg]
  smul_mem' := by
    intro c B hB g hg x y
    change c • B (ρ g x) (ρ g y) = c • B x y
    rw [hB g hg]

def formFlip (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module.End ℂ (V →ₗ[ℂ] V →ₗ[ℂ] ℂ) :=
  LinearMap.lflip.toLinearMap

variable {ρ : Representation ℂ G V} {K : Subgroup G} {B C : V →ₗ[ℂ] V →ₗ[ℂ] ℂ}

@[simp] theorem mem_invForms : B ∈ invForms ρ K ↔ InvForm ρ K B := Iff.rfl

@[simp] theorem formFlip_apply (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) :
    formFlip V B = B.flip := rfl

theorem InvForm.flip (hB : InvForm ρ K B) : InvForm ρ K B.flip :=
  fun g hg x y => hB g hg y x

def invFlip (ρ : Representation ℂ G V) (K : Subgroup G) :
    Module.End ℂ (invForms ρ K) :=
  (formFlip V).restrict (by
    intro B hB
    exact (mem_invForms.mp hB).flip)

@[simp] theorem invFlip_apply (B : invForms ρ K) :
    (invFlip ρ K B).val = B.val.flip := rfl

theorem HasSign.mono {a : ℝ} (ha : HasSign ρ K a) {N : Subgroup G} (hle : N ≤ K) :
    HasSign ρ N a := by
  obtain ⟨B, hB, hInv, hflip⟩ := ha
  exact ⟨B, hB, fun g hg => hInv g (hle hg), hflip⟩

theorem sign_eq_one_or_neg_one {a : ℝ} (hB : HasSign ρ K a) : a = 1 ∨ a = -1 := by
  obtain ⟨B, hB, _, h⟩ := hB
  have hxy : ∃ x y, B x y ≠ 0 := by
    by_contra! he
    exact hB (by ext x y; exact he x y)
  obtain ⟨x, y, hxy⟩ := hxy
  have hm : (a : ℂ) * a = 1 := by
    apply mul_right_cancel₀ hxy
    rw [mul_assoc, ← h x y, ← h y x, one_mul]
  have ha : a * a = 1 := by exact_mod_cast hm
  exact mul_self_eq_one_iff.mp ha

theorem InvForm.shift (hB : InvForm ρ K B) {g : G} (hg : g ∈ K) (x y : V) :
    B (ρ g x) y = B x (ρ g⁻¹ y) := by
  simpa only [ρ.self_inv_apply] using hB g hg x (ρ g⁻¹ y)

/-- The radical of a nonzero invariant form on an irreducible module is zero. -/
theorem InvForm.injective (hB : InvForm ρ K B) (hf : Firm ρ K) (hne : B ≠ 0) :
    Function.Injective B := by
  apply LinearMap.ker_eq_bot.mp
  apply (hf B.ker ?_).resolve_right (fun h => hne (LinearMap.ker_eq_top.mp h))
  intro g hg x hx
  rw [LinearMap.mem_ker] at hx ⊢
  ext y
  rw [hB.shift hg, hx]
  rfl

variable [FiniteDimensional ℂ V]

/-- Comparing two forms via the first identifies the second with an
endomorphism commuting with the restricted representation. -/
theorem InvForm.exists_smul (hB : InvForm ρ K B) (hf : Firm ρ K)
    (hne : B ≠ 0) (hC : InvForm ρ K C) : ∃ c : ℂ, C = c • B := by
  have hi := hB.injective hf hne
  let e : V ≃ₗ[ℂ] Module.Dual ℂ V :=
    LinearEquiv.ofInjectiveOfFinrankEq B hi Subspace.dual_finrank_eq.symm
  let T : Module.End ℂ V := e.symm.toLinearMap.comp C
  have hT (x : V) : B (T x) = C x := e.apply_symm_apply (C x)
  have hc : Co ρ K T := by
    intro g hg
    ext x
    apply hi
    ext y
    change B (ρ g (T x)) y = B (T (ρ g x)) y
    rw [hB.shift hg, hT, hT, hC.shift hg]
  obtain ⟨c, hc⟩ := scalar_of_firm hf hc
  refine ⟨c, ?_⟩
  ext x
  rw [← hT, hc]
  simp

theorem finrank_invForms_of_ne_zero (hf : Firm ρ K) (hB : InvForm ρ K B)
    (hne : B ≠ 0) : Module.finrank ℂ (invForms ρ K) = 1 := by
  let b : invForms ρ K := ⟨B, hB⟩
  have hb : b ≠ 0 := fun he => hne (congrArg Subtype.val he)
  apply (finrank_eq_one_iff_of_ne_zero' b hb).mpr
  intro c
  obtain ⟨z, hz⟩ := hB.exists_smul hf hne (mem_invForms.mp c.property)
  exact ⟨z, Subtype.ext hz.symm⟩

theorem hasSign_of_invForm (hf : Firm ρ K) (hB : InvForm ρ K B) (hne : B ≠ 0) :
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ HasSign ρ K a := by
  obtain ⟨z, hz⟩ := hB.exists_smul hf hne hB.flip
  have hm : z * z = 1 := by
    apply smul_left_injective ℂ hne
    have hflip : formFlip V B = z • B := hz
    change (z * z) • B = (1 : ℂ) • B
    rw [mul_smul, ← hflip, ← map_smul, ← hflip, one_smul]
    exact B.flip_flip
  obtain ⟨a, ha, hza⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ z = (a : ℂ) := by
    rcases mul_self_eq_one_iff.mp hm with h | h
    · exact ⟨1, Or.inl rfl, by simpa only [Complex.ofReal_one]⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [Complex.ofReal_neg, Complex.ofReal_one]⟩
  refine ⟨a, ha, B, hne, hB, ?_⟩
  intro x y
  change B.flip x y = (a : ℂ) * B x y
  rw [hz, hza]
  rfl

theorem trace_invFlip_of_hasSign (hf : Firm ρ K) {a : ℝ} (ha : HasSign ρ K a) :
    LinearMap.trace ℂ _ (invFlip ρ K) = (a : ℂ) := by
  obtain ⟨B, hne, hB, hflip⟩ := ha
  have hs : invFlip ρ K = (a : ℂ) • (1 : Module.End ℂ (invForms ρ K)) := by
    apply LinearMap.ext
    intro c
    obtain ⟨z, hz⟩ := hB.exists_smul hf hne (mem_invForms.mp c.property)
    apply Subtype.ext
    change c.val.flip = (a : ℂ) • c.val
    change formFlip V c.val = (a : ℂ) • c.val
    have hb : formFlip V B = (a : ℂ) • B := by ext x y; exact hflip x y
    rw [hz, map_smul, hb, smul_comm]
  rw [hs, map_smul]
  let _ : Module.Free ℂ (invForms ρ K) := Module.Free.of_divisionRing ℂ (invForms ρ K)
  have ht := LinearMap.trace_one ℂ (invForms ρ K)
  rw [finrank_invForms_of_ne_zero hf hB hne, Nat.cast_one] at ht
  exact (congrArg (fun t : ℂ => (a : ℂ) * t) ht).trans (mul_one _)

theorem trace_invFlip_cases (hf : Firm ρ K) :
    LinearMap.trace ℂ _ (invFlip ρ K) = 0 ∨
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ HasSign ρ K a ∧
        LinearMap.trace ℂ _ (invFlip ρ K) = (a : ℂ) := by
  by_cases h : ∃ B, B ≠ 0 ∧ InvForm ρ K B
  · obtain ⟨B, hne, hB⟩ := h
    obtain ⟨a, ha, hs⟩ := hasSign_of_invForm hf hB hne
    exact .inr ⟨a, ha, hs, trace_invFlip_of_hasSign hf hs⟩
  · have hz : invFlip ρ K = 0 := by
      apply LinearMap.ext
      intro b
      have hb : b = 0 := by
        apply Subtype.ext
        by_contra hne
        exact h ⟨b.val, hne, b.property⟩
      rw [hb, map_zero]
      rfl
    exact Or.inl (by rw [hz, map_zero])

theorem sign_unique (hf : Firm ρ K) {a b : ℝ} (ha : HasSign ρ K a) (hb : HasSign ρ K b) :
    a = b :=
  Complex.ofReal_injective
    ((trace_invFlip_of_hasSign hf ha).symm.trans (trace_invFlip_of_hasSign hf hb))

end Swan
