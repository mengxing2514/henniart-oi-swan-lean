module

public import Swan.Main
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.FieldTheory.Galois.Basic

/-!
# The Swan comparison for local fields

The automorphisms of a finite extension of nonarchimedean local fields
preserve its ring of integers and act faithfully on it. The residue
characteristic is specified on the base field alone.
-/

@[expose] public section

noncomputable section
namespace Swan.LocalField

open ValuativeRel IsLocalRing
open scoped Topology

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]

/-- Some power of x belongs to the inverse image of the open unit ball. -/
theorem map_lt_one (f : F →+* E) (hf : Continuous f) {x : F}
    (hx : valuation F x < 1) : valuation E (f x) < 1 := by
  have h0 : {y : E | valuation E y < 1} ∈ 𝓝 (f 0) := by
    rw [map_zero, IsValuativeTopology.mem_nhds_zero_iff]
    exact ⟨1, Set.Subset.rfl⟩
  obtain ⟨γ, hγ⟩ := (IsValuativeTopology.mem_nhds_zero_iff _).mp
    (hf.continuousAt.preimage_mem_nhds h0)
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hx γ
  have hlt : valuation E (f (x ^ n)) < 1 :=
    hγ (show valuation F (x ^ n) < γ by rwa [map_pow])
  rw [map_pow, map_pow] at hlt
  exact lt_of_not_ge fun h => hlt.not_ge (one_le_pow₀ h)

private theorem residueChar_iff (K : Type*) [Field K] [ValuativeRel K] :
    CharP 𝓀[K] 2 ↔ valuation K (2 : K) < 1 := by
  rw [CharP.charP_iff_prime_eq_zero Nat.prime_two, ← map_natCast (residue 𝒪[K]),
    residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  rw [show (((2 : ℕ) : 𝒪[K]) : K) = ((2 : ℕ) : K) from map_natCast 𝒪[K].subtype 2]
  simp

variable [Algebra F E] [ContinuousSMul F E]

/-- The hypothesis on the residue field passes from the base to the extension. -/
theorem residueChar_two (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ContinuousSMul F E]
    [CharP 𝓀[F] 2] : CharP 𝓀[E] 2 := by
  apply (residueChar_iff E).mpr
  simpa only [map_ofNat] using map_lt_one (algebraMap F E) (continuous_algebraMap _ _)
    ((residueChar_iff F).mp inferInstance)

variable [FiniteDimensional F E]

theorem continuous_aut (g : Gal(E/F)) : Continuous g := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  let := isUniformAddGroup_of_addCommGroup (G := F)
  let : (Valued.v (R := F)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := F).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  open scoped Valued in
    exact g.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional

/-- If the image were outside the ring of integers, its inverse would
belong to the open unit ball, as would the inverse of x. -/
theorem aut_mem_integer (g : Gal(E/F)) {x : E} (hx : x ∈ 𝒪[E]) : g x ∈ 𝒪[E] := by
  rw [Valuation.mem_integer_iff] at hx ⊢
  by_contra! h
  have hn : 0 < valuation E x := by
    apply lt_of_le_of_ne zero_le
    intro he
    have hz : x = 0 := (map_eq_zero _).mp he.symm
    simp [hz] at h
  have hi := map_lt_one g.symm.toRingEquiv.toRingHom (continuous_aut g.symm)
    (x := (g x)⁻¹) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
  change valuation E (g.symm ((g x)⁻¹)) < 1 at hi
  rw [map_inv₀, AlgEquiv.symm_apply_apply, map_inv₀] at hi
  exact hi.not_ge ((one_le_inv₀ hn).mpr hx)

/-- The restriction of the field action to the ring of integers. -/
scoped instance integerAction : MulSemiringAction Gal(E/F) 𝒪[E] where
  smul g x := ⟨g x, aut_mem_integer g x.property⟩
  one_smul x := Subtype.ext (one_smul Gal(E/F) (x : E))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : E))
  smul_zero g := Subtype.ext (map_zero g)
  smul_add g x y := Subtype.ext (map_add g (x : E) (y : E))
  smul_one g := Subtype.ext (map_one g)
  smul_mul g x y := Subtype.ext (map_mul g (x : E) (y : E))

@[simp] theorem coe_smul (g : Gal(E/F)) (x : 𝒪[E]) :
    ((g • x : 𝒪[E]) : E) = g x := rfl

scoped instance integerFaithful : FaithfulSMul Gal(E/F) 𝒪[E] where
  eq_of_smul_eq_smul := by
    intro g h e
    have he (x : E) (hx : x ∈ 𝒪[E]) : g x = h x :=
      congrArg Subtype.val (e ⟨x, hx⟩)
    apply AlgEquiv.ext
    intro x
    by_cases hx : valuation E x ≤ 1
    · exact he x hx
    have hi : x⁻¹ ∈ 𝒪[E] := by
      rw [Valuation.mem_integer_iff, map_inv₀]
      exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge hx)).le
    simpa only [map_inv₀, inv_inj] using he _ hi

variable [CharP 𝓀[F] 2] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The Swan exponent for an extension of local fields. -/
abbrev exponent (ρ : Representation ℂ Gal(E/F) V) : ℝ :=
  let := residueChar_two F E
  swanExponent 𝒪[E] ρ

variable [FiniteDimensional ℂ V]

/-- Henniart and Oi, Conjecture 3.1. The result applies to all finite Galois
extensions and even to the automorphism group of any finite extension. -/
theorem henniart_oi (ρ : Representation ℂ Gal(E/F) V) :
    exponent (symSq ρ) - exponent (altSq ρ) ≤ exponent ρ := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  let := isUniformAddGroup_of_addCommGroup (G := E)
  let := residueChar_two F E
  exact Swan.henniart_oi 𝒪[E] ρ

end Swan.LocalField
