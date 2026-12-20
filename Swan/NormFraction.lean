module

public import Swan.NormSquare
public import Swan.NormIndex
public import Swan.FixedDVR
public import Swan.FixedFractions

/-!
# Quadratic norm cosets in the fraction field

The valuation of a norm is twice the valuation of its argument. Consequently
a unit that is a norm of a fraction is already a norm of an integral unit.
If the norm of a uniformizer is a uniformizer downstairs, every fixed
fraction represents the same coset as a fixed unit.
-/

@[expose] public section

noncomputable section
namespace Swan.NormFraction

open Swan.DVR Swan.Fractions Swan.NormSquare Swan.NormIndex IsLocalRing

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]
    {τ : G} {π d : R} {s : ℕ}

/-- The action on nonzero fractions induced by the chosen group element. -/
abbrev aut (τ : G) (R : Type*) [CommRing R] [MulSemiringAction G R] :
    MulAut (FractionRing R)ˣ := action R (MulSemiringAction.toRingAut G R τ)

theorem M_embed (τ : G) (x : Rˣ) :
    M (aut τ R) 0 (embed R x) = embed R (norm τ x) := by
  rw [M_apply, pow_zero, pow_one]
  unfold aut
  rw [action_embed, ← map_mul]
  rfl

theorem fixed_one (hτ : τ * τ = 1) (x : (FractionRing R)ˣ) :
    x ∈ fixed (aut τ R) 1 := by
  rw [mem_fixed, pow_one, sq]
  unfold aut
  rw [← map_mul, ← map_mul, hτ, map_one, map_one, MulAut.one_apply]

theorem embed_mem_fixed_iff (τ : G) (x : Rˣ) :
    embed R x ∈ fixed (aut τ R) 0 ↔ x ∈ fixedUnits τ := by
  rw [mem_fixed_zero]
  unfold aut
  rw [action_embed, (embed_injective R).eq_iff, Units.ext_iff]
  rfl

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- A fraction with unit norm has valuation zero. -/
theorem mem_iff (hπ : Irreducible π) (hτ : τ * τ = 1) (x : Rˣ) :
    embed R x ∈ rel (aut τ R) 0 ↔ x ∈ (norm τ).range := by
  constructor
  · rintro ⟨y, _, he⟩
    obtain ⟨z, u, rfl⟩ := exists_decomp hπ y
    obtain ⟨v, hv⟩ := action_uniformizer hπ (MulSemiringAction.toRingAut G R τ)
    have hval : uniformizer hπ ^ (z + z) * embed R (v ^ z * norm τ u) =
        uniformizer hπ ^ (0 : ℤ) * embed R x := by
      rw [zpow_add, map_mul, map_zpow, zpow_zero, one_mul, ← he, map_mul, map_zpow, M_embed,
        M_apply, pow_zero, pow_one]
      unfold aut
      rw [hv, mul_zpow, mul_zpow]
      simp only [mul_assoc]
    have hz : z = 0 := by
      have := decomp_unique hπ hval
      omega
    rw [hz, zpow_zero, one_mul, M_embed] at he
    exact ⟨u, embed_injective R he⟩
  · rintro ⟨u, rfl⟩
    exact ⟨embed R u, fixed_one hτ _, M_embed τ u⟩

omit [IsDiscreteValuationRing R] in
/-- The downstairs uniformizer maps to the norm of the upstairs one. -/
theorem incl_uniformizer (hπ : Irreducible π) (hτ : τ * τ = 1)
    (hn : Irreducible (fixedNorm hτ π)) :
    incl τ R (uniformizer hn) = M (aut τ R) 0 (uniformizer hπ) := by
  apply Units.ext
  rw [coe_incl, coe_uniformizer, inclRing_algebraMap, coe_fixedNorm, quadNorm, map_mul,
    M_apply, pow_zero, pow_one, Units.val_mul, coe_uniformizer]
  unfold aut
  rw [coe_action, coe_uniformizer, extend_algebraMap]
  rfl

variable [Finite G]

/-- Every fixed fraction is a fixed unit up to a relative norm. -/
theorem exists_rep (hπ : Irreducible π) (hτ : τ * τ = 1)
    (hn : Irreducible (fixedNorm hτ π)) {x : (FractionRing R)ˣ}
    (hx : x ∈ fixed (aut τ R) 0) :
    ∃ u ∈ fixedUnits τ, x / embed R u ∈ rel (aut τ R) 0 := by
  obtain ⟨y, rfl⟩ := (mem_range_incl_iff hτ x).mpr ((mem_fixed_zero _).mp hx)
  obtain ⟨k, u, rfl⟩ := exists_decomp hn y
  refine ⟨Units.map (fixedRing τ R).subtype.toMonoidHom u, ?_, ?_⟩
  · rw [mem_fixedUnits]
    exact fixedRing_smul (u : fixedRing τ R)
  · rw [map_mul, map_zpow, incl_embed, incl_uniformizer hπ hτ hn, mul_div_cancel_right]
    exact ⟨uniformizer hπ ^ k, fixed_one hτ _, map_zpow _ _ _⟩

/-- Lifting the two-coset property only needs a uniformizer downstairs
which is the norm of one upstairs. -/
theorem two_of_units (hπ : Irreducible π) (hτ : τ * τ = 1)
    (hn : Irreducible (fixedNorm hτ π))
    (hu : ∀ x ∈ fixedUnits τ, x ∉ (norm (R := R) τ).range →
      ∀ y ∈ fixedUnits τ, y ∉ (norm τ).range → x / y ∈ (norm τ).range) :
    Two (aut τ R) 0 := by
  intro x hx hnx y hy hny
  obtain ⟨u, hu', hxu⟩ := exists_rep hπ hτ hn hx
  obtain ⟨v, hv', hyv⟩ := exists_rep hπ hτ hn hy
  let H := rel (aut τ R) 0
  have hnu : u ∉ (norm τ).range := by
    intro h
    exact hnx (by simpa only [div_mul_cancel] using H.mul_mem hxu ((mem_iff hπ hτ u).mpr h))
  have hnv : v ∉ (norm τ).range := by
    intro h
    exact hny (by simpa only [div_mul_cancel] using H.mul_mem hyv ((mem_iff hπ hτ v).mpr h))
  have hdiv := (mem_iff hπ hτ (u / v)).mpr (hu u hu' hnu v hv' hnv)
  rw [map_div] at hdiv
  have hxy := H.div_mem hxu hyv
  rw [div_div_div_comm] at hxy
  simpa only [div_mul_cancel] using H.mul_mem hxy hdiv

variable [FaithfulSMul G R] [CharP (ResidueField R) 2] [Finite (ResidueField R)]

theorem two (q : QuadParameter π τ s d) (hπ : Irreducible π)
    (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (hu : ∀ x ∈ fixedUnits τ, x ∉ (norm (R := R) τ).range →
      ∀ y ∈ fixedUnits τ, y ∉ (norm τ).range → x / y ∈ (norm τ).range) :
    Two (aut τ R) 0 :=
  two_of_units hπ q.invol (fixedNorm_irreducible hπ hr hG (q.ne_one hπ) q.invol) hu

variable [HenselianRing R (maximalIdeal R)]

/-- The fraction field norm quotient has order two. -/
theorem index (q : QuadParameter π τ s d) (hπ : Irreducible π)
    (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    (rel (aut τ R) 0).relIndex (fixed (aut τ R) 0) = 2 := by
  have htwo := two q hπ hr hG (NormIndex.two q hπ hr hG)
  obtain ⟨u, hu, hnu⟩ := NormIndex.bad q hπ hr hG
  have hf := (embed_mem_fixed_iff τ u).mpr hu.1
  have hn := mt (mem_iff hπ q.invol u).mp hnu
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    ⟨(embed R u)⁻¹, (fixed (aut τ R) 0).inv_mem hf,
     fun h => hn ((rel (aut τ R) 0).inv_mem_iff.mp h), ?_⟩
  intro y hy
  by_cases h : y ∈ rel (aut τ R) 0
  · exact Or.inr h
  · exact Or.inl (by simpa only [div_eq_mul_inv] using htwo y hy h _ hf hn)

end Swan.NormFraction
