module

public import Swan.Depth
public import Swan.FixedDVR
public import Swan.QuotientAction

/-!
The normalized valuation of a fixed element is halved on the fixed ring.
The wild depth of a nonidentity coset therefore equals the average of the
wild depths of its two representatives.
-/

@[expose] public section

noncomputable section

namespace Swan.DVR

open IsLocalRing

variable {G R : Type*} [Group G] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [MulSemiringAction G R] [CharP (ResidueField R) 2] [Finite (ResidueField R)]
  [FaithfulSMul G R] [Finite G] {π : R} {τ : G}

/-- The wild groups containing g form the initial interval of length v(gπ − π) − 1. -/
theorem wildDepth_add_one (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) {g : G} (hg : g ≠ 1) :
    (filtration hπ hr hG).wildDepth g + 1 = multiplicity π (g • π - π) := by
  classical
  let F := filtration hπ hr hG
  let m := multiplicity π (g • π - π)
  have hf : FiniteMultiplicity π (g • π - π) :=
    hπ.prime.finiteMultiplicity_iff_ne_zero.mpr
      (sub_ne_zero.mpr (mt (fixes_iff_one hπ hr hG g).mp hg))
  have hm : 2 ≤ m := hf.pow_dvd_iff_le_multiplicity.mp (wild hπ hr hG g)
  have he : ((Finset.range F.len).filter fun i => g ∈ F.grp i) = Finset.range (m - 1) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    have hi : g ∈ F.grp i ↔ i + 2 ≤ m :=
      (mem_grp hπ hr hG i g).trans hf.pow_dvd_iff_le_multiplicity
    constructor
    · rintro ⟨_, h⟩
      have := hi.mp h
      omega
    · intro h
      have hi' := hi.mpr (by omega)
      refine ⟨?_, hi'⟩
      by_contra! hn
      rw [F.last i hn] at hi'
      exact hg (Subgroup.mem_bot.mp hi')
  change ((Finset.range F.len).filter fun i => g ∈ F.grp i).card + 1 = m
  rw [he, Finset.card_range]
  omega

/-- An extra factor of π in a fixed element forces an extra factor of its norm. -/
theorem fixedNorm_multiplicity (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (hτ : τ * τ = 1) (hne : τ ≠ 1) (x : fixedRing τ R) :
    multiplicity π (x : R) = 2 * multiplicity (fixedNorm hτ π) x := by
  by_cases hx : x = 0
  · rw [hx, Subring.coe_zero, multiplicity_zero_right, multiplicity_zero_right, Nat.mul_zero]
  let m := multiplicity (fixedNorm hτ π) x
  have hm : fixedNorm hτ π ^ m ∣ x := pow_multiplicity_dvd _ _
  have hf : FiniteMultiplicity (fixedNorm hτ π) x :=
    (fixedNorm_irreducible hπ hr hG hne hτ).prime.finiteMultiplicity_iff_ne_zero.mpr hx
  refine multiplicity_eq_of_dvd_of_not_dvd ((fixedNorm_pow_dvd_iff hπ hr hτ m x).mp hm) ?_
  intro h
  obtain ⟨y, hy⟩ := hm
  have hn : quadNorm τ π ^ m ∣ π ^ (2 * m) :=
    (quadNorm_pow_dvd_iff hπ hr τ m _).mpr (dvd_refl _)
  change π ^ (2 * m + 1) ∣ (x : R) at h
  rw [pow_succ] at h
  have hd := (mul_dvd_mul hn (dvd_refl π)).trans h
  rw [hy, Subring.coe_mul, Subring.coe_pow, coe_fixedNorm] at hd
  have hd' := (mul_dvd_mul_iff_left (pow_ne_zero m (quadNorm_ne_zero τ hπ.ne_zero))).mp hd
  have hy' : fixedNorm hτ π ∣ y :=
    (fixedRing_dvd_iff _ _).mpr (fixed_dvd_quadNorm hπ hr hG hne y.property hd')
  apply hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self m)
  rw [pow_succ, hy]
  exact mul_dvd_mul (dvd_refl _) hy'

variable [(Subgroup.zpowers τ).Normal]
  [FaithfulSMul (G ⧸ Subgroup.zpowers τ) (fixedRing τ R)]

/-- The depth of a nontrivial coset is the mean of the two original depths. -/
theorem wildDepth_quotient_pair (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (hτ : τ * τ = 1) (hne : τ ≠ 1)
    (g : G) (hg : (g : G ⧸ Subgroup.zpowers τ) ≠ 1) :
    (filtration hπ hr hG).wildDepth g + (filtration hπ hr hG).wildDepth (g * τ) =
      2 * (filtration (fixedNorm_irreducible hπ hr hG hne hτ) (quotient_trivialResidue τ hr)
        (quotient_pgroup τ hG)).wildDepth (g : G ⧸ Subgroup.zpowers τ) := by
  have hout : ¬ (g = 1 ∨ g = τ) := by
    rw [ne_eq, QuotientGroup.eq_one_iff, mem_zpowers_iff hτ] at hg
    exact hg
  have hg1 : g ≠ 1 := fun h => hout (Or.inl h)
  have hgτ : g * τ ≠ 1 := fun h => hout (Or.inr (mul_right_cancel (h.trans hτ.symm)))
  have he := fixedNorm_multiplicity hπ hr hG hτ hne
    ((g : G ⧸ Subgroup.zpowers τ) • fixedNorm hτ π - fixedNorm hτ π)
  change multiplicity π (g • quadNorm τ π - quadNorm τ π) = _ at he
  rw [quadNorm_displacement_multiplicity hπ hr hG hτ hne hg1 hgτ,
    ← wildDepth_add_one hπ hr hG hg1, ← wildDepth_add_one hπ hr hG hgτ,
    ← wildDepth_add_one (fixedNorm_irreducible hπ hr hG hne hτ) (quotient_trivialResidue τ hr)
      (quotient_pgroup τ hG) hg] at he
  omega

end Swan.DVR
