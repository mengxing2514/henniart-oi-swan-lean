module

public import Swan.TowerGlue
public import Swan.FixedFractions
public import Swan.FixedDVR
public import Swan.NormIndex

/-!
The multiplicative group of the fixed fraction field embeds as the penultimate
stage. Its principal units of level l are exactly the units of level 2l in
the image, including the integral unit group at level zero.
-/

@[expose] public section

noncomputable section
namespace Swan.Tower

open Swan.DVR

variable {G R : Type*} [Group G] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [MulSemiringAction G R] {π : R} {τ : G} [(Subgroup.zpowers τ).Normal]

theorem quadratic_extension (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hτ : τ * τ = 1) (g : G) (n : ℕ) (ht : g ^ (2 ^ n : ℕ) = τ) :
    Extension (Fractions.action R (MulSemiringAction.toRingAut G R g))
      (fun l => (NormIndex.units π l).map (Fractions.embed R))
      (Fractions.action (fixedRing τ R)
        (MulSemiringAction.toRingAut (G ⧸ Subgroup.zpowers τ) (fixedRing τ R) g))
      (fun l => (NormIndex.units (fixedNorm hτ π) l).map (Fractions.embed (fixedRing τ R)))
      n (Fractions.incl τ R) where
  inj := Fractions.incl_injective τ R
  equivariant := Fractions.incl_quotient_action τ g
  image := by
    ext x
    rw [Fractions.mem_range_incl_iff hτ, NormSquare.mem_fixed, ← map_pow, ← map_pow, ht]
  filtration := by
    intro l x
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨z, rfl, hz⟩ := Fractions.of_incl_eq_embed he.symm
      refine ⟨z, ?_, rfl⟩
      apply (fixedNorm_pow_dvd_iff hπ hr hτ l ((z : fixedRing τ R) - 1)).mpr
      change π ^ (2 * l) ∣ ((z : fixedRing τ R) : R) - 1
      rw [hz]
      exact hy
    · rintro ⟨z, hz, rfl⟩
      rw [Fractions.incl_embed]
      refine ⟨_, ?_, rfl⟩
      exact (fixedNorm_pow_dvd_iff hπ hr hτ l ((z : fixedRing τ R) - 1)).mp hz

end Swan.Tower
