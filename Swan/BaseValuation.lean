module

public import Swan.BaseInvariants
public import Swan.TameIndex

/-!
# Normalizing the valuation on the fixed ring

The inertia order divides the valuation of every fixed element. The relative
trace in `BaseInvariants` attains this bound, so an arbitrary uniformizer of
the fixed ring has exactly this valuation in R.
-/

@[expose] public section

noncomputable section

namespace Swan.DVR

open IsLocalRing IsDiscreteValuationRing

variable {G R : Type*} [Group G] [Finite G] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [MulSemiringAction G R] [FaithfulSMul G R]
  [Finite (ResidueField R)] [CharP (ResidueField R) 2]
  {π : R} {P : FixedPoints.subring R G}

/-- The absolute valuation of a uniformizer of the fixed ring is the
order of inertia, including its tame factor. -/
theorem base_uniformizer_multiplicity (hπ : Irreducible π) (hP : Irreducible P) :
    multiplicity π (P : R) = Nat.card (ram G π 0) := by
  apply Nat.le_antisymm
  · obtain ⟨x, hx⟩ := exists_base_associated G hπ
    have hdx : π ∣ (x : R) := (dvd_pow_self π Nat.card_pos.ne').trans hx.dvd
    have hPx : P ∣ x := by
      rw [← Ideal.mem_span_singleton, ← hP.maximalIdeal_eq]
      intro hu
      exact hπ.not_isUnit (isUnit_of_dvd_unit hdx ((FixedPoints.subring R G).subtype.isUnit_map hu))
    have hd := (pow_multiplicity_dvd π (P : R)).trans
      (((base_dvd_iff P x).mp hPx).trans hx.symm.dvd)
    have hm := hπ.prime.finiteMultiplicity_iff_ne_zero.mpr
      (pow_ne_zero (Nat.card (ram G π 0)) hπ.ne_zero)
    simpa only [multiplicity_pow_self_of_prime hπ.prime] using hm.pow_dvd_iff_le_multiplicity.mp hd
  · have hp : π ∣ (P : R) := by
      rw [← residue_zero_iff hπ]
      by_contra hn
      exact hP.not_isUnit (isUnit_of_map_unit (FixedPoints.subring R G).subtype P
        ((residue_ne_zero_iff_isUnit _).mp hn))
    have hn : (P : R) ≠ 0 := fun h => hP.ne_zero (Subtype.ext h)
    exact Nat.le_of_dvd (multiplicity_pos_of_dvd hp
      (hπ.prime.finiteMultiplicity_iff_ne_zero.mpr hn))
      (ram_card_dvd_multiplicity_of_fixed hπ (G := G) (fun g => P.property g))

/-- Multiplicity is normalized separately in the two rings, with the
usual Lean convention that the natural-valued multiplicity of zero is zero. -/
theorem base_multiplicity (hπ : Irreducible π) (hP : Irreducible P)
    (x : FixedPoints.subring R G) :
    multiplicity π (x : R) = Nat.card (ram G π 0) * multiplicity P x := by
  by_cases hx : x = 0
  · rw [hx, Subring.coe_zero, multiplicity_zero_right, multiplicity_zero_right, Nat.mul_zero]
  obtain ⟨n, hn⟩ := associated_pow_irreducible hx hP
  have h : Associated (x : R) ((P : R) ^ n) := by
    rw [← Subring.coe_pow]
    exact hn.map (FixedPoints.subring R G).subtype
  rw [multiplicity_eq_of_associated_right h, multiplicity_pow hπ.prime,
    base_uniformizer_multiplicity hπ hP, multiplicity_eq_of_associated_right hn,
    multiplicity_pow_self_of_prime hP.prime, Nat.mul_comm]

theorem base_multiplicity_two (hπ : Irreducible π) (hP : Irreducible P) :
    multiplicity π (2 : R) = Nat.card (ram G π 0) *
      multiplicity P (2 : FixedPoints.subring R G) := by
  simpa only [show ((2 : FixedPoints.subring R G) : R) = 2 from
    map_ofNat (FixedPoints.subring R G).subtype 2] using base_multiplicity hπ hP 2

/-- The parameter in the mixed-characteristic bound is the valuation
of two in the fixed ring. -/
theorem base_multiplicity_two_div (hπ : Irreducible π) (hP : Irreducible P) :
    (multiplicity π (2 : R) : ℝ) / Nat.card (ram G π 0) =
      multiplicity P (2 : FixedPoints.subring R G) := by
  rw [base_multiplicity_two hπ hP, Nat.cast_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Nat.card_pos).ne']

theorem base_multiplicity_two_nat_div (hπ : Irreducible π) (hP : Irreducible P) :
    multiplicity π (2 : R) / Nat.card (ram G π 0) =
      multiplicity P (2 : FixedPoints.subring R G) :=
  Nat.div_eq_of_eq_mul_right Nat.card_pos (base_multiplicity_two hπ hP)

private theorem addVal_multiplicity {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {p x : A} (hp : Irreducible p) (hx : x ≠ 0) :
    addVal A x = (multiplicity p x : ENat) := by
  obtain ⟨n, hn⟩ := associated_pow_irreducible hx hp
  rw [(addVal_eq_iff_associated _ _).mpr hn, hp.addVal_pow,
    multiplicity_eq_of_associated_right hn, multiplicity_pow_self_of_prime hp.prime]

/-- Scaling for the canonical additive valuations, including the value
at zero. The choice of a downstairs uniformizer is unnecessary. -/
theorem base_addVal (hπ : Irreducible π) (x : FixedPoints.subring R G) :
    addVal R (x : R) = Nat.card (ram G π 0) * addVal (FixedPoints.subring R G) x := by
  by_cases hx : x = 0
  · rw [hx, Subring.coe_zero, addVal_zero, addVal_zero,
      ENat.mul_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  obtain ⟨p, hp⟩ := exists_irreducible (FixedPoints.subring R G)
  have hx' : (x : R) ≠ 0 := fun h => hx (Subtype.ext h)
  rw [addVal_multiplicity hπ hx', addVal_multiplicity hp hx, base_multiplicity hπ hp,
    Nat.cast_mul]

/-- Extending the maximal ideal of the fixed ring raises the upstairs
maximal ideal to the inertia order. -/
theorem base_map_maximalIdeal (G : Type*) [Group G] [Finite G] [MulSemiringAction G R]
    [FaithfulSMul G R] (hπ : Irreducible π) :
    (maximalIdeal (FixedPoints.subring R G)).map (FixedPoints.subring R G).subtype =
      maximalIdeal R ^ Nat.card (ram G π 0) := by
  obtain ⟨p, hp⟩ := exists_irreducible (FixedPoints.subring R G)
  rw [hp.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, hπ.maximalIdeal_eq,
    Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton,
    ← addVal_eq_iff_associated]
  change addVal R (p : R) = _
  rw [base_addVal hπ p, addVal_uniformizer hp, mul_one, hπ.addVal_pow]

/-- The length definition of the ramification index can be evaluated
directly in the two local rings. -/
theorem base_ramification_length (G : Type*) [Group G] [Finite G] [MulSemiringAction G R]
    [FaithfulSMul G R] (hπ : Irreducible π) :
    Module.length R (R ⧸ (maximalIdeal (FixedPoints.subring R G)).map
      (FixedPoints.subring R G).subtype) = Nat.card (ram G π 0) := by
  rw [base_map_maximalIdeal G hπ, length_quotient_pow_maximalIdeal]

end Swan.DVR
