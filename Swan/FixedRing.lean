module

public import Swan.DVR

/-!
The subring fixed by one automorphism. Division of two fixed elements
descends to this subring by uniqueness of the quotient.
-/

@[expose] public section

noncomputable section

namespace Swan.DVR

open IsLocalRing

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]

/-- The subring on which `τ` acts as the identity. -/
def fixedRing (τ : G) (R : Type*) [CommRing R] [MulSemiringAction G R] : Subring R where
  carrier := {x | τ • x = x}
  add_mem' {x y} hx hy := (smul_add τ x y).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' {x y} hx hy := (smul_mul' τ x y).trans (congrArg₂ (· * ·) hx hy)
  zero_mem' := smul_zero τ
  one_mem' := smul_one τ
  neg_mem' {x} hx := (smul_neg τ x).trans (congrArg Neg.neg hx)

variable {τ : G}

@[simp] theorem fixedRing_smul (x : fixedRing τ R) : τ • (x : R) = (x : R) := x.property

variable [IsDomain R]

theorem fixedRing_dvd_iff (x y : fixedRing τ R) :
    x ∣ y ↔ (x : R) ∣ (y : R) := by
  refine ⟨fun h => map_dvd (fixedRing τ R).subtype h, ?_⟩
  rintro ⟨z, hz⟩
  by_cases hx : (x : R) = 0
  · have hy : y = 0 := Subtype.ext (hz.trans (by rw [hx, zero_mul]; rfl))
    rw [hy]
    exact dvd_zero _
  have hfix : τ • z = z := by
    apply mul_left_cancel₀ hx
    have h := fixedRing_smul y
    rw [hz, smul_mul', fixedRing_smul] at h
    exact h
  exact ⟨⟨z, hfix⟩, Subtype.ext hz⟩

instance fixedRing_isLocalHom (τ : G) : IsLocalHom (fixedRing τ R).subtype where
  map_nonunit x hx :=
    isUnit_of_dvd_one ((fixedRing_dvd_iff x 1).mpr hx.dvd)

instance fixedRing_isLocalRing [IsLocalRing R] (τ : G) : IsLocalRing (fixedRing τ R) :=
  (fixedRing τ R).subtype.domain_isLocalRing

instance fixedRing_residue_finite [IsLocalRing R] [Finite (ResidueField R)] (τ : G) :
    Finite (ResidueField (fixedRing τ R)) :=
  Finite.of_injective _ (ResidueField.map (fixedRing τ R).subtype).injective

instance fixedRing_residue_charP [IsLocalRing R] (p : ℕ) [CharP (ResidueField R) p] (τ : G) :
    CharP (ResidueField (fixedRing τ R)) p :=
  (ResidueField.map (fixedRing τ R).subtype).charP
    (ResidueField.map (fixedRing τ R).subtype).injective p

end Swan.DVR

