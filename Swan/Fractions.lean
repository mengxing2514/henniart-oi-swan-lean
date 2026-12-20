module

public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Units and automorphisms in the fraction field of a DVR

The multiplicative group of the fraction field contains both the integral
units and the chosen uniformizer. Extending an automorphism commutes with
the inclusion of units, and changes a uniformizer by an integral unit.
-/

@[expose] public section

noncomputable section
namespace Swan.Fractions

variable (R : Type*) [CommRing R]

/-- A ring automorphism acts on units by its underlying multiplicative map. -/
def unitAut : (R ≃+* R) →* MulAut Rˣ where
  toFun σ := Units.mapEquiv σ.toMulEquiv
  map_one' := MulEquiv.ext fun _ => Units.ext rfl
  map_mul' _ _ := MulEquiv.ext fun _ => Units.ext rfl

/-- The extension to the fraction field respects composition and powers. -/
def extend : (R ≃+* R) →* (FractionRing R ≃+* FractionRing R) :=
  IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R)

/-- The induced action on nonzero fractions. -/
def action : (R ≃+* R) →* MulAut (FractionRing R)ˣ :=
  (unitAut (FractionRing R)).comp (extend R)

/-- The integral units inside the multiplicative group of the fraction field. -/
def embed : Rˣ →* (FractionRing R)ˣ :=
  Units.map (algebraMap R (FractionRing R)).toMonoidHom

theorem embed_injective : Function.Injective (embed R) :=
  Units.map_injective (IsFractionRing.injective R (FractionRing R))

theorem extend_injective : Function.Injective (extend R) :=
  IsFractionRing.ringEquivOfRingEquivHom_injective R (FractionRing R)

variable {R}

@[simp] theorem coe_unitAut (σ : R ≃+* R) (u : Rˣ) :
    (unitAut R σ u : R) = σ u := rfl

@[simp] theorem coe_embed (u : Rˣ) :
    (embed R u : FractionRing R) = algebraMap R (FractionRing R) u := rfl

@[simp] theorem coe_action (σ : R ≃+* R) (x : (FractionRing R)ˣ) :
    (action R σ x : FractionRing R) = extend R σ x := rfl

@[simp] theorem extend_algebraMap (σ : R ≃+* R) (x : R) :
    extend R σ (algebraMap R (FractionRing R) x) = algebraMap R (FractionRing R) (σ x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap σ x

@[simp] theorem action_embed (σ : R ≃+* R) (u : Rˣ) :
    action R σ (embed R u) = embed R (unitAut R σ u) :=
  Units.ext (extend_algebraMap σ u)

variable [IsDomain R] {π : R}

/-- The chosen uniformizer, viewed as a nonzero fraction. -/
def uniformizer (hπ : Irreducible π) : (FractionRing R)ˣ :=
  Units.mk0 (algebraMap R (FractionRing R) π)
    (fun h => hπ.ne_zero (IsFractionRing.to_map_eq_zero_iff.mp h))

@[simp] theorem coe_uniformizer (hπ : Irreducible π) :
    (uniformizer hπ : FractionRing R) = algebraMap R (FractionRing R) π := rfl

variable [IsDiscreteValuationRing R]

theorem action_uniformizer (hπ : Irreducible π) (σ : R ≃+* R) :
    ∃ u : Rˣ, action R σ (uniformizer hπ) = uniformizer hπ * embed R u := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible R hπ (hπ.map σ)
  refine ⟨u, Units.ext ?_⟩
  rw [coe_action, coe_uniformizer, extend_algebraMap, ← hu, map_mul,
    Units.val_mul, coe_uniformizer, coe_embed]

theorem exists_decomp (hπ : Irreducible π) (x : (FractionRing R)ˣ) :
    ∃ (z : ℤ) (u : Rˣ), x = uniformizer hπ ^ z * embed R u := by
  obtain ⟨z, u, hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ x.ne_zero
  refine ⟨z, u, Units.ext ?_⟩
  rw [hu, Units.smul_def, Algebra.smul_def, Units.val_mul, Units.val_zpow_eq_zpow_val,
    coe_uniformizer, coe_embed, mul_comm]

/-- Clear the negative exponents by a common shift and compare powers in the DVR. -/
theorem decomp_unique (hπ : Irreducible π) {z w : ℤ} {u v : Rˣ}
    (he : uniformizer hπ ^ z * embed R u = uniformizer hπ ^ w * embed R v) :
    z = w := by
  let d := max (-z) (-w)
  have hz : 0 ≤ d + z := by unfold d; omega
  have hw : 0 ≤ d + w := by unfold d; omega
  have h := congrArg (fun x => uniformizer hπ ^ d * x) he
  rw [← mul_assoc, ← zpow_add, ← mul_assoc, ← zpow_add,
    ← Int.toNat_of_nonneg hz, ← Int.toNat_of_nonneg hw, zpow_natCast, zpow_natCast] at h
  have he' : (u : R) * π ^ (d + z).toNat = (v : R) * π ^ (d + w).toNat := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [mul_comm, mul_comm (v : R), map_mul, map_mul, map_pow, map_pow]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_uniformizer, coe_embed] using
      Units.ext_iff.mp h
  have := IsDiscreteValuationRing.unit_mul_pow_congr_pow hπ hπ u v _ _ he'
  omega

end Swan.Fractions
