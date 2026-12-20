module

public import Swan.Fractions
public import Swan.QuotientAction

/-!
# Fractions of a fixed ring

For an involution, the fraction field of the fixed ring maps onto the fixed
fractions. Multiplying a fraction by the conjugate of its denominator makes
both numerator and denominator invariant.
-/

@[expose] public section

noncomputable section
namespace Swan.Fractions

open Swan.DVR

variable {G : Type*} [Group G] (τ : G) (R : Type*) [CommRing R] [IsDomain R]
  [MulSemiringAction G R]

/-- The inclusion of fraction fields induced by the fixed subring. -/
def inclRing : FractionRing (fixedRing τ R) →+* FractionRing R :=
  IsFractionRing.lift (g := (algebraMap R (FractionRing R)).comp (fixedRing τ R).subtype)
    ((IsFractionRing.injective R (FractionRing R)).comp (fixedRing τ R).subtype_injective)

/-- The same inclusion on multiplicative groups. -/
def incl : (FractionRing (fixedRing τ R))ˣ →* (FractionRing R)ˣ :=
  Units.map (inclRing τ R).toMonoidHom

theorem incl_injective : Function.Injective (incl τ R) :=
  Units.map_injective (inclRing τ R).injective

variable {R}

@[simp] theorem coe_incl (x : (FractionRing (fixedRing τ R))ˣ) :
    (incl τ R x : FractionRing R) = inclRing τ R x := rfl

@[simp] theorem inclRing_algebraMap (x : fixedRing τ R) :
    inclRing τ R (algebraMap (fixedRing τ R) (FractionRing (fixedRing τ R)) x) =
      algebraMap R (FractionRing R) (x : R) := by
  unfold inclRing
  rw [IsFractionRing.lift_algebraMap]
  rfl

@[simp] theorem incl_embed (z : (fixedRing τ R)ˣ) :
    incl τ R (embed (fixedRing τ R) z) =
      embed R (Units.map (fixedRing τ R).subtype.toMonoidHom z) :=
  by
    apply Units.ext
    rw [coe_incl, coe_embed, coe_embed, inclRing_algebraMap, Units.coe_map]
    rfl

/-- Equivariance for any automorphism restricting to the fixed ring. -/
theorem incl_action (σ : R ≃+* R) (σ' : fixedRing τ R ≃+* fixedRing τ R)
    (hσ : ∀ a : fixedRing τ R, (σ' a : R) = σ (a : R))
    (x : (FractionRing (fixedRing τ R))ˣ) :
    incl τ R (action (fixedRing τ R) σ' x) = action R σ (incl τ R x) := by
  apply Units.ext
  rw [coe_incl, coe_action, coe_action, coe_incl]
  obtain ⟨a, b, _, he⟩ :=
    IsFractionRing.div_surjective (fixedRing τ R) (x : FractionRing (fixedRing τ R))
  simp only [← he, map_div₀, inclRing_algebraMap, extend_algebraMap, hσ]

theorem incl_quotient_action [(Subgroup.zpowers τ).Normal] (g : G)
    (x : (FractionRing (fixedRing τ R))ˣ) :
    incl τ R (action (fixedRing τ R)
      (MulSemiringAction.toRingAut (G ⧸ Subgroup.zpowers τ) (fixedRing τ R) g) x) =
      action R (MulSemiringAction.toRingAut G R g) (incl τ R x) :=
  incl_action τ _ _ (quotient_smul_coe τ g) x

theorem action_incl (x : (FractionRing (fixedRing τ R))ˣ) :
    action R (MulSemiringAction.toRingAut G R τ) (incl τ R x) = incl τ R x := by
  rw [← incl_action τ (MulSemiringAction.toRingAut G R τ) 1
    (fun a => (fixedRing_smul a).symm), map_one, MulAut.one_apply]

variable {τ}

/-- Multiplying numerator and denominator by the conjugate denominator
gives an invariant numerator by cross multiplication. -/
theorem mem_range_incl_iff (hτ : τ * τ = 1) (x : (FractionRing R)ˣ) :
    x ∈ (incl τ R).range ↔ action R (MulSemiringAction.toRingAut G R τ) x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact action_incl τ y
  intro hx
  have hx' : extend R (MulSemiringAction.toRingAut G R τ) (x : FractionRing R) = x :=
    Units.ext_iff.mp hx
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R (x : FractionRing R)
  have hb' : algebraMap R (FractionRing R) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have htb : algebraMap R (FractionRing R) (τ • b) ≠ 0 := by
    simpa only [ne_eq, IsFractionRing.to_map_eq_zero_iff, smul_eq_zero_iff_eq] using hb'
  rw [← hab, map_div₀, extend_algebraMap, extend_algebraMap] at hx'
  have ha : τ • (a * (τ • b)) = a * (τ • b) := by
    rw [smul_mul', ← mul_smul, hτ, one_smul]
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_mul]
    exact (div_eq_div_iff htb hb').mp hx'
  have hd : τ • (b * (τ • b)) = b * (τ • b) := by
    rw [smul_mul', ← mul_smul, hτ, one_smul, mul_comm]
  let f := algebraMap (fixedRing τ R) (FractionRing (fixedRing τ R))
  let y := f ⟨a * (τ • b), ha⟩ / f ⟨b * (τ • b), hd⟩
  have hy : inclRing τ R y = (x : FractionRing R) := by
    unfold y f
    rw [map_div₀, inclRing_algebraMap, inclRing_algebraMap]
    rw [map_mul, map_mul, mul_div_mul_right _ _ htb, hab]
  have hy0 : y ≠ 0 := by
    intro he
    exact x.ne_zero (by rw [← hy, he, map_zero])
  exact ⟨Units.mk0 y hy0, Units.ext hy⟩

/-- An integral unit in the image descends as a unit of the fixed ring. -/
theorem of_incl_eq_embed {x : (FractionRing (fixedRing τ R))ˣ} {y : Rˣ}
    (he : incl τ R x = embed R y) :
    ∃ z : (fixedRing τ R)ˣ, x = embed (fixedRing τ R) z ∧
      ((z : fixedRing τ R) : R) = (y : R) := by
  have hf := action_incl τ x
  rw [he, action_embed] at hf
  have hy : τ • (y : R) = (y : R) := Units.ext_iff.mp (embed_injective R hf)
  obtain ⟨z, hz⟩ := isUnit_of_map_unit (fixedRing τ R).subtype ⟨y, hy⟩ y.isUnit
  have hz' : ((z : fixedRing τ R) : R) = (y : R) := congrArg Subtype.val hz
  refine ⟨z, incl_injective τ R ?_, hz'⟩
  rw [he, incl_embed]
  exact congrArg (embed R) (Units.ext hz'.symm)

end Swan.Fractions
