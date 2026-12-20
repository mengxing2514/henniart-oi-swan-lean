module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Basic.Complex.Basic

/-!
A nontrivial normal subgroup of a finite 2-group contains a central
involution. Applied to a character kernel, this produces a quadratic
quotient through which the character factors.
-/

@[expose] public section

namespace Swan.DVR

variable {G : Type*} [Group G]

/-- Conjugation on a nontrivial normal subgroup has a second fixed point
besides the identity. Cauchy's theorem then gives an involution in the
intersection with the center. -/
theorem central_pair [Finite G] (hG : IsPGroup 2 G) (H : Subgroup G) [H.Normal]
    (hH : H ≠ ⊥) :
    ∃ τ : G, τ ≠ 1 ∧ τ * τ = 1 ∧ τ ∈ Subgroup.center G ∧ τ ∈ H := by
  obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  have hd : 2 ∣ Nat.card H :=
    ((hG.to_subgroup H).dvd_orderOf ha).trans (orderOf_dvd_natCard a)
  have hone : (1 : H) ∈ MulAction.fixedPoints (ConjAct G) H := fun g => smul_one g
  have hconj := hG.of_equiv ConjAct.toConjAct
  obtain ⟨x, hx, hx1⟩ :=
    hconj.exists_fixed_point_of_prime_dvd_card_of_fixed_point H hd hone
  have hc : (x : G) ∈ Subgroup.center G := by
    change (x : G) ∈ (Subgroup.center G : Set G)
    rw [← ConjAct.fixedPoints_eq_center]
    exact fun g => congrArg Subtype.val (hx g)
  let K := H ⊓ Subgroup.center G
  let y : K := ⟨x, x.property, hc⟩
  have hy : y ≠ 1 := fun h => hx1 (Subtype.ext (congrArg Subtype.val h).symm)
  have hdK : 2 ∣ Nat.card K :=
    ((hG.to_subgroup K).dvd_orderOf hy).trans (orderOf_dvd_natCard y)
  obtain ⟨τ, ht⟩ := exists_prime_orderOf_dvd_card' 2 hdK
  obtain ⟨hsq, hne⟩ := orderOf_eq_prime_iff.mp ht
  rw [pow_two] at hsq
  exact ⟨τ, fun he => hne (Subtype.ext he), congrArg Subtype.val hsq, τ.property.2, τ.property.1⟩

theorem kernel_pair [Finite G] (hG : IsPGroup 2 G) (χ : G →* ℂ)
    (hχ : ¬ Function.Injective χ) :
    ∃ τ : G, τ ≠ 1 ∧ τ * τ = 1 ∧ τ ∈ Subgroup.center G ∧ χ τ = 1 :=
  central_pair hG χ.ker (mt χ.ker_eq_bot_iff.mp hχ)

theorem quotient_character {τ : G} [(Subgroup.zpowers τ).Normal] (χ : G →* ℂ)
    (hτ : χ τ = 1) :
    ∃ χ' : G ⧸ Subgroup.zpowers τ →* ℂ, χ'.comp (QuotientGroup.mk' _) = χ :=
  ⟨QuotientGroup.lift _ χ (Subgroup.zpowers_le.mpr hτ), rfl⟩

end Swan.DVR
