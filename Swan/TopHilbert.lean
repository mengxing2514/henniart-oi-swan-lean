module

public import Swan.Hilbert
public import Swan.NormSquare

/-!
# The quadratic norm condition on the fraction field

A nonidentity involution of a faithful action stays nontrivial on fractions.
Its Hilbert 90 witnesses lie in the first quadratic stage.
-/

@[expose] public section

noncomputable section

namespace Swan.TopHilbert

open Swan.Fractions Swan.NormSquare

/-- The unit action of a field involution satisfies the first quadratic step. -/
theorem quad_zero {K : Type*} [Field K] (γ : K ≃+* K) (hγ : γ * γ = 1) (hne : γ ≠ 1) :
    let σ := unitAut K γ
    σ * σ = 1 ∧ NormSquare.Quad σ 0 := by
  have hs : unitAut K γ * unitAut K γ = 1 := by rw [← map_mul, hγ, map_one]
  refine ⟨hs, ?_⟩
  intro x _ hx
  rw [M_apply, pow_zero, pow_one] at hx
  obtain ⟨y, hy⟩ := Swan.Hilbert.involution γ hγ hne x hx
  refine ⟨y, ?_, ?_⟩
  · rw [mem_fixed, show (2 : ℕ) ^ (0 + 1) = 2 by decide, sq, hs, MulAut.one_apply]
  · rwa [pow_zero, pow_one]

/-- Extend a faithful involution to the fraction field and apply Hilbert 90. -/
theorem involution (R : Type*) [CommRing R] [IsDomain R] {G : Type*} [Group G]
    [MulSemiringAction G R] [FaithfulSMul G R] (τ : G) (ht : τ * τ = 1) (hne : τ ≠ 1) :
    let σ := action R (MulSemiringAction.toRingAut G R τ)
    σ * σ = 1 ∧ NormSquare.Quad σ 0 := by
  let γ := extend R (MulSemiringAction.toRingAut G R τ)
  have hγ : γ * γ = 1 := by
    unfold γ
    rw [← map_mul, ← map_mul, ht, map_one, map_one]
  have hγne : γ ≠ 1 := by
    intro he
    have h : MulSemiringAction.toRingAut G R τ = 1 :=
      extend_injective R (he.trans (map_one (extend R)).symm)
    apply hne
    apply FaithfulSMul.eq_of_smul_eq_smul (α := R)
    intro x
    rw [one_smul]
    exact DFunLike.congr_fun h x
  exact quad_zero γ hγ hγne

/-- In a cyclic tower all stage norms come directly from the same field action. -/
theorem hilbert {K : Type*} [Field K] (γ : K ≃+* K) {n : ℕ}
    (ho : orderOf γ = 2 ^ n) (i : ℕ) (hi : i ≤ n) :
    NormSquare.Hilbert (unitAut K γ) i := by
  intro x _ hx
  have hd : 2 ^ i ∣ orderOf γ := by rw [ho]; exact pow_dvd_pow 2 hi
  exact Swan.Hilbert.cyclic_dvd γ (by rw [ho]; exact pow_pos zero_lt_two _) hd x hx

/-- The action at each quadratic step has a witness fixed at the next stage. -/
theorem quad {K : Type*} [Field K] (γ : K ≃+* K) {n : ℕ}
    (ho : orderOf γ = 2 ^ n) (i : ℕ) (hi : i < n) :
    NormSquare.Quad (unitAut K γ) i := by
  intro x _ hx
  have hd : 2 ^ i ∣ orderOf γ := by rw [ho]; exact pow_dvd_pow 2 hi.le
  have he : orderOf (γ ^ (2 ^ i : ℕ)) = 2 ^ (n - i) := by
    rw [orderOf_pow_of_dvd (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hd, ho]
    apply Nat.div_eq_of_eq_mul_left (pow_pos zero_lt_two _)
    rw [← pow_add, Nat.sub_add_cancel hi.le]
  have hpos : 0 < orderOf (γ ^ (2 ^ i : ℕ)) := by rw [he]; exact pow_pos zero_lt_two _
  have hdiv : 2 ∣ orderOf (γ ^ (2 ^ i : ℕ)) := by
    rw [he]
    exact dvd_pow_self 2 (Nat.sub_ne_zero_of_lt hi)
  have hm : ∏ j ∈ Finset.range 2, (unitAut K (γ ^ (2 ^ i : ℕ)) ^ j) x = 1 := by
    rw [map_pow]
    exact hx
  obtain ⟨y, hy, h⟩ := Swan.Hilbert.cyclic_dvd _ hpos hdiv x hm
  rw [map_pow] at hy h
  refine ⟨y, ?_, h⟩
  rw [mem_fixed, pow_succ 2 i, pow_mul]
  exact hy

end Swan.TopHilbert
