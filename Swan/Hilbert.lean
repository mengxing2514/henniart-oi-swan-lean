module

public import Swan.Fractions
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Tactic.Ring

/-!
# Hilbert 90 on the nonzero elements of a field

For the quadratic step it suffices to have one element fixed by the
square of the automorphism and moved by the automorphism itself. The general
cyclic case follows from linear independence of the distinct powers.
-/

@[expose] public section

noncomputable section

namespace Swan.Hilbert

open Swan.Fractions

variable {K : Type*} [Field K]

/-- A norm-one element has a Hilbert 90 witness inside the quadratic step. -/
theorem quadratic (γ : K ≃+* K) (t : K) (ht : γ (γ t) = t) (hne : γ t ≠ t)
    (x : Kˣ) (hx : x * unitAut K γ x = 1) :
    ∃ y : Kˣ, unitAut K γ (unitAut K γ y) = y ∧ unitAut K γ y / y = x := by
  have hnorm : γ (x : K) * x = 1 := by
    rw [mul_comm]
    exact Units.ext_iff.mp hx
  obtain ⟨w, hw, he⟩ : ∃ w : K, w ≠ 0 ∧ γ w * x = w := by
    by_cases h : (x : K) + 1 = 0
    · refine ⟨γ t - t, sub_ne_zero.mpr hne, ?_⟩
      rw [map_sub, ht, eq_neg_of_add_eq_zero_left h]
      ring
    · refine ⟨(x : K) + 1, h, ?_⟩
      rw [map_add, map_one, add_mul, hnorm, one_mul, add_comm]
  let u := Units.mk0 w hw
  have hu : unitAut K γ u * x = u := Units.ext he
  have hy : unitAut K γ u⁻¹ / u⁻¹ = x := by
    rw [map_inv, div_inv_eq_mul, inv_mul_eq_iff_eq_mul, hu]
  refine ⟨u⁻¹, ?_, hy⟩
  rw [div_eq_iff_eq_mul.mp hy, map_mul, div_eq_iff_eq_mul.mp hy,
    ← mul_assoc, mul_comm _ x, hx, one_mul]

/-- Hilbert 90 for a nontrivial involution. -/
theorem involution (γ : K ≃+* K) (hγ : γ * γ = 1) (hne : γ ≠ 1)
    (x : Kˣ) (hx : x * unitAut K γ x = 1) :
    ∃ y : Kˣ, unitAut K γ y / y = x := by
  obtain ⟨t, ht⟩ : ∃ t : K, γ t ≠ t := by
    by_contra! h
    exact hne (RingEquiv.ext h)
  have hfix : γ (γ t) = t := by rw [← RingAut.mul_apply, hγ, RingAut.one_apply]
  obtain ⟨y, _, hy⟩ := quadratic γ t hfix ht x hx
  exact ⟨y, hy⟩

/-- Distinct powers are linearly independent as functions on the field. -/
private theorem exists_sum_ne_zero (σ : K ≃+* K) {m : ℕ} (hm : 0 < m)
    (ho : orderOf σ = m) (a : ℕ → Kˣ) :
    ∃ z : K, ∑ j ∈ Finset.range m, (a j : K) * (σ ^ j) z ≠ 0 := by
  have hi : LinearIndependent K (fun i : Fin m => (⇑(σ ^ i.val) : K → K)) := by
    refine (linearIndependent_monoidHom K K).comp
      (fun i : Fin m => (σ ^ i.val).toMonoidHom) ?_
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ)
    · exact show i.val < orderOf σ by rw [ho]; exact i.isLt
    · exact show j.val < orderOf σ by rw [ho]; exact j.isLt
    · exact RingEquiv.ext (fun z => DFunLike.congr_fun h z)
  by_contra! h
  have hz : ∑ i : Fin m, (a i.val : K) • (⇑(σ ^ i.val) : K → K) = 0 := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [Finset.sum_range] using h z
  exact (a 0).ne_zero ((Fintype.linearIndependent_iff.mp hi) (fun i => (a i.val : K))
    hz ⟨0, hm⟩)

/-- Hilbert 90 for a finite cyclic action, with the norm written as an orbit product. -/
theorem cyclic (σ : K ≃+* K) {m : ℕ} (hm : 0 < m) (ho : orderOf σ = m)
    (x : Kˣ) (hx : ∏ j ∈ Finset.range m, (unitAut K σ ^ j) x = 1) :
    ∃ y : Kˣ, unitAut K σ y / y = x := by
  let a : ℕ → Kˣ := fun n => ∏ j ∈ Finset.range n, (unitAut K σ ^ j) x
  have ha (n : ℕ) : a (n + 1) = unitAut K σ (a n) * x := by
    simp only [a, Finset.prod_range_succ', pow_zero, MulAut.one_apply, map_prod,
      pow_succ', MulAut.mul_apply]
  obtain ⟨z, hz⟩ := exists_sum_ne_zero σ hm ho a
  let g : ℕ → K := fun n => (a n : K) * (σ ^ n) z
  have hg (n : ℕ) : σ (g n) * x = g (n + 1) := by
    simp only [g, ha, Units.val_mul, coe_unitAut, map_mul, pow_succ', RingAut.mul_apply]
    ring
  have he : g m = g 0 := by
    have hσ : σ ^ m = 1 := by rw [← ho, pow_orderOf_eq_one]
    have ham : a m = 1 := hx
    have ha₀ : a 0 = 1 := by simp [a]
    simp only [g, hσ, pow_zero, ham, ha₀]
  let u := Units.mk0 (∑ j ∈ Finset.range m, g j) hz
  have hu : unitAut K σ u * x = u := by
    apply Units.ext
    change σ (∑ j ∈ Finset.range m, g j) * x = ∑ j ∈ Finset.range m, g j
    rw [map_sum, Finset.sum_mul]
    simp_rw [hg]
    apply add_right_cancel (b := g 0)
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, he]
  refine ⟨u⁻¹, ?_⟩
  rw [map_inv, div_inv_eq_mul, inv_mul_eq_iff_eq_mul, hu]

/-- A norm at any divisor of the order gives a witness fixed by that power. -/
theorem cyclic_dvd (σ : K ≃+* K) {m : ℕ} (ho : 0 < orderOf σ) (hd : m ∣ orderOf σ)
    (x : Kˣ) (hx : ∏ j ∈ Finset.range m, (unitAut K σ ^ j) x = 1) :
    ∃ y : Kˣ, (unitAut K σ ^ m) y = y ∧ unitAut K σ y / y = x := by
  have hblock (r : ℕ) : ∏ j ∈ Finset.range (m * r), (unitAut K σ ^ j) x = 1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Finset.prod_range_add, ih, one_mul]
      simp only [pow_add, MulAut.mul_apply, ← map_prod, hx, map_one]
  have hnorm : ∏ j ∈ Finset.range (orderOf σ), (unitAut K σ ^ j) x = 1 := by
    obtain ⟨r, hr⟩ := hd
    rw [hr]
    exact hblock r
  obtain ⟨y, hy⟩ := cyclic σ ho rfl x hnorm
  refine ⟨y, ?_, hy⟩
  have htel (n : ℕ) : ∏ j ∈ Finset.range n, (unitAut K σ ^ j) x =
      (unitAut K σ ^ n) y / y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, ← hy, map_div, ← MulAut.mul_apply, ← pow_succ,
        mul_comm, div_mul_div_cancel]
  rw [← div_eq_one, ← htel, hx]

end Swan.Hilbert
