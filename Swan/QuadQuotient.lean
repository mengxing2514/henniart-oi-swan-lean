module

public import Swan.DVR

/-!
For an involution τ the norm of a uniformizer generates the maximal ideal
of the fixed ring. Its displacement measures the sum of the two upstairs
displacements, using the original valuation throughout.
-/

@[expose] public section

noncomputable section

namespace Swan.DVR

open IsLocalRing

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R] {τ : G} {π : R}

def quadNorm (τ : G) (x : R) : R := x * (τ • x)

theorem quadNorm_fixed (hτ : τ * τ = 1) (x : R) : τ • quadNorm τ x = quadNorm τ x := by
  rw [quadNorm, smul_mul', ← mul_smul, hτ, one_smul, mul_comm]

variable [IsDomain R]

theorem quadNorm_ne_zero (τ : G) {x : R} (hx : x ≠ 0) : quadNorm τ x ≠ 0 := by
  refine mul_ne_zero hx fun h => hx ?_
  simpa using congrArg (fun y : R => τ⁻¹ • y) h

variable [IsDiscreteValuationRing R]

theorem quadNorm_pow_dvd_iff (hπ : Irreducible π) (hr : TrivialResidue G R)
    (τ : G) (n : ℕ) (x : R) : quadNorm τ π ^ n ∣ x ↔ π ^ (2 * n) ∣ x := by
  have hd (g : G) : π ∣ g • π := by
    rw [← residue_zero_iff hπ, hr g π, residue_zero_iff hπ]
  have hrev : τ • π ∣ π := by
    obtain ⟨a, ha⟩ := hd τ⁻¹
    refine ⟨τ • a, ?_⟩
    simpa only [smul_inv_smul, smul_mul'] using congrArg (fun y : R => τ • y) ha
  rw [pow_mul, pow_two, quadNorm]
  exact ⟨(pow_dvd_pow_of_dvd (mul_dvd_mul (dvd_refl π) (hd τ)) n).trans,
    (pow_dvd_pow_of_dvd (mul_dvd_mul (dvd_refl π) hrev) n).trans⟩

theorem quadNorm_dvd_iff (hπ : Irreducible π) (hr : TrivialResidue G R)
    (τ : G) (x : R) : quadNorm τ π ∣ x ↔ π ^ 2 ∣ x := by
  simpa only [pow_one, Nat.mul_one] using quadNorm_pow_dvd_iff hπ hr τ 1 x

variable [CharP (ResidueField R) 2] [Finite (ResidueField R)] [FaithfulSMul G R]

/-- A nontrivial automorphism cannot fix an element of valuation one. -/
theorem fixed_dvd_quadNorm (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (hne : τ ≠ 1) {x : R} (hx : τ • x = x) (hd : π ∣ x) :
    quadNorm τ π ∣ x := by
  obtain ⟨u, rfl⟩ := hd
  rw [quadNorm_dvd_iff hπ hr, pow_two]
  refine mul_dvd_mul (dvd_refl π) ?_
  by_contra hu
  apply hne
  apply (fixes_iff_one hπ hr hG τ).mp
  apply sub_eq_zero.mp
  apply separated hπ
  rw [smul_mul'] at hx
  have hδ : (τ • π - π) * u = -(τ • π * (τ • u - u)) := by
    rw [mul_sub, hx]
    ring
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hdu : π ^ n ∣ τ • u - u := by
      cases n with
      | zero => simp
      | succ k => exact (lower hπ hr hG).test τ k ih u
    apply hπ.prime.pow_dvd_of_dvd_mul_right _ hu
    rw [hδ, dvd_neg, pow_succ']
    exact mul_dvd_mul ((lower hπ hr hG).pi_dvd_smul τ) hdu

/-- Taking two successive residue square roots gives a square with fixed root. -/
theorem fixed_square_repr (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (hτ : τ * τ = 1) (hne : τ ≠ 1) {x : R} (hx : τ • x = x) :
    ∃ y z : R, τ • y = y ∧ τ • z = z ∧ x = y ^ 2 + quadNorm τ π * z := by
  obtain ⟨b, hb⟩ := residue_squares hπ x
  obtain ⟨a, ha⟩ := residue_squares hπ b
  rw [← residue_eq_iff hπ, map_pow] at ha hb
  have hd : π ∣ x - quadNorm τ a ^ 2 := by
    rw [← residue_eq_iff hπ, map_pow, quadNorm, map_mul, hr τ a, ← pow_two, hb, ha]
  have hfix : τ • (x - quadNorm τ a ^ 2) = x - quadNorm τ a ^ 2 := by
    rw [smul_sub, hx, smul_pow', quadNorm_fixed hτ]
  obtain ⟨z, hz⟩ := fixed_dvd_quadNorm hπ hr hG hne hfix hd
  refine ⟨quadNorm τ a, z, quadNorm_fixed hτ a, ?_, sub_eq_iff_eq_add'.mp hz⟩
  rw [hz, smul_mul', quadNorm_fixed hτ] at hfix
  exact mul_left_cancel₀ (quadNorm_ne_zero τ hπ.ne_zero) hfix

/-- A congruence on the norm uniformizer propagates to every fixed element.
The exponent is measured in the original ring, so odd exponents are allowed. -/
theorem quadNorm_test (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (hτ : τ * τ = 1) (hne : τ ≠ 1) (g : G) (n : ℕ)
    (hp : π ^ n ∣ g • quadNorm τ π - quadNorm τ π) {x : R} (hx : τ • x = x) :
    π ^ n ∣ g • x - x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have prev {a : R} (ha : τ • a = a) :=
      ih ((pow_dvd_pow π (Nat.le_succ _)).trans hp) ha
    obtain ⟨y, z, hy, hz, rfl⟩ := fixed_square_repr hπ hr hG hτ hne hx
    have hsum : π ∣ g • y + y := by
      rw [show g • y + y = g • y - y + 2 * y by ring]
      exact dvd_add ((lower hπ hr hG).residue g y) (dvd_mul_of_dvd_left (dvd_two hπ) _)
    rw [smul_add, smul_pow', smul_mul', add_sub_add_comm, sq_sub_sq]
    refine dvd_add ?_ ?_
    · rw [pow_succ']
      exact mul_dvd_mul hsum (prev hy)
    rw [show g • quadNorm τ π * (g • z) - quadNorm τ π * z =
      (g • quadNorm τ π - quadNorm τ π) * (g • z) + quadNorm τ π * (g • z - z) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hp _) ?_
    rw [pow_succ']
    exact mul_dvd_mul (dvd_mul_right π (τ • π)) (prev hz)

/-- In the quadratic polynomial of π, the nonconstant coefficient contributes
one extra power of π. Induction gives the converse congruence as well. -/
theorem quadNorm_displacement_dvd_iff (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (hτ : τ * τ = 1) (hne : τ ≠ 1) (g : G) (n : ℕ) :
    π ^ n ∣ g • quadNorm τ π - quadNorm τ π ↔
      π ^ n ∣ (g • π - π) * ((g * τ) • π - π) := by
  have htr : τ • (π + τ • π) = π + τ • π := by
    rw [smul_add, ← mul_smul, hτ, one_smul, add_comm]
  have hid : (g • π - π) * ((g * τ) • π - π) =
      g • quadNorm τ π - quadNorm τ π - π * (g • (π + τ • π) - (π + τ • π)) := by
    rw [quadNorm, smul_mul', smul_add, mul_smul]
    ring
  rw [hid]
  constructor
  · intro hp
    exact dvd_sub hp (dvd_mul_of_dvd_right (quadNorm_test hπ hr hG hτ hne g n hp htr) π)
  · intro hp
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih ((pow_dvd_pow π (Nat.le_succ _)).trans hp)
      have hterm := mul_dvd_mul (dvd_refl π) (quadNorm_test hπ hr hG hτ hne g n prev htr)
      rw [← pow_succ'] at hterm
      simpa only [sub_add_cancel] using dvd_add hp hterm

/-- Quadratic quotient formula in the original valuation. -/
theorem quadNorm_displacement_multiplicity (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (hτ : τ * τ = 1) (hne : τ ≠ 1) {g : G}
    (hg : g ≠ 1) (hgτ : g * τ ≠ 1) :
    multiplicity π (g • quadNorm τ π - quadNorm τ π) =
      multiplicity π (g • π - π) + multiplicity π ((g * τ) • π - π) := by
  have hfin : FiniteMultiplicity π ((g • π - π) * ((g * τ) • π - π)) :=
    hπ.prime.finiteMultiplicity_iff_ne_zero.mpr (mul_ne_zero
      (sub_ne_zero.mpr (mt (fixes_iff_one hπ hr hG g).mp hg))
      (sub_ne_zero.mpr (mt (fixes_iff_one hπ hr hG (g * τ)).mp hgτ)))
  rw [← multiplicity_mul hπ.prime hfin]
  apply multiplicity_eq_of_dvd_of_not_dvd
  · exact (quadNorm_displacement_dvd_iff hπ hr hG hτ hne g _).mpr (pow_multiplicity_dvd _ _)
  · rw [quadNorm_displacement_dvd_iff hπ hr hG hτ hne]
    exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)

end Swan.DVR
