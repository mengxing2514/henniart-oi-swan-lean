module

public import Swan.QuadQuotient
public import Swan.UnitLift

/-!
# The three ranges of a quadratic norm

All powers of π refer to the original ring. A fixed element at base level
r has depth at least 2r here. The ratio 1 + d = τπ / π gives the exact
identity N(1 + cd) - 1 = (c² - c) N(d) for fixed c.
-/

@[expose] public section

noncomputable section
namespace Swan.DVR

open IsLocalRing

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]
  {τ : G} {π d x y c : R} {s l r : ℕ}

/-- A choice of the displacement ratio at the quadratic lower break s. -/
structure QuadParameter (π : R) (τ : G) (s : ℕ) (d : R) : Prop where
  invol : τ * τ = 1
  displacement : τ • π = π * (1 + d)
  depth : π ^ s ∣ d
  exactDepth : ¬ π ^ (s + 1) ∣ d

theorem exists_quadParameter (hτ : τ * τ = 1)
    (hd : π ^ (s + 1) ∣ τ • π - π) (hn : ¬ π ^ (s + 2) ∣ τ • π - π) :
    ∃ d : R, QuadParameter π τ s d := by
  obtain ⟨a, ha⟩ := hd
  rw [pow_succ', mul_assoc] at ha
  refine ⟨π ^ s * a, hτ, ?_, dvd_mul_right _ _, ?_⟩
  · rw [sub_eq_iff_eq_add.mp ha]
    ring
  · intro h
    apply hn
    rw [ha, pow_succ']
    exact mul_dvd_mul (dvd_refl _) h

private theorem norm_dvd_of_dvd (τ : G) (h : x ∣ y) : quadNorm τ x ∣ quadNorm τ y := by
  obtain ⟨a, rfl⟩ := h
  rw [quadNorm, quadNorm, smul_mul']
  exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- The valuation of a fixed element cannot be odd. -/
theorem fixed_even [CharP (ResidueField R) 2] [Finite (ResidueField R)]
    [FaithfulSMul G R] (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (hτ : τ * τ = 1) (hne : τ ≠ 1) (hf : τ • x = x) {n : ℕ}
    (hd : π ^ (2 * n + 1) ∣ x) : π ^ (2 * (n + 1)) ∣ x := by
  have h₀ := quadNorm_pow_dvd_iff hπ hr τ n (π ^ (2 * n))
  have h₁ : quadNorm τ π ^ n * π ∣ x := by
    rw [pow_succ] at hd
    exact (mul_dvd_mul (h₀.mpr (dvd_refl _)) (dvd_refl π)).trans hd
  obtain ⟨a, rfl⟩ := h₁
  rw [mul_assoc] at hf ⊢
  have hfix : τ • (π * a) = π * a := by
    apply mul_left_cancel₀ (pow_ne_zero n (quadNorm_ne_zero τ hπ.ne_zero))
    rw [smul_mul', smul_pow', quadNorm_fixed hτ] at hf
    exact hf
  rw [← quadNorm_pow_dvd_iff hπ hr τ, pow_succ]
  exact mul_dvd_mul (dvd_refl _) (fixed_dvd_quadNorm hπ hr hG hne hfix (dvd_mul_right _ _))

namespace QuadParameter

variable (q : QuadParameter π τ s d)
include q

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem ne_zero : d ≠ 0 := by
  intro h
  apply q.exactDepth
  rw [h]
  exact dvd_zero _

omit [IsDiscreteValuationRing R] in
theorem ne_one (hπ : Irreducible π) : τ ≠ 1 := by
  intro h
  have he := q.displacement
  rw [h, one_smul, mul_add, mul_one] at he
  exact (mul_ne_zero hπ.ne_zero q.ne_zero) (add_left_cancel (he.symm.trans (add_zero π).symm))

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem shift_depth : π ^ (s + 1) ∣ τ • π - π := by
  rw [q.displacement, mul_add, mul_one, add_sub_cancel_left, pow_succ']
  exact mul_dvd_mul (dvd_refl _) q.depth

theorem dvd_iff (hπ : Irreducible π) (x : R) : d ∣ x ↔ π ^ s ∣ x := by
  refine ⟨q.depth.trans, fun h => Dvd.dvd.trans ?_ h⟩
  obtain ⟨a, ha⟩ := q.depth
  have hu : IsUnit a := by
    rw [← residue_ne_zero_iff_isUnit]
    intro hz
    apply q.exactDepth
    rw [ha, pow_succ]
    exact mul_dvd_mul (dvd_refl _) ((residue_zero_iff hπ _).mp hz)
  rw [ha]
  simpa using mul_dvd_mul (dvd_refl (π ^ s)) (hu.dvd : a ∣ 1)

theorem normD_dvd_iff (hπ : Irreducible π) (hr : TrivialResidue G R) (x : R) :
    quadNorm τ d ∣ x ↔ π ^ (2 * s) ∣ x := by
  have hpow : quadNorm τ (π ^ s) = quadNorm τ π ^ s := by
    rw [quadNorm, quadNorm, smul_pow', mul_pow]
  rw [← quadNorm_pow_dvd_iff hπ hr τ, ← hpow]
  exact ⟨(norm_dvd_of_dvd τ q.depth).trans,
    (norm_dvd_of_dvd τ ((q.dvd_iff hπ _).mpr (dvd_refl _))).trans⟩

omit [IsDiscreteValuationRing R] in
theorem norm_one (hπ : Irreducible π) : quadNorm τ (1 + d) = 1 := by
  apply mul_left_cancel₀ hπ.ne_zero
  rw [quadNorm, ← mul_assoc, ← q.displacement, ← smul_mul', ← q.displacement,
    ← mul_smul, q.invol, one_smul, mul_one]

omit [IsDiscreteValuationRing R] in
theorem trace_eq (hπ : Irreducible π) : d + τ • d = -(quadNorm τ d) := by
  have h := q.norm_one hπ
  rw [quadNorm, smul_add, smul_one] at h
  rw [quadNorm, show d + τ • d = (1 + d) * (1 + τ • d) - 1 - d * (τ • d) by ring,
    h, sub_self, zero_sub]

omit [IsDiscreteValuationRing R] in
private theorem norm_error (hπ : Irreducible π) (c : R) :
    quadNorm τ (1 + c * d) - 1 - (c ^ 2 - c) * quadNorm τ d =
      (τ • c - c) * (τ • d) * (1 + c * d) := by
  have ht : d + τ • d = -(d * (τ • d)) := q.trace_eq hπ
  rw [quadNorm, quadNorm, smul_add, smul_one, smul_mul']
  calc
    _ = (τ • c - c) * (τ • d) * (1 + c * d) + c * (d + τ • d + d * (τ • d)) := by ring
    _ = _ := by rw [ht, neg_add_cancel, mul_zero, add_zero]

omit [IsDiscreteValuationRing R] in
theorem norm_linear (hπ : Irreducible π) (hc : τ • c = c) :
    quadNorm τ (1 + c * d) - 1 = (c ^ 2 - c) * quadNorm τ d := by
  rw [← sub_eq_zero, q.norm_error hπ, hc, sub_self, zero_mul, zero_mul]

/-- Division by -d gives a preimage under the trace. The divisibility
assumption keeps this construction inside the valuation ring. -/
theorem trace_lift (hπ : Irreducible π) (hf : τ • y = y) (hy : π ^ (l + s) ∣ y) :
    ∃ x : R, π ^ l ∣ x ∧ x + τ • x = y := by
  have hd : d * π ^ l ∣ -y := by
    rw [dvd_neg]
    apply (mul_dvd_mul ((q.dvd_iff hπ _).mpr (dvd_refl _)) (dvd_refl _)).trans
    rw [← pow_add, Nat.add_comm]
    exact hy
  obtain ⟨a, ha⟩ := hd
  let x := π ^ l * a
  have he : d * x = -y := by rw [← mul_assoc, ← ha]
  have he' : (τ • d) * (τ • x) = -y := by rw [← smul_mul', he, smul_neg, hf]
  refine ⟨x, dvd_mul_right _ _, ?_⟩
  apply mul_left_cancel₀ (quadNorm_ne_zero τ q.ne_zero)
  calc
    _ = (d * x) * (τ • d) + ((τ • d) * (τ • x)) * d := by unfold quadNorm; ring
    _ = -y * (d + τ • d) := by rw [he, he']; ring
    _ = _ := by rw [q.trace_eq hπ]; ring

/-- Above the break, the small Artin–Schreier root gives an exact lift. -/
theorem high_lift [HenselianRing R (maximalIdeal R)]
    (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hl : s < r) (hf : τ • y = y) (hy : π ^ (2 * r) ∣ y - 1) :
    ∃ x : R, π ^ (2 * r - s) ∣ x - 1 ∧ quadNorm τ x = y := by
  have hd : quadNorm τ d ∣ π ^ (2 * s) := (q.normD_dvd_iff hπ hr _).mpr (dvd_refl _)
  have ht : quadNorm τ d * π ^ (2 * r - 2 * s) ∣ y - 1 := by
    apply (mul_dvd_mul hd (dvd_refl _)).trans
    rw [← pow_add, Nat.add_sub_of_le (by omega : 2 * s ≤ 2 * r)]
    exact hy
  obtain ⟨a, ha⟩ := ht
  rw [mul_assoc] at ha
  let t := π ^ (2 * r - 2 * s) * a
  have htfix : τ • t = t := by
    apply mul_left_cancel₀ (quadNorm_ne_zero τ q.ne_zero)
    rw [← quadNorm_fixed q.invol d, ← smul_mul']
    change τ • (quadNorm τ d * t) = τ • quadNorm τ d * t
    rw [quadNorm_fixed q.invol, show quadNorm τ d * t = y - 1 from ha.symm,
      smul_sub, hf, smul_one]
  have ht' : π ^ (2 * r - 2 * s) ∣ t := dvd_mul_right _ _
  have hp : π ∣ t := (dvd_pow_self π (by omega : 2 * r - 2 * s ≠ 0)).trans ht'
  obtain ⟨c, hc, he, hdepth⟩ := fixed_artinSchreier_smul hπ τ htfix hp
  refine ⟨1 + c * d, ?_, ?_⟩
  · rw [add_sub_cancel_left, show 2 * r - s = 2 * r - 2 * s + s by omega, pow_add]
    exact mul_dvd_mul (hdepth _ ht') q.depth
  · rw [← sub_add_cancel (quadNorm τ (1 + c * d)) 1, q.norm_linear hπ hc, he, mul_comm,
      show quadNorm τ d * t = y - 1 from ha.symm, sub_add_cancel]

variable [CharP (ResidueField R) 2] [Finite (ResidueField R)]

omit [Finite (ResidueField R)] in
theorem pos (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    0 < s := by
  by_contra! ht
  have h := wild hπ hr hG τ
  rw [q.displacement, mul_add, mul_one, add_sub_cancel_left, pow_two] at h
  apply q.exactDepth
  rw [show s = 0 by omega, zero_add, pow_one]
  exact (mul_dvd_mul_iff_left hπ.ne_zero).mp h

/-- Tr(d) and τd - d both have depth at least 2s. Cancel d to bound 2. -/
theorem pow_dvd_two (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    π ^ s ∣ (2 : R) := by
  have ht : π ^ (2 * s) ∣ d + τ • d := by
    rw [q.trace_eq hπ, dvd_neg]
    exact (q.normD_dvd_iff hπ hr _).mp (dvd_refl _)
  have hd : π ^ (s + s) ∣ τ • d - d :=
    (lower hπ hr hG).shift (n := s) (a := s) q.shift_depth q.depth
  rw [two_mul] at ht
  have h : π ^ (s + s) ∣ (2 : R) * d := by
    rw [show (2 : R) * d = (d + τ • d) - (τ • d - d) by ring]
    exact dvd_sub ht hd
  rw [pow_add] at h
  apply (mul_dvd_mul_iff_right (pow_ne_zero s hπ.ne_zero)).mp
  exact h.trans (mul_dvd_mul (dvd_refl _) ((q.dvd_iff hπ _).mpr (dvd_refl _)))

theorem trace_dvd (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (hx : π ^ l ∣ x) : π ^ (l + s) ∣ x + τ • x := by
  have hd : π ^ (s + l) ∣ τ • x - x :=
    (lower hπ hr hG).shift (n := s) (a := l) q.shift_depth hx
  rw [Nat.add_comm l s, show x + τ • x = (τ • x - x) + 2 * x by ring]
  refine dvd_add hd ?_
  rw [pow_add]
  exact mul_dvd_mul (q.pow_dvd_two hπ hr hG) hx

/-- The trace ideal in the fixed ring, with depth measured upstairs. -/
theorem trace_iff (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    (∃ x : R, π ^ l ∣ x ∧ x + τ • x = y) ↔ τ • y = y ∧ π ^ (l + s) ∣ y := by
  refine ⟨?_, fun h => q.trace_lift hπ h.1 h.2⟩
  rintro ⟨x, hx, rfl⟩
  refine ⟨?_, q.trace_dvd hπ hr hG hx⟩
  rw [smul_add, ← mul_smul, q.invol, one_smul, add_comm]

/-- The error term contains an extra factor of π for every coefficient c. -/
theorem critical (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (c : R) : π ^ (2 * s + 1) ∣ quadNorm τ (1 + c * d) - 1 - (c ^ 2 - c) * quadNorm τ d := by
  have hd : π ^ s ∣ τ • d := (lower hπ hr hG).preserves τ q.depth
  have hc : π ^ (s + 1) ∣ τ • c - c := (lower hπ hr hG).test τ s q.shift_depth c
  rw [q.norm_error hπ, show 2 * s + 1 = s + 1 + s by omega, pow_add]
  exact dvd_mul_of_dvd_left (mul_dvd_mul hc hd) _

/-- Below the break only the square contributes to the leading term. -/
theorem low_square (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (hl : l < s) (hy : π ^ l ∣ y - 1) :
    π ^ (2 * l + 1) ∣ quadNorm τ y - 1 - (y - 1) ^ 2 := by
  have hd : π ^ (s + l) ∣ τ • (y - 1) - (y - 1) :=
    (lower hπ hr hG).shift (n := s) (a := l) q.shift_depth hy
  rw [show quadNorm τ y - 1 - (y - 1) ^ 2 =
    (y - 1 + τ • (y - 1)) + (y - 1) * (τ • (y - 1) - (y - 1)) by
      rw [quadNorm, smul_sub, smul_one]
      ring]
  exact dvd_add ((pow_dvd_pow π (by omega : 2 * l + 1 ≤ l + s)).trans
      (q.trace_dvd hπ hr hG hy))
    (dvd_mul_of_dvd_right ((pow_dvd_pow π (by omega : 2 * l + 1 ≤ s + l)).trans hd) _)

/-- Through the break, a norm at level l must come from level l. -/
theorem low_inverse (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (hl : l ≤ s) (hy : π ^ (2 * l) ∣ quadNorm τ y - 1) : π ^ l ∣ y - 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hN := (pow_dvd_pow π (by omega : 2 * l + 1 ≤ 2 * (l + 1))).trans hy
    have hx := ih (by omega) ((pow_dvd_pow π (by omega : 2 * l ≤ 2 * l + 1)).trans hN)
    have he := q.low_square hπ hr hG (by omega : l < s) hx
    have hs : π ^ (2 * l + 1) ∣ (y - 1) ^ 2 := by
      simpa only [sub_sub_cancel] using dvd_sub hN he
    obtain ⟨a, ha⟩ := hx
    rw [ha, mul_pow, ← pow_mul, Nat.mul_comm l 2, pow_succ] at hs
    rw [ha, pow_succ]
    exact mul_dvd_mul (dvd_refl _)
      (hπ.prime.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)).mp hs))

/-- The preimage of each base level through the break is exactly the
corresponding upstairs level. -/
theorem low_iff (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (hl : l ≤ s) : π ^ (2 * l) ∣ quadNorm τ y - 1 ↔ π ^ l ∣ y - 1 := by
  refine ⟨q.low_inverse hπ hr hG hl, fun hy => ?_⟩
  have hd : π ^ l ∣ τ • (y - 1) := (lower hπ hr hG).preserves τ hy
  rw [show quadNorm τ y - 1 = (y - 1 + τ • (y - 1)) + (y - 1) * (τ • (y - 1)) by
    rw [quadNorm, smul_sub, smul_one]
    ring]
  refine dvd_add ((pow_dvd_pow π (by omega : 2 * l ≤ l + s)).trans
    (q.trace_dvd hπ hr hG hy)) ?_
  rw [two_mul, pow_add]
  exact mul_dvd_mul hy hd

omit q in
/-- Above the break the quadratic term vanishes on the graded quotient. -/
theorem high_trace (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (hl : s < r) (hx : π ^ (2 * r - s) ∣ x) :
    π ^ (2 * (r + 1)) ∣ quadNorm τ (1 + x) - 1 - (x + τ • x) := by
  have hx' := (pow_dvd_pow π (by omega : r + 1 ≤ 2 * r - s)).trans hx
  have hd : π ^ (r + 1) ∣ τ • x := (lower hπ hr hG).preserves τ hx'
  rw [show quadNorm τ (1 + x) - 1 - (x + τ • x) = x * (τ • x) by
    rw [quadNorm, smul_add, smul_one]
    ring, two_mul, pow_add]
  exact mul_dvd_mul hx' hd

/-- Surjectivity on the high graded quotients needs no completeness hypothesis. -/
theorem high_lead_lift (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (hl : s < r) (hf : τ • y = y) (hy : π ^ (2 * r) ∣ y - 1) :
    ∃ x : R, π ^ (2 * r - s) ∣ x - 1 ∧ π ^ (2 * (r + 1)) ∣ quadNorm τ x - y := by
  have hf' : τ • (y - 1) = y - 1 := by rw [smul_sub, hf, smul_one]
  have hy' : π ^ (2 * r - s + s) ∣ y - 1 := by
    rw [Nat.sub_add_cancel (by omega : s ≤ 2 * r)]
    exact hy
  obtain ⟨x, hx, he⟩ := q.trace_lift hπ hf' hy'
  refine ⟨1 + x, by rwa [add_sub_cancel_left], ?_⟩
  simpa only [he, sub_sub_sub_cancel_right] using high_trace (τ := τ) hπ hr hG hl hx

variable [FaithfulSMul G R]

/-- Every low target can be matched through the next base level, including l = 0. -/
theorem low_lift (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (hl : l < s) (hf : τ • y = y) (hy : π ^ (2 * l) ∣ y - 1) :
    ∃ x : R, π ^ l ∣ x - 1 ∧ π ^ (2 * (l + 1)) ∣ quadNorm τ x - y := by
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := residue_squares hπ a
  let x := 1 + π ^ l * b
  have hx : x - 1 = π ^ l * b := add_sub_cancel_left _ _
  have hx' : π ^ l ∣ x - 1 := ⟨_, hx⟩
  refine ⟨x, hx', fixed_even hπ hr hG q.invol (q.ne_one hπ) ?_ ?_⟩
  · rw [smul_sub, quadNorm_fixed q.invol, hf]
  · have he : π ^ (2 * l + 1) ∣ y - 1 - (x - 1) ^ 2 := by
      rw [ha, hx, mul_pow, ← pow_mul, Nat.mul_comm l 2, ← mul_sub, pow_succ]
      exact mul_dvd_mul (dvd_refl _) hb
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (q.low_square hπ hr hG hl hx') he

private theorem fixed_ceil (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (hf : τ • y = y) (h : π ^ l ∣ y) :
    π ^ (2 * ((l + 1) / 2)) ∣ y := by
  by_cases he : 2 * ((l + 1) / 2) ≤ l
  · exact (pow_dvd_pow π he).trans h
  rw [show (l + 1) / 2 = l / 2 + 1 by omega]
  exact fixed_even hπ hr hG q.invol (q.ne_one hπ) hf
    ((pow_dvd_pow π (by omega : 2 * (l / 2) + 1 ≤ l)).trans h)

/-- Express the trace ideal with the base uniformizer N(π). -/
theorem trace_ideal_iff (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    (∃ x : R, π ^ l ∣ x ∧ x + τ • x = y) ↔
      τ • y = y ∧ quadNorm τ π ^ ((l + s + 1) / 2) ∣ y := by
  rw [q.trace_iff hπ hr hG, quadNorm_pow_dvd_iff hπ hr]
  exact ⟨fun h => ⟨h.1, q.fixed_ceil hπ hr hG h.1 h.2⟩,
    fun h => ⟨h.1, (pow_dvd_pow π (by omega : l + s ≤ 2 * ((l + s + 1) / 2))).trans h.2⟩⟩

/-- At and above the break the trace controls the depth. Fixedness rounds
an odd lower bound up to the next even number. -/
theorem high_down (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (hl : s ≤ l) (hx : π ^ l ∣ x - 1) :
    π ^ (2 * ((l + s + 1) / 2)) ∣ quadNorm τ x - 1 := by
  have hd : π ^ l ∣ τ • (x - 1) := (lower hπ hr hG).preserves τ hx
  have h : π ^ (l + s) ∣ quadNorm τ x - 1 := by
    rw [show quadNorm τ x - 1 = (x - 1 + τ • (x - 1)) + (x - 1) * (τ • (x - 1)) by
      rw [quadNorm, smul_sub, smul_one]
      ring]
    refine dvd_add (q.trace_dvd hπ hr hG hx) ?_
    rw [pow_add]
    exact mul_dvd_mul hx ((pow_dvd_pow π hl).trans hd)
  exact q.fixed_ceil hπ hr hG (by rw [smul_sub, quadNorm_fixed q.invol, smul_one]) h

end QuadParameter
end Swan.DVR
