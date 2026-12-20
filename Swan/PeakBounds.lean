module

public import Swan.NormBreak
public import Swan.NormIndex
public import Swan.Fractions
public import Swan.UnitLaw

/-!
# Conductors of a cyclic character and its square from norm groups

All unit levels are measured in the same top ring. A base level r
corresponds to divisibility by the uniformizer to the power 2^n * r.
The high square lift therefore needs an error of a full base level.
-/

@[expose] public section

noncomputable section
namespace Swan.PeakBounds

open Swan.Fractions Swan.NormBreak Swan.NormSquare

variable {R : Type*} [CommRing R]

/-- The top unit group of level l, embedded in the multiplicative group. -/
def W (π : R) (l : ℕ) : Subgroup (FractionRing R)ˣ :=
  (NormIndex.units π l).map (embed R)

/-- The base units of level r, measured in the top ring. -/
def U0 (γ : R ≃+* R) (π : R) (n r : ℕ) : Subgroup (FractionRing R)ˣ :=
  fixed (action R γ) 0 ⊓ W π (2 ^ n * r)

variable {γ : R ≃+* R} {π : R} {n a b E : ℕ}

theorem embed_fixed {x : Rˣ} :
    embed R x ∈ fixed (action R γ) 0 ↔ γ (x : R) = x := by
  rw [mem_fixed_zero, action_embed, (embed_injective R).eq_iff, Units.ext_iff, coe_unitAut]

theorem square_mem (hdiv : π ^ (2 ^ n * E) ∣ (2 : R))
    {x : (FractionRing R)ˣ} (hx : x ∈ U0 γ π n b) :
    x ^ 2 ∈ U0 γ π n (min (2 * b) (b + E)) := by
  obtain ⟨hf, y, hy, rfl⟩ := hx
  refine ⟨(fixed (action R γ) 0).pow_mem hf 2, y * y, ?_, by rw [map_mul, sq]⟩
  apply NormIndex.mem_units.mpr
  apply (pow_dvd_pow π ?_).trans (HasUnitBreak.square_mem hdiv y (NormIndex.mem_units.mp hy))
  apply le_min
  · rw [show 2 * (2 ^ n * b) = 2 ^ n * (2 * b) by ac_rfl]
    exact Nat.mul_le_mul_left _ (min_le_left _ _)
  · rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (min_le_right _ _)

private theorem square_iff (h : Input (action R γ) n) {i : ℕ} (hp : 0 < i) (hi : i ≤ n)
    {x : (FractionRing R)ˣ} (hx : x ∈ fixed (action R γ) 0) :
    x ^ 2 ∈ total (action R γ) i ↔ x ∈ total (action R γ) (i - 1) := by
  have hh := h.square_iff (i - 1) (by omega) x hx
  rwa [Nat.sub_add_cancel hp] at hh

/-- A non-norm for the preceding extension stays a non-norm after squaring. -/
theorem square_at (h : Input (action R γ) n) {i : ℕ} (hp : 0 < i) (hi : i ≤ n)
    (pa : Peak (U0 γ π n) (total (action R γ) i) a)
    (pb : Peak (U0 γ π n) (total (action R γ) (i - 1)) b)
    (hdiv : π ^ (2 ^ n * E) ∣ (2 : R)) :
    min (2 * b) (b + E) ≤ a := by
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨x, hx, hbad⟩ := pb.witness (Nat.pos_of_ne_zero hb)
  by_contra! hlt
  exact hbad ((square_iff h hp hi hx.1).mp (pa.above _ hlt (square_mem hdiv hx)))

theorem square (h : Input (action R γ) n) (hn : 0 < n)
    (pa : Peak (U0 γ π n) (total (action R γ) n) a)
    (pb : Peak (U0 γ π n) (total (action R γ) (n - 1)) b)
    (hdiv : π ^ (2 ^ n * E) ∣ (2 : R)) :
    min (2 * b) (b + E) ≤ a :=
  square_at h hn le_rfl pa pb hdiv

theorem charTwo_at (h : Input (action R γ) n) {i : ℕ} (hp : 0 < i) (hi : i ≤ n)
    (pa : Peak (U0 γ π n) (total (action R γ) i) a)
    (pb : Peak (U0 γ π n) (total (action R γ) (i - 1)) b)
    (htwo : (2 : R) = 0) : 2 * b ≤ a := by
  have hdiv : π ^ (2 ^ n * b) ∣ (2 : R) := by rw [htwo]; exact dvd_zero _
  simpa only [two_mul, min_self] using square_at h hp hi pa pb hdiv

theorem charTwo (h : Input (action R γ) n) (hn : 0 < n)
    (pa : Peak (U0 γ π n) (total (action R γ) n) a)
    (pb : Peak (U0 γ π n) (total (action R γ) (n - 1)) b)
    (htwo : (2 : R) = 0) : 2 * b ≤ a :=
  charTwo_at h hn le_rfl pa pb htwo

section Mixed

variable [IsDomain R] [IsLocalRing R]

/-- The correction w = (y - 1) / 2 is integral, is fixed by γ, and
has square deep enough to disappear modulo the next base level. -/
private theorem correction (hπ : Irreducible π)
    (hexact : ∃ u : Rˣ, (2 : R) = π ^ (2 ^ n * E) * (u : R))
    (hhigh : 2 * E < a) {y : Rˣ} (hf : γ (y : R) = y)
    (hy : π ^ (2 ^ n * a) ∣ (y : R) - 1) :
    ∃ w : R, γ w = w ∧ π ^ (2 ^ n * (a - E)) ∣ w ∧
      2 * w = (y : R) - 1 ∧ π ^ (2 ^ n * (a + 1)) ∣ w ^ 2 := by
  obtain ⟨u, hu⟩ := hexact
  obtain ⟨z, hz⟩ := hy
  let w := π ^ (2 ^ n * (a - E)) * ((↑(u⁻¹) : R) * z)
  have hw : π ^ (2 ^ n * (a - E)) ∣ w := ⟨_, rfl⟩
  have hlin : (2 : R) * w = (y : R) - 1 := by
    calc
      (2 : R) * w = π ^ (2 ^ n * E) * π ^ (2 ^ n * (a - E)) *
          ((u : R) * (↑(u⁻¹) : R)) * z := by rw [hu]; unfold w; ac_rfl
      _ = (y : R) - 1 := by
        rw [Units.mul_inv, mul_one, ← pow_add, ← Nat.mul_add,
          Nat.add_sub_of_le (by omega : E ≤ a), hz]
  refine ⟨w, ?_, hw, hlin, ?_⟩
  · have htwo : (2 : R) ≠ 0 := by
      rw [hu]
      exact mul_ne_zero (pow_ne_zero _ hπ.ne_zero) u.ne_zero
    apply mul_left_cancel₀ htwo
    conv_lhs => rw [← map_ofNat γ 2, ← map_mul]
    rw [hlin, map_sub, hf, map_one]
  · have hle : 2 ^ n * (a + 1) ≤ 2 ^ n * (a - E) * 2 := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    apply (pow_dvd_pow π hle).trans
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hw 2

theorem square_lift (hπ : Irreducible π)
    (hexact : ∃ u : Rˣ, (2 : R) = π ^ (2 ^ n * E) * (u : R))
    (hhigh : 2 * E < a) {y : (FractionRing R)ˣ} (hy : y ∈ U0 γ π n a) :
    ∃ x ∈ U0 γ π n (a - E), x ^ 2 / y ∈ U0 γ π n (a + 1) := by
  obtain ⟨hf, v, hv, rfl⟩ := hy
  obtain ⟨w, hfix, hw, hlin, herr⟩ :=
    correction hπ hexact hhigh (embed_fixed.mp hf) (NormIndex.mem_units.mp hv)
  have hp : π ∣ w := by
    have hpos : 0 < 2 ^ n * (a - E) := Nat.mul_pos (pow_pos (by decide) _) (by omega)
    simpa using (pow_dvd_pow π (show 1 ≤ 2 ^ n * (a - E) from hpos)).trans hw
  have hunit : IsUnit (1 + w) := by
    have hnu : -w ∈ nonunits R :=
      fun h => hπ.not_isUnit (isUnit_of_dvd_unit (dvd_neg.mpr hp) h)
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-w) hnu
  obtain ⟨x, hx⟩ := hunit
  have hfx : embed R x ∈ fixed (action R γ) 0 := by
    rw [embed_fixed, hx, map_add, map_one, hfix]
  refine ⟨embed R x, ⟨hfx, x, ?_, rfl⟩, ?_, x ^ 2 / v, ?_, by rw [map_div, map_pow]⟩
  · apply NormIndex.mem_units.mpr
    rwa [hx, add_sub_cancel_left]
  · exact (fixed (action R γ) 0).div_mem ((fixed (action R γ) 0).pow_mem hfx 2) hf
  · have hv' : (v : R) = 1 + 2 * w := by rw [hlin]; ring
    apply NormIndex.div_mem_units.mpr
    rw [sq, Units.val_mul, hx, hv',
      show (1 + w) * (1 + w) - (1 + 2 * w) = w ^ 2 by ring]
    exact herr

theorem high_at (h : Input (action R γ) n) {i : ℕ} (hp : 0 < i) (hi : i ≤ n)
    (pa : Peak (U0 γ π n) (total (action R γ) i) a)
    (pb : Peak (U0 γ π n) (total (action R γ) (i - 1)) b)
    (hπ : Irreducible π) (hexact : ∃ u : Rˣ, (2 : R) = π ^ (2 ^ n * E) * (u : R))
    (hhigh : 2 * E < a) : b = a - E := by
  have hd : π ^ (2 ^ n * E) ∣ (2 : R) := by
    obtain ⟨u, hu⟩ := hexact
    exact ⟨u, hu⟩
  have hs := square_at h hp hi pa pb hd
  apply le_antisymm
  · omega
  obtain ⟨y, hy, hbad⟩ := pa.witness (by omega)
  obtain ⟨x, hx, herr⟩ := square_lift hπ hexact hhigh hy
  by_contra! hlt
  have hx' := (square_iff h hp hi hx.1).mpr (pb.above _ hlt hx)
  have he := pa.above _ (Nat.lt_succ_self a) herr
  exact hbad (by simpa using (total (action R γ) i).div_mem hx' he)

theorem high (h : Input (action R γ) n) (hn : 0 < n)
    (pa : Peak (U0 γ π n) (total (action R γ) n) a)
    (pb : Peak (U0 γ π n) (total (action R γ) (n - 1)) b)
    (hπ : Irreducible π) (hexact : ∃ u : Rˣ, (2 : R) = π ^ (2 ^ n * E) * (u : R))
    (hhigh : 2 * E < a) : b = a - E :=
  high_at h hn le_rfl pa pb hπ hexact hhigh

end Mixed

section Upper

variable {s : ℕ → ℕ} {U : ℕ → ℕ → Subgroup (FractionRing R)ˣ}
    (q : Quadratic (action R γ) n s U) (hU : U 0 = U0 γ π n)
    (h : Input (action R γ) n)

include q hU h

theorem peak (i : ℕ) (hi : i ≤ n) :
    ∃ r : ℕ, (r : ℝ) = upper s i ∧ Peak (U0 γ π n) (total (action R γ) i) r := by
  rw [← hU]
  exact q.integral h i hi

/-- The scale is fixed by the top extension even at an intermediate
stage. The zero stage also covers the trivial character. -/
theorem upper_square_at (i : ℕ) (hi : i ≤ n) (hdiv : π ^ (2 ^ n * E) ∣ (2 : R)) :
    min (2 * upper s (i - 1)) (upper s (i - 1) + E) ≤ upper s i := by
  by_cases hz : i = 0
  · simp [hz]
  obtain ⟨a, ha, pa⟩ := peak q hU h i hi
  obtain ⟨b, hb, pb⟩ := peak q hU h (i - 1) ((Nat.sub_le _ _).trans hi)
  rw [← ha, ← hb]
  exact_mod_cast square_at h (Nat.pos_of_ne_zero hz) hi pa pb hdiv

theorem upper_charTwo_at (i : ℕ) (hi : i ≤ n) (htwo : (2 : R) = 0) :
    2 * upper s (i - 1) ≤ upper s i := by
  by_cases hz : i = 0
  · simp [hz]
  obtain ⟨a, ha, pa⟩ := peak q hU h i hi
  obtain ⟨b, hb, pb⟩ := peak q hU h (i - 1) ((Nat.sub_le _ _).trans hi)
  rw [← ha, ← hb]
  exact_mod_cast charTwo_at h (Nat.pos_of_ne_zero hz) hi pa pb htwo

theorem upper_high_at [IsDomain R] [IsLocalRing R] (i : ℕ) (hi : i ≤ n)
    (hπ : Irreducible π) (hexact : ∃ u : Rˣ, (2 : R) = π ^ (2 ^ n * E) * (u : R))
    (hhigh : 2 * (E : ℝ) < upper s i) :
    upper s (i - 1) = upper s i - E := by
  obtain ⟨a, ha, pa⟩ := peak q hU h i hi
  obtain ⟨b, hb, pb⟩ := peak q hU h (i - 1) ((Nat.sub_le _ _).trans hi)
  rw [← ha] at hhigh
  have hg : 2 * E < a := by exact_mod_cast hhigh
  have hp : 0 < i := by
    by_contra! hz
    rw [show i = 0 by omega, upper_zero] at ha
    have : a = 0 := by exact_mod_cast ha
    omega
  rw [← ha, ← hb, high_at h hp hi pa pb hπ hexact hg, Nat.cast_sub (by omega : E ≤ a)]

theorem upper_square (_hn : 0 < n) (hdiv : π ^ (2 ^ n * E) ∣ (2 : R)) :
    min (2 * upper s (n - 1)) (upper s (n - 1) + E) ≤ upper s n :=
  upper_square_at q hU h n le_rfl hdiv

theorem upper_charTwo (_hn : 0 < n) (htwo : (2 : R) = 0) : 2 * upper s (n - 1) ≤ upper s n :=
  upper_charTwo_at q hU h n le_rfl htwo

theorem upper_high (_hn : 0 < n) [IsDomain R] [IsLocalRing R] (hπ : Irreducible π)
    (hexact : ∃ u : Rˣ, (2 : R) = π ^ (2 ^ n * E) * (u : R))
    (hhigh : 2 * (E : ℝ) < upper s n) :
    upper s (n - 1) = upper s n - E :=
  upper_high_at q hU h n le_rfl hπ hexact hhigh

end Upper

end Swan.PeakBounds
