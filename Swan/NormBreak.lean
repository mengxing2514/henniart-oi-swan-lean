module

public import Swan.NormSquare
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Last non-norm levels in a tower of quadratic extensions

The argument uses only unit filtrations and multiplicative maps. A high
unit maps into a layer above a real linear bound. Conversely every unit
strictly above the upper break has a lift above the inverse linear bound.
One witness for the top quadratic step therefore proves integrality of
the new upper break, without counting all norm indices.
-/

@[expose] public section

noncomputable section
namespace Swan.NormBreak

/-- Lower breaks are numbered from 1, with s 0 = 0. -/
def upper (s : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, ((s (j + 1) : ℝ) - s j) / (2 : ℝ) ^ j

@[simp] theorem upper_zero (s : ℕ → ℕ) : upper s 0 = 0 := by simp [upper]

theorem upper_succ (s : ℕ → ℕ) (i : ℕ) :
    upper s (i + 1) = upper s i + ((s (i + 1) : ℝ) - s i) / 2 ^ i := by
  rw [upper, Finset.sum_range_succ, upper]

theorem jump (s : ℕ → ℕ) (i : ℕ) :
    (2 : ℝ) ^ i * (upper s (i + 1) - upper s i) = (s (i + 1) : ℝ) - s i := by
  rw [upper_succ, add_sub_cancel_left, mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]

theorem upper_lt (s : ℕ → ℕ) {i : ℕ} (hi : s i < s (i + 1)) :
    upper s i < upper s (i + 1) := by
  rw [upper_succ, lt_add_iff_pos_right]
  exact div_pos (sub_pos.mpr (Nat.cast_lt.mpr hi)) (pow_pos (by norm_num) i)

theorem jump_dvd {s : ℕ → ℕ} {i a b : ℕ} (hs : s i < s (i + 1))
    (ha : (a : ℝ) = upper s i) (hb : (b : ℝ) = upper s (i + 1)) :
    2 ^ i ∣ s (i + 1) - s i := by
  have hab : a < b := by
    have h := upper_lt s hs
    rw [← ha, ← hb] at h
    exact_mod_cast h
  refine ⟨b - a, ?_⟩
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_sub hs.le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hab.le,
    ha, hb, jump]

variable {A : Type*} [Group A]

/-- A is the multiplicative group of the top field. All subgroups below
are taken in A, including the unit subgroups of intermediate fields. -/
structure Peak (U : ℕ → Subgroup A) (N : Subgroup A) (a : ℕ) : Prop where
  above : ∀ r, a < r → U r ≤ N
  witness : 0 < a → ∃ x ∈ U a, x ∉ N

theorem Peak.iff_lt {U : ℕ → Subgroup A} {N : Subgroup A} {a : ℕ}
    (p : Peak U N a) (ha : Antitone U) {r : ℕ} (hr : 0 < r) :
    U r ≤ N ↔ a < r := by
  refine ⟨?_, p.above r⟩
  intro h
  by_contra! hle
  obtain ⟨x, hx, hn⟩ := p.witness (lt_of_lt_of_le hr hle)
  exact hn (h (ha hle hx))

/-- T i is the norm down to the base. M i is the norm from stage i+1 to
stage i. The last two fields concern just a single quadratic step. -/
structure Tower (n : ℕ) (s : ℕ → ℕ) (U : ℕ → ℕ → Subgroup A)
    (T M : ℕ → A →* A) : Prop where
  start : s 0 = 0
  strict : ∀ i, i < n → s i < s (i + 1)
  identity : T 0 = MonoidHom.id A
  compose : ∀ i, i < n → T (i + 1) = (T i).comp (M i)
  down : ∀ i, i < n → ∀ l, s (i + 1) ≤ l →
    (U (i + 1) l).map (M i) ≤ U i ((l + s (i + 1) + 1) / 2)
  up : ∀ i, i < n → ∀ r, s (i + 1) < r →
    U i r ≤ (U (i + 1) (2 * r - s (i + 1))).map (M i)

/-- Beyond the last break, the change of numbering has slope 2^i in
the direction from the base to the top. At an integral base level the
inverse change of numbering gives an exact norm equality. -/
structure Slope (s : ℕ → ℕ) (U : ℕ → ℕ → Subgroup A)
    (T : ℕ → A →* A) (i : ℕ) : Prop where
  down : ∀ l, s i ≤ l → ∃ r : ℕ,
    (l : ℝ) - s i ≤ 2 ^ i * ((r : ℝ) - upper s i) ∧ (U i l).map (T i) ≤ U 0 r
  up : ∀ r : ℕ, upper s i < (r : ℝ) → ∃ l : ℕ,
    2 ^ i * ((r : ℝ) - upper s i) = (l : ℝ) - s i ∧ (U i l).map (T i) = U 0 r

/-- The same equality holds throughout the interval of integral source
levels that round up to r. -/
theorem Slope.image {s : ℕ → ℕ} {U : ℕ → ℕ → Subgroup A} {T : ℕ → A →* A}
    {i l r : ℕ} (h : Slope s U T i) (h₀ : Antitone (U 0)) (hi : Antitone (U i))
    (hl : s i ≤ l) (hr : upper s i < (r : ℝ))
    (hlo : 2 ^ i * ((r : ℝ) - 1 - upper s i) < (l : ℝ) - s i)
    (hhi : (l : ℝ) - s i ≤ 2 ^ i * ((r : ℝ) - upper s i)) :
    (U i l).map (T i) = U 0 r := by
  obtain ⟨a, ha, haU⟩ := h.down l hl
  obtain ⟨b, hb, hbU⟩ := h.up r hr
  apply le_antisymm
  · have hra : r ≤ a := by
      by_contra! hlt
      have hle : (a : ℝ) + 1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hmul := mul_le_mul_of_nonneg_left
        (sub_le_sub_right (show (a : ℝ) ≤ r - 1 by linarith only [hle]) (upper s i))
        (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) i)
      exact (not_lt_of_ge (ha.trans hmul)) hlo
    exact haU.trans (h₀ hra)
  · have hlb : l ≤ b := by
      have hle : (l : ℝ) ≤ b := by linarith only [hhi, hb]
      exact_mod_cast hle
    rw [← hbU]
    exact Subgroup.map_mono (hi hlb)

namespace Tower

variable {n : ℕ} {s : ℕ → ℕ} {U : ℕ → ℕ → Subgroup A} {T M : ℕ → A →* A}

/-- At the inverse image of an integral level, the ceiling in the
quadratic containment gives back the original level. -/
theorem step_eq (t : Tower n s U T M) {i : ℕ} (hi : i < n)
    {r : ℕ} (hr : s (i + 1) < r) :
    (U (i + 1) (2 * r - s (i + 1))).map (M i) = U i r := by
  refine le_antisymm ?_ (t.up i hi r hr)
  have hd := t.down i hi (2 * r - s (i + 1)) (by omega)
  rwa [show (2 * r - s (i + 1) + s (i + 1) + 1) / 2 = r by omega] at hd

private theorem next (t : Tower n s U T M) {i : ℕ} (hi : i < n)
    (h : Slope s U T i) : Slope s U T (i + 1) := by
  have hj := jump s i
  have hs := (t.strict i hi).le
  constructor
  · intro l hl
    let m := (l + s (i + 1) + 1) / 2
    have hm : s (i + 1) ≤ m := by unfold m; omega
    have hceil : (l : ℝ) + s (i + 1) ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show l + s (i + 1) ≤ 2 * m by unfold m; omega)
    obtain ⟨r, hr, hrU⟩ := h.down m (hs.trans hm)
    refine ⟨r, ?_, ?_⟩
    · rw [pow_succ]
      linarith only [hj, hceil, hr]
    · rw [t.compose i hi, ← Subgroup.map_map]
      exact (Subgroup.map_mono (t.down i hi l hl)).trans hrU
  · intro r hr
    obtain ⟨m, hm, hmU⟩ := h.up r ((upper_lt s (t.strict i hi)).trans hr)
    have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hr (upper s i))
      (pow_pos (show (0 : ℝ) < 2 by norm_num) i)
    have hgt : s (i + 1) < m := by
      have h' : (s (i + 1) : ℝ) < m := by linarith only [hj, hm, hmul]
      exact_mod_cast h'
    refine ⟨2 * m - s (i + 1), ?_, ?_⟩
    · rw [Nat.cast_sub (by omega : s (i + 1) ≤ 2 * m), Nat.cast_mul,
        Nat.cast_ofNat, pow_succ]
      linarith only [hj, hm]
    · rw [t.compose i hi, ← Subgroup.map_map, t.step_eq hi hgt, hmU]

theorem slope (t : Tower n s U T M) (i : ℕ) (hi : i ≤ n) : Slope s U T i := by
  induction i with
  | zero =>
    constructor
    · intro l _
      exact ⟨l, by simp [t.start], by simp [t.identity]⟩
    · intro r _
      exact ⟨r, by simp [t.start], by simp [t.identity]⟩
  | succ i ih => exact t.next hi (ih (Nat.le_of_succ_le hi))

/-- D i is the multiplicative group at stage i. No normality or index
formula is needed for this conclusion about the total norm image. -/
theorem above (t : Tower n s U T M) {D : ℕ → Subgroup A}
    (hU : ∀ i, i ≤ n → ∀ l, U i l ≤ D i) (i : ℕ) (hi : i ≤ n)
    {r : ℕ} (hr : upper s i < (r : ℝ)) : U 0 r ≤ (D i).map (T i) := by
  obtain ⟨l, _, hl⟩ := (t.slope i hi).up r hr
  exact hl.ge.trans (Subgroup.map_mono (hU i hi l))

/-- The image of a witness from the top quadratic step is still a
non-norm. Its integral level must be exactly the new upper break. -/
theorem integral (t : Tower n s U T M) {D : ℕ → Subgroup A}
    (hU : ∀ i, i ≤ n → ∀ l, U i l ≤ D i)
    (bad : ∀ i, i < n → ∃ y ∈ U i (s (i + 1)), y ∉ (D (i + 1)).map (M i))
    (descend : ∀ i, i < n → ∀ y ∈ D i,
      T i y ∈ (D (i + 1)).map (T (i + 1)) → y ∈ (D (i + 1)).map (M i))
    (i : ℕ) (hi : i ≤ n) :
    ∃ a : ℕ, (a : ℝ) = upper s i ∧ Peak (U 0) ((D i).map (T i)) a := by
  have hpeak (a : ℕ) (he : (a : ℝ) = upper s i) :
      ∀ r, a < r → U 0 r ≤ (D i).map (T i) := by
    intro r hr
    exact t.above hU i hi (he ▸ (Nat.cast_lt.mpr hr : (a : ℝ) < r))
  cases i with
  | zero =>
    have he : ((0 : ℕ) : ℝ) = upper s 0 := by simp
    exact ⟨0, he, hpeak 0 he, fun h => (Nat.lt_irrefl _ h).elim⟩
  | succ i =>
    have hi' : i ≤ n := Nat.le_of_succ_le hi
    obtain ⟨r, hr, hrU⟩ := (t.slope i hi').down _ (t.strict i hi).le
    obtain ⟨y, hy, hn⟩ := bad i hi
    have hy' : T i y ∈ U 0 r := hrU ⟨y, hy, rfl⟩
    have hn' : T i y ∉ (D (i + 1)).map (T (i + 1)) :=
      fun hm => hn (descend i hi y (hU i hi' _ hy) hm)
    have hle : upper s (i + 1) ≤ (r : ℝ) := by
      have hp : (0 : ℝ) < 2 ^ i := pow_pos (by norm_num) i
      apply le_of_mul_le_mul_left _ hp
      linarith only [jump s i, hr]
    have he : (r : ℝ) = upper s (i + 1) :=
      hle.antisymm' (le_of_not_gt fun hlt => hn' (t.above hU (i + 1) hi hlt hy'))
    exact ⟨r, he, hpeak r he, fun _ => ⟨T i y, hy', hn'⟩⟩

end Tower

open Swan.NormSquare

variable {B : Type*} [CommGroup B]

/-- Local data at the quadratic steps of a cyclic tower. The norm
composition and the injection on norm quotients come from the action
of the generator on the common ambient group. -/
structure Quadratic (σ : B ≃* B) (n : ℕ) (s : ℕ → ℕ) (U : ℕ → ℕ → Subgroup B) : Prop where
  start : s 0 = 0
  strict : ∀ i, i < n → s i < s (i + 1)
  units : ∀ i, i ≤ n → ∀ l, U i l ≤ fixed σ i
  down : ∀ i, i < n → ∀ l, s (i + 1) ≤ l →
    (U (i + 1) l).map (M σ i) ≤ U i ((l + s (i + 1) + 1) / 2)
  up : ∀ i, i < n → ∀ r, s (i + 1) < r →
    U i r ≤ (U (i + 1) (2 * r - s (i + 1))).map (M σ i)
  bad : ∀ i, i < n → ∃ y ∈ U i (s (i + 1)), y ∉ rel σ i

namespace Quadratic

variable {σ : B ≃* B} {n : ℕ} {s : ℕ → ℕ} {U : ℕ → ℕ → Subgroup B}

theorem tower (q : Quadratic σ n s U) : Tower n s U (T σ) (M σ) where
  start := q.start
  strict := q.strict
  identity := T_zero σ
  compose := fun i _ => T_succ σ i
  down := q.down
  up := q.up

/-- Integrality only requires the relative coset bound and Hilbert 90
over the base for the stages strictly below the top. -/
theorem integral_of_two (q : Quadratic σ n s U)
    (two : ∀ i, i < n → Two σ i) (h90 : ∀ i, i < n → Hilbert σ i)
    (i : ℕ) (hi : i ≤ n) :
    ∃ a : ℕ, (a : ℝ) = upper s i ∧ Peak (U 0) (total σ i) a :=
  q.tower.integral q.units q.bad (fun j hj => (two j hj).descend (h90 j hj)) i hi

/-- Every upper break is integral and detects the last non-norm level
for the corresponding intermediate field. -/
theorem integral (q : Quadratic σ n s U) (h : Input σ n) (i : ℕ) (hi : i ≤ n) :
    ∃ a : ℕ, (a : ℝ) = upper s i ∧ Peak (U 0) (total σ i) a :=
  q.integral_of_two h.two h.h90 i hi

theorem norm_iff (q : Quadratic σ n s U) (h : Input σ n) (ha : Antitone (U 0))
    {i r : ℕ} (hi : i ≤ n) (hr : 0 < r) :
    U 0 r ≤ total σ i ↔ upper s i < (r : ℝ) := by
  obtain ⟨a, he, hp⟩ := q.integral h i hi
  rw [hp.iff_lt ha hr, ← he, Nat.cast_lt]

/-- The successive lower breaks satisfy the Hasse–Arf divisibility. -/
theorem dvd (q : Quadratic σ n s U) (h : Input σ n) {i : ℕ} (hi : i < n) :
    2 ^ i ∣ s (i + 1) - s i := by
  obtain ⟨_, ha, _⟩ := q.integral h i hi.le
  obtain ⟨_, hb, _⟩ := q.integral h (i + 1) hi
  exact jump_dvd (q.strict i hi) ha hb

end Quadratic
end Swan.NormBreak

