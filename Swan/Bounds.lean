module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Numerical descent for the Swan conductor difference

The group theoretic input is a dimension halving step. The ramification input
is the break of the quadratic character used in that step and the behavior
of the square of a character at the end of the descent.
-/

@[expose] public section

namespace Swan

/-- Data for one nontrivial irreducible representation of a wild inertia group.
The lengths use upper numbering. The sign is the Frobenius–Schur indicator
at the end of the initial interval of irreducibility. -/
structure BoundData where
  n : ℕ
  e : ℝ
  m : ℝ
  c : ℝ
  sign : ℝ
  D : ℝ
  A : ℝ

namespace BoundData

variable {v v' : BoundData} {t : ℝ}

/-- The conductor bounds, with absolute values taken separately at each level. -/
structure Bounds (v : BoundData) : Prop where
  lower : min v.c v.e ≤ v.D
  fullLower : 1 < v.n → v.c ≤ v.D
  orthogonal : v.sign = 1 → v.m - v.c ≤ v.D
  leAbs : v.D ≤ v.A
  upper : v.A + min v.c v.e ≤ 2 * v.e * (v.n : ℝ)

/-- For a character, m and c are the Swan exponents of χ and χ². -/
structure Base (v : BoundData) : Prop where
  one : v.n = 1
  delta : v.D = v.m - v.c
  absolute : v.A = v.D
  square : min (2 * v.c) (v.c + v.e) ≤ v.m
  high : 2 * v.e < v.m → v.c = v.m - v.e

/-- A quadratic restriction. Here t is the length of the part within the
parent interval where the chosen child is not self-dual. -/
structure Step (v v' : BoundData) (t : ℝ) : Prop where
  half : v.n = 2 * v'.n
  ramification : v'.e = 2 * v.e
  m_le : v.m ≤ 2 * v.e
  c_nonneg : 0 ≤ v.c
  c_le : v.c ≤ t
  t_le : t ≤ v.m
  child_c : t ≤ v'.c
  child_m : v.m ≤ v'.m
  inherit : t < v.m → v'.sign = v.sign ∧ v'.c = t
  sign_lo : -1 ≤ v.sign
  sign_hi : v.sign ≤ 1
  delta : v.D = v'.D + v.sign * (t - v.c)
  absolute : v.A = v'.A + t - v.c

theorem Base.bounds (h : Base v) : Bounds v := by
  have hlow : min v.c v.e ≤ v.D := by
    have hs := h.square
    rcases le_total v.c v.e with hc | hc
    · rw [min_eq_left hc, h.delta]
      rw [min_eq_left (by linarith only [hc] : 2 * v.c ≤ v.c + v.e)] at hs
      linarith only [hs]
    · rw [min_eq_right hc, h.delta]
      rw [min_eq_right (by linarith only [hc] : v.c + v.e ≤ 2 * v.c)] at hs
      linarith only [hs]
  refine ⟨hlow, ?_, fun _ => h.delta.ge, h.absolute.ge, ?_⟩
  · intro hn
    rw [h.one] at hn
    exact (lt_irrefl _ hn).elim
  · rw [h.one, Nat.cast_one, mul_one, h.absolute, h.delta]
    rcases le_or_gt v.m (2 * v.e) with hm | hm
    · linarith only [hm, min_le_left v.c v.e]
    · linarith only [h.high hm, min_le_right v.c v.e]

theorem Step.capacity (h : Step v v' t) :
    v'.e * (v'.n : ℝ) = v.e * (v.n : ℝ) := by
  rw [h.half, h.ramification, Nat.cast_mul]
  norm_num
  ring

theorem Step.budget (h : Step v v' t) :
    2 * v'.e * (v'.n : ℝ) = 2 * v.e * (v.n : ℝ) := by
  rw [mul_assoc, h.capacity, mul_assoc]

theorem Step.le_child_min (h : Step v v' t) : t ≤ min v'.c v'.e := by
  refine le_min h.child_c ?_
  rw [h.ramification]
  exact h.t_le.trans h.m_le

theorem Step.signed_interval (h : Step v v' t) :
    -(t - v.c) ≤ v.sign * (t - v.c) ∧ v.sign * (t - v.c) ≤ t - v.c := by
  have htc := sub_nonneg.mpr h.c_le
  constructor
  · simpa using mul_le_mul_of_nonneg_right h.sign_lo htc
  · simpa using mul_le_mul_of_nonneg_right h.sign_hi htc

/-- The induction step for the lower, orthogonal and absolute upper bounds. -/
theorem Step.bounds (h : Step v v' t) (child : Bounds v') : Bounds v := by
  have ht := h.le_child_min.trans child.lower
  have hc : v.c ≤ v.D := by
    linarith only [h.delta, h.signed_interval.1, ht]
  refine ⟨(min_le_left _ _).trans hc, fun _ => hc, ?_, ?_, ?_⟩
  · intro hs
    have hd := h.delta
    rw [hs, one_mul] at hd
    rcases lt_or_eq_of_le h.t_le with hlt | heq
    · obtain ⟨hs', hc'⟩ := h.inherit hlt
      have ho := child.orthogonal (hs'.trans hs)
      linarith only [hd, ho, hc', h.child_m]
    · linarith only [hd, ht, heq, h.c_nonneg, h.c_le]
  · linarith only [child.leAbs, h.delta, h.absolute, h.signed_interval.2]
  · linarith only [child.upper, h.budget, h.absolute, h.le_child_min, min_le_left v.c v.e]

theorem Bounds.nonneg (h : Bounds v) (hc : 0 ≤ v.c) (he : 0 ≤ v.e) : 0 ≤ v.D :=
  (le_min hc he).trans h.lower

theorem Bounds.absUpper (h : Bounds v) (hc : 0 ≤ v.c) (he : 0 ≤ v.e) :
    v.A ≤ 2 * v.e * (v.n : ℝ) := by
  linarith only [h.upper, le_min hc he]

theorem Bounds.conductor (h : Bounds v) (hc : 0 ≤ v.c) (he : 0 ≤ v.e) :
    0 ≤ v.D ∧ v.D ≤ 2 * v.e * (v.n : ℝ) :=
  ⟨h.nonneg hc he, h.leAbs.trans (h.absUpper hc he)⟩

theorem Bounds.strict_of_nonselfdual (h : Bounds v) (hc : 0 < v.c) (he : 0 < v.e) :
    0 < v.D :=
  (lt_min hc he).trans_le h.lower

theorem Bounds.strict_of_orthogonal (h : Bounds v) (hs : v.sign = 1)
    (hc : v.c < v.m) : 0 < v.D :=
  (sub_pos.mpr hc).trans_le (h.orthogonal hs)

/-- The identity for the lower remainder, including the loss at the parent. -/
theorem Step.lowerDecomp (h : Step v v' t) :
    v.D - min v.c v.e =
      v'.D - min v'.c v'.e + (min v'.c v'.e - t) +
        (1 + v.sign) * (t - v.c) + (v.c - min v.c v.e) := by
  rw [h.delta]
  ring

/-- The same decomposition for the upper remainder reverses the sign. -/
theorem Step.upperDecomp (h : Step v v' t) :
    2 * v.e * (v.n : ℝ) - v.D - min v.c v.e =
      2 * v'.e * (v'.n : ℝ) - v'.D - min v'.c v'.e +
        (min v'.c v'.e - t) + (1 - v.sign) * (t - v.c) + (v.c - min v.c v.e) := by
  rw [h.budget, h.delta]
  ring

theorem Step.remainder_nonneg (h : Step v v' t) :
    0 ≤ min v'.c v'.e - t ∧ 0 ≤ (1 + v.sign) * (t - v.c) ∧
    0 ≤ (1 - v.sign) * (t - v.c) ∧ 0 ≤ v.c - min v.c v.e := by
  have ht := sub_nonneg.mpr h.c_le
  exact ⟨sub_nonneg.mpr h.le_child_min, mul_nonneg (by linarith only [h.sign_lo]) ht,
    mul_nonneg (sub_nonneg.mpr h.sign_hi) ht, sub_nonneg.mpr (min_le_left _ _)⟩

/-- A complete numerical descent to a character. -/
inductive Chain : BoundData → Prop
  | base {v : BoundData} : Base v → Chain v
  | step {v v' : BoundData} {t : ℝ} : Step v v' t → Chain v' → Chain v

theorem Chain.bounds (h : Chain v) : Bounds v := by
  induction h with
  | base hb => exact hb.bounds
  | step hs _ ih => exact hs.bounds ih


/-- The excess measured at each end of a step vanishes iff all terms vanish. -/
theorem Step.lower_eq_iff (h : Step v v' t) (child : Bounds v') :
    v.D = min v.c v.e ↔
      v'.D = min v'.c v'.e ∧ min v'.c v'.e = t ∧
      (1 + v.sign) * (t - v.c) = 0 ∧ v.c = min v.c v.e := by
  obtain ⟨hc, hs, _, hp⟩ := h.remainder_nonneg
  constructor
  · intro heq
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [h.lowerDecomp, child.lower, hc, hs, hp, heq]
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    linarith only [h.lowerDecomp, h₁, h₂, h₃, h₄]

/-- B counts the upper length before the first self-dual constituent,
with each level multiplied by its number of constituents with multiplicity. -/
structure WeightedBounds (v : BoundData) (B : ℝ) : Prop where
  lower : min B (v.e * (v.n : ℝ)) ≤ v.D
  leAbs : v.D ≤ v.A
  upper : v.A + min B (v.e * (v.n : ℝ)) ≤ 2 * v.e * (v.n : ℝ)

variable {B B' : ℝ}

theorem Base.weighted (h : Base v) : WeightedBounds v v.c := by
  have hb := h.bounds
  have hc : v.e * (v.n : ℝ) = v.e := by rw [h.one, Nat.cast_one, mul_one]
  exact ⟨by rw [hc]; exact hb.lower, hb.leAbs, by rw [hc]; exact hb.upper⟩

theorem Step.room (h : Step v v' t) (hn : 1 ≤ v'.n) :
    t ≤ v.e * (v.n : ℝ) := by
  have ht : t ≤ v'.e := h.le_child_min.trans (min_le_right _ _)
  have he : 0 ≤ v'.e := h.c_nonneg.trans (h.c_le.trans ht)
  have hn' : (1 : ℝ) ≤ (v'.n : ℝ) := by exact_mod_cast hn
  rw [← h.capacity]
  exact ht.trans (le_mul_of_one_le_right he hn')

/-- Transfer the weighted bounds. If the parent reaches a self-dual
irreducible layer before splitting, B = c. Otherwise both B's agree. -/
theorem Step.weighted (h : Step v v' t) (child : WeightedBounds v' B')
    (hn : 1 ≤ v'.n) (early : v.c < v.m → B = v.c ∧ t ≤ B')
    (late : v.c = v.m → B = B') : WeightedBounds v B := by
  have hd : v.D ≤ v.A := by
    linarith only [child.leAbs, h.delta, h.absolute, h.signed_interval.2]
  have hl := child.lower
  have hu := child.upper
  rw [h.capacity] at hl
  rw [h.capacity, h.budget] at hu
  rcases lt_or_eq_of_le (h.c_le.trans h.t_le) with hlt | heq
  · obtain ⟨hB, ht'⟩ := early hlt
    have ht := h.room hn
    have hmin := le_min ht' ht
    have hcap : min B (v.e * (v.n : ℝ)) = v.c := by
      rw [hB, min_eq_left (h.c_le.trans ht)]
    refine ⟨?_, hd, ?_⟩
    · linarith only [h.delta, h.signed_interval.1, hmin, hl, hcap]
    · linarith only [h.absolute, hmin, hu, hcap]
  · have ht : t = v.c := le_antisymm (h.t_le.trans heq.ge) h.c_le
    have hD : v.D = v'.D := by rw [h.delta, ht, sub_self, mul_zero, add_zero]
    have hA : v.A = v'.A := by linarith only [h.absolute, ht]
    rw [late heq]
    exact ⟨hD.symm ▸ hl, hd, hA.symm ▸ hu⟩

/-- Once B reaches the available dimension times ramification index,
both the signed and the absolute sum are fixed. -/
theorem WeightedBounds.saturation (h : WeightedBounds v B)
    (hB : v.e * (v.n : ℝ) ≤ B) :
    v.D = v.e * (v.n : ℝ) ∧ v.A = v.e * (v.n : ℝ) := by
  have hl := h.lower
  have hu := h.upper
  rw [min_eq_right hB] at hl hu
  constructor <;> linarith only [hl, hu, h.leAbs]

/-- A lower estimate on B gives the two corresponding conductor bounds.
This also applies to the lower estimate from the least tensor-square slope. -/
theorem WeightedBounds.of_le (h : WeightedBounds v B) (hB : B' ≤ B) :
    WeightedBounds v B' := by
  have hmin : min B' (v.e * (v.n : ℝ)) ≤ min B (v.e * (v.n : ℝ)) :=
    min_le_min hB le_rfl
  exact ⟨hmin.trans h.lower, h.leAbs, (add_le_add_right hmin _).trans h.upper⟩

end BoundData
end Swan
