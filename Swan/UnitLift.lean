module

public import Swan.DVR
public import Mathlib.Algebra.Ring.Action.Group
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Henselian

/-!
# Artin–Schreier lifts and the residue obstruction

The root reducing to zero is unique, so every automorphism fixing the
right hand side fixes the root. Over a finite field of characteristic two
the additive image has exactly two cosets.
-/

@[expose] public section

noncomputable section

namespace Swan.DVR

open IsLocalRing

section Local

variable {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)]

open Polynomial in
/-- The root in the maximal ideal is unique, even in mixed characteristic. -/
theorem existsUnique_artinSchreier {y : R} (hy : y ∈ maximalIdeal R) :
    ∃! c : R, c ∈ maximalIdeal R ∧ c ^ 2 - c = y := by
  let f : R[X] := X ^ 2 - (X + C y)
  have hm : f.Monic := by
    apply monic_X_pow_sub
    rw [degree_X_add_C]
    norm_num
  have he : f.eval 0 ∈ maximalIdeal R := by
    simpa [f] using (maximalIdeal R).neg_mem hy
  have hd : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval 0)) := by
    simp [f]
  obtain ⟨c, hc, hc₀⟩ := HenselianRing.is_henselian f hm 0 he hd
  rw [sub_zero] at hc₀
  have hc' : c ^ 2 - c = y := by
    rw [sub_eq_iff_eq_add', ← sub_eq_zero]
    simpa [Polynomial.IsRoot, f] using hc
  refine ⟨c, ⟨hc₀, hc'⟩, ?_⟩
  rintro b ⟨hb₀, hb⟩
  have hu : IsUnit (1 - (b + c)) :=
    isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal R).add_mem hb₀ hc₀)
  apply hu.mul_left_cancel
  rw [← sub_eq_zero, show (1 - (b + c)) * b - (1 - (b + c)) * c =
    (c ^ 2 - c) - (b ^ 2 - b) by ring, hc', hb, sub_self]

end Local

section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianRing R (maximalIdeal R)] {π : R}

/-- A fixed right hand side lifts to a fixed root at every required depth. -/
theorem fixed_artinSchreier (hπ : Irreducible π) (τ : R ≃+* R) {y : R}
    (hy : τ y = y) (hd : π ∣ y) :
    ∃ c : R, τ c = c ∧ c ^ 2 - c = y ∧ ∀ j : ℕ, π ^ j ∣ y → π ^ j ∣ c := by
  obtain ⟨c, ⟨hc₀, hc⟩, hu⟩ := existsUnique_artinSchreier
    (show y ∈ maximalIdeal R by rwa [hπ.maximalIdeal_eq, Ideal.mem_span_singleton])
  refine ⟨c, hu _ ⟨?_, ?_⟩, hc, ?_⟩
  · exact fun h => hc₀ (by simpa using h.map τ.symm)
  · rw [← map_pow, ← map_sub, hc, hy]
  · intro j hj
    have hcu : IsUnit (1 - c) := isUnit_one_sub_self_of_mem_nonunits c hc₀
    apply hcu.dvd_mul_right.mp
    rw [show c * (1 - c) = -(c ^ 2 - c) by ring, hc]
    exact dvd_neg.mpr hj

/-- The same lift for a group acting by ring automorphisms. -/
theorem fixed_artinSchreier_smul {G : Type*} [Group G] [MulSemiringAction G R]
    (hπ : Irreducible π) (τ : G) {y : R} (hy : τ • y = y) (hd : π ∣ y) :
    ∃ c : R, τ • c = c ∧ c ^ 2 - c = y ∧ ∀ j : ℕ, π ^ j ∣ y → π ^ j ∣ c :=
  fixed_artinSchreier hπ (MulSemiringAction.toRingEquiv G R τ) hy hd

end DVR

section Residue

variable (k : Type*) [Field k] [CharP k 2]

/-- The additive Artin–Schreier map on the residue field. -/
def artinSchreier : k →+ k where
  toFun x := x ^ 2 - x
  map_zero' := by simp
  map_add' x y := by
    have h₂ : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
    rw [add_sq, h₂, zero_mul, zero_mul, add_zero, add_sub_add_comm]

/-- The kernel consists of zero and one, so the image has index two. -/
theorem artinSchreier_index [Finite k] : (artinSchreier k).range.index = 2 := by
  rw [AddSubgroup.index_range, Nat.card_eq_two_iff' 0]
  refine ⟨⟨1, show (1 : k) ^ 2 - 1 = 0 by simp⟩, ?_, ?_⟩
  · exact fun h => one_ne_zero (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩ hne
    change x ^ 2 - x = 0 at hx
    rw [show x ^ 2 - x = x * (x - 1) by ring, mul_eq_zero, sub_eq_zero] at hx
    exact Subtype.ext (hx.resolve_left fun h => hne (Subtype.ext h))

/-- One exceptional residue represents every unsolvable right hand side. -/
theorem artinSchreier_cosets [Finite k] :
    ∃ ζ : k, (¬ ∃ x : k, x ^ 2 - x = ζ) ∧
      ∀ y : k, (∃ x : k, x ^ 2 - x = y) ∨ ∃ x : k, x ^ 2 - x = y - ζ := by
  obtain ⟨a, ha, hs⟩ := AddSubgroup.index_eq_two_iff_exists_notMem_and.mp
    (artinSchreier_index k)
  refine ⟨-a, ?_, fun y => ?_⟩
  · exact fun h => ha ((artinSchreier k).range.neg_mem_iff.mp h)
  · rw [sub_neg_eq_add]
    exact (hs y).symm

end Residue

end Swan.DVR
