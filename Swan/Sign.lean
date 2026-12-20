module

public import Swan.Initial
public import Swan.Transfer
public import Swan.Forms
public import Swan.Indicator

/-!
# Persistence of the sign on nontrivial irreducible restrictions

A nonzero score supplies an invariant form. Restricting that form or taking
the orthogonal sum of its two translates determines the score on the next
irreducible representation.
-/

@[expose] public section

noncomputable section
namespace Swan

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [Finite G] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ G V} {K H N : Subgroup G} {T : Module.End ℂ V}

theorem Live.score_eq_trace (h : Live ρ K) :
    score ρ K = (LinearMap.trace ℂ _ (invFlip ρ K)).re := by
  rw [score, avgFix_eq_zero h.1 h.2, sub_zero, avgSq_eq_trace_invFlip]

theorem Live.score_of_sign (h : Live ρ K) {a : ℝ} (hs : HasSign ρ K a) :
    score ρ K = a := by
  rw [h.score_eq_trace, trace_invFlip_of_hasSign h.1 hs, Complex.ofReal_re]

/-- In the nonzero case the value of the score itself is the symmetry sign. -/
theorem Live.hasSign_of_ne_zero (h : Live ρ K) (hn : score ρ K ≠ 0) :
    HasSign ρ K (score ρ K) := by
  rcases trace_invFlip_cases h.1 with h0 | ⟨a, _, hs, _⟩
  · exact False.elim (hn (by rw [h.score_eq_trace, h0, Complex.zero_re]))
  · rwa [h.score_of_sign hs]

theorem Live.abs_eq_one (h : Live ρ K) (hn : score ρ K ≠ 0) : |score ρ K| = 1 := by
  rcases sign_eq_one_or_neg_one (h.hasSign_of_ne_zero hn) with e | e <;> simp [e]

theorem Live.bounded (h : Live ρ K) : -1 ≤ score ρ K ∧ score ρ K ≤ 1 := by
  apply abs_le.mp
  by_cases hz : score ρ K = 0
  · simp [hz]
  · exact (h.abs_eq_one hz).le

/-- A nonzero sign persists along a descending chain of live restrictions. -/
theorem Live.persist (h : Live ρ K) (hN : Live ρ N) (hle : N ≤ K) (hn : score ρ K ≠ 0) :
    score ρ N = score ρ K :=
  hN.score_of_sign ((h.hasSign_of_ne_zero hn).mono hle)

/-- Whenever the positive half has a sign, its parent has the same sign. -/
theorem Split.follows [H.Normal] (s : Split ρ H T) (ht : TwoCosets H)
    (hx : ∃ g ∈ K, g ∉ H) (hl : Live ρ K) (hc : Live (positive s) (below H K))
    (hn : score (positive s) (below H K) ≠ 0) :
    score ρ K = score (positive s) (below H K) :=
  hl.score_of_sign (s.lift_sign ht hx (hc.hasSign_of_ne_zero hn))

end Swan
