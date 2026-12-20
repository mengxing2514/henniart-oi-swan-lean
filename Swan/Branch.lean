module

public import Swan.Arithmetic
public import Swan.Halves
public import Swan.Normalize
public import Swan.Sign
public import Swan.Arbitrary

/-!
# Restriction to the kernel of a quadratic character

The character is constructed at the last nontrivial irreducible layer.
Above it all weights agree. Below it the degree of the restriction
compensates exactly for the larger weights over the smaller group.
-/

@[expose] public section

noncomputable section
namespace Swan
open scoped Classical

private theorem part_mono {G : Type*} [Group G] [Finite G] (K : Subgroup G) {p q : Prop}
    (h : p → q) : part K p ≤ part K q := by
  by_cases hp : p
  · simp [part, hp, h hp]
  · by_cases hq : q
    · simpa [part, hp, hq] using (wt_pos K).le
    · simp [part, hp, hq]

private theorem part_rename {G J : Type*} [Group G] [Group J] (K : Subgroup G)
    (L : Subgroup J) (he : wt L = wt K) {p q : Prop} (h : p ↔ q) :
    part K p = part L q := by
  simp only [part, he, h]

namespace Filtration
variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (F : Filtration G) (ρ : Representation ℂ G V)
    {χ : G →* ℂ} {T : Module.End ℂ V}

theorem exists_cut (h : Live ρ ⊤) (hd : 1 < Module.finrank ℂ V) :
    ∃ (χ : G →* ℂ) (T : Module.End ℂ V), F.AtCut ρ χ T := by
  have hl := F.layer (F.stop ρ)
  have hf := (F.live_stop ρ h).1
  obtain ⟨T, hinv, hn, ht, hs⟩ := normalized_signed hl hf (F.after ρ h hd)
  obtain ⟨χ, hχ⟩ := make_cut hl hf hinv hn ht hs
  exact ⟨χ, T, hχ⟩

omit [Finite G] in
theorem child_at (h : Live ρ ⊤) (hd : 1 < Module.finrank ℂ V)
    (cut : F.AtCut ρ χ T) {i : ℕ} (hi : Live ρ (F.grp i)) :
    Live (positive cut.split) (below χ.ker (F.grp i)) :=
  cut.split.child cut.two (F.hit_of_live ρ cut h hi) hi.1 hd

omit [Finite G] in
theorem child_top (h : Live ρ ⊤) (hd : 1 < Module.finrank ℂ V)
    (cut : F.AtCut ρ χ T) : Live (positive cut.split) ⊤ :=
  (F.child_at ρ h hd cut (F.live_stop ρ h)).mono le_top

theorem signed_end (h : Live ρ ⊤) {i : ℕ} (hi : Live ρ (F.grp i))
    (hne : score ρ (F.grp i) ≠ 0) : score ρ (F.grp (F.stop ρ)) = score ρ (F.grp i) :=
  hi.persist (F.live_stop ρ h) (F.anti ((F.live_iff ρ h).mp hi)) hne

theorem live_follows (h : Live ρ ⊤) (hd : 1 < Module.finrank ℂ V)
    (cut : F.AtCut ρ χ T) {i : ℕ} (hi : Live ρ (F.grp i))
    (hne : score (positive cut.split) (below χ.ker (F.grp i)) ≠ 0) :
    score ρ (F.grp i) = score (positive cut.split) (below χ.ker (F.grp i)) :=
  cut.split.follows cut.two (F.hit_of_live ρ cut h hi) hi (F.child_at ρ h hd cut hi) hne

theorem length_bounds (e : ℝ) (h : Live ρ ⊤) (hd : 1 < Module.finrank ℂ V)
    (cut : F.AtCut ρ χ T) :
    let σ := positive cut.split
    let p := F.profile e ρ
    let q := (F.sub χ.ker).profile (2 * e) σ
    let t := F.overlap ρ σ
    p.c ≤ t ∧ t ≤ p.m ∧ t ≤ q.c ∧ p.m ≤ q.m := by
  simp only [overlap, profile, sub_grp, sub_len]
  refine ⟨Finset.sum_le_sum ?_, Finset.sum_le_sum ?_, Finset.sum_le_sum ?_,
    Finset.sum_le_sum ?_⟩
  · intro i _
    apply part_mono
    rintro ⟨hi, hz⟩
    exact ⟨hi, by
      by_contra hne
      exact hne ((F.live_follows ρ h hd cut hi hne).symm.trans hz)⟩
  · exact fun _ _ => part_mono _ And.left
  · intro i _
    by_cases hi : Live ρ (F.grp i)
    · exact (part_rename _ _ (wt_prefix cut.two (F.hit_of_live ρ cut h hi))
        (and_congr (iff_of_true hi (F.child_at ρ h hd cut hi)) Iff.rfl)).le
    · simp only [part, hi, false_and, ite_false]
      split
      · exact (wt_pos _).le
      · exact le_rfl
  · intro i _
    by_cases hi : Live ρ (F.grp i)
    · exact (part_rename _ _ (wt_prefix cut.two (F.hit_of_live ρ cut h hi))
        (iff_of_true hi (F.child_at ρ h hd cut hi))).le
    · simp only [part, hi, ite_false]
      split
      · exact (wt_pos _).le
      · exact le_rfl

/-- If the child acquires a sign before the cut, its nonselfdual part
cannot extend beyond that cut. Its last sign is then the parent's sign. -/
theorem inherited (e : ℝ) (h : Live ρ ⊤) (hd : 1 < Module.finrank ℂ V)
    (cut : F.AtCut ρ χ T)
    (ht : F.overlap ρ (positive cut.split) < (F.profile e ρ).m) :
    let σ := positive cut.split
    let q := (F.sub χ.ker).profile (2 * e) σ
    q.sign = (F.profile e ρ).sign ∧ q.c = F.overlap ρ σ := by
  let σ := positive cut.split
  let E := F.sub χ.ker
  have hw : ∃ i, Live ρ (F.grp i) ∧ score σ (E.grp i) ≠ 0 := by
    by_contra hn
    apply ht.ne
    simp only [overlap, profile]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hh : Live ρ (F.grp i) → score σ (E.grp i) = 0 :=
      fun hi => Classical.byContradiction fun hne => hn ⟨i, hi, hne⟩
    exact congrArg (part (F.grp i)) (propext (and_iff_left_of_imp hh))
  obtain ⟨i, hi, hn⟩ := hw
  have hchild : Live σ (E.grp i) := F.child_at ρ h hd cut hi
  have hp : score ρ (F.grp i) = score σ (E.grp i) := F.live_follows ρ h hd cut hi hn
  constructor
  · exact (E.signed_end σ (F.child_top ρ h hd cut) hchild hn).trans
      (hp.symm.trans (F.signed_end ρ h hi (hp.symm ▸ hn)).symm)
  · simp only [overlap, profile, sub_len, sub_grp]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hj : Live ρ (F.grp j)
    · exact (part_rename _ _ (wt_prefix cut.two (F.hit_of_live ρ cut h hj))
        (and_congr (iff_of_true hj (F.child_at ρ h hd cut hj)) Iff.rfl)).symm
    · have hij : i ≤ j := le_of_not_ge fun hji => hj (hi.mono (F.anti hji))
      have hn' : ¬ (Live σ (E.grp j) ∧ score σ (E.grp j) = 0) := by
        rintro ⟨hl, hz⟩
        exact hn ((hchild.persist hl (E.anti hij) hn).symm.trans hz)
      change part (E.grp j) (Live σ (E.grp j) ∧ score σ (E.grp j) = 0) = _
      simp [part, hj, hn']

/-- Pointwise accounting, before any summation or bounding. -/
theorem balances (h : Live ρ ⊤) (hd : 1 < Module.finrank ℂ V)
    (cut : F.AtCut ρ χ T) (i : ℕ) :
    let K := F.grp i
    let L := below χ.ker K
    let σ := positive cut.split
    let step := part K (Live ρ K ∧ score σ L = 0) -
                part K (Live ρ K ∧ score ρ K = 0)
    let a := score ρ (F.grp (F.stop ρ))
    wt K * score ρ K = wt L * score σ L + a * step ∧
    wt K * |score ρ K| = wt L * |score σ L| + step := by
  dsimp only
  by_cases hi : Live ρ (F.grp i)
  · have hx := F.hit_of_live ρ cut h hi
    rw [wt_prefix cut.two hx]
    by_cases hz : score (positive cut.split) (below χ.ker (F.grp i)) = 0
    · rw [hz]
      by_cases hp : score ρ (F.grp i) = 0
      · simp [part, hi, hp]
      · rw [F.signed_end ρ h hi hp]
        simp [part, hi, hp, hi.abs_eq_one hp, mul_comm]
    · have he := F.live_follows ρ h hd cut hi hz
      simp only [part, hi, he, hz, and_false, ite_false, sub_self, mul_zero, add_zero,
        and_self]
  · have hn := F.miss_of_not_live ρ cut h hi
    have := F.normal i
    rw [cut.split.score_tail cut.two cut.hit hn, wt_tail cut.two cut.hit hn]
    simp only [part, hi, false_and, ite_false, sub_self, mul_zero, add_zero, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> ring

theorem total_balances (e : ℝ) (h : Live ρ ⊤) (hd : 1 < Module.finrank ℂ V)
    (cut : F.AtCut ρ χ T) :
    let σ := positive cut.split
    let p := F.profile e ρ
    let q := (F.sub χ.ker).profile (2 * e) σ
    let t := F.overlap ρ σ
    p.D = q.D + p.sign * (t - p.c) ∧ p.A = q.A + t - p.c := by
  simp only [overlap, profile, sub_len, sub_grp, delta, variation]
  constructor
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (F.balances ρ h hd cut i).1
  · rw [add_sub_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (F.balances ρ h hd cut i).2

theorem step {e : ℝ} (he : 0 ≤ e) (law : F.LineLaw e)
    (h : Live ρ ⊤) (hd : 1 < Module.finrank ℂ V) (cut : F.AtCut ρ χ T) :
    BoundData.Step (F.profile e ρ) ((F.sub χ.ker).profile (2 * e) (positive cut.split))
      (F.overlap ρ (positive cut.split)) := by
  obtain ⟨hc, ht, hc', hm'⟩ := F.length_bounds ρ e h hd cut
  have hsg := (F.live_stop ρ h).bounded
  have hm := (F.cost_at_cut ρ e cut h).symm.le.trans (law.quadratic he χ cut.quadratic)
  obtain ⟨hδ, ha⟩ := F.total_balances ρ e h hd cut
  exact ⟨cut.split.half cut.hit, rfl, hm, F.c_nonneg e ρ, hc, ht, hc', hm',
    F.inherited ρ e h hd cut, hsg.1, hsg.2, hδ, ha⟩

end Filtration
end Swan
