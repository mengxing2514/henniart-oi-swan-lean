module

public import Swan.Profile

/-!
# Passage from inertia to wild inertia

Here G is the inertia group and P is its wild subgroup. Each ramification
group is viewed in G via the inclusion of P. Both character averages are
unchanged and every weight picks up the same factor |P| / |G|.
-/

@[expose] public section

namespace Swan

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  (P : Subgroup G) (K : Subgroup P)

section Scores

variable (ρ : Representation ℂ G V)

omit [Finite G] in
private theorem sum_subtype [Fintype K] [Fintype (K.map P.subtype)] (f : G → ℂ) :
    (∑ g : K.map P.subtype, f g.val) = ∑ g : K, f (P.subtype g.val) := by
  let e := K.equivMapOfInjective P.subtype P.subtype_injective
  exact (e.toEquiv.sum_comp fun g => f g.val).symm

theorem avgFix_map :
    avgFix ρ (K.map P.subtype) = avgFix (ρ.comp P.subtype) K := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (K.map P.subtype)
  unfold avgFix
  rw [Subgroup.card_subtype, sum_subtype P K ρ.character]
  rfl

theorem avgSq_map :
    avgSq ρ (K.map P.subtype) = avgSq (ρ.comp P.subtype) K := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (K.map P.subtype)
  unfold avgSq
  rw [Subgroup.card_subtype, sum_subtype P K (fun g => ρ.character (g * g))]
  rfl

theorem score_map :
    score ρ (K.map P.subtype) = score (ρ.comp P.subtype) K := by
  rw [score, score, avgFix_map, avgSq_map]

end Scores

theorem wt_map : wt (K.map P.subtype) = wt P * wt K := by
  have hp : (Nat.card P : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [wt, wt, wt, Subgroup.card_subtype, div_mul_div_cancel₀' hp]

/-- The change of absolute ramification index cancels the change of weight. -/
theorem wt_scale_cancel (e : ℝ) :
    wt P * (e * (Nat.card G : ℝ) / Nat.card P) = e := by
  have hp : (Nat.card P : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have hg : (Nat.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [wt, div_mul_div_cancel₀' hp, mul_div_cancel_right₀ _ hg]

namespace Filtration

variable (F : Filtration P)
variable (ρ : Representation ℂ G V)

theorem inertia_delta :
    (∑ i ∈ Finset.range F.len, wt ((F.grp i).map P.subtype) *
      score ρ ((F.grp i).map P.subtype)) = wt P * F.delta (ρ.comp P.subtype) := by
  rw [delta, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [wt_map, score_map, mul_assoc]

theorem inertia_variation :
    (∑ i ∈ Finset.range F.len, wt ((F.grp i).map P.subtype) *
      |score ρ ((F.grp i).map P.subtype)|) = wt P * F.variation (ρ.comp P.subtype) := by
  rw [variation, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [wt_map, score_map, mul_assoc]

/-- Transfer the complete chain of inequalities, including the sum of
absolute values at individual levels. -/
theorem inertia_bounds {e : ℝ}
    (h : 0 ≤ F.delta (ρ.comp P.subtype) ∧
      F.delta (ρ.comp P.subtype) ≤ F.variation (ρ.comp P.subtype) ∧
      F.variation (ρ.comp P.subtype) ≤
        2 * (e * (Nat.card G : ℝ) / Nat.card P) * Module.finrank ℂ V) :
    0 ≤ (∑ i ∈ Finset.range F.len, wt ((F.grp i).map P.subtype) *
      score ρ ((F.grp i).map P.subtype)) ∧
    (∑ i ∈ Finset.range F.len, wt ((F.grp i).map P.subtype) *
      score ρ ((F.grp i).map P.subtype)) ≤
    (∑ i ∈ Finset.range F.len, wt ((F.grp i).map P.subtype) *
      |score ρ ((F.grp i).map P.subtype)|) ∧
    (∑ i ∈ Finset.range F.len, wt ((F.grp i).map P.subtype) *
      |score ρ ((F.grp i).map P.subtype)|) ≤ 2 * e * Module.finrank ℂ V := by
  simp only [inertia_delta, inertia_variation]
  have hp := (wt_pos P).le
  refine ⟨mul_nonneg hp h.1, mul_le_mul_of_nonneg_left h.2.1 hp,
    (mul_le_mul_of_nonneg_left h.2.2 hp).trans_eq ?_⟩
  rw [← mul_assoc, mul_left_comm (wt P) 2, wt_scale_cancel]

end Filtration
end Swan

