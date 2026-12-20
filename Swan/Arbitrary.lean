module

public import Swan.Additive
public import Swan.Profile

/-!
The signed sum is additive on invariant direct sums. The sum of absolute
values is subadditive, so the dimension bound also descends to arbitrary
representations, including the zero representation and the trivial action.
-/

@[expose] public section

namespace Swan

universe u v

variable {G : Type u} [Group G] [Finite G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

theorem score_eq_zero_of_not_active {ρ : Representation ℂ G V} {K : Subgroup G}
    (ha : ¬Active ρ K) : score ρ K = 0 := by
  have hfix (g : G) (hg : g ∈ K) : ρ g = 1 := by
    ext x
    exact Classical.byContradiction fun h => ha ⟨g, hg, x, h⟩
  have hchar (g : K) : ρ.character (g.val * g.val) = ρ.character g.val := by
    simp only [Representation.character, hfix _ (K.mul_mem g.property g.property),
      hfix _ g.property]
  simp only [score, avgSq, avgFix, hchar, sub_self, Complex.zero_re]

namespace Filtration

variable (F : Filtration G)

theorem c_nonneg (e : ℝ) (ρ : Representation ℂ G V) : 0 ≤ (F.profile e ρ).c := by
  simp only [profile]
  refine Finset.sum_nonneg fun i _ => ?_
  unfold part
  split
  · exact (wt_pos _).le
  · exact le_rfl

theorem delta_le_variation (ρ : Representation ℂ G V) : F.delta ρ ≤ F.variation ρ :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le_abs_self _) (wt_pos _).le

section Sums

variable {U W : Type v}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G U} {τ : Representation ℂ G W}

theorem delta_add_of_score (hs : ∀ K, score ρ K = score σ K + score τ K) :
    F.delta ρ = F.delta σ + F.delta τ := by
  simp only [delta, hs, mul_add, Finset.sum_add_distrib]

theorem variation_le_of_score (hs : ∀ K, score ρ K = score σ K + score τ K) :
    F.variation ρ ≤ F.variation σ + F.variation τ := by
  unfold variation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hs, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (wt_pos _).le

end Sums

theorem arbitrary {e : ℝ} (he : 0 ≤ e)
    (hirr : ∀ {U : Type v} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (σ : Representation ℂ G U), Live σ ⊤ → (F.profile e σ).Bounds)
    {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    0 ≤ F.delta ρ ∧ F.delta ρ ≤ F.variation ρ ∧
      F.variation ρ ≤ 2 * e * Module.finrank ℂ V := by
  let P (W : Type v) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W) : Prop :=
    0 ≤ F.delta σ ∧ F.variation σ ≤ 2 * e * Module.finrank ℂ W
  suffices h : P V ρ from ⟨h.1, F.delta_le_variation ρ, h.2⟩
  refine firm_induction P ?_ ?_ ρ
  · intro W _ _ _ σ hf
    by_cases ha : Active σ ⊤
    · have h := hirr σ ⟨hf, ha⟩
      have hc := F.c_nonneg e σ
      exact ⟨h.nonneg hc he, h.absUpper hc he⟩
    · have hs (K : Subgroup G) : score σ K = 0 := by
        apply score_eq_zero_of_not_active
        rintro ⟨g, _, x, hx⟩
        exact ha ⟨g, Subgroup.mem_top _, x, hx⟩
      have hz : (0 : ℝ) ≤ 2 * e * Module.finrank ℂ W :=
        mul_nonneg (mul_nonneg zero_le_two he) (Nat.cast_nonneg _)
      simpa [P, delta, variation, hs] using hz
  · intro W U X _ _ _ _ _ _ _ _ _ σ τ υ hd hs hτ hυ
    dsimp only [P] at hτ hυ ⊢
    rw [F.delta_add_of_score hs, hd, Nat.cast_add, mul_add]
    exact ⟨add_nonneg hτ.1 hυ.1, (F.variation_le_of_score hs).trans (add_le_add hτ.2 hυ.2)⟩

end Filtration
end Swan

