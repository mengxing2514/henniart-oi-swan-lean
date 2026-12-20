module

public import Swan.Profile
public import Swan.Line

/-!
# The initial case of the Swan descent

The two applications of the local unit filtration law are isolated in
'Filtration.base'. The preceding identifications are finite character sums.
-/

@[expose] public section

noncomputable section
namespace Swan
open scoped Classical

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {χ : G →* ℂ}

theorem line_live_iff (h : Module.finrank ℂ V = 1) (K : Subgroup G) :
    Live ρ K ↔ Active ρ K :=
  ⟨And.right, fun ha => ⟨line_firm h K, ha⟩⟩

variable [Finite G] [FiniteDimensional ℂ V]

theorem line_live_zero_iff (h : Module.finrank ℂ V = 1) (K : Subgroup G) :
    Live ρ K ∧ score ρ K = 0 ↔ SquareActive ρ K := by
  rw [line_live_iff h, line_score h]
  by_cases hs : SquareActive ρ K
  · simp [hs, squareActive_active hs]
  · by_cases ha : Active ρ K <;> simp [hs, ha]

theorem line_score_nonneg (h : Module.finrank ℂ V = 1) (K : Subgroup G) :
    0 ≤ score ρ K := by
  rw [line_score h]
  by_cases hs : SquareActive ρ K
  · simp [hs, squareActive_active hs]
  · by_cases ha : Active ρ K <;> simp [hs, ha]

namespace Filtration

variable (F : Filtration G)

omit [FiniteDimensional ℂ V] in
theorem line_m (e : ℝ) (h : Module.finrank ℂ V = 1)
    (hχ : ∀ g, ρ g = χ g • (1 : Module.End ℂ V)) :
    (F.profile e ρ).m = F.cost χ := by
  simp only [profile, cost, line_live_iff h, line_active_iff h hχ]

theorem line_c (e : ℝ) (h : Module.finrank ℂ V = 1)
    (hχ : ∀ g, ρ g = χ g • (1 : Module.End ℂ V)) :
    (F.profile e ρ).c = F.cost (χ * χ) := by
  simp only [profile, cost, line_live_zero_iff h, line_squareActive_iff h hχ,
    MonoidHom.mul_apply, pow_two]

theorem line_delta (e : ℝ) (ρ : Representation ℂ G V) (h : Module.finrank ℂ V = 1) :
    F.delta ρ = (F.profile e ρ).m - (F.profile e ρ).c := by
  dsimp only [profile, delta]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [line_live_zero_iff h, line_live_iff h, line_score h]
  by_cases ha : Active ρ (F.grp i) <;> by_cases hs : SquareActive ρ (F.grp i) <;>
    simp [part, ha, hs]

theorem line_variation (ρ : Representation ℂ G V) (h : Module.finrank ℂ V = 1) :
    F.variation ρ = F.delta ρ := by
  unfold variation delta
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg (line_score_nonneg (ρ := ρ) h (F.grp i))]

/-- This includes the trivial line. Its two costs and both weighted sums vanish. -/
theorem base {e : ℝ} (law : F.LineLaw e) (ρ : Representation ℂ G V)
    (h : Module.finrank ℂ V = 1) : (F.profile e ρ).Base := by
  obtain ⟨χ, hχ⟩ := line_character ρ h
  refine ⟨h, F.line_delta e ρ h, F.line_variation ρ h, ?_, ?_⟩
  · rw [F.line_c e h hχ, F.line_m e h hχ]
    exact law.square χ
  · rw [F.line_c e h hχ, F.line_m e h hχ]
    exact law.high χ

end Filtration
end Swan
