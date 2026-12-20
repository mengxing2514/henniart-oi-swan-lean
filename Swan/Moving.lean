module

public import Swan.Descent
public import Swan.Conductor

/-!
Bounds on the nontrivial part of an action. The invariant summand makes no
contribution, even before summing over the wild filtration.
-/

@[expose] public section

noncomputable section
namespace Swan

universe u v

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)

private def fixedPart : Subrepresentation ρ where
  toSubmodule := ρ.invariants
  apply_mem_toSubmodule g x hx := by rw [hx g]; exact hx

private theorem fixedPart_trivial (g : G) :
    (fixedPart ρ).toRepresentation g = 1 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact (ρ.mem_invariants x.val).mp x.property g

variable [Finite G] [FiniteDimensional ℂ V]

theorem exists_movingPart :
    ∃ U : Subrepresentation ρ,
      Module.finrank ℂ U.toSubmodule + Module.finrank ℂ ρ.invariants = Module.finrank ℂ V ∧
      ∀ K : Subgroup G, score U.toRepresentation K = score ρ K := by
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨U, h⟩ := exists_isCompl (fixedPart ρ)
  have hc : IsCompl U.toSubmodule (fixedPart ρ).toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.symm.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.symm.sup_eq_top)⟩
  refine ⟨U, Submodule.finrank_add_eq_of_isCompl hc, fun K => ?_⟩
  have h₀ : score (fixedPart ρ).toRepresentation K = 0 := by
    simp [score, avgFix, avgSq, Representation.character, fixedPart_trivial]
  have hs := score_add_of_character (character_of_isCompl hc) K
  rw [h₀, add_zero] at hs
  exact hs.symm

namespace Filtration

theorem conductor_active_bound (F : Filtration G) {e : ℝ}
    (he : 0 ≤ e) (laws : F.LocalLaws e) :
    F.variation ρ ≤ 2 * e *
      ((Module.finrank ℂ V : ℝ) - Module.finrank ℂ ρ.invariants) := by
  obtain ⟨U, hd, hs⟩ := exists_movingPart ρ
  have hd' : (Module.finrank ℂ U.toSubmodule : ℝ) + Module.finrank ℂ ρ.invariants =
      Module.finrank ℂ V := by exact_mod_cast hd
  have hb := (F.conductor_bounds he laws U.toRepresentation).2.2
  rw [← hd', add_sub_cancel_right]
  simpa only [variation, hs] using hb

theorem inertia_active_bound {P : Subgroup G} (F : Filtration P) {e : ℝ}
    (he : 0 ≤ e) (laws : F.LocalLaws (e * (Nat.card G : ℝ) / Nat.card P)) :
    (∑ i ∈ Finset.range F.len, wt ((F.grp i).map P.subtype) *
      |score ρ ((F.grp i).map P.subtype)|) ≤
        2 * e * ((Module.finrank ℂ V : ℝ) -
          Module.finrank ℂ (Representation.invariants (ρ.comp P.subtype))) := by
  have he' : 0 ≤ e * (Nat.card G : ℝ) / Nat.card P :=
    div_nonneg (mul_nonneg he (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [inertia_variation]
  refine (mul_le_mul_of_nonneg_left
    (F.conductor_active_bound (ρ.comp P.subtype) he' laws) (wt_pos P).le).trans_eq ?_
  rw [← mul_assoc, mul_left_comm (wt P) 2, wt_scale_cancel]

/-- In terms of the actual symmetric and alternating powers, only the
codimension of the wild fixed space occurs in the upper bound. -/
theorem inertia_swan_active_bound {P : Subgroup G} (F : Filtration P) {e : ℝ}
    (he : 0 ≤ e) (laws : F.LocalLaws (e * (Nat.card G : ℝ) / Nat.card P)) :
    0 ≤ F.inertiaSwan ρ - F.inertiaSwan (symSq ρ) + F.inertiaSwan (altSq ρ) ∧
    F.inertiaSwan ρ - F.inertiaSwan (symSq ρ) + F.inertiaSwan (altSq ρ) ≤
      2 * e * fixedCodim ρ P := by
  have hb := inertia_conductor_bounds P F he laws ρ
  rw [← F.inertia_delta_eq_swan ρ, ← inertia_delta P F ρ]
  exact ⟨hb.1, hb.2.1.trans (F.inertia_active_bound ρ he laws)⟩

end Filtration
end Swan
