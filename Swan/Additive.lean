module

public import Swan.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.LinearAlgebra.Projection

/-!
# Passing a bound from irreducible representations to arbitrary ones

The split is made on the ambient group. The resulting character identity
therefore gives additivity at every member of the ramification filtration.
-/

@[expose] public section

noncomputable section
namespace Swan

universe u v

variable {G : Type u} [Group G]

/-- Maschke's complement gives two proper summands of a reducible action. -/
theorem proper_summands [Finite G] {W : Type v} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G W} (hf : ¬ Firm ρ ⊤) :
    ∃ U V : Subrepresentation ρ, U.toSubmodule ≠ ⊤ ∧ V.toSubmodule ≠ ⊤ ∧
      IsCompl U.toSubmodule V.toSubmodule := by
  classical
  unfold Firm at hf
  push Not at hf
  obtain ⟨S, hS, hbot, htop⟩ := hf
  let U : Subrepresentation ρ := ⟨S, fun g _ hv => hS g (Subgroup.mem_top g) _ hv⟩
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨V, h⟩ := exists_isCompl U
  have hc : IsCompl U.toSubmodule V.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩
  refine ⟨U, V, htop, ?_, hc⟩
  intro hv
  have hi := hc.inf_eq_bot
  rw [hv, inf_top_eq] at hi
  exact hbot hi

/-- The character of a representation split into two invariant summands. -/
theorem character_of_isCompl {W : Type v} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {ρ : Representation ℂ G W} {U V : Subrepresentation ρ}
    (hc : IsCompl U.toSubmodule V.toSubmodule) (g : G) :
    ρ.character g = U.toRepresentation.character g + V.toRepresentation.character g := by
  let e := Submodule.prodEquivOfIsCompl U.toSubmodule V.toSubmodule hc
  have hdiag : e.conj (LinearMap.prodMap (U.toRepresentation g) (V.toRepresentation g)) =
      ρ g := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective w
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.prodMap_apply]
    change ρ g x.val + ρ g y.val = ρ g (x.val + y.val)
    exact (map_add _ _ _).symm
  unfold Representation.character
  rw [← hdiag, LinearMap.trace_conj', LinearMap.trace_prodMap']

/-- A single character identity controls all subgroup scores at once. -/
theorem score_add_of_character [Finite G]
    {W U V : Type v}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G W} {σ : Representation ℂ G U} {τ : Representation ℂ G V}
    (h : ∀ g, ρ.character g = σ.character g + τ.character g) (K : Subgroup G) :
    score ρ K = score σ K + score τ K := by
  simp only [score, avgSq, avgFix, h, Finset.sum_add_distrib, mul_add, add_sub_add_comm,
    Complex.add_re]

/-- Induction on dimension, with the zero representation included in the firm case. -/
theorem firm_induction [Finite G]
    (P : ∀ (W : Type v) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
      Representation ℂ G W → Prop)
    (base : ∀ {W : Type v} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρ : Representation ℂ G W), Firm ρ ⊤ → P W ρ)
    (add : ∀ {W U V : Type v}
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G W) (σ : Representation ℂ G U) (τ : Representation ℂ G V),
      Module.finrank ℂ W = Module.finrank ℂ U + Module.finrank ℂ V →
      (∀ K : Subgroup G, score ρ K = score σ K + score τ K) →
      P U σ → P V τ → P W ρ)
    {W : Type v} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W) : P W ρ := by
  generalize hd : Module.finrank ℂ W = n
  induction n using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases hf : Firm ρ ⊤
    · exact base ρ hf
    obtain ⟨U, V, hu, hv, hc⟩ := proper_summands hf
    refine add ρ U.toRepresentation V.toRepresentation
      (Submodule.finrank_add_eq_of_isCompl hc).symm
      (score_add_of_character (character_of_isCompl hc)) ?_ ?_
    · exact ih _ (hd ▸ Submodule.finrank_lt hu) U.toRepresentation rfl
    · exact ih _ (hd ▸ Submodule.finrank_lt hv) V.toRepresentation rfl

end Swan
