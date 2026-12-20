module

public import Swan.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Projection

/-!
# Endomorphisms that commute with a subgroup

For the first ramification subgroup on which irreducibility fails, Maschke's
theorem gives a proper nonzero equivariant projection. On the preceding
subgroup, Schur's lemma identifies every equivariant endomorphism with a scalar.
-/

@[expose] public section

noncomputable section

namespace Swan

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {K : Subgroup G}

/-- Mathlib includes nontriviality in irreducibility, while `Firm` records
only the condition on invariant submodules. -/
theorem irr_iff_firm [Nontrivial V] :
    Representation.IsIrreducible (ρ.comp K.subtype) ↔ Firm ρ K := by
  constructor
  · intro hi W hW
    let W' : Subrepresentation (ρ.comp K.subtype) :=
      ⟨W, fun g _ hv => hW g.val g.property _ hv⟩
    rcases hi.eq_bot_or_eq_top W' with h | h
    · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule h)
  · intro hf
    have : Nontrivial (Subrepresentation (ρ.comp K.subtype)) :=
      ⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Submodule ℂ V) ≠ ⊤)
        (congrArg Subrepresentation.toSubmodule h)⟩
    refine ⟨fun W => ?_⟩
    rcases hf W.toSubmodule (fun g hg v hv =>
      W.apply_mem_toSubmodule ⟨g, hg⟩ hv) with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- Schur's lemma on a subgroup, including the zero space. -/
theorem scalar_of_firm [FiniteDimensional ℂ V] (hf : Firm ρ K)
    {T : Module.End ℂ V} (hc : Co ρ K T) : Scalar T := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨0, Subsingleton.elim _ _⟩
  | inr h =>
    let σ : Representation ℂ K V := ρ.comp K.subtype
    have : σ.IsIrreducible := irr_iff_firm.mpr hf
    let F : σ.IntertwiningMap σ :=
      ⟨T, fun g => (hc g.val g.property).symm⟩
    obtain ⟨a, ha⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := σ)).2 F
    rw [Representation.IntertwiningMap.algebraMap_apply] at ha
    exact ⟨a, congrArg Representation.IntertwiningMap.toLinearMap ha.symm⟩

/-- The projection onto a proper nonzero invariant subspace, along a
Maschke complement, is an equivariant nonscalar endomorphism. -/
theorem exists_nonscalar [Finite G] (hf : ¬ Firm ρ K) :
    ∃ T, Co ρ K T ∧ ¬ Scalar T := by
  classical
  unfold Firm at hf
  push Not at hf
  obtain ⟨W, hW, hbot, htop⟩ := hf
  let σ : Representation ℂ K V := ρ.comp K.subtype
  let W' : Subrepresentation σ := ⟨W, fun g _ hv => hW g.val g.property _ hv⟩
  have : NeZero (Nat.card K : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨U', hU'⟩ := exists_isCompl W'
  let U := U'.toSubmodule
  have hWU : IsCompl W U :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hU'.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hU'.sup_eq_top)⟩
  let T : Module.End ℂ V := W.projection U hWU
  refine ⟨T, ?_, ?_⟩
  · intro g hg
    apply LinearMap.ext_on_codisjoint hWU.codisjoint
    · intro v hv
      change ρ g (W.projection U hWU v) = W.projection U hWU (ρ g v)
      rw [Submodule.projection_apply_of_mem_left hWU hv,
        Submodule.projection_apply_of_mem_left hWU (hW g hg v hv)]
    · intro v hv
      have hgv : ρ g v ∈ U := U'.apply_mem_toSubmodule ⟨g, hg⟩ hv
      change ρ g (W.projection U hWU v) = W.projection U hWU (ρ g v)
      rw [Submodule.projection_apply_of_mem_right hWU hv, map_zero,
        Submodule.projection_apply_of_mem_right hWU hgv]
  · rintro ⟨a, ha⟩
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
    have hfix : T v = v := Submodule.projection_apply_of_mem_left hWU hv
    rw [ha, LinearMap.smul_apply, one_apply_eq_self] at hfix
    have ha1 : a = 1 := smul_left_injective ℂ hv0 (hfix.trans (one_smul ℂ v).symm)
    rw [ha1, one_smul] at ha
    apply htop
    refine Submodule.eq_top_iff'.mpr fun w => ?_
    have hw : T w ∈ W := Submodule.projection_apply_mem hWU w
    rwa [ha, one_apply_eq_self] at hw

end Swan
