module

public import Swan.Branch
public import Swan.Base
public import Swan.Strict
public import Swan.Inertia
public import Swan.Depth

/-!
# The Swan bounds over all intermediate fields

The induction varies both the group and the representation space.
The only arithmetic information is imposed on one-dimensional characters.
-/

@[expose] public section

noncomputable section

namespace Swan.Filtration
universe u v

private theorem descend (n : ℕ) :
    ∀ {G : Type u} [Group G] [Finite G] (F : Filtration G)
      {e : ℝ}, 0 ≤ e → F.LocalLaws e →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Live ρ ⊤ → Module.finrank ℂ V = n →
      (F.profile e ρ).Chain := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ F e he laws V _ _ _ ρ h hdim
    have hp := h.2.finrank_pos
    by_cases ho : Module.finrank ℂ V = 1
    · exact .base (F.base laws.here ρ ho)
    have hd : 1 < Module.finrank ℂ V := by omega
    obtain ⟨χ, T, cut⟩ := F.exists_cut ρ h hd
    have hhalf := cut.split.half cut.hit
    have hlt : Module.finrank ℂ (posSpace T) < n := by omega
    refine .step (F.step ρ he laws.here h hd cut) ?_
    exact ih _ hlt (F.sub χ.ker) (mul_nonneg (by norm_num) he)
      (laws.sub cut.two cut.hit) (positive cut.split) (F.child_top ρ h hd cut) rfl

variable {G : Type u} [Group G] [Finite G] (F : Filtration G)
    {e : ℝ} {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Existence of the entire dimension-halving descent, with all local inequalities. -/
theorem chain (he : 0 ≤ e) (laws : F.LocalLaws e) (ρ : Representation ℂ G V)
    (h : Live ρ ⊤) : (F.profile e ρ).Chain := descend _ F he laws ρ h rfl

theorem irreducible_bounds (he : 0 ≤ e) (laws : F.LocalLaws e) (ρ : Representation ℂ G V)
    (h : Live ρ ⊤) : (F.profile e ρ).Bounds := (F.chain he laws ρ h).bounds

/-- Absolute values may be taken layer by layer, even for reducible representations. -/
theorem conductor_bounds (he : 0 ≤ e) (laws : F.LocalLaws e) (ρ : Representation ℂ G V) :
    0 ≤ F.delta ρ ∧ F.delta ρ ≤ F.variation ρ ∧
      F.variation ρ ≤ 2 * e * Module.finrank ℂ V :=
  F.arbitrary he (fun σ h => F.irreducible_bounds he laws σ h) ρ

theorem conductor_strict (he : 0 < e) (laws : F.LocalLaws e) (ρ : Representation ℂ G V)
    (h : Live ρ ⊤) (hns : ¬ HasSign ρ ⊤ (-1)) : 0 < F.delta ρ :=
  F.strict he ρ h (F.irreducible_bounds he.le laws ρ h) hns

theorem conductor_gap (he : 1 ≤ e) (laws : F.LocalLaws e) (ρ : Representation ℂ G V)
    (h : Live ρ ⊤) (hns : ¬ HasSign ρ ⊤ (-1)) : 1 ≤ F.delta ρ := by
  have hb := F.irreducible_bounds (zero_le_one.trans he) laws ρ h
  simpa only [min_eq_left he] using F.min_one_le_delta ρ h hb hns

theorem depth_bounds (he : 0 ≤ e) (laws : F.LocalLaws e) :
    (F.involutionDepthSum : ℝ) ≤ 2 * e * ((Nat.card G : ℝ) - 1) ∧
    (F.fullInvolutionDepthSum : ℝ) ≤ (2 * e + 1) * ((Nat.card G : ℝ) - 1) := by
  obtain ⟨_, hl, hu⟩ := F.conductor_bounds he laws (reducedRegular G)
  exact ⟨F.involutionDepthSum_upper (hl.trans hu),
    F.fullInvolutionDepthSum_upper (hl.trans hu)⟩

/-- In this formulation the top group is inertia and P is wild inertia. -/
theorem inertia_conductor_bounds (P : Subgroup G) (A : Filtration P)
    (he : 0 ≤ e) (laws : A.LocalLaws (e * (Nat.card G : ℝ) / Nat.card P))
    (ρ : Representation ℂ G V) :
    0 ≤ (∑ i ∈ Finset.range A.len, wt ((A.grp i).map P.subtype) *
      score ρ ((A.grp i).map P.subtype)) ∧
    (∑ i ∈ Finset.range A.len, wt ((A.grp i).map P.subtype) *
      score ρ ((A.grp i).map P.subtype)) ≤
    (∑ i ∈ Finset.range A.len, wt ((A.grp i).map P.subtype) *
      |score ρ ((A.grp i).map P.subtype)|) ∧
    (∑ i ∈ Finset.range A.len, wt ((A.grp i).map P.subtype) *
      |score ρ ((A.grp i).map P.subtype)|) ≤ 2 * e * Module.finrank ℂ V := by
  have he' : 0 ≤ e * (Nat.card G : ℝ) / Nat.card P :=
    div_nonneg (mul_nonneg he (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact A.inertia_bounds P ρ (e := e) (A.conductor_bounds he' laws (ρ.comp P.subtype))

end Swan.Filtration
