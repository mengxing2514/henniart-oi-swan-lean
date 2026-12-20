module

public import Swan.LocalMixed
public import Swan.Orthogonal

/-! # Strictness over local fields and the change in the gap at a quadratic step -/

@[expose] public section
noncomputable section

namespace Swan.LocalField
open ValuativeRel IsLocalRing IsDiscreteValuationRing

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ContinuousSMul F E]
    [FiniteDimensional F E] [CharP 𝓀[F] 2]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The quantitative form of Conjecture 3.14, with wild inertia defined by
the action on the integers modulo the square of the maximal ideal. -/
theorem orthogonal_gap_of_form (hG : DVR.idealRam Gal(E/F) 𝒪[E] 1 = ⊤)
    (ρ : Representation ℂ Gal(E/F) V) [ρ.IsIrreducible] (ha : ¬ ρ.IsTrivial)
    (B : LinearMap.BilinForm ℂ V) (hB : B ≠ 0) (hs : B.IsSymm)
    (hinv : ∀ (g : Gal(E/F)) (v w : V), B (ρ g v) (ρ g w) = B v w) :
    1 ≤ exponent ρ - exponent (symSq ρ) + exponent (altSq ρ) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  let := isUniformAddGroup_of_addCommGroup (G := E)
  let := residueChar_two F E
  obtain ⟨π, hπ⟩ := exists_irreducible 𝒪[E]
  have hw := (DVR.ram_eq_idealRam Gal(E/F) hπ 1).trans hG
  simpa only [exponent, swanExponent_eq 𝒪[E] hπ] using
    DVR.orthogonal_gap_of_form hπ hw ρ ha B hB hs hinv

end Swan.LocalField

namespace Swan.Filtration

/-- For the cut at the last irreducible layer, either sign of the change
in the gap is bounded by the gap of the half-dimensional representation. -/
theorem change_at_cut {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (F : Filtration G) {e : ℝ} (he : 0 ≤ e) (laws : F.LocalLaws e)
    (ρ : Representation ℂ G V) (h : Live ρ ⊤) (hd : 1 < Module.finrank ℂ V)
    {χ : G →* ℂ} {T : Module.End ℂ V} (cut : F.AtCut ρ χ T) :
    let d := (F.sub χ.ker).delta (positive cut.split)
    |F.delta ρ - d| ≤ d := by
  have hs := F.step ρ he laws.here h hd cut
  have hb := (F.sub χ.ker).irreducible_bounds (mul_nonneg (by norm_num) he)
    (laws.sub cut.two cut.hit) (positive cut.split) (F.child_top ρ h hd cut)
  have ht := hs.le_child_min.trans hb.lower
  let p := F.profile e ρ
  let q := (F.sub χ.ker).profile (2 * e) (positive cut.split)
  change |p.D - q.D| ≤ q.D
  apply abs_le.mpr
  constructor
  · linarith only [hs.delta, hs.signed_interval.1, ht, hs.c_nonneg]
  · linarith only [hs.delta, hs.signed_interval.2, ht, hs.c_nonneg]

end Swan.Filtration
