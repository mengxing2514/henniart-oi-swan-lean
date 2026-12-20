module

public import Swan.Intrinsic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The strict orthogonal inequality under the hypothesis G = G₁

For a nontrivial irreducible representation of a fully wild group, a
nonzero invariant symmetric form excludes an invariant alternating form.
The first wild layer has weight one, so the nonsymplectic bound gives a
gap of at least one.
-/

@[expose] public section

namespace Swan

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Irreducibility of the ambient representation implies the invariant
subspace condition on the whole group. -/
theorem firm_top_of_irreducible (ρ : Representation ℂ G V) [hi : ρ.IsIrreducible] :
    Firm ρ ⊤ := by
  intro W hW
  let U : Subrepresentation ρ := ⟨W, fun g v hv => hW g (Subgroup.mem_top g) v hv⟩
  rcases hi.eq_bot_or_eq_top U with h | h
  · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule h)

theorem active_top_iff_not_isTrivial (ρ : Representation ℂ G V) :
    Active ρ ⊤ ↔ ¬ ρ.IsTrivial := by
  constructor
  · rintro ⟨g, _, v, hv⟩ ht
    exact hv (ρ.isTrivial_apply g v)
  · intro hn
    by_contra ha
    apply hn
    refine ⟨fun g => ?_⟩
    ext v
    exact Classical.byContradiction fun h => ha ⟨g, Subgroup.mem_top g, v, h⟩

theorem hasSign_one_iff_symmetric (ρ : Representation ℂ G V) :
    HasSign ρ ⊤ 1 ↔ ∃ B : LinearMap.BilinForm ℂ V, B ≠ 0 ∧ B.IsSymm ∧
      ∀ (g : G) (v w : V), B (ρ g v) (ρ g w) = B v w := by
  constructor
  · rintro ⟨B, hB, hInv, hflip⟩
    refine ⟨B, hB, ⟨fun x y => ?_⟩, fun g => hInv g (Subgroup.mem_top g)⟩
    simpa only [Complex.ofReal_one, one_mul] using hflip y x
  · rintro ⟨B, hB, hsym, hInv⟩
    refine ⟨B, hB, fun g _ => hInv g, fun x y => ?_⟩
    rw [Complex.ofReal_one, one_mul, hsym.eq y x]

theorem live_comp_subtype_iff (ρ : Representation ℂ G V) (P : Subgroup G) :
    Live (ρ.comp P.subtype) ⊤ ↔ Live ρ P := by
  simp [Live, Firm, Active, Subtype.forall, Subtype.exists]

theorem hasSign_comp_subtype_iff (ρ : Representation ℂ G V) (P : Subgroup G) (a : ℝ) :
    HasSign (ρ.comp P.subtype) ⊤ a ↔ HasSign ρ P a := by
  simp [HasSign, InvForm, Subtype.forall]

variable [FiniteDimensional ℂ V]

/-- Uniqueness of the sign rules out the symplectic case, even without
assuming that the given symmetric form is nondegenerate. -/
theorem HasSign.not_symplectic {ρ : Representation ℂ G V} [ρ.IsIrreducible]
    (ho : HasSign ρ ⊤ 1) : ¬ HasSign ρ ⊤ (-1) := by
  intro hs
  have he := sign_unique (firm_top_of_irreducible ρ) ho hs
  norm_num at he

namespace DVR

open IsLocalRing

variable [Finite G] {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CharP (ResidueField R) 2] [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
  [MulSemiringAction G R] [FaithfulSMul G R] {π : R}

/-- The normalized first wild weight is one when the whole group is wild. -/
theorem nonsymplectic_gap (hπ : Irreducible π) (hG : ram G π 1 = ⊤)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (ha : Active ρ ⊤)
    (hns : ¬ HasSign ρ ⊤ (-1)) :
    1 ≤ exponent π ρ - exponent π (symSq ρ) + exponent π (altSq ρ) := by
  have hi : ram G π 0 = ⊤ := top_unique (hG ▸ ram_anti G π (Nat.zero_le 1))
  have hl : Live (ρ.comp (ram G π 1).subtype) ⊤ := by
    rw [live_comp_subtype_iff, hG]
    exact ⟨firm_top_of_irreducible ρ, ha⟩
  have hn : ¬ HasSign (ρ.comp (ram G π 1).subtype) ⊤ (-1) := by
    rwa [hasSign_comp_subtype_iff, hG]
  have hp : (Nat.card (⊤ : Subgroup G) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h := strict_gap hπ ρ hl hn
  rwa [hG, hi, div_self hp] at h

theorem nonsymplectic_strict (hπ : Irreducible π) (hG : ram G π 1 = ⊤)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (ha : Active ρ ⊤)
    (hns : ¬ HasSign ρ ⊤ (-1)) :
    exponent π (symSq ρ) - exponent π (altSq ρ) < exponent π ρ := by
  linarith only [nonsymplectic_gap hπ hG ρ ha hns]

/-- A quantitative form of the orthogonal inequality. -/
theorem orthogonal_gap (hπ : Irreducible π) (hG : ram G π 1 = ⊤)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (ha : Active ρ ⊤)
    (ho : HasSign ρ ⊤ 1) :
    1 ≤ exponent π ρ - exponent π (symSq ρ) + exponent π (altSq ρ) :=
  nonsymplectic_gap hπ hG ρ ha ho.not_symplectic

/-- Henniart and Oi, Conjecture 3.14, under the standing assumption G = G₁. -/
theorem henniart_oi_3_14 (hπ : Irreducible π) (hG : ram G π 1 = ⊤)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (ha : Active ρ ⊤)
    (ho : HasSign ρ ⊤ 1) :
    exponent π (symSq ρ) - exponent π (altSq ρ) < exponent π ρ :=
  nonsymplectic_strict hπ hG ρ ha ho.not_symplectic

/-- A version whose representation hypotheses use Mathlib's predicates directly. -/
theorem orthogonal_gap_of_form (hπ : Irreducible π) (hG : ram G π 1 = ⊤)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (ha : ¬ ρ.IsTrivial)
    (B : LinearMap.BilinForm ℂ V) (hB : B ≠ 0) (hs : B.IsSymm)
    (hinv : ∀ (g : G) (v w : V), B (ρ g v) (ρ g w) = B v w) :
    1 ≤ exponent π ρ - exponent π (symSq ρ) + exponent π (altSq ρ) :=
  orthogonal_gap hπ hG ρ ((active_top_iff_not_isTrivial ρ).mpr ha)
    ((hasSign_one_iff_symmetric ρ).mpr ⟨B, hB, hs, hinv⟩)

end DVR
end Swan
