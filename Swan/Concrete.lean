module

public import Swan.LocalLaws

/-!
# The Swan inequality for an action on a complete discrete valuation ring

G is the ambient group of the given representation. P acts faithfully on
the ring R. For local Galois representations it is wild inertia, and I is
inertia. No hypothesis involves character conductors or their estimates.
-/

@[expose] public section

noncomputable section
namespace Swan.DVR

open IsLocalRing
universe u v w

variable {G : Type u} [Group G] [Finite G] {P : Subgroup G}
  {R : Type v} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CharP (ResidueField R) 2] [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
  [MulSemiringAction P R] [FaithfulSMul P R] {π : R}
  (hπ : Irreducible π) (hr : TrivialResidue P R) (hP : IsPGroup 2 P)
  {V : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The lower bound, valid also in equal characteristic two. -/
theorem difference_nonneg (I : Subgroup G) (ρ : Representation ℂ G V) :
    let F := filtration hπ hr hP
    0 ≤ F.generalSwan I ρ - F.generalSwan I (symSq ρ) + F.generalSwan I (altSq ρ) := by
  let F := filtration hπ hr hP
  obtain ⟨e, he, laws⟩ := local_laws hπ hr hP
  dsimp only
  rw [← F.general_delta_eq_swan I ρ]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (F.conductor_bounds (zero_le_one.trans he) laws (ρ.comp P.subtype)).1

theorem comparison (I : Subgroup G) (ρ : Representation ℂ G V) :
    let F := filtration hπ hr hP
    F.generalSwan I (symSq ρ) - F.generalSwan I (altSq ρ) ≤ F.generalSwan I ρ := by
  have h := difference_nonneg hπ hr hP I ρ
  dsimp only at h ⊢
  linarith only [h]

/-- At the top of a wild irreducible restriction the nonsymplectic case
has a gap of at least the full weight of the first wild layer. -/
theorem difference_gap (I : Subgroup G) (ρ : Representation ℂ G V)
    (hl : Live (ρ.comp P.subtype) ⊤) (hns : ¬ HasSign (ρ.comp P.subtype) ⊤ (-1)) :
    let F := filtration hπ hr hP
    (Nat.card P : ℝ) / Nat.card I ≤
      F.generalSwan I ρ - F.generalSwan I (symSq ρ) + F.generalSwan I (altSq ρ) := by
  let F := filtration hπ hr hP
  obtain ⟨e, he, laws⟩ := local_laws hπ hr hP
  dsimp only
  rw [← F.general_delta_eq_swan I ρ]
  exact le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (F.conductor_gap he laws (ρ.comp P.subtype) hl hns)

/-- Mixed characteristic: the reversal of the comparison has a dimension bound
depending only on the moving space of wild inertia. -/
theorem difference_upper (h2 : (2 : R) ≠ 0) (I : Subgroup G) (ρ : Representation ℂ G V) :
    let F := filtration hπ hr hP
    F.generalSwan I ρ - F.generalSwan I (symSq ρ) + F.generalSwan I (altSq ρ)
      ≤ 2 * ((multiplicity π (2 : R) : ℝ) / Nat.card I) * fixedCodim ρ P := by
  let F := filtration hπ hr hP
  have laws : F.LocalLaws ((multiplicity π (2 : R) : ℝ) / Nat.card P) :=
    local_laws_mixed hπ hr hP h2
  have he : 0 ≤ (multiplicity π (2 : R) : ℝ) / Nat.card P :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  dsimp only
  rw [← F.general_delta_eq_swan I ρ]
  have hb := (F.delta_le_variation (ρ.comp P.subtype)).trans
    (F.conductor_active_bound (ρ.comp P.subtype) he laws)
  have hp : (Nat.card P : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have hratio : 0 ≤ (Nat.card P : ℝ) / Nat.card I :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left hb hratio).trans_eq ?_
  rw [← mul_assoc, mul_left_comm _ 2, div_mul_div_cancel₀' hp]
  rfl

end Swan.DVR
