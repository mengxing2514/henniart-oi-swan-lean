module

public import Swan.Concrete
public import Swan.Ramification

/-!
# The Swan inequality in residue characteristic two

Start with a faithful finite group of automorphisms of a complete discrete
valuation ring, with finite residue field of characteristic two. The lower
groups use the action on every ring element. The Swan sum starts at G₁
and has denominator |G₀|. All representations are finite dimensional over ℂ.
-/

@[expose] public section

noncomputable section
namespace Swan.DVR

open IsLocalRing
universe u v w

variable {G : Type u} [Group G] [Finite G] {R : Type v} [CommRing R]
  [MulSemiringAction G R] {π : R}
  {V : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Swan conductor exponent, summed through the last possible nonzero layer.
The upper limit is the largest displacement multiplicity on wild inertia. -/
def exponent (π : R) (ρ : Representation ℂ G V) : ℝ :=
  swanWithInertia (ram G π 0) (fun i => ram G π (i + 1))
    (length (ram G π 1) π) ρ

variable [IsDomain R] [IsDiscreteValuationRing R] [CharP (ResidueField R) 2]
    [Finite (ResidueField R)] [FaithfulSMul G R]

omit [FiniteDimensional ℂ V] in
theorem exponent_eq (hπ : Irreducible π) (ρ : Representation ℂ G V) :
    exponent π ρ =
      (filtration hπ (ram_residue G hπ) (ram_pgroup G hπ)).generalSwan (ram G π 0) ρ := by
  simp only [exponent, Filtration.generalSwan, ram_eq_map]
  rfl

theorem last_ram (G : Type*) [Group G] [Finite G] [MulSemiringAction G R] [FaithfulSMul G R]
    (hπ : Irreducible π) (i : ℕ) (h : length (ram G π 1) π ≤ i) :
    ram G π (i + 1) = ⊥ := by
  let F := filtration hπ (ram_residue G hπ) (ram_pgroup G hπ)
  rw [← ram_eq_map hπ, F.last i h, Subgroup.map_bot]

variable [IsAdicComplete (maximalIdeal R) R]

/-- Henniart and Oi, Conjecture 3.1. -/
theorem henniart_oi (hπ : Irreducible π) (ρ : Representation ℂ G V) :
    exponent π (symSq ρ) - exponent π (altSq ρ) ≤ exponent π ρ := by
  simp only [exponent_eq hπ]
  exact comparison hπ (ram_residue G hπ) (ram_pgroup G hπ) (ram G π 0) ρ

/-- A lower gap for nontrivial irreducible nonsymplectic wild restrictions. -/
theorem strict_gap (hπ : Irreducible π) (ρ : Representation ℂ G V)
    (hl : Live (ρ.comp (ram G π 1).subtype) ⊤)
    (hns : ¬ HasSign (ρ.comp (ram G π 1).subtype) ⊤ (-1)) :
    (Nat.card (ram G π 1) : ℝ) / Nat.card (ram G π 0) ≤
      exponent π ρ - exponent π (symSq ρ) + exponent π (altSq ρ) := by
  simp only [exponent_eq hπ]
  exact difference_gap hπ (ram_residue G hπ) (ram_pgroup G hπ) (ram G π 0) ρ hl hns

theorem strict (hπ : Irreducible π) (ρ : Representation ℂ G V)
    (hl : Live (ρ.comp (ram G π 1).subtype) ⊤)
    (hns : ¬ HasSign (ρ.comp (ram G π 1).subtype) ⊤ (-1)) :
    exponent π (symSq ρ) - exponent π (altSq ρ) < exponent π ρ := by
  have h : 0 < (Nat.card (ram G π 1) : ℝ) / Nat.card (ram G π 0) :=
    div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  linarith only [h.trans_le (strict_gap hπ ρ hl hns)]

/-- A two-sided bound. The valuation on R is normalized by the inertia order. -/
theorem sandwich (hπ : Irreducible π) (h2 : (2 : R) ≠ 0) (ρ : Representation ℂ G V) :
    0 ≤ exponent π ρ - exponent π (symSq ρ) + exponent π (altSq ρ) ∧
    exponent π ρ - exponent π (symSq ρ) + exponent π (altSq ρ) ≤
      2 * ((multiplicity π (2 : R) : ℝ) / Nat.card (ram G π 0)) *
        fixedCodim ρ (ram G π 1) := by
  simp only [exponent_eq hπ]
  exact ⟨difference_nonneg hπ (ram_residue G hπ) (ram_pgroup G hπ) (ram G π 0) ρ,
    difference_upper hπ (ram_residue G hπ) (ram_pgroup G hπ) h2 (ram G π 0) ρ⟩

end Swan.DVR
