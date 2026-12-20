module

public import Swan.IntrinsicInvariance
public import Swan.BaseValuation

/-!
# Swan exponents of symmetric and exterior squares

The Galois action on the ring must be faithful. The representation on the
complex vector space need not be faithful or irreducible.
-/

@[expose] public section

noncomputable section
namespace Swan
open DVR IsLocalRing IsDiscreteValuationRing
universe u v w

variable (R : Type v) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharP (ResidueField R) 2] [Finite (ResidueField R)]
    {G : Type u} [Group G] [Finite G] [MulSemiringAction G R] [FaithfulSMul G R]
    {V : Type w} [AddCommGroup V] [Module ℂ V]

theorem eventually_trivial (G : Type u) [Group G] [Finite G]
    [MulSemiringAction G R] [FaithfulSMul G R] : ∃ n : ℕ, idealRam G R (n + 1) = ⊥ := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  exact ⟨length (ram G π 1) π,
    (ram_eq_idealRam G hπ _).symm.trans (last_ram G hπ _ le_rfl)⟩

open scoped Classical in
/-- Sum of weighted fixed-space codimensions over all positive lower layers. -/
def swanExponent (ρ : Representation ℂ G V) : ℝ :=
  swanWithInertia (idealRam G R 0) (fun i => idealRam G R (i + 1))
    (Nat.find (eventually_trivial R G)) ρ

theorem swanExponent_eq {π : R} (hπ : Irreducible π) (ρ : Representation ℂ G V) :
    swanExponent R ρ = DVR.exponent π ρ := by
  classical
  exact (exponent_eq_idealRam hπ ρ (Nat.find_spec (eventually_trivial R G))).symm

/-- The conventional lower-numbering formula at any cutoff past the last jump. -/
theorem swanExponent_formula (ρ : Representation ℂ G V) {l : ℕ}
    (h : idealRam G R (l + 1) = ⊥) :
    swanExponent R ρ = ∑ i ∈ Finset.range l,
      (Nat.card (idealRam G R (i + 1)) : ℝ) / Nat.card (idealRam G R 0) *
        ((Module.finrank ℂ V : ℝ) -
          Module.finrank ℂ (Representation.invariants (ρ.comp (idealRam G R (i + 1)).subtype))) := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  exact (swanExponent_eq R hπ ρ).trans (exponent_eq_idealRam hπ ρ h)

variable [IsAdicComplete (maximalIdeal R) R] [FiniteDimensional ℂ V]

/-- Henniart–Oi, Conjecture 3.1, including equal characteristic. -/
theorem henniart_oi (ρ : Representation ℂ G V) :
    swanExponent R (symSq ρ) - swanExponent R (altSq ρ) ≤ swanExponent R ρ := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  simp only [swanExponent_eq R hπ]
  exact DVR.henniart_oi hπ ρ

/-- The upper bound uses the valuation of 2 in the fixed ring and the
codimension of the subspace fixed by wild inertia. -/
theorem mixed_bound (h2 : (2 : R) ≠ 0) (ρ : Representation ℂ G V)
    {p : FixedPoints.subring R G} (hp : Irreducible p) :
    0 ≤ swanExponent R ρ - swanExponent R (symSq ρ) + swanExponent R (altSq ρ) ∧
    swanExponent R ρ - swanExponent R (symSq ρ) + swanExponent R (altSq ρ) ≤
      2 * (multiplicity p (2 : FixedPoints.subring R G) : ℝ) *
        fixedCodim ρ (idealRam G R 1) := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  have h := DVR.sandwich hπ h2 ρ
  rw [base_multiplicity_two_div hπ hp, ram_eq_idealRam G hπ 1] at h
  simpa only [swanExponent_eq R hπ] using h

end Swan
