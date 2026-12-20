module

public import Swan.JumpQuotient
public import Swan.TopStep
public import Swan.TowerEmbedding
public import Swan.PeakBounds

/-!
# The tower of any cyclic action on a complete DVR

At the last involution the estimates come from the two conjugates of
one uniformizer. All previous jumps and norm images are transported from
the fixed ring of that involution.
-/

@[expose] public section

noncomputable section
namespace Swan.DVR
open IsLocalRing
universe u v

variable {G : Type u} [Group G] [Finite G]
    {R : Type v} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharP (ResidueField R) 2] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R]
    [MulSemiringAction G R] [FaithfulSMul G R]
    {π : R} (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)

set_option maxHeartbeats 700000 in
private theorem cyclic_stages (n : ℕ) {g : G}
    (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x) (hc : Nat.card G = 2 ^ n)
    (i : ℕ) (hi : i < n) :
    Tower.Stage (Fractions.action R (MulSemiringAction.toRingAut G R g))
      (PeakBounds.W π) n i ((filtration hπ hr hG).jumps g (i + 1)) := by
  induction n generalizing G R i with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    obtain ⟨hne, hτ, hz, _⟩ := Filtration.last_involution hg hc
    let τ := g ^ 2 ^ n
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
    · let := zpowers_normal hz
      let := quotient_faithful (R := R) hτ
      have hcard : Nat.card (G ⧸ Subgroup.zpowers τ) = 2 ^ n := by
        apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
        rw [quotient_card hτ hne, hc, pow_succ]
      have earlier := ih (fixedNorm_irreducible hπ hr hG hne hτ)
        (quotient_trivialResidue τ hr) (quotient_pgroup τ hG)
        (generator_quotient (τ := τ) hg) hcard i hi'
      rw [jumps_quotient hπ hr hG hg hc hτ hne rfl hi']
      exact (Tower.quadratic_extension hπ hr hτ g n rfl).stage hi' earlier
    · apply Tower.TopStep.stage
      rw [← map_pow, ← map_pow]
      exact Tower.TopStep.of_wildDepth hπ hr hG hτ hne

/-- Realization of the complete tower with the intrinsic lower jumps. -/
theorem cyclic_tower {g : G} {n : ℕ} (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hc : Nat.card G = 2 ^ n) :
    let σ := Fractions.action R (MulSemiringAction.toRingAut G R g)
    NormBreak.Quadratic σ n ((filtration hπ hr hG).jumps g)
      (Tower.level σ (PeakBounds.W π) n) ∧ NormSquare.Input σ n := by
  exact Tower.assemble rfl ((filtration hπ hr hG).jumps_strict hg hc)
    (cyclic_stages hπ hr hG n hg hc)

end Swan.DVR
