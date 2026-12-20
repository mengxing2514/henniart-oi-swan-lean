module

public import Swan.CyclicTower
public import Swan.CostQuotient
public import Swan.ValuationIndex
public import Swan.Intermediate

/-!
# One-dimensional Swan exponents on a complete discrete valuation ring

No comparison with a reciprocity map is assumed. For an injective character
we use the norm tower; a non-injective character descends through a central
involution in its kernel. Each step transports both conductor exponents.
-/

@[expose] public section

noncomputable section
namespace Swan.DVR
open IsLocalRing
universe u v

/-- Both last unit indices, including the numerical integrality assertion. -/
structure SquareLaw (a b : ℝ) (w : ℕ) (eqTwo : Prop) : Prop where
  integral : ∃ m : ℕ, a = m
  equal : eqTwo → 2 * b ≤ a
  mixed : ¬eqTwo → min (2 * b) (b + w) ≤ a ∧ (2 * (w : ℝ) < a → b = a - w)

variable {G : Type u} [Group G] [Finite G]
    {R : Type v} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharP (ResidueField R) 2] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R]
    [MulSemiringAction G R] [FaithfulSMul G R]
    {π : R} (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)

theorem square_law_faithful (χ : G →* ℂ) (hχ : Function.Injective χ)
    (w : ℕ) (hw : (2 : R) ≠ 0 → multiplicity π (2 : R) = Nat.card G * w) :
    let F := filtration hπ hr hG
    SquareLaw (F.cost χ) (F.cost (χ * χ)) w ((2 : R) = 0) := by
  obtain ⟨g, hg⟩ := Filtration.exists_generator_of_injective χ hχ
  obtain ⟨n, hc⟩ := hG.exists_card_eq
  let F := filtration hπ hr hG
  let γ := MulSemiringAction.toRingAut G R g
  let σ := Fractions.action R γ
  obtain ⟨q, h⟩ := cyclic_tower hπ hr hG hg hc
  have hU : Tower.level σ (PeakBounds.W π) n 0 = PeakBounds.U0 γ π n := rfl
  dsimp only
  rw [F.cost_eq_upper hg hc hχ, F.cost_sq_eq_upper hg hc hχ]
  refine ⟨?_, fun ht => PeakBounds.upper_charTwo_at q hU h n le_rfl ht, ?_⟩
  · obtain ⟨m, hm, _⟩ := q.integral h n le_rfl
    exact ⟨m, hm.symm⟩
  · intro hne
    have hu := two_eq_pow_multiplicity_mul_unit hπ hne
    rw [hw hne, hc] at hu
    refine ⟨PeakBounds.upper_square_at q hU h n le_rfl ?_,
      PeakBounds.upper_high_at q hU h n le_rfl hπ hu⟩
    obtain ⟨u, hu⟩ := hu
    exact ⟨u, hu⟩

set_option maxHeartbeats 550000 in
/-- Descent through the kernel, preserving the values for χ and χ². -/
theorem square_law (χ : G →* ℂ)
    (w : ℕ) (hw : (2 : R) ≠ 0 → multiplicity π (2 : R) = Nat.card G * w) :
    let F := filtration hπ hr hG
    SquareLaw (F.cost χ) (F.cost (χ * χ)) w ((2 : R) = 0) := by
  generalize hn : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing R G with
  | ind n ih =>
    by_cases hf : Function.Injective χ
    · exact square_law_faithful hπ hr hG χ hf w hw
    obtain ⟨τ, hne, hτ, hz, hk⟩ := kernel_pair hG χ hf
    let := zpowers_normal hz
    let := quotient_faithful (R := R) hτ
    let S := fixedRing τ R
    let Q := G ⧸ Subgroup.zpowers τ
    let piDown := fixedNorm hτ π
    have hcard := quotient_card hτ hne
    have hlt : Nat.card Q < n := by
      have hpos : 0 < Nat.card G := Nat.card_pos
      unfold Q
      omega
    have hcoe : ((2 : S) : R) = (2 : R) := by
      rw [← one_add_one_eq_two, ← one_add_one_eq_two]
      rfl
    have ht : (2 : S) = 0 ↔ (2 : R) = 0 := by
      rw [← hcoe]
      exact Subtype.ext_iff
    have hval (h2 : (2 : S) ≠ 0) : multiplicity piDown (2 : S) = Nat.card Q * w := by
      have h := fixedNorm_multiplicity hπ hr hG hτ hne (2 : S)
      rw [hcoe, hw (mt ht.mpr h2), ← hcard] at h
      unfold Q piDown
      rw [mul_comm _ 2, mul_assoc] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h.symm
    obtain ⟨ψ, rfl⟩ := quotient_character χ hk
    have hrec := ih _ hlt (fixedNorm_irreducible hπ hr hG hne hτ)
      (quotient_trivialResidue τ hr) (quotient_pgroup τ hG) ψ hval rfl
    have b := (filtration hπ hr hG).cost_comp_mk_of_pair _ hτ hne
      (wildDepth_quotient_pair hπ hr hG hτ hne)
    dsimp only at hrec ⊢
    rw [b ψ, show ψ.comp (QuotientGroup.mk' (Subgroup.zpowers τ)) *
      ψ.comp (QuotientGroup.mk' (Subgroup.zpowers τ)) =
      (ψ * ψ).comp (QuotientGroup.mk' (Subgroup.zpowers τ)) by rfl, b (ψ * ψ), ← ht]
    exact hrec

end Swan.DVR
