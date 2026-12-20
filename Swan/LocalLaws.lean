module

public import Swan.CharacterLaw
public import Swan.General

/-!
# Arithmetic input derived from the action on the top ring

Both characteristic cases allow the same finite descent. In mixed
characteristic the ramification parameter is the valuation of two upstairs
divided by the order of the wild group. In equal characteristic any integer
larger than the cutoff is sufficient.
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

/-- Integer-valuedness of the Swan exponent of a character of a wild group. -/
theorem cost_integral (χ : G →* ℂ) :
    ∃ m : ℕ, (filtration hπ hr hG).cost χ = m := by
  obtain ⟨d, hd⟩ := card_dvd_multiplicity_two hπ hr hG
  exact (square_law hπ hr hG χ d (fun _ => hd)).integral

theorem local_laws_mixed (h2 : (2 : R) ≠ 0) :
    (filtration hπ hr hG).LocalLaws
      ((multiplicity π (2 : R) : ℝ) / Nat.card G) := by
  obtain ⟨d, hd⟩ := card_dvd_multiplicity_two hπ hr hG
  have hpos : (Nat.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [hd, Nat.cast_mul, mul_div_cancel_left₀ _ hpos]
  apply Filtration.LocalLaws.of_subgroups
  intro H
  rw [← Nat.cast_mul]
  apply lineLaw_sub hπ hr hG H
  have hh : multiplicity π (2 : R) = Nat.card H * (d * H.index) := by
    rw [hd, ← H.index_mul_card]
    ac_rfl
  have hs (χ : H →* ℂ) :=
    (square_law hπ (sub_trivialResidue H hr) (hG.to_subgroup H) χ (d * H.index)
      (fun _ => hh)).mixed h2
  exact ⟨fun χ => (hs χ).1, fun χ => (hs χ).2⟩

theorem local_laws_equal (h2 : (2 : R) = 0) :
    (filtration hπ hr hG).LocalLaws ((length G π : ℝ) + 1) := by
  apply Filtration.LocalLaws.of_subgroups
  intro H
  constructor
  · intro χ
    rw [cost_sub hπ hr hG H, cost_sub hπ hr hG H]
    have hs := square_law hπ (sub_trivialResidue H hr) (hG.to_subgroup H) χ 0
      (fun hn => (hn h2).elim)
    exact (min_le_left _ _).trans (hs.equal h2)
  · intro χ hc
    have hp : 1 ≤ (H.index : ℝ) := by exact_mod_cast H.index_pos
    have hn := Nat.cast_nonneg (α := ℝ) (length G π)
    have hl := ((filtration hπ hr hG).sub H).cost_le χ
    change _ ≤ (length G π : ℝ) at hl
    have hh := le_mul_of_one_le_right (add_nonneg hn zero_le_one) hp
    exact (not_lt_of_ge (by linarith only [hh, hn, hl]) hc).elim

theorem local_laws :
    ∃ e : ℝ, 1 ≤ e ∧ (filtration hπ hr hG).LocalLaws e := by
  by_cases h2 : (2 : R) = 0
  · exact ⟨_, le_add_of_nonneg_left (Nat.cast_nonneg _), local_laws_equal hπ hr hG h2⟩
  refine ⟨_, ?_, local_laws_mixed hπ hr hG h2⟩
  obtain ⟨d, hd⟩ := card_dvd_multiplicity_two hπ hr hG
  have hf := hπ.prime.finiteMultiplicity_iff_ne_zero.mpr h2
  have hpos : 1 ≤ multiplicity π (2 : R) :=
    hf.pow_dvd_iff_le_multiplicity.mp (by simpa using dvd_two hπ)
  have hd' : 1 ≤ d := by
    apply Nat.one_le_iff_ne_zero.mpr
    rintro rfl
    rw [hd, Nat.mul_zero] at hpos
    exact Nat.not_succ_le_zero _ hpos
  rw [hd, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Nat.card_pos).ne']
  exact_mod_cast hd'

end Swan.DVR
