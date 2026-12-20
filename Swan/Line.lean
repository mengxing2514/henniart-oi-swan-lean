module

public import Swan.Basic

/-!
# One dimensional representations on a ramification subgroup

On a line the square of a group element acts nontrivially exactly when
the square of the corresponding character does. The two character averages
thus give the difference of two indicators of activity.
-/

@[expose] public section

noncomputable section
namespace Swan

open Module
open scoped Classical

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {K : Subgroup G}

/-- Some element of the indicated subgroup has a square acting nontrivially. -/
def SquareActive (ρ : Representation ℂ G V) (K : Subgroup G) : Prop :=
  ∃ g ∈ K, ∃ x : V, ρ (g * g) x ≠ x

theorem squareActive_active (h : SquareActive ρ K) : Active ρ K := by
  obtain ⟨g, hg, x, hx⟩ := h
  exact ⟨g * g, K.mul_mem hg hg, x, hx⟩

theorem line_firm (h : finrank ℂ V = 1) (K : Subgroup G) : Firm ρ K := by
  intro W _
  by_cases hw : W = ⊥
  · exact Or.inl hw
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).mp hw
  refine Or.inr (Submodule.eq_top_iff'.mpr fun y => ?_)
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' x hx0).mp h y
  exact W.smul_mem a hx

/-- The character acts by scalars on the given line, without a change of space. -/
theorem line_character (ρ : Representation ℂ G V) (h : finrank ℂ V = 1) :
    ∃ χ : G →* ℂ, ∀ g, ρ g = χ g • (1 : Module.End ℂ V) := by
  obtain ⟨x, hx, hspan⟩ := finrank_eq_one_iff'.mp h
  choose f hf using fun g => hspan (ρ g x)
  have h1 : f 1 = 1 := by
    apply smul_left_injective ℂ hx
    dsimp only
    rw [hf, map_one, one_apply_eq_self, one_smul]
  have hmul : ∀ g g', f (g * g') = f g * f g' := by
    intro g g'
    apply smul_left_injective ℂ hx
    dsimp only
    rw [hf, map_mul, mul_apply_eq_comp, ← hf g', map_smul, ← hf g, smul_smul, mul_comm]
  let χ : G →* ℂ := ⟨⟨f, h1⟩, hmul⟩
  refine ⟨χ, fun g => ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨a, rfl⟩ := hspan y
  rw [map_smul, ← hf g, LinearMap.smul_apply, one_apply_eq_self]
  exact smul_comm a (f g) x

variable {χ : G →* ℂ}

private theorem line_moves_iff (h : finrank ℂ V = 1)
    (hχ : ∀ g, ρ g = χ g • (1 : Module.End ℂ V)) (g : G) :
    (∃ x : V, ρ g x ≠ x) ↔ χ g ≠ 1 := by
  constructor
  · rintro ⟨x, hx⟩ he
    exact hx (by rw [hχ, he, one_smul, one_apply_eq_self])
  · intro hne
    obtain ⟨x, hx, _⟩ := finrank_eq_one_iff'.mp h
    refine ⟨x, fun he => hne (smul_left_injective ℂ hx ?_)⟩
    rw [hχ, LinearMap.smul_apply, one_apply_eq_self] at he
    exact he.trans (one_smul ℂ x).symm

theorem line_active_iff (h : finrank ℂ V = 1)
    (hχ : ∀ g, ρ g = χ g • (1 : Module.End ℂ V)) (K : Subgroup G) :
    Active ρ K ↔ ∃ g ∈ K, χ g ≠ 1 := by
  simp only [Active, line_moves_iff h hχ]

theorem line_squareActive_iff (h : finrank ℂ V = 1)
    (hχ : ∀ g, ρ g = χ g • (1 : Module.End ℂ V)) (K : Subgroup G) :
    SquareActive ρ K ↔ ∃ g ∈ K, (χ g) ^ 2 ≠ 1 := by
  simp only [SquareActive, line_moves_iff h hχ, map_mul χ, pow_two]

private theorem line_form_symm (h : finrank ℂ V = 1)
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (v w : V) : B w v = B v w := by
  obtain ⟨x, _, hspan⟩ := finrank_eq_one_iff'.mp h
  obtain ⟨c, rfl⟩ := hspan v
  obtain ⟨d, rfl⟩ := hspan w
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

private theorem line_form_scale (hχ : ∀ g, ρ g = χ g • (1 : Module.End ℂ V))
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (g : G) (v w : V) :
    B (ρ g v) (ρ g w) = χ g ^ 2 * B v w := by
  simp only [hχ, LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_eq_mul,
    pow_two, mul_assoc]

variable [FiniteDimensional ℂ V]

theorem line_hasSign_iff (h : finrank ℂ V = 1) (K : Subgroup G) (a : ℝ) :
    HasSign ρ K a ↔ a = 1 ∧ ¬ SquareActive ρ K := by
  obtain ⟨χ, hχ⟩ := line_character ρ h
  rw [line_squareActive_iff h hχ]
  constructor
  · rintro ⟨B, hB, hinv, hflip⟩
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hB
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp hv
    change B v w ≠ 0 at hw
    constructor
    · apply Complex.ofReal_injective
      rw [Complex.ofReal_one]
      apply mul_right_cancel₀ hw
      rw [one_mul, ← hflip, line_form_symm h B v w]
    · rintro ⟨g, hg, hne⟩
      apply hne
      apply mul_right_cancel₀ hw
      rw [one_mul, ← line_form_scale hχ, hinv g hg]
  · rintro ⟨rfl, hsq⟩
    let e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (h.trans (finrank_self ℂ).symm)
    let B := e.toLinearMap.smulRight e.toLinearMap
    refine ⟨B, ?_, ?_, ?_⟩
    · intro hz
      have hh := DFunLike.congr_fun (DFunLike.congr_fun hz (e.symm 1)) (e.symm 1)
      simp [B] at hh
    · intro g hg v w
      have he : χ g ^ 2 = 1 := by
        by_contra hne
        exact hsq ⟨g, hg, hne⟩
      rw [line_form_scale hχ, he, one_mul]
    · intro v w
      rw [Complex.ofReal_one, one_mul, line_form_symm h B v w]

theorem line_trace (h : finrank ℂ V = 1)
    (hχ : ∀ g, ρ g = χ g • (1 : Module.End ℂ V)) (g : G) : ρ.character g = χ g := by
  rw [Representation.character, hχ, map_smul, LinearMap.trace_one, h]
  simp

variable [Finite G]

private theorem line_average (K : Subgroup G) (f : G → ℂ)
    (hm : ∀ g g', f (g * g') = f g * f g') :
    letI := Fintype.ofFinite K
    (Nat.card K : ℂ)⁻¹ * ∑ g : K, f g.val =
      if ∃ g ∈ K, f g ≠ 1 then 0 else 1 := by
  let : Fintype K := Fintype.ofFinite K
  by_cases hex : ∃ g ∈ K, f g ≠ 1
  · rw [ite_eq_left hex]
    obtain ⟨g, hg, hne⟩ := hex
    have he : f g * (∑ k : K, f k.val) = ∑ k : K, f k.val := by
      rw [Finset.mul_sum]
      simp_rw [← hm]
      exact (Group.mulLeft_bijective (⟨g, hg⟩ : K)).sum_comp (fun k => f k.val)
    have hz : (∑ k : K, f k.val) = 0 := by
      by_contra hs
      exact hne (mul_right_cancel₀ hs (he.trans (one_mul _).symm))
    rw [hz, mul_zero]
  · rw [ite_eq_right hex]
    have hone (k : K) : f k.val = 1 := by
      by_contra hne
      exact hex ⟨k.val, k.property, hne⟩
    have hn : (Nat.card K : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_eq_nat_card, inv_mul_cancel₀ hn]

theorem line_avgFix (h : finrank ℂ V = 1) (K : Subgroup G) :
    avgFix ρ K = if Active ρ K then 0 else 1 := by
  obtain ⟨χ, hχ⟩ := line_character ρ h
  rw [line_active_iff h hχ]
  unfold avgFix
  simp_rw [line_trace h hχ]
  exact line_average K χ (map_mul χ)

theorem line_avgSq (h : finrank ℂ V = 1) (K : Subgroup G) :
    avgSq ρ K = if SquareActive ρ K then 0 else 1 := by
  obtain ⟨χ, hχ⟩ := line_character ρ h
  rw [line_squareActive_iff h hχ]
  unfold avgSq
  simp_rw [line_trace h hχ, map_mul, ← pow_two]
  exact line_average K (fun g => χ g ^ 2) (fun g g' => by rw [map_mul, mul_pow])

theorem line_score (h : finrank ℂ V = 1) (K : Subgroup G) :
    score ρ K = (if Active ρ K then 1 else 0) - (if SquareActive ρ K then 1 else 0) := by
  rw [score, line_avgSq h, line_avgFix h]
  by_cases ha : Active ρ K <;> by_cases hs : SquareActive ρ K <;> simp [ha, hs]

end Swan
