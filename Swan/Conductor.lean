module

public import Swan.Inertia
public import Swan.Adams

/-!
This module writes the weighted character sum as a difference of three Swan
exponents, with each exponent defined through the codimensions of fixed spaces.
Index 0 of the input list is the first wild ramification group.
-/

@[expose] public section

noncomputable section
namespace Swan

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- The fixed-space formula for the average character on a subgroup. -/
theorem avgFix_eq_finrank (ρ : Representation ℂ G V) (K : Subgroup G) :
    avgFix ρ K = (Module.finrank ℂ (Representation.invariants (ρ.comp K.subtype)) : ℂ) := by
  classical
  let _ := Fintype.ofFinite K
  let _ : Invertible (Nat.card K : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact Representation.card_inv_mul_sum_char_eq_finrank (ρ.comp K.subtype)

/-- Codimension of the complex fixed subspace, regarded as a real number. -/
def fixedCodim (ρ : Representation ℂ G V) (K : Subgroup G) : ℝ :=
  (Module.finrank ℂ V : ℝ) - (Module.finrank ℂ (Representation.invariants (ρ.comp K.subtype)) : ℝ)

/-- The denominator in each weight is the order of the ambient inertia group. -/
def swan (grp : ℕ → Subgroup G) (len : ℕ) (ρ : Representation ℂ G V) : ℝ :=
  ∑ i ∈ Finset.range len, wt (grp i) * fixedCodim ρ (grp i)

omit [Finite G] in
theorem fixedCodim_nonneg (ρ : Representation ℂ G V) (K : Subgroup G) :
    0 ≤ fixedCodim ρ K :=
  sub_nonneg.mpr (Nat.cast_le.mpr (Representation.invariants (ρ.comp K.subtype)).finrank_le)

theorem swan_nonneg (grp : ℕ → Subgroup G) (len : ℕ) (ρ : Representation ℂ G V) :
    0 ≤ swan grp len ρ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (wt_pos _).le (fixedCodim_nonneg _ _)

section Character

variable {U W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G U} {τ : Representation ℂ G W}

/-- Any pair of honest representations realizing the second Adams character
gives the same conductor difference. -/
theorem score_eq_fixedCodim_of_char
    (hc : ∀ g, σ.character g - τ.character g = ρ.character (g * g))
    (K : Subgroup G) :
    score ρ K = fixedCodim ρ K - fixedCodim σ K + fixedCodim τ K := by
  classical
  let _ := Fintype.ofFinite K
  have hdim := congrArg Complex.re (hc 1)
  simp only [one_mul, Representation.char_one, Complex.sub_re, Complex.natCast_re] at hdim
  have havg : avgSq ρ K = avgFix σ K - avgFix τ K := by
    simp only [avgSq, avgFix, ← hc, Finset.sum_sub_distrib, mul_sub]
  simp only [score, havg, avgFix_eq_finrank, Complex.sub_re, Complex.natCast_re, fixedCodim]
  linarith only [hdim]

theorem sum_score_eq_swan_of_char
    (hc : ∀ g, σ.character g - τ.character g = ρ.character (g * g))
    (grp : ℕ → Subgroup G) (len : ℕ) :
    (∑ i ∈ Finset.range len, wt (grp i) * score ρ (grp i)) =
      swan grp len ρ - swan grp len σ + swan grp len τ := by
  simp only [swan, score_eq_fixedCodim_of_char hc, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

end Character

theorem fixedCodim_map (P : Subgroup G) (K : Subgroup P) (ρ : Representation ℂ G V) :
    fixedCodim ρ (K.map P.subtype) = fixedCodim (ρ.comp P.subtype) K := by
  have h := congrArg Complex.re (avgFix_map P K ρ)
  simp only [avgFix_eq_finrank, Complex.natCast_re] at h
  exact congrArg ((Module.finrank ℂ V : ℝ) - ·) h

theorem swan_map (P : Subgroup G) (grp : ℕ → Subgroup P) (len : ℕ)
    (ρ : Representation ℂ G V) :
    swan (fun i => (grp i).map P.subtype) len ρ =
      wt P * swan grp len (ρ.comp P.subtype) := by
  simp only [swan, wt_map, fixedCodim_map, Finset.mul_sum, mul_assoc]

/-- The formula holds for any finite sequence, before imposing ramification laws. -/
theorem sum_score_eq_swan (grp : ℕ → Subgroup G) (len : ℕ) (ρ : Representation ℂ G V) :
    (∑ i ∈ Finset.range len, wt (grp i) * score ρ (grp i)) =
      swan grp len ρ - swan grp len (symSq ρ) + swan grp len (altSq ρ) :=
  sum_score_eq_swan_of_char (char_symSq_sub_altSq ρ) grp len

namespace Filtration

theorem delta_eq_swan (F : Filtration G) (ρ : Representation ℂ G V) :
    F.delta ρ = swan F.grp F.len ρ - swan F.grp F.len (symSq ρ) +
      swan F.grp F.len (altSq ρ) :=
  sum_score_eq_swan F.grp F.len ρ

/-- The Swan exponent over inertia with wild filtration F. -/
def inertiaSwan {P : Subgroup G} (F : Filtration P) (ρ : Representation ℂ G V) : ℝ :=
  swan (fun i => (F.grp i).map P.subtype) F.len ρ

theorem inertiaSwan_eq {P : Subgroup G} (F : Filtration P) (ρ : Representation ℂ G V) :
    F.inertiaSwan ρ = wt P * swan F.grp F.len (ρ.comp P.subtype) :=
  swan_map P F.grp F.len ρ

theorem inertia_delta_eq_swan {P : Subgroup G} (F : Filtration P)
    (ρ : Representation ℂ G V) :
    wt P * F.delta (ρ.comp P.subtype) =
      F.inertiaSwan ρ - F.inertiaSwan (symSq ρ) + F.inertiaSwan (altSq ρ) := by
  rw [← inertia_delta P F ρ]
  exact sum_score_eq_swan _ _ ρ

theorem symSq_sub_altSq_le_iff {P : Subgroup G} (F : Filtration P)
    (ρ : Representation ℂ G V) :
    F.inertiaSwan (symSq ρ) - F.inertiaSwan (altSq ρ) ≤ F.inertiaSwan ρ ↔
      0 ≤ F.delta (ρ.comp P.subtype) := by
  rw [← mul_nonneg_iff_of_pos_left (wt_pos P), F.inertia_delta_eq_swan ρ]
  constructor <;> intro h <;> linarith only [h]

theorem symSq_sub_altSq_lt_iff {P : Subgroup G} (F : Filtration P)
    (ρ : Representation ℂ G V) :
    F.inertiaSwan (symSq ρ) - F.inertiaSwan (altSq ρ) < F.inertiaSwan ρ ↔
      0 < F.delta (ρ.comp P.subtype) := by
  rw [← mul_pos_iff_of_pos_left (wt_pos P), F.inertia_delta_eq_swan ρ]
  constructor <;> intro h <;> linarith only [h]

/-- The same transfer gives the quantitative inequality in the opposite direction. -/
theorem inertia_swan_bounds {P : Subgroup G} (F : Filtration P)
    (ρ : Representation ℂ G V) {e : ℝ}
    (h : 0 ≤ F.delta (ρ.comp P.subtype) ∧
      F.delta (ρ.comp P.subtype) ≤ F.variation (ρ.comp P.subtype) ∧
      F.variation (ρ.comp P.subtype) ≤
        2 * (e * (Nat.card G : ℝ) / Nat.card P) * Module.finrank ℂ V) :
    F.inertiaSwan (symSq ρ) - F.inertiaSwan (altSq ρ) ≤ F.inertiaSwan ρ ∧
    F.inertiaSwan ρ - F.inertiaSwan (symSq ρ) + F.inertiaSwan (altSq ρ) ≤
      2 * e * Module.finrank ℂ V := by
  have hi := inertia_bounds P F ρ h
  refine ⟨(F.symSq_sub_altSq_le_iff ρ).mpr h.1, ?_⟩
  rw [← F.inertia_delta_eq_swan ρ, ← inertia_delta P F ρ]
  exact hi.2.1.trans hi.2.2

end Filtration
end Swan

