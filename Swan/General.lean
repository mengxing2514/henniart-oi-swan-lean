module

public import Swan.Conclusion
public import Swan.Moving

/-!
# The conductor formula for an arbitrary ambient group

The group G can be the whole Galois group. The subgroups P and I denote
wild inertia and inertia. The Swan weights use |I| in the denominator.
-/

@[expose] public section

noncomputable section
namespace Swan
variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- The lower group at input index 0 is G₁. The denominator is |I| even if
the extension has nontrivial residue degree. -/
def swanWithInertia (I : Subgroup G) (grp : ℕ → Subgroup G) (len : ℕ)
    (ρ : Representation ℂ G V) : ℝ :=
  ∑ i ∈ Finset.range len, (Nat.card (grp i) : ℝ) / Nat.card I * fixedCodim ρ (grp i)

omit [FiniteDimensional ℂ V] in
theorem wt_mul_swanWithInertia (I : Subgroup G) (grp : ℕ → Subgroup G)
    (len : ℕ) (ρ : Representation ℂ G V) :
    wt I * swanWithInertia I grp len ρ = swan grp len ρ := by
  have hi : (Nat.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [swanWithInertia, swan, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wt, wt, ← mul_assoc, div_mul_div_cancel₀' hi]

namespace Filtration

variable {P I : Subgroup G} (F : Filtration P) {e : ℝ}

/-- Swan exponent of a G-representation on a filtration of its wild subgroup P. -/
def generalSwan (I : Subgroup G) (ρ : Representation ℂ G V) : ℝ :=
  swanWithInertia I (fun i => (F.grp i).map P.subtype) F.len ρ

omit [FiniteDimensional ℂ V] in
theorem wt_mul_generalSwan (I : Subgroup G) (ρ : Representation ℂ G V) :
    wt I * F.generalSwan I ρ = F.inertiaSwan ρ :=
  wt_mul_swanWithInertia I _ _ ρ

theorem generalSwan_eq (I : Subgroup G) (ρ : Representation ℂ G V) :
    F.generalSwan I ρ = (Nat.card P : ℝ) / Nat.card I *
      swan F.grp F.len (ρ.comp P.subtype) := by
  have hi : (Nat.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  apply mul_left_cancel₀ (wt_pos I).ne'
  rw [F.wt_mul_generalSwan, F.inertiaSwan_eq, ← mul_assoc, wt, wt, div_mul_div_cancel₀' hi]

theorem general_delta_eq_swan (I : Subgroup G) (ρ : Representation ℂ G V) :
    (Nat.card P : ℝ) / Nat.card I * F.delta (ρ.comp P.subtype) =
      F.generalSwan I ρ - F.generalSwan I (symSq ρ) + F.generalSwan I (altSq ρ) := by
  have hi : (Nat.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  apply mul_left_cancel₀ (wt_pos I).ne'
  rw [mul_add, mul_sub, F.wt_mul_generalSwan, F.wt_mul_generalSwan,
    F.wt_mul_generalSwan, ← F.inertia_delta_eq_swan, ← mul_assoc, wt, wt,
    div_mul_div_cancel₀' hi]

/-- The lower bound is unchanged under any positive rescaling of the weights. -/
theorem general_henniart_oi (I : Subgroup G) (h : F.Intermediate e)
    (ρ : Representation ℂ G V) :
    F.generalSwan I (symSq ρ) - F.generalSwan I (altSq ρ) ≤ F.generalSwan I ρ := by
  apply (mul_le_mul_iff_right₀ (wt_pos I)).mp
  rw [mul_sub, F.wt_mul_generalSwan, F.wt_mul_generalSwan, F.wt_mul_generalSwan]
  exact F.henniart_oi h ρ

theorem general_strict (I : Subgroup G) (h : F.Intermediate e) (he : 0 < e)
    (ρ : Representation ℂ G V) (hl : Live (ρ.comp P.subtype) ⊤)
    (hs : ¬ HasSign (ρ.comp P.subtype) ⊤ (-1)) :
    F.generalSwan I (symSq ρ) - F.generalSwan I (altSq ρ) < F.generalSwan I ρ := by
  apply (mul_lt_mul_iff_right₀ (wt_pos I)).mp
  rw [mul_sub, F.wt_mul_generalSwan, F.wt_mul_generalSwan, F.wt_mul_generalSwan]
  exact F.strict_if_wild_nonsymplectic h he ρ hl hs

/-- At the fixed field of P the absolute ramification index is e times [I : P]. -/
private theorem scale_relative (hle : P ≤ I) (e : ℝ) :
    wt I * e * (Nat.card G : ℝ) / Nat.card P = e * P.relIndex I := by
  have hg : (Nat.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have hp : (Nat.card P : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have hc : P.relIndex I * Nat.card P = Nat.card I := by
    simpa only [inf_eq_left.mpr hle] using P.relIndex_mul_card I
  rw [mul_comm (wt I) e, mul_assoc e (wt I), wt, div_mul_cancel₀ _ hg,
    ← hc, Nat.cast_mul, ← mul_assoc, mul_div_cancel_right₀ _ hp]

/-- The two inequalities with the original inertia denominator and only
the moving dimension in the upper bound. -/
theorem general_sandwich (hle : P ≤ I) (h : F.Intermediate (e * P.relIndex I))
    (ρ : Representation ℂ G V) :
    F.generalSwan I (symSq ρ) - F.generalSwan I (altSq ρ) ≤ F.generalSwan I ρ ∧
    F.generalSwan I ρ - F.generalSwan I (symSq ρ) + F.generalSwan I (altSq ρ) ≤
      2 * e * fixedCodim ρ P := by
  have hr : 0 < (P.relIndex I : ℝ) := Nat.cast_pos.mpr (P.subgroupOf I).index_pos
  have he : 0 ≤ e := (mul_nonneg_iff_of_pos_right hr).mp h.nonneg
  have law : F.LocalLaws (wt I * e * (Nat.card G : ℝ) / Nat.card P) := by
    rw [scale_relative hle e]
    exact h.laws
  have hu := (F.inertia_swan_active_bound ρ (mul_nonneg (wt_pos I).le he) law).2
  refine ⟨F.general_henniart_oi I h ρ, ?_⟩
  apply (mul_le_mul_iff_right₀ (wt_pos I)).mp
  rw [mul_add, mul_sub, F.wt_mul_generalSwan, F.wt_mul_generalSwan,
    F.wt_mul_generalSwan, ← mul_assoc (wt I) (2 * e), mul_left_comm (wt I) 2]
  exact hu

theorem general_mixed (hle : P ≤ I) (d : ℕ) (h : F.Mixed (d * P.relIndex I))
    (ρ : Representation ℂ G V) :
    F.generalSwan I (symSq ρ) - F.generalSwan I (altSq ρ) ≤ F.generalSwan I ρ ∧
    F.generalSwan I ρ - F.generalSwan I (symSq ρ) + F.generalSwan I (altSq ρ) ≤
      2 * (d : ℝ) * fixedCodim ρ P := by
  apply F.general_sandwich hle _ ρ
  rw [← Nat.cast_mul]
  exact h.intermediate

theorem general_equal_two (I : Subgroup G) (h : F.EqualTwo) (ρ : Representation ℂ G V) :
    F.generalSwan I (symSq ρ) - F.generalSwan I (altSq ρ) ≤ F.generalSwan I ρ :=
  F.general_henniart_oi I h.intermediate ρ

end Filtration
end Swan

