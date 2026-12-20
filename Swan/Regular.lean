module

public import Swan.Additive
public import Mathlib.Tactic.FieldSimp

/-!
# Regular representations and the number of involutions

The trace of translation is the number of fixed points on the group.
The constant functions contribute zero to every subgroup score, so one can
remove this line before applying an upper bound in terms of dimension.
-/

@[expose] public section

noncomputable section
namespace Swan

universe u

variable (G : Type u) [Group G]

/-- The regular action on complex valued functions on the group. -/
def regular : Representation ℂ G (G → ℂ) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ * x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    ext f x
    change f ((1 : G)⁻¹ * x) = f x
    simp
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

@[simp] theorem regular_apply (g : G) (f : G → ℂ) (x : G) :
    regular G g f x = f (g⁻¹ * x) := rfl

/-- The one dimensional subrepresentation of constant functions. -/
def constantLine : Subrepresentation (regular G) where
  toSubmodule := Submodule.span ℂ {(fun _ : G => (1 : ℂ))}
  apply_mem_toSubmodule := by
    intro g f hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩

theorem finrank_constantLine : Module.finrank ℂ (constantLine G).toSubmodule = 1 := by
  apply finrank_span_singleton
  exact fun h => one_ne_zero (congrFun h (1 : G))

theorem constantLine_apply (g : G) : (constantLine G).toRepresentation g = 1 := by
  refine LinearMap.ext fun f => Subtype.ext ?_
  change regular G g f.val = f.val
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp f.property
  rw [← ha]
  rfl

variable [Finite G]

theorem regular_complement_exists :
    ∃ S : Subrepresentation (regular G),
      IsCompl S.toSubmodule (constantLine G).toSubmodule := by
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨S, h⟩ := exists_isCompl (constantLine G)
  exact ⟨S, disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.symm.inf_eq_bot),
    codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.symm.sup_eq_top)⟩

/-- A fixed invariant complement of the constant functions. -/
def regularComplement : Subrepresentation (regular G) :=
  (regular_complement_exists G).choose

theorem regularComplement_isCompl :
    IsCompl (regularComplement G).toSubmodule (constantLine G).toSubmodule :=
  (regular_complement_exists G).choose_spec

abbrev Reduced := (regularComplement G).toSubmodule

/-- The regular representation with the constant line removed. -/
def reducedRegular : Representation ℂ G (Reduced G) :=
  (regularComplement G).toRepresentation

theorem finrank_reducedRegular :
    Module.finrank ℂ (Reduced G) + 1 = Nat.card G := by
  let := Fintype.ofFinite G
  rw [← finrank_constantLine G, Submodule.finrank_add_eq_of_isCompl
    (regularComplement_isCompl G), Module.finrank_pi, Fintype.card_eq_nat_card]

open scoped Classical in
theorem regular_character (g : G) :
    (regular G).character g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  let := Fintype.ofFinite G
  by_cases hg : g = 1
  · rw [ite_eq_left hg, hg, Representation.char_one, Module.finrank_pi, Fintype.card_eq_nat_card]
  · rw [ite_eq_right hg, Representation.character, LinearMap.trace_eq_matrix_trace ℂ
      (Pi.basisFun ℂ G), Matrix.trace]
    apply Finset.sum_eq_zero
    intro x _
    have hx : g⁻¹ * x ≠ x := by
      intro h
      have hi : g⁻¹ = 1 := mul_right_cancel (h.trans (one_mul x).symm)
      exact hg (inv_eq_one.mp hi)
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, regular_apply,
      Pi.basisFun_apply, Pi.single_apply, ite_eq_right hx]

variable {G}

theorem weighted_score_regular (K : Subgroup G) :
    wt K * score (regular G) K =
      (Nat.card {g : K // g.val ≠ 1 ∧ g.val * g.val = 1} : ℝ) := by
  classical
  let := Fintype.ofFinite K
  let p : K → Prop := fun g => g.val ≠ 1 ∧ g.val * g.val = 1
  have hchar (g : K) :
      (regular G).character (g.val * g.val) - (regular G).character g.val =
        if p g then (Nat.card G : ℂ) else 0 := by
    by_cases hg : g = 1
    · subst g
      simp [p]
    · have hv : g.val ≠ 1 := fun h => hg (Subtype.ext h)
      simp [regular_character, p, hg, hv]
  have hsum :
      (∑ g : K, ((regular G).character (g.val * g.val) - (regular G).character g.val)) =
        (Nat.card {g : K // p g} : ℂ) * Nat.card G := by
    simp_rw [hchar]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      Fintype.card_eq_nat_card]
  have hg : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hk : (Nat.card K : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold score avgSq avgFix wt
  simp only [← mul_sub, ← Finset.sum_sub_distrib, hsum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
  change _ = (Nat.card {g : K // p g} : ℝ)
  field_simp

theorem weighted_score_reducedRegular (K : Subgroup G) :
    wt K * score (reducedRegular G) K =
      (Nat.card {g : K // g.val ≠ 1 ∧ g.val * g.val = 1} : ℝ) := by
  have hz : score (constantLine G).toRepresentation K = 0 := by
    simp [score, avgSq, avgFix, Representation.character, constantLine_apply]
  have hs := score_add_of_character (character_of_isCompl (regularComplement_isCompl G)) K
  rw [hz, add_zero] at hs
  change score (regular G) K = score (reducedRegular G) K at hs
  rw [← hs, weighted_score_regular]

end Swan
