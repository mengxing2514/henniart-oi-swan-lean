module

public import Swan.Regular
public import Swan.Profile

/-!
# Involution depths as a reduced regular character sum

The filtration starts at the first wild layer. The zero-th tame contribution
is kept separate from this sum.
-/

@[expose] public section

noncomputable section
namespace Swan

universe u
variable {G : Type u} [Group G]

/-- The nonidentity elements whose square is one. -/
abbrev Involutions (G : Type u) [Group G] := {g : G // g ≠ 1 ∧ g * g = 1}

private def involutionSubtype (K : Subgroup G) :
    {g : K // g.val ≠ 1 ∧ g.val * g.val = 1} ≃
      {g : Involutions G // g.val ∈ K} where
  toFun g := ⟨⟨g.val.val, g.property⟩, g.val.property⟩
  invFun g := ⟨⟨g.val.val, g.property⟩, g.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Filtration
open scoped Classical

variable (F : Filtration G)

/-- Number of wild ramification layers containing the element. -/
def wildDepth (g : G) : ℕ :=
  ((Finset.range F.len).filter (fun i => g ∈ F.grp i)).card

variable [Finite G]

/-- Sum of wild depths, restricted to nonidentity involutions. -/
def involutionDepthSum : ℕ :=
  let _ := Fintype.ofFinite (Involutions G)
  ∑ g : Involutions G, F.wildDepth g.val

theorem involutionDepthSum_eq_layers :
    F.involutionDepthSum =
      ∑ i ∈ Finset.range F.len, Nat.card {g : F.grp i // g.val ≠ 1 ∧ g.val * g.val = 1} := by
  let := Fintype.ofFinite (Involutions G)
  unfold involutionDepthSum wildDepth
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.card_congr (involutionSubtype (F.grp i)), ← Fintype.card_eq_nat_card,
    Fintype.card_subtype, Finset.card_filter]

theorem involutionDepthSum_eq_regular :
    (F.involutionDepthSum : ℝ) = F.delta (reducedRegular G) := by
  unfold delta
  rw [F.involutionDepthSum_eq_layers, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (weighted_score_reducedRegular _).symm

theorem involutionDepthSum_upper {e : ℝ}
    (hb : F.delta (reducedRegular G) ≤
      2 * e * Module.finrank ℂ (Reduced G)) :
    (F.involutionDepthSum : ℝ) ≤ 2 * e * ((Nat.card G : ℝ) - 1) := by
  have hd : (Module.finrank ℂ (Reduced G) : ℝ) + 1 = Nat.card G := by
    exact_mod_cast finrank_reducedRegular G
  rw [F.involutionDepthSum_eq_regular, ← hd, add_sub_cancel_right]
  exact hb

/-- Adding the full inertia layer gives the ordinary ramification depth. -/
def fullInvolutionDepthSum : ℕ :=
  let _ := Fintype.ofFinite (Involutions G)
  ∑ g : Involutions G, (F.wildDepth g.val + 1)

theorem fullInvolutionDepthSum_eq :
    F.fullInvolutionDepthSum = F.involutionDepthSum + Nat.card (Involutions G) := by
  simp only [fullInvolutionDepthSum, involutionDepthSum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_eq_nat_card]

theorem involution_count_le :
    (Nat.card (Involutions G) : ℝ) ≤ (Nat.card G : ℝ) - 1 := by
  let f : Option (Involutions G) → G
    | none => 1
    | some g => g.val
  have hi : Function.Injective f := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact (y.property.1 h.symm).elim
    · exact (x.property.1 h).elim
    · exact congrArg some (Subtype.ext h)
  have h := Nat.card_le_card_of_injective f hi
  let := Fintype.ofFinite (Involutions G)
  rw [Nat.card_eq_fintype_card (α := Option (Involutions G)), Fintype.card_option,
    Fintype.card_eq_nat_card] at h
  exact le_sub_iff_add_le.mpr (by exact_mod_cast h)

theorem fullInvolutionDepthSum_upper {e : ℝ}
    (hb : F.delta (reducedRegular G) ≤ 2 * e * Module.finrank ℂ (Reduced G)) :
    (F.fullInvolutionDepthSum : ℝ) ≤ (2 * e + 1) * ((Nat.card G : ℝ) - 1) := by
  rw [F.fullInvolutionDepthSum_eq, Nat.cast_add, add_mul, one_mul]
  exact add_le_add (F.involutionDepthSum_upper hb) involution_count_le

section Inertia

variable {P : Subgroup G}

omit [Finite G] in
/-- A normal subgroup of odd index contains all elements of order at most two. -/
theorem mem_of_square_one [P.Normal] (hodd : Odd P.index) (g : G) (hg : g * g = 1) :
    g ∈ P := by
  have h := P.pow_index_mem g
  rcases hodd with ⟨n, hn⟩
  rw [hn, pow_succ, pow_mul, pow_two, hg, one_pow, one_mul] at h
  exact h

private def involutionEquiv (hP : ∀ g : G, g * g = 1 → g ∈ P) :
    Involutions P ≃ Involutions G where
  toFun g := ⟨g.val.val, fun h => g.property.1 (Subtype.ext h),
    congrArg Subtype.val g.property.2⟩
  invFun g := ⟨⟨g.val, hP g.val g.property.2⟩,
    fun h => g.property.1 (congrArg Subtype.val h), Subtype.ext g.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- G is inertia and P is wild inertia. The summation is over G, and the
initial one counts membership in G itself. -/
def inertiaInvolutionDepthSum (F : Filtration P) : ℕ :=
  let _ := Fintype.ofFinite (Involutions G)
  ∑ g : Involutions G,
    (((Finset.range F.len).filter (fun i => g.val ∈ (F.grp i).map P.subtype)).card + 1)

theorem inertiaInvolutionDepthSum_eq (F : Filtration P)
    (hP : ∀ g : G, g * g = 1 → g ∈ P) :
    F.inertiaInvolutionDepthSum = F.fullInvolutionDepthSum := by
  let := Fintype.ofFinite (Involutions G)
  let := Fintype.ofFinite (Involutions P)
  unfold inertiaInvolutionDepthSum fullInvolutionDepthSum wildDepth
  rw [← Equiv.sum_comp (involutionEquiv hP)]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 2
  apply Finset.filter_congr
  intro i _
  change g.val.val ∈ (F.grp i).map P.subtype ↔ g.val ∈ F.grp i
  constructor
  · rintro ⟨y, hy, h⟩
    exact (show y = g.val from Subtype.ext h) ▸ hy
  · exact fun h => ⟨g.val, h, rfl⟩

/-- The extension from inertia to its wild subgroup multiplies the absolute
ramification index by [G : P]. Only |P| - 1 nonidentity terms are needed. -/
theorem inertiaInvolutionDepthSum_upper (F : Filtration P) {e : ℝ}
    (hP : ∀ g : G, g * g = 1 → g ∈ P)
    (hb : F.delta (reducedRegular P) ≤
      2 * (e * (Nat.card G : ℝ) / Nat.card P) * Module.finrank ℂ (Reduced P)) :
    (F.inertiaInvolutionDepthSum : ℝ) ≤
      (2 * e * P.index + 1) * ((Nat.card P : ℝ) - 1) := by
  have hp : (Nat.card P : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have hs : e * (Nat.card G : ℝ) / Nat.card P = e * P.index := by
    rw [← P.index_mul_card, Nat.cast_mul, ← mul_assoc, mul_div_cancel_right₀ _ hp]
  have h := F.fullInvolutionDepthSum_upper hb
  rw [hs, ← mul_assoc] at h
  rw [F.inertiaInvolutionDepthSum_eq hP]
  exact h

theorem inertiaInvolutionDepthSum_upper_of_odd (F : Filtration P) {e : ℝ}
    [P.Normal] (hodd : Odd P.index)
    (hb : F.delta (reducedRegular P) ≤
      2 * (e * (Nat.card G : ℝ) / Nat.card P) * Module.finrank ℂ (Reduced P)) :
    (F.inertiaInvolutionDepthSum : ℝ) ≤
      (2 * e * P.index + 1) * ((Nat.card P : ℝ) - 1) :=
  F.inertiaInvolutionDepthSum_upper (mem_of_square_one hodd) hb

end Inertia

end Filtration
end Swan
