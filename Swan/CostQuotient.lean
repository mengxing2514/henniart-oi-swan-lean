module

public import Swan.Depth
public import Swan.QuotientAction
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Ring.Action.Subobjects

/-!
# Character sums and conductors on a quotient

At a wild layer K, summing 1 - χ over K gives its order if the restriction
is nontrivial, and zero otherwise. Collecting the layers by group element
then lets us descend the conductor by summing depths over each coset.
-/

@[expose] public section

noncomputable section
namespace Swan.Filtration
open scoped Classical

variable {G J : Type*} [Group G] [Group J]

private theorem cost_eq_sum_of_le (F : Filtration G) (χ : G →* ℂ) {n : ℕ}
    (hn : F.len ≤ n) :
    F.cost χ = ∑ i ∈ Finset.range n, part (F.grp i) (∃ g ∈ F.grp i, χ g ≠ 1) := by
  refine Finset.sum_subset (Finset.range_mono hn) ?_
  intro i _ hi
  simp only [Finset.mem_range, not_lt] at hi
  simp [F.last i hi, part]

/-- Appending trivial groups does not change the conductor. -/
theorem cost_eq_of_grp_eq (F E : Filtration G) (h : ∀ i, F.grp i = E.grp i)
    (χ : G →* ℂ) : F.cost χ = E.cost χ := by
  rw [F.cost_eq_sum_of_le χ (le_max_left F.len E.len),
    E.cost_eq_sum_of_le χ (le_max_right F.len E.len)]
  simp only [h]

/-- Both clauses of the line law depend only on the character costs. -/
theorem lineLaw_of_cost_eq (F E : Filtration G) (hc : ∀ χ, F.cost χ = E.cost χ)
    {e : ℝ} (h : E.LineLaw e) : F.LineLaw e where
  square χ := by simp only [hc]; exact h.square χ
  high χ := by simp only [hc]; exact h.high χ

private theorem card_mul_part_eq_sum [Fintype G] (K : Subgroup G) (χ : G →* ℂ) :
    (Nat.card G : ℂ) * (part K (∃ g ∈ K, χ g ≠ 1) : ℂ) =
      ∑ g : G, if g ∈ K then 1 - χ g else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := (· ∈ K)) _ (fun _ => by simp)]
  by_cases h : ∃ g ∈ K, χ g ≠ 1
  · have hχ : χ.comp K.subtype ≠ 1 := by
      obtain ⟨g, hg, hne⟩ := h
      exact fun he => hne (DFunLike.congr_fun he (⟨g, hg⟩ : K))
    have hs : ∑ g : K, χ g.val = 0 := sum_hom_units_eq_zero _ hχ
    have hn : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [part, ite_eq_left h, wt, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_natCast, mul_div_cancel₀ _ hn, Finset.sum_sub_distrib, hs]
    simp only [sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_eq_nat_card]
  · have hone (g : K) : χ g.val = 1 := by
      by_contra hne
      exact h ⟨g, g.property, hne⟩
    simp [part, h, hone]

variable [Finite G]

/-- The character weight vanishes at the identity, whose recorded depth may
depend on the chosen length of the filtration. -/
theorem card_mul_cost_eq_sum (F : Filtration G) (χ : G →* ℂ) :
    letI := Fintype.ofFinite G
    (Nat.card G : ℂ) * (F.cost χ : ℂ) =
      ∑ g : G, (F.wildDepth g : ℂ) * (1 - χ g) := by
  let := Fintype.ofFinite G
  simp only [cost, Complex.ofReal_sum, Finset.mul_sum, card_mul_part_eq_sum,
    wildDepth, Finset.natCast_card_filter, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  exact Finset.sum_comm

variable [Finite J]

/-- Summing the depths over a coset outside the kernel suffices. The
identity coset contributes zero for every character pulled back from J. -/
theorem cost_comp_of_depth_sum (F : Filtration G) (E : Filtration J) (f : G →* J)
    (hf : Function.Surjective f)
    (hd : ∀ g, f g ≠ 1 →
      letI := Fintype.ofFinite f.ker
      (∑ h : f.ker, F.wildDepth (g * h.val)) = Nat.card f.ker * E.wildDepth (f g))
    (χ : J →* ℂ) : F.cost (χ.comp f) = E.cost χ := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite J
  let := Fintype.ofFinite f.ker
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (show (Nat.card G : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [F.card_mul_cost_eq_sum, ← Subgroup.card_ker_mul_card_of_surjective hf,
    Nat.cast_mul, mul_assoc, E.card_mul_cost_eq_sum, Finset.mul_sum, ← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨g, rfl⟩ := hf j
  let e : f.ker ≃ {x : G // f x = f g} :=
    Equiv.subtypeEquiv (Equiv.mulLeft g) (by intro x; simp [MonoidHom.mem_ker])
  rw [← Equiv.sum_comp e]
  change (∑ h : f.ker, (F.wildDepth (g * h.val) : ℂ) * (1 - χ (f (g * h.val)))) = _
  have hm (h : f.ker) : f (g * h.val) = f g := by
    rw [map_mul, (show f h.val = 1 from h.property), mul_one]
  simp only [hm]
  by_cases hg : f g = 1
  · simp [hg]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hd g hg, Nat.cast_mul, mul_assoc]

/-- Quotient by a subgroup of order two, using the depth of the two lifts. -/
theorem cost_comp_of_pair (F : Filtration G) (E : Filtration J) (f : G →* J)
    (hf : Function.Surjective f) {τ : G} (hne : τ ≠ 1)
    (hk : ∀ g, f g = 1 ↔ g = 1 ∨ g = τ)
    (hd : ∀ g, f g ≠ 1 →
      F.wildDepth g + F.wildDepth (g * τ) = 2 * E.wildDepth (f g))
    (χ : J →* ℂ) : F.cost (χ.comp f) = E.cost χ := by
  let := Fintype.ofFinite f.ker
  have H (k : G) : k ∈ ({1, τ} : Finset G) ↔ k ∈ f.ker := by
    simp [MonoidHom.mem_ker, hk]
  have hs (u : G → ℕ) : (∑ k : f.ker, u k.val) = u 1 + u τ := by
    rw [← Finset.sum_subtype _ H u, Finset.sum_pair hne.symm]
  have hc : Nat.card f.ker = 2 := by
    simpa [Fintype.card_eq_nat_card] using hs (fun _ => 1)
  apply F.cost_comp_of_depth_sum E f hf _ χ
  intro g hg
  simpa only [hc, hs (fun k => F.wildDepth (g * k)), mul_one] using hd g hg

/-- The quotient map for a normal subgroup generated by one involution. -/
theorem cost_comp_mk_of_pair (F : Filtration G) {τ : G} [(Subgroup.zpowers τ).Normal]
    (E : Filtration (G ⧸ Subgroup.zpowers τ)) (hτ : τ * τ = 1) (hne : τ ≠ 1)
    (hd : ∀ g : G, (g : G ⧸ Subgroup.zpowers τ) ≠ 1 →
      F.wildDepth g + F.wildDepth (g * τ) = 2 * E.wildDepth (g : G ⧸ Subgroup.zpowers τ))
    (χ : (G ⧸ Subgroup.zpowers τ) →* ℂ) :
    F.cost (χ.comp (QuotientGroup.mk' (Subgroup.zpowers τ))) = E.cost χ :=
  F.cost_comp_of_pair E _ (QuotientGroup.mk'_surjective _) hne
    (fun g => (QuotientGroup.eq_one_iff g).trans (DVR.mem_zpowers_iff hτ g)) hd χ

end Swan.Filtration

namespace Swan.DVR

open IsLocalRing

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]

theorem sub_trivialResidue [IsLocalRing R] (P : Subgroup G) (hr : TrivialResidue G R) :
    TrivialResidue P R := fun g x => hr g.val x

variable [IsDomain R] [IsDiscreteValuationRing R]
  [CharP (ResidueField R) 2] [Finite (ResidueField R)] [FaithfulSMul G R]
  [Finite G] {π : R}

/-- On restriction to a subgroup the displacement of the uniformizer is unchanged. -/
theorem grp_sub (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (P : Subgroup G) (i : ℕ) :
    ((filtration hπ hr hG).sub P).grp i =
      (filtration hπ (sub_trivialResidue P hr) (hG.to_subgroup P)).grp i :=
  Subgroup.ext fun _ => Iff.rfl

/-- Computing the length over a subgroup can shorten the filtration. -/
theorem cost_sub (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (P : Subgroup G) (χ : P →* ℂ) :
    ((filtration hπ hr hG).sub P).cost χ =
      (filtration hπ (sub_trivialResidue P hr) (hG.to_subgroup P)).cost χ :=
  Filtration.cost_eq_of_grp_eq _ _ (grp_sub hπ hr hG P) χ

theorem lineLaw_sub (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (P : Subgroup G) {e : ℝ}
    (h : (filtration hπ (sub_trivialResidue P hr) (hG.to_subgroup P)).LineLaw e) :
    ((filtration hπ hr hG).sub P).LineLaw e :=
  Filtration.lineLaw_of_cost_eq _ _ (cost_sub hπ hr hG P) h

end Swan.DVR
