module

public import Swan.Basic
public import Mathlib.GroupTheory.Index

/-!
On the initial ramification layers both cardinalities in the Swan weight
are halved. On the later layers only the denominator is halved.
-/

@[expose] public section

namespace Swan

variable {G : Type*} [Group G] {K H N : Subgroup G}

theorem TwoCosets.index_two (ht : TwoCosets H) (hx : ∃ g : G, g ∉ H) :
    H.index = 2 := by
  obtain ⟨g, hg⟩ := hx
  refine Subgroup.index_eq_two_iff_exists_notMem_and'.mpr ⟨g⁻¹, by simpa using hg, ?_⟩
  intro h
  by_cases hh : h ∈ H
  · exact Or.inr hh
  · exact Or.inl (ht g hg h hh)

theorem relIndex_two (ht : TwoCosets H) (hx : ∃ g ∈ K, g ∉ H) :
    H.relIndex K = 2 := by
  obtain ⟨g, hg, ho⟩ := hx
  have hk : TwoCosets (below K H) := fun x h y h' => ht x.val h y.val h'
  exact hk.index_two ⟨⟨g, hg⟩, ho⟩

theorem card_two (ht : TwoCosets H) (hx : ∃ g ∈ K, g ∉ H) :
    Nat.card G = 2 * Nat.card H := by
  obtain ⟨g, _, ho⟩ := hx
  rw [← H.index_mul_card, ht.index_two ⟨g, ho⟩]

theorem card_prefix (ht : TwoCosets H) (hx : ∃ g ∈ K, g ∉ H) :
    Nat.card K = 2 * Nat.card (below H K) := by
  have he : Nat.card (below H K) = Nat.card ↥(H ⊓ K) := by
    change Nat.card (K.subgroupOf H) = _
    rw [← Subgroup.inf_subgroupOf_left]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [he, ← H.relIndex_mul_card K, relIndex_two ht hx]

theorem card_tail (hn : N ≤ H) : Nat.card (below H N) = Nat.card N :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hn).toEquiv

theorem wt_prefix (ht : TwoCosets H) (hx : ∃ g ∈ K, g ∉ H) :
    wt (below H K) = wt K := by
  rw [wt, wt, card_two ht hx, card_prefix ht hx, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_ofNat, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

theorem wt_tail (ht : TwoCosets H) (hx : ∃ g ∈ K, g ∉ H) (hn : N ≤ H) :
    wt (below H N) = 2 * wt N := by
  rw [wt, wt, card_tail hn, card_two ht hx, Nat.cast_mul, Nat.cast_ofNat,
    ← mul_div_assoc, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

end Swan

