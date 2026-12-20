module

public import Swan.Basic

/-!
# A nontrivial sign in the commutant of a lower ramification group

On the operators fixed by N, conjugation by elements of K gives commuting
involutions. We impose their signs one at a time. If the next involution
moves the current operator, its difference with the translate is nonzero
and changes sign under that involution.
-/

@[expose] public section

noncomputable section
namespace Swan

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {K N : Subgroup G}

namespace Twist

def act (ρ : Representation ℂ G V) (g : G) (T : Module.End ℂ V) :=
  ρ g * T * ρ g⁻¹

theorem act_iff (g : G) (T U : Module.End ℂ V) :
    act ρ g T = U ↔ ρ g * T = U * ρ g := by
  constructor
  · intro he
    calc
      ρ g * T = ρ g * T * ρ g⁻¹ * ρ g := by
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = U * ρ g := congrArg (· * ρ g) he
  · intro he
    unfold act
    rw [he, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem act_mul (g k : G) (T : Module.End ℂ V) :
    act ρ g (act ρ k T) = act ρ (g * k) T := by
  simp only [act, map_mul, mul_inv_rev, mul_assoc]

private theorem act_sub (g : G) (T U : Module.End ℂ V) :
    act ρ g (T - U) = act ρ g T - act ρ g U := by
  simp only [act, mul_sub, sub_mul]

theorem act_neg (g : G) (T : Module.End ℂ V) :
    act ρ g (-T) = -act ρ g T := by
  simp only [act, mul_neg, neg_mul]

/-- The given commutator relation lets us exchange the two conjugations
directly on a fixed operator. -/
theorem exchange (h : Layer K N) {T : Module.End ℂ V}
    (hT : Co ρ N T) (g x : G) (hx : x ∈ K) :
    act ρ g (act ρ x T) = act ρ x (act ρ g T) := by
  let n := g⁻¹ * x⁻¹ * g * x
  have hn : n ∈ N := by
    simpa only [n, inv_inv] using h.comm g⁻¹ x⁻¹ (K.inv_mem hx)
  have hfix : act ρ n T = T := (act_iff n T T).mpr (hT n hn)
  have hprod : g * x = x * g * n := by simp [n, mul_assoc]
  calc
    act ρ g (act ρ x T) = act ρ (g * x) T := act_mul g x T
    _ = act ρ (x * g * n) T := by rw [hprod]
    _ = act ρ x (act ρ g T) := by rw [← act_mul, hfix, act_mul]

private theorem nonscalar_of_neg {x : G} {T : Module.End ℂ V}
    (ht : T ≠ 0) (hneg : act ρ x T = -T) : ¬ Scalar T := by
  intro hs
  have hfix : act ρ x T = T := by
    apply (act_iff x T T).mpr
    obtain ⟨a, rfl⟩ := hs
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hzero : (2 : ℂ) • T = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (hfix.symm.trans hneg)
  exact ht ((smul_eq_zero.mp hzero).resolve_left two_ne_zero)

private theorem signed_finset (h : Layer K N)
    (hn : ∃ T, Co ρ N T ∧ ¬ Scalar T) (s : Finset K) :
    ∃ T, Co ρ N T ∧ ¬ Scalar T ∧
      ∀ k ∈ s, act ρ k.val T = T ∨ act ρ k.val T = -T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨T, hT, ht⟩ := hn
    exact ⟨T, hT, ht, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨T, hT, ht, hs⟩ := ih
    by_cases hfix : act ρ x.val T = T
    · refine ⟨T, hT, ht, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Or.inl hfix
      · exact hs k hk'
    let U := T - act ρ x.val T
    have hneg : act ρ x.val U = -U := by
      have hsq : act ρ (x.val * x.val) T = T :=
        (act_iff _ T T).mpr (hT _ (h.sq _ x.property))
      unfold U
      rw [act_sub, act_mul, hsq, neg_sub]
    have hU : U ≠ 0 := sub_ne_zero.mpr (Ne.symm hfix)
    refine ⟨U, ?_, nonscalar_of_neg hU hneg, ?_⟩
    · intro g hg
      apply (act_iff g U U).mp
      have hg' : act ρ g T = T := (act_iff g T T).mpr (hT g hg)
      unfold U
      rw [act_sub, exchange h hT g x.val x.property, hg']
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Or.inr hneg
      unfold U
      rw [act_sub, exchange h hT k.val x.val x.property]
      rcases hs k hk' with hp | hm
      · exact Or.inl (by rw [hp])
      · exact Or.inr (by rw [hm, act_neg, neg_sub_neg, neg_sub])

end Twist

variable [Finite G]

/-- A nonscalar operator fixed by N that transforms by signs on K,
with an explicit element of K acting by the negative sign. -/
theorem exists_signed_moved (h : Layer K N) (hs : ∀ T, Co ρ K T → Scalar T)
    (hn : ∃ T, Co ρ N T ∧ ¬ Scalar T) :
    ∃ T, Co ρ N T ∧ ¬ Scalar T ∧
      (∀ k ∈ K, ρ k * T = T * ρ k ∨ ρ k * T = -(T * ρ k)) ∧
      ∃ k ∈ K, ρ k * T ≠ T * ρ k ∧ ρ k * T = -(T * ρ k) := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨T, hT, ht, hsign⟩ := Twist.signed_finset h hn Finset.univ
  have hk : ∀ k ∈ K, ρ k * T = T * ρ k ∨ ρ k * T = -(T * ρ k) := by
    intro k hmem
    rcases hsign ⟨k, hmem⟩ (Finset.mem_univ _) with hp | hm
    · exact Or.inl ((Twist.act_iff k T T).mp hp)
    · right
      rw [← neg_mul]
      exact (Twist.act_iff k T (-T)).mp hm
  refine ⟨T, hT, ht, hk, ?_⟩
  by_contra hnone
  apply ht
  apply hs
  intro k hmem
  by_contra hm
  exact hnone ⟨k, hmem, hm, (hk k hmem).resolve_left hm⟩

/-- A simultaneous sign operator for the elementary abelian layer. -/
theorem exists_signed (h : Layer K N) (hs : ∀ T, Co ρ K T → Scalar T)
    (hn : ∃ T, Co ρ N T ∧ ¬ Scalar T) :
    ∃ T, Co ρ N T ∧ ¬ Scalar T ∧
      ∀ k ∈ K, ρ k * T = T * ρ k ∨ ρ k * T = -(T * ρ k) := by
  obtain ⟨T, hT, ht, hk, _⟩ := exists_signed_moved h hs hn
  exact ⟨T, hT, ht, hk⟩

end Swan
