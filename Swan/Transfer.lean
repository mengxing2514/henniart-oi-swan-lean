module

public import Swan.Halves

/-!
# Invariant forms and character sums under passage to the positive eigenspace

In the coordinates x + ρ(k)y an element of H acts diagonally, and an element
outside H exchanges the two summands. On a normal subgroup of H that is also
normal in the ambient group, conjugation permutes both character sums.
-/

@[expose] public section

noncomputable section
namespace Swan.Split

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {K H N : Subgroup G} {T : Module.End ℂ V}

variable [H.Normal]

/-- The two diagonal blocks of the action of H in the chosen coordinates. -/
theorem coord_inside (s : Split ρ H T) (k : G) (hk : k ∉ H) (h : H) (v : V) :
    s.coord k hk (ρ h.val v) =
      (positive s h (s.coord k hk v).1,
       positive s (MulAut.conjNormal (H := H) k⁻¹ h) (s.coord k hk v).2) := by
  obtain ⟨z, rfl⟩ := (s.coord k hk).symm.surjective v
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply,
    coord_symm_apply, coord_symm_apply, map_add, positive_apply, positive_apply,
    MulAut.conjNormal_apply, inv_inv]
  simp only [map_mul, mul_apply_eq_comp, ρ.self_inv_apply]

omit [H.Normal] in
/-- Outside H the two blocks are exchanged, with both residual actions in H. -/
private theorem coord_exchange (s : Split ρ H T) (k : G) (hk : k ∉ H)
    (g : G) (h₁ : g * k ∈ H) (h₂ : k⁻¹ * g ∈ H) (v : V) :
    s.coord k hk (ρ g v) =
      (positive s ⟨g * k, h₁⟩ (s.coord k hk v).2,
       positive s ⟨k⁻¹ * g, h₂⟩ (s.coord k hk v).1) := by
  obtain ⟨z, rfl⟩ := (s.coord k hk).symm.surjective v
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply,
    coord_symm_apply, coord_symm_apply, map_add, positive_apply, positive_apply]
  simp only [map_mul, mul_apply_eq_comp, ρ.self_inv_apply, add_comm]

/-- The orthogonal sum of a form and its translate is invariant under K. -/
theorem lift_sign (s : Split ρ H T) (ht : TwoCosets H) (hx : ∃ g ∈ K, g ∉ H)
    {a : ℝ} (ha : HasSign (positive s) (below H K) a) : HasSign ρ K a := by
  obtain ⟨k, hkK, hk⟩ := hx
  obtain ⟨B, hB, hInv, hSign⟩ := ha
  let E := s.coord k hk
  let X := (LinearMap.fst ℂ (posSpace T) (posSpace T)).comp E.toLinearMap
  let Y := (LinearMap.snd ℂ (posSpace T) (posSpace T)).comp E.toLinearMap
  let C := B.compl₁₂ X X + B.compl₁₂ Y Y
  have hC (v w : V) : C v w =
      B (s.coord k hk v).1 (s.coord k hk w).1 +
      B (s.coord k hk v).2 (s.coord k hk w).2 := rfl
  refine ⟨C, ?_, ?_, ?_⟩
  · intro hc
    apply hB
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    have h := hC (E.symm (x, 0)) (E.symm (y, 0))
    rw [hc] at h
    simpa only [E, LinearEquiv.apply_symm_apply, map_zero, LinearMap.zero_apply,
      add_zero] using h.symm
  · intro g hg v w
    rw [hC, hC]
    by_cases hin : g ∈ H
    · let u : H := ⟨g, hin⟩
      have hu : u ∈ below H K := hg
      have hv : MulAut.conjNormal (H := H) k⁻¹ u ∈ below H K := by
        change (((MulAut.conjNormal (H := H) k⁻¹) u : H) : G) ∈ K
        rw [MulAut.conjNormal_apply, inv_inv]
        exact K.mul_mem (K.mul_mem (K.inv_mem hkK) hg) hkK
      rw [s.coord_inside k hk u v, s.coord_inside k hk u w, hInv _ hu, hInv _ hv]
    · have h₁ : g * k ∈ H := by
        have hi : g⁻¹ ∉ H := fun h => hin (H.inv_mem_iff.mp h)
        simpa only [inv_inv] using ht g⁻¹ hi k hk
      have h₂ := ht k hk g hin
      have hu : (⟨g * k, h₁⟩ : H) ∈ below H K := K.mul_mem hg hkK
      have hv : (⟨k⁻¹ * g, h₂⟩ : H) ∈ below H K := K.mul_mem (K.inv_mem hkK) hg
      rw [s.coord_exchange k hk g h₁ h₂ v, s.coord_exchange k hk g h₁ h₂ w,
        hInv _ hu, hInv _ hv, add_comm]
  · intro v w
    rw [hC, hC, mul_add, hSign (s.coord k hk v).1, hSign (s.coord k hk v).2]

/-- The two diagonal characters are related by conjugation by k. -/
theorem character_inside [FiniteDimensional ℂ V] (s : Split ρ H T) (k : G) (hk : k ∉ H)
    (h : H) : ρ.character h.val = (positive s).character h +
      (positive s).character (MulAut.conjNormal (H := H) k⁻¹ h) := by
  have hdiag : (s.coord k hk).conj (ρ h.val) = LinearMap.prodMap (positive s h)
      (positive s (MulAut.conjNormal (H := H) k⁻¹ h)) := by
    refine LinearMap.ext fun z => ?_
    rw [LinearEquiv.conj_apply_apply, s.coord_inside, LinearEquiv.apply_symm_apply,
      LinearMap.prodMap_apply]
  unfold Representation.character
  rw [← LinearMap.trace_conj' (ρ h.val) (s.coord k hk), hdiag, LinearMap.trace_prodMap']

variable [FiniteDimensional ℂ V]

/-- The same change of variables works for ordinary and squared characters. -/
private theorem sum_character_pow (s : Split ρ H T) (k : G) (hk : k ∉ H)
    (hn : N ≤ H) [N.Normal] (d : ℕ) [Fintype N] [Fintype (below H N)] :
    (∑ g : N, ρ.character (g.val ^ d)) =
      (∑ g : below H N, (positive s).character (g.val ^ d)) +
      (∑ g : below H N, (positive s).character (g.val ^ d)) := by
  let e : N ≃ below H N := (Subgroup.subgroupOfEquivOfLe hn).symm.toEquiv
  let t : MulAut N := MulAut.conjNormal k⁻¹
  let f : below H N → ℂ := fun x => (positive s).character (x.val ^ d)
  calc
    _ = ∑ g : N, (f (e g) + f (e (t g))) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      have he : ((e g).val : G) = g.val := rfl
      have ht : MulAut.conjNormal (H := H) k⁻¹ (e g).val = (e (t g)).val := by
        apply Subtype.ext
        change (((MulAut.conjNormal (H := H) k⁻¹) (e g).val : H) : G) =
          (((MulAut.conjNormal (H := N) k⁻¹) g : N) : G)
        rw [MulAut.conjNormal_apply, MulAut.conjNormal_apply, he]
      have hw := s.character_inside k hk ((e g).val ^ d)
      rw [Subgroup.coe_pow, he, map_pow, ht] at hw
      exact hw
    _ = _ := by
      rw [Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (e.sum_comp f) ((t.toEquiv.trans e).sum_comp f)

/-- For the common tail the character score doubles before its weight is applied. -/
theorem score_tail [Finite G] (s : Split ρ H T) (_ht : TwoCosets H) (hx : ∃ g ∈ K, g ∉ H)
    (hn : N ≤ H) [N.Normal] : score ρ N = 2 * score (positive s) (below H N) := by
  classical
  obtain ⟨k, _, hk⟩ := hx
  let _ := Fintype.ofFinite N
  let _ := Fintype.ofFinite (below H N)
  have hc : Nat.card N = Nat.card (below H N) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hn).symm.toEquiv
  have hf := s.sum_character_pow k hk hn 1
  have hs := s.sum_character_pow k hk hn 2
  simp only [pow_one] at hf
  simp only [pow_two] at hs
  simp only [score, avgSq, avgFix, hf, hs, hc, mul_add, Complex.sub_re, Complex.add_re]
  rw [two_mul, add_sub_add_comm]

end Swan.Split
