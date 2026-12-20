module

public import Swan.Basic

/-!
# The two halves of a representation with a quadratic self-twist

For any element outside the subgroup, direct sum coordinates identify the
ambient module with two copies of the positive eigenspace. The same choice
works in every subgroup containing that element.
-/

@[expose] public section

noncomputable section
namespace Swan.Split

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {K H : Subgroup G} {T : Module.End ℂ V}

theorem square_apply (s : Split ρ H T) (v : V) : T (T v) = v := by
  rw [← mul_apply_eq_comp, s.invol]
  rfl

theorem swap_apply (s : Split ρ H T) {k : G} (hk : k ∉ H) (v : V) :
    ρ k (T v) = -T (ρ k v) := by
  rw [← mul_apply_eq_comp, s.outside k hk, LinearMap.neg_apply, mul_apply_eq_comp]

/-- The projection onto the positive eigenspace. -/
def project (s : Split ρ H T) (v : V) : posSpace T :=
  ⟨(2 : ℂ)⁻¹ • (v + T v), pos_iff.mpr (by
    rw [map_smul, map_add, s.square_apply, add_comm (T v) v])⟩

theorem half_sum (x y : V) : (2 : ℂ)⁻¹ • (x + y + (x + -y)) = x := by
  rw [← sub_eq_add_neg, add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

theorem project_pair (s : Split ρ H T) {k : G} (hk : k ∉ H)
    (x y : posSpace T) : s.project ((x : V) + ρ k (y : V)) = x := by
  have hn : T (ρ k (y : V)) = -ρ k (y : V) := by
    have h := s.swap_apply hk (y : V)
    rw [pos_iff.mp y.property] at h
    simpa only [neg_neg] using congrArg Neg.neg h.symm
  apply Subtype.ext
  change (2 : ℂ)⁻¹ • (_ + T _) = (x : V)
  rw [map_add, pos_iff.mp x.property, hn]
  exact half_sum _ _

/-- The coordinates of the two summands are the positive projections of
the vector and of its translate by the inverse of an outside element. -/
def coord (s : Split ρ H T) (k : G) (hk : k ∉ H) :
    V ≃ₗ[ℂ] (posSpace T × posSpace T) :=
  LinearEquiv.symm
    { toLinearMap := (posSpace T).subtype.coprod ((ρ k).comp (posSpace T).subtype)
      invFun := fun v => (s.project v, s.project (ρ k⁻¹ v))
      left_inv := by
        rintro ⟨x, y⟩
        change (s.project ((x : V) + ρ k (y : V)),
          s.project (ρ k⁻¹ ((x : V) + ρ k (y : V)))) = (x, y)
        have hi : k⁻¹ ∉ H := fun h => hk (H.inv_mem_iff.mp h)
        rw [s.project_pair hk, map_add, ρ.inv_self_apply, add_comm (ρ k⁻¹ _), s.project_pair hi]
      right_inv := by
        intro v
        change (2 : ℂ)⁻¹ • (v + T v) + ρ k ((2 : ℂ)⁻¹ • (ρ k⁻¹ v + T (ρ k⁻¹ v))) = v
        rw [map_smul, map_add, s.swap_apply hk, ρ.self_inv_apply, ← smul_add]
        exact half_sum _ _ }

@[simp] theorem coord_symm_apply (s : Split ρ H T) (k : G) (hk : k ∉ H)
    (z : posSpace T × posSpace T) :
    (s.coord k hk).symm z = (z.1 : V) + ρ k (z.2 : V) := rfl

/-- Each of the two summands has half the dimension of the representation. -/
theorem half [FiniteDimensional ℂ V] (s : Split ρ H T) (hx : ∃ g ∈ K, g ∉ H) :
    Module.finrank ℂ V = 2 * Module.finrank ℂ (posSpace T) := by
  obtain ⟨k, _, hk⟩ := hx
  rw [(s.coord k hk).finrank_eq, Module.finrank_prod, two_mul]

/-- A stable subspace in the first copy generates exactly the two corresponding
copies in the ambient representation. -/
theorem firm_positive (s : Split ρ H T) (ht : TwoCosets H)
    (hx : ∃ g ∈ K, g ∉ H) (hf : Firm ρ K) :
    Firm (positive s) (below H K) := by
  obtain ⟨k, hkK, hk⟩ := hx
  let e := s.coord k hk
  intro W hw
  let A := (W.prod W).map e.symm.toLinearMap
  have move : ∀ g ∈ K, ∀ x ∈ W, ρ g (x : V) ∈ A := by
    intro g hgK x hx
    by_cases hg : g ∈ H
    · let h : H := ⟨g, hg⟩
      refine Submodule.mem_map.mpr
        ⟨(positive s h x, 0), ⟨hw h hgK x hx, W.zero_mem⟩, ?_⟩
      change ρ g (x : V) + ρ k 0 = _
      rw [map_zero, add_zero]
    · let h : H := ⟨k⁻¹ * g, ht k hk g hg⟩
      have hh : h ∈ below H K := K.mul_mem (K.inv_mem hkK) hgK
      refine Submodule.mem_map.mpr
        ⟨(0, positive s h x), ⟨W.zero_mem, hw h hh x hx⟩, ?_⟩
      change 0 + ρ k (ρ (k⁻¹ * g) (x : V)) = _
      rw [zero_add, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  have stable : ∀ g ∈ K, ∀ v ∈ A, ρ g v ∈ A := by
    intro g hg v hv
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Submodule.mem_map.mp hv
    change ρ g ((x : V) + ρ k (y : V)) ∈ A
    rw [map_add, ← mul_apply_eq_comp, ← map_mul]
    exact A.add_mem (move g hg x hxy.1) (move (g * k) (K.mul_mem hg hkK) y hxy.2)
  rcases hf A stable with hA | hA
  · left
    apply W.eq_bot_iff.mpr
    intro x hx
    have hxA : e.symm (x, 0) ∈ A :=
      Submodule.mem_map.mpr ⟨(x, 0), ⟨hx, W.zero_mem⟩, rfl⟩
    rw [hA, Submodule.mem_bot] at hxA
    have hzero := e.symm.injective (hxA.trans (map_zero e.symm).symm)
    exact congrArg Prod.fst hzero
  · right
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hxA : e.symm (x, 0) ∈ A := Submodule.eq_top_iff'.mp hA _
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hxA
    have hwe : w = (x, 0) := e.symm.injective he
    rw [hwe] at hw
    exact hw.1

/-- If the subgroup fixed the first copy pointwise, the diagonal in these
coordinates would be a proper nonzero invariant subspace. -/
theorem active_positive [FiniteDimensional ℂ V] (s : Split ρ H T) (ht : TwoCosets H)
    (hx : ∃ g ∈ K, g ∉ H) (hf : Firm ρ K) (hd : 1 < Module.finrank ℂ V) :
    Active (positive s) (below H K) := by
  have hdim := s.half hx
  have hpos : 0 < Module.finrank ℂ (posSpace T) := by omega
  let _ : Nontrivial (posSpace T) := Module.finrank_pos_iff.mp hpos
  obtain ⟨x, hx0⟩ := exists_ne (0 : posSpace T)
  obtain ⟨k, hkK, hk⟩ := hx
  let e := s.coord k hk
  by_contra htriv
  have fix : ∀ g ∈ K, g ∈ H → ∀ y : posSpace T, ρ g (y : V) = (y : V) := by
    intro g hg hgH y
    let h : H := ⟨g, hgH⟩
    have he : positive s h y = y :=
      Classical.byContradiction fun hn => htriv ⟨h, hg, y, hn⟩
    exact congrArg Subtype.val he
  have swap : ∀ g ∈ K, g ∉ H → ∀ y : posSpace T, ρ g (y : V) = ρ k (y : V) := by
    intro g hg hgH y
    have h := fix (k⁻¹ * g) (K.mul_mem (K.inv_mem hkK) hg) (ht k hk g hgH) y
    apply_fun ρ k at h
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] at h
    exact h
  let diag := (posSpace T).subtype + (ρ k).comp (posSpace T).subtype
  have stable : ∀ g ∈ K, ∀ v ∈ LinearMap.range diag, ρ g v ∈ LinearMap.range diag := by
    intro g hg v hv
    obtain ⟨y, rfl⟩ := hv
    refine ⟨y, ?_⟩
    change (y : V) + ρ k (y : V) = ρ g ((y : V) + ρ k (y : V))
    rw [map_add, ← mul_apply_eq_comp, ← map_mul]
    have hgk := K.mul_mem hg hkK
    by_cases hmem : g ∈ H
    · have hnot : g * k ∉ H := by
        intro h
        apply hk
        simpa using H.mul_mem (H.inv_mem hmem) h
      rw [fix g hg hmem, swap (g * k) hgk hnot]
    · have hmem' : g * k ∈ H := by
        simpa using ht g⁻¹ (fun h => hmem (H.inv_mem_iff.mp h)) k hk
      rw [swap g hg hmem, fix (g * k) hgk hmem', add_comm]
  rcases hf (LinearMap.range diag) stable with hbot | htop
  · have hxA : e.symm (x, x) ∈ LinearMap.range diag := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hxA
    exact hx0 (congrArg Prod.fst (e.symm.injective (hxA.trans (map_zero e.symm).symm)))
  · have hxA : e.symm (x, 0) ∈ LinearMap.range diag := Submodule.eq_top_iff'.mp htop _
    obtain ⟨y, hy⟩ := hxA
    have hxy : (y, y) = (x, 0) := e.symm.injective hy
    exact hx0 ((congrArg Prod.fst hxy).symm.trans (congrArg Prod.snd hxy))

/-- Applied with each subgroup in the initial range, this gives one and
the same nontrivial irreducible representation of half the dimension. -/
theorem child [FiniteDimensional ℂ V] (s : Split ρ H T) (ht : TwoCosets H)
    (hx : ∃ g ∈ K, g ∉ H) (hf : Firm ρ K) (hd : 1 < Module.finrank ℂ V) :
    Firm (positive s) (below H K) ∧ Active (positive s) (below H K) :=
  ⟨s.firm_positive ht hx hf, s.active_positive ht hx hf hd⟩

end Swan.Split

