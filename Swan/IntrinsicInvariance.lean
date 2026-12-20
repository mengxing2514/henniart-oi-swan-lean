module

public import Swan.Intrinsic

/-!
The lower groups depend only on the powers of the maximal ideal. The Swan
sum may stop at any index for which the next group is trivial, so the
choice of uniformizer and the choice of cutoff do not affect the result.
-/

@[expose] public section

noncomputable section
namespace Swan.DVR

open IsLocalRing

variable {G R V : Type*} [Group G] [CommRing R] [MulSemiringAction G R]
  [AddCommGroup V] [Module ℂ V]

/-- The kernel of the action modulo the (i + 1)-st power of the maximal ideal. -/
def idealRam (G R : Type*) [Group G] [CommRing R] [IsLocalRing R] [MulSemiringAction G R]
    (i : ℕ) : Subgroup G where
  carrier := {g | ∀ x : R, g • x - x ∈ (maximalIdeal R) ^ (i + 1)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    intro x
    rw [mul_smul]
    simpa only [sub_add_sub_cancel] using
      ((maximalIdeal R) ^ (i + 1)).add_mem (hg (h • x)) (hh x)
  inv_mem' {g} hg := by
    intro x
    have h := hg (g⁻¹ • x)
    rw [smul_inv_smul] at h
    simpa only [neg_sub] using ((maximalIdeal R) ^ (i + 1)).neg_mem h

theorem mem_idealRam [IsLocalRing R] {i : ℕ} {g : G} :
    g ∈ idealRam G R i ↔ ∀ x : R, g • x - x ∈ (maximalIdeal R) ^ (i + 1) := Iff.rfl

variable [IsDomain R] [IsDiscreteValuationRing R] {π π' : R}

theorem ram_eq_idealRam (G : Type*) [Group G] [MulSemiringAction G R]
    (hπ : Irreducible π) (i : ℕ) : ram G π i = idealRam G R i := by
  ext g
  simp only [mem_ram, mem_idealRam, hπ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

theorem ram_eq_of_irreducible (G : Type*) [Group G] [MulSemiringAction G R]
    (hπ : Irreducible π) (hπ' : Irreducible π') (i : ℕ) : ram G π i = ram G π' i :=
  (ram_eq_idealRam G hπ i).trans (ram_eq_idealRam G hπ' i).symm

private theorem fixedCodim_bot (ρ : Representation ℂ G V) : fixedCodim ρ ⊥ = 0 := by
  have ht : Representation.invariants (ρ.comp (⊥ : Subgroup G).subtype) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    rw [Representation.mem_invariants]
    intro g
    change ρ (g : G) x = x
    rw [Subgroup.mem_bot.mp g.property, map_one]
    rfl
  rw [fixedCodim, ht, finrank_top, sub_self]

private theorem swan_stable (I : Subgroup G) (grp : ℕ → Subgroup G) (ha : Antitone grp)
    (ρ : Representation ℂ G V) {l m : ℕ} (hle : l ≤ m) (hl : grp l = ⊥) :
    swanWithInertia I grp l ρ = swanWithInertia I grp m ρ := by
  unfold swanWithInertia
  refine Finset.sum_subset (Finset.range_mono hle) ?_
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  have he : grp i = ⊥ := eq_bot_iff.mpr ((ha hi).trans hl.le)
  rw [he, fixedCodim_bot, mul_zero]

variable [Finite G] [FaithfulSMul G R] [CharP (ResidueField R) 2] [Finite (ResidueField R)]

/-- This includes the tame case l = 0, when all positive groups are trivial. -/
theorem exponent_eq_of_cutoff (hπ : Irreducible π) (ρ : Representation ℂ G V)
    {l : ℕ} (hl : ram G π (l + 1) = ⊥) :
    exponent π ρ = swanWithInertia (ram G π 0) (fun i => ram G π (i + 1)) l ρ := by
  have ha : Antitone (fun i => ram G π (i + 1)) :=
    fun _ _ h => ram_anti G π (Nat.succ_le_succ h)
  rcases le_total (length (ram G π 1) π) l with h | h
  · exact swan_stable _ _ ha ρ h (last_ram G hπ _ le_rfl)
  · exact (swan_stable _ _ ha ρ h hl).symm

/-- A formula involving only the action modulo powers of the maximal ideal. -/
theorem exponent_eq_idealRam (hπ : Irreducible π) (ρ : Representation ℂ G V)
    {l : ℕ} (hl : idealRam G R (l + 1) = ⊥) :
    exponent π ρ = swanWithInertia (idealRam G R 0) (fun i => idealRam G R (i + 1)) l ρ := by
  have hc : ram G π (l + 1) = ⊥ := (ram_eq_idealRam G hπ _).trans hl
  simpa only [ram_eq_idealRam G hπ] using exponent_eq_of_cutoff hπ ρ hc

theorem exponent_eq_of_irreducible (hπ : Irreducible π) (hπ' : Irreducible π')
    (ρ : Representation ℂ G V) : exponent π ρ = exponent π' ρ := by
  have hl : idealRam G R (length (ram G π 1) π + 1) = ⊥ :=
    (ram_eq_idealRam G hπ _).symm.trans (last_ram G hπ _ le_rfl)
  exact (exponent_eq_idealRam hπ ρ hl).trans (exponent_eq_idealRam hπ' ρ hl).symm

end Swan.DVR
