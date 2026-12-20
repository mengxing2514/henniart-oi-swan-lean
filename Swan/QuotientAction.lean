module

public import Swan.FixedRing

/-!
The quotient by a normal cyclic subgroup acts on the subring fixed by
its generator. For an involution on a domain, trace and norm determine
each orbit, so a faithful action stays faithful after passing to the quotient.
-/

@[expose] public section

noncomputable section

namespace Swan.DVR

open IsLocalRing

variable {G : Type*} [Group G] {τ : G}

theorem zpowers_normal (hz : τ ∈ Subgroup.center G) : (Subgroup.zpowers τ).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hz)

theorem mem_zpowers_iff (hτ : τ * τ = 1) (g : G) :
    g ∈ Subgroup.zpowers τ ↔ g = 1 ∨ g = τ := by
  constructor
  · intro hg
    have hfin : IsOfFinOrder τ :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by rw [pow_two, hτ]⟩
    obtain ⟨n, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.mpr hg
    clear hg
    change τ ^ n = 1 ∨ τ ^ n = τ
    induction n with
    | zero => exact Or.inl (pow_zero τ)
    | succ n ih =>
      rw [pow_succ]
      rcases ih with h | h
      · exact Or.inr (by rw [h, one_mul])
      · exact Or.inl (by rw [h, hτ])
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

theorem quotient_card (hτ : τ * τ = 1) (hne : τ ≠ 1) :
    Nat.card (G ⧸ Subgroup.zpowers τ) * 2 = Nat.card G := by
  have horder : orderOf τ = 2 := orderOf_eq_prime (by rw [pow_two, hτ]) hne
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers τ),
    Nat.card_zpowers, horder]

theorem quotient_pgroup (τ : G) [(Subgroup.zpowers τ).Normal] (hG : IsPGroup 2 G) :
    IsPGroup 2 (G ⧸ Subgroup.zpowers τ) :=
  hG.to_quotient _

variable {R : Type*} [CommRing R] [MulSemiringAction G R]

/-- The action of a coset is the restriction of any representative. -/
instance quotientAction (τ : G) (R : Type*) [CommRing R] [MulSemiringAction G R]
    [(Subgroup.zpowers τ).Normal] :
    MulSemiringAction (G ⧸ Subgroup.zpowers τ) (fixedRing τ R) where
  smul := Quotient.lift (fun (g : G) (x : fixedRing τ R) => (⟨g • (x : R), by
    have h := smul_eq_self_of_mem_zpowers
      (‹(Subgroup.zpowers τ).Normal›.conj_mem' _ (Subgroup.mem_zpowers τ) g)
      (fixedRing_smul x)
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h
    exact h⟩ : fixedRing τ R)) (by
      intro g k h
      funext x
      apply Subtype.ext
      have he := smul_eq_self_of_mem_zpowers (QuotientGroup.leftRel_apply.mp h)
        (fixedRing_smul x)
      rw [mul_smul, inv_smul_eq_iff] at he
      exact he.symm)
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul := Quotient.ind₂ fun g k x => Subtype.ext (mul_smul g k x.1)
  smul_zero := Quotient.ind fun g => Subtype.ext (smul_zero g)
  smul_add := Quotient.ind fun g x y => Subtype.ext (smul_add g x.1 y.1)
  smul_one := Quotient.ind fun g => Subtype.ext (smul_one g)
  smul_mul := Quotient.ind fun g x y => Subtype.ext (smul_mul' g x.1 y.1)

@[simp] theorem quotient_smul_coe (τ : G) [(Subgroup.zpowers τ).Normal] (g : G)
    (x : fixedRing τ R) :
    (((g : G ⧸ Subgroup.zpowers τ) • x : fixedRing τ R) : R) = g • (x : R) := rfl

variable [IsDomain R]

private theorem fixes_or_conjugates (hτ : τ * τ = 1) (g : G)
    (hg : ∀ x : fixedRing τ R, g • (x : R) = (x : R)) (x : R) :
    g • x = x ∨ g • x = τ • x := by
  have ht : g • x + g • τ • x = x + τ • x := by
    rw [← smul_add]
    exact hg ⟨x + τ • x, by
      change τ • (x + τ • x) = _
      rw [smul_add, ← mul_smul, hτ, one_smul, add_comm]⟩
  have hn : (g • x) * (g • τ • x) = x * (τ • x) := by
    rw [← smul_mul']
    exact hg ⟨x * (τ • x), by
      change τ • (x * (τ • x)) = _
      rw [smul_mul', ← mul_smul, hτ, one_smul, mul_comm]⟩
  have hz : (g • x - x) * (g • x - τ • x) = 0 := by
    calc
      _ = (g • x) * (g • x - (x + τ • x)) + x * (τ • x) := by ring
      _ = 0 := by rw [← ht, ← hn]; ring
  simpa only [mul_eq_zero, sub_eq_zero] using hz

/-- The two possible conjugates of each element determine a single
automorphism on the whole domain, by applying additivity to pairs. -/
theorem quotient_faithful [FaithfulSMul G R] [(Subgroup.zpowers τ).Normal]
    (hτ : τ * τ = 1) :
    FaithfulSMul (G ⧸ Subgroup.zpowers τ) (fixedRing τ R) := by
  apply faithfulSMul_iff.mpr
  intro q
  refine QuotientGroup.induction_on q ?_
  intro g hg
  have hfix : ∀ x : fixedRing τ R, g • (x : R) = (x : R) :=
    fun x => congrArg Subtype.val (hg x)
  have h := fixes_or_conjugates hτ g hfix
  rw [QuotientGroup.eq_one_iff, mem_zpowers_iff hτ]
  by_cases hall : ∀ x : R, g • x = x
  · exact Or.inl (faithfulSMul_iff.mp inferInstance g hall)
  right
  push Not at hall
  obtain ⟨x, hx⟩ := hall
  have htx := (h x).resolve_left hx
  apply FaithfulSMul.eq_of_smul_eq_smul (α := R)
  intro y
  rcases h y with hy | hy
  · rcases h (x + y) with hs | hs
    · rw [smul_add, hy] at hs
      exact (hx (add_right_cancel hs)).elim
    · rw [smul_add, smul_add, htx] at hs
      exact add_left_cancel hs
  · exact hy

theorem quotient_trivialResidue [IsLocalRing R] (τ : G) [(Subgroup.zpowers τ).Normal]
    (hr : TrivialResidue G R) :
    TrivialResidue (G ⧸ Subgroup.zpowers τ) (fixedRing τ R) := by
  intro q x
  refine QuotientGroup.induction_on q ?_
  intro g
  apply (ResidueField.map (fixedRing τ R).subtype).injective
  exact hr g (x : R)

end Swan.DVR
