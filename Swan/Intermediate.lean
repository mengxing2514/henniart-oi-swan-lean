module

public import Swan.Arithmetic
public import Swan.UnitLaw

/-!
# Arithmetic input indexed by the actual intermediate subgroups

An embedded group and its image carry equivalent pulled back filtrations.
The costs of characters and of their squares agree term by term. Hence it
suffices to give the local unit input once for each subgroup.
-/

@[expose] public section

namespace Swan.Filtration

universe u
variable {G : Type u} [Group G] {F : Filtration G} {e : ℝ}

/-- The unit realizations needed over the intermediate fields. -/
def Intermediate (F : Filtration G) (e : ℝ) : Prop :=
  ∀ H : Subgroup G, (F.sub H).UnitInput (e * H.index)

section Transport

variable {J : Type*} [Group J] (F : Filtration G) (f : J →* G) (hf : Function.Injective f)

/-- A character on the domain and the corresponding character on the
image have the same conductor cost. -/
theorem cost_pull_range (χ : J →* ℂ) :
    (F.pull f hf).cost χ =
      (F.sub f.range).cost (χ.comp (MonoidHom.ofInjective hf).symm.toMonoidHom) := by
  classical
  let E := MonoidHom.ofInjective hf
  have hc : Nat.card J = Nat.card f.range := Nat.card_congr E.toEquiv
  simp only [cost, pull_len, sub_len, pull_grp, sub_grp]
  refine Finset.sum_congr rfl fun i _ => ?_
  let K := (F.grp i).comap f
  let L := below f.range (F.grp i)
  have hmem (x : J) : E x ∈ L ↔ x ∈ K := Iff.rfl
  have he : K.map E.toMonoidHom = L := by
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hz' : z = x := E.injective hzx
      exact (hmem x).mpr (hz' ▸ hz)
    · exact fun hx => ⟨x, (hmem x).mp hx, rfl⟩
  have hw : wt K = wt L := by
    rw [wt, wt, ← he, Subgroup.card_map_of_injective (f := E.toMonoidHom) E.injective, hc]
  have hhit : (∃ x ∈ K, χ x ≠ 1) ↔ (∃ y ∈ L, (χ.comp E.symm.toMonoidHom) y ≠ 1) := by
    constructor
    · rintro ⟨x, hx, hχ⟩
      exact ⟨E x, (hmem x).mpr hx, by simpa using hχ⟩
    · rintro ⟨y, hy, hχ⟩
      exact ⟨E.symm y, (hmem _).mp (by rwa [E.apply_symm_apply]), hχ⟩
  change part K (∃ x ∈ K, χ x ≠ 1) =
    part L (∃ y ∈ L, (χ.comp E.symm.toMonoidHom) y ≠ 1)
  simp only [part, hw, hhit]

theorem lineLaw_pull_of_range (h : (F.sub f.range).LineLaw e) :
    (F.pull f hf).LineLaw e := by
  let E := (MonoidHom.ofInjective hf).symm.toMonoidHom
  have hs (χ : J →* ℂ) : (χ * χ).comp E = χ.comp E * χ.comp E := by
    ext x
    rfl
  constructor
  · intro χ
    rw [F.cost_pull_range f hf χ, F.cost_pull_range f hf (χ * χ), hs χ]
    exact h.square (χ.comp E)
  · intro χ
    rw [F.cost_pull_range f hf χ, F.cost_pull_range f hf (χ * χ), hs χ]
    exact h.high (χ.comp E)

end Transport

variable [Finite G]

private theorem scale_index (H : Subgroup G) (e : ℝ) :
    e * (Nat.card G : ℝ) / Nat.card H = e * H.index := by
  have hp : (Nat.card H : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [← H.index_mul_card, Nat.cast_mul, ← mul_assoc, mul_div_cancel_right₀ _ hp]

/-- A purely numerical input, quantified only over the subgroups of G. -/
theorem LocalLaws.of_subgroups
    (h : ∀ H : Subgroup G, (F.sub H).LineLaw (e * H.index)) : F.LocalLaws e := by
  intro J _ _ f hf
  have hc : Nat.card J = Nat.card f.range :=
    Nat.card_congr (MonoidHom.ofInjective hf).toEquiv
  rw [hc, scale_index]
  exact F.lineLaw_pull_of_range f hf (h f.range)

theorem localLaws_iff_subgroups :
    F.LocalLaws e ↔ ∀ H : Subgroup G, (F.sub H).LineLaw (e * H.index) := by
  refine ⟨fun h H => ?_, LocalLaws.of_subgroups⟩
  rw [← scale_index]
  exact h H.subtype H.subtype_injective

theorem Intermediate.laws (h : F.Intermediate e) : F.LocalLaws e :=
  LocalLaws.of_subgroups fun H => (h H).lineLaw

omit [Finite G] in
theorem Intermediate.nonneg (h : F.Intermediate e) : 0 ≤ e := by
  obtain ⟨_, _, _, _, d, hd, _⟩ := h ⊤
  have he : e = (d : ℝ) := by simpa using hd
  rw [he]
  exact Nat.cast_nonneg d

end Swan.Filtration

