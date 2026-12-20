module

public import Swan.Profile
public import Swan.Extension

/-!
# The one-dimensional ramification input

The hypotheses only concern one-dimensional characters on subgroups.
The factor in the absolute ramification index is the index of that subgroup.
-/

@[expose] public section

noncomputable section
namespace Swan
namespace Filtration

universe u
variable {G : Type u} [Group G] [Finite G] {F : Filtration G} {e : ℝ}

/-- One-dimensional conductor laws over all intermediate base fields.
The embedding formulation makes transitivity of restriction explicit. -/
def LocalLaws (F : Filtration G) (e : ℝ) : Prop :=
  ∀ {J : Type u} [Group J] [Finite J] (f : J →* G) (hf : Function.Injective f),
    (F.pull f hf).LineLaw (e * (Nat.card G : ℝ) / Nat.card J)

theorem LocalLaws.here (h : F.LocalLaws e) : F.LineLaw e := by
  have hs := h (MonoidHom.id G) Function.injective_id
  have hp : (Nat.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [mul_div_cancel_right₀ _ hp] at hs
  exact hs

omit [Finite G] in
theorem LocalLaws.sub (h : F.LocalLaws e) {H K : Subgroup G}
    (ht : TwoCosets H) (hx : ∃ g ∈ K, g ∉ H) : (F.sub H).LocalLaws (2 * e) := by
  intro J _ _ f hf
  have hs := h (H.subtype.comp f) (H.subtype_injective.comp hf)
  have hr : e * (Nat.card G : ℝ) = 2 * e * (Nat.card H : ℝ) := by
    rw [card_two ht hx, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hr] at hs
  exact hs

omit [Finite G] in
theorem cost_sq_zero (F : Filtration G) (χ : G →* ℂ) (hq : ∀ g, χ g * χ g = 1) :
    F.cost (χ * χ) = 0 := by
  unfold cost
  apply Finset.sum_eq_zero
  intro i _
  apply ite_eq_right
  rintro ⟨g, _, hne⟩
  exact hne (hq g)

omit [Finite G] in
theorem LineLaw.quadratic (law : F.LineLaw e) (he : 0 ≤ e)
    (χ : G →* ℂ) (hq : ∀ g, χ g * χ g = 1) : F.cost χ ≤ 2 * e := by
  by_contra! h
  have hl := law.high χ h
  rw [F.cost_sq_zero χ hq] at hl
  linarith

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ G V} {χ : G →* ℂ} {T : Module.End ℂ V}

abbrev AtCut (F : Filtration G) (ρ : Representation ℂ G V) (χ : G →* ℂ)
    (T : Module.End ℂ V) : Prop :=
  Cut ρ (F.grp (F.stop ρ)) (F.grp (F.stop ρ + 1)) χ T

variable (F ρ)

omit [Finite G] [FiniteDimensional ℂ V] in
theorem hit_of_live (cut : F.AtCut ρ χ T) (h : Live ρ ⊤)
    {i : ℕ} (hi : Live ρ (F.grp i)) : ∃ k ∈ F.grp i, k ∉ χ.ker := by
  obtain ⟨k, hk, ho⟩ := cut.hit
  exact ⟨k, F.anti ((F.live_iff ρ h).mp hi) hk, ho⟩

omit [Finite G] [FiniteDimensional ℂ V] in
theorem miss_of_not_live (cut : F.AtCut ρ χ T) (h : Live ρ ⊤)
    {i : ℕ} (hi : ¬ Live ρ (F.grp i)) : F.grp i ≤ χ.ker := by
  have hi' : F.stop ρ < i := lt_of_not_ge (mt (F.live_iff ρ h).mpr hi)
  exact (F.anti hi').trans cut.misses

omit [FiniteDimensional ℂ V] in
theorem cost_at_cut (e : ℝ) (cut : F.AtCut ρ χ T) (h : Live ρ ⊤) :
    F.cost χ = (F.profile e ρ).m := by
  classical
  unfold cost
  change _ = ∑ i ∈ Finset.range F.len, part (F.grp i) (Live ρ (F.grp i))
  refine Finset.sum_congr rfl ?_
  intro i _
  have hp : (∃ g ∈ F.grp i, χ g ≠ 1) ↔ Live ρ (F.grp i) := by
    constructor
    · rintro ⟨g, hg, hne⟩
      by_contra hn
      exact hne (F.miss_of_not_live ρ cut h hn hg)
    · intro hi
      exact F.hit_of_live ρ cut h hi
  rw [hp]

end Filtration
end Swan
