module

public import Swan.Profile
public import Swan.Sign

/-!
# Strictness for nontrivial irreducible representations of a wild group

The first ramification group has weight one. If the initial score is zero,
that weight contributes to the length c. If it is positive, every live layer
has the same sign and the orthogonal lower bound controls the entire length m.
-/

@[expose] public section

noncomputable section
namespace Swan.Filtration

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  (F : Filtration G) {e : ℝ}

private theorem first_part (hlen : 0 < F.len) (P : Subgroup G → Prop) (hp : P ⊤) :
    1 ≤ ∑ i ∈ Finset.range F.len, part (F.grp i) (P (F.grp i)) := by
  have heq : part (F.grp 0) (P (F.grp 0)) = 1 := by
    rw [F.first, part, ite_eq_left hp, wt, Subgroup.card_top]
    exact div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine heq.ge.trans (Finset.single_le_sum (f := fun i => part (F.grp i) (P (F.grp i)))
    ?_ (Finset.mem_range.mpr hlen))
  intro i _
  unfold part
  split
  · exact (wt_pos _).le
  · exact le_rfl

theorem one_le_profile_m (ρ : Representation ℂ G V) (h : Live ρ ⊤) :
    1 ≤ (F.profile e ρ).m :=
  F.first_part (F.lt_len_of_live ρ (by rw [F.first]; exact h)) (Live ρ) h

theorem one_le_profile_c_of_zero (ρ : Representation ℂ G V) (h : Live ρ ⊤)
    (hz : score ρ ⊤ = 0) : 1 ≤ (F.profile e ρ).c :=
  F.first_part (F.lt_len_of_live ρ (by rw [F.first]; exact h))
    (fun K => Live ρ K ∧ score ρ K = 0) ⟨h, hz⟩

variable [FiniteDimensional ℂ V]

theorem profile_c_eq_zero_of_ne (ρ : Representation ℂ G V) (h : Live ρ ⊤)
    (hn : score ρ ⊤ ≠ 0) : (F.profile e ρ).c = 0 := by
  simp only [profile]
  apply Finset.sum_eq_zero
  intro i _
  unfold part
  apply ite_eq_right
  rintro ⟨hi, hz⟩
  exact hn ((h.persist hi le_top hn).symm.trans hz)

/-- If the top sign is positive the full live interval has positive sign. -/
theorem one_le_delta_of_positive (ρ : Representation ℂ G V) (h : Live ρ ⊤)
    (hb : (F.profile e ρ).Bounds) (hp : score ρ ⊤ = 1) : 1 ≤ F.delta ρ := by
  have hn : score ρ ⊤ ≠ 0 := hp.symm ▸ one_ne_zero
  have hs : (F.profile e ρ).sign = 1 :=
    (h.persist (F.live_stop ρ h) le_top hn).trans hp
  have hd := hb.orthogonal hs
  rw [F.profile_c_eq_zero_of_ne ρ h hn, sub_zero] at hd
  exact (F.one_le_profile_m ρ h).trans hd

/-- The first layer gives a quantitative gap even for one-dimensional characters. -/
theorem min_one_le_delta (ρ : Representation ℂ G V) (h : Live ρ ⊤)
    (hb : (F.profile e ρ).Bounds) (hns : ¬ HasSign ρ ⊤ (-1)) :
    min 1 e ≤ F.delta ρ := by
  rcases score_trichotomy h.1 h.2 with ⟨hz, _⟩ | ⟨hp, _⟩ | ⟨_, hs⟩
  · exact (min_le_min (F.one_le_profile_c_of_zero ρ h hz) le_rfl).trans hb.lower
  · exact (min_le_left _ _).trans (F.one_le_delta_of_positive ρ h hb hp)
  · exact (hns hs).elim

/-- In dimensions above one the full lower bound avoids the cutoff at e. -/
theorem one_le_delta_of_one_lt (ρ : Representation ℂ G V) (h : Live ρ ⊤)
    (hb : (F.profile e ρ).Bounds) (hns : ¬ HasSign ρ ⊤ (-1))
    (hd : 1 < Module.finrank ℂ V) : 1 ≤ F.delta ρ := by
  rcases score_trichotomy h.1 h.2 with ⟨hz, _⟩ | ⟨hp, _⟩ | ⟨_, hs⟩
  · exact (F.one_le_profile_c_of_zero ρ h hz).trans (hb.fullLower hd)
  · exact F.one_le_delta_of_positive ρ h hb hp
  · exact (hns hs).elim

theorem strict (he : 0 < e) (ρ : Representation ℂ G V) (h : Live ρ ⊤)
    (hb : (F.profile e ρ).Bounds) (hns : ¬ HasSign ρ ⊤ (-1)) : 0 < F.delta ρ :=
  (lt_min zero_lt_one he).trans_le (F.min_one_le_delta ρ h hb hns)

theorem symplectic_of_delta_zero (he : 0 < e) (ρ : Representation ℂ G V) (h : Live ρ ⊤)
    (hb : (F.profile e ρ).Bounds) (hz : F.delta ρ = 0) : HasSign ρ ⊤ (-1) := by
  by_contra hns
  exact (F.strict he ρ h hb hns).ne' hz

end Swan.Filtration
