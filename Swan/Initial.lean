module

public import Swan.Filtration

/-!
# The initial segment of nontrivial irreducible restrictions

Index zero is the whole wild subgroup. Beyond the filtration length the
subgroup is trivial, so a live representation has a last live index.
-/

@[expose] public section

noncomputable section
namespace Swan

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {K J : Subgroup G}

/-- The restriction is irreducible and at least one element acts nontrivially. -/
def Live (ρ : Representation ℂ G V) (K : Subgroup G) : Prop :=
  Firm ρ K ∧ Active ρ K

theorem Live.mono (h : Live ρ K) (hle : K ≤ J) : Live ρ J := by
  obtain ⟨hf, g, hg, v, hv⟩ := h
  exact ⟨fun W hw => hf W (fun g hg => hw g (hle hg)), g, hle hg, v, hv⟩

theorem Active.finrank_pos [FiniteDimensional ℂ V] (h : Active ρ K) :
    0 < Module.finrank ℂ V := by
  obtain ⟨g, _, v, hv⟩ := h
  exact Module.finrank_pos_iff.mpr ⟨ρ g v, v, hv⟩

theorem not_active_bot (ρ : Representation ℂ G V) : ¬ Active ρ ⊥ := by
  rintro ⟨g, hg, v, hv⟩
  rw [Subgroup.mem_bot] at hg
  exact hv (by rw [hg, map_one]; rfl)

/-- In dimension greater than one, a pointwise trivial action leaves a
nonzero proper line invariant. -/
theorem Firm.active_of_one_lt [FiniteDimensional ℂ V] (hf : Firm ρ K)
    (hd : 1 < Module.finrank ℂ V) : Active ρ K := by
  have hpos : 0 < Module.finrank ℂ V := lt_trans Nat.zero_lt_one hd
  let _ : Nontrivial V := Module.finrank_pos_iff.mp hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  let W := Submodule.span ℂ ({x} : Set V)
  by_contra hn
  have stable : ∀ g ∈ K, ∀ v ∈ W, ρ g v ∈ W := by
    intro g hg v hv
    have hv' : ρ g v = v := Classical.byContradiction fun h => hn ⟨g, hg, v, h⟩
    rwa [hv']
  rcases hf W stable with hbot | htop
  · exact hx (W.eq_bot_iff.mp hbot x (Submodule.mem_span_singleton_self x))
  · have hdim : Module.finrank ℂ W = 1 := finrank_span_singleton (K := ℂ) hx
    rw [htop, finrank_top] at hdim
    exact (ne_of_gt hd) hdim

namespace Filtration

variable (F : Filtration G) (ρ : Representation ℂ G V)

open scoped Classical in
/-- The last index in the initial segment, with value zero when the segment is empty. -/
def stop : ℕ :=
  Nat.findGreatest (fun i => Live ρ (F.grp i)) F.len

theorem lt_len_of_live {i : ℕ} (hi : Live ρ (F.grp i)) : i < F.len := by
  by_contra! h
  rw [F.last i h] at hi
  exact not_active_bot ρ hi.2

theorem live_stop (h : Live ρ ⊤) : Live ρ (F.grp (F.stop ρ)) := by
  classical
  have h0 : Live ρ (F.grp 0) := by rwa [F.first]
  exact Nat.findGreatest_spec (P := fun i => Live ρ (F.grp i)) (Nat.zero_le F.len) h0

theorem stop_lt (h : Live ρ ⊤) : F.stop ρ < F.len :=
  F.lt_len_of_live ρ (F.live_stop ρ h)

theorem live_iff (h : Live ρ ⊤) {i : ℕ} : Live ρ (F.grp i) ↔ i ≤ F.stop ρ := by
  classical
  constructor
  · intro hi
    exact Nat.le_findGreatest (P := fun j => Live ρ (F.grp j)) (F.lt_len_of_live ρ hi).le hi
  · intro hi
    exact (F.live_stop ρ h).mono (F.anti hi)

/-- The next restriction is genuinely reducible when the parent has dimension
greater than one. This also covers a jump straight to the trivial subgroup. -/
theorem after [FiniteDimensional ℂ V] (h : Live ρ ⊤) (hd : 1 < Module.finrank ℂ V) :
    ¬ Firm ρ (F.grp (F.stop ρ + 1)) := by
  intro hf
  exact Nat.not_succ_le_self _ ((F.live_iff ρ h).mp ⟨hf, hf.active_of_one_lt hd⟩)

end Filtration
end Swan

