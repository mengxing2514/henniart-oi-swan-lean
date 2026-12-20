module

public import Swan.Schur
public import Swan.Twist

/-!
# Normalizing the sign operator

A signed operator on the last irreducible subgroup has invariant kernel.
Its square is scalar by Schur's lemma, and injectivity excludes zero.
Scaling by a complex square root gives an involution.
-/

@[expose] public section

noncomputable section
namespace Swan

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {K N : Subgroup G} {T : Module.End ℂ V}

/-- A nonscalar operator commuting up to signs on a firm subgroup is injective. -/
theorem signed_injective (hf : Firm ρ K) (ht : ¬ Scalar T)
    (hk : ∀ k ∈ K, ρ k * T = T * ρ k ∨ ρ k * T = -(T * ρ k)) :
    Function.Injective T := by
  have hker : ∀ g ∈ K, ∀ v ∈ LinearMap.ker T, ρ g v ∈ LinearMap.ker T := by
    intro g hg v hv
    have hz : (ρ g * T) v = 0 := by
      rw [mul_apply_eq_comp, LinearMap.mem_ker.mp hv, map_zero]
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp]
    rcases hk g hg with hp | hm
    · rwa [← hp]
    · rwa [hm, LinearMap.neg_apply, neg_eq_zero] at hz
  rcases hf (LinearMap.ker T) hker with hbot | htop
  · exact LinearMap.ker_eq_bot.mp hbot
  · exact (ht ⟨0, by rw [zero_smul]; exact LinearMap.ker_eq_top.mp htop⟩).elim

/-- The two signs cancel in the square. -/
theorem signed_square
    (hk : ∀ k ∈ K, ρ k * T = T * ρ k ∨ ρ k * T = -(T * ρ k)) :
    Co ρ K (T * T) := by
  intro k hmem
  rcases hk k hmem with hp | hm
  · rw [← mul_assoc, hp, mul_assoc, hp, mul_assoc]
  · rw [← mul_assoc, hm, neg_mul, mul_assoc, hm, mul_neg, neg_neg, mul_assoc]

/-- An involution realizing a nontrivial sign on K and commuting with N. -/
theorem normalized_signed [Finite G] [FiniteDimensional ℂ V]
    (h : Layer K N) (hf : Firm ρ K) (hn : ¬ Firm ρ N) :
    ∃ T, T * T = (1 : Module.End ℂ V) ∧ Co ρ N T ∧ ¬ Scalar T ∧
      ∀ k ∈ K, ρ k * T = T * ρ k ∨ ρ k * T = -(T * ρ k) := by
  obtain ⟨T, hT, ht, hk⟩ :=
    exists_signed h (fun _ => scalar_of_firm hf) (exists_nonscalar hn)
  obtain ⟨z, hz⟩ := scalar_of_firm hf (signed_square hk)
  have hne : z ≠ 0 := by
    intro he
    rw [he, zero_smul] at hz
    apply ht
    refine ⟨0, ?_⟩
    rw [zero_smul]
    apply LinearMap.ext
    intro v
    apply signed_injective hf ht hk
    rw [LinearMap.zero_apply, map_zero, ← mul_apply_eq_comp, hz, LinearMap.zero_apply]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ (by decide : 0 < 2)
  rw [pow_two] at ha
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, zero_mul] at ha
    exact inv_ne_zero hne ha.symm
  refine ⟨a • T, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, ha, hz, inv_smul_smul₀ hne]
  · intro n hmem
    rw [mul_smul_comm, smul_mul_assoc, hT n hmem]
  · rintro ⟨b, hb⟩
    apply ht
    refine ⟨a⁻¹ * b, ?_⟩
    rw [← smul_smul, ← hb, inv_smul_smul₀ ha0]
  · intro k hmem
    rw [mul_smul_comm, smul_mul_assoc]
    rcases hk k hmem with hp | hm
    · exact Or.inl (by rw [hp])
    · exact Or.inr (by rw [hm, smul_neg])

end Swan
