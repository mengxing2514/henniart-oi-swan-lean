module

public import Swan.Schur
public import Swan.Twist

/-!
# Extending the sign at a central layer

On the first layer where a representation splits, an invariant
operator for the smaller group transforms by signs on the larger group.
Every conjugate transforms by the same signs, so Schur's lemma on the
larger group yields a character of the entire ambient group.
-/

@[expose] public section

noncomputable section
namespace Swan
open Twist

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {K N : Subgroup G} {T : Module.End ℂ V}

private theorem act_product (g : G) (A B : Module.End ℂ V) :
    act ρ g (A * B) = act ρ g A * act ρ g B := by
  unfold act
  simp only [mul_assoc]
  rw [← mul_assoc (ρ g⁻¹) (ρ g), ← map_mul, inv_mul_cancel, map_one, one_mul]

private theorem act_one (g : G) :
    act ρ g (1 : Module.End ℂ V) = 1 := by
  simp only [act, mul_one, ← map_mul, mul_inv_cancel, map_one]

private theorem act_smul (g : G) (a : ℂ) (A : Module.End ℂ V) :
    act ρ g (a • A) = a • act ρ g A := by
  simp only [act, mul_smul_comm, smul_mul_assoc]

variable [FiniteDimensional ℂ V]

private theorem act_proportional (h : Layer K N) (hf : Firm ρ K)
    (hinv : T * T = 1) (hn : Co ρ N T)
    (hs : ∀ k ∈ K, ρ k * T = T * ρ k ∨ ρ k * T = -(T * ρ k)) (g : G) :
    ∃ a : ℂ, act ρ g T = a • T := by
  have hc : Co ρ K (act ρ g T * T) := by
    intro k hk
    apply (act_iff k _ _).mp
    rw [act_product, ← exchange h hn g k hk]
    rcases hs k hk with hp | hm
    · rw [(act_iff k T T).mpr hp]
    · have he : act ρ k T = -T := (act_iff k T (-T)).mpr (by rw [hm, neg_mul])
      rw [he, act_neg, neg_mul_neg]
  obtain ⟨a, ha⟩ := scalar_of_firm hf hc
  exact ⟨a, by simpa only [mul_assoc, hinv, mul_one, smul_mul_assoc, one_mul] using
                  congrArg (· * T) ha⟩

theorem exists_extension (h : Layer K N) (hf : Firm ρ K)
    (hinv : T * T = 1) (hn : Co ρ N T) (ht : ¬ Scalar T)
    (hs : ∀ k ∈ K, ρ k * T = T * ρ k ∨ ρ k * T = -(T * ρ k)) :
    ∃ χ : G →* ℂ, (∀ g, act ρ g T = χ g • T) ∧ ∀ g, χ g * χ g = 1 := by
  have hT : T ≠ 0 := fun he => ht ⟨0, by rw [he, zero_smul]⟩
  have h1 : (1 : Module.End ℂ V) ≠ 0 := by
    intro he
    exact hT (by calc T = 1 * T := (one_mul _).symm
                      _ = 0 := by rw [he, zero_mul])
  choose a ha using act_proportional h hf hinv hn hs
  let χ : G →* ℂ :=
    { toFun := a
      map_one' := by
        apply smul_left_injective ℂ hT
        change a 1 • T = (1 : ℂ) • T
        rw [← ha, one_smul]
        simp [act]
      map_mul' := by
        intro x y
        apply smul_left_injective ℂ hT
        change a (x * y) • T = (a x * a y) • T
        rw [← ha, ← act_mul, ha y, act_smul, ha x, smul_smul, mul_comm (a y)] }
  refine ⟨χ, ha, fun g => ?_⟩
  apply smul_left_injective ℂ h1
  change (a g * a g) • (1 : Module.End ℂ V) = (1 : ℂ) • (1 : Module.End ℂ V)
  have aux := act_product (ρ := ρ) g T T
  rw [hinv, act_one, ha, smul_mul_assoc, mul_smul_comm, hinv, smul_smul] at aux
  rw [one_smul, ← aux]

/-- A single quadratic character, with the required support and splitting. -/
structure Cut (ρ : Representation ℂ G V) (K N : Subgroup G)
    (χ : G →* ℂ) (T : Module.End ℂ V) : Prop where
  quadratic : ∀ g, χ g * χ g = 1
  two : TwoCosets χ.ker
  hit : ∃ k ∈ K, k ∉ χ.ker
  misses : N ≤ χ.ker
  split : Split ρ χ.ker T

theorem make_cut (h : Layer K N) (hf : Firm ρ K)
    (hinv : T * T = 1) (hn : Co ρ N T) (ht : ¬ Scalar T)
    (hs : ∀ k ∈ K, ρ k * T = T * ρ k ∨ ρ k * T = -(T * ρ k)) :
    ∃ χ : G →* ℂ, Cut ρ K N χ T := by
  obtain ⟨χ, ha, hq⟩ := exists_extension h hf hinv hn ht hs
  have hT : T ≠ 0 := fun he => ht ⟨0, by rw [he, zero_smul]⟩
  have hout : ∀ g ∉ χ.ker, χ g = -1 := by
    intro g hg
    exact (sq_eq_one_iff.mp (by rw [sq, hq] : χ g ^ 2 = 1)).resolve_left hg
  have hc : Co ρ χ.ker T := by
    intro g hg
    apply (act_iff g T T).mp
    rw [ha, MonoidHom.mem_ker.mp hg, one_smul]
  refine ⟨χ, hq, ?_, ?_, ?_, hinv, hc, ?_⟩
  · intro g hg g' hg'
    rw [MonoidHom.mem_ker, map_mul, MonoidHom.map_inv, inv_eq_of_mul_eq_one_right (hq g),
        hout g hg, hout g' hg', neg_mul_neg, one_mul]
  · by_contra non
    exact ht (scalar_of_firm hf (fun k hk => hc k (by by_contra hk'; exact non ⟨k, hk, hk'⟩)))
  · intro n hn'
    rw [MonoidHom.mem_ker]
    apply smul_left_injective ℂ hT
    change χ n • T = (1 : ℂ) • T
    rw [← ha, (act_iff n T T).mpr (hn n hn'), one_smul]
  · intro g hg
    rw [← neg_mul]
    apply (act_iff g T (-T)).mp
    rw [ha, hout g hg, neg_one_smul]

end Swan
