module

public import Swan.QuadDepth
public import Swan.CyclicJumps

/-!
# Passage to the preceding cyclic group

Only the last break disappears on quotienting by the unique involution.
-/

@[expose] public section

noncomputable section
namespace Swan
open IsLocalRing

variable {G : Type*} [Group G] {g τ : G} {n : ℕ}

theorem Filtration.wildDepth_mul (F : Filtration G) (hg : g ≠ 1) (ht : τ ≠ 1)
    (hgt : g * τ ≠ 1) (hlt : F.wildDepth g < F.wildDepth τ) :
    F.wildDepth (g * τ) = F.wildDepth g := by
  have hτ : τ ∈ F.grp (F.wildDepth g) := (F.mem_iff_lt_wildDepth ht).mpr hlt
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    have hm := (F.mem_iff_lt_wildDepth hgt).mpr h
    exact lt_irrefl _ ((F.mem_iff_lt_wildDepth hg).mp
      (((F.grp _).mul_mem_cancel_right hτ).mp hm))
  · apply le_of_not_gt
    intro h
    have hm := (F.mem_iff_lt_wildDepth hg).mpr h
    exact lt_irrefl _ ((F.mem_iff_lt_wildDepth hgt).mp
      ((F.grp _).mul_mem hm (F.anti h.le hτ)))

namespace DVR
variable [Finite G] {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [MulSemiringAction G R] [CharP (ResidueField R) 2] [Finite (ResidueField R)]
  [FaithfulSMul G R] {π : R}

variable [(Subgroup.zpowers τ).Normal]

omit [Finite G] in
theorem generator_quotient (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x) :
    ∀ x : G ⧸ Subgroup.zpowers τ, ∃ k : ℕ, (g : G ⧸ Subgroup.zpowers τ) ^ k = x := by
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers τ) x
  obtain ⟨k, rfl⟩ := hg y
  exact ⟨k, (map_pow (QuotientGroup.mk' (Subgroup.zpowers τ)) g k).symm⟩

variable [FaithfulSMul (G ⧸ Subgroup.zpowers τ) (fixedRing τ R)]

set_option maxHeartbeats 480000 in
theorem jumps_quotient (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x) (hcard : Nat.card G = 2 ^ (n + 1))
    (hτ : τ * τ = 1) (hne : τ ≠ 1) (ht : g ^ 2 ^ n = τ) {i : ℕ} (hi : i < n) :
    (filtration hπ hr hG).jumps g (i + 1) =
      (filtration (fixedNorm_irreducible hπ hr hG hne hτ) (quotient_trivialResidue τ hr)
        (quotient_pgroup τ hG)).jumps (g : G ⧸ Subgroup.zpowers τ) (i + 1) := by
  let F := filtration hπ hr hG
  obtain ⟨hx, hxt⟩ := (Filtration.last_involution hg hcard).2.2.2 i hi
  have hlt : F.wildDepth (g ^ 2 ^ i) < F.wildDepth τ := by
    have hd := F.jumps_strictMonoOn hg hcard
      (show i + 1 ∈ Set.Iic (n + 1) from Nat.le_succ_of_le hi)
      (show n + 1 ∈ Set.Iic (n + 1) from Set.mem_Iic.mpr (Nat.le_refl (n + 1))) (Nat.succ_lt_succ hi)
    rw [Filtration.jumps_succ, Filtration.jumps_succ, ht] at hd
    exact hd
  have hq : ((g ^ 2 ^ i : G) : G ⧸ Subgroup.zpowers τ) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff, mem_zpowers_iff hτ, ← ht]
    exact not_or.mpr ⟨hx, hxt⟩
  have hnot : g ^ 2 ^ i * τ ≠ 1 :=
    fun h => hxt ((mul_right_cancel (h.trans hτ.symm)).trans ht.symm)
  have hpair := wildDepth_quotient_pair hπ hr hG hτ hne _ hq
  rw [F.wildDepth_mul hx hne hnot hlt, ← two_mul] at hpair
  have hc := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hpair
  simpa only [Filtration.jumps_succ, QuotientGroup.mk_pow] using hc

end DVR
end Swan
