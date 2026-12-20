module

public import Swan.DVR
public import Mathlib.Algebra.Ring.Action.End

/-!
Classical lower ramification groups for an action on a discrete valuation ring.
Level zero is inertia. In residue characteristic two, the first positive group
is a 2-group and its wild filtration recovers the remaining positive levels.
-/

@[expose] public section

noncomputable section

namespace Swan.DVR

open IsLocalRing

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R] {π : R}

/-- The elements acting trivially modulo the (i + 1)-st power of the uniformizer. -/
def ram (G : Type*) [Group G] [MulSemiringAction G R] (π : R) (i : ℕ) : Subgroup G where
  carrier := {g | ∀ x : R, π ^ (i + 1) ∣ g • x - x}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    intro x
    rw [mul_smul]
    simpa only [sub_add_sub_cancel] using dvd_add (hg (h • x)) (hh x)
  inv_mem' {g} hg := by
    intro x
    have h := hg (g⁻¹ • x)
    rw [smul_inv_smul] at h
    exact dvd_sub_comm.mp h

theorem mem_ram {g : G} {i : ℕ} :
    g ∈ ram G π i ↔ ∀ x : R, π ^ (i + 1) ∣ g • x - x := Iff.rfl

theorem ram_anti (G : Type*) [Group G] [MulSemiringAction G R] (π : R) :
    Antitone (ram G π) := by
  intro i j hij g hg x
  exact (pow_dvd_pow π (Nat.succ_le_succ hij)).trans (hg x)

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem ram_associated (hπ : Irreducible π) (g : G) : Associated π (g • π) :=
  IsDiscreteValuationRing.associated_of_irreducible R hπ
    (hπ.map (MulSemiringAction.toRingAut G R g))

theorem ram_normal (G : Type*) [Group G] [MulSemiringAction G R]
    (hπ : Irreducible π) (i : ℕ) : (ram G π i).Normal where
  conj_mem k hk g := by
    intro x
    obtain ⟨a, ha⟩ := hk (g⁻¹ • x)
    have he := congrArg (fun y : R => g • y) ha
    simp only [smul_sub, smul_inv_smul, smul_mul', smul_pow'] at he
    rw [mul_smul, mul_smul, he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (ram_associated hπ g).dvd _) _

theorem mem_ram_zero (hπ : Irreducible π) (g : G) :
    g ∈ ram G π 0 ↔ ∀ x : R, residue R (g • x) = residue R x := by
  simp only [mem_ram, zero_add, pow_one, residue_eq_iff hπ]

theorem inertia_residue (G : Type*) [Group G] [MulSemiringAction G R]
    (hπ : Irreducible π) : TrivialResidue (ram G π 0) R :=
  fun g => (mem_ram_zero hπ g.val).mp g.property

theorem ram_residue (G : Type*) [Group G] [MulSemiringAction G R]
    (hπ : Irreducible π) : TrivialResidue (ram G π 1) R :=
  fun g => (mem_ram_zero hπ g.val).mp (ram_anti G π (Nat.zero_le 1) g.property)

variable [CharP (ResidueField R) 2] [Finite (ResidueField R)]

/-- Within inertia, the linear coefficient on the uniformizer detects wild inertia. -/
theorem mem_ram_one (hπ : Irreducible π) (g : G) :
    g ∈ ram G π 1 ↔ g ∈ ram G π 0 ∧ π ^ 2 ∣ g • π - π := by
  refine ⟨fun hg => ⟨ram_anti G π (Nat.zero_le 1) hg, hg π⟩, ?_⟩
  rintro ⟨hg, hp⟩ x
  have hd (y : R) : π ∣ g • y - y :=
    (residue_eq_iff hπ _ _).mp ((mem_ram_zero hπ g).mp hg y)
  obtain ⟨y, z, hz⟩ := residue_squares hπ x
  have hsum : π ∣ g • y + y := by
    rw [show g • y + y = g • y - y + 2 * y by ring]
    exact dvd_add (hd y) (dvd_mul_of_dvd_left (dvd_two hπ) y)
  rw [sub_eq_iff_eq_add'.mp hz, smul_add, smul_pow', smul_mul', add_sub_add_comm, sq_sub_sq]
  refine dvd_add ?_ ?_
  · rw [pow_succ', pow_one]
    exact mul_dvd_mul hsum (hd y)
  rw [show g • π * (g • z) - π * z = (g • π - π) * (g • z) + π * (g • z - z) by ring]
  refine dvd_add (dvd_mul_of_dvd_left hp _) ?_
  rw [pow_succ', pow_one]
  exact mul_dvd_mul (dvd_refl _) (hd z)

/-- Repeated squaring moves down at least one wild layer at each step. -/
theorem ram_pgroup (G : Type*) [Group G] [MulSemiringAction G R] [Finite G]
    [FaithfulSMul G R] (hπ : Irreducible π) : IsPGroup 2 (ram G π 1) := by
  let D : Lower (ram G π 1) R := Lower.ofSquares π (dvd_two hπ)
    (fun g => g.property π)
    (fun g x => (residue_eq_iff hπ _ _).mp (ram_residue G hπ g x))
    (residue_squares hπ)
  obtain ⟨F, _⟩ := D.exists_filtration (separated hπ)
  intro g
  have h (i : ℕ) : g ^ (2 ^ i : ℕ) ∈ F.grp i := by
    induction i with
    | zero => rw [F.first]; exact Subgroup.mem_top _
    | succ i ih =>
      rw [pow_succ, pow_mul, pow_two]
      exact (F.layer i).sq _ ih
  refine ⟨F.len, ?_⟩
  have he := h F.len
  rw [F.last _ le_rfl] at he
  exact Subgroup.mem_bot.mp he

variable [Finite G] [FaithfulSMul G R]

/-- Index i of the wild filtration is classical lower index i + 1. -/
theorem ram_eq_map (hπ : Irreducible π) (i : ℕ) :
    ((filtration hπ (ram_residue G hπ) (ram_pgroup G hπ)).grp i).map (ram G π 1).subtype =
      ram G π (i + 1) := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_iff_all hπ (ram_residue G hπ) (ram_pgroup G hπ) i x).mp hx
  · intro hg
    let x : ram G π 1 := ⟨g, ram_anti G π (Nat.succ_pos i) hg⟩
    exact ⟨x, (mem_iff_all hπ (ram_residue G hπ) (ram_pgroup G hπ) i x).mpr hg, rfl⟩

end Swan.DVR
