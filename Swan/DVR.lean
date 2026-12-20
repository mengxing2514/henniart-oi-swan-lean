module

public import Swan.Lower
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.GroupTheory.PGroup

/-!
The lower filtration of a finite 2-group acting faithfully on a discrete valuation
ring and trivially on its finite residue field of characteristic two.
The level is defined by the displacement of a single uniformizer.
-/

@[expose] public section

noncomputable section

namespace Swan.DVR

open IsLocalRing

variable {G R : Type*} [Group G] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [MulSemiringAction G R] {π : R}

def TrivialResidue (G R : Type*) [Group G] [CommRing R] [IsLocalRing R]
    [MulSemiringAction G R] : Prop :=
  ∀ (g : G) (x : R), residue R (g • x) = residue R x

theorem residue_zero_iff (hπ : Irreducible π) (x : R) :
    residue R x = 0 ↔ π ∣ x := by
  rw [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]

theorem residue_eq_iff (hπ : Irreducible π) (x y : R) :
    residue R x = residue R y ↔ π ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, residue_zero_iff hπ]

theorem separated (hπ : Irreducible π) (x : R) (h : ∀ n : ℕ, π ^ n ∣ x) : x = 0 := by
  by_contra hx
  have hm : FiniteMultiplicity π x := hπ.prime.finiteMultiplicity_iff_ne_zero.mpr hx
  exact hm.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) (h _)

/-- Iterate a chosen linear coefficient of the action on the uniformizer. -/
theorem linear_coeff_pow (hπ : Irreducible π) (hr : TrivialResidue G R)
    {g : G} {a : R} (ha : g • π = π * a) (n : ℕ) : π ^ 2 ∣ g ^ n • π - π * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz := (residue_eq_iff hπ _ _).mp (hr (g ^ n) a)
    have h2 := mul_dvd_mul (dvd_mul_right π (a ^ n)) hz
    rw [← pow_two] at h2
    rw [pow_succ g, mul_smul, ha, smul_mul', pow_succ a,
      show (g ^ n • π) * (g ^ n • a) - π * (a ^ n * a) =
        (g ^ n • π - π * a ^ n) * (g ^ n • a) + (π * a ^ n) * (g ^ n • a - a) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) h2

private theorem square_injective {k : Type*} [Field k] [CharP k 2] :
    Function.Injective (fun x : k => x ^ 2) := by
  intro x y h
  change x ^ 2 = y ^ 2 at h
  have h2 : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [sub_sq, h2, zero_mul, zero_mul, sub_zero, h, ← two_mul, h2, zero_mul]

private theorem two_pow_root {k : Type*} [Field k] [CharP k 2] {a : k}
    (n : ℕ) (h : a ^ (2 ^ n) = 1) : a = 1 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_mul] at h
    exact ih (square_injective (by simpa using h : (a ^ (2 ^ n)) ^ 2 = (1 : k) ^ 2))

variable [CharP (ResidueField R) 2]

theorem dvd_two (hπ : Irreducible π) : π ∣ (2 : R) := by
  rw [← residue_zero_iff hπ, map_ofNat]
  simpa using CharP.cast_eq_zero (ResidueField R) 2

/-- A 2-group acting trivially on the residue field has trivial linear coefficient. -/
theorem wild (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (g : G) : π ^ 2 ∣ g • π - π := by
  have hm : π ∣ g • π := by
    rw [← residue_zero_iff hπ, hr g π, residue_zero_iff hπ]
  obtain ⟨a, ha⟩ := hm
  obtain ⟨n, hn⟩ := hG g
  have hpow := linear_coeff_pow hπ hr ha (2 ^ n)
  rw [hn, one_smul, pow_two] at hpow
  have heq : π ∣ 1 - a ^ (2 ^ n) := by
    apply (mul_dvd_mul_iff_left hπ.ne_zero).mp
    rw [mul_sub, mul_one]
    exact hpow
  rw [← residue_eq_iff hπ, map_pow, map_one] at heq
  have hres := two_pow_root n heq.symm
  have ha1 : π ∣ a - 1 := (residue_eq_iff hπ a 1).mp (by rw [hres, map_one])
  rw [ha, pow_two, show π * a - π = π * (a - 1) by ring]
  exact mul_dvd_mul (dvd_refl _) ha1

variable [Finite (ResidueField R)]

theorem residue_squares (hπ : Irreducible π) (x : R) : ∃ y : R, π ∣ x - y ^ 2 := by
  obtain ⟨b, hb⟩ := Finite.surjective_of_injective square_injective (residue R x)
  obtain ⟨y, hy⟩ := residue_surjective (R := R) b
  refine ⟨y, ?_⟩
  rw [← residue_eq_iff hπ, map_pow, hy]
  exact hb.symm

def lower (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    Lower G R :=
  Lower.ofSquares π (dvd_two hπ) (wild hπ hr hG)
    (fun g x => (residue_eq_iff hπ _ _).mp (hr g x)) (residue_squares hπ)

theorem mem_iff_all (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (i : ℕ) (g : G) :
    g ∈ (lower hπ hr hG).grp i ↔ ∀ x : R, π ^ (i + 2) ∣ g • x - x :=
  (lower hπ hr hG).mem_grp_iff_all

variable [FaithfulSMul G R]

theorem fixes_iff_one (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (g : G) : g • π = π ↔ g = 1 := by
  refine ⟨fun hg => ?_, fun hg => hg ▸ one_smul G π⟩
  apply FaithfulSMul.eq_of_smul_eq_smul (α := R)
  intro x
  rw [one_smul]
  apply sub_eq_zero.mp
  apply separated hπ
  intro n
  have hm : g ∈ (lower hπ hr hG).grp n := by
    change π ^ (n + 2) ∣ g • π - π
    rw [hg, sub_self]
    exact dvd_zero _
  exact (pow_dvd_pow π (Nat.le_add_right n 2)).trans ((mem_iff_all hπ hr hG n g).mp hm x)

variable [Finite G]

open scoped Classical in
def length (G : Type*) [Group G] [MulSemiringAction G R] [Finite G] (π : R) : ℕ :=
  letI := Fintype.ofFinite G
  Finset.univ.sup fun g : G => multiplicity π (g • π - π)

theorem last (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    (lower hπ hr hG).grp (length G π) = ⊥ := by
  classical
  let := Fintype.ofFinite G
  refine eq_bot_iff.mpr ?_
  intro g hg
  apply Subgroup.mem_bot.mpr
  by_contra h
  have hn : g • π - π ≠ 0 := fun h0 => h ((fixes_iff_one hπ hr hG g).mp (sub_eq_zero.mp h0))
  have hm : FiniteMultiplicity π (g • π - π) := hπ.prime.finiteMultiplicity_iff_ne_zero.mpr hn
  have hle : multiplicity π (g • π - π) ≤ length G π :=
    Finset.le_sup (f := fun k : G => multiplicity π (k • π - π)) (Finset.mem_univ g)
  exact hm.not_pow_dvd_of_multiplicity_lt (show multiplicity π (g • π - π) < length G π + 2
    by omega) hg

def filtration (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    Filtration G :=
  (lower hπ hr hG).filtration (length G π) (last hπ hr hG)

theorem mem_grp (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    (i : ℕ) (g : G) :
    g ∈ (filtration hπ hr hG).grp i ↔ π ^ (i + 2) ∣ g • π - π := Iff.rfl

end Swan.DVR

