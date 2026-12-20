module

public import Swan.Filtration
public import Mathlib.Tactic.Ring

/-!
Lower groups for a totally wildly ramified action in residue characteristic two.
The index `i` here is the usual lower index `i + 1`. Ring elements may be reduced
to a fixed residue representative, or to a square when residue Frobenius is onto.
No cancellation by the chosen element of the ring is used.
-/

@[expose] public section

namespace Swan

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]

structure Lower (G R : Type*) [Group G] [CommRing R] [MulSemiringAction G R] where
  π : R
  two : π ∣ (2 : R)
  wild : ∀ g : G, π ^ 2 ∣ g • π - π
  residue : ∀ (g : G) (x : R), π ∣ g • x - x
  reps : ∀ x : R, ∃ a : R, π ∣ x - a ∧ ((∀ g : G, g • a = a) ∨ ∃ y : R, a = y * y)

namespace Lower

/-- Base ring representatives suffice, without a separate hypothesis on residue action. -/
def ofFixed (π : R) (two : π ∣ (2 : R)) (wild : ∀ g : G, π ^ 2 ∣ g • π - π)
    (rep : ∀ x : R, ∃ a : R, π ∣ x - a ∧ ∀ g : G, g • a = a) : Lower G R where
  π := π
  two := two
  wild := wild
  residue g x := by
    obtain ⟨a, ⟨z, hz⟩, ha⟩ := rep x
    have hg : π ∣ g • π := by
      have h : π ∣ g • π - π := (dvd_pow_self π (by decide : 2 ≠ 0)).trans (wild g)
      simpa only [sub_add_cancel] using dvd_add h (dvd_refl π)
    rw [sub_eq_iff_eq_add'.mp hz, smul_add, ha, add_sub_add_left_eq_sub, smul_mul']
    exact dvd_sub (dvd_mul_of_dvd_left hg _) (dvd_mul_right _ _)
  reps x := by
    obtain ⟨a, ha, hg⟩ := rep x
    exact ⟨a, ha, Or.inl hg⟩

/-- Alternatively it is enough that the residue action is trivial and Frobenius is onto. -/
def ofSquares (π : R) (two : π ∣ (2 : R)) (wild : ∀ g : G, π ^ 2 ∣ g • π - π)
    (residue : ∀ (g : G) (x : R), π ∣ g • x - x)
    (sq : ∀ x : R, ∃ y : R, π ∣ x - y ^ 2) : Lower G R where
  π := π
  two := two
  wild := wild
  residue := residue
  reps x := by
    obtain ⟨y, hy⟩ := sq x
    exact ⟨y ^ 2, hy, Or.inr ⟨y, pow_two _⟩⟩

variable (D : Lower G R)

/-- Testing the uniformizer gives the same congruence for every ring element. -/
theorem test (g : G) (n : ℕ) (hp : D.π ^ (n + 1) ∣ g • D.π - D.π) (x : R) :
    D.π ^ (n + 1) ∣ g • x - x := by
  induction n generalizing x with
  | zero => simpa using D.residue g x
  | succ n ih =>
    have prev := ih ((pow_dvd_pow D.π (Nat.le_succ _)).trans hp)
    obtain ⟨a, ⟨z, hz⟩, ha⟩ := D.reps x
    have hrep : D.π ^ (n + 1 + 1) ∣ g • a - a := by
      rcases ha with hfix | ⟨y, rfl⟩
      · rw [hfix, sub_self]
        exact dvd_zero _
      · have hsum : D.π ∣ g • y + y := by
          rw [show g • y + y = g • y - y + 2 * y by ring]
          exact dvd_add (D.residue g y) (dvd_mul_of_dvd_left D.two _)
        rw [smul_mul', mul_self_sub_mul_self, pow_succ']
        exact mul_dvd_mul hsum (prev y)
    rw [sub_eq_iff_eq_add'.mp hz, smul_add, smul_mul', add_sub_add_comm]
    refine dvd_add hrep ?_
    rw [show (g • D.π) * (g • z) - D.π * z =
      (g • D.π - D.π) * (g • z) + D.π * (g • z - z) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hp _) ?_
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) (prev z)

theorem pi_dvd_smul (g : G) : D.π ∣ g • D.π := by
  simpa only [sub_add_cancel] using dvd_add (D.residue g D.π) (dvd_refl D.π)

/-- An element at depth n gains n powers of the uniformizer on every principal power. -/
theorem shift {g : G} {n a : ℕ} (hp : D.π ^ (n + 1) ∣ g • D.π - D.π)
    {x : R} (hx : D.π ^ a ∣ x) : D.π ^ (n + a) ∣ g • x - x := by
  induction a generalizing x with
  | zero => exact (pow_dvd_pow D.π (Nat.le_succ n)).trans (D.test g n hp x)
  | succ a ih =>
    obtain ⟨z, hz⟩ := hx
    rw [pow_succ', mul_assoc] at hz
    have h1 := mul_dvd_mul (D.pi_dvd_smul g) (ih (dvd_mul_right (D.π ^ a) z))
    have h2 := mul_dvd_mul hp (dvd_mul_right (D.π ^ a) z)
    rw [← pow_succ'] at h1
    rw [← pow_add, show n + 1 + a = n + a + 1 by omega] at h2
    rw [hz, smul_mul', show (g • D.π) * (g • (D.π ^ a * z)) - D.π * (D.π ^ a * z) =
      (g • D.π) * (g • (D.π ^ a * z) - D.π ^ a * z) +
      (g • D.π - D.π) * (D.π ^ a * z) by ring]
    exact dvd_add h1 h2

theorem preserves (g : G) {a : ℕ} {x : R} (hx : D.π ^ a ∣ x) : D.π ^ a ∣ g • x := by
  have h := (pow_dvd_pow D.π (Nat.le_add_left a 1)).trans (D.shift (n := 1) (D.wild g) hx)
  simpa only [sub_add_cancel] using dvd_add h hx

def grp (i : ℕ) : Subgroup G where
  carrier := {g | D.π ^ (i + 2) ∣ g • D.π - D.π}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change D.π ^ (i + 2) ∣ g • D.π - D.π at hg
    change D.π ^ (i + 2) ∣ h • D.π - D.π at hh
    change D.π ^ (i + 2) ∣ (g * h) • D.π - D.π
    have h' := D.preserves g hh
    rw [smul_sub] at h'
    rw [mul_smul]
    simpa only [sub_add_sub_cancel] using dvd_add h' hg
  inv_mem' {g} hg := by
    change D.π ^ (i + 2) ∣ g • D.π - D.π at hg
    change D.π ^ (i + 2) ∣ g⁻¹ • D.π - D.π
    have h' := D.preserves g⁻¹ hg
    rw [smul_sub, inv_smul_smul] at h'
    simpa only [neg_sub] using dvd_neg.mpr h'

theorem mem_grp {g : G} {i : ℕ} : g ∈ D.grp i ↔ D.π ^ (i + 2) ∣ g • D.π - D.π := Iff.rfl

theorem mem_grp_iff_all {g : G} {i : ℕ} :
    g ∈ D.grp i ↔ ∀ x : R, D.π ^ (i + 2) ∣ g • x - x :=
  ⟨fun h => D.test g (i + 1) h, fun h => h D.π⟩

theorem first : D.grp 0 = ⊤ := eq_top_iff.mpr fun g _ => D.wild g

theorem anti : Antitone D.grp := by
  intro i j hij g hg
  exact (pow_dvd_pow D.π (Nat.add_le_add_right hij 2)).trans hg

theorem normal (i : ℕ) : (D.grp i).Normal where
  conj_mem k hk g := by
    have h := D.preserves g (D.mem_grp_iff_all.mp hk (g⁻¹ • D.π))
    rw [smul_sub, smul_inv_smul] at h
    rw [D.mem_grp, mul_smul, mul_smul]
    exact h

/-- Commutators add the two lower indices. -/
theorem commute_mod {i j : ℕ} {g h : G} (hg : g ∈ D.grp i) (hh : h ∈ D.grp j)
    (x : R) : D.π ^ (i + j + 3) ∣ (g * h) • x - (h * g) • x := by
  have h1 := D.shift (g := g) (n := i + 1) hg (D.mem_grp_iff_all.mp hh x)
  have h2 := D.shift (g := h) (n := j + 1) hh (D.mem_grp_iff_all.mp hg x)
  rw [show i + 1 + (j + 2) = i + j + 3 by omega] at h1
  rw [show j + 1 + (i + 2) = i + j + 3 by omega] at h2
  rw [mul_smul, mul_smul, show g • h • x - h • g • x =
    (g • (h • x - x) - (h • x - x)) - (h • (g • x - x) - (g • x - x)) by
      rw [smul_sub, smul_sub]
      ring]
  exact dvd_sub h1 h2

theorem comm_mem {i j : ℕ} {g h : G} (hg : g ∈ D.grp i) (hh : h ∈ D.grp j) :
    g * h * g⁻¹ * h⁻¹ ∈ D.grp (i + j + 1) := by
  have hcomm := D.commute_mod hg hh ((h * g)⁻¹ • D.π)
  rw [smul_inv_smul] at hcomm
  rw [D.mem_grp, show g * h * g⁻¹ * h⁻¹ = (g * h) * (h * g)⁻¹ by
    rw [mul_inv_rev, mul_assoc], mul_smul]
  exact hcomm

/-- Squaring gains any a up to the smaller of the depth and the valuation of 2. -/
theorem square_mem_of_dvd {i a : ℕ} {g : G} (hg : g ∈ D.grp i)
    (h2 : D.π ^ a ∣ (2 : R)) (ha : a ≤ i + 1) : g * g ∈ D.grp (i + a) := by
  have h := D.mem_grp.mp hg
  have h1 := D.shift (g := g) (n := i + 1) h h
  have h1' := (pow_dvd_pow D.π (show i + a + 2 ≤ i + 1 + (i + 2) by omega)).trans h1
  have h2' := mul_dvd_mul h2 h
  rw [← pow_add, show a + (i + 2) = i + a + 2 by omega] at h2'
  rw [D.mem_grp, mul_smul, show g • g • D.π - D.π =
    (g • (g • D.π - D.π) - (g • D.π - D.π)) + 2 * (g • D.π - D.π) by
      rw [smul_sub]
      ring]
  exact dvd_add h1' h2'

theorem layer (i : ℕ) : Layer (D.grp i) (D.grp (i + 1)) where
  nested := D.anti (Nat.le_succ i)
  comm g k hk := by
    have hg : g ∈ D.grp 0 := D.wild g
    simpa only [Nat.zero_add] using D.comm_mem hg hk
  sq k hk := D.square_mem_of_dvd hk (by simpa using D.two) (Nat.succ_pos i)
  normalK := D.normal i
  normalN := D.normal (i + 1)

/-- Any verified last trivial subgroup gives a finite filtration. -/
def filtration (len : ℕ) (hend : D.grp len = ⊥) : Filtration G where
  len := len
  grp := D.grp
  first := D.first
  last _ hi := eq_bot_iff.mpr ((D.anti hi).trans hend.le)
  layer := D.layer

@[simp] theorem filtration_grp {len : ℕ} (hend : D.grp len = ⊥) (i : ℕ) :
    (D.filtration len hend).grp i = D.grp i := rfl

theorem exists_cutoff [Finite G] (hsep : ∀ g : G, (∀ i, g ∈ D.grp i) → g = 1) :
    ∃ len, D.grp len = ⊥ := by
  classical
  let := Fintype.ofFinite G
  have hex (g : G) : ∃ i, g ∈ D.grp i → g = 1 := by
    by_cases h : g = 1
    · exact ⟨0, fun _ => h⟩
    have hn : ¬ ∀ i, g ∈ D.grp i := fun hall => h (hsep g hall)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact ⟨i, fun hg => (hi hg).elim⟩
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice hex
  refine ⟨Finset.univ.sup c, eq_bot_iff.mpr ?_⟩
  intro g hg
  exact Subgroup.mem_bot.mpr (hc g (D.anti (Finset.le_sup (f := c) (Finset.mem_univ g)) hg))

/-- Separation of the powers and faithfulness provide a cutoff for a finite group. -/
theorem exists_filtration [Finite G] [FaithfulSMul G R]
    (sep : ∀ x : R, (∀ n : ℕ, D.π ^ n ∣ x) → x = 0) :
    ∃ F : Filtration G, ∀ i, F.grp i = D.grp i := by
  have hsep (g : G) (hg : ∀ i, g ∈ D.grp i) : g = 1 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := R)
    intro x
    rw [one_smul]
    apply sub_eq_zero.mp
    apply sep
    intro n
    exact (pow_dvd_pow D.π (Nat.le_add_right n 2)).trans (D.mem_grp_iff_all.mp (hg n) x)
  obtain ⟨len, hend⟩ := D.exists_cutoff hsep
  exact ⟨D.filtration len hend, fun _ => rfl⟩

end Lower
end Swan

