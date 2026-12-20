module

public import Swan.Profile
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Squaring a character on a local unit filtration

The ring argument only needs divisibility by powers of π. The map from a
Galois character to a character of the units, with its two conductors,
is recorded separately in 'Filtration.UnitRealization'.
-/

@[expose] public section

noncomputable section
namespace Swan

variable {R : Type*} [CommRing R] {π : R} {θ : Rˣ →* ℂ} {a b E : ℕ}

/-- A character is trivial on the next unit group. Every positive break
has a witness at its own level. Break zero allows an unramified character. -/
structure HasUnitBreak (π : R) (θ : Rˣ →* ℂ) (a : ℕ) : Prop where
  trivial : ∀ x : Rˣ, π ^ (a + 1) ∣ (x : R) - 1 → θ x = 1
  witness : 0 < a → ∃ x : Rˣ, π ^ a ∣ (x : R) - 1 ∧ θ x ≠ 1

namespace HasUnitBreak

theorem level_le (h : HasUnitBreak π θ a) {x : Rˣ} {j : ℕ}
    (hx : π ^ j ∣ (x : R) - 1) (hne : θ x ≠ 1) : j ≤ a := by
  by_contra! hj
  exact hne (h.trivial x ((pow_dvd_pow π (Nat.succ_le_of_lt hj)).trans hx))

theorem congr (h : HasUnitBreak π θ a) {x y : Rˣ}
    (hd : π ^ (a + 1) ∣ (x : R) - (y : R)) : θ x = θ y := by
  have hu : θ (x * y⁻¹) = 1 := by
    apply h.trivial
    rw [Units.val_mul, show (x : R) * (↑(y⁻¹) : R) - 1 =
      ((x : R) - (y : R)) * (↑(y⁻¹) : R) by rw [sub_mul, Units.mul_inv]]
    exact dvd_mul_of_dvd_left hd _
  calc
    θ x = θ (x * y⁻¹ * y) := by rw [inv_mul_cancel_right]
    _ = θ y := by rw [map_mul, hu, one_mul]

/-- Image containment for squaring at a positive or zero level. -/
theorem square_mem (hdiv : π ^ E ∣ (2 : R)) (x : Rˣ)
    (hx : π ^ b ∣ (x : R) - 1) :
    π ^ min (2 * b) (b + E) ∣ (↑(x * x) : R) - 1 := by
  have hs : π ^ (2 * b) ∣ ((x : R) - 1) ^ 2 := by
    rw [Nat.mul_comm 2 b, pow_mul]
    exact pow_dvd_pow_of_dvd hx 2
  have hd : π ^ (b + E) ∣ ((x : R) - 1) * 2 := by
    rw [pow_add]
    exact mul_dvd_mul hx hdiv
  rw [Units.val_mul, show (x : R) * x - 1 =
      ((x : R) - 1) ^ 2 + ((x : R) - 1) * 2 by ring]
  exact dvd_add ((pow_dvd_pow π (min_le_left _ _)).trans hs)
    ((pow_dvd_pow π (min_le_right _ _)).trans hd)

/-- The lower constraint on the original conductor follows from containment alone. -/
theorem square (h : HasUnitBreak π θ a) (h₂ : HasUnitBreak π (θ * θ) b)
    (hdiv : π ^ E ∣ (2 : R)) : min (2 * b) (b + E) ≤ a := by
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨x, hx, hne⟩ := h₂.witness (Nat.pos_of_ne_zero hb)
  apply h.level_le (square_mem hdiv x hx)
  rw [map_mul]
  exact hne

variable [IsLocalRing R]

/-- Beyond twice the absolute ramification index, a unit at level a lifts
modulo π^(a+1) to the square of a unit at level a-E. -/
theorem square_lift (hn : ¬ IsUnit π)
    (hexact : ∃ u : Rˣ, (2 : R) = π ^ E * (u : R))
    (hhigh : 2 * E < a) (y : Rˣ) (hy : π ^ a ∣ (y : R) - 1) :
    ∃ x : Rˣ, π ^ (a - E) ∣ (x : R) - 1 ∧ π ^ (a + 1) ∣ (↑(x * x) : R) - y := by
  obtain ⟨u, hu⟩ := hexact
  obtain ⟨z, hz⟩ := hy
  let w : R := π ^ (a - E) * ((↑(u⁻¹) : R) * z)
  have hw : π ^ (a - E) ∣ w := ⟨_, rfl⟩
  have hp : π ∣ w := by
    have hp' : π ^ 1 ∣ w := (pow_dvd_pow π (show 1 ≤ a - E by omega)).trans hw
    simpa using hp'
  have hunit : IsUnit (1 + w) := by
    have hnu : -w ∈ nonunits R := fun h => hn (isUnit_of_dvd_unit (dvd_neg.mpr hp) h)
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-w) hnu
  obtain ⟨x, hx⟩ := hunit
  have hlin : (2 : R) * w = (y : R) - 1 := by
    calc
      (2 : R) * w =
          π ^ E * π ^ (a - E) * ((u : R) * (↑(u⁻¹) : R)) * z := by
            rw [hu]
            dsimp only [w]
            ring
      _ = (y : R) - 1 := by
        rw [Units.mul_inv, mul_one, ← pow_add, Nat.add_sub_of_le (by omega : E ≤ a), hz]
  refine ⟨x, ?_, ?_⟩
  · rw [hx, add_sub_cancel_left]
    exact hw
  · have hy' : (y : R) = 1 + 2 * w := by rw [hlin]; ring
    rw [Units.val_mul, hx, hy', show (1 + w) * (1 + w) - (1 + 2 * w) = w ^ 2 by ring]
    apply (pow_dvd_pow π (show a + 1 ≤ (a - E) * 2 by omega)).trans
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hw 2

theorem high (h : HasUnitBreak π θ a) (h₂ : HasUnitBreak π (θ * θ) b)
    (hn : ¬ IsUnit π) (hexact : ∃ u : Rˣ, (2 : R) = π ^ E * (u : R))
    (hhigh : 2 * E < a) : b = a - E := by
  have hd : π ^ E ∣ (2 : R) := by
    obtain ⟨u, hu⟩ := hexact
    exact ⟨u, hu⟩
  have hs := h.square h₂ hd
  apply le_antisymm
  · omega
  obtain ⟨y, hy, hne⟩ := h.witness (by omega)
  obtain ⟨x, hx, hlift⟩ := square_lift hn hexact hhigh y hy
  apply h₂.level_le hx
  rw [MonoidHom.mul_apply, ← map_mul, h.congr hlift]
  exact hne

end HasUnitBreak

namespace Filtration

variable {G : Type*} [Group G]

theorem cost_le (F : Filtration G) [Finite G] (χ : G →* ℂ) :
    F.cost χ ≤ (F.len : ℝ) := by
  unfold cost
  calc
    _ ≤ ∑ _i ∈ Finset.range F.len, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold part
      split
      · exact wt_le_one _
      · exact zero_le_one
    _ = _ := by simp

/-- The arithmetic input identifies the breaks of the two characters by
local reciprocity. No estimate on their relative sizes is required. -/
def UnitRealization (F : Filtration G) (π : R) : Prop :=
  ∀ χ : G →* ℂ, ∃ (θ : Rˣ →* ℂ) (a b : ℕ),
    HasUnitBreak π θ a ∧ HasUnitBreak π (θ * θ) b ∧
    F.cost χ = (a : ℝ) ∧ F.cost (χ * χ) = (b : ℝ)

/-- A common local ring for this filtration. In equal characteristic one
can use any finite index bound large enough to cover the filtration. -/
def UnitInput (F : Filtration G) (e : ℝ) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (p : S) (d : ℕ),
    e = (d : ℝ) ∧ ¬ IsUnit p ∧ p ^ d ∣ (2 : S) ∧
    ((∃ u : Sˣ, (2 : S) = p ^ d * (u : S)) ∨ F.len ≤ 2 * d) ∧
    F.UnitRealization p

variable {F : Filtration G} {e : ℝ}

theorem UnitInput.of_charTwo {S : Type} [CommRing S] [IsLocalRing S] {p : S}
    (hn : ¬ IsUnit p) (htwo : (2 : S) = 0) (hlen : F.len ≤ 2 * E)
    (h : F.UnitRealization p) : F.UnitInput (E : ℝ) := by
  refine ⟨S, inferInstance, inferInstance, p, E, rfl, hn, ?_, Or.inr hlen, h⟩
  rw [htwo]
  exact dvd_zero _

theorem UnitInput.of_mixed {S : Type} [CommRing S] [IsLocalRing S] {p : S}
    (hn : ¬ IsUnit p) (hexact : ∃ u : Sˣ, (2 : S) = p ^ E * (u : S))
    (h : F.UnitRealization p) : F.UnitInput (E : ℝ) := by
  refine ⟨S, inferInstance, inferInstance, p, E, rfl, hn, ?_, Or.inl hexact, h⟩
  obtain ⟨u, hu⟩ := hexact
  exact ⟨u, hu⟩

theorem UnitInput.lineLaw [Finite G] (h : F.UnitInput e) : F.LineLaw e := by
  obtain ⟨S, ringS, localS, p, d, rfl, hn, hdiv, hcase, hreal⟩ := h
  constructor
  · intro χ
    obtain ⟨θ, a, b, hθ, h₂, ha, hb⟩ := hreal χ
    rw [ha, hb]
    exact_mod_cast hθ.square h₂ hdiv
  · intro χ
    obtain ⟨θ, a, b, hθ, h₂, ha, hb⟩ := hreal χ
    rw [ha, hb]
    intro hhigh
    have hg : 2 * d < a := by exact_mod_cast hhigh
    rcases hcase with hexact | hlen
    · rw [hθ.high h₂ hn hexact hg, Nat.cast_sub (show d ≤ a by omega)]
    · have hcost := F.cost_le χ
      rw [ha] at hcost
      have : a ≤ F.len := by exact_mod_cast hcost
      omega

end Filtration
end Swan
