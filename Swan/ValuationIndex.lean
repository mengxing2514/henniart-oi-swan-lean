module

public import Swan.KernelPair
public import Swan.QuadDepth

/-!
# Valuations of invariants under a wild group

Passing to the fixed ring of a central involution divides both the group
order and the valuation of a fixed element by two. Induction therefore gives
divisibility by the whole group order, in particular for the element 2.
-/

@[expose] public section

namespace Swan.DVR

open IsLocalRing

universe u v

variable {R : Type v} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}

/-- Separate the unit from the exact power of a chosen uniformizer. -/
theorem eq_pow_multiplicity_mul_unit (hπ : Irreducible π) {x : R} (hx : x ≠ 0) :
    ∃ u : Rˣ, x = π ^ multiplicity π x * (u : R) := by
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hπ
  rw [multiplicity_eq_of_associated_right hn, multiplicity_pow_self_of_prime hπ.prime]
  obtain ⟨u, hu⟩ := hn.symm
  exact ⟨u, hu.symm⟩

theorem two_eq_pow_multiplicity_mul_unit (hπ : Irreducible π) (h2 : (2 : R) ≠ 0) :
    ∃ u : Rˣ, (2 : R) = π ^ multiplicity π (2 : R) * (u : R) :=
  eq_pow_multiplicity_mul_unit hπ h2

variable {G : Type u} [Group G] [Finite G] [MulSemiringAction G R]
  [CharP (ResidueField R) 2] [Finite (ResidueField R)] [FaithfulSMul G R]

/-- The order of the group divides the valuation of every invariant.
For x = 0 the natural number multiplicity is zero by convention. -/
theorem card_dvd_multiplicity_of_fixed (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) {x : R} (hx : ∀ g : G, g • x = x) :
    Nat.card G ∣ multiplicity π x := by
  generalize hn : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing R G with
  | ind n ih =>
    rcases subsingleton_or_nontrivial G with h | h
    · rw [← hn, Nat.card_eq_one_iff_unique.mpr ⟨h, ⟨(1 : G)⟩⟩]
      exact one_dvd _
    obtain ⟨τ, hne, hτ, hz, _⟩ := central_pair hG ⊤ top_ne_bot
    let := zpowers_normal hz
    let := quotient_faithful (R := R) hτ
    have hcard := quotient_card hτ hne
    have hlt : Nat.card (G ⧸ Subgroup.zpowers τ) < n := by
      have hpos : 0 < Nat.card G := Nat.card_pos
      omega
    let y : fixedRing τ R := ⟨x, hx τ⟩
    have hy (q : G ⧸ Subgroup.zpowers τ) : q • y = y := by
      refine QuotientGroup.induction_on q ?_
      exact fun g => Subtype.ext (hx g)
    have hd := ih _ hlt (fixedNorm_irreducible hπ hr hG hne hτ)
      (quotient_trivialResidue τ hr) (quotient_pgroup τ hG) hy rfl
    change n ∣ multiplicity π (y : R)
    rw [← hn, ← hcard, mul_comm _ 2, fixedNorm_multiplicity hπ hr hG hτ hne y]
    exact mul_dvd_mul (dvd_refl 2) hd

theorem card_dvd_multiplicity_two (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) : Nat.card G ∣ multiplicity π (2 : R) :=
  card_dvd_multiplicity_of_fixed hπ hr hG fun g => by
    rw [one_add_one_eq_two.symm, smul_add, smul_one]

end Swan.DVR
