module

public import Swan.Conductor
public import Swan.Descent
public import Swan.Intermediate
public import Swan.Lower

/-!
# Swan exponents of the two tensor square summands

The local class field input says that the cost of each linear character
is the last unit level on which the corresponding character is nontrivial.
Only this input, together with the absolute ramification index, is needed
over the intermediate fields. The estimates relating those levels, the
representation theory and all sums are proved in this project.
-/

@[expose] public section

noncomputable section
namespace Swan
namespace Filtration

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {P : Subgroup G} {e : ℝ}

theorem swan_bounds (F : Filtration G) (h : F.Intermediate e) (ρ : Representation ℂ G V) :
    swan F.grp F.len (symSq ρ) - swan F.grp F.len (altSq ρ) ≤ swan F.grp F.len ρ ∧
    swan F.grp F.len ρ - swan F.grp F.len (symSq ρ) + swan F.grp F.len (altSq ρ) ≤
      2 * e * Module.finrank ℂ V := by
  obtain ⟨hl, hm, hu⟩ := F.conductor_bounds h.nonneg h.laws ρ
  rw [F.delta_eq_swan ρ] at hl hm
  exact ⟨by linarith only [hl], hm.trans hu⟩

/-- The lower bound for a finite representation of the full inertia group.
The arithmetic hypothesis is entirely on the wild inertia subgroup. -/
theorem henniart_oi (F : Filtration P) (h : F.Intermediate e)
    (ρ : Representation ℂ G V) :
    F.inertiaSwan (symSq ρ) - F.inertiaSwan (altSq ρ) ≤ F.inertiaSwan ρ :=
  (F.symSq_sub_altSq_le_iff ρ).mpr
    (F.conductor_bounds h.nonneg h.laws (ρ.comp P.subtype)).1

theorem strict_if_wild_nonsymplectic (F : Filtration P) (h : F.Intermediate e) (he : 0 < e)
    (ρ : Representation ℂ G V) (hl : Live (ρ.comp P.subtype) ⊤)
    (hs : ¬ HasSign (ρ.comp P.subtype) ⊤ (-1)) :
    F.inertiaSwan (symSq ρ) - F.inertiaSwan (altSq ρ) < F.inertiaSwan ρ :=
  (F.symSq_sub_altSq_lt_iff ρ).mpr (F.conductor_strict he h.laws _ hl hs)

/-- The two-sided estimate over an arbitrary inertia group. -/
theorem inertia_sandwich (F : Filtration P) (h : F.Intermediate (e * P.index))
    (ρ : Representation ℂ G V) :
    F.inertiaSwan (symSq ρ) - F.inertiaSwan (altSq ρ) ≤ F.inertiaSwan ρ ∧
    F.inertiaSwan ρ - F.inertiaSwan (symSq ρ) + F.inertiaSwan (altSq ρ) ≤
      2 * e * Module.finrank ℂ V := by
  have hp : (Nat.card P : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have eq : e * (Nat.card G : ℝ) / Nat.card P = e * P.index := by
    rw [← P.index_mul_card, Nat.cast_mul, ← mul_assoc, mul_div_cancel_right₀ _ hp]
  apply F.inertia_swan_bounds ρ
  rw [eq]
  exact F.conductor_bounds h.nonneg h.laws (ρ.comp P.subtype)

/-- Local reciprocity input for residue characteristic two in mixed characteristic.
The product d * [G:H] is the absolute ramification index of the fixed field of H. -/
def Mixed (F : Filtration G) (d : ℕ) : Prop :=
  ∀ H : Subgroup G, ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (π : R),
    ¬ IsUnit π ∧ (∃ u : Rˣ, (2 : R) = π ^ (d * H.index) * (u : R)) ∧
    (F.sub H).UnitRealization π

/-- In equal characteristic two no absolute ramification index is needed. -/
def EqualTwo (F : Filtration G) : Prop :=
  ∀ H : Subgroup G, ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (π : R),
    ¬ IsUnit π ∧ (2 : R) = 0 ∧ (F.sub H).UnitRealization π

omit [Finite G] in
theorem Mixed.intermediate {F : Filtration G} {d : ℕ} (h : F.Mixed d) :
    F.Intermediate d := by
  intro H
  obtain ⟨R, _, _, π, hn, he, hr⟩ := h H
  rw [← Nat.cast_mul]
  exact UnitInput.of_mixed hn he hr

theorem EqualTwo.intermediate {F : Filtration G} (h : F.EqualTwo) :
    F.Intermediate ((F.len + 1 : ℕ) : ℝ) := by
  intro H
  obtain ⟨R, _, _, π, hn, he, hr⟩ := h H
  rw [← Nat.cast_mul]
  refine UnitInput.of_charTwo hn he ?_ hr
  have hn' := Nat.le_mul_of_pos_right (F.len + 1) H.index_pos
  rw [sub_len]
  omega

/-- No mixed-characteristic bound is used as a premise in equal characteristic. -/
theorem equal_two (F : Filtration P) (h : F.EqualTwo) (ρ : Representation ℂ G V) :
    F.inertiaSwan (symSq ρ) - F.inertiaSwan (altSq ρ) ≤ F.inertiaSwan ρ :=
  F.henniart_oi h.intermediate ρ

theorem mixed_characteristic (F : Filtration P) (d : ℕ) (h : F.Mixed (d * P.index))
    (ρ : Representation ℂ G V) :
    F.inertiaSwan (symSq ρ) - F.inertiaSwan (altSq ρ) ≤ F.inertiaSwan ρ ∧
    F.inertiaSwan ρ - F.inertiaSwan (symSq ρ) + F.inertiaSwan (altSq ρ) ≤
      2 * (d : ℝ) * Module.finrank ℂ V := by
  apply F.inertia_sandwich _ ρ
  rw [← Nat.cast_mul]
  exact h.intermediate

end Filtration

namespace Lower
variable {G V R : Type*} [Group G] [Finite G] [CommRing R] [MulSemiringAction G R]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The filtration used in the conductor is defined by divisibility of gπ - π. -/
theorem swan_bounds (D : Lower G R) (len : ℕ) (hend : D.grp len = ⊥) {e : ℝ}
    (h : (D.filtration len hend).Intermediate e) (ρ : Representation ℂ G V) :
    swan D.grp len (symSq ρ) - swan D.grp len (altSq ρ) ≤ swan D.grp len ρ ∧
    swan D.grp len ρ - swan D.grp len (symSq ρ) + swan D.grp len (altSq ρ) ≤
      2 * e * Module.finrank ℂ V :=
  (D.filtration len hend).swan_bounds h ρ

end Lower
end Swan
