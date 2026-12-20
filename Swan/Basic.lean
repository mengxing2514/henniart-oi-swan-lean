module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Shared definitions for the finite representation argument.
Subgroups are kept inside the given top group wherever possible.
-/

@[expose] public section

noncomputable section
namespace Swan

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Irreducibility on the indicated subgroup, with nonzero dimension supplied separately. -/
def Firm (ρ : Representation ℂ G V) (K : Subgroup G) : Prop :=
  ∀ W : Submodule ℂ V, (∀ g ∈ K, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

def Active (ρ : Representation ℂ G V) (K : Subgroup G) : Prop :=
  ∃ g ∈ K, ∃ v : V, ρ g v ≠ v

def Scalar (T : Module.End ℂ V) : Prop :=
  ∃ a : ℂ, T = a • (1 : Module.End ℂ V)

def Co (ρ : Representation ℂ G V) (K : Subgroup G) (T : Module.End ℂ V) : Prop :=
  ∀ g ∈ K, ρ g * T = T * ρ g

/-- The lower ramification step is central and elementary abelian modulo N. -/
structure Layer (K N : Subgroup G) : Prop where
  nested : N ≤ K
  comm : ∀ (g : G), ∀ k ∈ K, g * k * g⁻¹ * k⁻¹ ∈ N
  sq : ∀ k ∈ K, k * k ∈ N
  normalK : K.Normal
  normalN : N.Normal

structure Split (ρ : Representation ℂ G V) (H : Subgroup G) (T : Module.End ℂ V) : Prop where
  invol : T * T = 1
  inside : Co ρ H T
  outside : ∀ g ∉ H, ρ g * T = -(T * ρ g)

abbrev posSpace (T : Module.End ℂ V) := Module.End.eigenspace T (1 : ℂ)

variable {ρ : Representation ℂ G V} {H : Subgroup G} {T : Module.End ℂ V}

theorem pos_iff {x : V} : x ∈ posSpace T ↔ T x = x := by
  simp [posSpace]

theorem Split.pos_stable (s : Split ρ H T) (g : H) (x : posSpace T) :
    ρ g.val (x : V) ∈ posSpace T := by
  rw [pos_iff, ← mul_apply_eq_comp, ← s.inside g g.property, mul_apply_eq_comp,
      pos_iff.mp x.property]

def positive (s : Split ρ H T) : Representation ℂ H (posSpace T) where
  toFun g := ((ρ g.val).comp (posSpace T).subtype).codRestrict (posSpace T) (s.pos_stable g)
  map_one' := by ext x; change ρ 1 _ = _; rw [map_one]; rfl
  map_mul' g h := by ext x; change ρ (g.val * h.val) _ = _; rw [map_mul]; rfl

@[simp] theorem positive_apply (s : Split ρ H T) (g : H) (x : posSpace T) :
    ((positive s g x) : V) = ρ g.val (x : V) := rfl

abbrev below (H K : Subgroup G) := K.comap H.subtype

/-- Every two elements outside H differ by an element of H. -/
def TwoCosets (H : Subgroup G) : Prop :=
  ∀ g ∉ H, ∀ h ∉ H, g⁻¹ * h ∈ H

def InvForm (ρ : Representation ℂ G V) (K : Subgroup G) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  ∀ g ∈ K, ∀ v w : V, B (ρ g v) (ρ g w) = B v w

def HasSign (ρ : Representation ℂ G V) (K : Subgroup G) (a : ℝ) : Prop :=
  ∃ B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ, B ≠ 0 ∧ InvForm ρ K B ∧ ∀ v w, B w v = (a : ℂ) * B v w

def wt (K : Subgroup G) : ℝ := (Nat.card K : ℝ) / Nat.card G

variable [FiniteDimensional ℂ V] [Finite G]

open scoped Classical in
def avgSq (ρ : Representation ℂ G V) (K : Subgroup G) : ℂ :=
  letI := Fintype.ofFinite K
  (Nat.card K : ℂ)⁻¹ * ∑ g : K, ρ.character (g.val * g.val)

open scoped Classical in
def avgFix (ρ : Representation ℂ G V) (K : Subgroup G) : ℂ :=
  letI := Fintype.ofFinite K
  (Nat.card K : ℂ)⁻¹ * ∑ g : K, ρ.character g.val

def score (ρ : Representation ℂ G V) (K : Subgroup G) : ℝ :=
  (avgSq ρ K - avgFix ρ K).re

end Swan
