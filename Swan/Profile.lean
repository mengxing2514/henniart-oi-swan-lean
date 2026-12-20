module

public import Swan.Initial
public import Swan.Bounds

/-!
# Weighted lengths and conductor differences

Index zero denotes the first wild ramification group G₁.
The subgroup at index len is already trivial.
-/

@[expose] public section

noncomputable section
namespace Swan
open scoped Classical

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Weight of a layer subject to a condition. -/
def part (K : Subgroup G) (p : Prop) : ℝ := if p then wt K else 0

namespace Filtration

def cost (F : Filtration G) (χ : G →* ℂ) : ℝ :=
  ∑ i ∈ Finset.range F.len, part (F.grp i) (∃ g ∈ F.grp i, χ g ≠ 1)

/-- The two unit filtration estimates for a one-dimensional character. -/
structure LineLaw (F : Filtration G) (e : ℝ) : Prop where
  square : ∀ χ : G →* ℂ, min (2 * F.cost (χ * χ)) (F.cost (χ * χ) + e) ≤ F.cost χ
  high : ∀ χ : G →* ℂ, 2 * e < F.cost χ → F.cost (χ * χ) = F.cost χ - e

variable [Finite G] [FiniteDimensional ℂ V]

def delta (F : Filtration G) (ρ : Representation ℂ G V) : ℝ :=
  ∑ i ∈ Finset.range F.len, wt (F.grp i) * score ρ (F.grp i)

def variation (F : Filtration G) (ρ : Representation ℂ G V) : ℝ :=
  ∑ i ∈ Finset.range F.len, wt (F.grp i) * |score ρ (F.grp i)|

def profile (F : Filtration G) (e : ℝ) (ρ : Representation ℂ G V) : BoundData where
  n := Module.finrank ℂ V
  e := e
  m := ∑ i ∈ Finset.range F.len, part (F.grp i) (Live ρ (F.grp i))
  c := ∑ i ∈ Finset.range F.len,
    part (F.grp i) (Live ρ (F.grp i) ∧ score ρ (F.grp i) = 0)
  sign := score ρ (F.grp (F.stop ρ))
  D := F.delta ρ
  A := F.variation ρ

def overlap (F : Filtration G) (ρ : Representation ℂ G V)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {H : Subgroup G} (σ : Representation ℂ H W) : ℝ :=
  ∑ i ∈ Finset.range F.len,
    part (F.grp i) (Live ρ (F.grp i) ∧ score σ (below H (F.grp i)) = 0)

end Filtration
end Swan
