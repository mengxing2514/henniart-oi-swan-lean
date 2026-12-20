module

public import Swan.TowerGlue
public import Swan.TopHilbert
public import Swan.NormFraction
public import Swan.QuadDepth

/-!
# A quadratic step on the fraction field

The two unit estimates are transported along the embedding into the fraction
field. A fixed unit missing from the norm image still has no norm preimage
among nonzero fractions, since such a preimage would have valuation zero.
-/

@[expose] public section

noncomputable section
namespace Swan.Tower.TopStep

open Swan.DVR Swan.Fractions Swan.NormSquare IsLocalRing

variable {G R : Type*} [Group G] [Finite G] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [MulSemiringAction G R] [FaithfulSMul G R]
    [CharP (ResidueField R) 2] [Finite (ResidueField R)]
    [HenselianRing R (maximalIdeal R)] {τ : G} {π d : R} {s : ℕ}

/-- A quadratic displacement parameter supplies all the estimates at the final stage. -/
theorem of_quadParameter (q : QuadParameter π τ s d) (hπ : Irreducible π)
    (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    TopStep (action R (MulSemiringAction.toRingAut G R τ))
      (fun l => (NormIndex.units π l).map (embed R)) s := by
  obtain ⟨hinv, hquad⟩ := TopHilbert.involution R τ q.invol (q.ne_one hπ)
  have htwo := NormFraction.two q hπ hr hG (NormIndex.two q hπ hr hG)
  have hf (y : Rˣ) :
      action R (MulSemiringAction.toRingAut G R τ) (embed R y) = embed R y ↔
        y ∈ NormIndex.fixedUnits τ := by
    simpa only [mem_fixed_zero] using NormFraction.embed_mem_fixed_iff τ y
  have hm (x : Rˣ) : embed R x * action R (MulSemiringAction.toRingAut G R τ) (embed R x) =
      embed R (NormIndex.norm τ x) := by
    simpa only [M_apply, pow_zero, pow_one] using NormFraction.M_embed τ x
  refine ⟨hinv, htwo, hquad, ?_, ?_, ?_⟩
  · rintro l hl _ ⟨x, hx, rfl⟩
    have hd : NormIndex.norm τ x ∈ NormIndex.baseUnits τ π ((l + s + 1) / 2) :=
      NormIndex.down q hπ hr hG hl ⟨x, hx, rfl⟩
    exact ⟨NormIndex.norm τ x, hd.2, (hm x).symm⟩
  · rintro r hs _ ⟨y, hy, rfl⟩ hfix
    have hy' : y ∈ NormIndex.baseUnits τ π r := ⟨(hf y).mp hfix, hy⟩
    obtain ⟨x, hx, he⟩ := NormIndex.high q hπ hr hs hy'
    exact ⟨embed R x, ⟨x, hx, rfl⟩, (hm x).trans (congrArg (embed R) he)⟩
  · obtain ⟨y, hy, hn⟩ := NormIndex.bad q hπ hr hG
    exact ⟨embed R y, ⟨y, hy.2, rfl⟩, (hf y).mpr hy.1,
      mt (NormFraction.mem_iff hπ q.invol y).mp hn⟩

/-- Specify the lower break directly by the exact depth of the uniformizer displacement. -/
theorem of_displacement (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (hτ : τ * τ = 1) (hd : π ^ (s + 1) ∣ τ • π - π)
    (hn : ¬ π ^ (s + 2) ∣ τ • π - π) :
    TopStep (action R (MulSemiringAction.toRingAut G R τ))
      (fun l => (NormIndex.units π l).map (embed R)) s := by
  obtain ⟨d, q⟩ := exists_quadParameter hτ hd hn
  exact of_quadParameter q hπ hr hG

/-- The break is the number of wild ramification layers containing the involution. -/
theorem of_wildDepth (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hG : IsPGroup 2 G) (hτ : τ * τ = 1) (hne : τ ≠ 1) :
    TopStep (action R (MulSemiringAction.toRingAut G R τ))
      (fun l => (NormIndex.units π l).map (embed R)) ((filtration hπ hr hG).wildDepth τ) := by
  apply of_displacement hπ hr hG hτ
  · rw [wildDepth_add_one hπ hr hG hne]
    exact pow_multiplicity_dvd _ _
  · have hf : FiniteMultiplicity π (τ • π - π) :=
      hπ.prime.finiteMultiplicity_iff_ne_zero.mpr
        (sub_ne_zero.mpr (mt (fixes_iff_one hπ hr hG τ).mp hne))
    apply hf.not_pow_dvd_of_multiplicity_lt
    rw [← wildDepth_add_one hπ hr hG hne]
    exact Nat.lt_succ_self _

end Swan.Tower.TopStep
