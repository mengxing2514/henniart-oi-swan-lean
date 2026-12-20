module

public import Swan.LocalField

/-!
# The normalization of the mixed characteristic bound

For a finite Galois extension E/F, the fixed subring of the integers of E
is canonically the ring of integers of F. The bound is thus expressed
with the valuation of two in the base field, even in the presence of
an unramified part.
-/

@[expose] public section

noncomputable section
namespace Swan.LocalField

open ValuativeRel IsLocalRing Topology
open scoped Topology

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ContinuousSMul F E]

/-- The base field has the subspace topology inside the extension. -/
theorem isInducing_algebraMap : IsInducing (algebraMap F E) := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  let := isUniformAddGroup_of_addCommGroup (G := F)
  let : (Valued.v (R := F)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := F).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  open scoped Valued in
    exact (LinearMap.isClosedEmbedding_of_injective (f := Algebra.linearMap F E)
      (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)).isInducing

theorem algebraMap_lt_one_iff (x : F) :
    valuation E (algebraMap F E x) < 1 ↔ valuation F x < 1 := by
  refine ⟨?_, map_lt_one (algebraMap F E) (continuous_algebraMap _ _)⟩
  intro hx
  have h0 : {y : F | valuation F y < 1} ∈ 𝓝 (0 : F) :=
    (IsValuativeTopology.mem_nhds_zero_iff _).mpr ⟨1, Set.Subset.rfl⟩
  rw [(isInducing_algebraMap (F := F) (E := E)).nhds_eq_comap, map_zero,
    Filter.mem_comap] at h0
  obtain ⟨s, hs, hs'⟩ := h0
  obtain ⟨γ, hγ⟩ := (IsValuativeTopology.mem_nhds_zero_iff s).mp hs
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hx γ
  have hlt : valuation F (x ^ n) < 1 :=
    hs' (hγ (show valuation E (algebraMap F E (x ^ n)) < γ by rwa [map_pow, map_pow]))
  rw [map_pow] at hlt
  exact lt_of_not_ge fun h => hlt.not_ge (one_le_pow₀ h)

/-- The valuation ring of E cuts out the valuation ring of F. -/
theorem algebraMap_mem_integer_iff (x : F) :
    algebraMap F E x ∈ 𝒪[E] ↔ x ∈ 𝒪[F] := by
  by_cases hx : x = 0
  · simp [hx]
  have hF : 0 < valuation F x := pos_iff_ne_zero.mpr (mt (map_eq_zero _).mp hx)
  have hE : 0 < valuation E (algebraMap F E x) :=
    pos_iff_ne_zero.mpr (mt (map_eq_zero _).mp (mt (map_eq_zero _).mp hx))
  rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff, ← not_lt, ← not_lt,
    ← inv_lt_one₀ hE, ← inv_lt_one₀ hF, ← map_inv₀, ← map_inv₀, ← map_inv₀,
    algebraMap_lt_one_iff]

variable [FiniteDimensional F E]

/-- The natural inclusion of base integers in the invariant ring. -/
def toInvariants : 𝒪[F] →+* FixedPoints.subring 𝒪[E] Gal(E/F) :=
  let f := ((algebraMap F E).comp 𝒪[F].subtype).codRestrict 𝒪[E]
    (fun x => (algebraMap_mem_integer_iff _).mpr x.property)
  f.codRestrict (FixedPoints.subring 𝒪[E] Gal(E/F))
    (fun x g => Subtype.ext (g.commutes (x : F)))

@[simp] theorem toInvariants_apply (x : 𝒪[F]) :
    (((toInvariants (E := E) x : FixedPoints.subring 𝒪[E] Gal(E/F)) : 𝒪[E]) : E) =
      algebraMap F E x := rfl

variable [IsGalois F E]

theorem toInvariants_bijective :
    Function.Bijective (toInvariants (F := F) (E := E)) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact (algebraMap F E).injective (congrArg (fun a : FixedPoints.subring 𝒪[E] Gal(E/F) =>
      ((a : 𝒪[E]) : E)) h)
  · intro y
    have hy : ∀ g : Gal(E/F), g ((y : 𝒪[E]) : E) = (y : 𝒪[E]) :=
      fun g => congrArg Subtype.val (y.property g)
    obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hy
    have hm : x ∈ 𝒪[F] := (algebraMap_mem_integer_iff (E := E) x).mp (hx ▸ y.val.property)
    exact ⟨⟨x, hm⟩, Subtype.ext (Subtype.ext hx)⟩

/-- The isomorphism is induced by the given field embedding. -/
def integersEquivInvariants : 𝒪[F] ≃+* FixedPoints.subring 𝒪[E] Gal(E/F) :=
  RingEquiv.ofBijective _ toInvariants_bijective

@[simp] theorem integersEquivInvariants_apply (x : 𝒪[F]) :
    (((integersEquivInvariants (E := E) x : FixedPoints.subring 𝒪[E] Gal(E/F)) : 𝒪[E]) : E) =
      algebraMap F E x := rfl

variable [CharP 𝓀[F] 2] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The normalized valuation of two in F controls the two-sided estimate. -/
theorem mixed_bound (h2 : (2 : F) ≠ 0) (ρ : Representation ℂ Gal(E/F) V)
    {p : 𝒪[F]} (hp : Irreducible p) :
    0 ≤ exponent ρ - exponent (symSq ρ) + exponent (altSq ρ) ∧
    exponent ρ - exponent (symSq ρ) + exponent (altSq ρ) ≤
      2 * (multiplicity p (2 : 𝒪[F]) : ℝ) * fixedCodim ρ (DVR.idealRam Gal(E/F) 𝒪[E] 1) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  let := isUniformAddGroup_of_addCommGroup (G := E)
  let := residueChar_two F E
  have h2E : (2 : 𝒪[E]) ≠ 0 := by
    have h : algebraMap F E 2 ≠ 0 := mt (map_eq_zero _).mp h2
    rw [map_ofNat] at h
    intro hz
    exact h (by simpa only [map_ofNat, map_zero] using congrArg 𝒪[E].subtype hz)
  let e := integersEquivInvariants (F := F) (E := E)
  have h := Swan.mixed_bound 𝒪[E] h2E ρ (hp.map e)
  rw [← map_ofNat e 2, multiplicity_map_eq] at h
  exact h

end Swan.LocalField
