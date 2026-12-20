module

public import Swan.Quadratic

/-!
# The index of a quadratic norm on units

A lift on every layer below the break reduces all cosets to that layer.
Injectivity below it ensures that a missing class there remains a non-norm.
For a discrete valuation ring the base units are the fixed units, with
level r measured by divisibility by π^(2r) in the extension.
-/

@[expose] public section

noncomputable section
namespace Swan.NormIndex

section Filtered

variable {A B : Type*} [Group A] [CommGroup B]
  {U : ℕ → Subgroup A} {V : ℕ → Subgroup B} {N : A →* B} {s : ℕ}

/-- The two parts of the argument use opposite directions of the graded maps. -/
structure Below (U : ℕ → Subgroup A) (V : ℕ → Subgroup B) (N : A →* B) (s : ℕ) : Prop where
  start : U 0 = ⊤
  anti : Antitone V
  lift : ∀ r, r < s → ∀ y ∈ V r, ∃ x : A, y / N x ∈ V (r + 1)
  reflect : ∀ r, r < s → ∀ x ∈ U r, N x ∈ V (r + 1) → x ∈ U (r + 1)

/-- The critical layer has a missing class z, and two cosets suffice there. -/
structure Critical (U : ℕ → Subgroup A) (V : ℕ → Subgroup B) (N : A →* B)
    (s : ℕ) (z : B) : Prop where
  mem : z ∈ V s
  miss : ∀ x ∈ U s, N x ≠ z
  cover : ∀ y ∈ V s, (∃ x : A, y / N x ∈ V (s + 1)) ∨
    ∃ x : A, y / z / N x ∈ V (s + 1)

theorem Below.reduce (h : Below U V N s) {y : B} (hy : y ∈ V 0) {r : ℕ} (hr : r ≤ s) :
    ∃ x : A, y / N x ∈ V r := by
  induction r with
  | zero => exact ⟨1, by simpa using hy⟩
  | succ r ih =>
    obtain ⟨x, hx⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨w, hw⟩ := h.lift r hr _ hx
    exact ⟨x * w, by rw [map_mul, div_mul_eq_div_div]; exact hw⟩

theorem Below.pullback (h : Below U V N s) {x : A} {r : ℕ} (hr : r ≤ s)
    (hx : N x ∈ V r) : x ∈ U r := by
  induction r with
  | zero => rw [h.start]; exact Subgroup.mem_top x
  | succ r ih =>
    exact h.reflect r hr x (ih (Nat.le_of_succ_le hr) (h.anti (Nat.le_succ r) hx)) hx

theorem Below.non_norm (h : Below U V N s) {z : B} (c : Critical U V N s z) :
    z ∉ N.range := by
  rintro ⟨x, rfl⟩
  exact c.miss x (h.pullback le_rfl c.mem) rfl

private theorem undo_div {x : A} {y : B} (h : y / N x ∈ N.range) : y ∈ N.range := by
  simpa only [div_mul_cancel] using N.range.mul_mem h (show N x ∈ N.range from ⟨x, rfl⟩)

/-- High units remove the remaining error after matching the critical coefficient. -/
theorem Below.cosets (h : Below U V N s) {z : B} (c : Critical U V N s z)
    (high : V (s + 1) ≤ N.range) {y : B} (hy : y ∈ V 0) :
    y ∈ N.range ∨ y / z ∈ N.range := by
  obtain ⟨x, hx⟩ := h.reduce hy (le_refl s)
  rcases c.cover _ hx with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact Or.inl (undo_div (undo_div (high hw)))
  · rw [div_right_comm y] at hw
    exact Or.inr (undo_div (undo_div (high hw)))

theorem Below.index (h : Below U V N s) {z : B} (c : Critical U V N s z)
    (high : V (s + 1) ≤ N.range) : N.range.relIndex (V 0) = 2 := by
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    ⟨z⁻¹, (V 0).inv_mem (h.anti (Nat.zero_le _) c.mem),
      fun hz => h.non_norm c (N.range.inv_mem_iff.mp hz), fun y hy => ?_⟩
  simpa only [div_eq_mul_inv] using (h.cosets c high hy).symm

end Filtered

section Units

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]

/-- All units at level zero, principal units at positive levels. -/
def units (π : R) (r : ℕ) : Subgroup Rˣ where
  carrier := {x | π ^ r ∣ (x : R) - 1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change π ^ r ∣ (x : R) - 1 at hx
    change π ^ r ∣ (y : R) - 1 at hy
    change π ^ r ∣ (↑(x * y) : R) - 1
    rw [Units.val_mul, show (x : R) * y - 1 = ((x : R) - 1) * y + ((y : R) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hx _) hy
  inv_mem' {x} hx := by
    change π ^ r ∣ (x : R) - 1 at hx
    change π ^ r ∣ (↑(x⁻¹) : R) - 1
    rw [show (↑(x⁻¹) : R) - 1 = (1 - (x : R)) * ↑(x⁻¹) by rw [sub_mul, one_mul, Units.mul_inv]]
    exact dvd_mul_of_dvd_left (dvd_sub_comm.mp hx) _

theorem mem_units {π : R} {r : ℕ} {x : Rˣ} :
    x ∈ units π r ↔ π ^ r ∣ (x : R) - 1 := Iff.rfl

@[simp] theorem units_zero (π : R) : units π 0 = ⊤ := by
  ext x
  simp [mem_units]

theorem units_anti (π : R) : Antitone (units π) :=
  fun _ _ h _ hx => (pow_dvd_pow π h).trans hx

theorem div_mem_units {π : R} {r : ℕ} {x y : Rˣ} :
    x / y ∈ units π r ↔ π ^ r ∣ (x : R) - (y : R) := by
  rw [mem_units]
  constructor
  · intro h
    have h' := dvd_mul_of_dvd_left h (y : R)
    rw [sub_mul, ← Units.val_mul, div_mul_cancel, one_mul] at h'
    exact h'
  · intro h
    rw [div_eq_mul_inv, Units.val_mul, show (x : R) * ↑(y⁻¹) - 1 =
      ((x : R) - (y : R)) * ↑(y⁻¹) by rw [sub_mul, Units.mul_inv]]
    exact dvd_mul_of_dvd_left h _

def fixedUnits (τ : G) : Subgroup Rˣ :=
  ((MulDistribMulAction.toMonoidHom R τ).comp (Units.coeHom R)).eqLocus (Units.coeHom R)

theorem mem_fixedUnits {τ : G} {x : Rˣ} :
    x ∈ fixedUnits τ ↔ τ • (x : R) = (x : R) := Iff.rfl

def baseUnits (τ : G) (π : R) (r : ℕ) : Subgroup Rˣ :=
  fixedUnits τ ⊓ units π (2 * r)

theorem mem_baseUnits {τ : G} {π : R} {r : ℕ} {x : Rˣ} :
    x ∈ baseUnits τ π r ↔ τ • (x : R) = (x : R) ∧ π ^ (2 * r) ∣ (x : R) - 1 := Iff.rfl

@[simp] theorem baseUnits_zero (τ : G) (π : R) :
    baseUnits τ π 0 = fixedUnits τ := by simp [baseUnits]

theorem baseUnits_anti (τ : G) (π : R) : Antitone (baseUnits τ π) :=
  fun _ _ h _ hx => ⟨hx.1, units_anti π (Nat.mul_le_mul_left 2 h) hx.2⟩

def norm (τ : G) : Rˣ →* Rˣ :=
  MonoidHom.id Rˣ * Units.map (MulDistribMulAction.toMonoidHom R τ)

theorem norm_val (τ : G) (x : Rˣ) :
    (↑(norm τ x) : R) = (x : R) * (τ • (x : R)) := rfl

theorem norm_fixed {τ : G} (hτ : τ * τ = 1) (x : Rˣ) : norm τ x ∈ fixedUnits τ := by
  rw [mem_fixedUnits, norm_val, smul_mul', ← mul_smul, hτ, one_smul, mul_comm]

theorem range_norm_le {τ : G} (hτ : τ * τ = 1) :
    (norm (R := R) τ).range ≤ fixedUnits τ := by
  rintro _ ⟨x, rfl⟩
  exact norm_fixed hτ x

end Units

section Arithmetic

open Swan.DVR IsLocalRing

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]
    [IsDomain R] [IsDiscreteValuationRing R] {τ : G} {π d : R} {s : ℕ}

theorem high [HenselianRing R (maximalIdeal R)] (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) {r : ℕ} (hs : s < r) :
    baseUnits τ π r ≤ (units π (2 * r - s)).map (norm τ) := by
  intro y hy
  obtain ⟨x, hx, he⟩ := q.high_lift hπ hr hs (mem_baseUnits.mp hy).1 (mem_baseUnits.mp hy).2
  have hu : IsUnit x := isUnit_of_mul_isUnit_left
    (show IsUnit (quadNorm τ x) by rw [he]; exact y.isUnit)
  obtain ⟨w, rfl⟩ := hu
  exact ⟨w, hx, Units.ext he⟩

private theorem residue_mul_iff (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) (a : R) :
    π ^ (2 * s + 1) ∣ quadNorm τ d * a ↔ residue R a = 0 := by
  rw [residue_zero_iff hπ, pow_succ]
  constructor
  · intro h
    have hd := (q.normD_dvd_iff hπ hr _).mpr (dvd_refl (π ^ (2 * s)))
    exact (mul_dvd_mul_iff_left (quadNorm_ne_zero τ q.ne_zero)).mp
      ((mul_dvd_mul hd (dvd_refl π)).trans h)
  · exact mul_dvd_mul ((q.normD_dvd_iff hπ hr _).mp (dvd_refl _))

variable [CharP (ResidueField R) 2] [Finite (ResidueField R)]

/-- Dividing the leading coefficient by N(d) gives the Artin–Schreier map. -/
private theorem lead_match (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    {y a : R} (ha : y - 1 = quadNorm τ d * a) (c : R) :
    π ^ (2 * s + 1) ∣ y - quadNorm τ (1 + c * d) ↔
      residue R c ^ 2 - residue R c = residue R a := by
  rw [← map_pow, ← map_sub, eq_comm, ← sub_eq_zero, ← map_sub,
    ← residue_mul_iff q hπ hr]
  have he := q.critical hπ hr hG c
  rw [show quadNorm τ d * (a - (c ^ 2 - c)) =
    (y - quadNorm τ (1 + c * d)) +
      (quadNorm τ (1 + c * d) - 1 - (c ^ 2 - c) * quadNorm τ d) by
        rw [mul_sub, ← ha]; ring]
  exact ⟨fun h => dvd_add h he, fun h => by simpa only [add_sub_cancel_right] using dvd_sub h he⟩

private theorem fixed_residue (hπ : Irreducible π) (hr : TrivialResidue G R)
    (hτ : τ * τ = 1) (ζ : ResidueField R) :
    ∃ b : R, τ • b = b ∧ residue R b = ζ := by
  obtain ⟨a, rfl⟩ := residue_surjective (R := R) ζ
  obtain ⟨c, hc⟩ := residue_squares hπ a
  refine ⟨quadNorm τ c, quadNorm_fixed hτ c, ?_⟩
  rw [quadNorm, map_mul, hr τ c, ← pow_two, ← map_pow]
  exact ((residue_eq_iff hπ _ _).mpr hc).symm

omit [CharP (ResidueField R) 2] [Finite (ResidueField R)] in
private theorem one_add_unit (hπ : Irreducible π) {x : R} (hx : π ∣ x) :
    IsUnit (1 + x) := by
  rw [← residue_ne_zero_iff_isUnit, map_add, map_one, (residue_zero_iff hπ _).mpr hx, add_zero]
  exact one_ne_zero

variable [FaithfulSMul G R]

theorem down (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    {l : ℕ} (hs : s ≤ l) :
    (units π l).map (norm τ) ≤ baseUnits τ π ((l + s + 1) / 2) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨norm_fixed q.invol x, q.high_down hπ hr hG hs (mem_units.mp hx)⟩

theorem below (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    Below (units π) (baseUnits τ π) (norm τ) s := by
  refine ⟨units_zero π, baseUnits_anti τ π, ?_, ?_⟩
  · intro r hs y hy
    obtain ⟨hf, hd⟩ := mem_baseUnits.mp hy
    obtain ⟨x, _, hx⟩ := q.low_lift hπ hr hG hs hf hd
    have he := (residue_eq_iff hπ _ _).mpr
      ((dvd_pow_self π (show 2 * (r + 1) ≠ 0 by omega)).trans hx)
    have hu : IsUnit (quadNorm τ x) := by
      rw [← residue_ne_zero_iff_isUnit, he, residue_ne_zero_iff_isUnit]
      exact y.isUnit
    obtain ⟨w, rfl⟩ := isUnit_of_mul_isUnit_left hu
    exact ⟨w, (fixedUnits τ).div_mem hy.1 (norm_fixed q.invol w),
      div_mem_units.mpr (dvd_sub_comm.mp hx)⟩
  · intro r hs x _ hx
    exact q.low_inverse hπ hr hG hs (y := (x : R)) (mem_baseUnits.mp hx).2

private theorem layer_lift (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G)
    {y : Rˣ} (hf : y ∈ fixedUnits τ) {a : R} (ha : (y : R) - 1 = quadNorm τ d * a)
    (he : ∃ t : ResidueField R, t ^ 2 - t = residue R a) :
    ∃ x : Rˣ, y / norm τ x ∈ baseUnits τ π (s + 1) := by
  obtain ⟨t, ht⟩ := he
  obtain ⟨c, rfl⟩ := residue_surjective (R := R) t
  have hd : π ∣ d := (dvd_pow_self π (q.pos hπ hr hG).ne').trans q.depth
  obtain ⟨x, hx⟩ := one_add_unit hπ (dvd_mul_of_dvd_right hd c)
  refine ⟨x, (fixedUnits τ).div_mem hf (norm_fixed q.invol x), div_mem_units.mpr ?_⟩
  change π ^ (2 * (s + 1)) ∣ (y : R) - quadNorm τ (x : R)
  rw [hx]
  apply fixed_even hπ hr hG q.invol (q.ne_one hπ)
  · rw [smul_sub, mem_fixedUnits.mp hf, quadNorm_fixed q.invol]
  · exact (lead_match q hπ hr hG ha c).mpr ht

/-- Lift the exceptional residue to a fixed unit at the break. -/
theorem critical (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    ∃ z : Rˣ, Critical (units π) (baseUnits τ π) (norm τ) s z := by
  obtain ⟨ζ, hmiss, hcover⟩ := artinSchreier_cosets (ResidueField R)
  obtain ⟨b, hb, rfl⟩ := fixed_residue hπ hr q.invol ζ
  have hnd : π ^ (2 * s) ∣ quadNorm τ d := (q.normD_dvd_iff hπ hr _).mp (dvd_refl _)
  have hs := q.pos hπ hr hG
  have hd := (dvd_pow_self π (show 2 * s ≠ 0 by omega)).trans hnd
  obtain ⟨z, hz⟩ := one_add_unit hπ (dvd_mul_of_dvd_left hd b)
  have hf : z ∈ fixedUnits τ := by
    rw [mem_fixedUnits, hz, smul_add, smul_one, smul_mul', hb, quadNorm_fixed q.invol]
  have hzb : (z : R) - 1 = quadNorm τ d * b := by rw [hz, add_sub_cancel_left]
  refine ⟨z, ⟨hf, mem_units.mpr (by rw [hzb]; exact dvd_mul_of_dvd_left hnd _)⟩, ?_, ?_⟩
  · intro x hx he
    obtain ⟨c, hc⟩ := (q.dvd_iff hπ _).mpr (mem_units.mp hx)
    have hx' : (x : R) = 1 + c * d := by rw [mul_comm c d, ← hc, add_sub_cancel]
    apply hmiss
    refine ⟨residue R c, (lead_match q hπ hr hG hzb c).mp ?_⟩
    rw [← hx', ← he]
    change π ^ (2 * s + 1) ∣ quadNorm τ (x : R) - quadNorm τ (x : R)
    rw [sub_self]
    exact dvd_zero _
  · intro y hy
    obtain ⟨a, ha⟩ := (q.normD_dvd_iff hπ hr _).mpr (mem_baseUnits.mp hy).2
    rcases hcover (residue R a) with h | h
    · exact Or.inl (layer_lift q hπ hr hG hy.1 ha h)
    right
    have hz₁ : residue R (z : R) = 1 := by
      rw [hz, map_add, map_one, (residue_zero_iff hπ _).mpr (dvd_mul_of_dvd_left hd b), add_zero]
    have hi : residue R (↑(z⁻¹) : R) = 1 := by
      rw [← one_mul (residue R _), ← hz₁, ← map_mul, Units.mul_inv, map_one, hz₁]
    have hyz : (↑(y / z) : R) - 1 = quadNorm τ d * ((a - b) * ↑(z⁻¹)) := by
      rw [div_eq_mul_inv, Units.val_mul, ← mul_assoc, mul_sub, ← ha, ← hzb,
        sub_sub_sub_cancel_right, sub_mul, Units.mul_inv]
    apply layer_lift q hπ hr hG ((fixedUnits τ).div_mem hy.1 hf) hyz
    rwa [map_mul, hi, mul_one, map_sub]

/-- A non-norm already occurs at the critical unit level, without completeness. -/
theorem bad (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    ∃ z ∈ baseUnits τ π s, z ∉ (norm τ).range := by
  obtain ⟨z, hz⟩ := critical q hπ hr hG
  exact ⟨z, hz.mem, (below q hπ hr hG).non_norm hz⟩

variable [HenselianRing R (maximalIdeal R)]

omit [CharP (ResidueField R) 2] [Finite (ResidueField R)] [FaithfulSMul G R] in
theorem above (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) {r : ℕ} (hs : s < r) :
    baseUnits τ π r ≤ (norm τ).range := by
  intro y hy
  obtain ⟨x, _, hx⟩ := high q hπ hr hs hy
  exact ⟨x, hx⟩

theorem cosets (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    ∃ z ∈ baseUnits τ π s, z ∉ (norm τ).range ∧
      ∀ y ∈ fixedUnits τ, y ∈ (norm (R := R) τ).range ∨ y / z ∈ (norm τ).range := by
  obtain ⟨z, hz⟩ := critical q hπ hr hG
  have h := below q hπ hr hG
  refine ⟨z, hz.mem, h.non_norm hz, fun y hy => ?_⟩
  exact h.cosets hz (above q hπ hr (Nat.lt_succ_self s)) (by rwa [baseUnits_zero])

theorem two (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    ∀ x ∈ fixedUnits (R := R) τ, x ∉ (norm τ).range →
      ∀ y ∈ fixedUnits τ, y ∉ (norm τ).range → x / y ∈ (norm τ).range := by
  intro x hx hnx y hy hny
  obtain ⟨z, _, _, hc⟩ := cosets q hπ hr hG
  simpa only [div_div_div_cancel_right] using (norm τ).range.div_mem
    ((hc x hx).resolve_left hnx) ((hc y hy).resolve_left hny)

/-- The fixed unit group modulo quadratic norms has exactly two elements. -/
theorem index (q : QuadParameter π τ s d)
    (hπ : Irreducible π) (hr : TrivialResidue G R) (hG : IsPGroup 2 G) :
    (norm (R := R) τ).range.relIndex (fixedUnits τ) = 2 := by
  obtain ⟨z, hz⟩ := critical q hπ hr hG
  simpa only [baseUnits_zero] using
    (below q hπ hr hG).index hz (above q hπ hr (Nat.lt_succ_self s))

end Arithmetic
end Swan.NormIndex
