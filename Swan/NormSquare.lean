module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Squares in norm groups of cyclic towers of degree a power of two

An abelian group with an automorphism models the multiplicative group of the top
field with a chosen Galois generator. All norm images lie in that same group.
Descent uses Hilbert 90 and uniqueness of the nontrivial coset at each quadratic
step. The square criterion follows by induction from a quartic intersection.
-/

@[expose] public section

namespace Swan.NormSquare

variable {A : Type*} [CommGroup A] (σ : A ≃* A)

/-- The multiplicative group of the intermediate field of degree `2 ^ i`. -/
def fixed (i : ℕ) : Subgroup A :=
  (σ ^ (2 ^ i : ℕ)).toMonoidHom.eqLocus (MonoidHom.id A)

/-- Product of the first `m` conjugates, starting with the element itself. -/
def orbit (m : ℕ) : A →* A where
  toFun x := ∏ j ∈ Finset.range m, (σ ^ j) x
  map_one' := by simp
  map_mul' := by intros; simp only [map_mul, Finset.prod_mul_distrib]

/-- Norm from stage `i` to the base, extended to the ambient group. -/
def T (i : ℕ) : A →* A := orbit σ (2 ^ i)

/-- Norm from stage `i + 1` to stage `i`, extended to the ambient group. -/
def M (i : ℕ) : A →* A := orbit (σ ^ (2 ^ i : ℕ)) 2

/-- Total norm image from stage `i`. -/
def total (i : ℕ) : Subgroup A := (fixed σ i).map (T σ i)

/-- Relative norm image from stage `i + 1`. -/
def rel (i : ℕ) : Subgroup A := (fixed σ (i + 1)).map (M σ i)

theorem mem_fixed {i : ℕ} {x : A} : x ∈ fixed σ i ↔ (σ ^ (2 ^ i : ℕ)) x = x :=
  Iff.rfl

@[simp] theorem mem_fixed_zero {x : A} : x ∈ fixed σ 0 ↔ σ x = x := by
  rw [mem_fixed, pow_zero, pow_one]

theorem orbit_apply (m : ℕ) (x : A) : orbit σ m x = ∏ j ∈ Finset.range m, (σ ^ j) x :=
  rfl

theorem M_apply (i : ℕ) (x : A) : M σ i x = x * (σ ^ (2 ^ i : ℕ)) x := by
  simp [M, orbit_apply, Finset.prod_range_succ]

@[simp] theorem T_zero : T σ 0 = MonoidHom.id A := by
  apply MonoidHom.ext
  intro x
  simp [T, orbit_apply]

theorem T_succ (i : ℕ) : T σ (i + 1) = (T σ i).comp (M σ i) := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply, M_apply, map_mul]
  simp only [T, orbit_apply, pow_succ 2 i, Nat.mul_two, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.add_comm, pow_add, MulAut.mul_apply]

theorem step_sq (i : ℕ) (x : A) :
    (σ ^ (2 ^ (i + 1) : ℕ)) x = (σ ^ (2 ^ i : ℕ)) ((σ ^ (2 ^ i : ℕ)) x) := by
  rw [pow_succ 2 i, pow_mul, sq, MulAut.mul_apply]

theorem fixed_le (i : ℕ) : fixed σ i ≤ fixed σ (i + 1) := by
  intro x hx
  rw [mem_fixed, step_sq, (mem_fixed σ).mp hx, (mem_fixed σ).mp hx]

theorem fixed_base (i : ℕ) : fixed σ 0 ≤ fixed σ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (fixed_le σ i)

theorem M_mem {i : ℕ} {x : A} (hx : x ∈ fixed σ (i + 1)) : M σ i x ∈ fixed σ i := by
  rw [mem_fixed, M_apply, map_mul, ← step_sq, (mem_fixed σ).mp hx, mul_comm]

theorem M_eq_sq {i : ℕ} {x : A} (hx : x ∈ fixed σ i) : M σ i x = x ^ 2 := by
  rw [M_apply, (mem_fixed σ).mp hx, sq]

theorem total_succ_le (i : ℕ) : total σ (i + 1) ≤ total σ i := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨M σ i x, M_mem σ hx, by rw [T_succ, MonoidHom.comp_apply]⟩

private theorem commute_apply (j : ℕ) (x : A) : (σ ^ j) (σ x) = σ ((σ ^ j) x) := by
  rw [← MulAut.mul_apply, ← pow_succ, pow_succ', MulAut.mul_apply]

theorem fixed_apply_iff {i : ℕ} {x : A} : σ x ∈ fixed σ i ↔ x ∈ fixed σ i := by
  rw [mem_fixed, mem_fixed, commute_apply, σ.injective.eq_iff]

theorem M_apply_sigma (i : ℕ) (x : A) : M σ i (σ x) = σ (M σ i x) := by
  rw [M_apply, M_apply, commute_apply, map_mul]

theorem rel_apply_iff {i : ℕ} {x : A} : σ x ∈ rel σ i ↔ x ∈ rel σ i := by
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨z, rfl⟩ := σ.surjective y
    rw [M_apply_sigma, σ.injective.eq_iff] at he
    exact ⟨z, (fixed_apply_iff σ).mp hy, he⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨σ y, (fixed_apply_iff σ).mpr hy, M_apply_sigma σ i y⟩

/-- There is at most one nonidentity coset of the relative norm subgroup. -/
def Two (i : ℕ) : Prop :=
  ∀ x ∈ fixed σ i, x ∉ rel σ i → ∀ y ∈ fixed σ i, y ∉ rel σ i → x / y ∈ rel σ i

/-- Hilbert 90 for one quadratic step. -/
def Quad (i : ℕ) : Prop :=
  ∀ x ∈ fixed σ (i + 1), M σ i x = 1 →
    ∃ y ∈ fixed σ (i + 1), (σ ^ (2 ^ i : ℕ)) y / y = x

/-- Hilbert 90 for a stage over the bottom field. -/
def Hilbert (i : ℕ) : Prop :=
  ∀ x ∈ fixed σ i, T σ i x = 1 → ∃ y ∈ fixed σ i, σ y / y = x

structure Input (n : ℕ) : Prop where
  two : ∀ i, i < n → Two σ i
  h90 : ∀ i, i < n → Hilbert σ i
  quad : ∀ i, i < n → Quad σ i

variable {σ} {n i : ℕ}

/-- The generator acts trivially on a group of order at most two. -/
theorem Two.div_mem (h : Two σ i) {x : A} (hx : x ∈ fixed σ i) : σ x / x ∈ rel σ i := by
  by_cases hr : x ∈ rel σ i
  · exact (rel σ i).div_mem ((rel_apply_iff σ).mpr hr) hr
  · exact h _ ((fixed_apply_iff σ).mpr hx) (mt (rel_apply_iff σ).mp hr) x hx hr

/-- The map induced by the norm from stage `i` on the relative norm quotient
is injective. -/
theorem Two.descend (h : Two σ i) (hh : Hilbert σ i) (x : A)
    (hx : x ∈ fixed σ i) (ht : T σ i x ∈ total σ (i + 1)) : x ∈ rel σ i := by
  obtain ⟨y, hy, he⟩ := ht
  rw [T_succ, MonoidHom.comp_apply] at he
  obtain ⟨z, hz, hez⟩ := hh _ ((fixed σ i).div_mem hx (M_mem σ hy))
    (by rw [map_div, he, div_self'])
  have hdiv := h.div_mem hz
  rw [hez] at hdiv
  simpa only [div_mul_cancel] using (rel σ i).mul_mem hdiv
    (show M σ i y ∈ rel σ i from ⟨y, hy, rfl⟩)

theorem Input.descend (h : Input σ n) (i : ℕ) (hi : i < n) (x : A)
    (hx : x ∈ fixed σ i) (ht : T σ i x ∈ total σ (i + 1)) : x ∈ rel σ i :=
  (h.two i hi).descend (h.h90 i hi) x hx ht

theorem fixed_pow_iff (σ : A ≃* A) (j : ℕ) {i : ℕ} {x : A} :
    (σ ^ j) x ∈ fixed σ i ↔ x ∈ fixed σ i := by
  induction j with
  | zero => rw [pow_zero, MulAut.one_apply]
  | succ j ih => rw [pow_succ', MulAut.mul_apply, fixed_apply_iff, ih]

theorem M_apply_pow (σ : A ≃* A) (i j : ℕ) (x : A) :
    M σ i ((σ ^ j) x) = (σ ^ j) (M σ i x) := by
  induction j with
  | zero => rw [pow_zero, MulAut.one_apply, MulAut.one_apply]
  | succ j ih => rw [pow_succ', MulAut.mul_apply, MulAut.mul_apply, M_apply_sigma, ih]

theorem M_comm (σ : A ≃* A) (i j : ℕ) (x : A) :
    M σ i (M σ j x) = M σ j (M σ i x) := by
  rw [M_apply σ j, map_mul, M_apply_pow, M_apply σ j]

private theorem step_div (σ : A ≃* A) (i : ℕ) (x : A) :
    (σ ^ (2 ^ i : ℕ)) (M σ i x) / M σ i x = (σ ^ (2 ^ (i + 1) : ℕ)) x / x := by
  rw [M_apply, map_mul, step_sq, div_eq_div_iff_mul_eq_mul]
  ac_rfl

/-- In a cyclic quartic tower `L/K/D`, a relative norm for `L/K` lying in
`D` is a relative norm for `K/D`. Only Hilbert 90 for `L/K` is used. -/
theorem Quad.inter (q : Quad σ (i + 1)) {x : A} (hx : x ∈ fixed σ i)
    (hr : x ∈ rel σ (i + 1)) : x ∈ rel σ i := by
  obtain ⟨y, hy, rfl⟩ := hr
  have hτ := (mem_fixed σ).mp hx
  obtain ⟨z, hz, he⟩ := q _
    ((fixed σ (i + 1 + 1)).div_mem ((fixed_pow_iff σ (2 ^ i)).mpr hy) hy)
    (by rw [map_div, M_apply_pow, hτ, div_self'])
  let c := y / M σ i z
  have hc : c ∈ fixed σ i := by
    rw [mem_fixed]
    unfold c
    rw [map_div, div_eq_div_iff_div_eq_div, step_div, he]
  have hc' := fixed_le σ i hc
  refine ⟨c * M σ (i + 1) z, (fixed σ (i + 1)).mul_mem hc' (M_mem σ hz), ?_⟩
  calc
    M σ i (c * M σ (i + 1) z) = M σ (i + 1) (c * M σ i z) := by
      rw [map_mul, map_mul, M_eq_sq σ hc, M_eq_sq σ hc', M_comm σ i]
    _ = M σ (i + 1) y := by rw [show c * M σ i z = y from div_mul_cancel _ _]

theorem square_of_total {x : A} (hx : x ∈ total σ i) : x ^ 2 ∈ total σ (i + 1) := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨z, fixed_le σ i hz, by rw [T_succ, MonoidHom.comp_apply, M_eq_sq σ hz, map_pow]⟩

/-- Squaring in the base detects membership in the preceding norm image. -/
theorem Input.square_iff (h : Input σ n) (i : ℕ) (hi : i < n) (x : A)
    (hx : x ∈ fixed σ 0) : x ^ 2 ∈ total σ (i + 1) ↔ x ∈ total σ i := by
  refine ⟨?_, square_of_total⟩
  induction i with
  | zero =>
    intro _
    exact ⟨x, hx, by rw [T_zero, MonoidHom.id_apply]⟩
  | succ i ih =>
    intro ht
    obtain ⟨z, hz, he⟩ := ih (Nat.lt_of_succ_lt hi) (total_succ_le σ _ ht)
    have he' : T σ (i + 1) z = x ^ 2 := by
      rw [T_succ, MonoidHom.comp_apply, M_eq_sq σ hz, map_pow, he]
    have hr := h.descend (i + 1) hi z (fixed_le σ i hz) (he' ▸ ht)
    obtain ⟨y, hy, hyz⟩ := (h.quad (i + 1) hi).inter hz hr
    exact ⟨y, hy, by rw [T_succ, MonoidHom.comp_apply, hyz, he]⟩

theorem T_apply_sigma (σ : A ≃* A) (i : ℕ) (x : A) : T σ i (σ x) = σ (T σ i x) := by
  induction i generalizing x with
  | zero => rw [T_zero]; rfl
  | succ i ih => rw [T_succ, MonoidHom.comp_apply, M_apply_sigma, ih, MonoidHom.comp_apply]

theorem T_apply_pow (σ : A ≃* A) (i j : ℕ) (x : A) :
    T σ i ((σ ^ j) x) = (σ ^ j) (T σ i x) := by
  induction j with
  | zero => rw [pow_zero, MulAut.one_apply, MulAut.one_apply]
  | succ j ih => rw [pow_succ', MulAut.mul_apply, MulAut.mul_apply, T_apply_sigma, ih]

theorem T_mem (σ : A ≃* A) (i : ℕ) {j : ℕ} {x : A} (hx : x ∈ fixed σ j) :
    T σ i x ∈ fixed σ j := by
  rw [mem_fixed, ← T_apply_pow, (mem_fixed σ).mp hx]

theorem M_T (σ : A ≃* A) (i : ℕ) (x : A) : M σ i (T σ i x) = T σ (i + 1) x := by
  rw [T_succ, MonoidHom.comp_apply, M_apply, M_apply, map_mul, T_apply_pow]

/-- The product of consecutive coboundaries telescopes. -/
theorem T_div (σ : A ≃* A) (i : ℕ) (x : A) :
    σ (T σ i x) / T σ i x = (σ ^ (2 ^ i : ℕ)) x / x := by
  induction i generalizing x with
  | zero => rw [T_zero, MonoidHom.id_apply, pow_zero, pow_one]
  | succ i ih => rw [T_succ, MonoidHom.comp_apply, ih, step_div]

theorem total_le_fixed (σ : A ≃* A) (i : ℕ) : total σ i ≤ fixed σ 0 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_fixed_zero, ← div_eq_one, T_div, (mem_fixed σ).mp hx, div_self']

theorem hilbert_zero (σ : A ≃* A) : Hilbert σ 0 := by
  intro x _ ht
  rw [T_zero, MonoidHom.id_apply] at ht
  exact ⟨1, (fixed σ 0).one_mem, by rw [ht, map_one, div_self']⟩

/-- Restrict a norm-one cocycle to the top involution, then cancel this
restriction. The resulting cocycle takes values in the preceding stage. -/
theorem Hilbert.succ (h : Hilbert σ i) (q : Quad σ i) : Hilbert σ (i + 1) := by
  intro x hx ht
  obtain ⟨z, hz, he⟩ := q _ (T_mem σ i hx) (by rw [M_T, ht])
  let y := x / (σ z / z)
  have hty : T σ i y = 1 := by
    unfold y
    rw [map_div, map_div, T_apply_sigma, T_div, he, div_self']
  have hy : y ∈ fixed σ i := by
    rw [mem_fixed, ← div_eq_one, ← T_div, hty, map_one, div_self']
  obtain ⟨w, hw, hw'⟩ := h y hy hty
  refine ⟨w * z, (fixed σ (i + 1)).mul_mem (fixed_le σ i hw) hz, ?_⟩
  rw [map_mul, mul_div_mul_comm, hw', show y * (σ z / z) = x from div_mul_cancel _ _]

theorem hilbert_of_quad (quad : ∀ i, i < n → Quad σ i) : Hilbert σ n := by
  induction n with
  | zero => exact hilbert_zero σ
  | succ n ih =>
    exact (ih fun i hi => quad i (Nat.lt_succ_of_lt hi)).succ (quad n (Nat.lt_succ_self n))

/-- The entire square argument needs only quadratic information. -/
theorem Input.of_quad (two : ∀ i, i < n → Two σ i) (quad : ∀ i, i < n → Quad σ i) :
    Input σ n where
  two := two
  h90 _ hi := hilbert_of_quad fun j hj => quad j (hj.trans hi)
  quad := quad

end Swan.NormSquare
