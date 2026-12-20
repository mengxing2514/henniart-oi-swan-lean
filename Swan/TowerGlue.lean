module

public import Swan.NormBreak

/-!
# Transporting quadratic norm estimates up the tower

For a cyclic group of order 2^n, all fields are viewed inside the top
field. At stage i the valuation of a unit displacement in the top field
is 2^(n-i) times its valuation at that stage.
-/

@[expose] public section

noncomputable section
namespace Swan.Tower
open NormSquare NormBreak

variable {A B : Type*} [CommGroup A] [CommGroup B]

def level (σ : A ≃* A) (W : ℕ → Subgroup A) (n i r : ℕ) : Subgroup A :=
  fixed σ i ⊓ W (2 ^ (n - i) * r)

/-- Local information for an involution directly on the top field. -/
structure TopStep (τ : A ≃* A) (W : ℕ → Subgroup A) (s : ℕ) : Prop where
  invol : τ * τ = 1
  two : Two τ 0
  quad : Quad τ 0
  down : ∀ l, s ≤ l → ∀ x ∈ W l, x * τ x ∈ W (2 * ((l + s + 1) / 2))
  up : ∀ r, s < r → ∀ y ∈ W (2 * r), τ y = y →
    ∃ x ∈ W (2 * r - s), x * τ x = y
  bad : ∃ y ∈ W (2 * s), τ y = y ∧ y ∉ rel τ 0

/-- Local information at a named step inside the full tower. -/
structure Stage (σ : A ≃* A) (W : ℕ → Subgroup A) (n i s : ℕ) : Prop where
  two : Two σ i
  quad : Quad σ i
  down : ∀ l, s ≤ l → (level σ W n (i + 1) l).map (M σ i) ≤
    level σ W n i ((l + s + 1) / 2)
  up : ∀ r, s < r → level σ W n i r ≤ (level σ W n (i + 1) (2 * r - s)).map (M σ i)
  bad : ∃ y ∈ level σ W n i s, y ∉ rel σ i

/-- An embedding of the penultimate field into the top field. -/
structure Extension (σ : A ≃* A) (W : ℕ → Subgroup A)
    (σ' : B ≃* B) (W' : ℕ → Subgroup B) (n : ℕ) (f : B →* A) : Prop where
  inj : Function.Injective f
  equivariant : ∀ x, f (σ' x) = σ (f x)
  image : f.range = fixed σ n
  filtration : ∀ l x, f x ∈ W (2 * l) ↔ x ∈ W' l

variable {σ : A ≃* A} {W : ℕ → Subgroup A}
    {σ' : B ≃* B} {W' : ℕ → Subgroup B} {n i s : ℕ} {f : B →* A}

/-- At the final step the involution is the specified automorphism. -/
theorem TopStep.stage (top : TopStep (σ ^ (2 ^ n : ℕ)) W s) :
    Stage σ W (n + 1) n s := by
  let τ := σ ^ (2 ^ n : ℕ)
  have hf (x : A) : x ∈ fixed σ n ↔ x ∈ fixed τ 0 := by
    rw [mem_fixed_zero]; exact Iff.rfl
  have h1 : fixed σ (n + 1) = fixed τ 1 := by
    ext x
    simp only [mem_fixed, pow_succ 2 n, pow_mul, pow_one, τ]
  have hM : M σ n = M τ 0 := by
    ext x
    simp only [M_apply, pow_zero, pow_one, τ]
  have hr : rel σ n = rel τ 0 := by
    rw [rel, rel, h1, hM]
  have hall (x : A) : x ∈ fixed σ (n + 1) := by
    rw [mem_fixed, pow_succ 2 n, pow_mul, sq, top.invol, MulAut.one_apply]
  have base (r : ℕ) (x : A) : x ∈ level σ W (n + 1) n r ↔
      τ x = x ∧ x ∈ W (2 * r) := by
    simp only [level, Subgroup.mem_inf, Nat.add_sub_cancel_left, pow_one, hf, mem_fixed_zero]
  have high (l : ℕ) (x : A) : x ∈ level σ W (n + 1) (n + 1) l ↔ x ∈ W l := by
    simp only [level, Subgroup.mem_inf, hall x, true_and, Nat.sub_self, pow_zero, one_mul]
  constructor
  · intro x hx hx' y hy hy'
    rw [hr] at hx' hy' ⊢
    exact top.two x ((hf x).mp hx) hx' y ((hf y).mp hy) hy'
  · intro x hx he
    rw [h1] at hx
    rw [hM] at he
    obtain ⟨y, hy, hy'⟩ := top.quad x hx he
    rw [h1]
    exact ⟨y, hy, by simpa only [pow_zero, pow_one] using hy'⟩
  · rintro l hl _ ⟨x, hx, rfl⟩
    apply (base _ _).mpr
    refine ⟨M_mem σ (hall x), ?_⟩
    rw [M_apply]
    exact top.down l hl x ((high _ _).mp hx)
  · intro r hr' y hy
    obtain ⟨hy₁, hy₂⟩ := (base _ _).mp hy
    obtain ⟨x, hx, he⟩ := top.up r hr' y hy₂ hy₁
    exact ⟨x, (high _ _).mpr hx, by rw [M_apply]; exact he⟩
  · obtain ⟨y, hy, ht, hn⟩ := top.bad
    exact ⟨y, (base _ _).mpr ⟨ht, hy⟩, by rwa [hr]⟩

namespace Extension
variable (h : Extension σ W σ' W' n f)
include h

theorem pow (j : ℕ) (x : B) : f ((σ' ^ j) x) = (σ ^ j) (f x) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, h.equivariant, ih]

theorem mem (i : ℕ) (x : B) : f x ∈ fixed σ i ↔ x ∈ fixed σ' i := by
  rw [mem_fixed, mem_fixed, ← h.pow, h.inj.eq_iff]

theorem onto {x : A} (hi : i ≤ n) (hx : x ∈ fixed σ i) :
    ∃ y : B, x = f y := by
  have hn : fixed σ i ≤ fixed σ n :=
    monotone_nat_of_le_succ (fixed_le σ) hi
  have he : x ∈ f.range := by rw [h.image]; exact hn hx
  obtain ⟨y, rfl⟩ := he
  exact ⟨y, rfl⟩

theorem norm (i : ℕ) (x : B) : M σ i (f x) = f (M σ' i x) := by
  rw [M_apply, M_apply, map_mul, h.pow]

theorem relative (hi : i < n) (x : B) : f x ∈ rel σ i ↔ x ∈ rel σ' i := by
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨z, rfl⟩ := h.onto hi hy
    rw [h.norm, h.inj.eq_iff] at he
    exact ⟨z, (h.mem _ _).mp hy, he⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨f y, (h.mem _ _).mpr hy, h.norm i y⟩

theorem units (hi : i ≤ n) (l : ℕ) (x : B) :
    f x ∈ level σ W (n + 1) i l ↔ x ∈ level σ' W' n i l := by
  rw [level, level, Subgroup.mem_inf, Subgroup.mem_inf, h.mem,
    show n + 1 - i = (n - i) + 1 by omega, pow_succ', mul_assoc, h.filtration]

/-- Every earlier quadratic estimate is unchanged in the larger ambient field. -/
theorem stage (hi : i < n) (d : Stage σ' W' n i s) : Stage σ W (n + 1) i s := by
  constructor
  · intro x hx hnx y hy hny
    obtain ⟨x', rfl⟩ := h.onto hi.le hx
    obtain ⟨y', rfl⟩ := h.onto hi.le hy
    rw [← map_div, h.relative hi]
    exact d.two x' ((h.mem i x').mp hx) (mt (h.relative hi x').mpr hnx)
      y' ((h.mem i y').mp hy) (mt (h.relative hi y').mpr hny)
  · intro x hx he
    obtain ⟨x', rfl⟩ := h.onto hi hx
    have hn : M σ' i x' = 1 := h.inj (by rw [← h.norm, he, map_one])
    obtain ⟨y, hy, hy'⟩ := d.quad x' ((h.mem _ _).mp hx) hn
    exact ⟨f y, (h.mem _ _).mpr hy, by rw [← h.pow, ← map_div, hy']⟩
  · rintro l hl _ ⟨x, hx, rfl⟩
    obtain ⟨x', rfl⟩ := h.onto hi hx.1
    rw [h.norm, h.units hi.le]
    exact d.down l hl ⟨x', (h.units hi _ _).mp hx, rfl⟩
  · intro r hr x hx
    obtain ⟨x', rfl⟩ := h.onto hi.le hx.1
    obtain ⟨y, hy, hy'⟩ := d.up r hr ((h.units hi.le _ x').mp hx)
    exact ⟨f y, (h.units hi _ _).mpr hy, by rw [h.norm, hy']⟩
  · obtain ⟨y, hy, hn⟩ := d.bad
    exact ⟨f y, (h.units hi.le _ _).mpr hy, mt (h.relative hi y).mp hn⟩

end Extension

/-- The whole tower is assembled from the final involution and the quotient. -/
theorem assemble {b : ℕ → ℕ} (hb : b 0 = 0)
    (hs : ∀ j, j < n → b j < b (j + 1))
    (st : ∀ j, j < n → Stage σ W n j (b (j + 1))) :
    Quadratic σ n b (level σ W n) ∧ Input σ n := by
  refine ⟨⟨hb, hs, fun _ _ _ => inf_le_left, fun j hj => (st j hj).down,
    fun j hj => (st j hj).up, fun j hj => (st j hj).bad⟩, ?_⟩
  exact Input.of_quad (fun j hj => (st j hj).two) (fun j hj => (st j hj).quad)

end Swan.Tower
