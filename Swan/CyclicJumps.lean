module

public import Swan.Depth
public import Swan.NormBreak
public import Mathlib.RingTheory.IntegralDomain

/-!
# Lower jumps and the cost of characters of cyclic groups of order 2^n

At an index between two consecutive jumps the generator has order
`2^i` in the quotient. Hence each layer there has weight `1 / 2^i`.
This computes the cost of every character from its first trivial power.
-/

@[expose] public section

noncomputable section
namespace Swan.Filtration
open scoped Classical

variable {G : Type*} [Group G] {g x : G} {χ : G →* ℂ} {n i l : ℕ}

theorem exists_generator_of_injective [Finite G] (χ : G →* ℂ) (hχ : Function.Injective χ) :
    ∃ g : G, ∀ x : G, ∃ k : ℕ, g ^ k = x := by
  let := isCyclic_of_injective_ringHom χ hχ
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := G)
  exact ⟨g, fun x => (Submonoid.mem_powers_iff x g).mp (hg x)⟩

theorem orderOf_generator (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x) :
    orderOf g = Nat.card G :=
  orderOf_eq_card_of_forall_mem_powers fun x => (Submonoid.mem_powers_iff x g).mpr (hg x)

theorem pow_two_ne_one (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ n) (hi : i < n) : g ^ 2 ^ i ≠ 1 := by
  apply pow_ne_one_of_lt_orderOf (by positivity)
  rw [orderOf_generator hg, hcard]
  exact Nat.pow_lt_pow_right (by decide) hi

/-- The unique top quadratic step and the earlier powers used in the quotient. -/
theorem last_involution (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ (n + 1)) :
    g ^ 2 ^ n ≠ 1 ∧ g ^ 2 ^ n * g ^ 2 ^ n = 1 ∧ g ^ 2 ^ n ∈ Subgroup.center G ∧
      ∀ i < n, g ^ 2 ^ i ≠ 1 ∧ g ^ 2 ^ i ≠ g ^ 2 ^ n := by
  refine ⟨pow_two_ne_one hg hcard (Nat.lt_succ_self _), ?_, ?_, ?_⟩
  · rw [← pow_two, ← pow_mul, ← pow_succ, ← hcard]
    exact pow_card_eq_one'
  · rw [Subgroup.mem_center_iff]
    intro x
    obtain ⟨k, rfl⟩ := hg x
    exact ((Commute.refl g).pow_pow k (2 ^ n)).eq
  · intro i hi
    have ht : 2 ^ n < orderOf g := by
      rw [orderOf_generator hg, hcard]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have hlt := Nat.pow_lt_pow_right (a := 2) (by decide) hi
    exact ⟨pow_two_ne_one hg hcard (Nat.lt_succ_of_lt hi),
      fun he => hlt.ne (pow_injOn_Iio_orderOf (x := g) (hlt.trans ht) ht he)⟩

/-- An exponent belongs to a normal subgroup exactly when the quotient order divides it. -/
theorem pow_mem_iff_index_dvd (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (H : Subgroup G) [H.Normal] (k : ℕ) : g ^ k ∈ H ↔ H.index ∣ k := by
  have he : orderOf (QuotientGroup.mk' H g) = H.index := by
    rw [Subgroup.index_eq_card]
    apply orderOf_generator
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H x
    obtain ⟨a, rfl⟩ := hg y
    exact ⟨a, (map_pow _ _ _).symm⟩
  rw [← he, orderOf_dvd_iff_pow_eq_one, ← map_pow, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]

variable (F : Filtration G)

theorem wildDepth_le_len (x : G) : F.wildDepth x ≤ F.len := by
  unfold wildDepth
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem mem_iff_lt_wildDepth (hx : x ≠ 1) : x ∈ F.grp l ↔ l < F.wildDepth x := by
  constructor
  · intro h
    have hl : l < F.len := by
      by_contra! hle
      rw [F.last l hle, Subgroup.mem_bot] at h
      exact hx h
    apply Nat.succ_le_iff.mp
    rw [← Finset.card_range l.succ, wildDepth]
    apply Finset.card_le_card
    intro k hk
    have hkl := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hkl.trans_lt hl), F.anti hkl h⟩
  · intro hl
    by_contra h
    apply hl.not_ge
    rw [← Finset.card_range l, wildDepth]
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_range.mpr (lt_of_not_ge fun hle => h (F.anti hle (Finset.mem_filter.mp hk).2))

theorem wildDepth_pos (hx : x ≠ 1) : 0 < F.wildDepth x :=
  (F.mem_iff_lt_wildDepth hx).mp (by rw [F.first]; exact Subgroup.mem_top _)

theorem wildDepth_lt_square (hs : x * x ≠ 1) : F.wildDepth x < F.wildDepth (x * x) := by
  have hx : x ≠ 1 := fun h => hs (by rw [h, one_mul])
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (F.wildDepth_pos hx).ne'
  rw [hl, ← F.mem_iff_lt_wildDepth hs]
  apply (F.layer l).sq
  rw [F.mem_iff_lt_wildDepth hx, hl]
  exact Nat.lt_succ_self l

/-- Lower jumps indexed from one, with a zero at the origin. -/
def jumps (g : G) : ℕ → ℕ
  | 0 => 0
  | i + 1 => F.wildDepth (g ^ 2 ^ i)

@[simp] theorem jumps_zero (g : G) : F.jumps g 0 = 0 := rfl

@[simp] theorem jumps_succ (g : G) (i : ℕ) :
    F.jumps g (i + 1) = F.wildDepth (g ^ 2 ^ i) := rfl

theorem jumps_le_len (g : G) (i : ℕ) : F.jumps g i ≤ F.len := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ => exact F.wildDepth_le_len _

theorem jumps_strict (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ n) (i : ℕ) (hi : i < n) :
    F.jumps g i < F.jumps g (i + 1) := by
  cases i with
  | zero => exact F.wildDepth_pos (pow_two_ne_one hg hcard hi)
  | succ i =>
    rw [jumps_succ, jumps_succ, pow_succ, pow_mul, pow_two]
    apply F.wildDepth_lt_square
    rw [← pow_two, ← pow_mul, ← pow_succ]
    exact pow_two_ne_one hg hcard hi

theorem jumps_strictMonoOn (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ n) : StrictMonoOn (F.jumps g) (Set.Iic n) :=
  strictMonoOn_Iic_of_lt_succ (F.jumps_strict hg hcard)

/-- From the i-th jump onward every exponent in a layer is divisible by 2^i. -/
theorem jump_dvd_index (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ n) (hi : i ≤ n) (hl : F.jumps g i ≤ l) :
    2 ^ i ∣ (F.grp l).index := by
  let := F.normal l
  obtain ⟨k, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((F.grp l).index_dvd_card.trans (dvd_of_eq hcard))
  rw [he]
  apply pow_dvd_pow
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    by_contra! h
    have hx : g ^ 2 ^ i ∈ F.grp l :=
      (pow_mem_iff_index_dvd hg (F.grp l) _).mpr (he ▸ pow_dvd_pow 2 (Nat.le_of_lt_succ h))
    exact hl.not_gt ((F.mem_iff_lt_wildDepth (pow_two_ne_one hg hcard hi)).mp hx)

theorem index_between_jumps (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ n) (hi : i < n)
    (hlo : F.jumps g i ≤ l) (hhi : l < F.jumps g (i + 1)) :
    (F.grp l).index = 2 ^ i := by
  let := F.normal l
  refine Nat.dvd_antisymm ?_ (F.jump_dvd_index hg hcard hi.le hlo)
  exact (pow_mem_iff_index_dvd hg (F.grp l) _).mp
    ((F.mem_iff_lt_wildDepth (pow_two_ne_one hg hcard hi)).mpr hhi)

theorem pow_of_jump_le (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ n) (hi : i ≤ n)
    (hl : F.jumps g i ≤ l) (hx : x ∈ F.grp l) :
    ∃ k : ℕ, (g ^ 2 ^ i) ^ k = x := by
  let := F.normal l
  obtain ⟨a, rfl⟩ := hg x
  obtain ⟨k, hk⟩ := (F.jump_dvd_index hg hcard hi hl).trans
    ((pow_mem_iff_index_dvd hg (F.grp l) _).mp hx)
  exact ⟨k, by rw [← pow_mul, ← hk]⟩

/-- The last involution is strictly deeper than any other nonidentity element. -/
theorem wildDepth_lt_last (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ n) (hn : 0 < n) (hx : x ≠ 1)
    (hτ : x ≠ g ^ 2 ^ (n - 1)) :
    F.wildDepth x < F.wildDepth (g ^ 2 ^ (n - 1)) := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    change x ≠ g ^ 2 ^ n at hτ
    change F.wildDepth x < F.jumps g (n + 1)
    by_contra! hle
    have hm := (F.mem_iff_lt_wildDepth hx).mpr
      ((F.jumps_strict hg hcard n (Nat.lt_succ_self n)).trans_le hle)
    obtain ⟨k, hk⟩ := F.pow_of_jump_le hg hcard (Nat.le_succ n) le_rfl hm
    have hs := (last_involution hg hcard).2.1
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [← two_mul, pow_mul, pow_two, hs, one_pow] at hk
      exact hx hk.symm
    · rw [pow_succ, pow_mul, pow_two, hs, one_pow, one_mul] at hk
      exact hτ hk.symm

variable [Finite G]

theorem wt_between_jumps (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ n) (hi : i < n)
    (hlo : F.jumps g i ≤ l) (hhi : l < F.jumps g (i + 1)) :
    wt (F.grp l) = 1 / 2 ^ i := by
  have hp : (Nat.card (F.grp l) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [wt, ← (F.grp l).index_mul_card, F.index_between_jumps hg hcard hi hlo hhi,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  simpa only [one_mul] using mul_div_mul_right (1 : ℝ) (2 ^ i) hp

/-- The cost is the upper break at the first power on which the character is trivial. -/
theorem cost_eq_upper_of_first_trivial (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ n) {m : ℕ} (hm : m ≤ n)
    (hlive : ∀ i < m, χ (g ^ 2 ^ i) ≠ 1) (hdead : χ (g ^ 2 ^ m) = 1) :
    F.cost χ = NormBreak.upper (F.jumps g) m := by
  let f := fun l => part (F.grp l) (∃ x ∈ F.grp l, χ x ≠ 1)
  have hsum (j : ℕ) (hj : j ≤ m) :
      ∑ l ∈ Finset.range (F.jumps g j), f l = NormBreak.upper (F.jumps g) j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hjn : j < n := lt_of_lt_of_le hj hm
      have hs := (F.jumps_strict hg hcard j hjn).le
      rw [← Finset.sum_range_add_sum_Ico f hs, ih (Nat.le_of_succ_le hj), NormBreak.upper_succ]
      congr 1
      calc
        _ = ∑ _l ∈ Finset.Ico (F.jumps g j) (F.jumps g (j + 1)), (1 : ℝ) / 2 ^ j := by
          refine Finset.sum_congr rfl ?_
          intro l hl
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hl
          have hx := (F.mem_iff_lt_wildDepth (pow_two_ne_one hg hcard hjn)).mpr hhi
          exact (ite_eq_left (show ∃ x ∈ F.grp l, χ x ≠ 1 from ⟨_, hx, hlive j hj⟩)).trans
            (F.wt_between_jumps hg hcard hjn hlo hhi)
        _ = _ := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hs, ← mul_div_assoc,
            mul_one]
  rw [← hsum m le_rfl]
  symm
  apply Finset.sum_subset (f := f) (Finset.range_mono (F.jumps_le_len g m))
  intro l _ hl
  have hle := le_of_not_gt (mt Finset.mem_range.mpr hl)
  apply ite_eq_right
  rintro ⟨x, hx, hχ⟩
  obtain ⟨k, rfl⟩ := F.pow_of_jump_le hg hcard hm hle hx
  exact hχ (by rw [map_pow, hdead, one_pow])

theorem cost_eq_upper (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ n) (hχ : Function.Injective χ) :
    F.cost χ = NormBreak.upper (F.jumps g) n := by
  refine F.cost_eq_upper_of_first_trivial hg hcard le_rfl ?_ ?_
  · intro i hi he
    exact pow_two_ne_one hg hcard hi (hχ (he.trans (map_one χ).symm))
  · rw [← hcard, pow_card_eq_one', map_one]

theorem cost_sq_eq_upper (hg : ∀ x : G, ∃ k : ℕ, g ^ k = x)
    (hcard : Nat.card G = 2 ^ n) (hχ : Function.Injective χ) :
    F.cost (χ * χ) = NormBreak.upper (F.jumps g) (n - 1) := by
  have he (i : ℕ) : (χ * χ) (g ^ 2 ^ i) = χ (g ^ 2 ^ (i + 1)) := by
    rw [MonoidHom.mul_apply, pow_succ, pow_mul, pow_two, map_mul]
  refine F.cost_eq_upper_of_first_trivial hg hcard (Nat.sub_le _ _) ?_ ?_
  · intro i hi h
    rw [he] at h
    exact pow_two_ne_one hg hcard (by omega : i + 1 < n) (hχ (h.trans (map_one χ).symm))
  · rw [he]
    obtain ⟨k, hk⟩ := pow_dvd_pow (2 : ℕ) (by omega : n ≤ n - 1 + 1)
    rw [hk, pow_mul, ← hcard, pow_card_eq_one', one_pow, map_one]

end Swan.Filtration
