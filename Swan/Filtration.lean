module

public import Swan.Weights

/-!
A finite descending filtration, extended by the trivial subgroup.
Pulling it back along an embedding preserves the layer conditions.
-/

@[expose] public section

namespace Swan

variable {G J : Type*} [Group G] [Group J]

structure Filtration (G : Type*) [Group G] where
  len : ℕ
  grp : ℕ → Subgroup G
  first : grp 0 = ⊤
  last : ∀ i, len ≤ i → grp i = ⊥
  layer : ∀ i, Layer (grp i) (grp (i + 1))

theorem Layer.comap {K N : Subgroup G} (h : Layer K N) (f : J →* G) :
    Layer (K.comap f) (N.comap f) where
  nested := fun _ hx => h.nested hx
  comm := by
    intro g k hk
    rw [Subgroup.mem_comap, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact h.comm (f g) (f k) hk
  sq := by
    intro k hk
    rw [Subgroup.mem_comap, map_mul]
    exact h.sq (f k) hk
  normalK := h.normalK.comap f
  normalN := h.normalN.comap f

namespace Filtration

variable (F : Filtration G)

def pull (f : J →* G) (hf : Function.Injective f) : Filtration J where
  len := F.len
  grp i := (F.grp i).comap f
  first := by rw [F.first, Subgroup.comap_top]
  last i hi := by rw [F.last i hi, MonoidHom.comap_bot, MonoidHom.ker_eq_bot_iff]; exact hf
  layer i := (F.layer i).comap f

def sub (H : Subgroup G) : Filtration H := F.pull H.subtype H.subtype_injective

@[simp] theorem pull_len (f : J →* G) (hf : Function.Injective f) :
    (F.pull f hf).len = F.len := rfl

@[simp] theorem pull_grp (f : J →* G) (hf : Function.Injective f) (i : ℕ) :
    (F.pull f hf).grp i = (F.grp i).comap f := rfl

@[simp] theorem sub_len (H : Subgroup G) : (F.sub H).len = F.len := rfl

@[simp] theorem sub_grp (H : Subgroup G) (i : ℕ) :
    (F.sub H).grp i = below H (F.grp i) := rfl

theorem anti : Antitone F.grp := antitone_nat_of_succ_le fun i => (F.layer i).nested

theorem normal (i : ℕ) : (F.grp i).Normal := (F.layer i).normalK

end Filtration

theorem wt_pos (K : Subgroup G) [Finite G] : 0 < wt K :=
  div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

theorem wt_le_one (K : Subgroup G) [Finite G] : wt K ≤ 1 := by
  apply div_le_one₀ (Nat.cast_pos.mpr Nat.card_pos : (0 : ℝ) < Nat.card G) |>.mpr
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective K.subtype K.subtype_injective)

end Swan

