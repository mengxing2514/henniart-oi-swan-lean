module

public import Swan.Forms

/-!
The Frobenius–Schur formula via the trace of transposition on invariant forms.
We average the pullbacks of the transpose, so no duality convention is needed.
-/

@[expose] public section

noncomputable section
namespace Swan

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

private def formPair (v w : V) : (V →ₗ[ℂ] V →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.applyₗ w).comp (LinearMap.applyₗ v)

private theorem formPair_apply (v w : V) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) :
    formPair v w B = B v w := rfl

/-- Pull both variables of the transposed bilinear form back along `A`. -/
def pullFlip (A : Module.End ℂ V) : Module.End ℂ (V →ₗ[ℂ] V →ₗ[ℂ] ℂ) where
  toFun B := B.flip.compl₁₂ A A
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp] theorem pullFlip_apply (A : Module.End ℂ V) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (v w : V) :
    pullFlip A B v w = B (A w) (A v) := rfl

/-- In the rank one expansion the diagonal term at (i, j) is Aᵢⱼ Aⱼᵢ. -/
theorem trace_pullFlip [FiniteDimensional ℂ V] (A : Module.End ℂ V) :
    LinearMap.trace ℂ _ (pullFlip A) = LinearMap.trace ℂ V (A * A) := by
  classical
  let b := Module.finBasis ℂ V
  have h : pullFlip A =
      ∑ i, ∑ j, (formPair (A (b j)) (A (b i))).smulRight
        ((b.coord i).smulRight (b.coord j)) := by
    apply LinearMap.ext
    intro B
    apply LinearMap.ext_basis b b
    intro i j
    simp [LinearMap.sum_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, formPair_apply]
  rw [h, LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul]
  simp only [map_sum, LinearMap.trace_smulRight, formPair_apply,
    LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]

variable [Finite G] (ρ : Representation ℂ G V) (K : Subgroup G)

open scoped Classical in
private def averageFlip : Module.End ℂ (V →ₗ[ℂ] V →ₗ[ℂ] ℂ) :=
  letI := Fintype.ofFinite K
  (Nat.card K : ℂ)⁻¹ • ∑ g : K, pullFlip (ρ g.val)

private theorem averageFlip_mem (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) :
    averageFlip ρ K B ∈ invForms ρ K := by
  classical
  let _ := Fintype.ofFinite K
  rw [mem_invForms]
  intro h hh v w
  simp only [averageFlip, LinearMap.smul_apply, LinearMap.sum_apply, pullFlip_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (⟨h, hh⟩ : K)) _ _ (fun g => ?_)
  change B (ρ g.val (ρ h w)) (ρ g.val (ρ h v)) =
    B (ρ (g.val * h) w) (ρ (g.val * h) v)
  rw [map_mul]
  rfl

private theorem averageFlip_on_inv (B : invForms ρ K) :
    averageFlip ρ K B.val = B.val.flip := by
  classical
  let _ := Fintype.ofFinite K
  have hB := mem_invForms.mp B.property
  have hcard : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  ext v w
  simp only [averageFlip, LinearMap.smul_apply, LinearMap.sum_apply, pullFlip_apply,
    LinearMap.flip_apply, smul_eq_mul]
  conv_lhs =>
    arg 2
    enter [2, g]
    rw [hB g.val g.property]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

variable [FiniteDimensional ℂ V]

/-- The signed indicator of any subgroup restriction is its trace on invariant forms. -/
theorem avgSq_eq_trace_invFlip :
    avgSq ρ K = LinearMap.trace ℂ _ (invFlip ρ K) := by
  classical
  let _ := Fintype.ofFinite K
  let P := (averageFlip ρ K).codRestrict (invForms ρ K) (averageFlip_mem ρ K)
  have hp : P.comp (invForms ρ K).subtype = invFlip ρ K := by
    apply LinearMap.ext
    intro B
    exact Subtype.ext (averageFlip_on_inv ρ K B)
  rw [← hp]
  let _ : Module.Free ℂ (invForms ρ K) := Module.Free.of_divisionRing ℂ (invForms ρ K)
  let _ : Module.Free ℂ (V →ₗ[ℂ] V →ₗ[ℂ] ℂ) := Module.Free.of_divisionRing ℂ (V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
  have hc := LinearMap.trace_comp_comm' (R := ℂ) (M := V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (N := invForms ρ K) P (invForms ρ K).subtype
  refine Eq.trans ?_ hc
  change avgSq ρ K = LinearMap.trace ℂ _ (averageFlip ρ K)
  simp only [avgSq, averageFlip, map_smul, map_sum, trace_pullFlip, smul_eq_mul,
    Representation.character, map_mul]

variable {ρ K}

theorem avgFix_eq_zero (hf : Firm ρ K) (ha : Active ρ K) : avgFix ρ K = 0 := by
  classical
  let _ := Fintype.ofFinite K
  let _ : Invertible (Nat.card K : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let σ : Representation ℂ K V := ρ.comp K.subtype
  have hInv : σ.invariants = ⊥ := by
    apply (hf σ.invariants ?_).resolve_right
    · intro htop
      obtain ⟨g, hg, v, hgv⟩ := ha
      have h : v ∈ σ.invariants := htop.symm ▸ Submodule.mem_top
      exact hgv ((σ.mem_invariants v).mp h ⟨g, hg⟩)
    · intro g hg v hv
      have h : ρ g v = v := (σ.mem_invariants v).mp hv ⟨g, hg⟩
      exact h.symm ▸ hv
  change (Nat.card K : ℂ)⁻¹ * ∑ g : K, σ.character g = 0
  rw [σ.card_inv_mul_sum_char_eq_finrank, hInv]
  simp

/-- On an active irreducible summand there is no fixed-vector correction. -/
theorem score_eq_of_hasSign (hf : Firm ρ K) (ha : Active ρ K) {a : ℝ}
    (hs : HasSign ρ K a) : score ρ K = a := by
  rw [score, avgFix_eq_zero hf ha, sub_zero, avgSq_eq_trace_invFlip,
    trace_invFlip_of_hasSign hf hs, Complex.ofReal_re]

/-- Frobenius–Schur trichotomy on an active irreducible summand. -/
theorem score_trichotomy (hf : Firm ρ K) (ha : Active ρ K) :
    (score ρ K = 0 ∧ ∀ a, ¬ HasSign ρ K a) ∨
    (score ρ K = 1 ∧ HasSign ρ K 1) ∨
    (score ρ K = -1 ∧ HasSign ρ K (-1)) := by
  rcases trace_invFlip_cases hf with ht | ⟨a, hpm, hs, _⟩
  · have hz : score ρ K = 0 := by
      rw [score, avgFix_eq_zero hf ha, sub_zero, avgSq_eq_trace_invFlip, ht]
      rfl
    refine Or.inl ⟨hz, ?_⟩
    intro a hs
    have h := hz.symm.trans (score_eq_of_hasSign hf ha hs)
    rcases sign_eq_one_or_neg_one hs with hpm | hpm
    · exact zero_ne_one (h.trans hpm)
    · exact neg_ne_zero.mpr one_ne_zero (h.trans hpm).symm
  · rcases hpm with rfl | rfl
    · exact .inr (.inl ⟨score_eq_of_hasSign hf ha hs, hs⟩)
    · exact .inr (.inr ⟨score_eq_of_hasSign hf ha hs, hs⟩)

end Swan

