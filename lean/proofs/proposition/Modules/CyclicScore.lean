import CyclicBorn

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix

def CB.activeIndex {D : ℕ} (i : Fin 3) (v : CB.Word D) : Fin D × Fin D :=
  (v (CB.next i),v (CB.next (CB.next i)))

def CB.roleIndex {D : ℕ} (i : Fin 3) (v : CB.Word D) : Fin D × (Fin D × Fin D) :=
  (v i,CB.activeIndex i v)

noncomputable def CB.liftPair {D : ℕ} (i : Fin 3)
    (E : Matrix (Fin D) (Fin D) ℂ) (A : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) : CB.State D :=
  (E ⊗ₖ A).submatrix (CB.roleIndex i) (CB.roleIndex i)

noncomputable def CB.observable {D : ℕ} (M : CB.Measurements D) (i x : Fin 3) :
    Matrix (Fin D) (Fin D) ℂ := M i x 0-M i x 1

noncomputable def CB.chshAt {D : ℕ} (M : CB.Measurements D) (i : Fin 3) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  CB.chsh (CB.observable M (CB.next i) 0) (CB.observable M (CB.next i) 1)
    (CB.observable M (CB.next (CB.next i)) 0) (CB.observable M (CB.next (CB.next i)) 1)

theorem CB.prod_role {R : Type} [CommMonoid R] (f : Fin 3 → R) (i : Fin 3) :
    (∏ p, f p) = f i * (f (CB.next i) * f (CB.next (CB.next i))) := by
  rw [Fin.prod_univ_three]
  fin_cases i
  · change f 0 * f 1 * f 2 = f 0 * (f 1 * f 2)
    exact mul_assoc _ _ _
  · change f 0 * f 1 * f 2 = f 1 * (f 2 * f 0)
    ac_rfl
  · change f 0 * f 1 * f 2 = f 2 * (f 0 * f 1)
    ac_rfl

theorem CB.measure_sum {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (p x : Fin 3) : M p x 0+M p x 1 = 1 := by
  ext i j
  have h' := h.2.2.2 p x i j
  rwa [Fin.sum_univ_two] at h'

theorem CB.observable_herm {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (i x : Fin 3) : (CB.observable M i x).IsHermitian :=
  (CB.positive_iff.mp (h.2.2.1 i x 0)).isHermitian.sub
    (CB.positive_iff.mp (h.2.2.1 i x 1)).isHermitian

theorem CB.observable_defect {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (i x : Fin 3) : (1-(CB.observable M i x)^2).PosSemidef :=
  CB.contraction_defect (CB.positive_iff.mp (h.2.2.1 i x 0))
    (CB.positive_iff.mp (h.2.2.1 i x 1)) (CB.measure_sum h i x)

theorem CB.chshAt_bound {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (i : Fin 3) :
    ((2*Real.sqrt 2) • (1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) - CB.chshAt M i).PosSemidef :=
  CB.chsh_bound (CB.observable_herm h _ _) (CB.observable_herm h _ _)
    (CB.observable_herm h _ _) (CB.observable_herm h _ _)
    (CB.observable_defect h _ _) (CB.observable_defect h _ _)
    (CB.observable_defect h _ _) (CB.observable_defect h _ _)

theorem CB.liftPair_pos {D : ℕ} (i : Fin 3)
    {E : Matrix (Fin D) (Fin D) ℂ} {K : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    (hE : E.PosSemidef) (hK : K.PosSemidef) : (CB.liftPair i E K).PosSemidef :=
  (hE.kronecker hK).submatrix (CB.roleIndex i)

theorem CB.expect_sub {D : ℕ} (ρ A B : CB.State D) :
    CB.expect ρ (A-B) = CB.expect ρ A-CB.expect ρ B := by
  simp only [CB.expect, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

theorem CB.expect_smul {D : ℕ} (ρ A : CB.State D) (s : ℝ) :
    CB.expect ρ (s • A) = s*CB.expect ρ A := by
  simp only [CB.expect, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem CB.liftPair_sub_smul {D : ℕ} (i : Fin 3) (E : Matrix (Fin D) (Fin D) ℂ)
    (K L : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (s : ℝ) :
    CB.liftPair i E (s • K-L) = s • CB.liftPair i E K-CB.liftPair i E L := by
  ext x y
  change E (x i) (y i) * ((s * K (CB.activeIndex i x) (CB.activeIndex i y) : ℂ) -
    L (CB.activeIndex i x) (CB.activeIndex i y)) = _
  change _ = (s:ℂ)*(E (x i) (y i)*K (CB.activeIndex i x) (CB.activeIndex i y)) -
    E (x i) (y i)*L (CB.activeIndex i x) (CB.activeIndex i y)
  ring

theorem CB.lifted_score_le {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (i : Fin 3) :
    CB.expect ρ (CB.liftPair i (M i 2 1) (CB.chshAt M i)) ≤
      (2*Real.sqrt 2)*CB.expect ρ (CB.liftPair i (M i 2 1) 1) := by
  have hp := CB.pos_trace_pair (CB.positive_iff.mp h.1)
    (CB.liftPair_pos i (CB.positive_iff.mp (h.2.2.1 i 2 1)) (CB.chshAt_bound h i))
  change 0 ≤ CB.expect ρ _ at hp
  rw [CB.liftPair_sub_smul, CB.expect_sub, CB.expect_smul] at hp
  exact sub_nonneg.mp hp
