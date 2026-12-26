import CyclicCoefficientBridge

open scoped BigOperators Matrix Kronecker

theorem CB.pair_born {D : ℕ} (ρ : CB.State D) (M : CB.Measurements D)
    (i : Fin 3) (p : Fin 2 × Fin 2) (b : Fin 2 × Fin 2) :
    CB.born D ρ M (CB.inRole i 2 (CB.activeSetting p.1) (CB.activeSetting p.2))
      (CB.inRole i 1 b.1 b.2) =
    CB.expect ρ (CB.liftPair i (M i 2 1)
      (M (CB.next i) (CB.activeSetting p.1) b.1 ⊗ₖ
       M (CB.next (CB.next i)) (CB.activeSetting p.2) b.2)) := by
  rw [CB.born_expect]
  congr 1
  ext x y
  unfold CB.tensor
  rw [CB.prod_role _ i]
  simp only [CB.inRole_first,CB.inRole_second,CB.inRole_third]
  rfl

theorem CB.expect_sum {D : ℕ} {ι : Type} [Fintype ι] (ρ : CB.State D) (A : ι → CB.State D) :
    CB.expect ρ (∑ i, A i) = ∑ i, CB.expect ρ (A i) := by
  simp only [CB.expect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

theorem CB.liftPair_sum {D : ℕ} {ι : Type} [Fintype ι] (i : Fin 3)
    (E : Matrix (Fin D) (Fin D) ℂ)
    (K : ι → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    CB.liftPair i E (∑ b, K b) = ∑ b, CB.liftPair i E (K b) := by
  ext x y
  change E (x i) (y i) * (∑ b, K b) (CB.activeIndex i x) (CB.activeIndex i y) = _
  simp only [Matrix.sum_apply, Finset.mul_sum]
  rfl

theorem CB.liftPair_smul {D : ℕ} (i : Fin 3) (E : Matrix (Fin D) (Fin D) ℂ)
    (K : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (s : ℝ) :
    CB.liftPair i E (s • K) = s • CB.liftPair i E K := by
  ext x y
  change E (x i) (y i)*((s:ℂ)*K (CB.activeIndex i x) (CB.activeIndex i y)) =
    (s:ℂ)*(E (x i) (y i)*K (CB.activeIndex i x) (CB.activeIndex i y))
  ring

theorem CB.pair_distribution {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (i : Fin 3) (p : Fin 2 × Fin 2) :
    (∑ b : Fin 2 × Fin 2, CB.born D ρ M (CB.inRole i 2 (CB.activeSetting p.1) (CB.activeSetting p.2))
      (CB.inRole i 1 b.1 b.2)) = CB.expect ρ (CB.liftPair i (M i 2 1) 1) := by
  let A := M (CB.next i) (CB.activeSetting p.1)
  let B := M (CB.next (CB.next i)) (CB.activeSetting p.2)
  simp_rw [CB.pair_born]
  rw [← CB.expect_sum, ← CB.liftPair_sum]
  congr 2
  change (∑ b : Fin 2 × Fin 2, A b.1 ⊗ₖ B b.2) = _
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ← Matrix.kronecker_add, ← Matrix.add_kronecker]
  rw [CB.measure_sum h, CB.measure_sum h, Matrix.one_kronecker_one]

private theorem CB.kronecker_sub {ι κ : Type} (A : Matrix ι ι ℂ) (B C : Matrix κ κ ℂ) :
    A ⊗ₖ (B-C) = A ⊗ₖ B-A ⊗ₖ C := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  exact mul_sub _ _ _

private theorem CB.sub_kronecker {ι κ : Type} (A B : Matrix ι ι ℂ) (C : Matrix κ κ ℂ) :
    (A-B) ⊗ₖ C = A ⊗ₖ C-B ⊗ₖ C := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  exact sub_mul _ _ _

theorem CB.active_pair_sign_sum {D : ℕ} (A B : Fin 2 → Matrix (Fin D) (Fin D) ℂ) (p : Fin 2 × Fin 2) :
    (∑ b : Fin 2 × Fin 2, ((-1:ℝ)^(b.1.val+b.2.val+p.1.val*p.2.val)) •
      (A b.1 ⊗ₖ B b.2)) = ((-1:ℝ)^(p.1.val*p.2.val)) •
      ((A 0-A 1) ⊗ₖ (B 0-B 1)) := by
  rw [Fintype.sum_prod_type]
  rcases p with ⟨p,q⟩
  fin_cases p <;> fin_cases q <;>
    norm_num [Fin.sum_univ_two, CB.kronecker_sub, CB.sub_kronecker] <;> abel

theorem CB.signed_lift_expect {D : ℕ} (ρ : CB.State D) (M : CB.Measurements D) (i : Fin 3) :
    (∑ x, ∑ a, (CB.liftTerm i x a:ℝ)*CB.born D ρ M x a) =
      CB.expect ρ (CB.liftPair i (M i 2 1) (CB.chshAt M i)) := by
  rw [CB.liftSum]
  simp_rw [CB.pair_born, ← CB.expect_smul, ← CB.liftPair_smul, ← CB.expect_sum, ← CB.liftPair_sum]
  congr 2
  simp_rw [CB.active_pair_sign_sum]
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, CB.chshAt, CB.chsh, CB.observable, CB.activeSetting]
  abel

theorem CB.herald_expect {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (i : Fin 3) :
    (∑ x, ∑ a, (CB.heraldTerm i x a:ℝ)*CB.born D ρ M x a) =
      CB.expect ρ (CB.liftPair i (M i 2 1) 1) := by
  rw [CB.heraldSum]
  exact CB.pair_distribution h i (0,0)

theorem CB.beta_decompose {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) :
    CB.value CB.beta D ρ M = CB.joint ρ M +
      ∑ i : Fin 3, (CB.expect ρ (CB.liftPair i (M i 2 1) (CB.chshAt M i)) -
        (2*Real.sqrt 2)*CB.expect ρ (CB.liftPair i (M i 2 1) 1)) := by
  unfold CB.value CB.beta
  simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_mul,mul_assoc, ← Finset.mul_sum]
  rw [CB.joint_coeff]
  have hL : (∑ x : CB.Input, ∑ a : CB.Output, ∑ i : Fin 3,
      (CB.liftTerm i x a:ℝ)*CB.born D ρ M x a) =
      ∑ i : Fin 3, CB.expect ρ (CB.liftPair i (M i 2 1) (CB.chshAt M i)) := by
    calc
      _ = ∑ i : Fin 3, ∑ x : CB.Input, ∑ a : CB.Output,
          (CB.liftTerm i x a:ℝ)*CB.born D ρ M x a := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset CB.Output))
          (t := (Finset.univ : Finset (Fin 3)))]
        exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun i _ => CB.signed_lift_expect ρ M i)
  have hH : (∑ x : CB.Input, ∑ a : CB.Output, ∑ i : Fin 3,
      (CB.heraldTerm i x a:ℝ)*CB.born D ρ M x a) =
      ∑ i : Fin 3, CB.expect ρ (CB.liftPair i (M i 2 1) 1) := by
    calc
      _ = ∑ i : Fin 3, ∑ x : CB.Input, ∑ a : CB.Output,
          (CB.heraldTerm i x a:ℝ)*CB.born D ρ M x a := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset CB.Output))
          (t := (Finset.univ : Finset (Fin 3)))]
        exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun i _ => CB.herald_expect h i)
  rw [hL,hH]
  ring

theorem CB.beta_upper {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D} (h : CB.valid D ρ M) :
    CB.value CB.beta D ρ M ≤ 1 := by
  rw [CB.beta_decompose h]
  exact (add_le_of_nonpos_right (Finset.sum_nonpos (fun i _ =>
    sub_nonpos.mpr (CB.lifted_score_le h i)))).trans (CB.joint_le h)
