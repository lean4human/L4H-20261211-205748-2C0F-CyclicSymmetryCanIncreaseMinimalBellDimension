import CyclicGlobal

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix

theorem CB.scalar_chsh (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    a₀*(b₀+b₁)+a₁*(b₀-b₁) ≤ 2 := by
  have h (a b : ℝ) (ha : |a| ≤ 1) : a*b ≤ |b| := by
    calc
      _ ≤ |a*b| := le_abs_self _
      _ = |a| * |b| := abs_mul _ _
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) ha
  have h₀ := h a₀ (b₀+b₁) ha₀
  have h₁ := h a₁ (b₀-b₁) ha₁
  rw [abs_le] at hb₀ hb₁
  by_cases h₂ : 0 ≤ b₀+b₁ <;> by_cases h₃ : 0 ≤ b₀-b₁
  · rw [abs_of_nonneg h₂] at h₀; rw [abs_of_nonneg h₃] at h₁
    linarith
  · rw [abs_of_nonneg h₂] at h₀; rw [abs_of_nonpos (le_of_not_ge h₃)] at h₁
    linarith
  · rw [abs_of_nonpos (le_of_not_ge h₂)] at h₀; rw [abs_of_nonneg h₃] at h₁
    linarith
  · rw [abs_of_nonpos (le_of_not_ge h₂)] at h₀; rw [abs_of_nonpos (le_of_not_ge h₃)] at h₁
    linarith

theorem CB.herald_expect_nonneg {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (i : Fin 3) :
    0 ≤ CB.expect ρ (CB.liftPair i (M i 2 1) 1) :=
  CB.pos_trace_pair (CB.positive_iff.mp h.1)
    (CB.liftPair_pos i (CB.positive_iff.mp (h.2.2.1 i 2 1)) Matrix.PosSemidef.one)

theorem CB.herald_marginal {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (i : Fin 3) :
    CB.expect ρ (CB.liftPair i (M i 2 1) 1) =
       ∑ a : CB.Output, if a i = 1 then CB.born D ρ M (fun _ => 2) a else 0 := by
  rw [CB.sum_role_slice]
  have hp (b : Fin 2 × Fin 2) :
      CB.born D ρ M (fun _ => 2) (CB.inRole i 1 b.1 b.2) =
        CB.expect ρ (CB.liftPair i (M i 2 1) (M (CB.next i) 2 b.1 ⊗ₖ
          M (CB.next (CB.next i)) 2 b.2)) := by
    rw [CB.born_expect]
    congr 1
    ext x y
    unfold CB.tensor
    rw [CB.prod_role _ i]
    simp only [CB.inRole_first,CB.inRole_second,CB.inRole_third]
    rfl
  simp_rw [hp]
  rw [← CB.expect_sum, ← CB.liftPair_sum]
  congr 2
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ← Matrix.kronecker_add, ← Matrix.add_kronecker]
  rw [CB.measure_sum h, CB.measure_sum h, Matrix.one_kronecker_one]

theorem CB.joint_le_herald_sum {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D} (h : CB.valid D ρ M) :
    CB.joint ρ M ≤ ∑ i, CB.expect ρ (CB.liftPair i (M i 2 1) 1) := by
  unfold CB.joint
  simp_rw [CB.herald_marginal h]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : (Finset.univ.filter (fun p => a p=1)).card = 1
  · rw [ite_eq_left ha]
    have he : ∃! p, a p=1 := by
      simpa only [Finset.card_eq_one_iff_existsUnique, Finset.mem_filter,Finset.mem_univ,true_and] using ha
    obtain ⟨i,hi,_⟩ := he
    have hh := Finset.single_le_sum
      (f := fun j => if a j = 1 then CB.born D ρ M (fun _ => 2) a else 0)
      (fun j _ => by split_ifs; exact CB.born_nonneg h _ _; rfl) (Finset.mem_univ i)
    rwa [ite_eq_left hi] at hh
  · rw [ite_eq_right ha]
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact CB.born_nonneg h _ _
    · exact le_rfl

theorem CB.effect_real_diagonal {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (i x : Fin 3) (a : Fin 2) (j : Fin D) :
    0 ≤ (M i x a j j).re ∧ (M i x a j j).im = 0 := by
  have hp := Complex.nonneg_iff.mp ((CB.positive_iff.mp (h.2.2.1 i x a)).diag_nonneg (i:=j))
  exact ⟨hp.1,hp.2.symm⟩

theorem CB.observable_diagonal_interval {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (i x : Fin 3) (j : Fin D) :
    |(CB.observable M i x j j).re| ≤ 1 ∧ (CB.observable M i x j j).im = 0 := by
  have h₀ := CB.effect_real_diagonal h i x 0 j
  have h₁ := CB.effect_real_diagonal h i x 1 j
  have he := congrArg (fun A : Matrix (Fin D) (Fin D) ℂ => (A j j).re) (CB.measure_sum h i x)
  simp only [Matrix.add_apply,Complex.add_re,Matrix.one_apply_eq,Complex.one_re] at he
  simp only [CB.observable, Matrix.sub_apply,Complex.sub_re,Complex.sub_im,h₀.2,h₁.2,sub_zero,and_true]
  rw [abs_le]
  constructor <;> linarith

theorem CB.small_dim_strict (D : ℕ) (ρ : CB.State D) (M : CB.Measurements D)
    (hD : 0 < D) (hD' : D < 2) (h : CB.valid D ρ M) :
    CB.value CB.beta D ρ M < 1 := by
  have he : D = 1 := by omega
  subst D
  have hL (i : Fin 3) : CB.expect ρ (CB.liftPair i (M i 2 1) (CB.chshAt M i)) ≤
    2 * CB.expect ρ (CB.liftPair i (M i 2 1) 1) := by
    let a₀ := (CB.observable M (CB.next i) 0 0 0).re
    let a₁ := (CB.observable M (CB.next i) 1 0 0).re
    let b₀ := (CB.observable M (CB.next (CB.next i)) 0 0 0).re
    let b₁ := (CB.observable M (CB.next (CB.next i)) 1 0 0).re
    have hb := CB.scalar_chsh a₀ a₁ b₀ b₁
      (CB.observable_diagonal_interval h _ _ _).1 (CB.observable_diagonal_interval h _ _ _).1
      (CB.observable_diagonal_interval h _ _ _).1 (CB.observable_diagonal_interval h _ _ _).1
    let u : CB.Word 1 := fun _ => 0
    have hrho : ρ u u = 1 := by simpa [Fintype.sum_unique, u, Subsingleton.elim _ u] using h.2.1
    have hp (p : Fin 3) : u p = 0 := rfl
    let e := (M i 2 1 0 0).re
    have hE := CB.effect_real_diagonal h i 2 1 0
    have heval (K : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) :
        CB.expect ρ (CB.liftPair i (M i 2 1) K) = e * (K (0,0) (0,0)).re := by
      unfold CB.expect Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_unique]
      rw [show (default : CB.Word 1) = u by exact Subsingleton.elim _ _, hrho, one_mul]
      change (M i 2 1 0 0 * K (0,0) (0,0)).re = _
      simp only [Complex.mul_re, hE.2,zero_mul,sub_zero,e]
    rw [heval,heval, Matrix.one_apply_eq, Complex.one_re, mul_one]
    have hT : (CB.chshAt M i (0,0) (0,0)).re = a₀*(b₀+b₁)+a₁*(b₀-b₁) := by
      simp only [CB.chshAt, CB.chsh, Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply,
        Complex.add_re, Complex.sub_re, Complex.mul_re]
      simp only [(CB.observable_diagonal_interval h (CB.next i) 0 0).2,
        (CB.observable_diagonal_interval h (CB.next i) 1 0).2,
        (CB.observable_diagonal_interval h (CB.next (CB.next i)) 0 0).2,
        (CB.observable_diagonal_interval h (CB.next (CB.next i)) 1 0).2,
        zero_mul, sub_zero]
      dsimp [a₀,a₁,b₀,b₁]
      ring
    rw [hT]
    linarith only [mul_le_mul_of_nonneg_left hb hE.1]
  rw [CB.beta_decompose h]
  let J := CB.joint ρ M
  let H := ∑ i, CB.expect ρ (CB.liftPair i (M i 2 1) 1)
  have hJH : J ≤ H := CB.joint_le_herald_sum h
  have hJ1 : J ≤ 1 := CB.joint_le h
  have hsum : (∑ i : Fin 3, (CB.expect ρ (CB.liftPair i (M i 2 1) (CB.chshAt M i)) -
        (2*Real.sqrt 2)*CB.expect ρ (CB.liftPair i (M i 2 1) 1))) ≤
          (2-2*Real.sqrt 2)*H := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    linarith only [hL i]
  have ha : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hb : Real.sqrt 2 < 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h₂ := mul_le_mul_of_nonpos_left hJH (show 2-2*Real.sqrt 2 ≤ 0 by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hJ1 (show 0 ≤ 3-2*Real.sqrt 2 by linarith)
  change J + _ < 1
  linarith only [hsum,h₂,h₃,ha]
