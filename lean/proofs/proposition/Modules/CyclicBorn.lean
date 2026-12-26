import CyclicCHSH

open scoped BigOperators Matrix Kronecker ComplexOrder

def CB.tripleIndex {ι : Type} : (Fin 3 → ι) ≃ (ι × (ι × ι)) where
  toFun x := (x 0,x 1,x 2)
  invFun x := ![x.1,x.2.1,x.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := rfl

def CB.tensor (D : ℕ) (A : Fin 3 → Matrix (Fin D) (Fin D) ℂ) : CB.State D :=
  fun i j => ∏ p : Fin 3, A p (i p) (j p)

theorem CB.tensor_pos {D : ℕ} (A : Fin 3 → Matrix (Fin D) (Fin D) ℂ)
    (h : ∀ p, (A p).PosSemidef) : (CB.tensor D A).PosSemidef := by
  have hp := ((h 0).kronecker ((h 1).kronecker (h 2))).submatrix CB.tripleIndex
  have he : CB.tensor D A =
    (A 0 ⊗ₖ (A 1 ⊗ₖ A 2)).submatrix CB.tripleIndex CB.tripleIndex := by
    ext i j
    change (∏ p : Fin 3, A p (i p) (j p)) = A 0 (i 0) (j 0)*(A 1 (i 1) (j 1)*A 2 (i 2) (j 2))
    rw [Fin.prod_univ_three]
    exact mul_assoc _ _ _

  rwa [← he] at hp

noncomputable def CB.expect {D : ℕ} (ρ : CB.State D) (T : CB.State D) : ℝ :=
  (Matrix.trace (ρ*T)).re

theorem CB.born_expect (D : ℕ) (ρ : CB.State D) (M : CB.Measurements D) (x : CB.Input) (a : CB.Output) :
    CB.born D ρ M x a = CB.expect ρ (CB.tensor D (fun p => M p (x p) (a p))) := rfl

theorem CB.born_nonneg {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (x : CB.Input) (a : CB.Output) : 0 ≤ CB.born D ρ M x a := by
  rw [CB.born_expect]
  exact CB.pos_trace_pair (CB.positive_iff.mp h.1)
    (CB.tensor_pos _ fun p => CB.positive_iff.mp (h.2.2.1 p (x p) (a p)))

theorem CB.born_sum {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (h : CB.valid D ρ M) (x : CB.Input) : ∑ a, CB.born D ρ M x a = 1 := by
  classical
  have hs : (∑ a : CB.Output, ∑ i : CB.Word D, ∑ j : CB.Word D,
    ρ i j * ∏ p : Fin 3, M p (x p) (a p) (j p) (i p)) = 1 := by
    rw [Finset.sum_comm]
    have hswap (i : CB.Word D) : (∑ a : CB.Output, ∑ j : CB.Word D,
        ρ i j * ∏ p : Fin 3, M p (x p) (a p) (j p) (i p)) =
        ∑ j : CB.Word D, ∑ a : CB.Output, ρ i j * ∏ p : Fin 3, M p (x p) (a p) (j p) (i p) :=
      Finset.sum_comm
    simp_rw [hswap]
    have hprod (i j : CB.Word D) : (∑ a : CB.Output, ρ i j * ∏ p : Fin 3, M p (x p) (a p) (j p) (i p)) =
        if j=i then ρ i j else 0 := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun p (a : Fin 2) => M p (x p) a (j p) (i p))]
      simp_rw [h.2.2.2]
      by_cases he : j=i
      · subst j
        simp
      · have hn : ∃ p : Fin 3, j p ≠ i p := by
          by_contra! hh
          exact he (funext hh)
        obtain ⟨p,hp⟩ := hn
        rw [ite_eq_right he, Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp),mul_zero]
    simp_rw [hprod, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h.2.1
  simpa only [CB.born, Complex.re_sum, Complex.one_re] using congrArg Complex.re hs
