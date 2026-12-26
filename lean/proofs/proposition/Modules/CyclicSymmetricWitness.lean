import CyclicAttainment

open scoped BigOperators Matrix MatrixOrder ComplexOrder

noncomputable def CB.qutritState : CB.State 3 :=
  (1/3:ℝ) • ∑ i : Fin 3, CB.branchState (D:=3) (by decide) i 2

theorem CB.qutritState_cyclic : ∀ a b : CB.Word 3,
    CB.qutritState (a ∘ CB.next) (b ∘ CB.next) = CB.qutritState a b := by
  intro a b
  have h (i : Fin 3) (a : CB.Word 3) :
      CB.branchVector (D:=3) (by decide) i 2 (a ∘ CB.next) =
        CB.branchVector (D:=3) (by decide) (CB.rotate i) 2 a := rfl
  have h' (i : Fin 3) :
      CB.branchState (D:=3) (by decide) i 2 (a ∘ CB.next) (b ∘ CB.next) =
        CB.branchState (D:=3) (by decide) (CB.rotate i) 2 a b := by
    simp only [CB.branchState, Matrix.vecMulVec_apply, Pi.star_apply,h]
  simp only [CB.qutritState,Matrix.smul_apply, Matrix.sum_apply,h']
  rw [CB.rotate.sum_comp (fun i => CB.branchState (D:=3) (by decide) i 2 a b)]

theorem CB.born_sum_state {D : ℕ} {ι : Type} [Fintype ι]
    (ρ : ι → CB.State D) (M : CB.Measurements D) (x : CB.Input) (a : CB.Output) :
    CB.born D (∑ i, ρ i) M x a = ∑ i, CB.born D (ρ i) M x a := by
  simp only [CB.born_expect,CB.expect, Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]

theorem CB.born_smul_state {D : ℕ} (ρ : CB.State D) (M : CB.Measurements D) (s : ℝ)
    (x : CB.Input) (a : CB.Output) : CB.born D (s • ρ) M x a = s*CB.born D ρ M x a := by
  simp only [CB.born_expect, CB.expect, Matrix.smul_mul,Matrix.trace_smul,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem CB.value_sum_state {D : ℕ} {ι : Type} [Fintype ι] (ρ : ι → CB.State D) (M : CB.Measurements D) :
    CB.value CB.beta D (∑ i, ρ i) M = ∑ i, CB.value CB.beta D (ρ i) M := by
  unfold CB.value
  simp_rw [CB.born_sum_state, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset CB.Output)) (t := (Finset.univ : Finset ι))]
  exact Finset.sum_comm

theorem CB.value_smul_state {D : ℕ} (ρ : CB.State D) (M : CB.Measurements D) (s : ℝ) :
    CB.value CB.beta D (s • ρ) M = s * CB.value CB.beta D ρ M := by
  unfold CB.value
  simp_rw [CB.born_smul_state]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem CB.qutrit_attainment :
    ∃ (ρ : CB.State 3) (M : CB.Measurements 3),
      CB.valid 3 ρ M ∧ CB.cyclic 3 ρ M ∧ CB.value CB.beta 3 ρ M = 1 := by
  let M := CB.witnessM 3 (fun _ => CB.qutritHerald)
  have hp : CB.positive (CB.Word 3) CB.qutritState := by
    rw [CB.positive_iff]
    have h : 0 ≤ ∑ i : Fin 3, CB.branchState (D:=3) (by decide) i 2 :=
      Finset.sum_nonneg (fun i _ => (CB.positive_iff.mp (CB.branchState_pos _ i 2)).nonneg)
    apply Matrix.nonneg_iff_posSemidef.mp
    exact smul_nonneg (by norm_num : (0:ℝ) ≤ 1/3) h
  have ht : (∑ a, CB.qutritState a a) = 1 := by
    change Matrix.trace CB.qutritState = 1
    simp only [CB.qutritState, Matrix.trace_smul, Matrix.trace_sum]
    have ht' (i : Fin 3) : Matrix.trace (CB.branchState (D:=3) (by decide) i 2) = 1 :=
      CB.branchState_trace _ _ _
    simp only [ht',Fin.sum_univ_three,Complex.real_smul]
    norm_num
  have hv : CB.valid 3 CB.qutritState M := CB.witness_valid (Or.inr rfl) hp ht
    (fun i => (CB.qutrit_branch_valid i).2.2.1 i 2 1)
    (fun i => (CB.qutrit_branch_valid i).2.2.1 i 2 0)
  refine ⟨CB.qutritState,M,hv,⟨CB.qutritState_cyclic,fun _ _ _ _ => rfl⟩,?_⟩
  rw [CB.qutritState,CB.value_smul_state,CB.value_sum_state]
  change (1/3:ℝ)* (∑ i : Fin 3, CB.value CB.beta 3 (CB.branchState (D:=3) (by decide) i 2)
    (CB.witnessM 3 (fun _ => CB.qutritHerald))) = 1
  simp only [CB.qutrit_branch_score,Fin.sum_univ_three]
  norm_num
