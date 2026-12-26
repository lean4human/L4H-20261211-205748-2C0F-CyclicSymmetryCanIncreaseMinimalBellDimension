import CyclicQubitExclusion

open scoped BigOperators Matrix ComplexOrder

private theorem CB.equal_halves {ρ : CB.State 2} {M : CB.Measurements 2}
    (h : CB.valid 2 ρ M) (hval : CB.value CB.beta 2 ρ M = 1) :
    CB.joint ρ M = 1 ∧ ∀ i : Fin 3,
      CB.expect ρ (CB.liftPair i (M i 2 1) (CB.chshAt M i)) =
        (2*Real.sqrt 2)*CB.expect ρ (CB.liftPair i (M i 2 1) 1) := by
  let F (i : Fin 3) :=
    CB.expect ρ (CB.liftPair i (M i 2 1) (CB.chshAt M i)) -
      (2*Real.sqrt 2)*CB.expect ρ (CB.liftPair i (M i 2 1) 1)
  rw [CB.beta_decompose h] at hval
  change CB.joint ρ M + ∑ i, F i = 1 at hval
  have hF (i : Fin 3) : F i ≤ 0 := sub_nonpos.mpr (CB.lifted_score_le h i)
  have hsum : (∑ i, F i) ≤ 0 := Finset.sum_nonpos (fun i _ => hF i)
  have hJ := CB.joint_le h
  have hJ' : CB.joint ρ M = 1 := by linarith
  have hz : (∑ i, -F i) = 0 := by
    rw [Finset.sum_neg_distrib]
    linarith
  refine ⟨hJ',fun i => ?_⟩
  have h' := Finset.single_le_sum (f := fun i => -F i)
    (fun j _ => neg_nonneg.mpr (hF j)) (Finset.mem_univ i)
  rw [hz] at h'
  exact sub_eq_zero.mp (le_antisymm (hF i) (neg_nonpos.mp h'))

theorem CB.common_qubit_strict {ρ : CB.State 2} {M : CB.Measurements 2}
    (h : CB.valid 2 ρ M) (hM : ∀ p q x a, M p x a=M q x a) :
    CB.value CB.beta 2 ρ M < 1 := by
  refine lt_of_le_of_ne (CB.beta_upper h) ?_
  intro hval
  let E := M 0 2 1
  have hp : E.PosSemidef := CB.positive_iff.mp (h.2.2.1 0 2 1)
  let U := hp.isHermitian.eigenvectorUnitary
  let eig := hp.isHermitian.eigenvalues
  let P := CB.rebasisState U ρ
  let Q := CB.rebasisM U M
  have hPQ := CB.rebasis_valid U h
  have hval' : CB.value CB.beta 2 P Q = 1 := (CB.rebasis_value U ρ M).trans hval
  have hE (i : Fin 3) : Q i 2 1 = Matrix.diagonal (fun j => (eig j:ℂ)) := by
    change (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * M i 2 1 * U = _
    rw [hM i 0 2 1]
    change (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * E * U = _
    have he := hp.isHermitian.spectral_theorem
    change E = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun j => (eig j:ℂ))) at he
    rw [he, Unitary.conjStarAlgAut_apply,← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul, Matrix.mul_assoc,
      Unitary.coe_star_mul_self, mul_one]
  obtain ⟨hj, ha⟩ := CB.equal_halves hPQ hval'
  let H (i : Fin 3) := CB.expect P (CB.liftPair i (Q i 2 1) 1)
  have hh : 1 ≤ ∑ i, H i := by
    rw [← hj]
    exact CB.joint_le_herald_sum hPQ
  have hex : ∃ i, 0 < H i := by
    by_contra! he
    have hsum : (∑ i,H i) ≤ 0 := Finset.sum_nonpos (fun j _ => he j)
    linarith
  obtain ⟨i,hi⟩ := hex
  have heig : ∃ k, 0 < eig k := by
    by_contra! he
    have hz (k : Fin 2) : eig k = 0 :=
      le_antisymm (he k) (hp.eigenvalues_nonneg k)
    have hz' : Q i 2 1 = 0 := by simp only [hE,hz,Complex.ofReal_zero,Matrix.diagonal_zero]
    have hzero : CB.liftPair i (Q i 2 1) 1 = 0 := by
      rw [hz']
      ext a b
      change (0:ℂ)*_ = 0
      exact zero_mul _
    dsimp [H] at hi
    rw [hzero] at hi
    simp [CB.expect] at hi
  obtain ⟨k,hk⟩ := heig
  have hL := CB.diagonal_qubit_branch_bound hPQ hj hE hk i
  rw [ha i] at hL
  change (2*Real.sqrt 2)*H i ≤ 2*H i at hL
  have hsq : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  nlinarith only [hL,mul_pos (sub_pos.mpr hsq) hi]

theorem CB.cyclic_qubit_strict {ρ : CB.State 2} {M : CB.Measurements 2}
    (h : CB.valid 2 ρ M) (hc : CB.cyclic 2 ρ M) : CB.value CB.beta 2 ρ M < 1 :=
  CB.common_qubit_strict h hc.2
