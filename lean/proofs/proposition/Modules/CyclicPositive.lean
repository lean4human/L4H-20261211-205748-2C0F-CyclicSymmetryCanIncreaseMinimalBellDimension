import CyclicBellModel

open scoped BigOperators Matrix ComplexOrder

theorem CB.positive_iff {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} :
    CB.positive ι A ↔ A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have he (v : ι → ℂ) : star v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, star (v i) * A i j * v j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have hh : (∀ i j, A i j = star (A j i)) ↔ A.IsHermitian :=
    ⟨fun h => Matrix.ext fun i j => (h i j).symm, fun h i j => (h.apply i j).symm⟩
  refine ⟨fun h => ⟨hh.mp h.1, fun v => ?_⟩, fun h => ⟨hh.mpr h.1, fun v => ?_⟩⟩
  · rw [Complex.nonneg_iff,he]
    refine ⟨h.2 v, ?_⟩
    let q := ∑ i, ∑ j, star (v i) * A i j * v j
    have hc : star q = q := by
      simp only [q, star_sum, star_mul, star_star]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← h.1 i j]
      ring
    have hc' := congrArg Complex.im hc
    rw [Complex.star_def, Complex.conj_im] at hc'
    linarith
  · have hp := h.2 v
    rw [Complex.nonneg_iff,he] at hp
    exact hp.1

theorem CB.pos_trace_pair {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A*B)).re := by
  open scoped MatrixOrder in
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hS, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm (Sᴴ)]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same S).trace_nonneg).1

theorem CB.row_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) (hi : A i i = 0) :
    ∀ j, A j i = 0 ∧ A i j = 0 := by
  let e : ι → ℂ := Pi.single i 1
  have hey : e = (fun j => if j=i then 1 else 0) := by ext j; simp [e,Pi.single_apply]
  have hvec (j : ι) : (A *ᵥ e) j = A j i := by
    rw [hey]
    simp [Matrix.mulVec, dotProduct, mul_ite]
  have hdiag : star e ⬝ᵥ (A *ᵥ e) = A i i := by
    simp_rw [dotProduct, hvec]
    simp only [hey, Pi.star_apply, apply_ite star, star_one, star_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcol := (hA.dotProduct_mulVec_zero_iff (x := e)).mp (hdiag.trans hi)
  intro j
  have h' : A j i = 0 := (hvec j).symm.trans (congrFun hcol j)
  exact ⟨h', by rw [← hA.isHermitian.apply i j, h', star_zero]⟩

theorem CB.rankOne_pos {ι : Type} [Fintype ι] (v : ι → ℂ) :
    CB.positive ι (Matrix.vecMulVec v (star v)) :=
  CB.positive_iff.mpr (Matrix.posSemidef_vecMulVec_self_star v)
