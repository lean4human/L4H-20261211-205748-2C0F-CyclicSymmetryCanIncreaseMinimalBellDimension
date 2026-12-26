import CyclicWitnessMeasurements

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix

def CB.qubitIndex {D : ℕ} (hD : 2 ≤ D) : Fin 2 ↪ Fin D where
  toFun := fun a => ⟨a.val,lt_of_lt_of_le a.isLt hD⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun a : Fin D => a.val) h)

def CB.branchIndex {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D) :
    (Fin 2 × Fin 2) ↪ CB.Word D where
  toFun a := CB.inRole i flag (CB.qubitIndex hD a.1) (CB.qubitIndex hD a.2)
  inj' := by
    intro a b h
    apply Prod.ext
    · apply (CB.qubitIndex hD).injective
      simpa only [CB.inRole_second] using congrFun h (CB.next i)
    · apply (CB.qubitIndex hD).injective
      simpa only [CB.inRole_third] using congrFun h (CB.next (CB.next i))

noncomputable def CB.branchVector {D : ℕ} (_hD : 2 ≤ D) (i : Fin 3) (flag : Fin D) : CB.Word D → ℂ :=
  fun a => if ha : a i = flag ∧ (a (CB.next i)).val < 2 ∧ (a (CB.next (CB.next i))).val < 2 then
    CB.pairVector (⟨(a (CB.next i)).val,ha.2.1⟩,⟨(a (CB.next (CB.next i))).val,ha.2.2⟩)
  else 0

theorem CB.branchVector_on {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D) (a : Fin 2 × Fin 2) :
    CB.branchVector hD i flag (CB.branchIndex hD i flag a) = CB.pairVector a := by
  change CB.branchVector hD i flag (CB.inRole i flag (CB.qubitIndex hD a.1) (CB.qubitIndex hD a.2)) = _
  unfold CB.branchVector
  simp only [CB.inRole_first,CB.inRole_second,CB.inRole_third,true_and]
  rw [dite_eq_left (show (CB.qubitIndex hD a.1).val < 2 ∧ (CB.qubitIndex hD a.2).val < 2
    from ⟨a.1.isLt,a.2.isLt⟩)]
  rfl

theorem CB.branchVector_off {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D)
    (a : CB.Word D) (ha : a ∉ Finset.univ.map (CB.branchIndex hD i flag)) :
    CB.branchVector hD i flag a = 0 := by
  unfold CB.branchVector
  rw [dite_eq_right]
  intro h
  apply ha
  let b : Fin 2 × Fin 2 :=
    (⟨(a (CB.next i)).val,h.2.1⟩,⟨(a (CB.next (CB.next i))).val,h.2.2⟩)
  apply Finset.mem_map.mpr
  refine ⟨b,Finset.mem_univ _,?_⟩
  change CB.inRole i flag (a (CB.next i)) (a (CB.next (CB.next i))) = a
  rw [← h.1,CB.inRole_ext]

theorem CB.branch_sum {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D)
    (F : CB.Word D → ℂ → ℂ) (hf : ∀ a, F a 0 = 0) :
    (∑ a, F a (CB.branchVector hD i flag a)) =
      ∑ b : Fin 2 × Fin 2, F (CB.branchIndex hD i flag b) (CB.pairVector b) := by
  classical
  let s := Finset.univ.map (CB.branchIndex hD i flag)
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun a _ ha => ?_)]
  · rw [show s = Finset.univ.map (CB.branchIndex hD i flag) from rfl, Finset.sum_map]
    simp only [CB.branchVector_on]
  · rw [CB.branchVector_off hD i flag a ha, hf]

noncomputable def CB.branchState {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D) : CB.State D :=
  Matrix.vecMulVec (CB.branchVector hD i flag) (star (CB.branchVector hD i flag))

theorem CB.branchState_pos {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D) :
    CB.positive (CB.Word D) (CB.branchState hD i flag) := CB.rankOne_pos _

theorem CB.branchState_trace {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D) :
    (∑ a, CB.branchState hD i flag a a) = 1 := by
  unfold CB.branchState
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  simp_rw [mul_comm (CB.branchVector hD i flag _) (star (CB.branchVector hD i flag _))]
  rw [CB.branch_sum (F := fun _ z => star z*z) hD i flag (by simp)]
  exact CB.pairVector_unit

theorem CB.branch_expect {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D) (F : CB.State D) :
    CB.expect (CB.branchState hD i flag) F =
      (∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
        star (CB.pairVector a)*F (CB.branchIndex hD i flag a) (CB.branchIndex hD i flag b)*
          CB.pairVector b).re := by
  unfold CB.expect Matrix.trace CB.branchState
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec_apply,Pi.star_apply]
  congr 1
  rw [Finset.sum_comm]
  have haux (a b : CB.Word D) :
    CB.branchVector hD i flag b * star (CB.branchVector hD i flag a) * F a b =
      star (CB.branchVector hD i flag a) * F a b * CB.branchVector hD i flag b := by ring
  simp_rw [haux]
  rw [CB.branch_sum hD i flag
    (fun a z => ∑ b, star z * F a b * CB.branchVector hD i flag b) (by simp)]
  apply Finset.sum_congr rfl
  intro a _
  exact CB.branch_sum hD i flag _ (by simp)

theorem CB.branch_expect_if_zero {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D) (F : CB.State D)
    (h : ∀ a b : Fin 2 × Fin 2, F (CB.branchIndex hD i flag a) (CB.branchIndex hD i flag b) = 0) :
    CB.expect (CB.branchState hD i flag) F = 0 := by
  rw [CB.branch_expect]
  simp only [h,mul_zero,zero_mul,Finset.sum_const_zero,Complex.zero_re]

theorem CB.branch_expect_one {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D) (F : CB.State D)
    (h : ∀ a b : Fin 2 × Fin 2, F (CB.branchIndex hD i flag a) (CB.branchIndex hD i flag b) =
      (if a=b then 1 else 0)) : CB.expect (CB.branchState hD i flag) F = 1 := by
  rw [CB.branch_expect]
  simp_rw [h, mul_ite, ite_mul, mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [CB.pairVector_unit,Complex.one_re]

theorem CB.branch_expect_chsh {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D) (F : CB.State D)
    (h : ∀ a b : Fin 2 × Fin 2, F (CB.branchIndex hD i flag a) (CB.branchIndex hD i flag b) =
      CB.chsh CB.pauliZ CB.pauliX CB.pauliZ CB.pauliX a b) :
    CB.expect (CB.branchState hD i flag) F = 2*Real.sqrt 2 := by
  rw [CB.branch_expect]
  simp_rw [h,mul_assoc,← Finset.mul_sum]
  have he (a : Fin 2 × Fin 2) : (∑ b, CB.chsh CB.pauliZ CB.pauliX CB.pauliZ CB.pauliX a b * CB.pairVector b) =
      ((2*Real.sqrt 2 : ℝ):ℂ)*CB.pairVector a := congrFun CB.pairVector_chsh a
  simp_rw [he]
  have he' : (∑ a : Fin 2 × Fin 2, star (CB.pairVector a)*(((2*Real.sqrt 2:ℝ):ℂ)*CB.pairVector a)) =
     ((2*Real.sqrt 2:ℝ):ℂ)*(∑ a,star (CB.pairVector a)*CB.pairVector a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [he',CB.pairVector_unit,mul_one,Complex.ofReal_re]
