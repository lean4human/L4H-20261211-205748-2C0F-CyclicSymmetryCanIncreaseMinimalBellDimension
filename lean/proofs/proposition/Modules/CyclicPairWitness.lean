import CyclicBorn

open scoped BigOperators Matrix Kronecker ComplexOrder

def CB.pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]
def CB.pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]

noncomputable def CB.pairRaw (u : ℝ) (a : Fin 2 × Fin 2) : ℝ :=
  if a.1 = a.2 then (if a.1 = 0 then 1 else -1) else u

noncomputable def CB.pairVector (a : Fin 2 × Fin 2) : ℂ :=
  (CB.pairRaw (Real.sqrt 2-1) a / Real.sqrt (2*(1+(Real.sqrt 2-1)^2)) : ℝ)

theorem CB.pairVector_swap (a b : Fin 2) :
    CB.pairVector (a,b) = CB.pairVector (b,a) := by fin_cases a <;> fin_cases b <;> rfl

theorem CB.pairVector_unit : (∑ a : Fin 2 × Fin 2, star (CB.pairVector a) * CB.pairVector a) = 1 := by
  let t := Real.sqrt 2-1
  let s := Real.sqrt (2*(1+t^2))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s^2 = 2*(1+t^2) := Real.sq_sqrt (by positivity)
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, CB.pairVector, CB.pairRaw, Complex.star_def, Complex.conj_ofReal]
  change ((1/s : ℝ):ℂ)*((1/s:ℝ):ℂ) + ((t/s:ℝ):ℂ)*((t/s:ℝ):ℂ) +
    (((t/s:ℝ):ℂ)*((t/s:ℝ):ℂ) + ((-1/s:ℝ):ℂ)*((-1/s:ℝ):ℂ)) = 1
  have h : (1/s)*(1/s) + (t/s)*(t/s) + ((t/s)*(t/s) + (-1/s)*(-1/s)) = 1 := by
    field_simp
    linarith only [hs2]
  exact_mod_cast h

theorem CB.pairVector_chsh :
    CB.chsh CB.pauliZ CB.pauliX CB.pauliZ CB.pauliX *ᵥ CB.pairVector =
      ((2*Real.sqrt 2 : ℝ) : ℂ) • CB.pairVector := by
  let t := Real.sqrt 2
  let s := Real.sqrt (2*(1+(t-1)^2))
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : t^2 = 2 := Real.sq_sqrt (by norm_num)
  have hraw (a : Fin 2 × Fin 2) : CB.pairVector a = (CB.pairRaw (t-1) a : ℂ) / (s:ℂ) := by
    simp [t,s,CB.pairVector]
  ext ⟨a,b⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    CB.chsh, Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply, Pi.smul_apply,
    smul_eq_mul, hraw]
  have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have htC : (t:ℂ)^2 = 2 := by exact_mod_cast ht
  have he : (Real.sqrt 2 : ℂ) = (t:ℂ) := rfl

  fin_cases a <;> fin_cases b <;>
    norm_num [CB.pauliZ,CB.pauliX,CB.pairRaw, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.of_apply, Fin.zero_eta, Fin.mk_one] <;>
      field_simp
  all_goals rw [he]
  all_goals ring_nf
  all_goals rw [htC]
  all_goals norm_num
  all_goals ring
