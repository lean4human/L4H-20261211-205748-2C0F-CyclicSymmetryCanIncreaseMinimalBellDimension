import CyclicPairWitness
import CyclicGlobal

open scoped BigOperators Matrix ComplexOrder

def CB.blockObs (D : ℕ) (x : Fin 3) : Matrix (Fin D) (Fin D) ℂ :=
  fun a b => if x = 0 then
    (if a=b then if a.val=1 then -1 else 1 else 0)
  else if a.val < 2 ∧ b.val < 2 then
    (if a=b then 0 else 1)
  else if a=b then 1 else 0

theorem CB.blockObs_on_qubit {D : ℕ} (x : Fin 3) {a b : Fin D} (ha : a.val < 2)
    (hb : b.val < 2) :
    CB.blockObs D x a b =
      (if x=0 then CB.pauliZ else CB.pauliX) ⟨a.val,ha⟩ ⟨b.val,hb⟩ := by
  have he (a b : Fin 2) (x : Fin 3) :
      (if x=0 then (if a=b then if a.val=1 then (-1:ℂ) else 1 else 0)
       else if a=b then 0 else 1) = (if x=0 then CB.pauliZ else CB.pauliX) a b := by
    fin_cases a <;> fin_cases b <;> fin_cases x <;> rfl
  have hv : (⟨a.val,ha⟩ : Fin 2) = ⟨b.val,hb⟩ ↔ a=b :=
    ⟨fun h => Fin.ext (congrArg (fun t : Fin 2 => t.val) h),
      fun h => Fin.ext (congrArg (fun t : Fin D => t.val) h)⟩
  have hp := he ⟨a.val,ha⟩ ⟨b.val,hb⟩ x
  simpa only [CB.blockObs,ha,hb,true_and,ite_true,hv] using hp

noncomputable def CB.activeEffect (D : ℕ) (x : Fin 3) (a : Fin 2) :
    Matrix (Fin D) (Fin D) ℂ :=
  (1/2:ℝ) • (1 + (if a=0 then (1:ℝ) else -1) • CB.blockObs D x)

theorem CB.activeEffect_sum (D : ℕ) (x : Fin 3) :
    CB.activeEffect D x 0+CB.activeEffect D x 1 = 1 := by
  simp only [CB.activeEffect, ite_true, show (1:Fin 2) ≠ 0 by decide, ite_false,
    one_smul, neg_one_smul, ← smul_add]
  module

theorem CB.blockObs_herm (D : ℕ) (x : Fin 3) : (CB.blockObs D x).IsHermitian := by
  ext a b
  change star (CB.blockObs D x b a) = CB.blockObs D x a b
  by_cases h : a=b
  · subst b
    unfold CB.blockObs
    split_ifs <;> simp
  · simp [CB.blockObs,h,Ne.symm h,and_comm,apply_ite star]

theorem CB.blockObs_sq {D : ℕ} (hD : D=2 ∨ D=3) (x : Fin 3) : CB.blockObs D x^2 = 1 := by
  rcases hD with rfl | rfl
  · ext a b
    rw [pow_two]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> fin_cases x <;>
      norm_num [CB.blockObs,Matrix.one_apply]
  · ext a b
    rw [pow_two]
    simp only [Matrix.mul_apply,Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> fin_cases x <;>
      norm_num [CB.blockObs,Matrix.one_apply]

theorem CB.activeEffect_pos {D : ℕ} (hD : D=2 ∨ D=3) (x : Fin 3) (a : Fin 2) :
    CB.positive (Fin D) (CB.activeEffect D x a) := by
  let P := CB.activeEffect D x a
  have hh : Pᴴ = P := by
    simp only [P,CB.activeEffect, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one,(CB.blockObs_herm D x).eq]
  have hs : P*P = P := by
    have hsq : CB.blockObs D x*CB.blockObs D x = 1 := by
      simpa only [pow_two] using CB.blockObs_sq hD x
    fin_cases a <;>
      simp only [P,CB.activeEffect,
        show (1:Fin 2) ≠ 0 by decide, ite_true,ite_false, one_smul,neg_one_smul,
        Matrix.add_mul, Matrix.mul_add,one_mul,mul_one,neg_mul,mul_neg,
        hsq,smul_mul_assoc,mul_smul_comm,smul_smul, Fin.zero_eta,Fin.mk_one] <;> module
  apply CB.positive_iff.mpr
  have hp := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hh,hs] at hp

noncomputable def CB.witnessM (D : ℕ) (E : Fin 3 → Matrix (Fin D) (Fin D) ℂ) :
    CB.Measurements D :=
  fun i x a => if x=2 then if a=1 then E i else 1-E i else CB.activeEffect D x a

theorem CB.witnessM_pos {D : ℕ} (hD : D=2 ∨ D=3)
    {E : Fin 3 → Matrix (Fin D) (Fin D) ℂ}
    (hE : ∀ i, CB.positive (Fin D) (E i)) (hEc : ∀ i, CB.positive (Fin D) (1-E i))
    (i x : Fin 3) (a : Fin 2) : CB.positive (Fin D) (CB.witnessM D E i x a) := by
  unfold CB.witnessM
  split_ifs
  · exact hE i
  · exact hEc i
  · exact CB.activeEffect_pos hD x a

theorem CB.witnessM_sum (D : ℕ) (E : Fin 3 → Matrix (Fin D) (Fin D) ℂ) (i x : Fin 3) :
    CB.witnessM D E i x 0+CB.witnessM D E i x 1 = 1 := by
  by_cases h : x=2
  · simp [CB.witnessM,h,show (0:Fin 2) ≠ 1 by decide]
  · simpa [CB.witnessM,h] using CB.activeEffect_sum D x

theorem CB.witnessM_obs (D : ℕ) (E : Fin 3 → Matrix (Fin D) (Fin D) ℂ) (i : Fin 3)
    {x : Fin 3} (hx : x ≠ 2) : CB.observable (CB.witnessM D E) i x = CB.blockObs D x := by
  simp only [CB.observable, CB.witnessM, hx, ite_false, CB.activeEffect, ite_true,
    show (1:Fin 2) ≠ 0 by decide, one_smul, neg_one_smul]
  module
