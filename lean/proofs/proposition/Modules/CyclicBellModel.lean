import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Tactic

open scoped BigOperators Matrix

abbrev CB.Input := Fin 3 → Fin 3
abbrev CB.Output := Fin 3 → Fin 2
abbrev CB.Word (D : ℕ) := Fin 3 → Fin D
abbrev CB.State (D : ℕ) := Matrix (CB.Word D) (CB.Word D) ℂ
abbrev CB.Measurements (D : ℕ) := Fin 3 → Fin 3 → Fin 2 → Matrix (Fin D) (Fin D) ℂ

def CB.next (p : Fin 3) : Fin 3 := ⟨(p.val+1)%3, by omega⟩

def CB.positive (ι : Type) [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  (∀ i j, A i j = star (A j i)) ∧
    ∀ v : ι → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * A i j * v j).re

def CB.valid (D : ℕ) (ρ : CB.State D) (M : CB.Measurements D) : Prop :=
  CB.positive (CB.Word D) ρ ∧ (∑ i, ρ i i) = 1 ∧
    (∀ p x a, CB.positive (Fin D) (M p x a)) ∧
    ∀ p x i j, (∑ a : Fin 2, M p x a i j) = if i = j then 1 else 0

def CB.cyclic (D : ℕ) (ρ : CB.State D) (M : CB.Measurements D) : Prop :=
  (∀ i j, ρ (i ∘ CB.next) (j ∘ CB.next) = ρ i j) ∧
    ∀ p q x a, M p x a = M q x a

noncomputable def CB.born (D : ℕ) (ρ : CB.State D) (M : CB.Measurements D)
    (x : CB.Input) (a : CB.Output) : ℝ :=
  (∑ i, ∑ j, ρ i j * ∏ p : Fin 3, M p (x p) (a p) (j p) (i p)).re

noncomputable def CB.value (β : CB.Input → CB.Output → ℝ)
    (D : ℕ) (ρ : CB.State D) (M : CB.Measurements D) : ℝ :=
  ∑ x, ∑ a, β x a * CB.born D ρ M x a

def CB.jointTerm (x : CB.Input) (a : CB.Output) : ℤ :=
  if (∀ p, x p = 2) ∧ ((Finset.univ.filter (fun p => a p = 1)).card = 1) then 1 else 0

def CB.liftTerm (i : Fin 3) (x : CB.Input) (a : CB.Output) : ℤ :=
  let j := CB.next i
  let k := CB.next j
  if x i = 2 ∧ a i = 1 ∧ x j ≠ 2 ∧ x k ≠ 2 then
    (-1 : ℤ)^( (a j).val + (a k).val + (x j).val*(x k).val)
  else 0

def CB.heraldTerm (i : Fin 3) (x : CB.Input) (a : CB.Output) : ℤ :=
  let j := CB.next i
  let k := CB.next j
  if x i = 2 ∧ x j = 0 ∧ x k = 0 ∧ a i = 1 then 1 else 0

noncomputable def CB.beta (x : CB.Input) (a : CB.Output) : ℝ :=
  (CB.jointTerm x a : ℝ) + (∑ i : Fin 3, (CB.liftTerm i x a : ℝ)) -
    (2*Real.sqrt 2)*(∑ i : Fin 3, (CB.heraldTerm i x a : ℝ))

theorem CB.next_next_next (i : Fin 3) : CB.next (CB.next (CB.next i)) = i := by
  fin_cases i <;> decide

def CB.rotate : Fin 3 ≃ Fin 3 where
  toFun := CB.next
  invFun := CB.next ∘ CB.next
  left_inv := CB.next_next_next
  right_inv := CB.next_next_next

theorem CB.beta_cyclic (x : CB.Input) (a : CB.Output) :
    CB.beta (x ∘ CB.next) (a ∘ CB.next) = CB.beta x a := by
  have hj : CB.jointTerm (x ∘ CB.next) (a ∘ CB.next) = CB.jointTerm x a := by
    unfold CB.jointTerm
    congr 1
    apply propext
    simp only [Finset.card_eq_one_iff_existsUnique, Finset.mem_filter, Finset.mem_univ, true_and]

    change ((∀ p, x (CB.rotate p) = 2) ∧ (∃! p, a (CB.rotate p) = 1)) ↔ _
    rw [CB.rotate.forall_congr_left, CB.rotate.existsUnique_congr_left]
    simp only [Equiv.apply_symm_apply]

  have hl (i) : CB.liftTerm i (x ∘ CB.next) (a ∘ CB.next) = CB.liftTerm (CB.rotate i) x a := rfl
  have hh (i) : CB.heraldTerm i (x ∘ CB.next) (a ∘ CB.next) = CB.heraldTerm (CB.rotate i) x a := rfl
  unfold CB.beta
  simp_rw [hj, hl, hh]
  rw [CB.rotate.sum_comp (fun i => (CB.liftTerm i x a:ℝ)),
    CB.rotate.sum_comp (fun i => (CB.heraldTerm i x a:ℝ))]
