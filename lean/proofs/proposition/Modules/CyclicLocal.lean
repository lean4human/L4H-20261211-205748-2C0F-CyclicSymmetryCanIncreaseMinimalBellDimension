import CyclicDimensionOne

open scoped BigOperators Matrix ComplexOrder

def CB.deterministicM (f : Fin 3 → Fin 3 → Fin 2) : CB.Measurements 1 :=
  fun p x a => if a = f p x then 1 else 0

theorem CB.deterministic_valid (f : Fin 3 → Fin 3 → Fin 2) :
    CB.valid 1 1 (CB.deterministicM f) := by
  refine ⟨CB.positive_iff.mpr Matrix.PosSemidef.one, ?_, ?_, ?_⟩
  · simp
  · intro p x a
    unfold CB.deterministicM
    split_ifs
    · exact CB.positive_iff.mpr Matrix.PosSemidef.one
    · exact CB.positive_iff.mpr Matrix.PosSemidef.zero
  · intro p x a b
    have he : a=b := Subsingleton.elim a b
    subst b
    unfold CB.deterministicM
    simp only [apply_ite (fun A : Matrix (Fin 1) (Fin 1) ℂ => A a a),
      Matrix.one_apply_eq, Matrix.zero_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem CB.deterministic_born (f : Fin 3 → Fin 3 → Fin 2) (x : CB.Input) (a : CB.Output) :
    CB.born 1 1 (CB.deterministicM f) x a = if a = (fun i => f i (x i)) then 1 else 0 := by
  have hf (p : Fin 3) (j k : Fin 1) : CB.deterministicM f p (x p) (a p) j k =
      if a p = f p (x p) then 1 else 0 := by
    have h : j=k := Subsingleton.elim j k
    subst k
    simp only [CB.deterministicM, apply_ite (fun A : Matrix (Fin 1) (Fin 1) ℂ => A j j),
      Matrix.one_apply_eq,Matrix.zero_apply]
  unfold CB.born
  simp only [Fintype.sum_unique, Matrix.one_apply_eq, one_mul,hf]
  by_cases h : a = (fun i => f i (x i))
  · subst a
    simp
  · obtain ⟨p,hp⟩ : ∃ p, a p ≠ f p (x p) := by
      by_contra! h'
      exact h (funext h')
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp),Complex.zero_re]

theorem CB.beta_local (f : Fin 3 → Fin 3 → Fin 2) :
    (∑ x, CB.beta x (fun p => f p (x p))) < 1 := by
  have h := CB.small_dim_strict 1 1 (CB.deterministicM f) (by decide) (by decide)
    (CB.deterministic_valid f)
  unfold CB.value at h
  simp only [CB.deterministic_born, mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact h
