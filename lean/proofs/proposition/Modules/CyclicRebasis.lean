import CyclicDimensionOne

open scoped BigOperators Matrix ComplexOrder
open Matrix

theorem CB.tensor_one (D : ℕ) :
    CB.tensor D (fun _ => (1:Matrix (Fin D) (Fin D) ℂ)) = 1 := by
  classical
  ext a b
  unfold CB.tensor
  simp only [Matrix.one_apply]
  by_cases h : a=b
  · subst b; simp
  · have hn : ∃ p : Fin 3, a p ≠ b p := by by_contra! hh; exact h (funext hh)
    obtain ⟨p,hp⟩ := hn
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)]

theorem CB.tensor_adjoint (D : ℕ) (A : Fin 3 → Matrix (Fin D) (Fin D) ℂ) :
    (CB.tensor D A)ᴴ = CB.tensor D (fun p => (A p)ᴴ) := by
  ext a b
  simp only [CB.tensor, Matrix.conjTranspose_apply, star_prod]

theorem CB.tensor_mul (D : ℕ) (A B : Fin 3 → Matrix (Fin D) (Fin D) ℂ) :
    CB.tensor D A * CB.tensor D B = CB.tensor D (fun p => A p*B p) := by
  ext a b
  simp only [Matrix.mul_apply,CB.tensor, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun p (j : Fin D) => A p (a p) j * B p j (b p))).symm

noncomputable def CB.rebasisState {D : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ)
    (ρ : CB.State D) : CB.State D :=
  let V := CB.tensor D (fun _ => (U : Matrix (Fin D) (Fin D) ℂ))
  Vᴴ*ρ*V

noncomputable def CB.rebasisM {D : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ)
    (M : CB.Measurements D) : CB.Measurements D :=
  fun i x a => (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * M i x a * U

theorem CB.tensor_unitary {D : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ) :
    let V := CB.tensor D (fun _ => (U : Matrix (Fin D) (Fin D) ℂ))
    Vᴴ*V=1 ∧ V*Vᴴ=1 := by
  dsimp only
  have h₁ : (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * U = 1 := Unitary.coe_star_mul_self U
  have h₂ : (U : Matrix (Fin D) (Fin D) ℂ) * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  constructor <;> rw [CB.tensor_adjoint, CB.tensor_mul]
  · rw [show (fun _ : Fin 3 => (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * U) = fun _ => 1 by exact funext fun _ => h₁, CB.tensor_one]
  · rw [show (fun _ : Fin 3 => (U : Matrix (Fin D) (Fin D) ℂ) * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) = fun _ => 1 by exact funext fun _ => h₂, CB.tensor_one]

theorem CB.rebasis_valid {D : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ)
    {ρ : CB.State D} {M : CB.Measurements D} (h : CB.valid D ρ M) :
    CB.valid D (CB.rebasisState U ρ) (CB.rebasisM U M) := by
  let V := CB.tensor D (fun _ => (U : Matrix (Fin D) (Fin D) ℂ))
  have hV : V*Vᴴ=1 := (CB.tensor_unitary U).2
  have hρ : CB.positive (CB.Word D) (CB.rebasisState U ρ) := by
    change CB.positive (CB.Word D) (Vᴴ*ρ*V)
    exact CB.positive_iff.mpr ((CB.positive_iff.mp h.1).conjTranspose_mul_mul_same V)
  refine ⟨hρ, ?_, ?_, ?_⟩
  · change Matrix.trace (Vᴴ*ρ*V) = 1
    rw [Matrix.trace_mul_cycle,hV,one_mul]
    exact h.2.1
  · intro i x a
    unfold CB.rebasisM
    exact CB.positive_iff.mpr ((CB.positive_iff.mp (h.2.2.1 i x a)).conjTranspose_mul_mul_same (U : Matrix (Fin D) (Fin D) ℂ))
  · intro i x j k
    have he : CB.rebasisM U M i x 0 + CB.rebasisM U M i x 1 = 1 := by
      unfold CB.rebasisM
      rw [← Matrix.add_mul, ← Matrix.mul_add,CB.measure_sum h, mul_one,
        ← Matrix.star_eq_conjTranspose,Unitary.coe_star_mul_self]
    rw [Fin.sum_univ_two]
    exact (congrArg (fun A : Matrix (Fin D) (Fin D) ℂ => A j k) he).trans (Matrix.one_apply (i:=j) (j:=k))

theorem CB.rebasis_born {D : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ)
    (ρ : CB.State D) (M : CB.Measurements D) (x : CB.Input) (a : CB.Output) :
    CB.born D (CB.rebasisState U ρ) (CB.rebasisM U M) x a = CB.born D ρ M x a := by
  let V := CB.tensor D (fun _ => (U : Matrix (Fin D) (Fin D) ℂ))
  let T := CB.tensor D (fun p => M p (x p) (a p))
  have ht : CB.tensor D (fun p => CB.rebasisM U M p (x p) (a p)) = Vᴴ*T*V := by
    dsimp [V,T,CB.rebasisM]
    rw [CB.tensor_adjoint, CB.tensor_mul, CB.tensor_mul]
  have hV : V*Vᴴ=1 := (CB.tensor_unitary U).2
  rw [CB.born_expect, CB.born_expect, ht]
  change (Matrix.trace ((Vᴴ*ρ*V)*(Vᴴ*T*V))).re = (Matrix.trace (ρ*T)).re
  have he : (Vᴴ*ρ*V)*(Vᴴ*T*V) = Vᴴ*ρ*T*V := by
    calc
      _ = Vᴴ*ρ*(V*Vᴴ)*T*V := by noncomm_ring
      _ = _ := by rw [hV,mul_one]
  rw [he,Matrix.trace_mul_cycle,← Matrix.mul_assoc V Vᴴ ρ,hV,one_mul]

theorem CB.rebasis_value {D : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ)
    (ρ : CB.State D) (M : CB.Measurements D) :
    CB.value CB.beta D (CB.rebasisState U ρ) (CB.rebasisM U M) = CB.value CB.beta D ρ M := by
  simp_rw [CB.value,CB.rebasis_born]
