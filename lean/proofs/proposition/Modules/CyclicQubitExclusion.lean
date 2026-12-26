import CyclicDiagonalHerald

open scoped BigOperators Matrix ComplexOrder
open Matrix

private theorem CB.weighted_expect_product {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ) {f : ι → ℂ} {q : ℝ} (h : ∀ a b, A b a = f a * q ∨ ρ a b = 0) :
    (Matrix.trace (ρ*A)).re =
      q*(∑ a,∑ b, ρ a b*f a).re := by
  have h' (a b : ι) : ρ a b * A b a = (q:ℂ)*(ρ a b*f a) := by
    rcases h a b with h | h
    · rw [h]; ring
    · simp [h]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,h',← Finset.mul_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem CB.role_trichotomy (p i : Fin 3) :
    p=i ∨ p=CB.next i ∨ p=CB.next (CB.next i) :=
  (by decide : ∀ p i : Fin 3, p=i ∨ p=CB.next i ∨ p=CB.next (CB.next i)) p i

private theorem CB.role_second_ne (i : Fin 3) : CB.next i ≠ i :=
  (by decide : ∀ i : Fin 3, CB.next i ≠ i) i

private theorem CB.role_third_ne (i : Fin 3) : CB.next (CB.next i) ≠ i :=
  (by decide : ∀ i : Fin 3, CB.next (CB.next i) ≠ i) i

theorem CB.diagonal_qubit_branch_bound {ρ : CB.State 2} {M : CB.Measurements 2}
    (hv : CB.valid 2 ρ M) (hJ : CB.joint ρ M = 1)
    {eig : Fin 2 → ℝ} (hE : ∀ i, M i 2 1 = Matrix.diagonal (fun j => (eig j:ℂ)))
    {k₀ : Fin 2} (hk₀ : 0 < eig k₀) (i : Fin 3) :
    CB.expect ρ (CB.liftPair i (M i 2 1) (CB.chshAt M i)) ≤
      2*CB.expect ρ (CB.liftPair i (M i 2 1) 1) := by
  let k : Fin 2 := 1-k₀
  have hk (p : Fin 2) : p ≠ k₀ → p=k := by
    have h : ∀ p k₀ : Fin 2, p ≠ k₀ → p=1-k₀ := by decide
    exact h p k₀
  let f (a : CB.Word 2) : ℂ := if a (CB.next i)=k ∧ a (CB.next (CB.next i))=k then
    (eig (a i):ℂ) else 0
  let u : Fin 2 × Fin 2 := (k,k)
  let K := CB.chshAt M i
  let q := (K u u).re
  have hρ := CB.positive_iff.mp hv.1
  have hu (a b : CB.Word 2) (hab : a i=b i)
      (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) {r : ℝ}
      (hA : A u u = (r:ℂ)) :
      CB.liftPair i (M i 2 1) A b a = f a * r ∨ ρ a b = 0 := by
    rw [hE]
    change (Matrix.diagonal (fun j => (eig j:ℂ))) (b i) (a i) *
      A (CB.activeIndex i b) (CB.activeIndex i a) = f a*r ∨ _
    rw [← hab,Matrix.diagonal_apply_eq]
    by_cases h : eig (a i) = 0
    · left
      simp [f,h]
    · have hp : 0 < eig (a i) := lt_of_le_of_ne (CB.herald_nonneg_mass hv hE (a i)).1 (Ne.symm h)
      have hpb : 0 < eig (b i) := hab ▸ hp
      by_cases hz : ρ a b = 0
      · exact Or.inr hz
      · have hactive (a' : CB.Word 2) (hi' : 0 < eig (a' i))
            (hdiag : ρ a' a' ≠ 0) :
            a' (CB.next i) = k ∧ a' (CB.next (CB.next i)) = k := by
          constructor
          · apply hk
            intro hh
            apply hdiag
            exact CB.bad_word_diag_zero hv hJ hE a' (Ne.symm (CB.role_second_ne i)) hi'
              (hh ▸ hk₀)
          · apply hk
            intro hh
            apply hdiag
            exact CB.bad_word_diag_zero hv hJ hE a' (Ne.symm (CB.role_third_ne i)) hi'
              (hh ▸ hk₀)
        have aa := hactive a hp (fun h0 => hz ((CB.row_zero hρ a h0 b).2))
        have bb := hactive b hpb (fun h0 => hz ((CB.row_zero hρ b h0 a).1))
        left
        rw [show CB.activeIndex i a = u from Prod.ext aa.1 aa.2,
          show CB.activeIndex i b = u from Prod.ext bb.1 bb.2, hA]
        simp only [f, aa.1,aa.2,true_and,ite_true]
  have hre (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) {r : ℝ} (hA : A u u = (r:ℂ)) :
      CB.expect ρ (CB.liftPair i (M i 2 1) A) = r * CB.expect ρ (CB.liftPair i (M i 2 1) 1) := by
    let ρ' : CB.State 2 := fun a b => if a i=b i then ρ a b else 0
    have hsame (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
        CB.expect ρ (CB.liftPair i (M i 2 1) A) = CB.expect ρ' (CB.liftPair i (M i 2 1) A) := by
      unfold CB.expect Matrix.trace
      simp only [Matrix.diag_apply,Matrix.mul_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases he : a i=b i
      · simp [ρ',he]
      · have hz : CB.liftPair i (M i 2 1) A b a = 0 := by
          rw [hE]
          change Matrix.diagonal (fun j => (eig j:ℂ)) (b i) (a i) * _ = 0
          rw [Matrix.diagonal_apply_ne _ (Ne.symm he),zero_mul]
        simp [hz]
    have hcases (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) {r : ℝ} (hA : A u u = (r:ℂ))
        (a b : CB.Word 2) :
        CB.liftPair i (M i 2 1) A b a = f a*r ∨ ρ' a b = 0 := by
      by_cases he : a i=b i
      · rcases hu a b he A hA with hh | hh
        · exact Or.inl hh
        · exact Or.inr (by simp [ρ',he,hh])
      · exact Or.inr (by simp [ρ',he])
    rw [hsame A, hsame 1]
    unfold CB.expect
    rw [CB.weighted_expect_product ρ' _ (hcases A hA),
      CB.weighted_expect_product ρ' _ (hcases 1 (r:=1) (by simp)),one_mul]
  have hK : K u u = (q:ℂ) := by
    apply Complex.ext
    · simp [q]
    · change (CB.chshAt M i (k,k) (k,k)).im = 0
      simp only [CB.chshAt,CB.chsh, Matrix.add_apply,Matrix.sub_apply, Matrix.kronecker_apply,
        Complex.add_im,Complex.sub_im,Complex.mul_im,
        (CB.observable_diagonal_interval hv _ _ _).2,mul_zero,zero_mul,add_zero,sub_zero]
  have hq : q ≤ 2 := by
    let a₀ := (CB.observable M (CB.next i) 0 k k).re
    let a₁ := (CB.observable M (CB.next i) 1 k k).re
    let b₀ := (CB.observable M (CB.next (CB.next i)) 0 k k).re
    let b₁ := (CB.observable M (CB.next (CB.next i)) 1 k k).re
    have hC := CB.scalar_chsh a₀ a₁ b₀ b₁ (CB.observable_diagonal_interval hv _ _ _).1
      (CB.observable_diagonal_interval hv _ _ _).1 (CB.observable_diagonal_interval hv _ _ _).1
      (CB.observable_diagonal_interval hv _ _ _).1
    have h' : q = a₀*(b₀+b₁)+a₁*(b₀-b₁) := by
      dsimp [q,K,u]
      simp only [CB.chshAt,CB.chsh, Matrix.add_apply,Matrix.sub_apply, Matrix.kronecker_apply,
        Complex.add_re,Complex.sub_re,Complex.mul_re,
        (CB.observable_diagonal_interval hv _ _ _).2,mul_zero,sub_zero]
      dsimp [a₀,a₁,b₀,b₁]
      ring
    exact h'.symm ▸ hC
  rw [hre K hK]
  exact mul_le_mul_of_nonneg_right hq (CB.herald_expect_nonneg hv i)
