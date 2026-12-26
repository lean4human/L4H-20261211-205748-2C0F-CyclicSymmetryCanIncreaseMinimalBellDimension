import CyclicPositive

open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder
open Matrix

theorem CB.contraction_defect {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (h : P+Q = 1) :
    (1-(P-Q)^2).PosSemidef := by
  have hQ' : Q = 1-P := eq_sub_of_add_eq' h
  have hPQ : Commute P Q := by rw [hQ']; exact (Commute.one_right P).sub_right (Commute.refl P)
  have h1 : 0 ≤ P*Q := hPQ.mul_nonneg hP.nonneg hQ.nonneg
  have h2 : 1-(P-Q)^2 = P*Q+P*Q+P*Q+P*Q := by
    rw [hQ']
    noncomm_ring
  rw [h2]
  exact (add_nonneg (add_nonneg (add_nonneg h1 h1) h1) h1).posSemidef

theorem CB.hermitian_sq {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : (A^2).PosSemidef := by
  rw [pow_two]
  nth_rw 1 [← hA.eq]
  simpa only [conjTranspose_conjTranspose] using Matrix.posSemidef_self_mul_conjTranspose Aᴴ

noncomputable def CB.chsh {ι κ : Type} [Fintype ι] [Fintype κ]
    (A₀ A₁ : Matrix ι ι ℂ) (B₀ B₁ : Matrix κ κ ℂ) : Matrix (ι×κ) (ι×κ) ℂ :=
  A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁

theorem CB.chsh_bound {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A₀ A₁ : Matrix ι ι ℂ} {B₀ B₁ : Matrix κ κ ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (gA₀ : (1-A₀^2).PosSemidef) (gA₁ : (1-A₁^2).PosSemidef)
    (gB₀ : (1-B₀^2).PosSemidef) (gB₁ : (1-B₁^2).PosSemidef) :
    ((2*Real.sqrt 2) • (1 : Matrix (ι×κ) (ι×κ) ℂ) - CB.chsh A₀ A₁ B₀ B₁).PosSemidef := by
  let U₀ : Matrix (ι×κ) (ι×κ) ℂ := A₀ ⊗ₖ (1 : Matrix κ κ ℂ)
  let U₁ : Matrix (ι×κ) (ι×κ) ℂ := A₁ ⊗ₖ (1 : Matrix κ κ ℂ)
  let V₀ : Matrix (ι×κ) (ι×κ) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ B₀
  let V₁ : Matrix (ι×κ) (ι×κ) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ B₁
  let b := (Real.sqrt 2)⁻¹
  have hX₀ : (U₀-b • (V₀+V₁)).IsHermitian := by
    apply IsHermitian.sub
    · change U₀ᴴ = U₀
      simp only [U₀, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA₀.eq]
    · change (b • (V₀+V₁))ᴴ = b • (V₀+V₁)
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add]
      simp only [V₀,V₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hB₀.eq,hB₁.eq]
  have hX₁ : (U₁-b • (V₀-V₁)).IsHermitian := by
    apply IsHermitian.sub
    · change U₁ᴴ = U₁
      simp only [U₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA₁.eq]
    · change (b • (V₀-V₁))ᴴ = b • (V₀-V₁)
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sub]
      simp only [V₀,V₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hB₀.eq,hB₁.eq]
  have hU (A : Matrix ι ι ℂ) (g : (1-A^2).PosSemidef) :
      (1-(A ⊗ₖ (1:Matrix κ κ ℂ))^2).PosSemidef := by
    have he : 1-(A ⊗ₖ (1:Matrix κ κ ℂ))^2 = (1-A^2) ⊗ₖ (1:Matrix κ κ ℂ) := by
      rw [pow_two, ← mul_kronecker_mul, mul_one, pow_two]
      ext ⟨i,j⟩ ⟨i',j'⟩
      simp only [Matrix.sub_apply, kronecker_apply, one_apply, Prod.mk.injEq, sub_mul]
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi,hj]
    rw [he]
    exact g.kronecker (Matrix.PosSemidef.one (n:=κ) (R:=ℂ))
  have hV (B : Matrix κ κ ℂ) (g : (1-B^2).PosSemidef) :
      (1-((1:Matrix ι ι ℂ) ⊗ₖ B)^2).PosSemidef := by
    have he : 1-((1:Matrix ι ι ℂ) ⊗ₖ B)^2 = (1:Matrix ι ι ℂ) ⊗ₖ (1-B^2) := by
      rw [pow_two, ← mul_kronecker_mul, mul_one, pow_two]
      ext ⟨i,j⟩ ⟨i',j'⟩
      simp only [Matrix.sub_apply, kronecker_apply, one_apply, Prod.mk.injEq, mul_sub]
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi,hj]
    rw [he]
    exact (Matrix.PosSemidef.one (n:=ι) (R:=ℂ)).kronecker g
  have hcomm (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
      ((1:Matrix ι ι ℂ) ⊗ₖ B)*(A ⊗ₖ (1:Matrix κ κ ℂ)) =
        (A ⊗ₖ (1:Matrix κ κ ℂ))*((1:Matrix ι ι ℂ) ⊗ₖ B) := by
    simp only [← mul_kronecker_mul, one_mul, mul_one]
  have hUV (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
      (A ⊗ₖ (1:Matrix κ κ ℂ))*((1:Matrix ι ι ℂ) ⊗ₖ B) = A ⊗ₖ B := by
    simp only [← mul_kronecker_mul, one_mul, mul_one]
  have hb0 : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hb2 : b*b = 1/2 := by
    dsimp [b]
    rw [← mul_inv,Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hb4 : (2*b)*(2*Real.sqrt 2) = 4 := by dsimp [b]; field_simp; norm_num
  let T := CB.chsh A₀ A₁ B₀ B₁
  have hc₀₀ : V₀*U₀ = U₀*V₀ := hcomm _ _
  have hc₀₁ : V₁*U₀ = U₀*V₁ := hcomm _ _
  have hc₁₀ : V₀*U₁ = U₁*V₀ := hcomm _ _
  have hc₁₁ : V₁*U₁ = U₁*V₁ := hcomm _ _
  have hT : T = U₀*V₀+U₀*V₁+U₁*V₀-U₁*V₁ := by
    simp only [U₀,U₁,V₀,V₁,T,CB.chsh,hUV]
  have hsum :
      (U₀-b • (V₀+V₁))^2 + (U₁-b • (V₀-V₁))^2 +
      (1-U₀^2) + (1-U₁^2) + (1-V₀^2) + (1-V₁^2) =
      (2*b) • ((2*Real.sqrt 2) • (1 : Matrix (ι×κ) (ι×κ) ℂ) - T) := by
    simp only [smul_sub,smul_smul,hb4,hT]
    simp only [pow_two, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub, hb2,
      hc₀₀,hc₀₁,hc₁₀,hc₁₁]
    module
  have hgoal : ((2*b) • ((2*Real.sqrt 2) • (1 : Matrix (ι×κ) (ι×κ) ℂ) - T)).PosSemidef := by
    rw [← hsum]
    exact (((((CB.hermitian_sq hX₀).add (CB.hermitian_sq hX₁)).add (hU _ gA₀)).add (hU _ gA₁)).add (hV _ gB₀)).add (hV _ gB₁)
  exact (smul_nonneg_iff_nonneg_of_pos_left (by positivity : 0 < 2*b)).mp hgoal.nonneg |>.posSemidef
