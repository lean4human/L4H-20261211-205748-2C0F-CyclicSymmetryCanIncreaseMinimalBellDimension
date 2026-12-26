import CyclicRebasis

open scoped BigOperators Matrix ComplexOrder

theorem CB.only_one_event {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (hv : CB.valid D ρ M) (hJ : CB.joint ρ M = 1) (a : CB.Output)
    (ha : (Finset.univ.filter fun p => a p=1).card ≠ 1) :
    CB.born D ρ M (fun _ => 2) a = 0 := by
  let F := CB.born D ρ M (fun _ => 2)
  let G := fun a : CB.Output => if (Finset.univ.filter fun p => a p=1).card = 1 then F a else 0
  have hsum : (∑ b, (F b-G b)) = 0 := by
    rw [Finset.sum_sub_distrib]
    change (∑ b, CB.born D ρ M (fun _ => 2) b) - CB.joint ρ M = 0
    rw [CB.born_sum hv,hJ,sub_self]
  have hb : ∀ b, 0 ≤ F b-G b := by
    intro b
    dsimp [G]
    split_ifs
    · exact sub_nonneg.mpr le_rfl
    · exact sub_nonneg.mpr (CB.born_nonneg hv _ b)
  have ht := Finset.single_le_sum (f := fun b => F b-G b) (fun b _ => hb b) (Finset.mem_univ a)
  rw [hsum] at ht
  dsimp [G] at ht
  rw [ite_eq_right ha,sub_zero] at ht
  exact le_antisymm ht (CB.born_nonneg hv _ a)

theorem CB.herald_born_diag {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (hv : CB.valid D ρ M) (eig : Fin D → ℝ)
    (hE : ∀ i, M i 2 1 = Matrix.diagonal (fun j => (eig j:ℂ))) (a : CB.Output) :
    CB.born D ρ M (fun _ => 2) a =
      ∑ x : CB.Word D, (ρ x x).re * ∏ p : Fin 3, (if a p=1 then eig (x p) else 1-eig (x p)) := by
  have h0 (i : Fin 3) : M i 2 0 = Matrix.diagonal (fun j => ((1-eig j:ℝ):ℂ)) := by
    have h := CB.measure_sum hv i 2
    rw [hE] at h
    ext j k
    have hh := congrArg (fun A : Matrix (Fin D) (Fin D) ℂ => A j k) h
    by_cases he : j=k
    · subst k
      simp only [Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.one_apply_eq] at hh
      simp only [Matrix.diagonal_apply_eq,Complex.ofReal_sub,Complex.ofReal_one]
      linear_combination hh
    · rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ he, Matrix.one_apply, ite_eq_right he, add_zero] at hh
      rwa [Matrix.diagonal_apply_ne _ he]
  have hM (i : Fin 3) (b : Fin 2) : M i 2 b =
      Matrix.diagonal (fun k => ((if b=1 then eig k else 1-eig k : ℝ):ℂ)) := by
    fin_cases b
    · simpa only [show (0:Fin 2) ≠ 1 by decide,ite_false,Fin.zero_eta] using h0 i
    · exact hE i
  let g (x : CB.Word D) := ∏ p : Fin 3, (if a p=1 then eig (x p) else 1-eig (x p))
  have ht : CB.tensor D (fun p => M p 2 (a p)) = Matrix.diagonal (fun x => (g x:ℂ)) := by
    ext i j
    unfold CB.tensor
    simp_rw [hM]
    by_cases h : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq, g, Complex.ofReal_prod]
    · have hn : ∃ p, i p ≠ j p := by by_contra! hh; exact h (funext hh)
      obtain ⟨p,hp⟩ := hn
      rw [Matrix.diagonal_apply_ne _ h]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (Matrix.diagonal_apply_ne _ hp)
  rw [CB.born_expect,ht]
  unfold CB.expect Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_diagonal,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,g]

theorem CB.herald_nonneg_mass {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (hv : CB.valid D ρ M) {eig : Fin D → ℝ} (hE : ∀ i, M i 2 1 = Matrix.diagonal (fun j => (eig j:ℂ)))
    (k : Fin D) : 0 ≤ eig k ∧ eig k ≤ 1 := by
  have h := (CB.effect_real_diagonal hv 0 2 1 k).1
  have h' := (CB.effect_real_diagonal hv 0 2 0 k).1
  rw [hE,Matrix.diagonal_apply_eq,Complex.ofReal_re] at h
  have hh := congrArg (fun A : Matrix (Fin D) (Fin D) ℂ => (A k k).re) (CB.measure_sum hv 0 2)
  simp only [Matrix.add_apply,Matrix.one_apply_eq,Complex.one_re,Complex.add_re,
    hE,Matrix.diagonal_apply_eq,Complex.ofReal_re] at hh
  exact ⟨h, by linarith⟩

theorem CB.bad_word_diag_zero {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D}
    (hv : CB.valid D ρ M) (hJ : CB.joint ρ M = 1)
    {eig : Fin D → ℝ} (hE : ∀ i, M i 2 1 = Matrix.diagonal (fun j => (eig j:ℂ)))
    (x : CB.Word D) {p q : Fin 3} (hpq : p ≠ q)
    (hp : 0 < eig (x p)) (hq : 0 < eig (x q)) : ρ x x = 0 := by
  let a : CB.Output := fun i => if 0 < eig (x i) then 1 else 0
  have hcount : (Finset.univ.filter fun i => a i=1).card ≠ 1 := by
    intro h
    have he : ∃! i, a i=1 := by
      simpa only [Finset.card_eq_one_iff_existsUnique,Finset.mem_filter,Finset.mem_univ,true_and] using h
    obtain ⟨i,_,hi⟩ := he
    have hpi : p = i := hi p (by simp [a,hp])
    have hqi : q = i := hi q (by simp [a,hq])
    exact hpq (hpi.trans hqi.symm)
  have ha := CB.only_one_event hv hJ a hcount
  rw [CB.herald_born_diag hv eig hE] at ha
  have hρ := CB.positive_iff.mp hv.1
  have hterm (y : CB.Word D) : 0 ≤ (ρ y y).re *
      ∏ p, (if a p=1 then eig (y p) else 1-eig (y p)) := by
    refine mul_nonneg (Complex.nonneg_iff.mp hρ.diag_nonneg).1 (Finset.prod_nonneg (fun i _ => ?_))
    split_ifs
    · exact (CB.herald_nonneg_mass hv hE (y i)).1
    · exact sub_nonneg.mpr (CB.herald_nonneg_mass hv hE (y i)).2
  have he := Finset.single_le_sum (fun y _ => hterm y) (Finset.mem_univ x)
  rw [ha] at he
  have hprod : 0 < ∏ i, (if a i=1 then eig (x i) else 1-eig (x i)) := by
    refine Finset.prod_pos (fun i _ => ?_)
    by_cases h : 0 < eig (x i)
    · simp [a,h]
    · have hh := le_antisymm (le_of_not_gt h) (CB.herald_nonneg_mass hv hE (x i)).1
      simp [a,hh]
  have hdiag := Complex.nonneg_iff.mp (hρ.diag_nonneg (i:=x))
  have hreal : (ρ x x).re = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_left he hprod) hdiag.1
  exact Complex.ext (by simpa using hreal) (by simpa using hdiag.2.symm)
