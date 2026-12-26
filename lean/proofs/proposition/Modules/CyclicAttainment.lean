import CyclicBranch
import CyclicDimensionOne

open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder

def CB.qubitHerald (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := if i=0 then 1 else 0
def CB.qutritHerald : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun a => if a=2 then 1 else 0)

private theorem CB.qubitHerald_positive (i : Fin 3) :
    CB.positive (Fin 2) (CB.qubitHerald i) ∧ CB.positive (Fin 2) (1-CB.qubitHerald i) := by
  rw [CB.positive_iff,CB.positive_iff]
  by_cases h : i=0 <;> simp [CB.qubitHerald,h,Matrix.PosSemidef.one,Matrix.PosSemidef.zero]

private theorem CB.qutritHerald_positive :
    CB.positive (Fin 3) CB.qutritHerald ∧ CB.positive (Fin 3) (1-CB.qutritHerald) := by
  rw [CB.positive_iff,CB.positive_iff]
  have h : 1-CB.qutritHerald =
       Matrix.diagonal (fun a : Fin 3 => if a=2 then (0:ℂ) else 1) := by
    ext a b
    by_cases hab : a=b
    · subst b
      by_cases ha : a=2 <;> simp [CB.qutritHerald,ha]
    · simp [CB.qutritHerald,hab]
  rw [h]
  constructor
  · exact Matrix.posSemidef_diagonal_iff.mpr (fun a => by split_ifs <;> simp)
  · exact Matrix.posSemidef_diagonal_iff.mpr (fun a => by split_ifs <;> simp)

theorem CB.witness_valid {D : ℕ} (hD : D=2 ∨ D=3)
    {E : Fin 3 → Matrix (Fin D) (Fin D) ℂ} {ρ : CB.State D}
    (hρ : CB.positive (CB.Word D) ρ) (ht : ∑ a, ρ a a = 1)
    (hE : ∀ i, CB.positive (Fin D) (E i)) (hEc : ∀ i, CB.positive (Fin D) (1-E i)) :
    CB.valid D ρ (CB.witnessM D E) := by
  refine ⟨hρ,ht,CB.witnessM_pos hD hE hEc,?_⟩
  intro i x a b
  rw [Fin.sum_univ_two]
  exact congrArg (fun A : Matrix (Fin D) (Fin D) ℂ => A a b) (CB.witnessM_sum D E i x)

theorem CB.branch_qubit_boundaries {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D)
    {E : Fin 3 → Matrix (Fin D) (Fin D) ℂ}
    (hE : ∀ (j : Fin 3) (a b : Fin 2 × Fin 2),
      E j (CB.branchIndex hD i flag a j) (CB.branchIndex hD i flag b j) =
        if j=i then 1 else 0) :
    ∀ j : Fin 3,
      CB.expect (CB.branchState hD i flag) (CB.liftPair j (E j) 1) = if j=i then 1 else 0 := by
  intro j
  by_cases hj : j=i
  · subst j
    rw [ite_eq_left rfl]
    apply CB.branch_expect_one
    intro a b
    change E i (CB.branchIndex hD i flag a i) (CB.branchIndex hD i flag b i) *
      (1 : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
        (CB.activeIndex i (CB.branchIndex hD i flag a))
        (CB.activeIndex i (CB.branchIndex hD i flag b)) = _
    have hh := hE i a b
    simp only [ite_true] at hh
    rw [hh,one_mul, Matrix.one_apply]
    have hv (a : Fin 2 × Fin 2) : CB.activeIndex i (CB.branchIndex hD i flag a) =
        (CB.qubitIndex hD a.1,CB.qubitIndex hD a.2) := by
      unfold CB.activeIndex
      change (CB.inRole i flag _ _ (CB.next i),CB.inRole i flag _ _ (CB.next (CB.next i))) = _
      rw [CB.inRole_second,CB.inRole_third]
    rw [hv,hv]
    simp only [Prod.mk.injEq,(CB.qubitIndex hD).injective.eq_iff, ← Prod.ext_iff]
  · rw [ite_eq_right hj]
    apply CB.branch_expect_if_zero
    intro a b
    change E j (CB.branchIndex hD i flag a j) (CB.branchIndex hD i flag b j) * _ = 0
    rw [hE,ite_eq_right hj,zero_mul]

theorem CB.branch_lifted_value {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D)
    {E : Fin 3 → Matrix (Fin D) (Fin D) ℂ}
    (hE : ∀ (j : Fin 3) (a b : Fin 2 × Fin 2),
      E j (CB.branchIndex hD i flag a j) (CB.branchIndex hD i flag b j) =
        if j=i then 1 else 0) :
    ∀ j : Fin 3, CB.expect (CB.branchState hD i flag)
      (CB.liftPair j (E j) (CB.chshAt (CB.witnessM D E) j)) =
        if j=i then 2*Real.sqrt 2 else 0 := by
  intro j
  by_cases hj : j=i
  · subst j
    rw [ite_eq_left rfl]
    apply CB.branch_expect_chsh
    intro a b
    change E i (CB.branchIndex hD i flag a i) (CB.branchIndex hD i flag b i) *
      CB.chshAt (CB.witnessM D E) i
        (CB.activeIndex i (CB.branchIndex hD i flag a))
        (CB.activeIndex i (CB.branchIndex hD i flag b)) = _
    have hh := hE i a b
    simp only [ite_true] at hh
    rw [hh,one_mul]
    have hv (a : Fin 2 × Fin 2) : CB.activeIndex i (CB.branchIndex hD i flag a) =
        (CB.qubitIndex hD a.1,CB.qubitIndex hD a.2) := by
      unfold CB.activeIndex
      change (CB.inRole i flag _ _ (CB.next i),CB.inRole i flag _ _ (CB.next (CB.next i))) = _
      rw [CB.inRole_second,CB.inRole_third]
    rw [hv,hv]
    have h0 (p : Fin 3) : CB.observable (CB.witnessM D E) p 0 = CB.blockObs D 0 :=
      CB.witnessM_obs D E p (by decide)
    have h1 (p : Fin 3) : CB.observable (CB.witnessM D E) p 1 = CB.blockObs D 1 :=
      CB.witnessM_obs D E p (by decide)
    have hq (x : Fin 3) (p q : Fin 2) : CB.blockObs D x (CB.qubitIndex hD p) (CB.qubitIndex hD q) =
        (if x=0 then CB.pauliZ else CB.pauliX) p q := CB.blockObs_on_qubit (D:=D) x (a:=CB.qubitIndex hD p) (b:=CB.qubitIndex hD q) p.isLt q.isLt
    simp only [CB.chshAt,h0,h1, CB.chsh, Matrix.add_apply, Matrix.sub_apply,
      Matrix.kronecker_apply, hq, ite_true, show (1:Fin 3) ≠ 0 by decide, ite_false]
    rfl
  · rw [ite_eq_right hj]
    apply CB.branch_expect_if_zero
    intro a b
    change E j (CB.branchIndex hD i flag a j) (CB.branchIndex hD i flag b j) * _ = 0
    rw [hE,ite_eq_right hj,zero_mul]

theorem CB.branch_joint_value {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D)
    {E : Fin 3 → Matrix (Fin D) (Fin D) ℂ}
    (hE : ∀ (j : Fin 3) (a b : Fin 2 × Fin 2),
      E j (CB.branchIndex hD i flag a j) (CB.branchIndex hD i flag b j) =
        if j=i then 1 else 0) :
    CB.joint (CB.branchState hD i flag) (CB.witnessM D E) = 1 := by
  let good : CB.Output := CB.inRole i 1 0 0
  have hgood : ∀ p : Fin 3, good p = if p=i then 1 else 0 := by
    intro p
    have hp : p=i ∨ p=CB.next i ∨ p=CB.next (CB.next i) := (by decide : ∀ p i : Fin 3, p=i ∨ p=CB.next i ∨ p=CB.next (CB.next i)) p i
    have h₁ : CB.next i ≠ i := (by decide : ∀ i : Fin 3, CB.next i ≠ i) i
    have h₂ : CB.next (CB.next i) ≠ i := (by decide : ∀ i : Fin 3, CB.next (CB.next i) ≠ i) i
    rcases hp with rfl | rfl | rfl
    · simp [good,CB.inRole_first]
    · simp [good,CB.inRole_second,h₁]
    · simp [good,CB.inRole_third,h₂]
  have hg : (Finset.univ.filter (fun p => good p=1)).card = 1 := by
    have he : Finset.univ.filter (fun p => good p=1) = {i} := by
      ext j
      by_cases h : j=i <;> simp [hgood,h]
    rw [he,Finset.card_singleton]
  have hdiag (a b : Fin 2 × Fin 2) (p : Fin 3) :
      CB.witnessM D E p 2 (good p) (CB.branchIndex hD i flag a p) (CB.branchIndex hD i flag b p) =
      if CB.branchIndex hD i flag a p = CB.branchIndex hD i flag b p then 1 else 0 := by
    by_cases hp : p=i
    · subst p
      have e (a : Fin 2 × Fin 2) : CB.branchIndex hD i flag a i = flag := CB.inRole_first _ _ _ _
      have he := hE i a b
      simp only [e,ite_true] at he
      simp only [hgood,CB.witnessM,ite_true,e,he]
    · simp only [hgood,hp,ite_false,CB.witnessM,ite_true,show (0:Fin 2) ≠ 1 by decide,
        Matrix.sub_apply,hE,sub_zero,Matrix.one_apply]
  have hborn (a : CB.Output) : CB.born D (CB.branchState hD i flag) (CB.witnessM D E) (fun _ => 2) a =
      if a=good then 1 else 0 := by
    rw [CB.born_expect]
    by_cases h : a=good
    · subst a
      rw [ite_eq_left rfl]
      apply CB.branch_expect_one
      intro a b
      unfold CB.tensor
      simp_rw [hdiag]
      by_cases hab : a=b
      · subst b
        simp
      · have hn : ∃ p : Fin 3, CB.branchIndex hD i flag a p ≠ CB.branchIndex hD i flag b p := by
          by_contra! h'
          exact hab ((CB.branchIndex hD i flag).injective (funext h'))
        obtain ⟨p,hp⟩ := hn
        rw [ite_eq_right hab, Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)]
    · rw [ite_eq_right h]
      apply CB.branch_expect_if_zero
      intro q r
      have hn : ∃ p : Fin 3, a p ≠ good p := by
        by_contra! hh; exact h (funext hh)
      obtain ⟨p,hp⟩ := hn
      have hQ :
          CB.witnessM D E p 2 (a p) (CB.branchIndex hD i flag q p) (CB.branchIndex hD i flag r p) = 0 := by
        by_cases hj : p=i
        · subst p
          have ha : a i = 0 := by have hh := hp; rw [hgood,ite_eq_left rfl] at hh; exact Fin.ext (by omega)
          have e (b : Fin 2 × Fin 2) : CB.branchIndex hD i flag b i = flag := CB.inRole_first _ _ _ _
          have he := hE i q r
          simp only [e,ite_true] at he
          simp only [ha,CB.witnessM,ite_true,show (0:Fin 2) ≠ 1 by decide,ite_false,Matrix.sub_apply,
            e,he,Matrix.one_apply_eq,sub_self]
        · have ha : a p = 1 := by have hh := hp; rw [hgood,ite_eq_right hj] at hh; exact Fin.ext (by omega)
          simp only [ha,CB.witnessM,ite_true,hE,hj,ite_false]
      exact Finset.prod_eq_zero (Finset.mem_univ p) hQ
  unfold CB.joint
  simp_rw [hborn]
  have hs (a : CB.Output) : (if (Finset.univ.filter (fun p => a p=1)).card = 1
    then (if a=good then (1:ℝ) else 0) else 0) = if a=good then 1 else 0 := by
    by_cases h : a=good <;> simp [h,hg]
  simp_rw [hs]
  simp

theorem CB.branch_score {D : ℕ} (hD : 2 ≤ D) (i : Fin 3) (flag : Fin D)
    {E : Fin 3 → Matrix (Fin D) (Fin D) ℂ}
    (hv : CB.valid D (CB.branchState hD i flag) (CB.witnessM D E))
    (hE : ∀ (j : Fin 3) (a b : Fin 2 × Fin 2),
      E j (CB.branchIndex hD i flag a j) (CB.branchIndex hD i flag b j) =
        if j=i then 1 else 0) :
    CB.value CB.beta D (CB.branchState hD i flag) (CB.witnessM D E) = 1 := by
  rw [CB.beta_decompose hv, CB.branch_joint_value hD i flag hE]
  have hM (j : Fin 3) : CB.witnessM D E j 2 1 = E j := rfl
  simp_rw [hM, CB.branch_lifted_value hD i flag hE, CB.branch_qubit_boundaries hD i flag hE]
  have hzero (j : Fin 3) : (if j=i then 2*Real.sqrt 2 else 0) -
    (2*Real.sqrt 2)*(if j=i then (1:ℝ) else 0) = 0 := by split_ifs <;> simp
  simp_rw [hzero]
  simp

theorem CB.qubit_attainment :
    ∃ (ρ : CB.State 2) (M : CB.Measurements 2), CB.valid 2 ρ M ∧ CB.value CB.beta 2 ρ M = 1 := by
  let ρ := CB.branchState (D:=2) le_rfl 0 0
  let M := CB.witnessM 2 CB.qubitHerald
  have hv : CB.valid 2 ρ M := CB.witness_valid (Or.inl rfl)
    (CB.branchState_pos _ _ _) (CB.branchState_trace _ _ _)
    (fun i => (CB.qubitHerald_positive i).1) (fun i => (CB.qubitHerald_positive i).2)
  refine ⟨ρ,M,hv,CB.branch_score le_rfl 0 0 hv ?_⟩
  intro j a b
  by_cases hj : j=0
  · subst j
    have e (a : Fin 2 × Fin 2) : CB.branchIndex (D:=2) le_rfl 0 0 a 0 = 0 := by
      change CB.inRole 0 (0:Fin 2) (CB.qubitIndex le_rfl a.1) (CB.qubitIndex le_rfl a.2) 0 = 0
      exact CB.inRole_first _ _ _ _
    simp only [CB.qubitHerald,ite_true,e,Matrix.one_apply_eq]
  · simp [CB.qubitHerald,hj]

theorem CB.qutrit_branch_valid (i : Fin 3) :
    CB.valid 3 (CB.branchState (D:=3) (by decide) i 2) (CB.witnessM 3 (fun _ => CB.qutritHerald)) :=
  CB.witness_valid (Or.inr rfl) (CB.branchState_pos _ _ _) (CB.branchState_trace _ _ _)
    (fun _ => CB.qutritHerald_positive.1) (fun _ => CB.qutritHerald_positive.2)

theorem CB.qutrit_branch_score (i : Fin 3) :
    CB.value CB.beta 3 (CB.branchState (D:=3) (by decide) i 2) (CB.witnessM 3 (fun _ => CB.qutritHerald)) = 1 := by
  refine CB.branch_score (by decide) i 2 (CB.qutrit_branch_valid i) ?_
  intro j a b
  have HP (p : Fin 3) : p=i ∨ p=CB.next i ∨ p=CB.next (CB.next i) := (by decide : ∀ p i : Fin 3, p=i ∨ p=CB.next i ∨ p=CB.next (CB.next i)) p i
  have h₁ : CB.next i ≠ i := (by decide : ∀ i : Fin 3, CB.next i ≠ i) i
  have h₂ : CB.next (CB.next i) ≠ i := (by decide : ∀ i : Fin 3, CB.next (CB.next i) ≠ i) i
  have he (a : Fin 2 × Fin 2) :
      CB.branchIndex (D:=3) (by decide) i 2 a =
        CB.inRole i 2 (CB.qubitIndex (D:=3) (by decide) a.1) (CB.qubitIndex (D:=3) (by decide) a.2) := rfl
  rcases HP j with rfl | rfl | rfl
  · simp only [he,CB.inRole_first,CB.qutritHerald,Matrix.diagonal_apply_eq,ite_true]
  · simp only [he,CB.inRole_second,CB.qutritHerald,Matrix.diagonal_apply,h₁,ite_false]
    have hne : CB.qubitIndex (D:=3) (by decide) a.1 ≠ 2 := by
      intro h; have e := congrArg Fin.val h; change a.1.val = 2 at e; omega
    simp [hne]
  · simp only [he,CB.inRole_third,CB.qutritHerald,Matrix.diagonal_apply,h₂,ite_false]
    have hne : CB.qubitIndex (D:=3) (by decide) a.2 ≠ 2 := by
      intro h; have e := congrArg Fin.val h; change a.2.val = 2 at e; omega
    simp [hne]
