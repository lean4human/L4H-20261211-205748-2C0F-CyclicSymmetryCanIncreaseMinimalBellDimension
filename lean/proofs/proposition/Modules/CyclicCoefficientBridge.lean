import CyclicWord

open scoped BigOperators Matrix Kronecker

def CB.activeSetting (x : Fin 2) : Fin 3 := ⟨x.val,by omega⟩

def CB.activeEmbed (i : Fin 3) : (Fin 2 × Fin 2) ↪ CB.Input where
  toFun x := CB.inRole i 2 (CB.activeSetting x.1) (CB.activeSetting x.2)
  inj' := by
    intro x y h
    apply Prod.ext
    · have he := congrFun h (CB.next i)
      simp only [CB.inRole_second,CB.activeSetting,Fin.mk.injEq] at he
      exact Fin.ext he
    · have he := congrFun h (CB.next (CB.next i))
      simp only [CB.inRole_third,CB.activeSetting,Fin.mk.injEq] at he
      exact Fin.ext he

theorem CB.activeEmbed_mem (i : Fin 3) (x : CB.Input) :
    x ∈ Finset.univ.map (CB.activeEmbed i) ↔
      x i = 2 ∧ x (CB.next i) ≠ 2 ∧ x (CB.next (CB.next i)) ≠ 2 := by
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp h
    change CB.inRole i 2 (CB.activeSetting p.1) (CB.activeSetting p.2) i = 2 ∧
      CB.inRole i 2 (CB.activeSetting p.1) (CB.activeSetting p.2) (CB.next i) ≠ 2 ∧
      CB.inRole i 2 (CB.activeSetting p.1) (CB.activeSetting p.2) (CB.next (CB.next i)) ≠ 2
    simp only [CB.inRole_first, CB.inRole_second, CB.inRole_third, true_and]
    constructor <;> intro hh
    · have := congrArg Fin.val hh
      change p.1.val = 2 at this
      omega
    · have := congrArg Fin.val hh
      change p.2.val = 2 at this
      omega
  · rintro ⟨hi,hj,hk⟩
    have hp (t : Fin 3) (ht : t ≠ 2) : t.val < 2 := by
      have hh : t.val ≠ 2 := fun h => ht (Fin.ext h)
      omega
    let p : Fin 2 × Fin 2 :=
      (⟨(x (CB.next i)).val,hp _ hj⟩, ⟨(x (CB.next (CB.next i))).val,hp _ hk⟩)
    refine Finset.mem_map.mpr ⟨p,Finset.mem_univ _,?_⟩
    change CB.inRole i 2 (x (CB.next i)) (x (CB.next (CB.next i))) = x
    rw [← hi, CB.inRole_ext]

theorem CB.sum_active_slice {R : Type} [AddCommMonoid R]
    (i : Fin 3) (F : CB.Input → R) :
    (∑ x : CB.Input, if x i = 2 ∧ x (CB.next i) ≠ 2 ∧ x (CB.next (CB.next i)) ≠ 2
        then F x else 0) =
      ∑ p : Fin 2 × Fin 2, F (CB.inRole i 2 (CB.activeSetting p.1) (CB.activeSetting p.2)) := by
  classical
  have h : Finset.univ.filter (fun x : CB.Input => x i = 2 ∧
      x (CB.next i) ≠ 2 ∧ x (CB.next (CB.next i)) ≠ 2) = Finset.univ.map (CB.activeEmbed i) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,CB.activeEmbed_mem]
  rw [← Finset.sum_filter,h,Finset.sum_map]
  rfl

noncomputable def CB.joint {D : ℕ} (ρ : CB.State D) (M : CB.Measurements D) : ℝ :=
  ∑ a : CB.Output, if (Finset.univ.filter (fun p => a p = 1)).card = 1
    then CB.born D ρ M (fun _ => 2) a else 0

theorem CB.joint_coeff {D : ℕ} (ρ : CB.State D) (M : CB.Measurements D) :
    (∑ x, ∑ a, (CB.jointTerm x a:ℝ)*CB.born D ρ M x a) = CB.joint ρ M := by
  classical
  unfold CB.jointTerm CB.joint
  have h (x : CB.Input) : (∀ p, x p=2) ↔ x = (fun _ => 2) := ⟨funext,fun e p => congrFun e p⟩
  simp_rw [h, ← Finset.sum_comm (s := (Finset.univ : Finset CB.Output))
    (t := (Finset.univ : Finset CB.Input))]
  simp only [ite_and, apply_ite Int.cast, Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem CB.joint_le {D : ℕ} {ρ : CB.State D} {M : CB.Measurements D} (h : CB.valid D ρ M) :
    CB.joint ρ M ≤ 1 := by
  rw [← CB.born_sum h (fun _ => 2)]
  refine Finset.sum_le_sum (fun a _ => ?_)
  split_ifs
  · exact le_rfl
  · exact CB.born_nonneg h _ a

theorem CB.liftSum {D : ℕ} (ρ : CB.State D) (M : CB.Measurements D)
    (i : Fin 3) :
    (∑ x, ∑ a, (CB.liftTerm i x a:ℝ)*CB.born D ρ M x a) =
      ∑ p : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
        ((-1:ℝ)^(b.1.val+b.2.val+p.1.val*p.2.val))*
        CB.born D ρ M (CB.inRole i 2 (CB.activeSetting p.1) (CB.activeSetting p.2))
          (CB.inRole i 1 b.1 b.2) := by
  classical
  let j := CB.next i
  let k := CB.next j
  have he (x : CB.Input) :
      (∑ a, (CB.liftTerm i x a:ℝ)*CB.born D ρ M x a) =
      if x i = 2 ∧ x j ≠ 2 ∧ x k ≠ 2 then
        ∑ a : CB.Output, if a i = 1 then
          (-1:ℝ)^((a j).val+(a k).val+(x j).val*(x k).val)*CB.born D ρ M x a else 0
      else 0 := by
    by_cases h : x i = 2 ∧ x j ≠ 2 ∧ x k ≠ 2
    · rw [ite_eq_left h]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h' : a i = 1 <;> simp [CB.liftTerm,j,k,h.1,h.2.1,h.2.2,h']
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro a _
      have h' : ¬ (x i = 2 ∧ a i = 1 ∧ x j ≠ 2 ∧ x k ≠ 2) :=
        fun e => h ⟨e.1,e.2.2⟩
      simp [CB.liftTerm,j,k,h']
  simp_rw [he]
  rw [CB.sum_active_slice]
  simp_rw [CB.sum_role_slice]
  change (∑ p : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
    (-1:ℝ)^((CB.inRole i (1:Fin 2) b.1 b.2 (CB.next i)).val +
      (CB.inRole i (1:Fin 2) b.1 b.2 (CB.next (CB.next i))).val +
      (CB.inRole i 2 (CB.activeSetting p.1) (CB.activeSetting p.2) (CB.next i)).val *
      (CB.inRole i 2 (CB.activeSetting p.1) (CB.activeSetting p.2) (CB.next (CB.next i))).val) *
    CB.born D ρ M _ (CB.inRole i 1 b.1 b.2)) = _
  simp only [CB.inRole_second, CB.inRole_third, CB.activeSetting]

theorem CB.heraldSum {D : ℕ} (ρ : CB.State D) (M : CB.Measurements D) (i : Fin 3) :
    (∑ x, ∑ a, (CB.heraldTerm i x a:ℝ)*CB.born D ρ M x a) =
      ∑ b : Fin 2 × Fin 2, CB.born D ρ M (CB.inRole i 2 0 0) (CB.inRole i 1 b.1 b.2) := by
  classical
  have he (x : CB.Input) :
      (x i = 2 ∧ x (CB.next i) = 0 ∧ x (CB.next (CB.next i)) = 0) ↔ x = CB.inRole i 2 0 0 := by
    constructor
    · rintro ⟨hi,hj,hk⟩
      exact (CB.inRole_ext i x).symm.trans (congrArg₂ (CB.inRole i (x i)) hj hk |>.trans
        (congrArg (fun y => CB.inRole i y 0 0) hi))
    · rintro rfl
      simp only [CB.inRole_first,CB.inRole_second,CB.inRole_third,true_and]
  have hf (x : CB.Input) (a : CB.Output) :
      (CB.heraldTerm i x a:ℝ)*CB.born D ρ M x a =
      if x = CB.inRole i 2 0 0 then if a i = 1 then CB.born D ρ M x a else 0 else 0 := by
    simp only [CB.heraldTerm]
    by_cases hx : x = CB.inRole i 2 0 0
    · have h := (he x).mpr hx
      simp only [hx,CB.inRole_first,CB.inRole_second,CB.inRole_third,true_and,ite_true,apply_ite Int.cast, Int.cast_one,
        Int.cast_zero,ite_mul,one_mul,zero_mul]
    · have h : ¬ (x i = 2 ∧ x (CB.next i) = 0 ∧ x (CB.next (CB.next i)) = 0 ∧ a i = 1) :=
        fun hh => hx ((he x).mp ⟨hh.1,hh.2.1,hh.2.2.1⟩)
      simp [h,hx]
  simp_rw [hf]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [CB.sum_role_slice]
