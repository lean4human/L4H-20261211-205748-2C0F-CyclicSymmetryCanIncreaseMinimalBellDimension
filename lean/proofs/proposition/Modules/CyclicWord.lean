import CyclicScore

def CB.inRole {ι : Type} (i : Fin 3) (a b c : ι) : Fin 3 → ι :=
  fun p => if p=i then a else if p=CB.next i then b else c

theorem CB.inRole_first {ι : Type} (i : Fin 3) (a b c : ι) : CB.inRole i a b c i = a := by
  simp [CB.inRole]

theorem CB.inRole_second {ι : Type} (i : Fin 3) (a b c : ι) : CB.inRole i a b c (CB.next i) = b := by
  have h : CB.next i ≠ i := by revert i; decide
  simp [CB.inRole,h]

theorem CB.inRole_third {ι : Type} (i : Fin 3) (a b c : ι) :
    CB.inRole i a b c (CB.next (CB.next i)) = c := by
  have h₁ : CB.next (CB.next i) ≠ i := by revert i; decide
  have h₂ : CB.next (CB.next i) ≠ CB.next i := by revert i; decide
  simp [CB.inRole,h₁,h₂]

theorem CB.inRole_ext {ι : Type} (i : Fin 3) (v : Fin 3 → ι) :
    CB.inRole i (v i) (v (CB.next i)) (v (CB.next (CB.next i))) = v := by
  ext p
  have h : p=i ∨ p=CB.next i ∨ p=CB.next (CB.next i) := by revert i p; decide
  rcases h with h | h | h
  · rw [h,CB.inRole_first]
  · rw [h,CB.inRole_second]
  · rw [h,CB.inRole_third]

def CB.slotPair {ι : Type} (i : Fin 3) (a : ι) : (ι × ι) ↪ (Fin 3 → ι) where
  toFun b := CB.inRole i a b.1 b.2
  inj' := by
    intro x y h
    apply Prod.ext
    · simpa only [CB.inRole_second] using congrFun h (CB.next i)
    · simpa only [CB.inRole_third] using congrFun h (CB.next (CB.next i))

theorem CB.slotPair_mem {ι : Type} [Fintype ι] (i : Fin 3) (a : ι) (v : Fin 3 → ι) :
    v ∈ Finset.univ.map (CB.slotPair i a) ↔ v i = a := by
  constructor
  · intro h
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp h
    exact CB.inRole_first i a b.1 b.2
  · intro h
    exact Finset.mem_map.mpr ⟨(v (CB.next i),v (CB.next (CB.next i))),Finset.mem_univ _,
      (by change CB.inRole i a (v (CB.next i)) (v (CB.next (CB.next i))) = v
          rw [← h]; apply CB.inRole_ext)⟩

theorem CB.sum_role_slice {ι R : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid R]
    (i : Fin 3) (a : ι) (F : (Fin 3 → ι) → R) :
    (∑ v, if v i = a then F v else 0) = ∑ b : ι × ι, F (CB.inRole i a b.1 b.2) := by
  classical
  have h : Finset.univ.filter (fun v : Fin 3 → ι => v i = a) =
    Finset.univ.map (CB.slotPair i a) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, CB.slotPair_mem]
  rw [← Finset.sum_filter, h, Finset.sum_map]
  rfl
