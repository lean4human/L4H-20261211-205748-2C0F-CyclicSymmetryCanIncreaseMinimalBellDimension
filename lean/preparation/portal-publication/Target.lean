import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (N m n : ℕ), ∃ hN : 3 ≤ N,
    let next : Fin N → Fin N :=
      fun p => ⟨(p.val + 1) % N, Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 3) hN)⟩
    let State (D : ℕ) := Matrix (Fin N → Fin D) (Fin N → Fin D) ℂ
    let Measurements (D : ℕ) := Fin N → Fin m → Fin n → Matrix (Fin D) (Fin D) ℂ
    let positive (ι : Type) [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
      (∀ i j, A i j = star (A j i)) ∧
        ∀ v : ι → ℂ,
          0 ≤ (Finset.univ.sum fun i : ι =>
            Finset.univ.sum fun j : ι => star (v i) * A i j * v j).re
    let valid (D : ℕ) (ρ : State D) (M : Measurements D) : Prop :=
      positive (Fin N → Fin D) ρ ∧
        (Finset.univ.sum fun i : Fin N → Fin D => ρ i i) = 1 ∧
        (∀ (p : Fin N) (x : Fin m) (a : Fin n), positive (Fin D) (M p x a)) ∧
        ∀ (p : Fin N) (x : Fin m) (i j : Fin D),
          (Finset.univ.sum fun a : Fin n => M p x a i j) = (if i = j then 1 else 0)
    let cyclic (D : ℕ) (ρ : State D) (M : Measurements D) : Prop :=
      (∀ i j : Fin N → Fin D, ρ (i ∘ next) (j ∘ next) = ρ i j) ∧
        ∀ (p q : Fin N) (x : Fin m) (a : Fin n), M p x a = M q x a
    let born (D : ℕ) (ρ : State D) (M : Measurements D)
        (x : Fin N → Fin m) (a : Fin N → Fin n) : ℝ :=
      (Finset.univ.sum fun i : Fin N → Fin D =>
        Finset.univ.sum fun j : Fin N → Fin D =>
          ρ i j * (Finset.univ.prod fun p : Fin N => M p (x p) (a p) (j p) (i p))).re
    2 ≤ m ∧ 2 ≤ n ∧
      ∃ (β : (Fin N → Fin m) → (Fin N → Fin n) → ℝ) (q : ℝ) (d : ℕ),
        0 < d ∧
        (∀ (x : Fin N → Fin m) (a : Fin N → Fin n), β (x ∘ next) (a ∘ next) = β x a) ∧
        (∀ f : Fin N → Fin m → Fin n,
          (Finset.univ.sum fun x : Fin N → Fin m => β x (fun p => f p (x p))) < q) ∧
        (let value (D : ℕ) (ρ : State D) (M : Measurements D) : ℝ :=
           Finset.univ.sum fun x : Fin N → Fin m =>
             Finset.univ.sum fun a : Fin N → Fin n => β x a * born D ρ M x a
         (∀ (D : ℕ) (ρ : State D) (M : Measurements D),
           0 < D → valid D ρ M → value D ρ M ≤ q) ∧
         (∃ (ρ : State d) (M : Measurements d), valid d ρ M ∧ value d ρ M = q) ∧
         (∀ (D : ℕ) (ρ : State D) (M : Measurements D),
           0 < D → D < d → valid D ρ M → value D ρ M < q) ∧
         (∀ (ρ : State d) (M : Measurements d),
           valid d ρ M → cyclic d ρ M → value d ρ M < q) ∧
         ∃ D : ℕ, d < D ∧ ∃ (ρ : State D) (M : Measurements D),
           valid D ρ M ∧ cyclic D ρ M ∧ value D ρ M = q)
