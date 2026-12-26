import Target
import CyclicLocal
import CyclicSymmetricWitness
import CyclicExclusion

open scoped BigOperators Matrix

theorem CB.target_consumer (β : CB.Input → CB.Output → ℝ)
    (hrot : ∀ x a, β (x ∘ CB.next) (a ∘ CB.next) = β x a)
    (hlocal : ∀ f : Fin 3 → Fin 3 → Fin 2, (∑ x, β x (fun p => f p (x p))) < 1)
    (hupper : ∀ D (ρ : CB.State D) M, 0 < D → CB.valid D ρ M → CB.value β D ρ M ≤ 1)
    (h₂ : ∃ (ρ : CB.State 2) (M : CB.Measurements 2), CB.valid 2 ρ M ∧ CB.value β 2 ρ M = 1)
    (h₁ : ∀ D (ρ : CB.State D) M, 0 < D → D < 2 → CB.valid D ρ M → CB.value β D ρ M < 1)
    (hcommon : ∀ (ρ : CB.State 2) M, CB.valid 2 ρ M → CB.cyclic 2 ρ M → CB.value β 2 ρ M < 1)
    (h₃ : ∃ (ρ : CB.State 3) (M : CB.Measurements 3), CB.valid 3 ρ M ∧ CB.cyclic 3 ρ M ∧ CB.value β 3 ρ M = 1) :
    wishpool_target_prop := by
  exact ⟨3,3,2,le_rfl,by decide,le_rfl,β,1,2,by decide,hrot,hlocal,hupper,h₂,h₁,hcommon,3,by decide,h₃⟩

theorem wishpool_solution : wishpool_target_prop :=
  CB.target_consumer CB.beta CB.beta_cyclic CB.beta_local
    (fun _ _ _ _ h => CB.beta_upper h)
    CB.qubit_attainment CB.small_dim_strict
    (fun _ _ h hc => CB.cyclic_qubit_strict h hc)
    CB.qutrit_attainment
