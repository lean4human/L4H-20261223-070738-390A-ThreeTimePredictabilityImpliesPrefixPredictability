import Mathlib
import Target

open scoped BigOperators

theorem wishpool_solution : wishpool_target_prop := by
  intro P p12 hp hc hm ⟨a,b⟩
  rw [hm a b,Fintype.sum_bool]
  rcases hc (a,b,false) with h0|h1
  · simpa [h0] using hc (a,b,true)
  · rcases hc (a,b,true) with h0|h2
    · exact Or.inr (by simp [h0,h1])
    · have hne : (a,b,false) ≠ (a,b,true) := by simp
      have hsub : ({(a,b,false),(a,b,true)} : Finset (Bool × Bool × Bool)) ⊆
          Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hp.1 s)
      rw [Finset.sum_pair hne,h1,h2,hp.2] at hle
      norm_num at hle
