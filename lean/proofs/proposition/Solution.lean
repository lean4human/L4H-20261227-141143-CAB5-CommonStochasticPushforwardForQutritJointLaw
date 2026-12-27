import Target

open Finset
theorem wishpool_solution : wishpool_target_prop := by
  intro s l hs hl
  refine ⟨?_,?_,?_⟩
  · intro a b
    simp only [routSameMapProbability,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,sum_mul]
    exact sum_comm
  · intro a b
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hs.1 a i) (hl.1 i j)) (hs.1 b j)
  · have marginal (a : Fin 5) :
        ∑ b, routSameMapProbability s l a b = ∑ i, ∑ j, s a i * l i j := by
      unfold routSameMapProbability
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← mul_sum,hs.2,mul_one]
    simp_rw [marginal]
    rw [sum_comm]
    refine Eq.trans ?_ hl.2
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp_rw [← Finset.sum_mul,hs.2,one_mul]
