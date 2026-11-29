import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R1

open EuclideanGeometry

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R1.H1 := by
  intro c S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact collinear_empty ℝ (EuclideanSpace ℝ (Fin 2))
  · rw [collinear_iff_of_mem hp₀]
    refine ⟨EuclideanSpace.single (1 : Fin 2) 1, fun p hp => ⟨p 1 - p₀ 1, ?_⟩⟩
    ext i
    fin_cases i <;> simp [hS p hp, hS p₀ hp₀]
