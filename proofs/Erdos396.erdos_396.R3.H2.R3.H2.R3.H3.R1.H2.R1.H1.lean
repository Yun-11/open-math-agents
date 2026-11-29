import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1

open Finset in
theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1.H1 := by
  intro k k' n hle h p hp
  refine le_trans ?_ (h p hp)
  apply sum_le_sum_of_subset_of_nonneg
  · exact range_subset_range.mpr (by omega)
  · intro x _ _; exact Nat.zero_le _
