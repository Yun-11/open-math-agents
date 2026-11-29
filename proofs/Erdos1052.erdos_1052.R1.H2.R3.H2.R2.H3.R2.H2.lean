import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2
-- Credit: @leadx
-- H2 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R2.H2 := by
  intro p e hp hp2 h
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hpe : p ^ e ≡ 1 [MOD 4] := by
    rcases h with he | h1
    · obtain ⟨j, rfl⟩ := he
      have hp2sq : p ^ 2 ≡ 1 [MOD 4] := by
        obtain ⟨k, rfl⟩ := hpodd
        unfold Nat.ModEq
        rw [show (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 by ring]
        omega
      have hpp : p ^ (j + j) = (p ^ 2) ^ j := by rw [← pow_mul]; ring_nf
      rw [hpp]
      simpa using hp2sq.pow j
    · have hp1 : p ≡ 1 [MOD 4] := by unfold Nat.ModEq; omega
      simpa using hp1.pow e
  have hmod : (1 + p ^ e) % 4 = 2 := by
    have := Nat.ModEq.add (Nat.ModEq.refl (1 : ℕ) (n := 4)) hpe
    unfold Nat.ModEq at this
    simp only [Nat.reduceAdd] at this
    exact this
  have hn : 1 + p ^ e ≠ 0 := by omega
  have hp2' : Nat.Prime 2 := by norm_num
  have hdvd : 2 ^ 1 ∣ 1 + p ^ e := by
    rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hndvd : ¬ (2 ^ 2 ∣ 1 + p ^ e) := by
    rw [Nat.dvd_iff_mod_eq_zero]; norm_num; omega
  have h1 := (hp2'.pow_dvd_iff_le_factorization (p := 2) (n := 1 + p ^ e) hn).mp hdvd
  have h2 := (hp2'.pow_dvd_iff_le_factorization (p := 2) (n := 1 + p ^ e) hn).not.mp hndvd
  omega
