import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1

namespace OMA.Helpers

set_option maxHeartbeats 4000000 in
private lemma erdos1135_core (N D : ℤ) (hD : 0 < D) (hDlt : D < N) (h3 : D < 3 * (N - 2)) :
    D ^ 6 * (3 * N - 2 * D - 2) < N ^ 6 * (N - 2) := by
  have hNN : (0 : ℤ) ≤ D := le_of_lt hD
  have hN0 : (0 : ℤ) ≤ N := by linarith
  have hN2 : 0 < N - 2 := by linarith
  have h5 : D ^ 5 ≤ N ^ 5 := pow_le_pow_left₀ hNN (le_of_lt hDlt) 5
  have h4 : D ^ 5 ≤ N ^ 4 * D := by
    have h := pow_le_pow_left₀ hNN (le_of_lt hDlt) 4
    have hm := mul_le_mul_of_nonneg_right h hNN
    calc D ^ 5 = D ^ 4 * D := by ring
      _ ≤ N ^ 4 * D := hm
  have h33 : D ^ 5 ≤ N ^ 3 * D ^ 2 := by
    have h := pow_le_pow_left₀ hNN (le_of_lt hDlt) 3
    have hm := mul_le_mul_of_nonneg_right h (by positivity : (0:ℤ) ≤ D ^ 2)
    calc D ^ 5 = D ^ 3 * D ^ 2 := by ring
      _ ≤ N ^ 3 * D ^ 2 := hm
  have h22 : D ^ 5 ≤ N ^ 2 * D ^ 3 := by
    have h := pow_le_pow_left₀ hNN (le_of_lt hDlt) 2
    have hm := mul_le_mul_of_nonneg_right h (by positivity : (0:ℤ) ≤ D ^ 3)
    calc D ^ 5 = D ^ 2 * D ^ 3 := by ring
      _ ≤ N ^ 2 * D ^ 3 := hm
  have h11 : D ^ 5 ≤ N * D ^ 4 := by
    have h := pow_le_pow_left₀ hNN (le_of_lt hDlt) 1
    have hm := mul_le_mul_of_nonneg_right h (by positivity : (0:ℤ) ≤ D ^ 4)
    calc D ^ 5 = D ^ 1 * D ^ 4 := by ring
      _ ≤ N ^ 1 * D ^ 4 := hm
      _ = N * D ^ 4 := by ring
  have hM : 6 * D ^ 5 ≤ N ^ 5 + N ^ 4 * D + N ^ 3 * D ^ 2 + N ^ 2 * D ^ 3 + N * D ^ 4 + D ^ 5 := by
    linarith [h5, h4, h33, h22, h11]
  have hMd : 6 * D ^ 5 * (N - 2)
      ≤ (N ^ 5 + N ^ 4 * D + N ^ 3 * D ^ 2 + N ^ 2 * D ^ 3 + N * D ^ 4 + D ^ 5) * (N - 2) := by
    exact mul_le_mul_of_nonneg_right hM (le_of_lt hN2)
  have hD5 : 0 < D ^ 5 := pow_pos hD 5
  have hlt : 2 * D ^ 6 < 6 * D ^ 5 * (N - 2) := by
    nlinarith [h3, hD5]
  have hkey : 2 * D ^ 6
      < (N ^ 5 + N ^ 4 * D + N ^ 3 * D ^ 2 + N ^ 2 * D ^ 3 + N * D ^ 4 + D ^ 5) * (N - 2) :=
    lt_of_lt_of_le hlt hMd
  have hid : N ^ 6 * (N - 2) - D ^ 6 * (3 * N - 2 * D - 2)
      = (N - D) * ((N ^ 5 + N ^ 4 * D + N ^ 3 * D ^ 2 + N ^ 2 * D ^ 3 + N * D ^ 4 + D ^ 5) * (N - 2)
          - 2 * D ^ 6) := by ring
  have hNs : 0 < N - D := by linarith
  have hprod : 0 < N ^ 6 * (N - 2) - D ^ 6 * (3 * N - 2 * D - 2) := by
    rw [hid]
    exact mul_pos hNs (by linarith)
  linarith

set_option maxHeartbeats 4000000 in
private lemma erdos1135_main (n s : ℕ) (hn : 2048 < n) (hs : 1 ≤ s) :
    (n - s) ^ 6 * (n - 2 + 2 * s) < n ^ 6 * (n - 2) := by
  rcases lt_or_ge s n with hlt | hge
  · have hsle : s ≤ n := le_of_lt hlt
    have h2 : 2 ≤ n := by omega
    have hc1 : ((n - s : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) := by omega
    have hc2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have hc3 : ((n - 2 + 2 * s : ℕ) : ℤ) = (n : ℤ) - 2 + 2 * (s : ℤ) := by omega
    have hDpos : (0 : ℤ) < (n : ℤ) - (s : ℤ) := by
      have h' : (s : ℤ) < (n : ℤ) := by exact_mod_cast hlt
      linarith
    have hDlt : (n : ℤ) - (s : ℤ) < (n : ℤ) := by
      have h' : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs
      linarith
    have h3 : (n : ℤ) - (s : ℤ) < 3 * ((n : ℤ) - 2) := by
      have h1 : (2048 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      have h2' : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
      linarith
    have hmain : (((n - s) ^ 6 * (n - 2 + 2 * s) : ℕ) : ℤ) < (((n ^ 6 * (n - 2) : ℕ)) : ℤ) := by
      have key := erdos1135_core (n : ℤ) ((n : ℤ) - (s : ℤ)) hDpos hDlt h3
      have he : 3 * (n : ℤ) - 2 * ((n : ℤ) - (s : ℤ)) - 2 = (n : ℤ) - 2 + 2 * (s : ℤ) := by ring
      rw [he] at key
      calc (((n - s) ^ 6 * (n - 2 + 2 * s) : ℕ) : ℤ)
          = ((n - s : ℕ) : ℤ) ^ 6 * ((n - 2 + 2 * s : ℕ) : ℤ) := by push_cast; ring
        _ = ((n : ℤ) - (s : ℤ)) ^ 6 * ((n : ℤ) - 2 + 2 * (s : ℤ)) := by rw [hc1, hc3]
        _ < (n : ℤ) ^ 6 * ((n : ℤ) - 2) := key
        _ = (((n ^ 6 * (n - 2) : ℕ)) : ℤ) := by push_cast [hc2]; ring
    exact_mod_cast hmain
  · have hle : n ≤ s := hge
    have hz : n - s = 0 := Nat.sub_eq_zero_of_le hle
    rw [hz, Nat.zero_pow (by norm_num : 0 < 6), Nat.zero_mul]
    have hp : 0 < n ^ 6 * (n - 2) := Nat.mul_pos (by positivity) (by omega)
    omega

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1.H2 := by
  intro n s hn hs
  exact OMA.Helpers.erdos1135_main n s hn hs
