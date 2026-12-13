import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H1.R2.H2.R1.H3
-- Credit: @quenzburn

open Finset

namespace T3

open Finset

theorem dec6 (k n : ℕ) (hn : 0 < n) (hd : 6 ^ k ∣ n) :
    ∃ a b m : ℕ, k ≤ a ∧ k ≤ b ∧ 0 < m ∧ Nat.Coprime m 6 ∧ n = 2 ^ a * 3 ^ b * m := by
  have h2 := Nat.ordProj_mul_ordCompl_eq_self n 2
  set n1 := ordCompl[2] n with hn1
  have hn1z : n1 ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; omega
  have h3 := Nat.ordProj_mul_ordCompl_eq_self n1 3
  set m := ordCompl[3] n1 with hm
  have hmz : m ≠ 0 := by
    intro h; rw [h, mul_zero] at h3; exact hn1z h3.symm
  have c2 : Nat.Coprime 2 n1 := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have c3 : Nat.Coprime 3 m := Nat.coprime_ordCompl Nat.prime_three hn1z
  have c2m : Nat.Coprime 2 m := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ h3) c2
  refine ⟨n.factorization 2, n1.factorization 3, m, ?_, ?_, Nat.pos_of_ne_zero hmz, ?_, ?_⟩
  · have : 2 ^ k ∣ n := dvd_trans (pow_dvd_pow_of_dvd (by norm_num) k) hd
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp this
  · have h3n : 3 ^ k ∣ n := dvd_trans (pow_dvd_pow_of_dvd (by norm_num) k) hd
    have hc : Nat.Coprime (3 ^ k) (2 ^ n.factorization 2) :=
      Nat.Coprime.pow _ _ (by norm_num)
    have : 3 ^ k ∣ n1 := by
      rw [← h2] at h3n
      exact hc.dvd_of_dvd_mul_left h3n
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hn1z).mp this
  · have : (6 : ℕ) = 2 * 3 := by norm_num
    rw [this]
    exact Nat.Coprime.mul_right c2m.symm c3.symm
  · rw [mul_assoc, h3, h2]

end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H2_R1.H3
  exact T3.dec6
