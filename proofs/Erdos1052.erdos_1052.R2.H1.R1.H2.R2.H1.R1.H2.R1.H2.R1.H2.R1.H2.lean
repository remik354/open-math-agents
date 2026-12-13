import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

private lemma r2_prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne').symm.trans hsum

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by

  intro n hn q hq
  have hqm : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hbal := r2_prod_eq_two_mul hn
  have hqpow_dvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have ha := Nat.gcd_dvd_left (q ^ n.factorization q) (1 + q ^ n.factorization q)
    have hb := Nat.gcd_dvd_right (q ^ n.factorization q) (1 + q ^ n.factorization q)
    exact Nat.dvd_one.mp ((Nat.dvd_add_left ha).mp hb)
  have h1 : q ^ n.factorization q ∣ ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) := by
    have hd : q ^ n.factorization q ∣ 2 * n := dvd_mul_of_dvd_right hqpow_dvd 2
    rw [← hbal, ← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqm] at hd
    exact hcop.dvd_of_dvd_mul_left hd
  have h2 : 1 + q ^ n.factorization q ∣ 2 * (n / q ^ n.factorization q) := by
    have hd : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← hbal]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hqm
    have hmul : 2 * n = q ^ n.factorization q * (2 * (n / q ^ n.factorization q)) := by
      rw [mul_left_comm, Nat.mul_div_cancel' hqpow_dvd]
    rw [hmul] at hd
    exact hcop.symm.dvd_of_dvd_mul_left hd
  exact ⟨h1, h2⟩
