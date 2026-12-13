import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2

/-!
# Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H2

Write `a = 2 ^ k m` with `m` odd (`k = v₂(a) ≥ 1`). Then `2 ^ (2 ^ k) + 1 ∣ (2 ^ (2 ^ k)) ^ m + 1 = 2 ^ a + 1`, which divides `∏_{p ∣ n} (1 + p ^ e_p) = 2 n`; the Fermat number is odd, so its prime divisors are odd prime factors of `n`, and `2 ^ k ≥ 2` gives `2 ^ (2 ^ k) + 1 ≥ 5`.
-/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2
-- Credit: @SulkBash

namespace Erdos1052R2Lin

open Finset

/-- `∏ (1 + p ^ e_p) = 2 n` for unitary perfect `n` (`sum_udiv_eq_prod`, `sum_udiv_of_isUnitaryPerfect`
of reduction Erdos1052.erdos_1052.R2). -/
lemma prod2n {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod h.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h).2

lemma two_mem {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ n.factorization 2) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha, hn0⟩

/-- An odd prime dividing a divisor of `2 n` divides `n` and is an odd prime factor. -/
lemma mem_erase_of_dvd {n q m : ℕ} (hn0 : n ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2) (hqm : q ∣ m)
    (hm : m ∣ 2 * n) : q ∈ n.primeFactors.erase 2 := by
  have hq2n := hqm.trans hm
  have hqn : q ∣ n := by
    rcases (Nat.Prime.dvd_mul hq).mp hq2n with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) hq2
    · exact h
  exact mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩⟩

lemma fermat_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    1 + 2 ^ n.factorization 2 ∣ 2 * n := by
  rw [← prod2n hn]
  exact dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) (two_mem hn.2.ne' ha)

end Erdos1052R2Lin

open Finset Erdos1052R2Lin in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2.H2 := by
  intro n hn ha4 hk
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ n.factorization 2 := by omega
  set a := n.factorization 2 with ha_def
  set k := a.factorization 2 with hk_def
  have ha0 : a ≠ 0 := by omega
  have hdec : 2 ^ k * ordCompl[2] a = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hm : Odd (ordCompl[2] a) := by
    have hc := Nat.coprime_ordCompl Nat.prime_two ha0
    have h2 : ¬ 2 ∣ ordCompl[2] a := fun h => by
      have := Nat.Coprime.eq_one_of_dvd hc h
      omega
    exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h2)
  have hdvdF : 2 ^ (2 ^ k) + 1 ∣ 2 ^ a + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1 hm
    rw [one_pow, ← pow_mul, hdec] at h
    exact h
  have hF : 2 ^ (2 ^ k) + 1 ∣ 2 * n := hdvdF.trans (by rw [add_comm]; exact fermat_dvd hn ha1)
  have hk1 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hev : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by omega)
  have hodd : ¬ 2 ∣ 2 ^ (2 ^ k) + 1 := by
    generalize 2 ^ (2 ^ k) = w at hev ⊢
    omega
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.mp hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hodd hqd
    exact mem_erase_of_dvd hn0 hqp hq2 hqd hF
  · have : 2 ^ 2 ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) hk1
    omega
  · exact Nat.odd_iff.mpr (by omega)
