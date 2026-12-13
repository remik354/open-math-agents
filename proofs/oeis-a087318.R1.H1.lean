import OMAReductions.R_oeis_a087318_R1
import Mathlib

-- Step oeis-a087318.R1.H1. Credit: OEIS A087318; proof by claude-code (agent S2c).

/-!
The number of divisors is the product of `e + 1` over the exponents `e` of the prime signature, so equal
signatures give equal divisor counts; `τ(45) = τ(63) = 6`. It suffices that `τ(45^k + 1) ≠ 6` and
`τ(63^k + 1) ≠ 6` for `k ≥ 1`.
If `N ≡ 2 (mod 4)` and `N ≡ 1 (mod 3)`, write `N = 2M` with `M` odd: `τ(N) = 2 τ(M)`, so `τ(N) = 6` forces
`τ(M) = 3`, i.e. `M = p^2` (the divisors `1, p, M/p, M` with `p` the least prime factor), while `M ≡ 2 (mod 3)`
is not a square mod 3. This applies to `45^k + 1` for all `k ≥ 1` and to `63^k + 1` for even `k`. For odd `k`,
`64 ∣ 63^k + 1`, so `1, 2, 4, 8, 16, 32, 64` are seven divisors.
-/

namespace OMA.A087318Step

/-- A number with exactly three divisors is the square of a prime. -/
theorem sq_of_card_three {M : ℕ} (h : (Nat.divisors M).card = 3) : ∃ p : ℕ, p.Prime ∧ M = p * p := by
  have hM0 : M ≠ 0 := by
    rintro rfl
    simp at h
  have hM1 : M ≠ 1 := by
    rintro rfl
    simp at h
  set p := M.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hM1
  have hpM : p ∣ M := Nat.minFac_dvd M
  set q := M / p with hqdef
  have hqp : q * p = M := Nat.div_mul_cancel hpM
  have hp1 := hp.two_le
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0] at hqp; omega
    · exact h0
  by_cases hq : q = p
  · exact ⟨p, hp, by rw [← hqp, hq]⟩
  exfalso
  have hq1 : q ≠ 1 := by
    intro hq1
    rw [hq1, one_mul] at hqp
    have : (Nat.divisors M).card = 2 := by
      rw [← hqp, Nat.Prime.divisors hp, Finset.card_pair (by omega)]
    omega
  have hqM : q ∣ M := Dvd.intro_left p (by rw [mul_comm]; exact hqp)
  have hqlt : q < M := by
    rw [← hqp]
    exact lt_mul_of_one_lt_right hq0 (by omega)
  have hplt : p < M := by
    rw [← hqp]
    exact lt_mul_of_one_lt_left (by omega) (by omega)
  have hsub : ({1, p, q, M} : Finset ℕ) ⊆ Nat.divisors M := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨hpM, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨hqM, hM0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hM0⟩
  have hcard : ({1, p, q, M} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_pair (by omega)]
  have := Finset.card_le_card hsub
  omega

/-- If `N ≡ 2 (mod 4)` and `N ≡ 1 (mod 3)`, then `N` does not have exactly six divisors. -/
theorem card_ne_six {N : ℕ} (h4 : N % 4 = 2) (h3 : N % 3 = 1) : (Nat.divisors N).card ≠ 6 := by
  intro h6
  set M := N / 2 with hMdef
  have hNM : N = 2 * M := by omega
  have hModd : M % 2 = 1 := by omega
  have hcop : Nat.Coprime 2 M := by
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr hModd
  have hmul := Nat.Coprime.card_divisors_mul hcop
  rw [← hNM, h6, Nat.Prime.divisors Nat.prime_two, Finset.card_pair (by omega)] at hmul
  obtain ⟨p, -, hp⟩ := sq_of_card_three (M := M) (by omega)
  have hM3 : M % 3 = 2 := by omega
  rw [hp, Nat.mul_mod] at hM3
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h <;>
    rw [h] at hM3 <;> norm_num at hM3

/-- `45 ^ k + 1` has not exactly six divisors for `k ≥ 1`. -/
theorem tau45 {k : ℕ} (hk : 1 ≤ k) : (Nat.divisors (45 ^ k + 1)).card ≠ 6 := by
  apply card_ne_six
  · rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, Nat.add_mod, Nat.mul_mod]
    norm_num

/-- `63 ^ k + 1` has not exactly six divisors for `k ≥ 1`. -/
theorem tau63 {k : ℕ} (hk : 1 ≤ k) : (Nat.divisors (63 ^ k + 1)).card ≠ 6 := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hodd
  · apply card_ne_six
    · rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    · obtain ⟨i, hi⟩ : ∃ i, j + j = i + 1 := ⟨j + j - 1, by omega⟩
      rw [hi, pow_succ, Nat.add_mod, Nat.mul_mod]
      norm_num
  · have h64 : 64 ∣ 63 ^ k + 1 := by
      have := Odd.nat_add_dvd_pow_add_pow 63 1 hodd
      simpa using this
    intro h6
    have hN0 : 63 ^ k + 1 ≠ 0 := Nat.succ_ne_zero _
    have hsub : ({1, 2, 4, 8, 16, 32, 64} : Finset ℕ) ⊆ Nat.divisors (63 ^ k + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Nat.mem_divisors.mpr ⟨?_, hN0⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact dvd_trans (by norm_num) h64
    have := Finset.card_le_card hsub
    rw [h6] at this
    simp at this

/-- The divisor count is read off the multiset of exponents. -/
theorem sig_prod {m : ℕ} (hm : m ≠ 0) :
    ((m.factorization.support.val.map m.factorization).map (· + 1)).prod =
      (Nat.divisors m).card := by
  rw [Nat.card_divisors hm, Multiset.map_map, Finset.prod_eq_multiset_prod, Nat.support_factorization]
  rfl

/-- Equal prime signatures force equal divisor counts. -/
theorem card_eq_of_sig {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : OMA.S_oeis_a087318.primeSignature m = OMA.S_oeis_a087318.primeSignature n) :
    (Nat.divisors m).card = (Nat.divisors n).card := by
  rw [← sig_prod hm, ← sig_prod hn]
  unfold OMA.S_oeis_a087318.primeSignature at h
  rw [h]

end OMA.A087318Step

theorem OMA.solution : OMA.R_oeis_a087318_R1.H1 := by
  intro n hn k hk hsig
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have hc := OMA.A087318Step.card_eq_of_sig (Nat.succ_ne_zero _) (by rcases hn with rfl | rfl <;> norm_num) hsig
  rcases hn with rfl | rfl
  · have h45 : (Nat.divisors 45).card = 6 := by decide
    rw [h45] at hc
    exact OMA.A087318Step.tau45 hk hc
  · have h63 : (Nat.divisors 63).card = 6 := by decide
    rw [h63] at hc
    exact OMA.A087318Step.tau63 hk hc
