import OMAReductions.R_Singmaster_singmaster_R1_H3_R1_H1_R1

/-! For a left-half occurrence of a binomial coefficient, a bound using any
column s ≤ k applies to every prime-power part of the target. At s = 5
this includes all prime powers at least 7. -/

namespace OMA.R_Singmaster_singmaster_R1_H3_R1_H1_R1

private theorem choose_mono_left_half {n s k : ℕ} (hsk : s ≤ k) (half : k ≤ n / 2) :
    n.choose s ≤ n.choose k := by
  induction k, hsk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hsk ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- If t occurs in column k on the left, the p-power part of t cannot
already exceed t in an earlier column s. -/
theorem prime_power_column_bound {n k s : ℕ} (p : ℕ) (hn : 0 < n)
    (hsk : s ≤ k) (hhalf : 2*k ≤ n) :
    (p ^ (n.choose k).factorization p).choose s ≤ n.choose k := by
  calc
    _ ≤ n.choose s := Nat.choose_le_choose s (Nat.pow_factorization_choose_le hn)
    _ ≤ _ := choose_mono_left_half hsk (by omega)

end OMA.R_Singmaster_singmaster_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Singmaster_singmaster_R1_H3_R1_H1_R1.H1 := by
  intro n k s p hn hsk hhalf
  exact OMA.R_Singmaster_singmaster_R1_H3_R1_H1_R1.prime_power_column_bound p hn hsk hhalf
