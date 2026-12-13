import OMAReductions.R_oeis_a216231_R1

namespace OMA.A216231

open OMA.S_oeis_a216231

open OMA.R_oeis_a216231_R1 (H1)

private lemma length_seq (n : ℕ) : (seqList n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seqList, ih]

private lemma stable {m n i : ℕ} (h : m ≤ n) (hi : i < m + 2) :
    (seqList n).getD i 0 = (seqList m).getD i 0 := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [seqList, List.getD_append, ih]
    rw [length_seq]
    omega

private lemma in_prefix {n i : ℕ} (hi : i < n + 2) :
    (seqList n).getD i 0 = a i := by
  unfold a
  rcases le_total i n with h | h
  · exact stable h (by omega)
  · exact (stable h hi).symm

private lemma next_eq (n : ℕ) : a (n + 2) = step (seqList n) := by
  unfold a
  rw [stable (m := n + 1) (by omega) (by omega), seqList, List.getD_append_right]
  · rw [length_seq, Nat.sub_self]
    rfl
  · rw [length_seq]

/-- Every update adds a previous term. If no prime was reached, it adds the
immediate older predecessor as in the Fibonacci recurrence. -/
theorem updates (n : ℕ) :
    ∃ k ≤ n, (0 < n → 0 < k) ∧ a (n + 2) = a (n + 1) + a k ∧
      (¬(a (n + 2)).Prime → k = n) := by
  rw [next_eq]
  unfold step
  simp only [length_seq, show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel]
  rw [in_prefix (i := n + 1) (by omega)]
  split
  · rename_i k hk
    have hm : k ∈ ((List.range (n + 1)).filter
        (fun j => 0 < j ∧ (a (n + 1) + (seqList n).getD j 0).Prime)) :=
      List.mem_of_getLast? hk
    have h := List.mem_filter.mp hm
    have hl := List.mem_range.mp h.1
    have hh : 0 < k ∧ (a (n + 1) + (seqList n).getD k 0).Prime := by simpa using h.2
    refine ⟨k, by omega, fun _ => hh.1, congrArg (a (n + 1) + ·) (in_prefix (n := n) (i := k) (by omega)), ?_⟩
    exact fun hn => (hn hh.2).elim
  · refine ⟨n, le_rfl, id, ?_, fun _ => rfl⟩
    rw [in_prefix (i := n) (by omega)]

theorem monotone_a : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => decide
  | succ n =>
    obtain ⟨k, _, _, he, _⟩ := updates n
    rw [he]
    omega

theorem fallback (n : ℕ) (h : ¬(a (n + 2)).Prime) :
    a (n + 2) = a n + a (n + 1) := by
  obtain ⟨k, _, _, he, hk⟩ := updates n
  rw [he, hk h, Nat.add_comm]

theorem local_dynamics : OMA.R_oeis_a216231_R1.H2 := ⟨monotone_a, fallback⟩

end OMA.A216231

theorem OMA.solution : OMA.R_oeis_a216231_R1.H2 := OMA.A216231.local_dynamics
