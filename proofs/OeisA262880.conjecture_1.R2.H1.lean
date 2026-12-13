import OMAReductions.R_OeisA262880_conjecture_1_R2

namespace OMA.P262880

def srch (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, p => P p || srch P f (p + 1)

theorem srchS (P : ℕ → Bool) : ∀ f p, srch P f p = true → ∃ q, p ≤ q ∧ P q = true := by
  intro f
  induction f with
  | zero => intro p h; simp [srch] at h
  | succ f ih =>
    intro p h
    simp only [srch, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨p, le_rfl, h⟩
    · obtain ⟨q, hq, h⟩ := ih _ h; exact ⟨q, by omega, h⟩

def T (a b n t : ℕ) : Bool :=
  decide (n = Nat.triangular (t % 11 + 1) + (t / 11 % 5) ^ 3 + a * (t / 55 % 5) ^ 3 + b * (t / 275) ^ 3)

set_option maxRecDepth 100000 in
theorem hgo : ∀ p ∈ OeisA262880.pairs1, ∀ n < 61, 0 < n → srch (T p.1 p.2 n) 1375 0 = true := by
  decide +kernel

end OMA.P262880

open OMA.P262880 in
theorem OMA.solution : OMA.R_OeisA262880_conjecture_1_R2.H1 := by
  intro p hp n h1 h2
  obtain ⟨t, -, ht⟩ := srchS _ _ _ (hgo p hp n (by omega) h1)
  simp only [T, decide_eq_true_eq] at ht
  exact ⟨_, _, _, _, by omega, ht⟩
