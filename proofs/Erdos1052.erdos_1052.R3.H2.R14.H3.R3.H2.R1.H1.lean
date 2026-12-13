import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H2.R1.H1
-- Credit: @quenzburn

open Finset

namespace T3

lemma ord_neg (P r d : ℕ) (hP : P.Prime) (hd : 0 < d) (ho : orderOf (r : ZMod P) = 2 * d) :
    P ∣ r ^ d + 1 := by
  have := Fact.mk hP
  have h1 : ((r : ZMod P) ^ d) * ((r : ZMod P) ^ d) = 1 := by
    rw [← pow_add, ← two_mul, ← ho, pow_orderOf_eq_one]
  have h2 : (r : ZMod P) ^ d ≠ 1 := pow_ne_one_of_lt_orderOf hd.ne' (by omega)
  have h3 := (mul_self_eq_one_iff.1 h1).resolve_left h2
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h3]; ring

open Finset

end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1.H1
  exact T3.ord_neg
