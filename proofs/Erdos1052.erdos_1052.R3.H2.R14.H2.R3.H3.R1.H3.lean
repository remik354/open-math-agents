import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R14.H2.R3.H3.R1.H3
-- Credit: @quenzburn

open Finset

namespace T3

open Finset

theorem v2pe (p e : ℕ) :
    padicValNat 2 (p ^ e + 1) ≤ if Odd e then padicValNat 2 (p + 1) else 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Nat.even_or_odd p with hp | hp
  · -- p even
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · have : ¬ 2 ∣ p ^ e + 1 := by
        have : Even (p ^ e) := hp.pow_of_ne_zero (by omega)
        rw [← even_iff_two_dvd]; intro h
        exact (Nat.not_even_iff_odd.mpr (this.add_one)) h
      rw [padicValNat.eq_zero_of_not_dvd this]
      split_ifs <;> omega
  · split_ifs with he
    · -- p odd, e odd
      obtain ⟨t, rfl⟩ := he
      set k := padicValNat 2 (p + 1)
      have hk : 2 ^ k ∣ p + 1 := pow_padicValNat_dvd
      have hk1 : 1 ≤ k := by
        have : 2 ∣ p + 1 := by
          rw [← even_iff_two_dvd]; exact hp.add_one
        exact one_le_padicValNat_of_dvd (by omega) this
      have hnk : ¬ 2 ^ (k + 1) ∣ p + 1 := pow_succ_padicValNat_not_dvd (by omega)
      have hsq : p ^ 2 ≡ 1 [MOD 2 ^ (k + 1)] := by
        have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
        refine ((Nat.modEq_iff_dvd' h1).mpr ?_).symm
        have : p ^ 2 - 1 = (p + 1) * (p - 1) := by
          have := Nat.sq_sub_sq p 1
          rw [one_pow] at this
          rw [this]
        rw [this, pow_succ]
        refine Nat.mul_dvd_mul hk ?_
        obtain ⟨r, rfl⟩ := hp
        simp
      have hpe : p ^ (2 * t + 1) ≡ p [MOD 2 ^ (k + 1)] := by
        rw [pow_succ p (2 * t), pow_mul]
        have := (hsq.pow t).mul_right p
        simpa using this
      have hne : p ^ (2 * t + 1) + 1 ≠ 0 := by omega
      by_contra hc
      push Not at hc
      have : 2 ^ (k + 1) ∣ p ^ (2 * t + 1) + 1 := (padicValNat_dvd_iff_le hne).mpr hc
      exact hnk ((Nat.ModEq.dvd_iff (hpe.add_right 1) (dvd_refl _)).mp this)
    · -- p odd, e even
      have he' : Even e := Nat.not_odd_iff_even.mp he
      obtain ⟨t, rfl⟩ := he'
      have hne : p ^ (t + t) + 1 ≠ 0 := by omega
      by_contra hc
      push Not at hc
      have h4 : 2 ^ 2 ∣ p ^ (t + t) + 1 := (padicValNat_dvd_iff_le hne).mpr (by omega)
      have hx : Odd (p ^ t) := hp.pow
      obtain ⟨r, hr⟩ := hx
      have : p ^ (t + t) = (2 * r + 1) * (2 * r + 1) := by rw [pow_add, hr]
      rw [this] at h4
      have : (2 * r + 1) * (2 * r + 1) + 1 = 4 * (r * r + r) + 2 := by ring
      rw [this] at h4
      omega


end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R1.H3
  exact T3.v2pe
