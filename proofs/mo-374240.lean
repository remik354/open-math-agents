import OMAStatements.S_mo_374240
import Mathlib

-- Problem: mo-374240
-- Upstream: https://mathoverflow.net/questions/374240
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux374240

open MvPolynomial OMA.S_mo_374240

theorem star (n k : ℕ) (σ : Jet n k ≃ₐ[ℂ] Jet n k) (I : Ideal (Jet n k))
    (h : ∀ m, σ (xJ n k m) - xJ n k m ∈ I) : ∀ c, σ c - c ∈ I := by
  intro c
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : (Ideal.Quotient.mk (idealOfVars (Fin n) ℂ ^ (k + 1))) (C a)
        = algebraMap ℂ (Jet n k) a := rfl
    rw [e, σ.commutes, sub_self]
    exact I.zero_mem
  | add p q hp hq =>
    have e : σ (Ideal.Quotient.mk _ (p + q)) - Ideal.Quotient.mk _ (p + q)
        = (σ (Ideal.Quotient.mk _ p) - Ideal.Quotient.mk _ p)
          + (σ (Ideal.Quotient.mk _ q) - Ideal.Quotient.mk _ q) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact I.add_mem hp hq
  | mul_X p m hp =>
    have e : σ (Ideal.Quotient.mk _ (p * X m)) - Ideal.Quotient.mk _ (p * X m)
        = (σ (Ideal.Quotient.mk _ p) - Ideal.Quotient.mk _ p) * σ (xJ n k m)
          + Ideal.Quotient.mk _ p * (σ (xJ n k m) - xJ n k m) := by
      rw [map_mul, map_mul]; ring
    rw [e]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (h m))

theorem key (n k t : ℕ) (σ : Jet n k ≃ₐ[ℂ] Jet n k)
    (h : ∀ c, σ c - c ∈ mJ n k ^ (t + 1)) :
    ∀ s a, a ∈ mJ n k ^ (s + 1) → σ a - a ∈ mJ n k ^ (s + t + 1) := by
  intro s
  induction s with
  | zero =>
    intro a _
    rw [zero_add]; exact h a
  | succ s ih =>
    intro a ha
    have ha : a ∈ mJ n k ^ (s + 1) * mJ n k := (pow_succ (mJ n k) (s + 1)) ▸ ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro b hb c hc
      have e : σ (b * c) - b * c = (σ b - b) * σ c + b * (σ c - c) := by
        rw [map_mul]; ring
      have hσc : σ c ∈ mJ n k := by
        have : σ c = c + (σ c - c) := by ring
        rw [this]
        exact (mJ n k).add_mem hc (Ideal.pow_le_self (by omega) (h c))
      rw [e]
      refine Ideal.add_mem _ ?_ ?_
      · have := Ideal.mul_mem_mul (ih b hb) hσc
        have e3 : mJ n k ^ (s + t + 1) * mJ n k = mJ n k ^ (s + 1 + t + 1) := by
          have e2 : s + 1 + t + 1 = (s + t + 1) + 1 := by omega
          rw [e2]; exact (pow_succ (mJ n k) (s + t + 1)).symm
        exact e3 ▸ this
      · have := Ideal.mul_mem_mul hb (h c)
        have e3 : mJ n k ^ (s + 1) * mJ n k ^ (t + 1) = mJ n k ^ (s + 1 + t + 1) := by
          have e2 : s + 1 + t + 1 = (s + 1) + (t + 1) := by omega
          rw [e2]; exact (pow_add (mJ n k) (s + 1) (t + 1)).symm
        exact e3 ▸ this
    · intro x y hx hy
      have e : σ (x + y) - (x + y) = (σ x - x) + (σ y - y) := by
        rw [map_add]; ring
      rw [e]
      exact Ideal.add_mem _ hx hy

end OMA.Aux374240

theorem OMA.solution : type_of% @OMA.S_mo_374240.main := by
  intro n k i j φ ψ hi hj hφ hψ m
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, j = u + 1 := ⟨j - 1, by omega⟩
  have sφ := OMA.Aux374240.star n k φ _ hφ
  have sψ := OMA.Aux374240.star n k ψ _ hψ
  have kφ := OMA.Aux374240.key n k t φ sφ
  have kψ := OMA.Aux374240.key n k u ψ sψ
  have e0 : (φ * ψ * φ⁻¹ * ψ⁻¹) (OMA.S_mo_374240.xJ n k m)
      = φ (ψ (φ.symm (ψ.symm (OMA.S_mo_374240.xJ n k m)))) := rfl
  rw [e0]
  generalize hw : φ.symm (ψ.symm (OMA.S_mo_374240.xJ n k m)) = w
  have hx : OMA.S_mo_374240.xJ n k m = ψ (φ w) := by
    rw [← hw]; simp
  rw [hx]
  have e : φ (ψ w) - ψ (φ w) = (φ (ψ w - w) - (ψ w - w)) - (ψ (φ w - w) - (φ w - w)) := by
    rw [map_sub, map_sub]; ring
  rw [e]
  have e1 : t + 1 + (u + 1) - 1 = u + t + 1 := by omega
  have e2 : u + t + 1 = t + u + 1 := by omega
  rw [e1]
  refine Ideal.sub_mem _ (kφ u _ (sψ w)) ?_
  rw [e2]
  exact kψ t _ (sφ w)
