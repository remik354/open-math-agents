import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R11.H2.R3.H1.R2.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R11.H2.R3.H1.R2.H1.R2
-- Credit: @MatEE404
-- H2: the pullback {x in B : a + d x in S} of a k-AP-free S under x -> a + d x (d > 0) is k-AP-free.
-- Proof: for k <= 1 every set is free; for k >= 2 a progression x + i e (e > 0) in the pullback maps
-- to the progression (a + d x) + i (d e) in S, with d e > 0.

open Erdos142 Finset

namespace OMA.X0k

lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

end OMA.X0k

namespace OMA.X0k

end OMA.X0k

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R2_H1_R2.H2 := by
  intro k a d S B hd hS
  rcases lt_or_ge k 2 with hk | hk
  · intro t _ _
    exact_mod_cast (show k ≤ 1 by omega)
  · rw [OMA.X0k.isAPOfLengthFree_iff hk] at hS ⊢
    intro x e he h
    apply hS (a + d * x) (d * e) (Nat.mul_pos hd he)
    intro i hi
    have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp (h i hi))).2
    have heq : a + d * (x + i * e) = a + d * x + i * (d * e) := by ring
    rw [← heq]
    exact hm
