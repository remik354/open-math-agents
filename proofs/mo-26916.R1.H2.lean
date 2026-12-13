import OMAReductions.R_mo_26916_R1
import Mathlib

namespace OMA.S_mo_26916

namespace FourSquareConnectivity

open Quaternion

section GeneratorArithmetic

variable (R : Type*) [CommRing R]

end GeneratorArithmetic

section SplitQuaternion

open Matrix

variable {R : Type*} [CommRing R]

end SplitQuaternion

section ProjectiveTransport

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {F : Type*} [Field F]

end ProjectiveTransport

section ReduceQuaternion

end ReduceQuaternion

section GlobalWordTransport

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {p : ℕ} [Fact p.Prime]

end GlobalWordTransport

section TwoFixedPoints

open MulAction

def exceptionalPoints (G X : Type*) [Group G] [MulAction G X] :=
  {x : X // ∃ g : G, g ≠ 1 ∧ g • x = x}

instance (G X : Type*) [Group G] [MulAction G X] :
    MulAction G (exceptionalPoints G X) where
  smul g x := ⟨g • x.val, by
    obtain ⟨h, hne, hfix⟩ := x.property
    refine ⟨g * h * g⁻¹, ?_, ?_⟩
    · intro he
      apply hne
      have := congrArg (fun k : G => g⁻¹ * k * g) he
      simpa [mul_assoc] using this
    · simp [mul_smul, hfix]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

end TwoFixedPoints

section AlgebraicProjectiveLine

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable (p : ℕ) [Fact p.Prime]

end AlgebraicProjectiveLine

section NormThreeProjective

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {F : Type*} [Field F]

variable {L : Type*} [Field L]

variable {p : ℕ} [Fact p.Prime]

end NormThreeProjective

end FourSquareConnectivity

end OMA.S_mo_26916

open OMA.S_mo_26916

namespace OMA.S6CR_mo_26916_R1

open OMA.S_mo_26916
open scoped Quaternion

def H2 : Prop := ∀ a x : ℍ[ℤ], (a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1)) →
    ∃ z b : ℍ[ℤ], (b.re = 0 ∧ (b.imI = 1 ∨ b.imI = -1) ∧
      (b.imJ = 1 ∨ b.imJ = -1) ∧ (b.imK = 1 ∨ b.imK = -1)) ∧ a * x = z * b

end OMA.S6CR_mo_26916_R1

namespace A9MO26916

open scoped Quaternion

def sg (t : Bool) : ℤ := if t then 1 else -1

def sgZ (t : Bool) : ZMod 3 := if t then 1 else -1

theorem cast_sg (t : Bool) : ((sg t : ℤ) : ZMod 3) = sgZ t := by
  cases t <;> simp [sg, sgZ]

theorem key : ∀ w0 w1 w2 w3 : ZMod 3, w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 0 →
    ∃ t1 t2 t3 : Bool,
      -w1 * sgZ t1 - w2 * sgZ t2 - w3 * sgZ t3 = 0 ∧
      w0 * sgZ t1 + w2 * sgZ t3 - w3 * sgZ t2 = 0 ∧
      w0 * sgZ t2 - w1 * sgZ t3 + w3 * sgZ t1 = 0 ∧
      w0 * sgZ t3 + w1 * sgZ t2 - w2 * sgZ t1 = 0 := by
  decide +kernel

theorem dvd_of_zmod (c : ℤ) (h : ((c : ℤ) : ZMod 3) = 0) : ∃ k : ℤ, c = 3 * k := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp h
  obtain ⟨k, hk⟩ := this
  exact ⟨k, by simpa using hk⟩

theorem lift (a x : ℍ[ℤ]) (ha : a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1)) :
    ∃ z b : ℍ[ℤ], (b.re = 0 ∧ (b.imI = 1 ∨ b.imI = -1) ∧
      (b.imJ = 1 ∨ b.imJ = -1) ∧ (b.imK = 1 ∨ b.imK = -1)) ∧ a * x = z * b := by
  obtain ⟨ha0, haI, haJ, haK⟩ := ha
  have hnorm : (a * x).re ^ 2 + (a * x).imI ^ 2 + (a * x).imJ ^ 2 + (a * x).imK ^ 2 =
      3 * (x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2) := by
    rw [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, ha0]
    rcases haI with h1 | h1 <;> rcases haJ with h2 | h2 <;> rcases haK with h3 | h3 <;>
      rw [h1, h2, h3] <;> ring
  generalize a * x = w at hnorm ⊢
  have hz3 : ((w.re : ℤ) : ZMod 3) ^ 2 + ((w.imI : ℤ) : ZMod 3) ^ 2 +
      ((w.imJ : ℤ) : ZMod 3) ^ 2 + ((w.imK : ℤ) : ZMod 3) ^ 2 = 0 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 3)) hnorm
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
    rw [h]
    have h3 : (3 : ZMod 3) = 0 := rfl
    rw [h3, zero_mul]
  obtain ⟨t1, t2, t3, e0, e1, e2, e3⟩ := key _ _ _ _ hz3
  rw [← cast_sg t1, ← cast_sg t2, ← cast_sg t3] at e0 e1 e2 e3
  obtain ⟨k0, hk0⟩ := dvd_of_zmod (-w.imI * sg t1 - w.imJ * sg t2 - w.imK * sg t3)
    (by push_cast; exact e0)
  obtain ⟨k1, hk1⟩ := dvd_of_zmod (w.re * sg t1 + w.imJ * sg t3 - w.imK * sg t2)
    (by push_cast; exact e1)
  obtain ⟨k2, hk2⟩ := dvd_of_zmod (w.re * sg t2 - w.imI * sg t3 + w.imK * sg t1)
    (by push_cast; exact e2)
  obtain ⟨k3, hk3⟩ := dvd_of_zmod (w.re * sg t3 + w.imI * sg t2 - w.imJ * sg t1)
    (by push_cast; exact e3)
  obtain ⟨z, zr, zi, zj, zk⟩ : ∃ z : ℍ[ℤ], z.re = -k0 ∧ z.imI = -k1 ∧ z.imJ = -k2 ∧ z.imK = -k3 :=
    ⟨⟨-k0, -k1, -k2, -k3⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, br, bi, bj, bk⟩ : ∃ b : ℍ[ℤ], b.re = 0 ∧ b.imI = sg t1 ∧ b.imJ = sg t2 ∧
      b.imK = sg t3 := ⟨⟨0, sg t1, sg t2, sg t3⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨z, b, ⟨br, ?_, ?_, ?_⟩, ?_⟩
  · rw [bi]; cases t1 <;> simp [sg]
  · rw [bj]; cases t2 <;> simp [sg]
  · rw [bk]; cases t3 <;> simp [sg]
  · apply Quaternion.ext
    · rw [Quaternion.re_mul, zr, zi, zj, zk, br, bi, bj, bk]
      cases t1 <;> cases t2 <;> cases t3 <;> simp only [sg] at hk0 hk1 hk2 hk3 ⊢ <;>
        simp at hk0 hk1 hk2 hk3 ⊢ <;> omega
    · rw [Quaternion.imI_mul, zr, zi, zj, zk, br, bi, bj, bk]
      cases t1 <;> cases t2 <;> cases t3 <;> simp only [sg] at hk0 hk1 hk2 hk3 ⊢ <;>
        simp at hk0 hk1 hk2 hk3 ⊢ <;> omega
    · rw [Quaternion.imJ_mul, zr, zi, zj, zk, br, bi, bj, bk]
      cases t1 <;> cases t2 <;> cases t3 <;> simp only [sg] at hk0 hk1 hk2 hk3 ⊢ <;>
        simp at hk0 hk1 hk2 hk3 ⊢ <;> omega
    · rw [Quaternion.imK_mul, zr, zi, zj, zk, br, bi, bj, bk]
      cases t1 <;> cases t2 <;> cases t3 <;> simp only [sg] at hk0 hk1 hk2 hk3 ⊢ <;>
        simp at hk0 hk1 hk2 hk3 ⊢ <;> omega

end A9MO26916

theorem OMA.solution : OMA.R_mo_26916_R1.H2 := by
  intro a x ha
  exact A9MO26916.lift a x ha

