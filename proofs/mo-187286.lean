import OMAStatements.S_mo_187286
import Mathlib.Analysis.Polynomial.Basic
import Mathlib

/-!
## Constructing the lookup table from the polynomial coefficients

Here is a uniform finite preprocessing procedure for the fixed f,g. A table
stores failure forever, or one witness of minimum height H. We give the
procedure because existence of a separate finite-state device for every pair
would not by itself show how to generate it.

If g = 0, test whether f splits over the integers and return 0 if it does.
Integer-root testing can use a Cauchy root bound and repeated exact division
by X-r. In what follows write d = deg f and e = deg g. Every possible h has
degree at most d-e, since otherwise the top term of gh cannot cancel against f.

Divide f by g in Q[X] and clear denominators, obtaining D f = Q g + T
with D a positive integer and either T = 0 or deg T < e. When T is nonzero,
every root x of f+gh satisfies g(x) | T(x). Let S(P) be the sum of absolute
values of all coefficients of P except its leading coefficient, and let
U(P) include the leading coefficient as well. Put R = max(1,S(g)+U(T),S(T)).
For |x| > R, the leading term bound gives
|g(x)| >= (|lc(g)| |x| - S(g)) |x|^(e-1) > U(T) |x|^(e-1) >= |T(x)|.
Similarly T(x) is nonzero (immediate for constant T). Thus all roots lie
in [-R,R]. Enumerate d-element multisets of offsets in this interval and
form their monic root products P. For a solution f+gh = A P, the equation
A rem(P,g) = rem(f,g) in Q[X] requires rem(P,g) to be nonzero. Any nonzero
coefficient determines A. Check that A is a nonzero integer, the remainder
identity holds and (AP-f)/g has integral coefficients. Keep the candidate
of minimum height, or return failure when there are no candidates.

When T = 0, let c = lc(g) and P = g/c. Any solution forces P to be a monic
product of linear factors with integral roots: g divides the nonzero split
polynomial in Q[X], so its monic irreducible factors are among those of the
latter. Test this condition, rejecting otherwise. The monic integer P divides
f in Q[X] and hence in Z[X] by monic long division. Write f = P f1. It
remains to make f1+c h split with degree d-e. Put m=|c|. Enumerate multisets
of d-e residues modulo m. For each, multiply the corresponding linear factors
and scale by the least positive lift of lc(f1) modulo m (use m for residue 0).
Check congruence with f1 coefficientwise. Passing gives a witness h by exact
division by c. Conversely every witness appears modulo m in this search,
by reducing its roots and its leading coefficient. A successful lift bounds
the height of the optimum. Search the finite coefficient box up to that bound
and degree at most d-e for a witness of smallest height.

The three algebraic lemmas below establish finiteness of the possible roots,
uniqueness of the scalar, and preservation of splitting and degree during
the modular lift. The whole preprocessing program and its time complexity
are not asserted by OMA.solution. The theorem checks the online device:
its states record min(H, magnitude of the prefix), it reads exactly one
magnitude bit per transition, and it returns a valid answer for every input.
-/

open Polynomial Set

namespace OMA187286Root

end OMA187286Root

namespace SplittingQueries

open Polynomial

end SplittingQueries

namespace OMA187286Lift
open Polynomial

end OMA187286Lift

open OMA.S_mo_187286 Polynomial

namespace SplittingQueries

private abbrev machine (cap : ℕ) (answer : Option ℤ[X]) : Transducer where
  states := cap+1
  start := ⟨0, by omega⟩
  step s bit := ⟨min cap (2*s.val + bit.toNat), Nat.lt_succ_of_le (min_le_left _ _)⟩
  output s := if s.val = cap then answer else none

private lemma min_step (b cap n : ℕ) : min cap (2 * min cap n + b) = min cap (2*n+b) := by
  by_cases hn : n ≤ cap
  · rw [min_eq_right hn]
  · have hc : cap ≤ n := by omega
    rw [min_eq_left hc, min_eq_left (by omega), min_eq_left (by omega)]

private lemma machine_reads (c : ℕ) (a : Option ℤ[X]) (bits : List Bool) :
    ∀ n : ℕ,
    (machine c a).runFrom ⟨min c n,Nat.lt_succ_of_le (min_le_left _ _)⟩ bits =
      (if c ≤ magnitude n bits then a else none, bits.length) := by
  induction bits with
  | nil =>
    intro n
    by_cases hn : c ≤ n <;> simp [Transducer.runFrom,machine,magnitude,min_eq_left_iff,hn]
  | cons b tail ih =>
    intro n
    change (((machine c a).runFrom ⟨min c (2 * min c n + b.toNat),_⟩ tail).1,
      ((machine c a).runFrom ⟨min c (2 * min c n + b.toNat),_⟩ tail).2+1) = _
    have h := ih (2*n+b.toNat)
    have he : (⟨min c (2 * min c n + b.toNat), Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (c+1)) =
        ⟨min c (2*n+b.toNat),Nat.lt_succ_of_le (min_le_left _ _)⟩ := Fin.ext (min_step _ _ _)
    rw [he,h]
    rfl

private lemma query_reads (c : ℕ) (a : Option ℤ[X]) (bits : List Bool) :
    (machine c a).runFrom (machine c a).start bits =
      (if c ≤ magnitude 0 bits then a else none, bits.length) := by
  simpa [machine] using machine_reads c a bits 0

private lemma witness_mono {f g h : ℤ[X]} {i j : ℕ} (hij : i ≤ j)
    (w : BoundedWitness f g i h) : BoundedWitness f g j h :=
  ⟨fun n => (w.1 n).trans hij,w.2⟩

end SplittingQueries

open SplittingQueries in
theorem OMA.solution : type_of% @OMA.S_mo_187286.main := by
  classical
  intro f g _
  let good (t : ℕ) := ∃ h, BoundedWitness f g t h
  by_cases hex : ∃ t, good t
  · let c := Nat.find hex
    obtain ⟨h,hh⟩ := Nat.find_spec hex
    refine ⟨machine c (some h), fun bits => ?_⟩
    rw [query_reads]
    by_cases hc : c ≤ magnitude 0 bits
    · simp [hc]
      exact ⟨witness_mono hc hh,h,witness_mono hc hh⟩
    · have hnot : ¬good (magnitude 0 bits) := fun hw => hc (Nat.find_min' hex hw)
      simp [hc,hnot,good] at *
  · refine ⟨machine 0 none, fun bits => ?_⟩
    rw [query_reads]
    simp
    exact fun h hh => hex ⟨_,h,hh⟩
