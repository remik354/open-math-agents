import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- ===== EHP.RealSlices =====


section

noncomputable section

open Polynomial
open MeasureTheory

namespace EHP

/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

/-- Distinct intersection parameters, with tangencies counted only once. -/
def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal
def normalProjection (θ : ℝ) (z : ℂ) : ℝ := (Complex.exp (-(θ:ℂ)*Complex.I)*z).im
def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)
def affineRealInverse (p : ℂ[X]) (w₀ u : ℂ) : Set ℂ :=
  p.eval ⁻¹' (Set.range (fun t : ℝ => w₀ + u*(t:ℂ)))
theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I) = z := by
  let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, Complex.re_add_im]
  dsimp [w]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- The geometric intersection set is exactly the injective image of
the real zeros of the corresponding real slice. -/
theorem polynomial_intersection_count_eq (p : ℂ[X]) (θ h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).encard :
        ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h} =
      g '' sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [sliceIntersectionParameters, Set.mem_ofPred_eq, hx] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, hinj.encard_image]

theorem affine_real_membership (w w₀ u : ℂ) (hu : u ≠ 0) :
    w ∈ Set.range (fun t : ℝ => w₀ + u * (t : ℂ)) ↔ (u⁻¹ * (w - w₀)).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [hu]
  · intro h
    let a := u⁻¹ * (w - w₀)
    have ha : (a.re : ℂ) = a := by
      apply Complex.ext
      · rfl
      · simp [a, h]
    refine ⟨a.re, ?_⟩
    change w₀ + u * (a.re : ℂ) = w
    rw [ha]
    dsimp [a]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    ring

def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)

def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))) φ

theorem polynomialAngularCount_eq_intersections (P : ℂ[X]) (φ θ h : ℝ) :
    polynomialAngularCount P φ θ h =
      curveIntersectionCount (affineRealInverse P 0
        (Complex.exp ((φ : ℂ) * Complex.I))) θ h := by
  have he : affineRealInverse P 0 (Complex.exp ((φ : ℂ) * Complex.I)) =
      {z : ℂ | ((C (Complex.exp (-(φ : ℂ) * Complex.I)) * P).eval z).im = 0} := by
    ext z
    simp only [affineRealInverse, Set.mem_preimage, Set.mem_ofPred_eq,
      affine_real_membership _ _ _ (Complex.exp_ne_zero _), sub_zero,
      eval_mul, eval_C]
    rw [← Complex.exp_neg]
    congr 3
    ring
  rw [he, polynomial_intersection_count_eq]
  unfold polynomialAngularCount targetAngleCount sliceIntersectionParameters
  simp only [eval_mul, eval_C]


end
end EHP
-- ===== EHP.SliceRolle =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.SliceCubic =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end

-- ===== EHP.GeneralSlices =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal

def sampledLineDeficit (G : ℂ[X]) (k : ℕ) (ψ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
    (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h

end
end EHP

namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1)=0

end
end EHP


namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
def weightedRootDefect {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  (∑ j, w j * ‖1 / (z - ξ j)‖) -
    ‖∑ j, w j • (1 / (z - ξ j))‖

def weightedRootEnergy {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ *
    ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z)

theorem weightedRootDefect_mul {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (a z : ℂ) :
    weightedRootDefect (fun j => a * ξ j) w (a * z) =
      ‖a‖⁻¹ * weightedRootDefect ξ w z := by
  have he (j : Fin m) : 1 / (a * z - a * ξ j) =
      a⁻¹ * (1 / (z - ξ j)) := by
    rw [← mul_sub]
    simp [div_eq_mul_inv, mul_comm]
  have hs : (∑ j, w j • (a⁻¹ * (1 / (z - ξ j)))) =
      a⁻¹ * ∑ j, w j • (1 / (z - ξ j)) := by
    simp only [← mul_smul_comm, Finset.mul_sum]
  unfold weightedRootDefect
  simp_rw [he]
  rw [hs, norm_mul]
  simp only [norm_mul, norm_inv]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem lintegral_complex_positive_scale (f : ℂ → ℝ≥0∞) (r : ℝ) (hr : 0  <  r) :
    (∫⁻ z : ℂ, f ((r : ℂ) * z)) =
      ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ z : ℂ, f z := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit
  have H := e.toMeasurableEquiv.measurableEmbedding.lintegral_map
      (μ := (volume : Measure ℂ)) f
  change (∫⁻ z, f z ∂Measure.map (fun z : ℂ => r • z) volume) =
    ∫⁻ z : ℂ, f (r • z) at H
  rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure] at H
  simpa only [Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr)),
    smul_eq_mul, Complex.real_smul] using H.symm

theorem weightedRootEnergy_positive_scale {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (r : ℝ) (hr : 0  <  r) :
    weightedRootEnergy (fun j => (r : ℂ) * ξ j) w =
      ENNReal.ofReal r * weightedRootEnergy ξ w := by
  let f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (weightedRootDefect (fun j => (r : ℂ) * ξ j) w z)
  have hs : (∫⁻ z : ℂ, f ((r : ℂ) * z)) =
      ENNReal.ofReal r⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z) := by
    simp only [f, weightedRootDefect_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [lintegral_complex_positive_scale f r hr] at hs
  have hc : ENNReal.ofReal (r^2) * ENNReal.ofReal ((r^2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg r), mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')]
    norm_num
  have hc' : ENNReal.ofReal (r^2) * ENNReal.ofReal r⁻¹ = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    field_simp
  have hres := congrArg (fun t : ℝ≥0∞ => ENNReal.ofReal (r^2) * t) hs
  simp only [← mul_assoc, hc, hc', one_mul] at hres
  unfold weightedRootEnergy
  change (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, f z) = _
  rw [hres]
  ring

theorem weightedRootEnergy_constant (m : ℕ) (a : ℂ) :
    weightedRootEnergy (fun _ : Fin m => a) (fun _ => 1)=0 := by
  have he (z : ℂ) : weightedRootDefect (fun _ : Fin m => a) (fun _ => 1) z=0 := by
    simp [weightedRootDefect,nsmul_eq_mul,norm_mul]
  simp only [weightedRootEnergy,he,ENNReal.ofReal_zero,lintegral_zero,mul_zero]


end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
theorem normalProjection_real_mul (θ r : ℝ) (z : ℂ) :
    normalProjection θ ((r : ℂ) * z) = r * normalProjection θ z := by
  unfold normalProjection
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) * ((r : ℂ) * z) =
    (r : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * z) from by ring]
  simp

theorem curveIntersectionCount_preimage_real_mul (S : Set ℂ) (r : ℝ) (hr : r ≠ 0) (θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => (r : ℂ) * z) ⁻¹' S) θ h =
      curveIntersectionCount S θ (r * h) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = r * h} =
      (fun z : ℂ => (r : ℂ) * z) ''
        {z : ℂ | (r : ℂ) * z ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨(r⁻¹ : ℝ) * z, ⟨by simpa [Complex.ofReal_inv, ← mul_assoc, hrc] using hz, ?_⟩, ?_⟩
      · rw [normalProjection_real_mul, hh, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      · simp [Complex.ofReal_inv, hrc]
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_real_mul, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (r : ℂ) * z ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (mul_right_injective₀ hrc).encard_image]

theorem lintegral_comp_positive_mul (f : ℝ → ℝ≥0∞) (r : ℝ) (hr : 0  <  r) :
    (∫⁻ x : ℝ, f (r * x)) = ENNReal.ofReal r⁻¹ * ∫⁻ x : ℝ, f x := by
  have H := (Homeomorph.mulLeft₀ r hr.ne').toMeasurableEquiv.measurableEmbedding.lintegral_map
    (μ := (volume : Measure ℝ)) f
  change (∫⁻ x, f x ∂Measure.map (fun x : ℝ => r * x) volume) =
    ∫⁻ x : ℝ, f (r * x) at H
  rw [Real.map_volume_mul_left hr.ne', lintegral_smul_measure,
    abs_of_pos (inv_pos.mpr hr)] at H
  exact H.symm

theorem centered_scaleRoots (p : ℂ[X]) (hp : IsCentered p) (t : ℂ) :
    IsCentered (p.scaleRoots t) := by
  change p.coeff (p.natDegree-1) = 0 at hp
  simp only [IsCentered, natDegree_scaleRoots, coeff_scaleRoots, hp, zero_mul]

theorem scaleRoots_eval_inverse_mul (p : ℂ[X]) (r z : ℂ) (hr : r≠0) :
    (p.scaleRoots r).eval z=r^p.natDegree*p.eval (r⁻¹*z) := by
  have h := scaleRoots_eval_mul p (r⁻¹*z) r
  simpa only [← mul_assoc,mul_inv_cancel₀ hr,one_mul] using h

theorem affineRealInverse_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0 < r)
    (u : ℂ) (hu : u≠0) :
    affineRealInverse (p.scaleRoots (r:ℂ)) 0 u=
      (fun z : ℂ => (r⁻¹:ℝ)*z) ⁻¹' affineRealInverse p 0 u := by
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  ext z
  simp only [affineRealInverse,mem_preimage,affine_real_membership _ _ _ hu,sub_zero]
  rw [scaleRoots_eval_inverse_mul p _ z hrC]
  have he : u⁻¹*((r:ℂ)^p.natDegree*p.eval ((r:ℂ)⁻¹*z))=
      ((r^p.natDegree:ℝ):ℂ)*(u⁻¹*p.eval ((r⁻¹:ℝ)*z)) := by
    push_cast
    ring
  rw [he]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    mul_eq_zero,pow_ne_zero _ hr.ne',false_or]

theorem polynomialAngularCount_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0 < r)
    (φ θ h : ℝ) :
    polynomialAngularCount (p.scaleRoots (r:ℂ)) φ θ h=
      polynomialAngularCount p φ θ (r⁻¹*h) := by
  rw [polynomialAngularCount_eq_intersections,
    affineRealInverse_scaleRoots_positive p r hr _ (Complex.exp_ne_zero _),
    curveIntersectionCount_preimage_real_mul _ r⁻¹ (inv_ne_zero hr.ne'),
    polynomialAngularCount_eq_intersections]

theorem sampledLineDeficit_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (ψ : ℝ) :
    sampledLineDeficit (p.scaleRoots (r:ℂ)) k ψ=ENNReal.ofReal r*sampledLineDeficit p k ψ := by
  unfold sampledLineDeficit
  simp only [natDegree_scaleRoots,polynomialAngularCount_scaleRoots_positive p r hr]
  have he (θ : ℝ) : (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
      polynomialAngularCount p (ψ-(k:ℝ)*θ) θ (r⁻¹*h))=
      ENNReal.ofReal r*(∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
        polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h) := by
    simpa only [inv_inv] using lintegral_comp_positive_mul
      (fun h : ℝ => (p.natDegree:ℝ≥0∞)-polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h)
      r⁻¹ (inv_pos.mpr hr)
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

theorem root_enumeration_scaleRoots (p : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (r : ℂ) (hr : r≠0) :
    (List.ofFn (fun j => r*ξ j) : Multiset ℂ)=(p.scaleRoots r).roots := by
  rw [roots_scaleRoots p (isUnit_iff_ne_zero.mpr hr),← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Function.comp_def]

end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
private theorem energy_eq {m : ℕ} (ξ : Fin m → ℂ) :
    weightedRootEnergy ξ (fun _ => 1) = (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) := by
  simp only [weightedRootEnergy,weightedRootDefect,one_mul,one_smul]

end
end EHP

open EHP Polynomial Filter MeasureTheory Set
open scoped ENNReal
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H3
  try dsimp only
  intro m k a b ha hb hunit p hp hd hc ξ hξ R hR hM ψ
  subst m
  rw [← energy_eq]
  suffices h : ENNReal.ofReal a * weightedRootEnergy ξ (fun _ => 1) ≤ sampledLineDeficit p k ψ + ENNReal.ofReal (R*b) by
    simpa only [sampledLineDeficit,polynomialAngularCount,targetAngleCount,neg_mul] using h
  rcases hR.eq_or_lt with hR | hR
  · have hzero : ξ=fun _ => 0 := by
      funext j
      exact norm_eq_zero.mp (le_antisymm (by simpa only [←hR] using hM j) (norm_nonneg _))
    simp [hzero,weightedRootEnergy_constant]
  · let q := p.scaleRoots ((R⁻¹:ℝ):ℂ)
    let η := fun j : Fin p.natDegree => ((R⁻¹:ℝ):ℂ)*ξ j
    have hq : q.Monic := (monic_scaleRoots_iff _).mpr hp
    have hd : q.natDegree=p.natDegree := natDegree_scaleRoots _ _
    have hc' : IsCentered p := hc
    have hqc : q.coeff (p.natDegree-1)=0 := by
      have h := centered_scaleRoots p hc' ((R⁻¹:ℝ):ℂ)
      simpa [IsCentered,hd,q] using h
    have hη : (List.ofFn η : Multiset ℂ)=q.roots :=
      root_enumeration_scaleRoots p ξ hξ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hR.ne'))
    have hηunit : ∀ j, ‖η j‖ ≤ 1 := by
      intro j
      dsimp only [η]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hR).le]
      exact (mul_le_mul_of_nonneg_left (hM j) (inv_pos.mpr hR).le).trans_eq (inv_mul_cancel₀ hR.ne')
    have hh := hunit q hq hd hqc η hη hηunit ψ
    have hh' : ENNReal.ofReal a * weightedRootEnergy η (fun _ => 1) ≤ 
        sampledLineDeficit q k ψ + ENNReal.ofReal b := by
      rw [energy_eq]
      simpa only [sampledLineDeficit,polynomialAngularCount,targetAngleCount,hd,neg_mul] using hh
    dsimp only [q,η] at hh'
    rw [weightedRootEnergy_positive_scale ξ (fun _ => 1) R⁻¹ (inv_pos.mpr hR),
      sampledLineDeficit_scaleRoots_positive p R⁻¹ (inv_pos.mpr hR)] at hh'
    have he : ENNReal.ofReal R*ENNReal.ofReal R⁻¹=1 := by
      rw [← ENNReal.ofReal_mul hR.le,mul_inv_cancel₀ hR.ne',ENNReal.ofReal_one]
    calc
      _ = (ENNReal.ofReal R*ENNReal.ofReal R⁻¹)*(ENNReal.ofReal a*weightedRootEnergy ξ (fun _ => 1)) := by rw [he,one_mul]
      _ = ENNReal.ofReal R*(ENNReal.ofReal a*(ENNReal.ofReal R⁻¹*weightedRootEnergy ξ (fun _ => 1))) := by ring
      _ ≤ ENNReal.ofReal R*(ENNReal.ofReal R⁻¹*sampledLineDeficit p k ψ+ENNReal.ofReal b) := by gcongr
      _ = _ := by rw [mul_add,←mul_assoc,he,one_mul,←ENNReal.ofReal_mul hR.le]
