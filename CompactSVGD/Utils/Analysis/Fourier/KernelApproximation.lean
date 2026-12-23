/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Approximation by a translation-invariant kernel

Let `Φ : E → H` be a map with values in a Hilbert space, such that `⟪Φ x, Φ y⟫ = ψ (y - x)` for a
Schwartz function `ψ` whose Fourier transform does not vanish, e.g. a Gaussian. The functions
`y ↦ ⟪u, Φ y⟫`, for `u : H`, approximate every `C¹` function with compact support, uniformly
together with its derivative. On a compact set, this remains true after a multiplication of `Φ` by a
`C¹` weight `w`, for the functions whose support is contained in a set where `w` does not vanish.

## Main statements

* `SchwartzMap.denseRange_convolution`: the convolutions with `ψ` are dense in the Schwartz space.
* `SchwartzMap.exists_norm_sub_convolution_le`: the approximation by the convolutions with `ψ`.
* `ContDiff.exists_norm_sub_inner_le_of_fourier_ne_zero`: the approximation by the functions
  `y ↦ ⟪u, Φ y⟫`.
* `ContDiff.exists_norm_sub_inner_smul_le`: the approximation after a multiplication by a weight.
* `ContDiff.exists_norm_sub_inner_smul_le_of_gaussian`: the approximation for a weighted Gaussian
  kernel.
-/

@[expose] public section

open MeasureTheory Set Filter Topology FourierTransform

open scoped ContDiff SchwartzMap RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {Φ : E → H}

omit [InnerProductSpace ℝ E] in
/-- A map `Φ` into an inner product space such that `⟪Φ x, Φ y⟫ = ψ (y - x)`, with `ψ` continuous,
is continuous. -/
theorem continuous_of_forall_inner_eq {ψ : E → ℂ} (hψ : Continuous ψ)
    (hΦ : ∀ x y, (⟪Φ x, Φ y⟫ : ℂ) = ψ (y - x)) : Continuous Φ := by
  have hre (x y : E) : ⟪Φ x, Φ y⟫ = (ψ (y - x)).re := by rw [← hΦ, Complex.ofReal_re]
  refine continuous_iff_continuousAt.2 fun x ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hsq (y : E) : ‖Φ y - Φ x‖ = √((ψ 0).re - 2 * (ψ (x - y)).re + (ψ 0).re) := by
    rw [← Real.sqrt_sq (norm_nonneg (Φ y - Φ x)), norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hre, hre, hre, sub_self, sub_self]
  have hcont : Continuous fun y ↦ √((ψ 0).re - 2 * (ψ (x - y)).re + (ψ 0).re) := by fun_prop
  have h₀ : √((ψ 0).re - 2 * (ψ (x - x)).re + (ψ 0).re) = 0 := by
    rw [sub_self, two_mul, sub_add_eq_sub_sub, sub_self, zero_sub, neg_add_cancel, Real.sqrt_zero]
  simpa only [hsq, h₀] using hcont.tendsto x

section Fourier

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ψ : 𝓢(E, ℂ)}

/-- If the Fourier transform of `ψ` does not vanish, the convolutions with `ψ` are dense in the
Schwartz space. -/
theorem SchwartzMap.denseRange_convolution (hψ : ∀ ξ, 𝓕 ψ ξ ≠ 0) :
    DenseRange fun q : 𝓢(E, ℂ) ↦ SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) q ψ := by
  intro g
  let χ : ContDiffBump (0 : E) := default
  have hlim : Tendsto (fun R : ℝ ↦ 𝓕⁻ (smulLeftCLM ℂ (fun ξ ↦ (χ (R⁻¹ • ξ) : ℂ)) (𝓕 g))) atTop
      (𝓝 g) := by
    have := ((fourierInvCLM ℂ 𝓢(E, ℂ)).continuous.tendsto _).comp
      (tendsto_smulLeftCLM_contDiffBump tendsto_id χ (𝓕 g))
    simpa [Function.comp_def] using! this
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hχ : ContDiff ℝ ∞ fun ξ ↦ (χ (R⁻¹ • ξ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_const_smul _))
  have hχc : HasCompactSupport fun ξ ↦ (χ (R⁻¹ • ξ) : ℂ) :=
    (χ.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).comp_left Complex.ofReal_zero
  have hq : ContDiff ℝ ∞ fun ξ ↦ (χ (R⁻¹ • ξ) : ℂ) * (𝓕 g ξ / 𝓕 ψ ξ) :=
    hχ.mul <| by
      simpa only [div_eq_mul_inv] using ((𝓕 g).smooth ⊤).mul (((𝓕 ψ).smooth ⊤).inv hψ)
  refine ⟨𝓕⁻ ((hχc.mul_right (f' := fun ξ ↦ 𝓕 g ξ / 𝓕 ψ ξ)).toSchwartzMap hq), ?_⟩
  refine (fourierEquiv ℂ 𝓢(E, ℂ)).injective ?_
  ext ξ
  simp [fourier_convolution, smulLeftCLM_apply_apply (hχc.hasTemperateGrowth hχ)]
  field_simp [hψ ξ]

/-- If the Fourier transform of `ψ` does not vanish, a Schwartz function is approximated by the
convolutions with `ψ`, uniformly together with its derivative. -/
theorem SchwartzMap.exists_norm_sub_convolution_le (hψ : ∀ ξ, 𝓕 ψ ξ ≠ 0)
    (g : 𝓢(E, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ q : 𝓢(E, ℂ), ∀ y,
      ‖(g - SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) q ψ) y‖ ≤ η ∧
      ‖fderiv ℝ (g - SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) q ψ) y‖ ≤ η := by
  have hopen (n : ℕ) : IsOpen {f : 𝓢(E, ℂ) | SchwartzMap.seminorm ℝ 0 n (g - f) < η} :=
    isOpen_lt (((schwartz_withSeminorms ℝ E ℂ).continuous_seminorm (0, n)).comp
      (continuous_const.sub continuous_id)) continuous_const
  obtain ⟨q, hq₀, hq₁⟩ := (denseRange_convolution hψ).exists_mem_open
    ((hopen 0).inter (hopen 1)) ⟨g, by simpa using hη, by simpa using hη⟩
  refine ⟨q, fun y ↦ ⟨(norm_le_seminorm ℝ _ y).trans hq₀.le, ?_⟩⟩
  rw [← norm_iteratedFDeriv_one]
  exact (norm_iteratedFDeriv_le_seminorm ℝ _ 1 y).trans hq₁.le

/-- If `⟪Φ x, Φ y⟫ = ψ (y - x)`, then `t ↦ Re q(t) • Φ t` is integrable for a Schwartz function
`q`, and its integral `u` is such that `⟪u, Φ y⟫ = Re (q ⋆ ψ)(y)`. -/
private theorem inner_integral_smul_eq_re_convolution [CompleteSpace H]
    (hΦ : ∀ x y, (⟪Φ x, Φ y⟫ : ℂ) = ψ (y - x)) (q : 𝓢(E, ℂ)) (y : E) :
    ⟪∫ t, (q t).re • Φ t, Φ y⟫ =
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) q ψ y).re := by
  have hΦn (t : E) : ‖Φ t‖ ≤ √(ψ 0).re := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, ← Complex.ofReal_re ⟪Φ t, Φ t⟫, hΦ, sub_self]
  have hint : Integrable fun t ↦ (q t).re • Φ t := q.integrable.re.smul_bdd √(ψ 0).re
    (continuous_of_forall_inner_eq ψ.continuous hΦ).aestronglyMeasurable (ae_of_all _ hΦn)
  have hmul : Integrable fun t ↦ q t * ψ (y - t) :=
    q.integrable.mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 ψ)
      (ψ.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ψ.norm_le_seminorm ℝ _)
  have hconv : SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) q ψ y =
      ∫ t, q t * ψ (y - t) := by
    simp [SchwartzMap.convolution_apply, convolution_def]
  rw [real_inner_comm, ← integral_inner hint, hconv, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hmul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp [← hΦ, inner_smul_right, real_inner_comm]

/-- Suppose that `⟪Φ x, Φ y⟫ = ψ (y - x)`, for a Schwartz function `ψ` whose Fourier transform does
not vanish. A `C¹` function with compact support is approximated by the `C¹` functions
`y ↦ ⟪u, Φ y⟫`, uniformly together with its derivative. -/
theorem ContDiff.exists_norm_sub_inner_le_of_fourier_ne_zero [CompleteSpace H] {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hψ : ∀ ξ, 𝓕 ψ ξ ≠ 0)
    (hΦ : ∀ x y, (⟪Φ x, Φ y⟫ : ℂ) = ψ (y - x)) {η : ℝ} (hη : 0 < η) :
    ∃ u : H, ContDiff ℝ 1 (fun y ↦ ⟪u, Φ y⟫) ∧ ∀ y, ‖g y - ⟪u, Φ y⟫‖ ≤ η ∧
      ‖fderiv ℝ g y - fderiv ℝ (fun y ↦ ⟪u, Φ y⟫) y‖ ≤ η := by
  -- By mollification, `g` is approximated by a smooth function `G n` with compact support, which is
  -- itself approximated by a convolution `F = q ⋆ ψ`.
  obtain ⟨G, K, hK, -, hG, hlim⟩ :=
    hg.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hgc isOpen_univ
      (subset_univ _)
  obtain ⟨n, hn₀, hn₁⟩ := ((Metric.tendstoUniformly_iff.1 (hlim 0 (by simp)) (η / 2)
    (half_pos hη)).and (Metric.tendstoUniformly_iff.1 (hlim 1 (by simp)) (η / 2)
    (half_pos hη))).exists
  have hGc : HasCompactSupport (G n) := hK.of_isClosed_subset (isClosed_tsupport _) (hG n).2
  have hGd : Differentiable ℝ (G n) := (hG n).1.differentiable (by simp)
  let γ : 𝓢(E, ℂ) := (hGc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hG n).1)
  have hγ (y : E) : γ y = (G n y : ℂ) := rfl
  obtain ⟨q, hq⟩ := SchwartzMap.exists_norm_sub_convolution_le hψ γ (half_pos hη)
  set F := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) q ψ
  -- As `ψ` is real, `Re F(y) = ⟪u, Φ(y)⟫` with `u = ∫ Re q(t) • Φ(t) dt`.
  have hu (y : E) : ⟪∫ t, (q t).re • Φ t, Φ y⟫ = (F y).re :=
    inner_integral_smul_eq_re_convolution hΦ q y
  have hFre : (fun y ↦ ⟪∫ t, (q t).re • Φ t, Φ y⟫) = fun y ↦ (F y).re := funext hu
  refine ⟨∫ t, (q t).re • Φ t, ?_, fun y ↦ ?_⟩
  · rw [hFre]
    exact Complex.reCLM.contDiff.comp (F.smooth 1)
  -- Thus, `g - ⟪u, Φ(·)⟫ = (g - G n) + Re (G n - F)`.
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hγF : Differentiable ℝ (γ - F : 𝓢(E, ℂ)) := (γ - F).differentiable
  have hsub : (g - fun y ↦ ⟪∫ t, (q t).re • Φ t, Φ y⟫) =
      (g - G n) + Complex.reCLM ∘ (γ - F : 𝓢(E, ℂ)) := by
    ext y
    simp [hγ, hu]
  have h₀ : ‖(g - G n) y‖ ≤ η / 2 := by
    have := hn₀ y
    rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (hg.of_le (by simp)).contDiffAt
      ((hG n).1.of_le (by simp)).contDiffAt, norm_iteratedFDeriv_zero] at this
    exact this.le
  have h₁ : ‖fderiv ℝ (g - G n) y‖ ≤ η / 2 := by
    have := hn₁ y
    rw [dist_eq_norm, ← iteratedFDeriv_sub_apply hg.contDiffAt
      ((hG n).1.of_le (by simp)).contDiffAt, norm_iteratedFDeriv_one] at this
    exact this.le
  have hd : Differentiable ℝ fun y ↦ ⟪∫ t, (q t).re • Φ t, Φ y⟫ := by
    rw [hFre]
    exact Complex.reCLM.differentiable.comp F.differentiable
  constructor
  · change ‖(g - fun y ↦ ⟪∫ t, (q t).re • Φ t, Φ y⟫) y‖ ≤ η
    rw [hsub]
    refine (norm_add_le _ _).trans ((add_le_add h₀ ?_).trans_eq (add_halves η))
    exact (Complex.abs_re_le_norm _).trans (hq y).1
  · rw [← fderiv_sub (hgd y) (hd y), hsub,
      fderiv_add ((hgd.sub hGd) y) ((Complex.reCLM.differentiable.comp hγF) y),
      (Complex.reCLM.hasFDerivAt.comp y (hγF y).hasFDerivAt).fderiv]
    refine (norm_add_le _ _).trans ((add_le_add h₁ ?_).trans_eq (add_halves η))
    refine (Complex.reCLM.opNorm_comp_le _).trans ?_
    rw [Complex.reCLM_norm, one_mul]
    exact (hq y).2

end Fourier

/-- Suppose that every `C¹` function with compact support is approximated by the `C¹` functions
`y ↦ ⟪u, Φ y⟫`, uniformly together with its derivative. If the weight `w` is `C¹` and does not
vanish on `U`, then a `C¹` function with compact support in `U` is approximated by the functions
`y ↦ ⟪u, w y • Φ y⟫`, uniformly on a compact set `K` together with its derivative. -/
theorem ContDiff.exists_norm_sub_inner_smul_le {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) {K U : Set E} (hgU : tsupport g ⊆ U) (hK : IsCompact K)
    {w : E → ℝ} (hw : ContDiff ℝ 1 w) (hw₀ : ∀ x ∈ U, w x ≠ 0)
    (hΦ : ∀ g : E → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ η > 0,
      ∃ u : H, ContDiff ℝ 1 (fun y ↦ ⟪u, Φ y⟫) ∧ ∀ y, ‖g y - ⟪u, Φ y⟫‖ ≤ η ∧
        ‖fderiv ℝ g y - fderiv ℝ (fun y ↦ ⟪u, Φ y⟫) y‖ ≤ η)
    {η : ℝ} (hη : 0 < η) :
    ∃ u : H, ∀ x ∈ K, ‖g x - ⟪u, w x • Φ x⟫‖ ≤ η ∧
      ‖fderiv ℝ g x - fderiv ℝ (fun y ↦ ⟪u, w y • Φ y⟫) x‖ ≤ η := by
  -- `g / w` is `C¹` with compact support, hence is approximated by some `⟪u, Φ(·)⟫`.
  have hq : ContDiff ℝ 1 (g * w⁻¹) :=
    (hw.contDiffOn.inv fun _ hx ↦ hx).contDiff_smul_of_tsupport_subset
      (isOpen_ne_fun hw.continuous continuous_const) hg.contDiffOn fun x hx ↦ hw₀ x (hgU hx)
  have hgq (x : E) : g x = w x * (g * w⁻¹) x := by
    by_cases hx : x ∈ tsupport g
    · rw [Pi.mul_apply, Pi.inv_apply, mul_left_comm, mul_inv_cancel₀ (hw₀ x (hgU hx)), mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw.continuous.continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (hw.continuous_fderiv one_ne_zero).continuousOn
  set M := max (max C D) 1 with hM
  have hM₀ : 0 < M := by positivity
  obtain ⟨u, hu, hub⟩ := hΦ _ hq hgc.mul_right (η / (2 * M)) (by positivity)
  refine ⟨u, fun x hx ↦ ?_⟩
  -- As `w` and `Dw` are bounded on `K`, `g = w (g / w)` is approximated by `w ⟪u, Φ(·)⟫`.
  set r : E → ℝ := g * w⁻¹ - fun y ↦ ⟪u, Φ y⟫
  have hrd : Differentiable ℝ r := (hq.sub hu).differentiable one_ne_zero
  have hr₀ : ‖r x‖ ≤ η / (2 * M) := (hub x).1
  have hr₁ : ‖fderiv ℝ r x‖ ≤ η / (2 * M) := by
    rw [fderiv_sub (hq.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x)]
    exact (hub x).2
  have hwx : ‖w x‖ ≤ M := (hC x hx).trans (by simp [hM])
  have hwx' : ‖fderiv ℝ w x‖ ≤ M := (hD x hx).trans (by simp [hM])
  have hη₂ : M * (η / (2 * M)) = η / 2 := by field_simp
  have hinner : (fun y ↦ ⟪u, w y • Φ y⟫) = w * fun y ↦ ⟪u, Φ y⟫ := by
    ext y
    simp [inner_smul_right]
  have hsub : g - (w * fun y ↦ ⟪u, Φ y⟫) = w * r := by
    ext y
    rw [Pi.sub_apply, hgq y]
    exact (mul_sub _ _ _).symm
  have hinnerd : DifferentiableAt ℝ (w * fun y ↦ ⟪u, Φ y⟫) x :=
    (hw.mul hu).differentiable one_ne_zero x
  constructor
  · change ‖(g - fun y ↦ ⟪u, w y • Φ y⟫) x‖ ≤ η
    rw [hinner, hsub, Pi.mul_apply, norm_mul]
    exact (mul_le_mul hwx hr₀ (norm_nonneg _) hM₀.le).trans (by linarith)
  · rw [hinner, ← fderiv_sub (hg.differentiable one_ne_zero x) hinnerd, hsub,
      fderiv_mul (hw.differentiable one_ne_zero x) (hrd x)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    linarith [mul_le_mul hwx hr₁ (norm_nonneg _) hM₀.le,
      mul_le_mul hwx' hr₀ (norm_nonneg _) hM₀.le, mul_comm ‖r x‖ ‖fderiv ℝ w x‖]

/-- Let `Φ` be a feature map of the Gaussian kernel of width `σ ≠ 0`, and let `w` be a `C¹` weight
that does not vanish on `U`. A `C¹` function with compact support in `U` is approximated by the
functions `y ↦ ⟪u, w y • Φ y⟫`, uniformly on a compact set `K` together with its derivative. -/
theorem ContDiff.exists_norm_sub_inner_smul_le_of_gaussian [FiniteDimensional ℝ E]
    [CompleteSpace H] {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) {K U : Set E}
    (hgU : tsupport g ⊆ U) (hK : IsCompact K) {w : E → ℝ} (hw : ContDiff ℝ 1 w)
    (hw₀ : ∀ x ∈ U, w x ≠ 0) {σ : ℝ} (hσ : σ ≠ 0)
    (hΦ : ∀ x y, ⟪Φ x, Φ y⟫ = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) {η : ℝ} (hη : 0 < η) :
    ∃ u : H, ∀ x ∈ K, ‖g x - ⟪u, w x • Φ x⟫‖ ≤ η ∧
      ‖fderiv ℝ g x - fderiv ℝ (fun y ↦ ⟪u, w y • Φ y⟫) x‖ ≤ η := by
  borelize E
  have hb₀ : (0 : ℝ) < (2 * σ ^ 2)⁻¹ := by positivity
  have hb : 0 < (((2 * σ ^ 2)⁻¹ : ℝ) : ℂ).re := by rwa [Complex.ofReal_re]
  refine hg.exists_norm_sub_inner_smul_le hgc hgU hK hw hw₀ (fun g hg hgc η hη ↦
    hg.exists_norm_sub_inner_le_of_fourier_ne_zero (ψ := SchwartzMap.gaussian hb) hgc
      (fun ξ ↦ ?_) (fun x y ↦ ?_) hη) hη
  · rw [SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian,
      fourier_gaussian_innerProductSpace hb]
    simp [Complex.cpow_eq_zero_iff, Real.pi_ne_zero, hσ]
  · rw [hΦ, SchwartzMap.gaussian_apply, norm_sub_rev, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
