/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import CompactSVGD.Utils.MeasureTheory.Function.WeakGradient
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# A probability measure is determined by the gradient of its log-density

Let `π = p · μ_U` be a probability measure on a connected open set `U`, where `p` is positive and
`log p` has a continuous derivative `s` on `U`. Then, `π` is the only probability measure `ρ ≪ π`
such that `∫ (s(x)(v) g(x) + Dg(x)(v)) dρ(x) = 0` for every `v` and every `C¹` function `g` with
compact support in `U`.
-/

@[expose] public section

open MeasureTheory Set

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {p : E → ℝ}
  {s : E → StrongDual ℝ E} {ρ : Measure E}

section LogDerivative

variable (hU : IsOpen U) (hp₀ : ∀ x ∈ U, 0 < p x)
  (hs : ∀ x ∈ U, HasFDerivAt (fun y ↦ Real.log (p y)) (s x) x)
include hU hp₀ hs

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `log p` has a continuous derivative `s` on `U` and `φ` is a smooth function with compact
support in `U`, then `g = φ / p` is a `C¹` function with compact support in `U`, such that
`p(x) (s(x)(v) g(x) + Dg(x)(v)) = Dφ(x)(v)` on `U`. -/
private theorem exists_contDiff_mul_eq_fderiv (hsc : ContinuousOn s U) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      ∀ x ∈ U, ∀ v, p x * (s x v * g x + fderiv ℝ g x v) = fderiv ℝ φ x v := by
  let q (x : E) : ℝ := Real.exp (-Real.log (p x))
  have hq : ContDiffOn ℝ 1 q U := fun x hx ↦
    (contDiffAt_one_iff.2 ⟨s, U, hU.mem_nhds hx, hsc, hs⟩).neg.exp.contDiffWithinAt
  refine ⟨φ • q, hq.contDiff_smul_of_tsupport_subset hU hφ.contDiffOn hφU, hφc.smul_right,
    (tsupport_smul_subset_left φ q).trans hφU, fun x hx v ↦ ?_⟩
  have hg : HasFDerivAt (φ • q) (φ x • q x • -s x + q x • fderiv ℝ φ x) x :=
    (hφ.differentiable one_ne_zero x).hasFDerivAt.mul (hs x hx).neg.exp
  have hpx := (hp₀ x hx).ne'
  have hqx : q x = (p x)⁻¹ := by simp only [q, Real.exp_neg, Real.exp_log (hp₀ x hx)]
  rw [hg.fderiv]
  simp only [hqx, Pi.smul_apply', add_apply, smul_apply, neg_apply, smul_eq_mul]
  field_simp
  ring

end LogDerivative

/-- Let `π = p · μ_U` be a probability measure on a connected open set `U`, where `p` is measurable,
and positive on `U`, and `log p` has a continuous derivative `s` on `U`. Let `ρ ≪ π` be a
probability measure such that `∫ (s(x)(v) g(x) + Dg(x)(v)) dρ(x) = 0` for every `v` and every `C¹`
function `g` with compact support in `U`. Then, `ρ = π`. -/
theorem eq_withDensity_of_forall_integral_fderiv_eq_zero (hU : IsOpen U) (hUc : IsPreconnected U)
    (hp : Measurable p) (hp₀ : ∀ x ∈ U, 0 < p x)
    (hs : ∀ x ∈ U, HasFDerivAt (fun y ↦ Real.log (p y)) (s x) x) (hsc : ContinuousOn s U)
    [IsProbabilityMeasure ((μ.restrict U).withDensity fun x ↦ ENNReal.ofReal (p x))]
    [IsProbabilityMeasure ρ]
    (hρ : ρ ≪ (μ.restrict U).withDensity fun x ↦ ENNReal.ofReal (p x))
    (h : ∀ g : E → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ U →
      ∀ v : E, ∫ x, (s x v * g x + fderiv ℝ g x v) ∂ρ = 0) :
    ρ = (μ.restrict U).withDensity fun x ↦ ENNReal.ofReal (p x) := by
  set π := (μ.restrict U).withDensity fun x ↦ ENNReal.ofReal (p x) with hπ
  have hpm : Measurable fun x ↦ ENNReal.ofReal (p x) := hp.ennreal_ofReal
  -- As `p` is continuous and positive on `U`, the density `dρ/dπ` is locally integrable on `U`.
  have hpc : ContinuousOn p U :=
    (ContinuousOn.rexp fun x hx ↦ (hs x hx).continuousAt.continuousWithinAt).congr
      fun x hx ↦ (Real.exp_log (hp₀ x hx)).symm
  have hint : LocallyIntegrableOn (fun x ↦ (ρ.rnDeriv π x).toReal) U μ := by
    have h₁ : IntegrableOn (fun x ↦ p x * (ρ.rnDeriv π x).toReal) U μ := by
      refine ((integrable_withDensity_iff_integrable_smul' hpm (by simp)).1
        (Measure.integrable_toReal_rnDeriv (μ := ρ) (ν := π))).congr ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      rw [ENNReal.toReal_ofReal (hp₀ x hx).le, smul_eq_mul]
    refine (h₁.locallyIntegrableOn.continuousOn_mul (hpc.inv₀ fun x hx ↦ (hp₀ x hx).ne')
      hU.isLocallyClosed).congr ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    simp [(hp₀ x hx).ne']
  -- For a test function `φ`, the hypothesis on `g = φ / p` is `∫ Dφ(x)(v) (dρ/dπ)(x) dμ(x) = 0`.
  -- Thus, `dρ/dπ` is constant.
  obtain ⟨c, hc⟩ := hint.exists_ae_eq_const_of_integral_fderiv_smul_eq_zero hU hUc
    fun φ hφ hφc hφU v ↦ by
      obtain ⟨g, hg, hgc, hgU, hgφ⟩ :=
        exists_contDiff_mul_eq_fderiv hU hp₀ hs hsc (hφ.of_le (by simp)) hφc hφU
      have h₀ := h g hg hgc hgU v
      rw [← integral_rnDeriv_smul hρ, hπ,
        integral_withDensity_eq_integral_toReal_smul hpm (by simp), ← hπ] at h₀
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
        simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hφU h)], ← h₀]
      refine setIntegral_congr_fun hU.measurableSet fun x hx ↦ ?_
      simp only [← hgφ x hx v, ENNReal.toReal_ofReal (hp₀ x hx).le, smul_eq_mul]
      ring
  have hc' : ρ.rnDeriv π =ᵐ[π] fun _ ↦ ENNReal.ofReal c := by
    have : ∀ᵐ x ∂π, (ρ.rnDeriv π x).toReal = c := (withDensity_absolutelyContinuous _ _).ae_le hc
    filter_upwards [this, ρ.rnDeriv_lt_top π] with x hx hx'
    rw [← hx, ENNReal.ofReal_toReal hx'.ne]
  -- As `ρ` and `π` are probability measures, this constant is `1`.
  have hρc : ρ = ENNReal.ofReal c • π := by
    rw [← withDensity_const, ← withDensity_congr_ae hc', Measure.withDensity_rnDeriv_eq _ _ hρ]
  have hc₁ : ENNReal.ofReal c = 1 := by simpa using (congrArg (· univ) hρc).symm
  rw [hρc, hc₁, one_smul]

end MeasureTheory
