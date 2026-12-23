/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Functions with a zero weak gradient

A locally integrable function on a connected open set, whose integral against every derivative of
a test function is zero, is almost everywhere constant.
-/

@[expose] public section

open MeasureTheory TopologicalSpace

open scoped ContDiff

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {f : E → F}

/-- Let `f` be locally integrable on a connected open set `U`. If `∫ Dφ(x)(v) • f(x) dμ(x) = 0` for
every `v` and every smooth `φ` with compact support in `U`, then `f` is almost everywhere constant
on `U`. -/
theorem LocallyIntegrableOn.exists_ae_eq_const_of_integral_fderiv_smul_eq_zero
    (hU : IsOpen U) (hUc : IsPreconnected U) (hf : LocallyIntegrableOn f U μ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ v : E, ∫ x, fderiv ℝ φ x v • f x ∂μ = 0) :
    ∃ c : F, ∀ᵐ x ∂μ.restrict U, f x = c := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  let W : Opens E := ⟨U, hU⟩
  obtain ⟨c, hc, -⟩ := (Distribution.ofFun W f μ ⊤
    ).existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero μ ⟨hne, hUc⟩ fun v ↦ by
      ext φ
      rw [Distribution.lineDerivOp_apply_apply, Distribution.ofFun_apply hf]
      have := h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset v
      simpa [TestFunction.lineDerivOp_apply, integral_neg,
        (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv] using this
  exact ⟨c, Distribution.ofFun_injective hf (locallyIntegrableOn_const c) hc⟩

end MeasureTheory
