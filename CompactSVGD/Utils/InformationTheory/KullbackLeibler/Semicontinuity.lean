/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The Kullback–Leibler divergence of a weak limit

By the lower semicontinuity of the Kullback–Leibler divergence, a bound on `klDiv (μ i) (ν i)`
passes to the weak limits of `μ i` and `ν i`.
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace InformationTheory

variable {α ι : Type*} [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
  [MeasurableSpace α] [BorelSpace α] {l : Filter ι} [l.NeBot] {μ ν : ι → ProbabilityMeasure α}
  {μ' ν' : ProbabilityMeasure α} {C : ℝ≥0∞}

/-- If `μ i` and `ν i` tend weakly to `μ'` and `ν'`, and `klDiv (μ i) (ν i) ≤ C` eventually, then
`klDiv μ' ν' ≤ C`. -/
theorem klDiv_le_of_tendsto (hμ : Tendsto μ l (𝓝 μ')) (hν : Tendsto ν l (𝓝 ν'))
    (h : ∀ᶠ i in l, klDiv (μ i : Measure α) (ν i : Measure α) ≤ C) :
    klDiv (μ' : Measure α) (ν' : Measure α) ≤ C :=
  (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.isClosed_preimage C).mem_of_tendsto
    (hμ.prodMk_nhds hν) h

end InformationTheory
