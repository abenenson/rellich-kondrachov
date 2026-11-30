/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.Rellich

/-! # Borel structures for Euclidean Rellich compactness -/

open MeasureTheory
open RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean

-- With Mathlib's measurable space on the Euclidean plane.
example {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKm : MeasurableSet K) :
    IsCompactOperator (h1OnToL2 K hKm) :=
  isCompactOperator_h1OnToL2 hK hKm

section ExplicitBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩

-- With a Borel structure supplied by the caller, as in the chartwise argument.
example {K : Set E} (hK : IsCompact K) :
    IsCompactOperator (h1OnToL2 K hK.measurableSet) :=
  isCompactOperator_h1OnToL2 hK hK.measurableSet

end ExplicitBorel
