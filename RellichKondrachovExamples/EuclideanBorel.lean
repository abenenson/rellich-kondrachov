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

-- The compactness theorem can still be used in a generic context which has no
-- measurable-space assumptions, by selecting the old structure at the call site.
example {K : Set E} (hK : IsCompact K) (hKm : @MeasurableSet E (borel E) K) :
    letI : MeasurableSpace E := instMeasurableSpaceE_SobolevEuclideanRellich
    letI : BorelSpace E := instBorelSpaceE_SobolevEuclideanRellich
    IsCompactOperator (h1OnToL2 K hKm) := by
  letI : MeasurableSpace E := instMeasurableSpaceE_SobolevEuclideanRellich
  letI : BorelSpace E := instBorelSpaceE_SobolevEuclideanRellich
  exact isCompactOperator_h1OnToL2 hK hKm

end ExplicitBorel

open RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness

-- Explicit references to the previously exported local instances still elaborate.
#check @instMeasurableSpaceE_L2CompactnessArzelaAscoli
#check @instBorelSpaceE_L2CompactnessArzelaAscoli
#check @instMeasurableSpaceE_L2CompactnessCompactness
#check @instBorelSpaceE_L2CompactnessCompactness
#check @instMeasurableSpaceE_L2CompactnessFrechetKolmogorov
#check @instBorelSpaceE_L2CompactnessFrechetKolmogorov
#check @instMeasurableSpaceE_L2CompactnessKernels
#check @instBorelSpaceE_L2CompactnessKernels
#check @instMeasurableSpaceE_L2CompactnessTransfer
#check @instBorelSpaceE_L2CompactnessTransfer
#check @instMeasurableSpaceE_L2CompactnessTranslationIntegral
#check @instBorelSpaceE_L2CompactnessTranslationIntegral
#check @instMeasurableSpaceE_SobolevEuclideanRellich
#check @instBorelSpaceE_SobolevEuclideanRellich
#check @instMeasurableSpaceE_SobolevEuclideanTranslation
#check @instBorelSpaceE_SobolevEuclideanTranslation
#check @instMeasurableSpaceE_SobolevEuclideanTranslationEstimate
#check @instBorelSpaceE_SobolevEuclideanTranslationEstimate
#check @instMeasurableSpaceE_SobolevEuclideanTranslationEstimateH1
#check @instBorelSpaceE_SobolevEuclideanTranslationEstimateH1
#check @instMeasurableSpaceE_SobolevEuclideanTranslationEstimateL2
#check @instBorelSpaceE_SobolevEuclideanTranslationEstimateL2
