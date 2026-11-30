/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean

/-- The measurable model used by the Euclidean Sobolev API. Instance search
prefers an available Borel model and otherwise uses the canonical Borel structure. -/
class BorelContext (E : Type*) [TopologicalSpace E] where
  space : MeasurableSpace E
  isBorel : @BorelSpace E _ space

attribute [implicit_reducible] BorelContext.space

namespace BorelContext

variable {E : Type*} [TopologicalSpace E]

instance (priority := 100) ofAmbient [m : MeasurableSpace E] [b : BorelSpace E] :
    BorelContext E :=
  ⟨m, b⟩

instance (priority := 10) canonical : BorelContext E := by
  letI : MeasurableSpace E := borel E
  exact ⟨borel E, ⟨rfl⟩⟩

end BorelContext
end RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean
