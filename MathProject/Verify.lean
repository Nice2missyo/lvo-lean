import MathProject.Basic
import MathProject.Consistency
import MathProject.Stationarity
import MathProject.Theory
import MathProject.ModelError
import MathProject.ShiftGeometry
import MathProject.ValueStability
import MathProject.TaylorError
import MathProject.FixedModel
import MathProject.PaperModel
import MathProject.PaperValue
import MathProject.PaperTracking
import MathProject.PaperRates
import MathProject.PaperSmoothness
import MathProject.PaperStationarity
import MathProject.PaperGeometry
import MathProject.PaperC11
import MathProject.Complete

/-!
Verification file for the LVO-Retarget formalization.

This file imports all modules and verifies that they compile correctly.
Run `lake build MathProject` to verify the entire project is consistent.
-/

theorem verify_all_modules_compiled : True := True.intro

theorem verify_project : True :=
  True.intro
