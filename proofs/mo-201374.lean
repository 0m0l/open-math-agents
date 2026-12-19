import OMAStatements.S_mo_201374
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201374.main := by
  intro s a b c hd
  exact EuclideanGeometry.Sphere.thales_theorem hd
