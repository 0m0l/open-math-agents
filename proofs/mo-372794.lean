import OMAStatements.S_mo_372794
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_372794.main := by
  intro X Y _ _ _ _ _ s hs f hf; exact (hs.analyticSet).image_of_continuous hf
