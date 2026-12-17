import OMAReductions.R_Erdos972_erdos_972_R2
import Mathlib

/-! The second coordinate is a function of the first on `T`, so the first projection is
injective on the infinite set `T` and its image, inside `primeSet α`, is infinite. -/

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R2.H3 := by
  intro h α hα hirr
  obtain ⟨T, hT, hpq⟩ := h α hα hirr
  have hinj : Set.InjOn Prod.fst T := by
    intro a ha b hb hab
    have h2a := (hpq a ha).2
    have h2b := (hpq b hb).2
    exact Prod.ext hab (by rw [h2a, h2b, hab])
  exact (hT.image hinj).mono (by
    rintro _ ⟨pq, hmem, rfl⟩
    exact (hpq pq hmem).1)
