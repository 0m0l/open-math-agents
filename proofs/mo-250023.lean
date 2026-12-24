import OMAStatements.S_mo_250023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250023.main := by
  refine ⟨?_, ?_⟩
  · intro BrK BrP1 BrL BrP1L BrX _ _ _ _ _ fK fL p2 r i g s
      hfK hfL hi hrp2 hip2 hsfL hsi
    have hp2_inj : Function.Injective p2 := by
      intro b₁ b₂ h
      have := congrArg r h
      rwa [hrp2, hrp2] at this
    have hp2_surj : Function.Surjective p2 := by
      intro a
      obtain ⟨c, hc⟩ := hfL.2 (i a)
      have hc_eq : c = g (r a) := by
        calc
          c = s (fL c) := (hsfL c).symm
          _ = s (i a) := by rw [hc]
          _ = g (r a) := hsi a
      have ha_eq : p2 (r a) = a := by
        apply hi
        rw [hip2, ← hc_eq, hc]
      exact ⟨r a, ha_eq⟩
    have hp2_bij : Function.Bijective p2 := ⟨hp2_inj, hp2_surj⟩
    let e : BrK ≃+ BrX := AddEquiv.ofBijective (p2.comp fK) (hp2_bij.comp hfK)
    refine ⟨hp2_bij, ⟨e, fun _ => rfl⟩, fun _ => e.symm.injective.subsingleton⟩
  · intro K D _ _ _ _ _ hcent
    have hfinD : Finite D := Module.finite_of_finite K
    have hcomm : ∀ x y : D, x * y = y * x := by
      haveI : Finite D := hfinD
      exact fun x y => mul_comm x y
    exact ⟨(algebraMap K D).injective, fun x => hcent x (hcomm x)⟩
