import OMAStatements.S_oeis_a005846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a005846.main := by
  intro hK A
  set H : Finset ℕ := (Finset.range (A + 1)).image (fun n => n ^ 2 + n) with hH
  have hadm : OMA.S_oeis_a005846.Admissible H := by
    intro p hp
    haveI := Fact.mk hp
    have hninj : ¬ Function.Injective (fun x : ZMod p => x ^ 2 + x) := by
      intro hinj
      have h0 : (fun x : ZMod p => x ^ 2 + x) 0 = (fun x : ZMod p => x ^ 2 + x) (-1) := by
        simp
      have := hinj h0
      have h1 : (1 : ZMod p) = 0 := by linear_combination this
      exact one_ne_zero h1
    have hns : ¬ Function.Surjective (fun x : ZMod p => x ^ 2 + x) := fun hs =>
      hninj (Finite.injective_iff_surjective.2 hs)
    simp only [Function.Surjective, not_forall, not_exists] at hns
    obtain ⟨c, hc⟩ := hns
    refine ⟨(-c).val, fun h hh => ?_⟩
    simp only [hH, Finset.mem_image] at hh
    obtain ⟨n, -, rfl⟩ := hh
    intro hdvd
    rw [← ZMod.natCast_eq_zero_iff] at hdvd
    push_cast at hdvd
    rw [ZMod.natCast_zmod_val] at hdvd
    exact hc (n : ZMod p) (by linear_combination hdvd)
  obtain ⟨B, hB⟩ := (hK H hadm).nonempty
  refine ⟨B, fun n hn => ?_⟩
  have := hB (n ^ 2 + n) (by
    simp only [hH, Finset.mem_image, Finset.mem_range]
    exact ⟨n, by omega, rfl⟩)
  rwa [show B + (n ^ 2 + n) = n ^ 2 + n + B by ring] at this
