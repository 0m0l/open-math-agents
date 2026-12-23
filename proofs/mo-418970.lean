import OMAStatements.S_mo_418970
import Mathlib

-- Problem: mo-418970
-- Upstream: https://mathoverflow.net/questions/418970
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_418970
open OMA.S_mo_418970

theorem actDT_eq (p : PolyD) (n : Nat) : actDT p n = ((n + 1 : Nat) : ℚ) * p n := by
  simp [actDT, actT, actD]

theorem actTD_eq (p : PolyD) (n : Nat) : actTD p n = ((n : Nat) : ℚ) * p n := by
  rcases n with _ | n
  · simp [actTD, actD]
  · simp [actTD, actD, actT]

noncomputable def preTD (q : PolyD) : PolyD := fun n => if n = 0 then 0 else q n / (n : ℚ)

theorem preTD_finSupp (q : PolyD) (hq : FinSupp q) : FinSupp (preTD q) := by
  obtain ⟨N, hN⟩ := hq
  exact ⟨N, fun j hj => by simp [preTD, hN j hj]⟩

theorem actTD_preTD (q : PolyD) (n : Nat) (hn : n ≠ 0) : actTD (preTD q) n = q n := by
  rw [actTD_eq]
  simp only [preTD, if_neg hn]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  field_simp

end OMA.Aux_mo_418970

theorem OMA.solution : type_of% @OMA.S_mo_418970.main := by
  open OMA.S_mo_418970 OMA.Aux_mo_418970 in
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w i j
    rcases i with _ | i <;> rcases j with _ | j <;> simp [mulT, mulD] <;> ring
  · intro w hw
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rcases j with _ | j
      · simp [mulD]
      · exact hw j
    · simp [mulT, hw (j + 1)]
  · intro w j
    refine ⟨?_, ?_⟩
    · rcases j with _ | j <;> rfl
    · simp [modT, mulT, actT]
  · exact actDT_eq
  · rintro p ⟨N, hN⟩
    exact ⟨N, fun j hj => by rw [actDT_eq, hN j hj, mul_zero]⟩
  · intro p hp
    funext n
    have := congrFun hp n
    rw [actDT_eq] at this
    simp only [zeroPoly] at this ⊢
    have h1 : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_left h1
  · rintro q ⟨N, hN⟩
    refine ⟨fun n => q n / ((n + 1 : Nat) : ℚ), ⟨N, fun j hj => by simp [hN j hj]⟩, ?_⟩
    funext n
    rw [actDT_eq]
    have h1 : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    field_simp
  · rintro f ⟨N, hN⟩
    refine ⟨N + 1, fun k hk => ?_⟩
    simp only [laurentMulT]
    apply hN
    omega
  · intro f g h
    funext k
    have := congrFun h (k + 1)
    simpa [laurentMulT] using this
  · rintro g ⟨N, hN⟩
    refine ⟨fun k => g (k + 1), ⟨N + 1, fun k hk => hN _ (by omega)⟩, ?_⟩
    funext k
    simp [laurentMulT]
  · exact actTD_eq
  · rintro p ⟨N, hN⟩
    exact ⟨N, fun j hj => by rw [actTD_eq, hN j hj, mul_zero]⟩
  · intro p
    constructor
    · rintro ⟨-, hp⟩
      refine ⟨p 0, funext fun n => ?_⟩
      simp only [constPoly]
      split_ifs with hn
      · rw [hn]
      · have := congrFun hp n
        rw [actTD_eq] at this
        simp only [zeroPoly] at this
        have h1 : ((n : Nat) : ℚ) ≠ 0 := by exact_mod_cast hn
        exact (mul_eq_zero.mp this).resolve_left h1
    · rintro ⟨c, rfl⟩
      refine ⟨⟨1, fun j hj => ?_⟩, funext fun n => ?_⟩
      · simp [constPoly]; omega
      · rw [actTD_eq]
        simp only [constPoly, zeroPoly]
        split_ifs with hn <;> simp [hn]
  · intro c1 c2 h
    simpa [constPoly] using congrFun h 0
  · intro h
    simpa [constPoly, zeroPoly] using congrFun h 0
  · intro q hq
    constructor
    · rintro ⟨p, -, rfl⟩
      rw [actTD_eq]; simp
    · intro h0
      refine ⟨preTD q, preTD_finSupp q hq, funext fun n => ?_⟩
      by_cases hn : n = 0
      · subst hn; rw [actTD_eq, h0]; simp
      · exact actTD_preTD q n hn
  · rintro ⟨p, -, hp⟩
    have := congrFun hp 0
    rw [actTD_eq] at this
    simp [constPoly] at this
  · intro q hq
    refine ⟨preTD q, preTD_finSupp q hq, funext fun n => ?_⟩
    simp only [addPoly, constPoly]
    by_cases hn : n = 0
    · subst hn; rw [actTD_eq]; simp
    · rw [actTD_preTD q n hn, if_neg hn, zero_add]
