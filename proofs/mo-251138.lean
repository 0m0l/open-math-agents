import OMAStatements.S_mo_251138
import Mathlib.Tactic

namespace OMA.P_mo_251138

open OMA.S_mo_251138

private lemma pairX_self_double (D : FiberDivX) :
    2 * pairX D D = -((D.a - 2 * D.b 0) ^ 2 + (D.a - 2 * D.b 1) ^ 2 +
      (D.a - 2 * D.b 2) ^ 2 + (D.a - 2 * D.b 3) ^ 2) := by
  dsimp [pairX]
  ring

private lemma part1 :
    (∀ u v : Int, tauPlane u v = (u, v) ↔ u = 0 ∧ v = 0) ∧
    (∀ u v : Int,
      let q := a1Quot u v
      a1Quot (-u) (-v) = q ∧ q.1 * q.2.2 - q.2.1 * q.2.1 = 0) := by
  refine ⟨?_, ?_⟩
  · intro u v
    dsimp [tauPlane]
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      omega
    · rintro ⟨rfl, rfl⟩
      rfl
  · intro u v
    dsimp [a1Quot]
    refine ⟨?_, by ring⟩
    ext <;> ring

private lemma part2 :
    (∀ u s : Int,
      blowupChart1 (tauChart1 u s).1 (tauChart1 u s).2 = tauPlane (blowupChart1 u s).1 (blowupChart1 u s).2 ∧
      (tauChart1 u s = (u, s) ↔ u = 0) ∧
      smoothQuot1 (tauChart1 u s).1 (tauChart1 u s).2 = smoothQuot1 u s) ∧
    (∀ r v : Int,
      blowupChart2 (tauChart2 r v).1 (tauChart2 r v).2 = tauPlane (blowupChart2 r v).1 (blowupChart2 r v).2 ∧
      (tauChart2 r v = (r, v) ↔ v = 0) ∧
      smoothQuot2 (tauChart2 r v).1 (tauChart2 r v).2 = smoothQuot2 r v) := by
  refine ⟨?_, ?_⟩
  · intro u s
    dsimp [blowupChart1, tauChart1, tauPlane, smoothQuot1]
    refine ⟨by ext <;> ring, ?_, by ext <;> ring⟩
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      dsimp at h1
      omega
    · intro hu
      subst hu
      rfl
  · intro r v
    dsimp [blowupChart2, tauChart2, tauPlane, smoothQuot2]
    refine ⟨by ext <;> ring, ?_, by ext <;> ring⟩
    constructor
    · intro h
      have h2 := congrArg Prod.snd h
      dsimp at h2
      omega
    · intro hv
      subst hv
      rfl

private lemma part3 :
    (∀ D : FiberDivX,
      (∃ q : Int, pairX D D = 2 * q) ∧
      pairX D D ≤ 0 ∧
      pairX D D ≠ -1 ∧
      (pairX D D = 0 ↔ D.a = 2 * D.b 0 ∧ D.b 1 = D.b 0 ∧ D.b 2 = D.b 0 ∧ D.b 3 = D.b 0) ∧
      pairX fiberX D = 0) ∧
    (∀ i : Fin 4, pairX (outerX i) (outerX i) = -2) := by
  refine ⟨?_, ?_⟩
  · intro D
    have heven : ∃ q : Int, pairX D D = 2 * q := by
      refine ⟨-D.a * D.a + D.a * (D.b 0 + D.b 1 + D.b 2 + D.b 3) -
        (D.b 0 * D.b 0 + D.b 1 * D.b 1 + D.b 2 * D.b 2 + D.b 3 * D.b 3), ?_⟩
      dsimp [pairX]
      ring
    have hdbl := pairX_self_double D
    have hsq0 : 0 ≤ (D.a - 2 * D.b 0) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (D.a - 2 * D.b 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (D.a - 2 * D.b 2) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ (D.a - 2 * D.b 3) ^ 2 := sq_nonneg _
    have hle : pairX D D ≤ 0 := by linarith
    have hne : pairX D D ≠ -1 := by
      rcases heven with ⟨q, hq⟩
      omega
    have hzero : pairX D D = 0 ↔
        D.a = 2 * D.b 0 ∧ D.b 1 = D.b 0 ∧ D.b 2 = D.b 0 ∧ D.b 3 = D.b 0 := by
      constructor
      · intro hp
        have hz0 : (D.a - 2 * D.b 0) ^ 2 = 0 := by linarith
        have hz1 : (D.a - 2 * D.b 1) ^ 2 = 0 := by linarith
        have hz2 : (D.a - 2 * D.b 2) ^ 2 = 0 := by linarith
        have hz3 : (D.a - 2 * D.b 3) ^ 2 = 0 := by linarith
        have e0 : D.a - 2 * D.b 0 = 0 := sq_eq_zero_iff.mp hz0
        have e1 : D.a - 2 * D.b 1 = 0 := sq_eq_zero_iff.mp hz1
        have e2 : D.a - 2 * D.b 2 = 0 := sq_eq_zero_iff.mp hz2
        have e3 : D.a - 2 * D.b 3 = 0 := sq_eq_zero_iff.mp hz3
        omega
      · rintro ⟨h0, h1, h2, h3⟩
        dsimp [pairX]
        rw [h0, h1, h2, h3]
        ring
    have hfib : pairX fiberX D = 0 := by
      dsimp [pairX, fiberX]
      ring
    exact ⟨heven, hle, hne, hzero, hfib⟩
  · intro i
    fin_cases i <;> rfl

private lemma part4 :
    (∀ D1 D2 : FiberDivX, pairY (pullDiv D1) (pullDiv D2) = 2 * pairX D1 D2) ∧
    (∀ D : FiberDivY, pairY fiberY D = 0) ∧
    (∀ i : Fin 4, pairY (excY i) (excY i) = -1) ∧
    (∀ i j : Fin 4, i ≠ j → pairY (excY i) (excY j) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D1 D2
    dsimp [pairY, pullDiv, pairX]
    ring
  · intro D
    dsimp [pairY, fiberY]
    ring
  · intro i
    fin_cases i <;> rfl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pairY, excY]

end OMA.P_mo_251138

theorem OMA.solution : type_of% @OMA.S_mo_251138.main :=
  ⟨OMA.P_mo_251138.part1, OMA.P_mo_251138.part2, OMA.P_mo_251138.part3, OMA.P_mo_251138.part4⟩
