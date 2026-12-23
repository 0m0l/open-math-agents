import OMAStatements.S_mo_464184
import Mathlib

-- Problem: mo-464184
-- Upstream: https://mathoverflow.net/questions/464184
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_464184
namespace OMA.Aux_mo_464184

lemma constSum {n : ℕ} (a : ℤ) : sumFin (fun _ : Fin n => a) = n * a := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih]; push_cast; ring

lemma linearSum {n : ℕ} (f g : Fin n → ℤ) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, sumFin, sumFin]; ring

lemma shift {n : ℕ} (f : Fin n → ℤ) (b : Fin n → Bool) (a : ℤ) :
    sumFin (fun i => if b i then f i + a else f i) = sumFin f + countHit b * a := by
  induction n with
  | zero => simp [sumFin, countHit]
  | succ n ih =>
    rw [sumFin, ih, sumFin, countHit]
    cases b (Fin.last n) <;> simp <;> ring

lemma hits {n : ℕ} (b : Fin n → Bool) :
    sumFin (fun i => if b i then 1 else 0) = countHit b := by
  simpa [constSum] using shift (fun _ => 0) b 1

lemma pairs {n : ℕ} (M N : Fin n → Fin n → ℤ) (b : Fin n → Bool) (a : ℤ)
    (h : ∀ i j, i ≠ j → N i j = if b i && b j then M i j + a else M i j) :
    2 * sumStrictPairs N = 2 * sumStrictPairs M + countHit b * ((countHit b : ℤ) - 1) * a := by
  induction n with
  | zero => simp [sumStrictPairs, countHit]
  | succ n ih =>
    have e := ih (fun i j => M i.castSucc j.castSucc) (fun i j => N i.castSucc j.castSucc)
      (fun i => b i.castSucc) (fun i j hij => h _ _ (by simpa using hij))
    rw [sumStrictPairs, sumStrictPairs, countHit]
    simp only [fun i : Fin n => h i.castSucc (Fin.last n) (Fin.castSucc_ne_last i)]
    cases b (Fin.last n) <;> simp [shift] <;> linarith

lemma uniform {n : ℕ} (M : Fin n → Fin n → ℤ) (a : ℤ)
    (h : ∀ i j, i ≠ j → M i j = a) :
    2 * sumStrictPairs M = n * ((n : ℤ) - 1) * a := by
  induction n with
  | zero => simp [sumStrictPairs]
  | succ n ih =>
    have e := ih (fun i j => M i.castSucc j.castSucc)
      (fun i j hij => h _ _ (by simpa using hij))
    rw [sumStrictPairs]
    simp only [fun i : Fin n => h i.castSucc (Fin.last n) (Fin.castSucc_ne_last i), constSum]
    push_cast
    linarith

lemma second (P : SncLogSurface) :
    logC2 P = P.c2 + (sumFin P.kDot + sumFin P.selfInt) + sumStrictPairs P.pairInt := by
  unfold logC2 compEuler2gMinus2
  rw [linearSum]

end OMA.Aux_mo_464184
open OMA.Aux_mo_464184

theorem OMA.solution : type_of% @OMA.S_mo_464184.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P h
    have e := uniform P.pairInt 0 (fun i j _ => h.2 i j)
    have z : sumFin (compEuler2gMinus2 P) = 0 := by
      rw [funext h.1, constSum, mul_zero]
    have s := second P
    unfold logC2 at s
    unfold logBMYDeficit logC1Sq kDotD dSq logC2
    omega
  · intro P b hp
    have e := pairs P.pairInt
      (fun i j => blowUpLogPairInt P b i.castSucc j.castSucc) b (-1)
      (by
        intro i j hij
        simp [blowUpLogPairInt, hij, sub_eq_add_neg])
    have q : 2 * sumStrictPairs (blowUpLog P b hp).pairInt =
        2 * sumStrictPairs P.pairInt - countHit b * ((countHit b : ℤ) - 1) + 2 * countHit b := by
      change 2 * sumStrictPairs (blowUpLogPairInt P b) = _
      rw [sumStrictPairs]
      have r : (fun i : Fin P.numComp => blowUpLogPairInt P b i.castSucc (Fin.last _)) =
          (fun i => if b i then 1 else 0) := by
        funext i
        simp [blowUpLogPairInt]
      rw [r, hits]
      linarith
    have k : sumFin (blowUpLog P b hp).kDot = sumFin P.kDot + countHit b - 1 := by
      simp only [blowUpLog, sumFin, Fin.lastCases_last, Fin.lastCases_castSucc, shift]
      ring
    have t : sumFin (blowUpLog P b hp).selfInt = sumFin P.selfInt - countHit b - 1 := by
      simp only [blowUpLog, sumFin, Fin.lastCases_last, Fin.lastCases_castSucc, sub_eq_add_neg, shift]
      ring
    have u : logC1Sq (blowUpLog P b hp) = logC1Sq P - ((countHit b : ℤ) - 2)^2 := by
      unfold logC1Sq kDotD dSq
      rw [k, t, q]
      simp only [blowUpLog]
      ring
    have v : 2 * logC2 (blowUpLog P b hp) =
        2 * logC2 P - ((countHit b : ℤ) - 1) * ((countHit b : ℤ) - 2) := by
      rw [second, second, k, t]
      have c : (blowUpLog P b hp).c2 = P.c2 + 1 := rfl
      rw [c]
      linarith
    refine ⟨u, v, ?_⟩
    intro h
    unfold logBMYDeficit
    interval_cases countHit b <;> norm_num at u v ⊢ <;> omega
  · intro d
    have e := uniform (p2Lines d).pairInt 1 (by intro i j h; simp [p2Lines]; exact h)
    have u : logC1Sq (p2Lines d) = ((d : ℤ) - 3)^2 := by
      rw [logC1Sq, kDotD, dSq, e]
      simp only [p2Lines, constSum]
      ring
    have v : 2 * logC2 (p2Lines d) = ((d : ℤ) - 2) * ((d : ℤ) - 3) := by
      rw [second, mul_add, e]
      simp only [p2Lines, constSum]
      ring
    have w : 2 * logBMYDeficit (p2Lines d) = (d : ℤ) * (d - 3 : ℤ) := by
      unfold logBMYDeficit
      linarith
    refine ⟨u, v, w, ?_⟩
    intro hd
    rcases hd.eq_or_lt with rfl | hl
    · norm_num at w
      omega
    · have hpos : 0 < (d : ℤ) * (d - 3 : ℤ) := mul_pos (by omega) (by omega)
      omega
  · refine ⟨?_, by decide, by decide, by decide, ?_⟩
    · unfold isEllipticCuspCompactification
      decide
    intro m hm
    have e := uniform (hirzebruchHolzapfelCover m).pairInt 0 (by intros; rfl)
    refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
    simp only [logBMYDeficit, logC1Sq, kDotD, dSq, second, hirzebruchHolzapfelCover, constSum] at e ⊢
    push_cast at e ⊢
    omega
  · decide
