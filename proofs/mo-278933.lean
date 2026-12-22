import OMAStatements.S_mo_278933
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Complex

namespace BellOrbit

open OMA.S_mo_278933

private lemma activeMass_nonneg (state : BellState) : 0 ≤ activeMass state :=
  add_nonneg (normSq_nonneg _) (normSq_nonneg _)

private def activeOverlap (target : BellState) (u v : ℂ) : ℂ :=
  star target.phiPlus * u + star target.psiPlus * v

private lemma activeOverlap_neg (target : BellState) (u v : ℂ) :
    activeOverlap target (-u) (-v) = -activeOverlap target u v := by
  unfold activeOverlap
  ring

private lemma active_can_align (initial target : BellState) :
    ∃ u v : ℂ, normSq u + normSq v = activeMass initial ∧
      normSq (activeOverlap target u v) = activeMass initial * activeMass target := by
  by_cases h : activeMass target = 0
  · have hsum : normSq target.phiPlus + normSq target.psiPlus = 0 := h
    have hphi : target.phiPlus = 0 := normSq_eq_zero.mp
      (by linarith [normSq_nonneg target.phiPlus, normSq_nonneg target.psiPlus])
    have hpsi : target.psiPlus = 0 := normSq_eq_zero.mp
      (by linarith [normSq_nonneg target.phiPlus, normSq_nonneg target.psiPlus])
    exact ⟨initial.phiPlus, initial.psiPlus, rfl, by simp [activeOverlap, hphi, hpsi, h]⟩
  · let scale := Real.sqrt (activeMass initial / activeMass target)
    have htarget : 0 ≤ activeMass target := activeMass_nonneg target
    have hscale : scale * scale = activeMass initial / activeMass target :=
      Real.mul_self_sqrt (div_nonneg (activeMass_nonneg initial) htarget)
    have hcancel : (activeMass initial / activeMass target) * activeMass target = activeMass initial :=
      div_mul_cancel₀ _ h
    refine ⟨(scale : ℂ) * target.phiPlus, (scale : ℂ) * target.psiPlus, ?_, ?_⟩
    · simp only [normSq_mul, normSq_ofReal, ← mul_add]
      rw [hscale]
      exact hcancel
    · have align (x : ℂ) :
          star x * ((scale : ℂ) * x) = (scale : ℂ) * (normSq x : ℂ) := by
        rw [mul_left_comm, mul_comm (star x), star_def, mul_conj]
      unfold activeOverlap
      rw [align, align, ← mul_add, ← ofReal_add, normSq_mul,
        normSq_ofReal, normSq_ofReal, hscale]
      change (activeMass initial / activeMass target) * (activeMass target * activeMass target) =
        activeMass initial * activeMass target
      rw [← mul_assoc, hcancel]

private def rotate (initial : BellState) (u v phase : ℂ) : BellState :=
  ⟨u, v, phase * initial.phiMinus, star phase * initial.psiMinus⟩

private lemma rotated_inOrbit (initial : BellState) (u v phase : ℂ)
    (hactive : normSq u + normSq v = activeMass initial)
    (hphase : normSq phase = 1) :
    inOrbit initial (rotate initial u v phase) :=
  ⟨hactive, phase, hphase, rfl, rfl⟩

private lemma fidelity_rotated (initial target : BellState) (u v phase : ℂ) :
    fidelity target (rotate initial u v phase) =
      normSq (activeOverlap target u v +
        phase * (star target.phiMinus * initial.phiMinus) +
        star phase * (star target.psiMinus * initial.psiMinus)) := by
  unfold fidelity rotate activeOverlap
  congr 1
  ring

private lemma four_fidelity_sum (x c d : ℂ) :
    normSq (x + c + d) + normSq (-x + c + d) +
      normSq (x + Complex.I * c + -Complex.I * d) +
      normSq (-x + Complex.I * c + -Complex.I * d) =
        4 * (normSq x + normSq c + normSq d) := by
  simp only [normSq_apply, add_re, add_im, neg_re,
    neg_im, mul_re, mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma leastMass_lower_bound (initial target : BellState) (ht : unitState target) :
    ∃ out, inOrbit initial out ∧ leastMass initial ≤ fidelity target out := by
  obtain ⟨u, v, hmass, hmul⟩ := active_can_align initial target
  have hnegmass : normSq (-u) + normSq (-v) = activeMass initial := by
    simpa only [normSq_neg] using hmass
  have hlowA : leastMass initial ≤ activeMass initial := min_le_left _ _
  have hlowP : leastMass initial ≤ normSq initial.phiMinus :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hlowM : leastMass initial ≤ normSq initial.psiMinus :=
    (min_le_right _ _).trans (min_le_right _ _)
  let x := activeOverlap target u v
  let c := star target.phiMinus * initial.phiMinus
  let d := star target.psiMinus * initial.psiMinus
  have hnormC : normSq c = normSq initial.phiMinus * normSq target.phiMinus := by
    simp [c, normSq_mul, star_def, mul_comm]
  have hnormD : normSq d = normSq initial.psiMinus * normSq target.psiMinus := by
    simp [d, normSq_mul, star_def, mul_comm]
  have hbound : leastMass initial ≤ normSq x + normSq c + normSq d := by
    change activeMass target + normSq target.phiMinus + normSq target.psiMinus = 1 at ht
    change normSq x = _ at hmul
    rw [hmul, hnormC, hnormD]
    calc
      leastMass initial = leastMass initial * 1 := by ring
      _ = leastMass initial * activeMass target +
        leastMass initial * normSq target.phiMinus +
        leastMass initial * normSq target.psiMinus := by rw [← ht]; ring
      _ ≤ _ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hlowA (activeMass_nonneg target))
          (mul_le_mul_of_nonneg_right hlowP (normSq_nonneg _)))
        (mul_le_mul_of_nonneg_right hlowM (normSq_nonneg _))
  by_contra! h
  have h1 := h _ (rotated_inOrbit initial u v 1 hmass normSq_one)
  have h2 := h _ (rotated_inOrbit initial (-u) (-v) 1 hnegmass normSq_one)
  have h3 := h _ (rotated_inOrbit initial u v Complex.I hmass normSq_I)
  have h4 := h _ (rotated_inOrbit initial (-u) (-v) Complex.I hnegmass normSq_I)
  rw [fidelity_rotated, one_mul, star_one, one_mul] at h1
  rw [fidelity_rotated, activeOverlap_neg, one_mul, star_one, one_mul] at h2
  rw [fidelity_rotated, star_def, conj_I] at h3
  rw [fidelity_rotated, activeOverlap_neg, star_def, conj_I] at h4
  change normSq (x + c + d) < _ at h1
  change normSq (-x + c + d) < _ at h2
  change normSq (x + Complex.I * c + -Complex.I * d) < _ at h3
  change normSq (-x + Complex.I * c + -Complex.I * d) < _ at h4
  linarith [four_fidelity_sum x c d]

private lemma leastMass_attained (initial : BellState) :
    ∃ target, unitState target ∧ ∀ out, inOrbit initial out → fidelity target out ≤ leastMass initial := by
  by_cases hA : activeMass initial ≤
      min (normSq initial.phiMinus) (normSq initial.psiMinus)
  · have hmin : leastMass initial = activeMass initial := min_eq_left hA
    let target : BellState := ⟨1, 0, 0, 0⟩
    refine ⟨target, by simp [target, unitState, activeMass], ?_⟩
    intro out h
    calc
      fidelity target out = normSq out.phiPlus := by simp [target, fidelity]
      _ ≤ activeMass out := le_add_of_nonneg_right (normSq_nonneg _)
      _ = leastMass initial := h.1.trans hmin.symm
  · have hmin : leastMass initial =
      min (normSq initial.phiMinus) (normSq initial.psiMinus) :=
      min_eq_right (le_of_not_ge hA)
    by_cases hP : normSq initial.phiMinus ≤ normSq initial.psiMinus
    · let target : BellState := ⟨0, 0, 1, 0⟩
      refine ⟨target, by simp [target, unitState, activeMass], ?_⟩
      intro out h
      obtain ⟨phase, hphase, hp, _⟩ := h.2
      simp [fidelity, target, hp, normSq_mul, hphase, hmin, min_eq_left hP]
    · let target : BellState := ⟨0, 0, 0, 1⟩
      refine ⟨target, by simp [target, unitState, activeMass], ?_⟩
      intro out h
      obtain ⟨phase, hphase, _, hm⟩ := h.2
      simp [fidelity, target, hm, normSq_mul, star_def, hphase,
        hmin, min_eq_right (le_of_not_ge hP)]

end BellOrbit

open BellOrbit in
theorem OMA.solution : type_of% @OMA.S_mo_278933.main := by
  intro initial _
  exact ⟨leastMass_lower_bound initial, leastMass_attained initial⟩
