import OMAStatements.S_mo_303503
import Mathlib

open Real OMA.S_mo_303503

private lemma hodgeDualIdx_invol (i : Fin 6) : hodgeDualIdx (hodgeDualIdx i) = i := by
  fin_cases i <;> rfl

private lemma inner2_eq_sum {N : ℕ} (F G : Form2 N) :
    inner2 F G = ∑ i : Fin 6, ∑ r : Fin N, ∑ c : Fin N, F i r c * G i r c := by
  simp only [inner2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

private lemma inner2_comm {N : ℕ} (F G : Form2 N) : inner2 F G = inner2 G F := by
  simp only [inner2_eq_sum, mul_comm]

private lemma inner2_add_left {N : ℕ} (F₁ F₂ G : Form2 N) :
    inner2 (F₁ + F₂) G = inner2 F₁ G + inner2 F₂ G := by
  simp only [inner2_eq_sum, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma inner2_add_right {N : ℕ} (F G₁ G₂ : Form2 N) :
    inner2 F (G₁ + G₂) = inner2 F G₁ + inner2 F G₂ := by
  rw [inner2_comm, inner2_add_left, inner2_comm G₁ F, inner2_comm G₂ F]

private lemma inner2_sub_left {N : ℕ} (F₁ F₂ G : Form2 N) :
    inner2 (F₁ - F₂) G = inner2 F₁ G - inner2 F₂ G := by
  simp only [inner2_eq_sum, Pi.sub_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma inner2_sub_right {N : ℕ} (F G₁ G₂ : Form2 N) :
    inner2 F (G₁ - G₂) = inner2 F G₁ - inner2 F G₂ := by
  rw [inner2_comm, inner2_sub_left, inner2_comm G₁ F, inner2_comm G₂ F]

private lemma inner2_smul_left {N : ℕ} (a : ℝ) (F G : Form2 N) :
    inner2 (fun i => a • F i) G = a * inner2 F G := by
  simp only [inner2_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma inner2_smul_right {N : ℕ} (a : ℝ) (F G : Form2 N) :
    inner2 F (fun i => a • G i) = a * inner2 F G := by
  rw [inner2_comm, inner2_smul_left, inner2_comm]

private lemma inner2_neg_right {N : ℕ} (F G : Form2 N) :
    inner2 F (-G) = -inner2 F G := by
  simp only [inner2_eq_sum, Pi.neg_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma inner2_hodgeStar_left {N : ℕ} (F G : Form2 N) :
    inner2 (hodgeStar F) G = inner2 F (hodgeStar G) := by
  simp only [inner2_eq_sum, hodgeStar]
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective hodgeDualIdx
    ⟨fun a b h => by simpa [hodgeDualIdx_invol] using congrArg hodgeDualIdx h,
     fun b => ⟨hodgeDualIdx b, hodgeDualIdx_invol b⟩⟩
  have h := Equiv.sum_comp e (fun i => ∑ r : Fin N, ∑ c : Fin N, F i r c * G (hodgeDualIdx i) r c)
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ r, ∑ c, F (hodgeDualIdx i) r c * G i r c) =
    ∑ r, ∑ c, F (hodgeDualIdx i) r c * G (hodgeDualIdx (hodgeDualIdx i)) r c
  simp only [hodgeDualIdx_invol]

private lemma hodgeStar_hodgeStar {N : ℕ} (F : Form2 N) :
    hodgeStar (hodgeStar F) = F := by
  funext i
  simp only [hodgeStar, hodgeDualIdx_invol]

private lemma ymAction_nonneg {N : ℕ} (F : Form2 N) : 0 ≤ ymAction F := by
  simp only [ymAction, inner2_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma ymAction_eq_zero_iff {N : ℕ} (F : Form2 N) : ymAction F = 0 ↔ F = 0 := by
  constructor
  · intro h
    simp only [ymAction, inner2_eq_sum] at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).mp h
    funext i r c
    have hr := (Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).mp (hi i (Finset.mem_univ _))
    have hc := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ => mul_self_nonneg _)).mp (hr r (Finset.mem_univ _))
    exact mul_self_eq_zero.mp (hc c (Finset.mem_univ _))
  · rintro rfl
    simp [ymAction, inner2_eq_sum]

private lemma selfDual_eq_smul {N : ℕ} (F : Form2 N) :
    selfDualPart F = fun i => (1 / 2 : ℝ) • (F + hodgeStar F) i := rfl

private lemma antiSelfDual_eq_smul {N : ℕ} (F : Form2 N) :
    antiSelfDualPart F = fun i => (1 / 2 : ℝ) • (F - hodgeStar F) i := rfl

private lemma hodgeStar_selfDual {N : ℕ} (F : Form2 N) :
    hodgeStar (selfDualPart F) = selfDualPart F := by
  funext i
  simp only [hodgeStar, selfDualPart, hodgeDualIdx_invol, add_comm]

private lemma hodgeStar_antiSelfDual {N : ℕ} (F : Form2 N) :
    hodgeStar (antiSelfDualPart F) = -antiSelfDualPart F := by
  funext i
  simp only [hodgeStar, antiSelfDualPart, hodgeDualIdx_invol, Pi.neg_apply, ← smul_neg, neg_sub]

private lemma inner2_selfDual_antiSelfDual {N : ℕ} (F G : Form2 N) :
    inner2 (selfDualPart F) (antiSelfDualPart G) = 0 := by
  have h1 : inner2 (selfDualPart F) (antiSelfDualPart G) =
      inner2 (hodgeStar (selfDualPart F)) (antiSelfDualPart G) := by
    rw [hodgeStar_selfDual]
  rw [inner2_hodgeStar_left, hodgeStar_antiSelfDual, inner2_neg_right] at h1
  linarith

private lemma inner2_split {N : ℕ} (F G : Form2 N) :
    inner2 F G =
      inner2 (selfDualPart F) (selfDualPart G) +
      inner2 (antiSelfDualPart F) (antiSelfDualPart G) := by
  have hF : F = selfDualPart F + antiSelfDualPart F := by
    funext i r c; simp only [Pi.add_apply, selfDualPart, antiSelfDualPart, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hG : G = selfDualPart G + antiSelfDualPart G := by
    funext i r c; simp only [Pi.add_apply, selfDualPart, antiSelfDualPart, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  conv_lhs => rw [hF, hG]
  rw [inner2_add_left, inner2_add_right, inner2_add_right,
      inner2_selfDual_antiSelfDual F G,
      inner2_comm (antiSelfDualPart F) (selfDualPart G),
      inner2_selfDual_antiSelfDual G F]
  ring

private lemma ymAction_split {N : ℕ} (F : Form2 N) :
    ymAction F = ymAction (selfDualPart F) + ymAction (antiSelfDualPart F) :=
  inner2_split F F

private lemma chernDensity_split {N : ℕ} (F : Form2 N) :
    chernDensity F = ymAction (selfDualPart F) - ymAction (antiSelfDualPart F) := by
  change inner2 F (hodgeStar F) = ymAction (selfDualPart F) - ymAction (antiSelfDualPart F)
  have hF : F = selfDualPart F + antiSelfDualPart F := by
    funext i r c; simp only [Pi.add_apply, selfDualPart, antiSelfDualPart, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hsF : hodgeStar F = selfDualPart F - antiSelfDualPart F := by
    calc hodgeStar F = hodgeStar (selfDualPart F + antiSelfDualPart F) := by rw [← hF]
      _ = hodgeStar (selfDualPart F) + hodgeStar (antiSelfDualPart F) := rfl
      _ = selfDualPart F - antiSelfDualPart F := by
            rw [hodgeStar_selfDual, hodgeStar_antiSelfDual, sub_eq_add_neg]
  rw [hsF]
  conv_lhs => arg 1; rw [hF]
  rw [inner2_add_left, inner2_sub_right, inner2_sub_right,
      inner2_selfDual_antiSelfDual F F,
      inner2_comm (antiSelfDualPart F) (selfDualPart F),
      inner2_selfDual_antiSelfDual F F]
  simp only [ymAction]
  ring

private lemma selfDual_eq_zero_iff {N : ℕ} (F : Form2 N) :
    selfDualPart F = 0 ↔ hodgeStar F = -F := by
  constructor
  · intro h
    funext i r c
    have h0 : (selfDualPart F) i r c = 0 := by rw [h]; rfl
    simp only [selfDualPart, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h0
    simp only [Pi.neg_apply, Matrix.neg_apply]
    linarith
  · intro h
    funext i r c
    have hi : hodgeStar F i r c = -F i r c := by rw [h]; rfl
    simp only [selfDualPart, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.zero_apply, hi]
    ring

private lemma antiSelfDual_eq_zero_iff {N : ℕ} (F : Form2 N) :
    antiSelfDualPart F = 0 ↔ hodgeStar F = F := by
  constructor
  · intro h
    funext i r c
    have h0 : (antiSelfDualPart F) i r c = 0 := by rw [h]; rfl
    simp only [antiSelfDualPart, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at h0
    linarith
  · intro h
    funext i r c
    have hi : hodgeStar F i r c = F i r c := by rw [h]
    simp only [antiSelfDualPart, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.zero_apply, hi]
    ring

private lemma extDeriv2_neg (F : (Fin 4 → ℝ) → Fin 6 → ℝ) (x : Fin 4 → ℝ) :
    extDeriv2 (fun y => -F y) x = -extDeriv2 F x := by
  funext j
  have hneg : ∀ (a : Fin 4) (b : Fin 6),
      deriv (fun s : ℝ => -F (Function.update x a s) b) (x a) =
        -deriv (fun s : ℝ => F (Function.update x a s) b) (x a) := fun a b => deriv.neg
  fin_cases j
  · change deriv (fun s => -F (Function.update x 0 s) 5) (x 0) -
        deriv (fun s => -F (Function.update x 1 s) 1) (x 1) +
        deriv (fun s => -F (Function.update x 2 s) 0) (x 2) =
      -(deriv (fun s => F (Function.update x 0 s) 5) (x 0) -
        deriv (fun s => F (Function.update x 1 s) 1) (x 1) +
        deriv (fun s => F (Function.update x 2 s) 0) (x 2))
    rw [hneg, hneg, hneg]; ring
  · change -deriv (fun s => -F (Function.update x 0 s) 4) (x 0) -
        deriv (fun s => -F (Function.update x 1 s) 2) (x 1) +
        deriv (fun s => -F (Function.update x 3 s) 0) (x 3) =
      -(-deriv (fun s => F (Function.update x 0 s) 4) (x 0) -
        deriv (fun s => F (Function.update x 1 s) 2) (x 1) +
        deriv (fun s => F (Function.update x 3 s) 0) (x 3))
    rw [hneg, hneg, hneg]; ring
  · change deriv (fun s => -F (Function.update x 0 s) 3) (x 0) -
        deriv (fun s => -F (Function.update x 2 s) 2) (x 2) +
        deriv (fun s => -F (Function.update x 3 s) 1) (x 3) =
      -(deriv (fun s => F (Function.update x 0 s) 3) (x 0) -
        deriv (fun s => F (Function.update x 2 s) 2) (x 2) +
        deriv (fun s => F (Function.update x 3 s) 1) (x 3))
    rw [hneg, hneg, hneg]; ring
  · change deriv (fun s => -F (Function.update x 1 s) 3) (x 1) +
        deriv (fun s => -F (Function.update x 2 s) 4) (x 2) +
        deriv (fun s => -F (Function.update x 3 s) 5) (x 3) =
      -(deriv (fun s => F (Function.update x 1 s) 3) (x 1) +
        deriv (fun s => F (Function.update x 2 s) 4) (x 2) +
        deriv (fun s => F (Function.update x 3 s) 5) (x 3))
    rw [hneg, hneg, hneg]; ring

theorem OMA.solution : type_of% @OMA.S_mo_303503.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N F G
    have hsp := ymAction_split F
    have hch := chernDensity_split F
    have hp := ymAction_nonneg (selfDualPart F)
    have hm := ymAction_nonneg (antiSelfDualPart F)
    refine ⟨hodgeStar_hodgeStar F, inner2_hodgeStar_left F G, ?_,
      hodgeStar_selfDual F, hodgeStar_antiSelfDual F, ?_,
      inner2_selfDual_antiSelfDual F G, inner2_split F G, hsp, hch, ?_, ?_, ?_⟩
    · intro i; ext r c
      simp only [selfDualPart, antiSelfDualPart, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    · intro Fp Fm hsum hFp hFm
      constructor
      · funext i r c
        have h1 : F i r c = Fp i r c + Fm i r c := by rw [hsum i]; rfl
        have h2 : hodgeStar F i r c = Fp i r c - Fm i r c := by
          have := hsum (hodgeDualIdx i)
          have hp' : Fp (hodgeDualIdx i) r c = Fp i r c := by
            have := congrFun (congrFun (congrFun hFp i) r) c; simpa [hodgeStar] using this
          have hm' : Fm (hodgeDualIdx i) r c = -Fm i r c := by
            have := congrFun (congrFun (congrFun hFm i) r) c; simpa [hodgeStar] using this
          have hs' : F (hodgeDualIdx i) r c = Fp (hodgeDualIdx i) r c + Fm (hodgeDualIdx i) r c := by
            rw [this]; rfl
          simpa [hodgeStar, hp', hm', sub_eq_add_neg] using hs'
        simp only [selfDualPart, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h1, h2]
        ring
      · funext i r c
        have h1 : F i r c = Fp i r c + Fm i r c := by rw [hsum i]; rfl
        have h2 : hodgeStar F i r c = Fp i r c - Fm i r c := by
          have := hsum (hodgeDualIdx i)
          have hp' : Fp (hodgeDualIdx i) r c = Fp i r c := by
            have := congrFun (congrFun (congrFun hFp i) r) c; simpa [hodgeStar] using this
          have hm' : Fm (hodgeDualIdx i) r c = -Fm i r c := by
            have := congrFun (congrFun (congrFun hFm i) r) c; simpa [hodgeStar] using this
          have hs' : F (hodgeDualIdx i) r c = Fp (hodgeDualIdx i) r c + Fm (hodgeDualIdx i) r c := by
            rw [this]; rfl
          simpa [hodgeStar, hp', hm', sub_eq_add_neg] using hs'
        simp only [antiSelfDualPart, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, h1, h2]
        ring
    · rw [hsp, hch, abs_le]; constructor <;> linarith
    · rw [hsp, hch, ← antiSelfDual_eq_zero_iff, ← ymAction_eq_zero_iff]
      constructor <;> intro h <;> linarith
    · rw [hsp, hch, ← selfDual_eq_zero_iff, ← ymAction_eq_zero_iff]
      constructor <;> intro h <;> linarith
  · intro N F₁ F₂ h1 h2
    have horth : inner2 F₁ F₂ = 0 := by
      have ha : inner2 F₁ F₂ = inner2 (hodgeStar F₁) F₂ := by rw [h1]
      rw [inner2_hodgeStar_left, h2, inner2_neg_right] at ha
      linarith
    have hym : ymAction (F₁ + F₂) = ymAction F₁ + ymAction F₂ := by
      simp only [ymAction]
      rw [inner2_add_left, inner2_add_right, inner2_add_right, horth,
          inner2_comm F₂ F₁, horth]
      ring
    have hch : chernDensity (F₁ + F₂) = ymAction F₁ - ymAction F₂ := by
      have hs : hodgeStar (F₁ + F₂) = F₁ - F₂ := by
        funext i
        change hodgeStar F₁ i + hodgeStar F₂ i = F₁ i - F₂ i
        rw [h1, h2]; simp [sub_eq_add_neg]
      simp only [chernDensity, ymAction, hs]
      rw [inner2_add_left, inner2_sub_right, inner2_sub_right, horth,
          inner2_comm F₂ F₁, horth]
      ring
    refine ⟨horth, hym, hch, ?_⟩
    intro hn1 hn2
    have hp1 : 0 < ymAction F₁ := lt_of_le_of_ne (ymAction_nonneg F₁)
      (Ne.symm fun hz => hn1 ((ymAction_eq_zero_iff F₁).mp hz))
    have hp2 : 0 < ymAction F₂ := lt_of_le_of_ne (ymAction_nonneg F₂)
      (Ne.symm fun hz => hn2 ((ymAction_eq_zero_iff F₂).mp hz))
    rw [hym, hch, abs_lt]
    constructor <;> linarith
  · intro N M w F hw
    have hpi : 8 * Real.pi ^ 2 ≠ 0 := by positivity
    have hCeq : 8 * Real.pi ^ 2 * ((1 / (8 * Real.pi ^ 2)) * ∑ k, w k * chernDensity (F k)) =
        ∑ k, w k * chernDensity (F k) := by field_simp [hpi]
    dsimp only
    rw [hCeq]
    have hdiff_pos : ∑ k, w k * ymAction (F k) - ∑ k, w k * chernDensity (F k) =
        2 * ∑ k, w k * ymAction (antiSelfDualPart (F k)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ymAction_split (F k), chernDensity_split (F k)]; ring
    have hdiff_neg : ∑ k, w k * ymAction (F k) + ∑ k, w k * chernDensity (F k) =
        2 * ∑ k, w k * ymAction (selfDualPart (F k)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ymAction_split (F k), chernDensity_split (F k)]; ring
    have hnn_m : 0 ≤ ∑ k, w k * ymAction (antiSelfDualPart (F k)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (ymAction_nonneg _)
    have hnn_p : 0 ≤ ∑ k, w k * ymAction (selfDualPart (F k)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (ymAction_nonneg _)
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · constructor
      · intro h k hk
        have hz : ∑ j, w j * ymAction (antiSelfDualPart (F j)) = 0 := by linarith
        have hj := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => mul_nonneg (hw j) (ymAction_nonneg _))).mp hz k (Finset.mem_univ _)
        have hym0 : ymAction (antiSelfDualPart (F k)) = 0 :=
          (mul_eq_zero.mp hj).resolve_left hk.ne'
        exact (antiSelfDual_eq_zero_iff (F k)).mp ((ymAction_eq_zero_iff _).mp hym0)
      · intro h
        have hz : ∑ k, w k * ymAction (antiSelfDualPart (F k)) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            rcases eq_or_lt_of_le (hw k) with h0 | hk
            · simp [← h0]
            · simp [(ymAction_eq_zero_iff _).mpr ((antiSelfDual_eq_zero_iff (F k)).mpr (h k hk))]
        linarith
    · constructor
      · intro h k hk
        have hz : ∑ j, w j * ymAction (selfDualPart (F j)) = 0 := by linarith
        have hj := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => mul_nonneg (hw j) (ymAction_nonneg _))).mp hz k (Finset.mem_univ _)
        have hym0 : ymAction (selfDualPart (F k)) = 0 :=
          (mul_eq_zero.mp hj).resolve_left hk.ne'
        exact (selfDual_eq_zero_iff (F k)).mp ((ymAction_eq_zero_iff _).mp hym0)
      · intro h
        have hz : ∑ k, w k * ymAction (selfDualPart (F k)) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            rcases eq_or_lt_of_le (hw k) with h0 | hk
            · simp [← h0]
            · simp [(ymAction_eq_zero_iff _).mpr ((selfDual_eq_zero_iff (F k)).mpr (h k hk))]
        linarith
  · intro N A B _ hB
    rw [hB, Matrix.mul_neg, Matrix.trace_neg]
  · intro F x hd hs
    rcases hs with hs | hs
    · have : (fun y => hodgeStarScalar (F y)) = F := funext hs
      rw [this]; exact hd x
    · have : (fun y => hodgeStarScalar (F y)) = fun y => -F y := funext hs
      rw [this, extDeriv2_neg, hd x, neg_zero]
  · let F : (Fin 4 → ℝ) → Fin 6 → ℝ := fun x i =>
      match i with
      | ⟨1, _⟩ => Real.exp (x 1) * Real.cos (x 0)
      | ⟨2, _⟩ => Real.exp (x 1) * Real.sin (x 0)
      | ⟨4, _⟩ => Real.exp (x 1) * Real.cos (x 0)
      | ⟨5, _⟩ => Real.exp (x 1) * Real.sin (x 0)
      | _ => 0
    have hsd : ∀ x, hodgeStarScalar (F x) = F x := by
      intro x; funext i; fin_cases i <;> rfl
    have hdF : ∀ x, extDeriv2 F x = 0 := by
      intro x
      have hp0_5 : deriv (fun s : ℝ => F (Function.update x 0 s) 5) (x 0) =
          Real.exp (x 1) * Real.cos (x 0) := by
        have hf : (fun s : ℝ => F (Function.update x 0 s) 5) =
            fun s : ℝ => Real.exp (x 1) * Real.sin s := by
          funext s; simp only [F, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]; rfl
        rw [hf]
        exact ((Real.hasDerivAt_sin (x 0)).const_mul (Real.exp (x 1))).deriv
      have hp1_1 : deriv (fun s : ℝ => F (Function.update x 1 s) 1) (x 1) =
          Real.exp (x 1) * Real.cos (x 0) := by
        have hf : (fun s : ℝ => F (Function.update x 1 s) 1) =
            fun s : ℝ => Real.exp s * Real.cos (x 0) := by
          funext s; simp only [F, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)]; rfl
        rw [hf]
        exact ((Real.hasDerivAt_exp (x 1)).mul_const (Real.cos (x 0))).deriv
      have hp0_4 : deriv (fun s : ℝ => F (Function.update x 0 s) 4) (x 0) =
          -(Real.exp (x 1) * Real.sin (x 0)) := by
        have hf : (fun s : ℝ => F (Function.update x 0 s) 4) =
            fun s : ℝ => Real.exp (x 1) * Real.cos s := by
          funext s; simp only [F, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]; rfl
        rw [hf]
        have := ((Real.hasDerivAt_cos (x 0)).const_mul (Real.exp (x 1))).deriv
        linarith
      have hp1_2 : deriv (fun s : ℝ => F (Function.update x 1 s) 2) (x 1) =
          Real.exp (x 1) * Real.sin (x 0) := by
        have hf : (fun s : ℝ => F (Function.update x 1 s) 2) =
            fun s : ℝ => Real.exp s * Real.sin (x 0) := by
          funext s; simp only [F, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)]; rfl
        rw [hf]
        exact ((Real.hasDerivAt_exp (x 1)).mul_const (Real.sin (x 0))).deriv
      have hz : ∀ (a : Fin 4) (b : Fin 6), b = 0 ∨ b = 3 →
          deriv (fun s : ℝ => F (Function.update x a s) b) (x a) = 0 := by
        intro a b hb
        rcases hb with rfl | rfl <;> simp [F]
      have hz2 : ∀ (a : Fin 4) (b : Fin 6), a = 2 ∨ a = 3 →
          deriv (fun s : ℝ => F (Function.update x a s) b) (x a) = 0 := by
        intro a b ha
        have hc : (fun s : ℝ => F (Function.update x a s) b) = fun _ => F x b := by
          funext s
          rcases ha with rfl | rfl <;> fin_cases b <;> simp [F, Function.update]
        rw [hc, deriv_const]
      funext j
      fin_cases j
      · simp only [extDeriv2, Fin.zero_eta, Matrix.cons_val_zero, Pi.zero_apply, hp0_5, hp1_1,
          hz 2 0 (Or.inl rfl)]; ring
      · simp only [extDeriv2, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply,
          hp0_4, hp1_2, hz 3 0 (Or.inl rfl)]; ring
      · simp only [extDeriv2, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Pi.zero_apply,
          hz 0 3 (Or.inr rfl), hz2 2 2 (Or.inl rfl), hz2 3 1 (Or.inr rfl)]; ring
      · simp only [extDeriv2, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_one,
          Matrix.cons_val_zero, Pi.zero_apply, hz 1 3 (Or.inr rfl), hz2 2 4 (Or.inl rfl),
          hz2 3 5 (Or.inr rfl)]; ring
    have hnorm : ∀ x, ∑ i : Fin 6, (F x i) ^ 2 = 2 * Real.exp (2 * x 1) := by
      intro x
      rw [Fin.sum_univ_six]
      simp only [F]
      have hsc : Real.cos (x 0) ^ 2 + Real.sin (x 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 0)
      have hexp : Real.exp (x 1) ^ 2 = Real.exp (2 * x 1) := by
        rw [sq, ← Real.exp_add]; ring_nf
      calc (0 : ℝ) ^ 2 + (Real.exp (x 1) * Real.cos (x 0)) ^ 2 +
            (Real.exp (x 1) * Real.sin (x 0)) ^ 2 + 0 ^ 2 +
            (Real.exp (x 1) * Real.cos (x 0)) ^ 2 +
            (Real.exp (x 1) * Real.sin (x 0)) ^ 2
          = 2 * Real.exp (x 1) ^ 2 * (Real.cos (x 0) ^ 2 + Real.sin (x 0) ^ 2) := by ring
        _ = 2 * Real.exp (2 * x 1) := by rw [hsc, hexp]; ring
    refine ⟨F, hsd, hdF, ?_, hnorm, ?_, ?_⟩
    · intro x
      have : (fun y => hodgeStarScalar (F y)) = F := funext hsd
      rw [this]; exact hdF x
    · intro x
      simpa only [hsd, sq] using hnorm x
    · refine ⟨0, fun _ => 1, ?_⟩
      intro h
      have hn0 := hnorm 0
      have hn1 := hnorm (fun _ => 1)
      have heq : ∑ i : Fin 6, (F 0 i) ^ 2 = ∑ i : Fin 6, (F (fun _ => 1) i) ^ 2 := by rw [h]
      rw [hn0, hn1] at heq
      simp only [Pi.zero_apply, mul_zero, Real.exp_zero, mul_one] at heq
      linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]
