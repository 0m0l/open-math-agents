import OMAStatements.S_mo_178616
import Mathlib

namespace OMA.S_mo_178616.Proof

open Complex Metric Set

private structure QRaw where
  num : ℤ
  den : ℕ
  hden : 0 < den
  deriving DecidableEq

private def qZero : QRaw := ⟨0, 1, Nat.one_pos⟩
private def qOne : QRaw := ⟨1, 1, Nat.one_pos⟩
private def qInt (z : ℤ) : QRaw := ⟨z, 1, Nat.one_pos⟩
private def qFrac (n : ℤ) (d : ℕ) (hd : 0 < d := by decide) : QRaw := ⟨n, d, hd⟩

private noncomputable def qToReal (q : QRaw) : ℝ := (q.num : ℝ) / (q.den : ℝ)

private def qAdd (a b : QRaw) : QRaw :=
  if a.den = b.den then ⟨a.num + b.num, a.den, a.hden⟩
  else if b.den % a.den = 0 then ⟨a.num * (b.den / a.den : ℕ) + b.num, b.den, b.hden⟩
  else if a.den % b.den = 0 then ⟨a.num + b.num * (a.den / b.den : ℕ), a.den, a.hden⟩
  else ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

private def qNeg (a : QRaw) : QRaw := ⟨-a.num, a.den, a.hden⟩
private def qSub (a b : QRaw) : QRaw := qAdd a (qNeg b)
private def qMul (a b : QRaw) : QRaw := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩
private def qAbs (a : QRaw) : QRaw := ⟨|a.num|, a.den, a.hden⟩

private def qLeB (a b : QRaw) : Bool := decide (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ))
private def qLtB (a b : QRaw) : Bool := decide (a.num * (b.den : ℤ) < b.num * (a.den : ℤ))
private def qNonnegB (a : QRaw) : Bool := decide (0 ≤ a.num)

private lemma qToReal_zero : qToReal qZero = 0 := by simp [qToReal, qZero]
private lemma qToReal_one : qToReal qOne = 1 := by simp [qToReal, qOne]
private lemma qToReal_neg (a : QRaw) : qToReal (qNeg a) = -qToReal a := by
  simp [qToReal, qNeg, neg_div]

private lemma qToReal_add (a b : QRaw) : qToReal (qAdd a b) = qToReal a + qToReal b := by
  unfold qAdd qToReal
  have ha : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.hden.ne'
  have hb : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.hden.ne'
  split_ifs with h1 h2 h3
  · simp [h1, add_div]
  · have hdiv : (b.den / a.den : ℕ) * a.den = b.den :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)
    have hR : ((b.den / a.den : ℕ) : ℝ) * (a.den : ℝ) = (b.den : ℝ) := by exact_mod_cast hdiv
    field_simp [ha, hb]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linear_combination a.num * hR
  · have hdiv : (a.den / b.den : ℕ) * b.den = a.den :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h3)
    have hR : ((a.den / b.den : ℕ) : ℝ) * (b.den : ℝ) = (a.den : ℝ) := by exact_mod_cast hdiv
    field_simp [ha, hb]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linear_combination b.num * hR
  · push_cast
    field_simp [ha, hb]

private lemma qToReal_sub (a b : QRaw) : qToReal (qSub a b) = qToReal a - qToReal b := by
  rw [qSub, qToReal_add, qToReal_neg, sub_eq_add_neg]

private lemma qToReal_mul (a b : QRaw) : qToReal (qMul a b) = qToReal a * qToReal b := by
  simp [qToReal, qMul]
  ring

private lemma qToReal_abs (a : QRaw) : qToReal (qAbs a) = |qToReal a| := by
  have ha : (0 : ℝ) ≤ (a.den : ℝ) := Nat.cast_nonneg _
  simp [qToReal, qAbs, abs_div, abs_of_nonneg ha]

private lemma qToReal_le {a b : QRaw} (h : qLeB a b = true) : qToReal a ≤ qToReal b := by
  have hZ : a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ) := of_decide_eq_true h
  have hR : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast hZ
  exact (div_le_div_iff₀ (Nat.cast_pos.mpr a.hden) (Nat.cast_pos.mpr b.hden)).mpr hR

private lemma qToReal_lt {a b : QRaw} (h : qLtB a b = true) : qToReal a < qToReal b := by
  have hZ : a.num * (b.den : ℤ) < b.num * (a.den : ℤ) := of_decide_eq_true h
  have hR : (a.num : ℝ) * (b.den : ℝ) < (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast hZ
  exact (div_lt_div_iff₀ (Nat.cast_pos.mpr a.hden) (Nat.cast_pos.mpr b.hden)).mpr hR

private lemma qToReal_nonneg {a : QRaw} (h : qNonnegB a = true) : 0 ≤ qToReal a := by
  have hZ : 0 ≤ a.num := of_decide_eq_true h
  exact div_nonneg (by exact_mod_cast hZ) (Nat.cast_nonneg _)

private abbrev CQ := QRaw × QRaw

private noncomputable def cqToC (p : CQ) : ℂ := ⟨qToReal p.1, qToReal p.2⟩
private def cqZero : CQ := (qZero, qZero)
private def cqAdd (p q : CQ) : CQ := (qAdd p.1 q.1, qAdd p.2 q.2)
private def cqSub (p q : CQ) : CQ := (qSub p.1 q.1, qSub p.2 q.2)
private def cqMul (p q : CQ) : CQ :=
  (qSub (qMul p.1 q.1) (qMul p.2 q.2), qAdd (qMul p.1 q.2) (qMul p.2 q.1))
private def cqNorm (p : CQ) : QRaw := qAdd (qAbs p.1) (qAbs p.2)

private lemma cqToC_zero : cqToC cqZero = 0 := by
  apply Complex.ext <;> simp [cqToC, cqZero, qToReal_zero]

private lemma cqToC_ofReal (q : QRaw) : cqToC (q, qZero) = (qToReal q : ℂ) := by
  apply Complex.ext <;> simp [cqToC, qToReal_zero]

private lemma cqToC_add (p q : CQ) : cqToC (cqAdd p q) = cqToC p + cqToC q := by
  apply Complex.ext <;> simp [cqToC, cqAdd, qToReal_add]

private lemma cqToC_sub (p q : CQ) : cqToC (cqSub p q) = cqToC p - cqToC q := by
  apply Complex.ext <;> simp [cqToC, cqSub, qToReal_sub]

private lemma cqToC_mul (p q : CQ) : cqToC (cqMul p q) = cqToC p * cqToC q := by
  apply Complex.ext <;> simp [cqToC, cqMul, qToReal_sub, qToReal_add, qToReal_mul]

private lemma norm_cqToC_le (p : CQ) : ‖cqToC p‖ ≤ qToReal (cqNorm p) := by
  calc ‖cqToC p‖ ≤ |(cqToC p).re| + |(cqToC p).im| := norm_le_abs_re_add_abs_im _
    _ = qToReal (cqNorm p) := by simp [cqToC, cqNorm, qToReal_add, qToReal_abs]

private lemma qToReal_cqNorm_nonneg (p : CQ) : 0 ≤ qToReal (cqNorm p) := by
  rw [cqNorm, qToReal_add, qToReal_abs, qToReal_abs]
  positivity

private noncomputable def linC (v : Fin 6 → ℂ) : (Fin 6 → ℝ) →L[ℝ] ℂ :=
  ∑ j : Fin 6, (ContinuousLinearMap.proj j).smulRight (v j)

private lemma linC_apply (v : Fin 6 → ℂ) (w : Fin 6 → ℝ) :
    linC v w = ∑ j : Fin 6, (w j : ℂ) * v j := by
  simp [linC, Complex.real_smul]

private lemma linC_sub (u v : Fin 6 → ℂ) : linC u - linC v = linC (fun j => u j - v j) := by
  ext w
  simp only [sub_apply, linC_apply, mul_sub]
  rw [← Finset.sum_sub_distrib]

private lemma linC_smul_add_smul (a b : ℂ) (u v : Fin 6 → ℂ) :
    a • linC u + b • linC v = linC (fun j => a * u j + b * v j) := by
  ext w
  simp only [add_apply, smul_apply, linC_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private def rJetQ : QRaw := qFrac 1 (10 ^ 8)

private def x₀Q : Fin 6 → QRaw
  | 0 => qFrac 7722097459 (10 ^ 10)
  | 1 => qFrac 11535728094 (10 ^ 10)
  | 2 => qFrac 12682305500 (10 ^ 10)
  | 3 => qFrac 12849683355 (10 ^ 10)
  | 4 => qFrac 5662855768 (10 ^ 10)
  | 5 => qFrac 5956062022 (10 ^ 10)

private noncomputable def x₀R : Fin 6 → ℝ := fun i => qToReal (x₀Q i)
private noncomputable def rJetR : ℝ := qToReal rJetQ

private lemma rJetR_nonneg : 0 ≤ rJetR :=
  qToReal_nonneg (by decide : qNonnegB rJetQ = true)

private structure JetData where
  qval : CQ
  qdval : Fin 6 → CQ
  M : QRaw
  L : QRaw
  dM : Fin 6 → QRaw
  dL : Fin 6 → QRaw

private def jdConst (c : CQ) : JetData where
  qval := c
  qdval := fun _ => cqZero
  M := cqNorm c
  L := qZero
  dM := fun _ => qZero
  dL := fun _ => qZero

private def jdCoord (c₀ b : CQ) (k : Fin 6) : JetData where
  qval := cqAdd c₀ (cqMul b (x₀Q k, qZero))
  qdval := fun j => if j = k then b else cqZero
  M := qAdd (cqNorm (cqAdd c₀ (cqMul b (x₀Q k, qZero)))) (qMul (cqNorm b) rJetQ)
  L := cqNorm b
  dM := fun j => if j = k then cqNorm b else qZero
  dL := fun _ => qZero

private def jdSub (A B : JetData) : JetData where
  qval := cqSub A.qval B.qval
  qdval := fun j => cqSub (A.qdval j) (B.qdval j)
  M := qAdd A.M B.M
  L := qAdd A.L B.L
  dM := fun j => qAdd (A.dM j) (B.dM j)
  dL := fun j => qAdd (A.dL j) (B.dL j)

private def jdMul (A B : JetData) : JetData where
  qval := cqMul A.qval B.qval
  qdval := fun j => cqAdd (cqMul A.qval (B.qdval j)) (cqMul B.qval (A.qdval j))
  M := qMul A.M B.M
  L := qAdd (qMul A.M B.L) (qMul A.L B.M)
  dM := fun j => qAdd (qMul A.M (B.dM j)) (qMul B.M (A.dM j))
  dL := fun j =>
    qAdd (qAdd (qMul A.M (B.dL j)) (qMul A.L (B.dM j)))
         (qAdd (qMul B.M (A.dL j)) (qMul B.L (A.dM j)))

private def jdSq (A : JetData) : JetData := jdMul A A

private def sJD : Fin 6 → JetData
  | 0 => jdConst (qFrac (-109) 100, qFrac 94 100)
  | 1 => jdConst (qFrac (-109) 100, qFrac (-94) 100)
  | 2 => jdCoord (qFrac (-113) 100, qZero) (qZero, qOne) 0
  | 3 => jdCoord (qFrac (-113) 100, qZero) (qZero, qFrac (-1) 1) 0
  | 4 => jdCoord (qFrac (-124) 100, qZero) (qZero, qOne) 1
  | 5 => jdCoord (qFrac (-124) 100, qZero) (qZero, qFrac (-1) 1) 1

private def tJD : Fin 6 → JetData
  | 0 => jdCoord (qFrac (-109) 100, qZero) (qZero, qOne) 2
  | 1 => jdCoord (qFrac (-109) 100, qZero) (qZero, qFrac (-1) 1) 2
  | 2 => jdCoord (qFrac (-113) 100, qZero) (qZero, qOne) 3
  | 3 => jdCoord (qFrac (-113) 100, qZero) (qZero, qFrac (-1) 1) 3
  | 4 => jdCoord (qFrac (-124) 100, qZero) (qZero, qOne) 4
  | 5 => jdCoord (qFrac (-124) 100, qZero) (qZero, qFrac (-1) 1) 4

private def sigJD : JetData := jdCoord cqZero (qOne, qZero) 5

private def icJD (v : Fin 6 → JetData) : Fin 3 → JetData
  | 0 =>
    let s0 := v 0; let s02 := jdSq s0
    jdMul s0 (jdMul (jdSub (jdSq (v 1)) s02)
      (jdMul (jdSub (jdSq (v 2)) s02)
        (jdMul (jdSub (jdSq (v 3)) s02)
          (jdMul (jdSub (jdSq (v 4)) s02) (jdSub (jdSq (v 5)) s02)))))
  | 1 =>
    let s2 := v 2; let s22 := jdSq s2
    jdMul s2 (jdMul (jdSub (jdSq (v 0)) s22)
      (jdMul (jdSub (jdSq (v 1)) s22)
        (jdMul (jdSub (jdSq (v 3)) s22)
          (jdMul (jdSub (jdSq (v 4)) s22) (jdSub (jdSq (v 5)) s22)))))
  | 2 =>
    let s4 := v 4; let s42 := jdSq s4
    jdMul s4 (jdMul (jdSub (jdSq (v 0)) s42)
      (jdMul (jdSub (jdSq (v 1)) s42)
        (jdMul (jdSub (jdSq (v 2)) s42)
          (jdMul (jdSub (jdSq (v 3)) s42) (jdSub (jdSq (v 5)) s42)))))

private def diffJD (k : Fin 3) : JetData :=
  jdSub (icJD sJD k) (jdMul sigJD (icJD tJD k))

private def FQ : Fin 6 → QRaw
  | 0 => (diffJD 0).qval.1
  | 1 => (diffJD 0).qval.2
  | 2 => (diffJD 1).qval.1
  | 3 => (diffJD 1).qval.2
  | 4 => (diffJD 2).qval.1
  | 5 => (diffJD 2).qval.2

private def JQ : Fin 6 → Fin 6 → QRaw
  | 0, j => ((diffJD 0).qdval j).1
  | 1, j => ((diffJD 0).qdval j).2
  | 2, j => ((diffJD 1).qdval j).1
  | 3, j => ((diffJD 1).qdval j).2
  | 4, j => ((diffJD 2).qdval j).1
  | 5, j => ((diffJD 2).qdval j).2

private def dLQ : Fin 6 → Fin 6 → QRaw
  | 0, j => (diffJD 0).dL j
  | 1, j => (diffJD 0).dL j
  | 2, j => (diffJD 1).dL j
  | 3, j => (diffJD 1).dL j
  | 4, j => (diffJD 2).dL j
  | 5, j => (diffJD 2).dL j

private def MQ : Fin 6 → Fin 6 → QRaw
  | 0 => fun j => match j with
    | 0 => qFrac (-1772) (10^5) | 1 => qFrac 669 (10^5) | 2 => qFrac (-1108) (10^5)
    | 3 => qFrac 328 (10^5) | 4 => qFrac (-105) (10^5) | 5 => qFrac (-80) (10^5)
  | 1 => fun j => match j with
    | 0 => qFrac (-2011) (10^5) | 1 => qFrac (-1014) (10^5) | 2 => qFrac (-1186) (10^5)
    | 3 => qFrac (-1058) (10^5) | 4 => qFrac (-94) (10^5) | 5 => qFrac (-82) (10^5)
  | 2 => fun j => match j with
    | 0 => qFrac (-20324) (10^5) | 1 => qFrac 497 (10^5) | 2 => qFrac (-15442) (10^5)
    | 3 => qFrac (-3017) (10^5) | 4 => qFrac (-524) (10^5) | 5 => qFrac (-422) (10^5)
  | 3 => fun j => match j with
    | 0 => qFrac (-19487) (10^5) | 1 => qFrac 530 (10^5) | 2 => qFrac (-14783) (10^5)
    | 3 => qFrac (-2926) (10^5) | 4 => qFrac (-511) (10^5) | 5 => qFrac (-410) (10^5)
  | 4 => fun j => match j with
    | 0 => qFrac (-8441) (10^5) | 1 => qFrac (-1961) (10^5) | 2 => qFrac (-5855) (10^5)
    | 3 => qFrac (-2856) (10^5) | 4 => qFrac (-246) (10^5) | 5 => qFrac (-413) (10^5)
  | 5 => fun j => match j with
    | 0 => qFrac 47685 (10^5) | 1 => qFrac (-6395) (10^5) | 2 => qFrac 37445 (10^5)
    | 3 => qFrac 3306 (10^5) | 4 => qFrac 1371 (10^5) | 5 => qFrac 976 (10^5)

private def sum6 (f : Fin 6 → QRaw) : QRaw :=
  qAdd (qAdd (qAdd (f 0) (f 1)) (qAdd (f 2) (f 3))) (qAdd (f 4) (f 5))

private lemma qToReal_sum6 (f : Fin 6 → QRaw) :
    qToReal (sum6 f) = ∑ i : Fin 6, qToReal (f i) := by
  simp only [sum6, qToReal_add, Fin.sum_univ_six]
  ring

private lemma check_MF0_Q :
    ∀ i : Fin 6,
      qLeB (qAbs (sum6 fun m => qMul (MQ i m) (FQ m)))
           (qMul (qFrac 1 4) rJetQ) = true := by
  decide

private lemma check_errMJ_Q :
    ∀ i : Fin 6,
      qLeB (qAdd (sum6 fun j =>
                    qAbs (qSub (if i = j then qOne else qZero)
                               (sum6 fun m => qMul (MQ i m) (JQ m j))))
                 (sum6 fun j =>
                    sum6 fun m => qMul (qMul (qAbs (MQ i m)) (dLQ m j)) rJetQ))
           (qFrac 1 2) = true := by
  decide

private lemma check_errJM_Q :
    ∀ i : Fin 6,
      qLeB (sum6 fun j =>
              qAbs (qSub (if i = j then qOne else qZero)
                         (sum6 fun m => qMul (JQ i m) (MQ m j))))
           (qFrac 1 2) = true := by
  decide

private lemma check_x0_half :
    ∀ k : Fin 6, qLtB (qAdd (qFrac 1 2) rJetQ) (x₀Q k) = true := by
  decide

private lemma check_x0_2_gt :
    qLtB (qAdd (qFrac 94 100) rJetQ) (x₀Q 2) = true := by
  decide

private structure Jet (D : JetData) where
  val : (Fin 6 → ℝ) → ℂ
  dval : (Fin 6 → ℝ) → Fin 6 → ℂ
  hqval : val x₀R = cqToC D.qval
  hqdval : ∀ j, dval x₀R j = cqToC (D.qdval j)
  hderiv : ∀ z, HasFDerivAt val (linC (dval z)) z
  hM_nonneg : 0 ≤ qToReal D.M
  hL_nonneg : 0 ≤ qToReal D.L
  hdM_nonneg : ∀ j, 0 ≤ qToReal (D.dM j)
  hdL_nonneg : ∀ j, 0 ≤ qToReal (D.dL j)
  hM : ∀ z ∈ closedBall x₀R rJetR, ‖val z‖ ≤ qToReal D.M
  hL : ∀ z ∈ closedBall x₀R rJetR, ‖val z - val x₀R‖ ≤ qToReal D.L * rJetR
  hdM : ∀ z ∈ closedBall x₀R rJetR, ∀ j, ‖dval z j‖ ≤ qToReal (D.dM j)
  hdL : ∀ z ∈ closedBall x₀R rJetR, ∀ j,
      ‖dval z j - dval x₀R j‖ ≤ qToReal (D.dL j) * rJetR

private noncomputable def jetConst (c : CQ) : Jet (jdConst c) where
  val := fun _ => cqToC c
  dval := fun _ _ => 0
  hqval := rfl
  hqdval := fun _ => cqToC_zero.symm
  hderiv := fun z => by
    have h0 : linC (fun _ : Fin 6 => (0 : ℂ)) = 0 := by
      ext w; simp [linC_apply]
    rw [h0]
    exact hasFDerivAt_const (cqToC c) z
  hM_nonneg := qToReal_cqNorm_nonneg c
  hL_nonneg := by rw [jdConst, qToReal_zero]
  hdM_nonneg := fun _ => by rw [jdConst, qToReal_zero]
  hdL_nonneg := fun _ => by rw [jdConst, qToReal_zero]
  hM := fun _ _ => norm_cqToC_le c
  hL := fun _ _ => by simp [jdConst, qToReal_zero]
  hdM := fun _ _ _ => by simp [jdConst, qToReal_zero]
  hdL := fun _ _ _ => by simp [jdConst, qToReal_zero]

private noncomputable def jetCoord (c₀ b : CQ) (k : Fin 6) : Jet (jdCoord c₀ b k) where
  val := fun z => cqToC c₀ + cqToC b * (z k : ℂ)
  dval := fun _ j => if j = k then cqToC b else 0
  hqval := by
    rw [jdCoord, cqToC_add, cqToC_mul, cqToC_ofReal]
    rfl
  hqdval := fun j => by
    dsimp only [jdCoord]
    split_ifs
    · rfl
    · exact cqToC_zero.symm
  hderiv := fun z => by
    let p : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
    have hproj : HasFDerivAt (fun w : Fin 6 → ℝ => w k) p z :=
      (p.hasFDerivAt (x := z)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp [p])
    have hp : HasFDerivAt (fun w : Fin 6 → ℝ => (w k : ℂ))
        ((Complex.ofRealCLM).comp p) z :=
      (Complex.ofRealCLM.hasFDerivAt).comp z hproj
    have hm : HasFDerivAt (fun w : Fin 6 → ℝ => cqToC c₀ + cqToC b * (w k : ℂ))
        (0 + cqToC b • (Complex.ofRealCLM).comp p) z :=
      (hasFDerivAt_const (cqToC c₀) z).add (hp.const_mul (cqToC b))
    convert hm using 1
    ext w
    simp [linC_apply, Complex.ofRealCLM_apply, p, mul_comm]
  hM_nonneg := by
    dsimp only [jdCoord]
    rw [qToReal_add, qToReal_mul]
    exact add_nonneg (qToReal_cqNorm_nonneg _)
      (mul_nonneg (qToReal_cqNorm_nonneg _) rJetR_nonneg)
  hL_nonneg := qToReal_cqNorm_nonneg b
  hdM_nonneg := fun j => by
    dsimp only [jdCoord]
    split_ifs
    · exact qToReal_cqNorm_nonneg b
    · rw [qToReal_zero]
  hdL_nonneg := fun _ => by rw [jdCoord, qToReal_zero]
  hM := fun z hz => by
    dsimp only [jdCoord]
    rw [qToReal_add, qToReal_mul]
    have hball : |z k - x₀R k| ≤ rJetR := by
      have h1 : ‖(z - x₀R) k‖ ≤ ‖z - x₀R‖ := norm_le_pi_norm (z - x₀R) k
      have h2 : ‖z - x₀R‖ ≤ rJetR := mem_closedBall_iff_norm.mp hz
      simpa [Real.norm_eq_abs] using h1.trans h2
    have hdiff : cqToC c₀ + cqToC b * (z k : ℂ) =
        cqToC (cqAdd c₀ (cqMul b (x₀Q k, qZero))) + cqToC b * ((z k - x₀R k : ℝ) : ℂ) := by
      rw [cqToC_add, cqToC_mul, cqToC_ofReal]
      change _ = cqToC c₀ + cqToC b * (x₀R k : ℂ) + cqToC b * ((z k - x₀R k : ℝ) : ℂ)
      push_cast
      ring
    rw [hdiff]
    refine (norm_add_le (cqToC (cqAdd c₀ (cqMul b (x₀Q k, qZero))))
      (cqToC b * ((z k - x₀R k : ℝ) : ℂ))).trans (add_le_add (norm_cqToC_le _) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (norm_cqToC_le b) hball (abs_nonneg _) (qToReal_cqNorm_nonneg b)
  hL := fun z hz => by
    dsimp only [jdCoord]
    have hball : |z k - x₀R k| ≤ rJetR := by
      have h1 : ‖(z - x₀R) k‖ ≤ ‖z - x₀R‖ := norm_le_pi_norm (z - x₀R) k
      have h2 : ‖z - x₀R‖ ≤ rJetR := mem_closedBall_iff_norm.mp hz
      simpa [Real.norm_eq_abs] using h1.trans h2
    have hsub : (cqToC c₀ + cqToC b * (z k : ℂ)) - (cqToC c₀ + cqToC b * (x₀R k : ℂ)) =
        cqToC b * ((z k - x₀R k : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (norm_cqToC_le b) hball (abs_nonneg _) (qToReal_cqNorm_nonneg b)
  hdM := fun _ _ j => by
    dsimp only [jdCoord]
    split_ifs
    · exact norm_cqToC_le b
    · simp [qToReal_zero]
  hdL := fun _ _ j => by simp [jdCoord, qToReal_zero]

private noncomputable def jetSub {DA DB : JetData} (A : Jet DA) (B : Jet DB) :
    Jet (jdSub DA DB) where
  val := fun z => A.val z - B.val z
  dval := fun z j => A.dval z j - B.dval z j
  hqval := by rw [jdSub, cqToC_sub, A.hqval, B.hqval]
  hqdval := fun j => by rw [jdSub, cqToC_sub, A.hqdval, B.hqdval]
  hderiv := fun z => by
    rw [← linC_sub]
    exact (A.hderiv z).sub (B.hderiv z)
  hM_nonneg := by rw [jdSub, qToReal_add]; exact add_nonneg A.hM_nonneg B.hM_nonneg
  hL_nonneg := by rw [jdSub, qToReal_add]; exact add_nonneg A.hL_nonneg B.hL_nonneg
  hdM_nonneg := fun j => by rw [jdSub, qToReal_add]; exact add_nonneg (A.hdM_nonneg j) (B.hdM_nonneg j)
  hdL_nonneg := fun j => by rw [jdSub, qToReal_add]; exact add_nonneg (A.hdL_nonneg j) (B.hdL_nonneg j)
  hM := fun z hz => by
    rw [jdSub, qToReal_add]
    exact (norm_sub_le _ _).trans (add_le_add (A.hM z hz) (B.hM z hz))
  hL := fun z hz => by
    rw [jdSub, qToReal_add, add_mul]
    have hsub : (A.val z - B.val z) - (A.val x₀R - B.val x₀R) =
        (A.val z - A.val x₀R) - (B.val z - B.val x₀R) := by ring
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (A.hL z hz) (B.hL z hz))
  hdM := fun z hz j => by
    rw [jdSub, qToReal_add]
    exact (norm_sub_le _ _).trans (add_le_add (A.hdM z hz j) (B.hdM z hz j))
  hdL := fun z hz j => by
    rw [jdSub, qToReal_add, add_mul]
    have hsub : (A.dval z j - B.dval z j) - (A.dval x₀R j - B.dval x₀R j) =
        (A.dval z j - A.dval x₀R j) - (B.dval z j - B.dval x₀R j) := by ring
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (A.hdL z hz j) (B.hdL z hz j))

private noncomputable def jetMul {DA DB : JetData} (A : Jet DA) (B : Jet DB) :
    Jet (jdMul DA DB) where
  val := fun z => A.val z * B.val z
  dval := fun z j => A.val z * B.dval z j + B.val z * A.dval z j
  hqval := by rw [jdMul, cqToC_mul, A.hqval, B.hqval]
  hqdval := fun j => by
    rw [jdMul, cqToC_add, cqToC_mul, cqToC_mul, A.hqval, B.hqval, A.hqdval, B.hqdval]
  hderiv := fun z => by
    rw [← linC_smul_add_smul]
    exact (A.hderiv z).mul (B.hderiv z)
  hM_nonneg := by rw [jdMul, qToReal_mul]; exact mul_nonneg A.hM_nonneg B.hM_nonneg
  hL_nonneg := by
    rw [jdMul, qToReal_add, qToReal_mul, qToReal_mul]
    exact add_nonneg (mul_nonneg A.hM_nonneg B.hL_nonneg) (mul_nonneg A.hL_nonneg B.hM_nonneg)
  hdM_nonneg := fun j => by
    rw [jdMul, qToReal_add, qToReal_mul, qToReal_mul]
    exact add_nonneg (mul_nonneg A.hM_nonneg (B.hdM_nonneg j))
      (mul_nonneg B.hM_nonneg (A.hdM_nonneg j))
  hdL_nonneg := fun j => by
    dsimp only [jdMul]
    simp only [qToReal_add, qToReal_mul]
    exact add_nonneg
      (add_nonneg (mul_nonneg A.hM_nonneg (B.hdL_nonneg j)) (mul_nonneg A.hL_nonneg (B.hdM_nonneg j)))
      (add_nonneg (mul_nonneg B.hM_nonneg (A.hdL_nonneg j)) (mul_nonneg B.hL_nonneg (A.hdM_nonneg j)))
  hM := fun z hz => by
    rw [jdMul, qToReal_mul, norm_mul]
    exact mul_le_mul (A.hM z hz) (B.hM z hz) (norm_nonneg _) A.hM_nonneg
  hL := fun z hz => by
    rw [jdMul, qToReal_add, qToReal_mul, qToReal_mul]
    have hx₀ : x₀R ∈ closedBall x₀R rJetR := mem_closedBall_self rJetR_nonneg
    have hsub : A.val z * B.val z - A.val x₀R * B.val x₀R =
        A.val z * (B.val z - B.val x₀R) + (A.val z - A.val x₀R) * B.val x₀R := by ring
    rw [hsub, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_assoc]
      exact mul_le_mul (A.hM z hz) (B.hL z hz) (norm_nonneg _) A.hM_nonneg
    · rw [norm_mul, mul_right_comm]
      exact mul_le_mul (A.hL z hz) (B.hM x₀R hx₀) (norm_nonneg _)
        (mul_nonneg A.hL_nonneg rJetR_nonneg)
  hdM := fun z hz j => by
    dsimp only [jdMul]
    simp only [qToReal_add, qToReal_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (A.hM z hz) (B.hdM z hz j) (norm_nonneg _) A.hM_nonneg
    · rw [norm_mul]
      exact mul_le_mul (B.hM z hz) (A.hdM z hz j) (norm_nonneg _) B.hM_nonneg
  hdL := fun z hz j => by
    dsimp only [jdMul]
    simp only [qToReal_add, qToReal_mul]
    have hx₀ : x₀R ∈ closedBall x₀R rJetR := mem_closedBall_self rJetR_nonneg
    have hsub :
        (A.val z * B.dval z j + B.val z * A.dval z j) -
          (A.val x₀R * B.dval x₀R j + B.val x₀R * A.dval x₀R j) =
        (A.val z * (B.dval z j - B.dval x₀R j) + (A.val z - A.val x₀R) * B.dval x₀R j) +
        (B.val z * (A.dval z j - A.dval x₀R j) + (B.val z - B.val x₀R) * A.dval x₀R j) := by
      ring
    rw [hsub, add_mul, add_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, mul_assoc]
        exact mul_le_mul (A.hM z hz) (B.hdL z hz j) (norm_nonneg _) A.hM_nonneg
      · rw [norm_mul, mul_right_comm]
        exact mul_le_mul (A.hL z hz) (B.hdM x₀R hx₀ j) (norm_nonneg _)
          (mul_nonneg A.hL_nonneg rJetR_nonneg)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, mul_assoc]
        exact mul_le_mul (B.hM z hz) (A.hdL z hz j) (norm_nonneg _) B.hM_nonneg
      · rw [norm_mul, mul_right_comm]
        exact mul_le_mul (B.hL z hz) (A.hdM x₀R hx₀ j) (norm_nonneg _)
          (mul_nonneg B.hL_nonneg rJetR_nonneg)

private noncomputable def jetSq {DA : JetData} (A : Jet DA) : Jet (jdSq DA) := jetMul A A

private noncomputable def sJet (i : Fin 6) : Jet (sJD i) :=
  match i with
  | 0 => jetConst (qFrac (-109) 100, qFrac 94 100)
  | 1 => jetConst (qFrac (-109) 100, qFrac (-94) 100)
  | 2 => jetCoord (qFrac (-113) 100, qZero) (qZero, qOne) 0
  | 3 => jetCoord (qFrac (-113) 100, qZero) (qZero, qFrac (-1) 1) 0
  | 4 => jetCoord (qFrac (-124) 100, qZero) (qZero, qOne) 1
  | 5 => jetCoord (qFrac (-124) 100, qZero) (qZero, qFrac (-1) 1) 1

private noncomputable def tJet (i : Fin 6) : Jet (tJD i) :=
  match i with
  | 0 => jetCoord (qFrac (-109) 100, qZero) (qZero, qOne) 2
  | 1 => jetCoord (qFrac (-109) 100, qZero) (qZero, qFrac (-1) 1) 2
  | 2 => jetCoord (qFrac (-113) 100, qZero) (qZero, qOne) 3
  | 3 => jetCoord (qFrac (-113) 100, qZero) (qZero, qFrac (-1) 1) 3
  | 4 => jetCoord (qFrac (-124) 100, qZero) (qZero, qOne) 4
  | 5 => jetCoord (qFrac (-124) 100, qZero) (qZero, qFrac (-1) 1) 4

private noncomputable def sigJet : Jet sigJD := jetCoord cqZero (qOne, qZero) 5

private noncomputable def icJet {V : Fin 6 → JetData} (v : ∀ i, Jet (V i)) (k : Fin 3) :
    Jet (icJD V k) :=
  match k with
  | 0 =>
    let s0 := v 0; let s02 := jetSq s0
    jetMul s0 (jetMul (jetSub (jetSq (v 1)) s02)
      (jetMul (jetSub (jetSq (v 2)) s02)
        (jetMul (jetSub (jetSq (v 3)) s02)
          (jetMul (jetSub (jetSq (v 4)) s02) (jetSub (jetSq (v 5)) s02)))))
  | 1 =>
    let s2 := v 2; let s22 := jetSq s2
    jetMul s2 (jetMul (jetSub (jetSq (v 0)) s22)
      (jetMul (jetSub (jetSq (v 1)) s22)
        (jetMul (jetSub (jetSq (v 3)) s22)
          (jetMul (jetSub (jetSq (v 4)) s22) (jetSub (jetSq (v 5)) s22)))))
  | 2 =>
    let s4 := v 4; let s42 := jetSq s4
    jetMul s4 (jetMul (jetSub (jetSq (v 0)) s42)
      (jetMul (jetSub (jetSq (v 1)) s42)
        (jetMul (jetSub (jetSq (v 2)) s42)
          (jetMul (jetSub (jetSq (v 3)) s42) (jetSub (jetSq (v 5)) s42)))))

private noncomputable def diffJet (k : Fin 3) : Jet (diffJD k) :=
  jetSub (icJet sJet k) (jetMul sigJet (icJet tJet k))

private noncomputable def sVec (z : Fin 6 → ℝ) (i : Fin 6) : ℂ := (sJet i).val z
private noncomputable def tVec (z : Fin 6 → ℝ) (i : Fin 6) : ℂ := (tJet i).val z

private lemma invCoeff_expand0 (v : Fin 6 → ℂ) :
    inverseCoefficient v 0 =
      v 0 * ((v 1 ^ 2 - v 0 ^ 2) * ((v 2 ^ 2 - v 0 ^ 2) *
        ((v 3 ^ 2 - v 0 ^ 2) * ((v 4 ^ 2 - v 0 ^ 2) * (v 5 ^ 2 - v 0 ^ 2))))) := by
  have he : (Finset.univ.erase (0 : Fin 6)) = {1, 2, 3, 4, 5} := by decide
  rw [inverseCoefficient, he]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]

private lemma invCoeff_expand2 (v : Fin 6 → ℂ) :
    inverseCoefficient v 2 =
      v 2 * ((v 0 ^ 2 - v 2 ^ 2) * ((v 1 ^ 2 - v 2 ^ 2) *
        ((v 3 ^ 2 - v 2 ^ 2) * ((v 4 ^ 2 - v 2 ^ 2) * (v 5 ^ 2 - v 2 ^ 2))))) := by
  have he : (Finset.univ.erase (2 : Fin 6)) = {0, 1, 3, 4, 5} := by decide
  rw [inverseCoefficient, he]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]

private lemma invCoeff_expand4 (v : Fin 6 → ℂ) :
    inverseCoefficient v 4 =
      v 4 * ((v 0 ^ 2 - v 4 ^ 2) * ((v 1 ^ 2 - v 4 ^ 2) *
        ((v 2 ^ 2 - v 4 ^ 2) * ((v 3 ^ 2 - v 4 ^ 2) * (v 5 ^ 2 - v 4 ^ 2))))) := by
  have he : (Finset.univ.erase (4 : Fin 6)) = {0, 1, 2, 3, 5} := by decide
  rw [inverseCoefficient, he]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]

private lemma icJet_sVec (z : Fin 6 → ℝ) (k : Fin 3) :
    (icJet sJet k).val z = inverseCoefficient (sVec z) ⟨2 * k.1, by omega⟩ := by
  fin_cases k
  · simp [icJet, jetMul, jetSub, jetSq, sVec, invCoeff_expand0, sq]
  · simp [icJet, jetMul, jetSub, jetSq, sVec, invCoeff_expand2, sq]
  · simp [icJet, jetMul, jetSub, jetSq, sVec, invCoeff_expand4, sq]

private lemma icJet_tVec (z : Fin 6 → ℝ) (k : Fin 3) :
    (icJet tJet k).val z = inverseCoefficient (tVec z) ⟨2 * k.1, by omega⟩ := by
  fin_cases k
  · simp [icJet, jetMul, jetSub, jetSq, tVec, invCoeff_expand0, sq]
  · simp [icJet, jetMul, jetSub, jetSq, tVec, invCoeff_expand2, sq]
  · simp [icJet, jetMul, jetSub, jetSq, tVec, invCoeff_expand4, sq]

private noncomputable def F (z : Fin 6 → ℝ) : Fin 6 → ℝ
  | 0 => ((diffJet 0).val z).re
  | 1 => ((diffJet 0).val z).im
  | 2 => ((diffJet 1).val z).re
  | 3 => ((diffJet 1).val z).im
  | 4 => ((diffJet 2).val z).re
  | 5 => ((diffJet 2).val z).im

private noncomputable def Jval (z : Fin 6 → ℝ) : Fin 6 → Fin 6 → ℝ
  | 0, j => ((diffJet 0).dval z j).re
  | 1, j => ((diffJet 0).dval z j).im
  | 2, j => ((diffJet 1).dval z j).re
  | 3, j => ((diffJet 1).dval z j).im
  | 4, j => ((diffJet 2).dval z j).re
  | 5, j => ((diffJet 2).dval z j).im

private lemma F_x₀ : ∀ i, F x₀R i = qToReal (FQ i) := by
  intro i
  fin_cases i
  · exact congrArg Complex.re (diffJet 0).hqval
  · exact congrArg Complex.im (diffJet 0).hqval
  · exact congrArg Complex.re (diffJet 1).hqval
  · exact congrArg Complex.im (diffJet 1).hqval
  · exact congrArg Complex.re (diffJet 2).hqval
  · exact congrArg Complex.im (diffJet 2).hqval

private lemma Jval_x₀ : ∀ i j, Jval x₀R i j = qToReal (JQ i j) := by
  intro i j
  fin_cases i
  · exact congrArg Complex.re ((diffJet 0).hqdval j)
  · exact congrArg Complex.im ((diffJet 0).hqdval j)
  · exact congrArg Complex.re ((diffJet 1).hqdval j)
  · exact congrArg Complex.im ((diffJet 1).hqdval j)
  · exact congrArg Complex.re ((diffJet 2).hqdval j)
  · exact congrArg Complex.im ((diffJet 2).hqdval j)

private lemma Jval_lip : ∀ z ∈ closedBall x₀R rJetR, ∀ i j,
    |Jval z i j - Jval x₀R i j| ≤ qToReal (dLQ i j) * rJetR := by
  intro z hz i j
  fin_cases i
  · exact (Complex.abs_re_le_norm _).trans ((diffJet 0).hdL z hz j)
  · exact (Complex.abs_im_le_norm _).trans ((diffJet 0).hdL z hz j)
  · exact (Complex.abs_re_le_norm _).trans ((diffJet 1).hdL z hz j)
  · exact (Complex.abs_im_le_norm _).trans ((diffJet 1).hdL z hz j)
  · exact (Complex.abs_re_le_norm _).trans ((diffJet 2).hdL z hz j)
  · exact (Complex.abs_im_le_norm _).trans ((diffJet 2).hdL z hz j)

private noncomputable def linRow (row : Fin 6 → ℝ) : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin 6, row j • ContinuousLinearMap.proj j

private lemma linRow_apply (row v : Fin 6 → ℝ) :
    linRow row v = ∑ j : Fin 6, row j * v j := by
  simp [linRow, smul_eq_mul]

private lemma forall_fin6 (P : Fin 6 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i : Fin 6, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5

private lemma hasFDerivAt_F_coord :
    ∀ m : Fin 6, ∀ z : Fin 6 → ℝ, HasFDerivAt (fun w => F w m) (linRow (Jval z m)) z := by
  intro m z
  have hre : ∀ k : Fin 3,
      HasFDerivAt (fun w => ((diffJet k).val w).re)
        (Complex.reCLM.comp (linC ((diffJet k).dval z))) z := fun k =>
    Complex.reCLM.hasFDerivAt.comp z ((diffJet k).hderiv z)
  have him : ∀ k : Fin 3,
      HasFDerivAt (fun w => ((diffJet k).val w).im)
        (Complex.imCLM.comp (linC ((diffJet k).dval z))) z := fun k =>
    Complex.imCLM.hasFDerivAt.comp z ((diffJet k).hderiv z)
  revert m
  refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hre 0).congr_fderiv (by ext v; simp [linRow_apply, linC_apply, Jval, Complex.reCLM_apply, mul_comm])
  · exact (him 0).congr_fderiv (by ext v; simp [linRow_apply, linC_apply, Jval, Complex.imCLM_apply, mul_comm])
  · exact (hre 1).congr_fderiv (by ext v; simp [linRow_apply, linC_apply, Jval, Complex.reCLM_apply, mul_comm])
  · exact (him 1).congr_fderiv (by ext v; simp [linRow_apply, linC_apply, Jval, Complex.imCLM_apply, mul_comm])
  · exact (hre 2).congr_fderiv (by ext v; simp [linRow_apply, linC_apply, Jval, Complex.reCLM_apply, mul_comm])
  · exact (him 2).congr_fderiv (by ext v; simp [linRow_apply, linC_apply, Jval, Complex.imCLM_apply, mul_comm])

private noncomputable def T (z : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  z i - ∑ m : Fin 6, qToReal (MQ i m) * F z m

private lemma hasFDerivAt_T_coord (i : Fin 6) (z : Fin 6 → ℝ) :
    HasFDerivAt (fun w => T w i)
      (linRow fun j => (if i = j then 1 else 0) - ∑ m : Fin 6, qToReal (MQ i m) * Jval z m j)
      z := by
  let pi : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hi : HasFDerivAt (fun w : Fin 6 → ℝ => w i) pi z :=
    (pi.hasFDerivAt (x := z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp [pi])
  have hsum : HasFDerivAt (fun w => ∑ m : Fin 6, qToReal (MQ i m) * F w m)
      (∑ m : Fin 6, qToReal (MQ i m) • linRow (Jval z m)) z := by
    refine HasFDerivAt.fun_sum fun m _ => ?_
    exact (hasFDerivAt_F_coord m z).const_mul (qToReal (MQ i m))
  refine (hi.sub hsum).congr_fderiv ?_
  ext v
  simp [pi, linRow_apply]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp
  · simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

private lemma invCoeff_conj (v : Fin 6 → ℂ)
    (h1 : v 1 = star (v 0)) (h3 : v 3 = star (v 2)) (h5 : v 5 = star (v 4)) :
    inverseCoefficient v 1 = star (inverseCoefficient v 0) ∧
    inverseCoefficient v 3 = star (inverseCoefficient v 2) ∧
    inverseCoefficient v 5 = star (inverseCoefficient v 4) := by
  let flip : Fin 6 ≃ Fin 6 :=
    { toFun := fun i => match i with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
      invFun := fun i => match i with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hflip : ∀ i : Fin 6, v (flip i) = star (v i) := by
    intro i; fin_cases i
    · exact h1
    · simp [flip, h1]
    · exact h3
    · simp [flip, h3]
    · exact h5
    · simp [flip, h5]
  have hgen : ∀ i : Fin 6, inverseCoefficient v (flip i) = star (inverseCoefficient v i) := by
    intro i
    rw [inverseCoefficient, inverseCoefficient, Complex.star_def, map_mul, map_prod,
      ← Complex.star_def, hflip i]
    congr 1
    refine Finset.prod_bij (fun j _ => flip j) (fun j hj => ?_)
      (fun j₁ _ j₂ _ h => flip.injective h) (fun j hj => ?_) (fun j _ => ?_)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      exact fun h => hj (flip.injective (h.trans (flip.apply_symm_apply i).symm))
    · refine ⟨flip j, ?_, flip.apply_symm_apply j⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      exact fun h => hj (flip.injective h)
    · rw [Complex.star_def, map_sub, map_pow, map_pow, hflip j]
      simp only [← Complex.star_def, star_star]
  exact ⟨hgen 0, hgen 2, hgen 4⟩

private lemma main_disproof :
    ¬ (∀ p m : ℕ, 0 < p → 2 * m ≤ p →
        ∀ s t : Fin p → ℂ, Admissible m s → Admissible m t →
        (∀ i, (s i).re = (t i).re) → s ≠ t →
        ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i) := by
  intro hmain
  let B := closedBall x₀R rJetR
  have hB_closed : IsClosed B := isClosed_closedBall
  have hB_complete : CompleteSpace B := hB_closed.completeSpace_coe
  have hB_nonempty : Nonempty B := ⟨⟨x₀R, mem_closedBall_self rJetR_nonneg⟩⟩
  have hT_deriv : ∀ i : Fin 6, ∀ z ∈ B,
      ‖linRow fun j => (if i = j then 1 else 0) - ∑ m : Fin 6, qToReal (MQ i m) * Jval z m j‖ ≤
        (1 / 2 : ℝ) := by
    intro i z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    rw [linRow_apply, Real.norm_eq_abs]
    have hsplit : ∀ j : Fin 6,
        ((if i = j then (1 : ℝ) else 0) - ∑ m : Fin 6, qToReal (MQ i m) * Jval z m j) =
          ((if i = j then (1 : ℝ) else 0) - ∑ m : Fin 6, qToReal (MQ i m) * Jval x₀R m j) +
            ∑ m : Fin 6, qToReal (MQ i m) * (Jval x₀R m j - Jval z m j) := by
      intro j
      simp [mul_sub, Finset.sum_sub_distrib]
    calc |∑ j : Fin 6, ((if i = j then 1 else 0) - ∑ m, qToReal (MQ i m) * Jval z m j) * v j|
        ≤ ∑ j : Fin 6, |((if i = j then 1 else 0) - ∑ m, qToReal (MQ i m) * Jval z m j) * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 6, (|(if i = j then (1 : ℝ) else 0) -
              ∑ m, qToReal (MQ i m) * Jval x₀R m j| +
            ∑ m : Fin 6, |qToReal (MQ i m)| * qToReal (dLQ m j) * rJetR) * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (norm_le_pi_norm v j) (abs_nonneg _) ?_
          · rw [hsplit j]
            refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [abs_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [abs_sub_comm]
            exact Jval_lip z hz m j
          · refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun m _ => ?_)
            have hdL_nn : 0 ≤ qToReal (dLQ m j) := by
              fin_cases m
              · exact (diffJet 0).hdL_nonneg j
              · exact (diffJet 0).hdL_nonneg j
              · exact (diffJet 1).hdL_nonneg j
              · exact (diffJet 1).hdL_nonneg j
              · exact (diffJet 2).hdL_nonneg j
              · exact (diffJet 2).hdL_nonneg j
            exact mul_nonneg (mul_nonneg (abs_nonneg _) hdL_nn) rJetR_nonneg
      _ = (∑ j : Fin 6, (|(if i = j then (1 : ℝ) else 0) -
              ∑ m, qToReal (MQ i m) * Jval x₀R m j| +
            ∑ m : Fin 6, |qToReal (MQ i m)| * qToReal (dLQ m j) * rJetR)) * ‖v‖ := by
          rw [Finset.sum_mul]
      _ ≤ (1 / 2 : ℝ) * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          have hq := qToReal_le (check_errMJ_Q i)
          have hhalf : qToReal (qFrac 1 2) = (1 / 2 : ℝ) := by norm_num [qToReal, qFrac]
          rw [hhalf, qToReal_add, qToReal_sum6] at hq
          refine le_trans ?_ hq
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun j _ => ?_
            rw [qToReal_abs, qToReal_sub, qToReal_sum6]
            have hif : qToReal (if i = j then qOne else qZero) = if i = j then 1 else 0 := by
              split_ifs <;> simp [qToReal_one, qToReal_zero]
            rw [hif]
            refine le_of_eq (congrArg abs (congrArg _ ?_))
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [qToReal_mul, Jval_x₀]
          · rw [qToReal_sum6]
            refine Finset.sum_le_sum fun j _ => ?_
            rw [qToReal_sum6]
            refine Finset.sum_le_sum fun m _ => ?_
            rw [qToReal_mul, qToReal_mul, qToReal_abs]
            rfl
  have hT_lip : ∀ x ∈ B, ∀ y ∈ B, ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg (x - y)))).mpr
      fun i => ?_
    rw [Real.norm_eq_abs]
    exact (convex_closedBall x₀R rJetR).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => T w i) (fun z _ => (hasFDerivAt_T_coord i z).hasFDerivWithinAt)
      (hT_deriv i) hy hx
  have hT_x₀ : ‖T x₀R - x₀R‖ ≤ (1 / 4 : ℝ) * rJetR := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) rJetR_nonneg)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    have hsub : (T x₀R - x₀R) i = -(∑ m : Fin 6, qToReal (MQ i m) * F x₀R m) := by
      simp [T]
    rw [hsub, abs_neg]
    have hq := qToReal_le (check_MF0_Q i)
    rw [qToReal_abs, qToReal_sum6, qToReal_mul] at hq
    have hq14 : qToReal (qFrac 1 4) = (1 / 4 : ℝ) := by norm_num [qToReal, qFrac]
    rw [hq14] at hq
    refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl fun m _ => ?_))) hq
    rw [F_x₀, qToReal_mul]
  have hT_maps : ∀ z ∈ B, T z ∈ B := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz ⊢
    calc ‖T z - x₀R‖ ≤ ‖T z - T x₀R‖ + ‖T x₀R - x₀R‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (1 / 2 : ℝ) * ‖z - x₀R‖ + (1 / 4 : ℝ) * rJetR :=
          add_le_add (hT_lip z hz x₀R (mem_closedBall_self rJetR_nonneg)) hT_x₀
      _ ≤ (1 / 2 : ℝ) * rJetR + (1 / 4 : ℝ) * rJetR :=
          add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num)) le_rfl
      _ ≤ rJetR := by linarith [rJetR_nonneg]
  let TB : B → B := fun z => ⟨T z.1, hT_maps z.1 z.2⟩
  have hcon : ContractingWith (1 / 2 : NNReal) TB := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa [TB, Subtype.dist_eq, dist_eq_norm] using hT_lip x.1 x.2 y.1 y.2
  let xStar := (hcon.fixedPoint TB).1
  have hxStar_mem : xStar ∈ B := (hcon.fixedPoint TB).2
  have hxStar_fix : T xStar = xStar := congrArg Subtype.val (hcon.fixedPoint_isFixedPt)
  have hMF : ∀ i : Fin 6, ∑ m : Fin 6, qToReal (MQ i m) * F xStar m = 0 := by
    intro i
    have hi := congrFun hxStar_fix i
    simp only [T] at hi
    linarith
  have hF_zero : F xStar = 0 := by
    by_contra hne
    have hpos : 0 < ‖F xStar‖ := norm_pos_iff.mpr hne
    have hle : ‖F xStar‖ ≤ (1 / 2 : ℝ) * ‖F xStar‖ := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      have hid : F xStar i = ∑ j : Fin 6,
          ((if i = j then (1 : ℝ) else 0) - ∑ m : Fin 6, Jval x₀R i m * qToReal (MQ m j)) *
            F xStar j := by
        have hzero : ∀ m : Fin 6, ∑ j : Fin 6, qToReal (MQ m j) * F xStar j = 0 := hMF
        calc F xStar i
            = (∑ j : Fin 6, (if i = j then (1 : ℝ) else 0) * F xStar j) -
                ∑ m : Fin 6, Jval x₀R i m * (∑ j : Fin 6, qToReal (MQ m j) * F xStar j) := by
              simp [hzero]
          _ = ∑ j : Fin 6, ((if i = j then (1 : ℝ) else 0) -
                ∑ m : Fin 6, Jval x₀R i m * qToReal (MQ m j)) * F xStar j := by
              simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hid]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin 6, |((if i = j then (1 : ℝ) else 0) -
              ∑ m : Fin 6, Jval x₀R i m * qToReal (MQ m j)) * F xStar j|
          ≤ ∑ j : Fin 6, |(if i = j then (1 : ℝ) else 0) -
              ∑ m : Fin 6, Jval x₀R i m * qToReal (MQ m j)| * ‖F xStar‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (F xStar) j) (abs_nonneg _)
        _ = (∑ j : Fin 6, |(if i = j then (1 : ℝ) else 0) -
              ∑ m : Fin 6, Jval x₀R i m * qToReal (MQ m j)|) * ‖F xStar‖ := by rw [← Finset.sum_mul]
        _ ≤ (1 / 2 : ℝ) * ‖F xStar‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hq := qToReal_le (check_errJM_Q i)
            have hhalf : qToReal (qFrac 1 2) = (1 / 2 : ℝ) := by norm_num [qToReal, qFrac]
            rw [hhalf, qToReal_sum6] at hq
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hq
            rw [qToReal_abs, qToReal_sub, qToReal_sum6]
            have hif : qToReal (if i = j then qOne else qZero) = if i = j then 1 else 0 := by
              split_ifs <;> simp [qToReal_one, qToReal_zero]
            rw [hif]
            refine congrArg abs (congrArg _ (Finset.sum_congr rfl fun m _ => ?_))
            rw [qToReal_mul, Jval_x₀]
    linarith
  have hxStar_coord : ∀ k : Fin 6, |xStar k - x₀R k| ≤ rJetR := fun k => by
    have h1 : ‖(xStar - x₀R) k‖ ≤ ‖xStar - x₀R‖ := norm_le_pi_norm (xStar - x₀R) k
    have h2 : ‖xStar - x₀R‖ ≤ rJetR := mem_closedBall_iff_norm.mp hxStar_mem
    simpa [Real.norm_eq_abs] using h1.trans h2
  have hx0_pos : ∀ k : Fin 6, (1 / 2 : ℝ) < xStar k := by
    intro k
    have hq := qToReal_lt (check_x0_half k)
    have hhalf : qToReal (qFrac 1 2) = (1 / 2 : ℝ) := by norm_num [qToReal, qFrac]
    rw [qToReal_add, hhalf] at hq
    change (1 / 2 : ℝ) + rJetR < x₀R k at hq
    linarith [(abs_le.mp (hxStar_coord k)).1]
  have hs_adm : Admissible 3 (sVec xStar) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;>
        simp [sVec, sJet, jetConst, jetCoord, cqToC, qToReal, qFrac, qZero] <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [sVec, sJet, jetConst, jetCoord, cqToC, realPartBlock, qToReal, qFrac, qZero] <;>
        norm_num
    · intro i hi; omega
    · intro i j hi hev hj
      fin_cases i <;> fin_cases j <;> dsimp only at hi hev hj ⊢
      all_goals try exact False.elim (by omega)
      · refine ⟨by simp [sVec, sJet, jetConst, cqToC, qToReal, qFrac]; try norm_num,
          Complex.ext (by simp [sVec, sJet, jetConst, cqToC])
            (by simp [sVec, sJet, jetConst, cqToC, qToReal, qFrac]; try norm_num)⟩
      · refine ⟨by simp [sVec, sJet, jetCoord, cqToC, qToReal_zero, qToReal_one]; linarith [hx0_pos 0],
          Complex.ext (by simp [sVec, sJet, jetCoord, cqToC, qToReal_zero, qToReal_one])
            (by simp [sVec, sJet, jetCoord, cqToC, qToReal, qZero, qOne, qFrac]; try ring)⟩
      · refine ⟨by simp [sVec, sJet, jetCoord, cqToC, qToReal_zero, qToReal_one]; linarith [hx0_pos 1],
          Complex.ext (by simp [sVec, sJet, jetCoord, cqToC, qToReal_zero, qToReal_one])
            (by simp [sVec, sJet, jetCoord, cqToC, qToReal, qZero, qOne, qFrac]; try ring)⟩
  have ht_adm : Admissible 3 (tVec xStar) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;>
        simp [tVec, tJet, jetCoord, cqToC, qToReal, qFrac, qZero] <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [tVec, tJet, jetCoord, cqToC, realPartBlock, qToReal, qFrac, qZero] <;> norm_num
    · intro i hi; omega
    · intro i j hi hev hj
      fin_cases i <;> fin_cases j <;> dsimp only at hi hev hj ⊢
      all_goals try exact False.elim (by omega)
      · refine ⟨by simp [tVec, tJet, jetCoord, cqToC, qToReal_zero, qToReal_one]; linarith [hx0_pos 2],
          Complex.ext (by simp [tVec, tJet, jetCoord, cqToC, qToReal_zero, qToReal_one])
            (by simp [tVec, tJet, jetCoord, cqToC, qToReal, qZero, qOne, qFrac]; try ring)⟩
      · refine ⟨by simp [tVec, tJet, jetCoord, cqToC, qToReal_zero, qToReal_one]; linarith [hx0_pos 3],
          Complex.ext (by simp [tVec, tJet, jetCoord, cqToC, qToReal_zero, qToReal_one])
            (by simp [tVec, tJet, jetCoord, cqToC, qToReal, qZero, qOne, qFrac]; try ring)⟩
      · refine ⟨by simp [tVec, tJet, jetCoord, cqToC, qToReal_zero, qToReal_one]; linarith [hx0_pos 4],
          Complex.ext (by simp [tVec, tJet, jetCoord, cqToC, qToReal_zero, qToReal_one])
            (by simp [tVec, tJet, jetCoord, cqToC, qToReal, qZero, qOne, qFrac]; try ring)⟩
  have hre : ∀ i : Fin 6, (sVec xStar i).re = (tVec xStar i).re := by
    intro i; fin_cases i <;>
      simp [sVec, tVec, sJet, tJet, jetConst, jetCoord, cqToC, qToReal, qZero]
  have hne : sVec xStar ≠ tVec xStar := by
    intro heq
    have h0 := congrArg Complex.im (congrFun heq 0)
    have hq := qToReal_lt check_x0_2_gt
    have h94 : qToReal (qFrac 94 100) = (94 / 100 : ℝ) := by norm_num [qToReal, qFrac]
    rw [qToReal_add, h94] at hq
    change (94 / 100 : ℝ) + rJetR < x₀R 2 at hq
    have hgt : (94 / 100 : ℝ) < xStar 2 := by linarith [(abs_le.mp (hxStar_coord 2)).1]
    simp [sVec, tVec, sJet, tJet, jetConst, jetCoord, cqToC, qToReal, qZero, qOne, qFrac] at h0
    linarith
  have heven : ∀ k : Fin 3,
      inverseCoefficient (sVec xStar) ⟨2 * k.1, by omega⟩ =
        (xStar 5 : ℂ) * inverseCoefficient (tVec xStar) ⟨2 * k.1, by omega⟩ := by
    intro k
    have hre0 : ((diffJet k).val xStar).re = 0 := by
      have hi := congrFun hF_zero ⟨2 * k.1, by omega⟩
      fin_cases k <;> exact hi
    have him0 : ((diffJet k).val xStar).im = 0 := by
      have hi := congrFun hF_zero ⟨2 * k.1 + 1, by omega⟩
      fin_cases k <;> exact hi
    have hdiff0 : (diffJet k).val xStar = 0 := Complex.ext hre0 him0
    have hsig : sigJet.val xStar = (xStar 5 : ℂ) := by
      apply Complex.ext <;> simp [sigJet, jetCoord, cqToC, cqZero, qToReal_zero, qToReal_one]
    have hval : (diffJet k).val xStar =
        inverseCoefficient (sVec xStar) ⟨2 * k.1, by omega⟩ -
          (xStar 5 : ℂ) * inverseCoefficient (tVec xStar) ⟨2 * k.1, by omega⟩ := by
      rw [diffJet, jetSub, jetMul]
      dsimp only
      rw [icJet_sVec, icJet_tVec, hsig]
    rw [hval] at hdiff0
    exact sub_eq_zero.mp hdiff0
  have hs_conj := invCoeff_conj (sVec xStar)
    (Complex.ext (by simp [sVec, sJet, jetConst, cqToC])
      (by simp [sVec, sJet, jetConst, cqToC, qToReal, qFrac]; norm_num))
    (Complex.ext (by simp [sVec, sJet, jetCoord, cqToC])
      (by simp [sVec, sJet, jetCoord, cqToC, qToReal, qZero, qOne, qFrac]; try ring))
    (Complex.ext (by simp [sVec, sJet, jetCoord, cqToC])
      (by simp [sVec, sJet, jetCoord, cqToC, qToReal, qZero, qOne, qFrac]; try ring))
  have ht_conj := invCoeff_conj (tVec xStar)
    (Complex.ext (by simp [tVec, tJet, jetCoord, cqToC])
      (by simp [tVec, tJet, jetCoord, cqToC, qToReal, qZero, qOne, qFrac]; try ring))
    (Complex.ext (by simp [tVec, tJet, jetCoord, cqToC])
      (by simp [tVec, tJet, jetCoord, cqToC, qToReal, qZero, qOne, qFrac]; try ring))
    (Complex.ext (by simp [tVec, tJet, jetCoord, cqToC])
      (by simp [tVec, tJet, jetCoord, cqToC, qToReal, qZero, qOne, qFrac]; try ring))
  have h0_eq : inverseCoefficient (sVec xStar) 0 = (xStar 5 : ℂ) * inverseCoefficient (tVec xStar) 0 :=
    heven 0
  have h2_eq : inverseCoefficient (sVec xStar) 2 = (xStar 5 : ℂ) * inverseCoefficient (tVec xStar) 2 :=
    heven 1
  have h4_eq : inverseCoefficient (sVec xStar) 4 = (xStar 5 : ℂ) * inverseCoefficient (tVec xStar) 4 :=
    heven 2
  refine hmain 6 3 (by norm_num) (by norm_num) (sVec xStar) (tVec xStar)
    hs_adm ht_adm hre hne
    ⟨xStar 5, (hx0_pos 5).trans' (by norm_num) |>.ne', forall_fin6 _
      h0_eq
      (by rw [hs_conj.1, ht_conj.1, h0_eq, Complex.star_def, map_mul, Complex.conj_ofReal,
            ← Complex.star_def])
      h2_eq
      (by rw [hs_conj.2.1, ht_conj.2.1, h2_eq, Complex.star_def, map_mul, Complex.conj_ofReal,
            ← Complex.star_def])
      h4_eq
      (by rw [hs_conj.2.2, ht_conj.2.2, h4_eq, Complex.star_def, map_mul, Complex.conj_ofReal,
            ← Complex.star_def])⟩

end OMA.S_mo_178616.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178616.main) :=
  OMA.S_mo_178616.Proof.main_disproof
