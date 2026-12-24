import OMAStatements.S_mo_361991
import Mathlib.Algebra.Polynomial.Div

open OMA.S_mo_361991 Polynomial

namespace OMA.P_mo_361991

variable {K : Type*} [CommRing K]

theorem cancelX {p q : ChartRing K} (h : X * p = X * q) : p = q := by
  apply Polynomial.ext
  intro n
  simpa only [coeff_X_mul] using congrArg (fun r : ChartRing K => r.coeff (n + 1)) h

theorem divisible {f g : ChartRing K}
    (h : g.eval 0 = (X : Polynomial K) * f.eval 0) :
    ∃ b : ChartRing K, C (X : Polynomial K) * f + X * b = g := by
  have hz : (g - C (X : Polynomial K) * f).eval 0 = 0 := by
    simp [eval_sub, eval_mul, h]
  obtain ⟨b, hb⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans hz)
  exact ⟨b, by rw [← hb]; ring⟩

theorem q0_image (a b : ChartRing K) : q0 (dBeta0 a b) = 0 := by
  simp [q0, dBeta0, eval_mul]

theorem q1_image (a b : ChartRing K) : q1 (dBeta1 a b) = 0 := by
  simp [q1, dBeta1, eval_mul]

theorem liftCoeffs {a b c d : K}
    (h : q0 (constVec c d) = sectionU0 a b) : c = -b ∧ d = a := by
  have h0 := congrArg (fun p : Polynomial K => p.coeff 0) h
  have h1 := congrArg (fun p : Polynomial K => p.coeff 1) h
  simp [q0, constVec, sectionU0, mul_comm (X : Polynomial K), coeff_C_mul_X] at h0 h1
  exact ⟨by simpa using congrArg Neg.neg h1, h0⟩

theorem translate_sub (c : K) (z : DualNum K) :
    dualSub (dualAdd z (dualEps c)) (dualEps c) = z := by
  cases z
  simp [dualSub, dualAdd, dualEps]

end OMA.P_mo_361991

open OMA.P_mo_361991

theorem OMA.solution : type_of% @OMA.S_mo_361991.main := by
  intro K _
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b c d h
    have ha : a = c := congrArg Prod.fst h
    subst c
    have hb := congrArg Prod.snd h
    exact ⟨rfl, cancelX (add_left_cancel hb)⟩
  · intro p
    exact ⟨(0, C p), by simp [q0]⟩
  · rintro ⟨f, g⟩
    constructor
    · intro h
      have he : g.eval 0 = (X : Polynomial K) * f.eval 0 := sub_eq_zero.mp h
      obtain ⟨b, hb⟩ := divisible he
      exact ⟨f, b, by simp [dBeta0, hb]⟩
    · rintro ⟨a, b, h⟩
      rw [← h]
      exact q0_image a b
  · intro a b c d h
    have ha : a = c := congrArg Prod.snd h
    subst c
    have hb := congrArg Prod.fst h
    exact ⟨rfl, cancelX (add_left_cancel hb)⟩
  · intro p
    exact ⟨(C (-p), 0), by simp [q1]⟩
  · rintro ⟨f, g⟩
    constructor
    · intro h
      have he : f.eval 0 = (X : Polynomial K) * g.eval 0 := (sub_eq_zero.mp h).symm
      obtain ⟨b, hb⟩ := divisible he
      exact ⟨g, b, by simp [dBeta1, hb]⟩
    · rintro ⟨a, b, h⟩
      rw [← h]
      exact q1_image a b
  · rintro f g u v x y rfl h
    calc
      (v * g - f) * (u * x) = (v * u) * (g * x) - u * f * x := by ring
      _ = (g - u * f) * x := by rw [h, one_mul, sub_mul]
  · intro a b c d
    constructor
    · exact fun h => liftCoeffs h.1
    · rintro ⟨rfl, rfl⟩
      constructor <;> simp [q0, q1, constVec, sectionU0, sectionU1] <;> ring
  · rintro c₁ d₁ c₂ d₂ ⟨⟨xr, xe⟩, ⟨yr, ye⟩⟩
    simp [infTranslate, dualAdd, dualEps, add_comm c₁ c₂, add_comm d₁ d₂, add_assoc]
  · rintro c d ⟨⟨xr, xe⟩, ⟨yr, ye⟩⟩
    simp [infTranslate, dualAdd, dualEps, add_assoc]
  · intro c d x y X Y
    simp only [movingBlowupEq, trivialBlowupEq, infTranslate, translate_sub]
  · intro c d x y X Y h
    simpa [dualMul, dualSub, dualEps] using congrArg DualNum.re h
  · intro a b x y u v
    constructor
    · simp [movingBlowupEq, dualMul, dualSub, dualEps, dualOfBase, mul_comm b u, eq_comm]
    · simp [movingBlowupEq, dualMul, dualSub, dualEps, dualOfBase, neg_add, add_comm]
  · intro c d
    constructor
    · rintro ⟨a, b, h⟩
      have hz : q0 (constVec c d) = sectionU0 0 0 := by
        rw [← h, q0_image]
        simp [sectionU0]
      simpa using liftCoeffs hz
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, 0, by simp [dBeta0, constVec]⟩
