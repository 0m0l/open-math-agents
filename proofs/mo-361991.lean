import OMAStatements.S_mo_361991
import Mathlib.Algebra.Polynomial.Div

open Polynomial OMA.S_mo_361991

namespace OMA.BlowupProof

variable {R : Type*} [CommRing R]

private theorem cancelX {p q : Polynomial R} (h : X * p = X * q) : p = q := by
  ext n
  simpa only [coeff_X_mul] using congrArg (fun r : Polynomial R => r.coeff (n + 1)) h

private theorem factorX {p : Polynomial R} (h : p.eval 0 = 0) :
    ∃ r : Polynomial R, p = X * r :=
  X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using h)

variable {K : Type*} [CommRing K]

private theorem kernel0 (f g : ChartRing K) :
    q0 (f, g) = 0 ↔ ∃ α β : ChartRing K, dBeta0 α β = (f, g) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := factorX (p := g - C X * f) (by
      simpa [q0, eval_sub, eval_mul] using h)
    exact ⟨f, r, Prod.ext rfl (eq_add_of_sub_eq' hr).symm⟩
  · rintro ⟨α, β, h⟩
    rw [← h]
    simp [q0, dBeta0, eval_add, eval_mul]

private theorem kernel1 (f g : ChartRing K) :
    q1 (f, g) = 0 ↔ ∃ γ δ : ChartRing K, dBeta1 γ δ = (f, g) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := factorX (p := f - C X * g) (by
      rw [eval_sub, eval_mul, eval_C, sub_eq_zero]
      exact (sub_eq_zero.mp h).symm)
    exact ⟨g, r, Prod.ext (eq_add_of_sub_eq' hr).symm rfl⟩
  · rintro ⟨γ, δ, h⟩
    rw [← h]
    simp [q1, dBeta1, eval_add, eval_mul]

private theorem constantCoeffs (a b c d : K)
    (h : q0 (constVec c d) = sectionU0 a b) : c = -b ∧ d = a := by
  have e : C d - C c * X = sectionU0 a b := by
    simpa only [q0, constVec, eval_C, mul_comm X (C c)] using h
  have h₀ : d = a := by
    simpa [sectionU0, coeff_sub, coeff_add, coeff_C, coeff_C_mul_X] using
      congrArg (fun p : Polynomial K => p.coeff 0) e
  have h₁ : -c = b := by
    simpa [sectionU0, coeff_sub, coeff_add, coeff_C, coeff_C_mul_X] using
      congrArg (fun p : Polynomial K => p.coeff 1) e
  exact ⟨neg_eq_iff_eq_neg.mp h₁, h₀⟩

private theorem constantLift (a b c d : K) :
    (q0 (constVec c d) = sectionU0 a b ∧ q1 (constVec c d) = sectionU1 a b) ↔
      (c = -b ∧ d = a) := by
  constructor
  · exact fun h => constantCoeffs a b c d h.1
  · rintro ⟨rfl, rfl⟩
    simp [q0, q1, constVec, sectionU0, sectionU1]

private theorem cancelTranslation (c : K) (z : DualNum K) :
    dualSub (dualAdd z (dualEps c)) (dualEps c) = z := by
  cases z
  simp [dualSub, dualAdd, dualEps]

end OMA.BlowupProof

open OMA.BlowupProof

theorem OMA.solution : type_of% @OMA.S_mo_361991.main := by
  intro K _
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro α₁ β₁ α₂ β₂ h
    have ha : α₁ = α₂ := congrArg Prod.fst h
    subst α₂
    exact ⟨rfl, cancelX (add_left_cancel (congrArg Prod.snd h))⟩
  · intro p
    exact ⟨(0, C p), by simp [q0]⟩
  · rintro ⟨f, g⟩
    exact kernel0 f g
  · intro γ₁ δ₁ γ₂ δ₂ h
    have hg : γ₁ = γ₂ := congrArg Prod.snd h
    subst γ₂
    exact ⟨rfl, cancelX (add_left_cancel (congrArg Prod.fst h))⟩
  · intro p
    exact ⟨(C (-p), 0), by simp [q1]⟩
  · rintro ⟨f, g⟩
    exact kernel1 f g
  · rintro f g u v x y rfl h
    calc
      (v * g - f) * (u * x) = ((v * u) * g - u * f) * x := by ring
      _ = (g - u * f) * x := by rw [h, one_mul]
  · exact constantLift
  · rintro c₁ d₁ c₂ d₂ ⟨⟨xr, xe⟩, ⟨yr, ye⟩⟩
    simp [infTranslate, dualAdd, dualEps, add_left_comm, add_comm]
  · rintro c d ⟨⟨xr, xe⟩, ⟨yr, ye⟩⟩
    simp [infTranslate, dualAdd, dualEps, add_assoc]
  · intro c d x y X Y
    simp only [movingBlowupEq, trivialBlowupEq, infTranslate, cancelTranslation]
  · intro c d x y X Y h
    simpa [movingBlowupEq, dualMul, dualSub, dualEps] using congrArg DualNum.re h
  · intro a b x y u v
    have hu : a + b * u - a = b * u := by ring
    have hv : -(a * v + b) + b = -a * v := by ring
    constructor <;>
      simp [movingBlowupEq, dualMul, dualSub, dualEps, dualOfBase, DualNum.mk.injEq,
        eq_comm, hu, hv]
  · intro c d
    change (∃ α β : ChartRing K, dBeta0 α β = (C (C c), C (C d))) ↔ _
    rw [← kernel0 (C (C c)) (C (C d))]
    constructor
    · intro h
      have hh : q0 (constVec c d) = sectionU0 0 0 := by
        simpa [constVec, sectionU0] using h
      simpa using constantCoeffs 0 0 c d hh
    · rintro ⟨rfl, rfl⟩
      simp [q0]
