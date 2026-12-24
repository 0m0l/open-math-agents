import OMAStatements.S_mo_85966
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_85966.main := by
  intro p _ f x n hunit h
  let a : PadicInt p := f.eval x
  let d : PadicInt p := f.derivative.eval x
  let v : PadicInt p := ↑(hunit.unit⁻¹)
  have hderiv : d * v = 1 := by
    have h1 : (hunit.unit : PadicInt p) = d := hunit.unit_spec
    calc
      d * v = (hunit.unit : PadicInt p) * v := by rw [← h1]
      _ = (hunit.unit : PadicInt p) * ↑hunit.unit⁻¹ := rfl
      _ = 1 := hunit.unit.mul_inv
  let g : Polynomial (PadicInt p) :=
    Polynomial.taylor x f - Polynomial.C a - Polynomial.C d * Polynomial.X
  have hg : Polynomial.X ^ 2 ∣ g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    interval_cases i
    · simp [g, a, d, Polynomial.taylor_coeff_zero, Polynomial.coeff_sub,
        Polynomial.coeff_C, Polynomial.coeff_X]
    · simp [g, a, d, Polynomial.taylor_coeff_one, Polynomial.coeff_sub,
        Polynomial.coeff_C]
  obtain ⟨q, hq⟩ := hg
  have htaylor : Polynomial.taylor x f =
      Polynomial.C a + Polynomial.C d * Polynomial.X + Polynomial.X ^ 2 * q := by
    rw [← hq]
    ring
  have h_eval : f.eval (x - a * v) = (Polynomial.taylor x f).eval (-(a * v)) := by
    rw [Polynomial.taylor_eval]
    congr 1
    ring
  have heval_taylor : (Polynomial.taylor x f).eval (-(a * v)) =
      a + d * (-(a * v)) + (-(a * v)) ^ 2 * q.eval (-(a * v)) := by
    rw [htaylor]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
  have hmain : f.eval (x - a * v) = a ^ 2 * (v ^ 2 * q.eval (-(a * v))) := by
    rw [h_eval, heval_taylor]
    calc
      a + d * (-(a * v)) + (-(a * v)) ^ 2 * q.eval (-(a * v))
          = a + (-(a * (d * v))) + (-(a * v)) ^ 2 * q.eval (-(a * v)) := by ring
      _ = a + (-(a * 1)) + (-(a * v)) ^ 2 * q.eval (-(a * v)) := by rw [hderiv]
      _ = a ^ 2 * (v ^ 2 * q.eval (-(a * v))) := by ring
  have hdiv_a2 : a ^ 2 ∣ f.eval (x - a * v) :=
    ⟨v ^ 2 * q.eval (-(a * v)), hmain⟩
  have hsq : (p : PadicInt p) ^ (2 * n) ∣ a ^ 2 := by
    have h1 : (p : PadicInt p) ^ n ∣ a := by simpa [a] using h
    have h2 : (p : PadicInt p) ^ n * (p : PadicInt p) ^ n ∣ a * a :=
      mul_dvd_mul h1 h1
    rw [← pow_add] at h2
    rw [← two_mul] at h2
    simpa [pow_two] using h2
  simpa [a, v] using dvd_trans hsq hdiv_a2
