import OMAStatements.S_mo_483663
import Mathlib

namespace OMA.Aux483663

abbrev H := Quaternion ℝ

def qi : H := ⟨0, 1, 0, 0⟩
def qj : H := ⟨0, 0, 1, 0⟩

@[simp] lemma h1_re : (1 : H).re = 1 := rfl
@[simp] lemma h1_imI : (1 : H).imI = 0 := rfl
@[simp] lemma h1_imJ : (1 : H).imJ = 0 := rfl
@[simp] lemma h1_imK : (1 : H).imK = 0 := rfl
@[simp] lemma h0_imI : (0 : H).imI = 0 := rfl
@[simp] lemma qi_re : qi.re = 0 := rfl
@[simp] lemma qi_imI : qi.imI = 1 := rfl
@[simp] lemma qi_imJ : qi.imJ = 0 := rfl
@[simp] lemma qi_imK : qi.imK = 0 := rfl
@[simp] lemma qj_re : qj.re = 0 := rfl
@[simp] lemma qj_imI : qj.imI = 0 := rfl
@[simp] lemma qj_imJ : qj.imJ = 1 := rfl
@[simp] lemma qj_imK : qj.imK = 0 := rfl

lemma qi_inv : qi⁻¹ = -qi := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp

lemma qi_ne : qi ≠ 0 := by
  intro h
  have := congrArg (fun q : H => q.imI) h
  simp at this

noncomputable def sc (t : ℝ) (x : Fin 3 → H) : Fin 3 → H := ![t • x 0, x 1, t⁻¹ • x 2]

def ex : Fin 3 → ℤ := ![1, 0, -1]

lemma term_scale (A B C : H) (I J : Fin 3) (x : Fin 3 → H) :
    (17/18 : ℝ) • (A * sc 1 x I * B * sc 1 x J * C)
      + (17/18 : ℝ) • (A * sc (-1) x I * B * sc (-1) x J * C)
      + (-2/9 : ℝ) • (A * sc 2 x I * B * sc 2 x J * C)
      + (-2/9 : ℝ) • (A * sc (-2) x I * B * sc (-2) x J * C)
      + (-2/9 : ℝ) • (A * sc (1/2) x I * B * sc (1/2) x J * C)
      + (-2/9 : ℝ) • (A * sc (-1/2) x I * B * sc (-1/2) x J * C)
      = if ex I + ex J = 0 then A * x I * B * x J * C else 0 := by
  fin_cases I <;> fin_cases J <;>
    simp [sc, ex, smul_smul] <;> module

noncomputable def Qmid {n : ℕ} (i j : Fin n → Fin 3) (a b c : Fin n → H) (x : Fin 3 → H) : H :=
  ∑ t, if ex (i t) + ex (j t) = 0 then a t * x (i t) * b t * x (j t) * c t else 0

lemma mid_eq {n : ℕ} (i j : Fin n → Fin 3) (a b c : Fin n → H) (x : Fin 3 → H) :
    Qmid i j a b c x =
      (17/18 : ℝ) • OMA.S_mo_483663.quadraticValue i j a b c (sc 1 x)
      + (17/18 : ℝ) • OMA.S_mo_483663.quadraticValue i j a b c (sc (-1) x)
      + (-2/9 : ℝ) • OMA.S_mo_483663.quadraticValue i j a b c (sc 2 x)
      + (-2/9 : ℝ) • OMA.S_mo_483663.quadraticValue i j a b c (sc (-2) x)
      + (-2/9 : ℝ) • OMA.S_mo_483663.quadraticValue i j a b c (sc (1/2) x)
      + (-2/9 : ℝ) • OMA.S_mo_483663.quadraticValue i j a b c (sc (-1/2) x) := by
  simp only [Qmid, OMA.S_mo_483663.quadraticValue, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [term_scale]

lemma sc_mem (x : Fin 3 → H) (t : ℝ) (ht : t ≠ 0) (h : x 1 = x 0 * (x 1)⁻¹ * x 2) :
    sc t x 1 = sc t x 0 * (sc t x 1)⁻¹ * sc t x 2 := by
  simp only [sc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ ht, one_smul]
  exact h

end OMA.Aux483663

open OMA.Aux483663 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483663.main) := by
  intro h
  obtain ⟨n, i, j, a, b, c, hQ⟩ := h (Quaternion ℝ)
  have hS : ∀ x : Fin 3 → H, x 1 ≠ 0 → x 1 = x 0 * (x 1)⁻¹ * x 2 → Qmid i j a b c x = 0 := by
    intro x h1 h2
    have hz : ∀ t : ℝ, t ≠ 0 → OMA.S_mo_483663.quadraticValue i j a b c (sc t x) = 0 :=
      fun t ht => (hQ (sc t x) (by simpa [sc] using h1)).mpr (sc_mem x t ht h2)
    rw [mid_eq, hz 1 (by norm_num), hz (-1) (by norm_num), hz 2 (by norm_num),
      hz (-2) (by norm_num), hz (1/2) (by norm_num), hz (-1/2) (by norm_num)]
    simp
  have h1 := hS ![1, 1, 1] (by simp) (by simp)
  have h2 := hS ![1, qi, -1] (by simpa using qi_ne) (by simp [qi_inv])
  have h3 := hS ![qj, 1, -qj] (by simp) (by ext <;> simp)
  have h4 := hS ![qj, qi, -qj] (by simpa using qi_ne) (by show qi = qj * qi⁻¹ * -qj; rw [qi_inv]; ext <;> simp)
  have hp : OMA.S_mo_483663.quadraticValue i j a b c ![0, 1, 0] =
      (1/2 : ℝ) • Qmid i j a b c ![1, 1, 1] + (1/2 : ℝ) • Qmid i j a b c ![1, qi, -1]
      + (1/2 : ℝ) • Qmid i j a b c ![qj, 1, -qj] - (1/2 : ℝ) • Qmid i j a b c ![qj, qi, -qj] := by
    simp only [Qmid, OMA.S_mo_483663.quadraticValue, Finset.smul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    generalize i t = I
    generalize j t = J
    fin_cases I <;> fin_cases J <;> simp [ex] <;> module
  have hp0 : OMA.S_mo_483663.quadraticValue i j a b c ![0, 1, 0] = 0 := by
    rw [hp, h1, h2, h3, h4]; simp
  have := (hQ ![0, 1, 0] (by simp)).mp hp0
  simp at this
