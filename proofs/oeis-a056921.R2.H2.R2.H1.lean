import OMAReductions.R_oeis_a056921_R2_H2_R2
import Mathlib

namespace OMA.P_oeis_a056921_R2_H2_R2_H1

open Matrix

private def matM (p : ℕ) (x : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![1, x; 1, x + 1]

private def matMinv (p : ℕ) (x : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![x + 1, -x; -1, 1]

private def matC (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![1, -2; 1, -1]

private def matCinv (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![-1, 2; -1, 1]

private lemma matC_mul_inv (p : ℕ) : matC p * matCinv p = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matC, matCinv] <;> ring

private lemma matCinv_mul (p : ℕ) : matCinv p * matC p = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matC, matCinv] <;> ring

private lemma matM_mul_inv (p : ℕ) (x : ZMod p) : matM p x * matMinv p x = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matM, matMinv]

private lemma matM_det (p : ℕ) (x : ZMod p) : (matM p x).det = 1 := by
  simp [matM, det_fin_two]

private lemma list_prod_det (p : ℕ) (L : List (ZMod p)) :
    (L.map (matM p)).prod.det = 1 := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [det_mul, matM_det, ih]

private lemma prod_mul_reverse_inv (p : ℕ) (L : List (ZMod p)) :
    (L.map (matM p)).prod * (L.reverse.map (matMinv p)).prod = 1 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, Matrix.mul_one]
    calc matM p x * (xs.map (matM p)).prod * ((xs.reverse.map (matMinv p)).prod * matMinv p x)
        = matM p x * ((xs.map (matM p)).prod * (xs.reverse.map (matMinv p)).prod) * matMinv p x := by
          simp only [Matrix.mul_assoc]
      _ = matM p x * 1 * matMinv p x := by rw [ih]
      _ = 1 := by rw [Matrix.mul_one, matM_mul_inv]

private lemma conj_matM (p : ℕ) (x : ZMod p) :
    matC p * matM p x * matCinv p = (-1 : ZMod p) • matMinv p (-4 - x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matC, matCinv, matM, matMinv] <;> ring

private lemma conj_list_prod (p : ℕ) (L : List (ZMod p)) :
    matC p * (L.map (matM p)).prod * matCinv p =
      ((-1 : ZMod p) ^ L.length) • (L.map (fun x => matMinv p (-4 - x))).prod := by
  induction L with
  | nil =>
    simp [matC_mul_inv]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc matC p * (matM p x * (xs.map (matM p)).prod) * matCinv p
        = (matC p * matM p x * matCinv p) * (matC p * (xs.map (matM p)).prod * matCinv p) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (matCinv p) (matC p), matCinv_mul, Matrix.one_mul]
      _ = ((-1 : ZMod p) • matMinv p (-4 - x)) *
          (((-1 : ZMod p) ^ xs.length) • (xs.map (fun y => matMinv p (-4 - y))).prod) := by
          rw [conj_matM, ih]
      _ = ((-1 : ZMod p) ^ (xs.length + 1)) •
          (matMinv p (-4 - x) * (xs.map (fun y => matMinv p (-4 - y))).prod) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']

private lemma trace_eq_of_mul_eq_one_det_one {R : Type*} [CommRing R]
    (X Y : Matrix (Fin 2) (Fin 2) R) (hXY : X * Y = 1) (hdet : X.det = 1) :
    Y.trace = X.trace := by
  let Xadj : Matrix (Fin 2) (Fin 2) R := !![X 1 1, -X 0 1; -X 1 0, X 0 0]
  have hXadj : Xadj * X = 1 := by
    have hd : X 0 0 * X 1 1 - X 0 1 * X 1 0 = 1 := by simpa [det_fin_two] using hdet
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Xadj, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  have hY : Y = Xadj := by
    calc Y = 1 * Y := (Matrix.one_mul Y).symm
      _ = (Xadj * X) * Y := by rw [hXadj]
      _ = Xadj * (X * Y) := Matrix.mul_assoc _ _ _
      _ = Xadj := by rw [hXY, Matrix.mul_one]
  rw [hY]
  simp [Matrix.trace, Fin.sum_univ_two, Xadj, add_comm]

private lemma range'_map_eq_reverse_shift (p a b len : ℕ)
    (hsum : a + b + len + 3 = p ∨ a + b + len + 3 = 2 * p) :
    (List.range' a len).map (fun k : ℕ => (-4 : ZMod p) - (k : ZMod p)) =
      (List.range' b len).reverse.map (fun k : ℕ => (k : ZMod p)) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range'] at hi1
    simp only [List.getElem_map, List.getElem_range', List.getElem_reverse, List.length_range']
    have hnat : ((a + i + (b + (len - 1 - i)) + 4 : ℕ) : ZMod p) = 0 := by
      rcases hsum with h | h
      · have heq : a + i + (b + (len - 1 - i)) + 4 = p := by omega
        rw [heq, ZMod.natCast_self]
      · have heq : a + i + (b + (len - 1 - i)) + 4 = 2 * p := by omega
        rw [heq]; push_cast; rw [ZMod.natCast_self]; ring
    push_cast at hnat ⊢
    linear_combination -hnat

theorem main : OMA.R_oeis_a056921_R2_H2_R2.H1 := by
  intro p hp hp3
  by_cases hp5 : p < 5
  · have hp_eq : p = 3 := by
      have := hp.two_le
      omega
    subst hp_eq
    decide
  push Not at hp5
  have : Fact p.Prime := ⟨hp⟩
  let L : List (ZMod p) := (List.range' 1 p).reverse.map (fun k : ℕ => (k : ZMod p))
  let A : Matrix (Fin 2) (Fin 2) (ZMod p) := (L.map (matM p)).prod
  have hgoal : ((List.range' 1 p).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod = A := by
    simp [A, L, List.map_map, Function.comp_def, matM]
  rw [hgoal]
  let u : List (ZMod p) := (List.range' (p - 4) 5).reverse.map (fun k : ℕ => (k : ZMod p))
  let v : List (ZMod p) := (List.range' 1 (p - 5)).reverse.map (fun k : ℕ => (k : ZMod p))
  have hr_split : List.range' 1 p = List.range' 1 (p - 5) ++ List.range' (p - 4) 5 := by
    have := @List.range'_append_1 1 (p - 5) 5
    rw [show 1 + (p - 5) = p - 4 by omega, show p - 5 + 5 = p by omega] at this
    exact this.symm
  have hL_eq : L = u ++ v := by
    simp only [L, u, v, hr_split, List.reverse_append, List.map_append]
  let K : List (ZMod p) := L.map (fun x => -4 - x)
  have hKrev_eq : K.reverse = v ++ u := by
    have h1 : K.reverse = (List.range' 1 p).map (fun k : ℕ => (-4 : ZMod p) - (k : ZMod p)) := by
      simp [K, L, List.map_reverse, List.map_map, Function.comp_def]
    rw [h1, hr_split, List.map_append]
    congr 1
    · exact range'_map_eq_reverse_shift p 1 1 (p - 5) (Or.inl (by omega))
    · exact range'_map_eq_reverse_shift p (p - 4) (p - 4) 5 (Or.inr (by omega))
  let U : Matrix (Fin 2) (Fin 2) (ZMod p) := (u.map (matM p)).prod
  let V : Matrix (Fin 2) (Fin 2) (ZMod p) := (v.map (matM p)).prod
  have hA_uv : A = U * V := by
    simp only [A, U, V, hL_eq, List.map_append, List.prod_append]
  let B : Matrix (Fin 2) (Fin 2) (ZMod p) := (K.reverse.map (matM p)).prod
  have hB_vu : B = V * U := by
    simp only [B, U, V, hKrev_eq, List.map_append, List.prod_append]
  have hconj := conj_list_prod p L
  have hLlen : L.length = p := by simp [L]
  have hneg1 : (-1 : ZMod p) ^ L.length = -1 := by
    rw [hLlen]
    have hodd : Odd p := ⟨p / 2, by omega⟩
    exact hodd.neg_one_pow
  rw [hneg1, neg_one_smul] at hconj
  have hKinv : (L.map (fun x => matMinv p (-4 - x))).prod = (K.map (matMinv p)).prod := by
    simp [K, List.map_map, Function.comp_def]
  rw [hKinv] at hconj
  have hBK : B * (K.map (matMinv p)).prod = 1 := by
    have h := prod_mul_reverse_inv p K.reverse
    simpa [B] using h
  have hBdet : B.det = 1 := list_prod_det p K.reverse
  have htr_K : (K.map (matMinv p)).prod.trace = B.trace :=
    trace_eq_of_mul_eq_one_det_one B (K.map (matMinv p)).prod hBK hBdet
  have htr_A_conj : (matC p * A * matCinv p).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, matCinv_mul, Matrix.one_mul]
  have htr_eq : A.trace = -A.trace := by
    calc A.trace = (matC p * A * matCinv p).trace := htr_A_conj.symm
      _ = (-(K.map (matMinv p)).prod).trace := by rw [hconj]
      _ = -(K.map (matMinv p)).prod.trace := Matrix.trace_neg _
      _ = -B.trace := by rw [htr_K]
      _ = -(V * U).trace := by rw [hB_vu]
      _ = -(U * V).trace := by rw [Matrix.trace_mul_comm]
      _ = -A.trace := by rw [hA_uv]
  have h2tr : (2 : ZMod p) * A.trace = 0 := by linear_combination htr_eq
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have : p ≤ 2 := Nat.le_of_dvd (by decide) h2dvd
    omega
  exact (mul_eq_zero.mp h2tr).resolve_left h2ne

end OMA.P_oeis_a056921_R2_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a056921_R2_H2_R2.H1 :=
  OMA.P_oeis_a056921_R2_H2_R2_H1.main
