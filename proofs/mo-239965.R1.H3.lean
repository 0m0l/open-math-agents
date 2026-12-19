import OMAReductions.R_mo_239965_R1

/-! Agent: codex
Model: gpt-6
-/

open Finset
open scoped BigOperators
namespace PolyAux
variable {S : Type} [CommRing S]

def Q (c : ℕ → S) (z : S) (n : ℕ) : S :=
  ∑ j ∈ range (n+1), c (n-j) * z^j

lemma Q_succ (c : ℕ → S) (z : S) (n : ℕ) :
    Q c z (n+1) = c (n+1) + z * Q c z n := by
  unfold Q
  rw [sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, mul_one, pow_succ]
  rw [mul_sum]
  rw [add_comm (c (n+1))]
  congr 1
  apply sum_congr rfl
  intro j hj
  ring

def D (c : ℕ → S) (x y : S) (n : ℕ) : S :=
  ∑ i ∈ range n, x^i * Q c y (n-1-i)

lemma D_succ (c : ℕ → S) (x y : S) (n : ℕ) :
    D c x y (n+1) = Q c y n + x * D c x y n := by
  unfold D
  rw [sum_range_succ']
  simp only [Nat.add_sub_cancel, pow_zero, one_mul, Nat.sub_zero]
  rw [mul_sum]
  rw [add_comm (Q c y n)]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [pow_succ]
  have e : n - (i+1) = n - 1 - i := by omega
  rw [e]
  ring

lemma D_telescope (c : ℕ → S) (x y : S) (n : ℕ) :
    (x-y) * D c x y n = Q c x n - Q c y n := by
  induction n with
  | zero => simp [D, Q]
  | succ n ih =>
    rw [D_succ, Q_succ, Q_succ]
    calc
      (x-y) * (Q c y n + x * D c x y n) =
          (x-y) * Q c y n + x * ((x-y) * D c x y n) := by ring
      _ = _ := by rw [ih]; ring

def E (c : ℕ → S) (z : S) (n : ℕ) : S :=
  ∑ j ∈ range n, (j+1 : ℕ) * c (n-1-j) * z^j

lemma E_succ (c : ℕ → S) (z : S) (n : ℕ) :
    E c z (n+1) = Q c z n + z * E c z n := by
  unfold E Q
  rw [sum_range_succ', sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one, pow_succ,
    Nat.cast_add, Nat.cast_one]
  rw [mul_sum]
  have hs : (∑ j ∈ range n, ((j : S)+1+1) * c (n-(j+1)) * (z^j*z)) =
      (∑ j ∈ range n, c (n-(j+1)) * (z^j*z)) +
      (∑ j ∈ range n, z * (((j : S)+1) * c (n-1-j) * z^j)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [show n-1-j = n-(j+1) by omega]
    ring
  rw [hs]
  ring

lemma D_diag (c : ℕ → S) (x : S) (n : ℕ) : D c x x n = E c x n := by
  induction n with
  | zero => simp [D, E]
  | succ n ih => rw [D_succ, E_succ, ih]
lemma row_sum (c : ℕ → S) (y : S) (r i : ℕ) (hi : i < r) :
    (∑ j ∈ range r, (if i+j < r then c (r-1-(i+j)) else 0) * y^j) =
      Q c y (r-1-i) := by
  have he : r-1-i+1 = r-i := by omega
  unfold Q
  rw [he]
  have hs : range (r-i) ⊆ range r := range_mono (by omega)
  calc
    _ = ∑ j ∈ range (r-i), (if i+j < r then c (r-1-(i+j)) else 0) * y^j := by
      symm
      apply sum_subset hs
      intro j hj hj'
      have hn : ¬ i+j < r := by simp only [mem_range] at hj hj'; omega
      simp [hn]
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      have hj' : j < r-i := mem_range.mp hj
      rw [if_pos (by omega : i+j < r), show r-1-(i+j) = r-1-i-j by omega]

lemma D_rows (c : ℕ → S) (x y : S) (r : ℕ) :
    (∑ i ∈ range r, ∑ j ∈ range r,
        (if i+j < r then c (r-1-(i+j)) else 0) * x^i * y^j) = D c x y r := by
  unfold D
  apply sum_congr rfl
  intro i hi
  have hr : i < r := mem_range.mp hi
  rw [← row_sum c y r i hr, mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

lemma E_reflect (c : ℕ → S) (x : S) (r : ℕ) :
    E c x r = ∑ k ∈ range r, (r-k : ℕ) * c k * x^(r-1-k) := by
  unfold E
  rw [← sum_range_reflect (fun k => (r-k : ℕ) * c k * x^(r-1-k)) r]
  apply sum_congr rfl
  intro j hj
  have hj' : j < r := mem_range.mp hj
  rw [show r-(r-1-j) = j+1 by omega, show r-1-(r-1-j) = j by omega]

open OMA.S_mo_239965

lemma fin_sum_eq {T : Type} [CommRing T] {n : ℕ} (f : Fin n → T) :
    finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]

lemma map_nat {R : Type} [CommRing R] (A : CommRAlg R) (n : ℕ) :
    A.algebraMap (n : R) = (n : A.carrier) := by
  induction n with
  | zero => simpa using A.map_zero
  | succ n ih =>
    simpa only [Nat.cast_succ, map_one] using
      (A.map_add (n : R) 1).trans (by rw [ih, A.map_one])

def coeff {R : Type} [CommRing R] (A : CommRAlg R) {r : ℕ}
    (c : Fin (r+1) → R) (k : ℕ) : A.carrier :=
  A.algebraMap (c ⟨k % (r+1), Nat.mod_lt _ (by omega)⟩)

lemma coeff_lt {R : Type} [CommRing R] (A : CommRAlg R) {r : ℕ}
    (c : Fin (r+1) → R) (k : ℕ) (hk : k < r+1) :
    coeff A c k = A.algebraMap (c ⟨k, hk⟩) := by
  simp only [coeff, Nat.mod_eq_of_lt hk]

lemma eval_eq {R : Type} [CommRing R] (A : CommRAlg R) {r : ℕ}
    (c : Fin (r+1) → R) (x : A.carrier) :
    evalChernPoly c A x = Q (coeff A c) x r := by
  unfold evalChernPoly Q
  rw [fin_sum_eq]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_lt (hk := by omega)]

lemma quot_eq {R : Type} [CommRing R] (A : CommRAlg R) {r : ℕ}
    (c : Fin (r+1) → R) (x : A.carrier) (m : Fin r) :
    quotChernClass c A x m = Q (coeff A c) x m.val := by
  unfold quotChernClass Q
  rw [fin_sum_eq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_lt (hk := by omega)]

lemma diag_eq {R : Type} [CommRing R] (A : CommRAlg R) {r : ℕ}
    (c : Fin (r+1) → R) (x y : A.carrier) :
    relDiagClass c A x y = D (coeff A c) x y r := by
  rw [← D_rows]
  unfold relDiagClass
  simp only [fin_sum_eq]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  unfold relDiagCoeff
  by_cases h : i.val + j.val < r
  · rw [dif_pos (by omega), if_pos h, coeff_lt (hk := by omega)]
  · rw [dif_neg (by omega), if_neg h]
    have hz : A.algebraMap 0 = 0 := A.map_zero
    rw [hz, zero_mul, zero_mul]

lemma deriv_eq {R : Type} [CommRing R] (A : CommRAlg R) {r : ℕ}
    (c : Fin (r+1) → R) (x : A.carrier) :
    chernPolyDeriv c A x = E (coeff A c) x r := by
  rw [E_reflect]
  unfold chernPolyDeriv
  rw [fin_sum_eq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_lt (hk := by omega), A.map_mul, map_nat]

theorem poly : OMA.R_mo_239965_R1.H3 := by
  intro R inst r c A x y
  rw [diag_eq, eval_eq, eval_eq, deriv_eq]
  refine ⟨?_, D_telescope _ _ _ _, ?_⟩
  · unfold D
    simp only [fin_sum_eq, quot_eq]
    rw [← Fin.sum_univ_eq_sum_range]
  · rw [diag_eq, D_diag]

end PolyAux

theorem OMA.solution : OMA.R_mo_239965_R1.H3 := PolyAux.poly
