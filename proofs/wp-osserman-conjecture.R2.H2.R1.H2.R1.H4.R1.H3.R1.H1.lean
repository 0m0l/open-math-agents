import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- A four-dimensional Clifford curvature tensor with constant simple transverse spectrum has a
-- smooth orthonormal frame in which the lowered curvature is a constant tensor.
-- OsG derives the Cartan structure equations of that frame and the second Bianchi identity.
-- OsH1 contains the finite algebra: the connection on the quaternionic summand is given by one
-- vector field b, and the structure equation becomes the required curvature equation.
-- OsP contains the pointwise normal form and the smooth frame from the Jacobi eigenvectors.

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1_H1

namespace OsH1
open Matrix
open scoped BigOperators

abbrev V := Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def Q : Fin 3 → Mat := ![!![0,-1,0,0;1,0,0,0;0,0,0,-1;0,0,1,0],
  !![0,0,-1,0;0,0,0,1;1,0,0,0;0,-1,0,0], !![0,0,0,-1;0,0,-1,0;0,1,0,0;1,0,0,0]]

def T (k : Fin 3 → ℝ) (i j r l : Fin 4) : ℝ :=
  ∑ s, k s * (Q s i l * Q s j r - Q s j l * Q s i r - 2 * (Q s i j * Q s r l))

def Tm (k : Fin 3 → ℝ) (i j : Fin 4) : Mat := Matrix.of fun l r => T k i j r l

/-- Component on the s-th structure. -/
noncomputable def ph (s : Fin 3) (M : Mat) : ℝ := -(1/4) * ∑ i, ∑ j, Q s i j * M j i

def g (k : Fin 3 → ℝ) (s : Fin 3) : ℝ := k (s+1) - k (s+1+1)

def D (k : Fin 3 → ℝ) (A : Fin 4 → Mat) (u i j : Fin 4) : Mat :=
  A u * Tm k i j - Tm k i j * A u - ∑ m, A u m i • Tm k m j - ∑ m, A u m j • Tm k i m

def sk (a : Fin 6 → ℝ) : Mat := !![0,a 0,a 1,a 2;-a 0,0,a 3,a 4;-a 1,-a 3,0,a 5;-a 2,-a 4,-a 5,0]

def nx (i : Fin 3) : Fin 3 := i + 1
def gp (μ : Fin 3 → ℝ) (i : Fin 3) : ℝ := μ (nx i) - μ (nx (nx i))
def ce (μ : Fin 3 → ℝ) (J : Fin 3 → Mat) (b : V) (S : Mat) (i : Fin 3) : Prop :=
  let j := nx i
  let k := nx j
  (gp μ i)⁻¹ • (J i * S + S.transpose * J i) +
    (4 * (gp μ j)⁻¹ * (gp μ k)⁻¹) •
      (vecMulVec (J k *ᵥ b) (J j *ᵥ b) - vecMulVec (J j *ᵥ b) (J k *ᵥ b)) =
    μ i • J i

noncomputable def mu (k : Fin 3 → ℝ) : Fin 3 → ℝ := fun s => (k 0 + k 1 + k 2) / 2 - 3 * k s

noncomputable def AA (b : V) (r : Fin 3 → ℝ) (n : Fin 4 → Fin 3 → ℝ) (j : Fin 4) : Mat :=
  sk ![-(r 0 * (Q 0 *ᵥ b) j) - n j 0, -(r 1 * (Q 1 *ᵥ b) j) - n j 1, -(r 2 * (Q 2 *ᵥ b) j) - n j 2,
    -(r 2 * (Q 2 *ᵥ b) j) + n j 2, r 1 * (Q 1 *ᵥ b) j - n j 1, -(r 0 * (Q 0 *ᵥ b) j) + n j 0]

lemma skew_eq {M : Mat} (h : M.transpose = -M) :
    M = sk ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3] := by
  have e : ∀ i j, M j i = - M i j := fun i j => by simpa using congrFun (congrFun h i) j
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sk] <;>
    first | (linarith [e 0 0, e 1 1, e 2 2, e 3 3]) | exact e _ _

lemma dec {M : Mat} (h : M.transpose = -M) : ∃ n : Fin 3 → ℝ,
    M = sk ![-ph 0 M - n 0, -ph 1 M - n 1, -ph 2 M - n 2, -ph 2 M + n 2, ph 1 M - n 1, -ph 0 M + n 0] := by
  have e : ∀ i j, M j i = - M i j := fun i j => by simpa using congrFun (congrFun h i) j
  refine ⟨![(M 2 3 - M 0 1)/2, -(M 0 2 + M 1 3)/2, (M 1 2 - M 0 3)/2], ?_⟩
  have e00 := e 0 0
  have e11 := e 1 1
  have e22 := e 2 2
  have e33 := e 3 3
  have e01 := e 0 1
  have e02 := e 0 2
  have e03 := e 0 3
  have e12 := e 1 2
  have e13 := e 1 3
  have e23 := e 2 3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sk, ph, Q, Fin.sum_univ_four] <;> linarith

noncomputable def bv (k : Fin 3 → ℝ) (A : Fin 4 → Mat) : V := -(g k 0) • (Q 0 *ᵥ fun j => ph 0 (A j))


end OsH1

namespace OsH1
open Matrix
open scoped BigOperators

lemma tm00 (k : Fin 3 → ℝ) : Tm k 0 0 = sk ![0, 0, 0, 0, 0, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm01 (k : Fin 3 → ℝ) : Tm k 0 1 = sk ![3*k 0, 0, 0, 0, 0, 2*k 0 - k 1 - k 2] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm02 (k : Fin 3 → ℝ) : Tm k 0 2 = sk ![0, 3*k 1, 0, 0, k 0 - 2*k 1 + k 2, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm03 (k : Fin 3 → ℝ) : Tm k 0 3 = sk ![0, 0, 3*k 2, -k 0 - k 1 + 2*k 2, 0, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm10 (k : Fin 3 → ℝ) : Tm k 1 0 = sk ![-3*k 0, 0, 0, 0, 0, -2*k 0 + k 1 + k 2] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm11 (k : Fin 3 → ℝ) : Tm k 1 1 = sk ![0, 0, 0, 0, 0, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm12 (k : Fin 3 → ℝ) : Tm k 1 2 = sk ![0, 0, -k 0 - k 1 + 2*k 2, 3*k 2, 0, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm13 (k : Fin 3 → ℝ) : Tm k 1 3 = sk ![0, k 0 - 2*k 1 + k 2, 0, 0, 3*k 1, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm20 (k : Fin 3 → ℝ) : Tm k 2 0 = sk ![0, -3*k 1, 0, 0, -k 0 + 2*k 1 - k 2, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm21 (k : Fin 3 → ℝ) : Tm k 2 1 = sk ![0, 0, k 0 + k 1 - 2*k 2, -3*k 2, 0, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm22 (k : Fin 3 → ℝ) : Tm k 2 2 = sk ![0, 0, 0, 0, 0, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm23 (k : Fin 3 → ℝ) : Tm k 2 3 = sk ![2*k 0 - k 1 - k 2, 0, 0, 0, 0, 3*k 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm30 (k : Fin 3 → ℝ) : Tm k 3 0 = sk ![0, 0, -3*k 2, k 0 + k 1 - 2*k 2, 0, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm31 (k : Fin 3 → ℝ) : Tm k 3 1 = sk ![0, -k 0 + 2*k 1 - k 2, 0, 0, -3*k 1, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm32 (k : Fin 3 → ℝ) : Tm k 3 2 = sk ![-2*k 0 + k 1 + k 2, 0, 0, 0, 0, -3*k 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring
lemma tm33 (k : Fin 3 → ℝ) : Tm k 3 3 = sk ![0, 0, 0, 0, 0, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> simp [Tm, T, Q, sk, Fin.sum_univ_three] <;> try ring

set_option maxHeartbeats 4000000 in
lemma alg1 (k : Fin 3 → ℝ) (A : Fin 4 → Mat) (hA : ∀ j, (A j).transpose = -A j)
    (hD : ∀ u i j, D k A u i j + D k A i j u + D k A j u i = 0) (s : Fin 3) (j : Fin 4) :
    ph s (A j) * g k s = (Q s *ᵥ bv k A) j := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → Fin 6 → ℝ, A = fun j => sk (a j) :=
    ⟨_, funext fun j => skew_eq (hA j)⟩
  subst ha
  have E := fun u i j l r => congrFun (congrFun (hD u i j) l) r
  clear hD hA
  have e1 := E 0 1 2 0 3
  have e2 := E 0 1 3 0 3
  have e3 := E 0 2 3 0 3
  have e4 := E 1 2 3 0 3
  have e5 := E 0 1 3 1 3
  have e6 := E 0 1 2 1 3
  have e7 := E 1 2 3 0 2
  have e8 := E 0 2 3 0 2
  clear E
  simp only [D, Fin.sum_univ_four, tm00, tm01, tm02, tm03, tm10, tm11, tm12, tm13, tm20, tm21, tm22, tm23, tm30,
    tm31, tm32, tm33] at e1 e2 e3 e4 e5 e6 e7 e8
  simp [sk, Matrix.mul_apply, Fin.sum_univ_four] at e1 e2 e3 e4 e5 e6 e7 e8
  fin_cases s <;> fin_cases j <;>
    simp [ph, bv, g, Q, sk, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ring1
  · ring1
  · ring1
  · ring1
  · first | linear_combination (1/6) * e3 | linear_combination (-1/6) * e3
  · first | linear_combination (1/6) * e4 | linear_combination (-1/6) * e4
  · first | linear_combination (1/6) * e1 | linear_combination (-1/6) * e1
  · first | linear_combination (1/6) * e2 | linear_combination (-1/6) * e2
  · first | linear_combination (1/6) * e8 | linear_combination (-1/6) * e8
  · first | linear_combination (1/6) * e7 | linear_combination (-1/6) * e7
  · first | linear_combination (1/6) * e6 | linear_combination (-1/6) * e6
  · first | linear_combination (1/6) * e5 | linear_combination (-1/6) * e5

end OsH1

namespace OsH1
open Matrix
open scoped BigOperators

set_option maxHeartbeats 4000000 in
lemma fin0 (μ : Fin 3 → ℝ) (b b' : V) (d : Fin 4 → V) (r : Fin 3 → ℝ) (n : Fin 4 → Fin 3 → ℝ)
    (S : Mat) (hb : ∀ i, b' i = -3 * b i) (hS : ∀ m i, S m i = -3 * (d i m + (AA b r n i *ᵥ b) m))
    (hr : r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = 0) (i j : Fin 4)
    (F : -(μ 0 * Q 0 i j) = (∑ m, (AA b r n j m i - AA b r n i m j) * (r 0 * (Q 0 *ᵥ b) m)) +
      r 0 * (Q 0 *ᵥ d i) j - r 0 * (Q 0 *ᵥ d j) i + ph 0 (AA b r n i * AA b r n j - AA b r n j * AA b r n i)) :
    ((-(1/3) * r 0) • (Q 0 * S + S.transpose * Q 0) +
    (4 * (-(1/3) * r 1) * (-(1/3) * r 2)) •
      (vecMulVec (Q 2 *ᵥ b') (Q 1 *ᵥ b') - vecMulVec (Q 1 *ᵥ b') (Q 2 *ᵥ b'))) i j =
    (μ 0 • Q 0) i j := by
  have hz : (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) * ((Q 2 *ᵥ b) i * (Q 1 *ᵥ b) j - (Q 1 *ᵥ b) i * (Q 2 *ᵥ b) j) = 0 := by
    rw [hr, zero_mul]
  clear hr
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hS, hb, smul_eq_mul, ph] at F hz ⊢
  clear hS hb
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  interval_cases i <;> interval_cases j
  all_goals
    simp only [AA, sk, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val, Fin.isValue,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at F hz ⊢
  all_goals linear_combination F + 2 * hz

end OsH1

namespace OsH1
open Matrix
open scoped BigOperators

set_option maxHeartbeats 4000000 in
lemma fin1 (μ : Fin 3 → ℝ) (b b' : V) (d : Fin 4 → V) (r : Fin 3 → ℝ) (n : Fin 4 → Fin 3 → ℝ)
    (S : Mat) (hb : ∀ i, b' i = -3 * b i) (hS : ∀ m i, S m i = -3 * (d i m + (AA b r n i *ᵥ b) m))
    (hr : r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = 0) (i j : Fin 4)
    (F : -(μ 1 * Q 1 i j) = (∑ m, (AA b r n j m i - AA b r n i m j) * (r 1 * (Q 1 *ᵥ b) m)) +
      r 1 * (Q 1 *ᵥ d i) j - r 1 * (Q 1 *ᵥ d j) i + ph 1 (AA b r n i * AA b r n j - AA b r n j * AA b r n i)) :
    ((-(1/3) * r 1) • (Q 1 * S + S.transpose * Q 1) +
    (4 * (-(1/3) * r 2) * (-(1/3) * r 0)) •
      (vecMulVec (Q 0 *ᵥ b') (Q 2 *ᵥ b') - vecMulVec (Q 2 *ᵥ b') (Q 0 *ᵥ b'))) i j =
    (μ 1 • Q 1) i j := by
  have hz : (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) * ((Q 0 *ᵥ b) i * (Q 2 *ᵥ b) j - (Q 2 *ᵥ b) i * (Q 0 *ᵥ b) j) = 0 := by
    rw [hr, zero_mul]
  clear hr
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hS, hb, smul_eq_mul, ph] at F hz ⊢
  clear hS hb
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  interval_cases i <;> interval_cases j
  all_goals
    simp only [AA, sk, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val, Fin.isValue,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at F hz ⊢
  all_goals linear_combination F + 2 * hz

end OsH1

namespace OsH1
open Matrix
open scoped BigOperators

set_option maxHeartbeats 4000000 in
lemma fin2 (μ : Fin 3 → ℝ) (b b' : V) (d : Fin 4 → V) (r : Fin 3 → ℝ) (n : Fin 4 → Fin 3 → ℝ)
    (S : Mat) (hb : ∀ i, b' i = -3 * b i) (hS : ∀ m i, S m i = -3 * (d i m + (AA b r n i *ᵥ b) m))
    (hr : r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = 0) (i j : Fin 4)
    (F : -(μ 2 * Q 2 i j) = (∑ m, (AA b r n j m i - AA b r n i m j) * (r 2 * (Q 2 *ᵥ b) m)) +
      r 2 * (Q 2 *ᵥ d i) j - r 2 * (Q 2 *ᵥ d j) i + ph 2 (AA b r n i * AA b r n j - AA b r n j * AA b r n i)) :
    ((-(1/3) * r 2) • (Q 2 * S + S.transpose * Q 2) +
    (4 * (-(1/3) * r 0) * (-(1/3) * r 1)) •
      (vecMulVec (Q 1 *ᵥ b') (Q 0 *ᵥ b') - vecMulVec (Q 0 *ᵥ b') (Q 1 *ᵥ b'))) i j =
    (μ 2 • Q 2) i j := by
  have hz : (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) * ((Q 1 *ᵥ b) i * (Q 0 *ᵥ b) j - (Q 0 *ᵥ b) i * (Q 1 *ᵥ b) j) = 0 := by
    rw [hr, zero_mul]
  clear hr
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hS, hb, smul_eq_mul, ph] at F hz ⊢
  clear hS hb
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  interval_cases i <;> interval_cases j
  all_goals
    simp only [AA, sk, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val, Fin.isValue,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at F hz ⊢
  all_goals linear_combination F + 2 * hz

end OsH1

namespace OsH1
open Matrix
open scoped BigOperators

lemma s3 (f : Fin 4 → Fin 4 → ℝ) (m i : Fin 4) : (-3 • Matrix.of f : Mat) m i = -3 * f m i := by
  rw [Matrix.smul_apply, Matrix.of_apply, zsmul_eq_mul]; push_cast; ring

lemma s3v (b : V) (i : Fin 4) : (-3 • b) i = -3 * b i := by
  rw [Pi.smul_apply, zsmul_eq_mul]; push_cast; ring

lemma alg2 (k : Fin 3 → ℝ) (A : Fin 4 → Mat) (hA : ∀ j, (A j).transpose = -A j)
    (b : V) (d : Fin 4 → V) (r : Fin 3 → ℝ)
    (hr : r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = 0)
    (hg : ∀ s, (gp (mu k) s)⁻¹ = -(1/3) * r s)
    (ha : ∀ s j, ph s (A j) = r s * (Q s *ᵥ b) j)
    (hF : ∀ i j s, -(mu k s * Q s i j) = (∑ m, (A j m i - A i m j) * (r s * (Q s *ᵥ b) m)) +
      r s * (Q s *ᵥ d i) j - r s * (Q s *ᵥ d j) i + ph s (A i * A j - A j * A i)) (s : Fin 3) :
    ce (mu k) Q (-3 • b) (-3 • Matrix.of fun m i => d i m + (A i *ᵥ b) m) s := by
  choose n hn using fun j => dec (hA j)
  simp only [ha] at hn
  clear ha hA
  have hF := fun i j => hF i j s
  unfold ce
  simp only [hg]
  ext i j
  have F := hF i j
  clear hF hg
  generalize mu k = μ at *
  simp only [hn] at F ⊢
  clear hn
  fin_cases s
  · exact fin0 μ b (-3 • b) d r n (-3 • Matrix.of fun m i => d i m + (AA b r n i *ᵥ b) m)
      (s3v b) (s3 _) hr i j F
  · exact fin1 μ b (-3 • b) d r n (-3 • Matrix.of fun m i => d i m + (AA b r n i *ᵥ b) m)
      (s3v b) (s3 _) hr i j F
  · exact fin2 μ b (-3 • b) d r n (-3 • Matrix.of fun m i => d i m + (AA b r n i *ᵥ b) m)
      (s3v b) (s3 _) hr i j F

end OsH1

namespace OsG
open Matrix OMA.S_wp_osserman_conjecture OMA.R_wp_osserman_conjecture_R2_H2_R1
open scoped BigOperators ContDiff

abbrev V := Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- Entrywise derivative along v. -/
noncomputable def dm (v : Model 4) (F : Model 4 → Mat) (x : Model 4) : Mat :=
  Matrix.of fun i j => fderiv ℝ (fun y => F y i j) x v

def Dif (F : Model 4 → Mat) (x : Model 4) : Prop :=
  ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x

lemma dm_mul {F G : Model 4 → Mat} {x : Model 4} (hF : Dif F x) (hG : Dif G x) (v : Model 4) :
    dm v (fun y => F y * G y) x = dm v F x * G x + F x * dm v G x := by
  ext i j
  simp only [dm, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  have h' : fderiv ℝ (fun y => ∑ m, F y i m * G y m j) x = _ :=
    (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun m _ => (hF i m).hasFDerivAt.mul (hG m j).hasFDerivAt)).fderiv
  rw [h', _root_.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

lemma dif_mul {F G : Model 4 → Mat} {x : Model 4} (hF : Dif F x) (hG : Dif G x) :
    Dif (fun y => F y * G y) x := by
  intro i j
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun m _ => (hF i m).fun_mul (hG m j)

lemma dm_add {F G : Model 4 → Mat} {x : Model 4} (hF : Dif F x) (hG : Dif G x) (v : Model 4) :
    dm v (fun y => F y + G y) x = dm v F x + dm v G x := by
  ext i j
  have h' : fderiv ℝ (fun y => F y i j + G y i j) x = _ :=
    ((hF i j).hasFDerivAt.add (hG i j).hasFDerivAt).fderiv
  simp [dm, h']

lemma dm_sub {F G : Model 4 → Mat} {x : Model 4} (hF : Dif F x) (hG : Dif G x) (v : Model 4) :
    dm v (fun y => F y - G y) x = dm v F x - dm v G x := by
  ext i j
  have h' : fderiv ℝ (fun y => F y i j - G y i j) x = _ :=
    ((hF i j).hasFDerivAt.sub (hG i j).hasFDerivAt).fderiv
  simp [dm, h']

lemma dm_congr {U : Set (Model 4)} (hU : IsOpen U) {F G : Model 4 → Mat}
    (h : ∀ y ∈ U, F y = G y) {x : Model 4} (hx : x ∈ U) (v : Model 4) : dm v F x = dm v G x := by
  ext i j
  simp only [dm, Matrix.of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
    (fun y hy => by rw [h y hy]))]

lemma dm_const (C : Mat) (x v : Model 4) : dm v (fun _ => C) x = 0 := by
  ext i j; simp [dm]

lemma dm_transpose (F : Model 4 → Mat) (x v : Model 4) :
    dm v (fun y => (F y).transpose) x = (dm v F x).transpose := by
  ext i j; simp [dm]

def Sm (F : Model 4 → Mat) (U : Set (Model 4)) : Prop :=
  ∀ i j, ContDiffOn ℝ ∞ (fun y => F y i j) U

lemma Sm.dif {F : Model 4 → Mat} {U : Set (Model 4)} (h : Sm F U) (hU : IsOpen U) {x : Model 4}
    (hx : x ∈ U) : Dif F x := fun i j => cd_diff hU (h i j) hx

lemma Sm.dm {F : Model 4 → Mat} {U : Set (Model 4)} (h : Sm F U) (hU : IsOpen U) (v : Model 4) :
    Sm (dm v F) U := fun i j =>
  ((h i j).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const

lemma Sm.mul {F G : Model 4 → Mat} {U : Set (Model 4)} (h : Sm F U) (h' : Sm G U) :
    Sm (fun y => F y * G y) U := fun i j => by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun m _ => (h i m).mul (h' m j)

lemma Sm.add {F G : Model 4 → Mat} {U : Set (Model 4)} (h : Sm F U) (h' : Sm G U) :
    Sm (fun y => F y + G y) U := fun i j => (h i j).add (h' i j)

lemma Sm.sub {F G : Model 4 → Mat} {U : Set (Model 4)} (h : Sm F U) (h' : Sm G U) :
    Sm (fun y => F y - G y) U := fun i j => (h i j).sub (h' i j)

lemma dm_comm {F : Model 4 → Mat} {U : Set (Model 4)} (h : Sm F U) (hU : IsOpen U) {x : Model 4}
    (hx : x ∈ U) (v w : Model 4) : dm v (dm w F) x = dm w (dm v F) x := by
  ext i j
  have hc := (h i j).contDiffAt (hU.mem_nhds hx)
  have hs : IsSymmSndFDerivAt ℝ (fun y => F y i j) x := hc.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun y => F y i j)) x :=
    (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ a b : Model 4, OsG.dm a (OsG.dm b F) x i j =
      fderiv ℝ (fderiv ℝ (fun y => F y i j)) x a b := by
    intro a b
    simp only [OsG.dm, Matrix.of_apply]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _

section Chart
variable {G : Model 4 → Mat} {U : Set (Model 4)}

/-- Christoffel matrix along v. -/
noncomputable def Gam (G : Model 4 → Mat) (v : Model 4) (x : Model 4) : Mat :=
  Matrix.of fun a b => ∑ p, v p * christoffel G x a p b

noncomputable def Fv (G : Model 4 → Mat) (v w : Model 4) (x : Model 4) : Mat :=
  Matrix.of fun a c => ∑ p, ∑ q, v p * w q * curvature G x a p q c

lemma dir (f : Model 4 → ℝ) (x v : Model 4) :
    fderiv ℝ f x v = ∑ p, v p * coordinateDerivative p f x := by
  have hv : v = ∑ p, v p • EuclideanSpace.single p (1:ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [coordinateDerivative]

variable (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j))
include h

lemma gam_smooth (v : Model 4) : Sm (Gam G v) U := fun a b => by
  simp only [Gam, Matrix.of_apply]
  exact ContDiffOn.sum fun p _ => contDiffOn_const.mul (loc_chr_smooth h a p b)

/-- Metric compatibility. -/
lemma compat {x : Model 4} (hx : x ∈ U) (v : Model 4) :
    dm v G x = (Gam G v x).transpose * G x + G x * Gam G v x := by
  ext j k
  simp only [dm, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Gam]
  rw [dir]
  simp only [loc_compat h hx, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun _ _ => by
      rw [h.2.2.1 x j a]; ring

lemma curvF {x : Model 4} (hx : x ∈ U) (v w : Model 4) :
    Fv G v w x = dm v (Gam G w) x - dm w (Gam G v) x + (Gam G v x * Gam G w x -
      Gam G w x * Gam G v x) := by
  have dC : ∀ a b c, DifferentiableAt ℝ (fun y => christoffel G y a b c) x :=
    fun a b c => cd_diff h.1 (loc_chr_smooth h a b c) hx
  have e : ∀ (v w : Model 4) a c, dm v (Gam G w) x a c =
      ∑ p, ∑ q, v p * w q * coordinateDerivative p (fun y => christoffel G y a q c) x := by
    intro v w a c
    simp only [dm, Matrix.of_apply, Gam]
    rw [dir]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h' : fderiv ℝ (fun y => ∑ q, w q * christoffel G y a q c) x = _ :=
      (HasFDerivAt.fun_sum (u := Finset.univ)
        (fun q _ => (dC a q c).hasFDerivAt.const_mul (w q))).fderiv
    simp only [coordinateDerivative]
    rw [h', _root_.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by simp; ring
  have m : ∀ (v w : Model 4) a c, (Gam G v x * Gam G w x) a c =
      ∑ p, ∑ q, v p * w q * ∑ b, christoffel G x a p b * christoffel G x b q c := by
    intro v w a c
    simp only [Matrix.mul_apply, Gam, Matrix.of_apply]
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  ext a c
  simp only [Matrix.sub_apply, Matrix.add_apply]
  rw [e v w, m v w, e w v, m w v, Finset.sum_comm (f := fun p q => w p * v q *
    coordinateDerivative p (fun y => christoffel G y a q c) x), Finset.sum_comm (f := fun p q =>
    w p * v q * ∑ b, christoffel G x a p b * christoffel G x b q c)]
  simp only [Fv, Matrix.of_apply, curvature, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_sub_distrib]
  ring

lemma tor {x : Model 4} (hx : x ∈ U) (v w : Model 4) :
    Gam G v x *ᵥ (w : Fin 4 → ℝ) = Gam G w x *ᵥ (v : Fin 4 → ℝ) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Gam, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [loc_chr_symm h hx a q p]; ring

end Chart

end OsG

namespace OsG
open Matrix OMA.S_wp_osserman_conjecture OMA.R_wp_osserman_conjecture_R2_H2_R1
open scoped BigOperators ContDiff

/-- Curvature two-form in a constant frame. -/
noncomputable def Xi (k : Fin 3 → ℝ) (a b : V) : Mat := ∑ i, ∑ j, (a i * b j) • OsH1.Tm k i j

/-- Cartan structure equations on W for the coframe H and the connection B. -/
structure Cartan (W : Set (Model 4)) (k : Fin 3 → ℝ) (E H : Model 4 → Mat)
    (B : Model 4 → Model 4 → Mat) : Prop where
  op : IsOpen W
  sE : Sm E W
  sH : Sm H W
  sB : ∀ v, Sm (B v) W
  inv : ∀ x ∈ W, H x * E x = 1
  lin : ∀ x, ∀ c : V, B (WithLp.toLp 2 c) x = ∑ i, c i • B (EuclideanSpace.single i 1) x
  skew : ∀ x ∈ W, ∀ v, (B v x).transpose = -B v x
  tors : ∀ x ∈ W, ∀ v w : Model 4, (dm v H x + B v x * H x) *ᵥ (w : V) = (dm w H x + B w x * H x) *ᵥ (v : V)
  curv : ∀ x ∈ W, ∀ v w : Model 4, dm v (B w) x - dm w (B v) x + (B v x * B w x - B w x * B v x) =
    Xi k (H x *ᵥ (v : V)) (H x *ᵥ (w : V))

variable {G : Model 4 → Mat} {U : Set (Model 4)}

lemma Sm.mono {F : Model 4 → Mat} {U W : Set (Model 4)} (h : Sm F U) (hW : W ⊆ U) : Sm F W :=
  fun i j => (h i j).mono hW

lemma Sm.tr {F : Model 4 → Mat} {U : Set (Model 4)} (h : Sm F U) :
    Sm (fun y => (F y).transpose) U := fun i j => h j i

lemma fv_bil (v w : Model 4) (a b : V) (E : Mat) {x : Model 4}
    (hv : (v : V) = fun p => ∑ i, a i * E p i) (hw : (w : V) = fun p => ∑ i, b i * E p i) :
    Fv G v w x = ∑ i, ∑ j, (a i * b j) • Fv G (WithLp.toLp 2 fun p => E p i)
      (WithLp.toLp 2 fun p => E p j) x := by
  ext l r
  simp only [Fv, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hv, hw]
  simp only [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  have e : ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, ∑ p, ∑ q, ∑ i, ∑ j, f p q i j =
      ∑ i, ∑ j, ∑ p, ∑ q, f p q i j := by
    intro f
    calc _ = ∑ p, ∑ i, ∑ q, ∑ j, f p q i j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ p, ∑ q, ∑ j, f p q i j := Finset.sum_comm
      _ = ∑ i, ∑ p, ∑ j, ∑ q, f p q i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [e]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
    fun p _ => Finset.sum_congr rfl fun q _ => by ring

lemma frame_entry (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j))
    (E : Mat) (i j r l : Fin 4) (x : Model 4) :
    (∑ p, ∑ q, ∑ s, ∑ b, E p i * E q j * E s r * E b l * ∑ d, G x d b * curvature G x d p q s) =
      (E.transpose * G x * Fv G (WithLp.toLp 2 fun p => E p i) (WithLp.toLp 2 fun p => E p j) x * E) l r := by
  simp only [Matrix.mul_apply, Fv, Matrix.of_apply, Matrix.transpose_apply]
  have e : ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, ∑ p, ∑ q, ∑ s, ∑ d, f p q s d =
      ∑ s, ∑ d, ∑ p, ∑ q, f p q s d := by
    intro f
    calc _ = ∑ p, ∑ i, ∑ q, ∑ j, f p q i j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ p, ∑ q, ∑ j, f p q i j := Finset.sum_comm
      _ = ∑ i, ∑ p, ∑ j, ∑ q, f p q i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have e2 : ∀ p q s, ∑ b, E p i * E q j * E s r * E b l * ∑ d, G x d b * curvature G x d p q s =
      ∑ d, (∑ b, E b l * G x b d) * (E p i * E q j * curvature G x d p q s) * E s r := by
    intro p q s
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by
      rw [h.2.2.1 x d b]; ring
  simp only [e2]
  rw [e]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]

lemma cartan_of_frame (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j))
    {W : Set (Model 4)} (hW : IsOpen W) (hWU : W ⊆ U) (k : Fin 3 → ℝ) (E : Model 4 → Mat)
    (sE : Sm E W) (hE : ∀ x ∈ W, (E x).transpose * G x * E x = 1)
    (hT : ∀ x ∈ W, ∀ i j k' l, (∑ p, ∑ q, ∑ r, ∑ b, E x p i * E x q j * E x r k' * E x b l *
      ∑ d, G x d b * curvature G x d p q r) = OsH1.T k i j k' l) :
    Cartan W k E (fun x => (E x).transpose * G x)
      (fun v x => (E x).transpose * G x * (dm v E x + Gam G v x * E x)) := by
  have sG : Sm G W := fun i j => (h.2.1 i j).mono hWU
  have sH : Sm (fun x => (E x).transpose * G x) W := sE.tr.mul sG
  have sGa : ∀ v, Sm (Gam G v) W := fun v => (gam_smooth h v).mono hWU
  have sN : ∀ v, Sm (fun x => dm v E x + Gam G v x * E x) W := fun v =>
    (sE.dm hW v).add ((sGa v).mul sE)
  have hE' : ∀ x ∈ W, E x * ((E x).transpose * G x) = 1 := fun x hx => mul_eq_one_comm.1 (hE x hx)
  have Gt : ∀ x, (G x).transpose = G x := fun x => by ext i j; exact h.2.2.1 x j i
  -- derivative of the coframe
  have dH : ∀ x ∈ W, ∀ v, dm v (fun x => (E x).transpose * G x) x =
      -((E x).transpose * G x * dm v E x * ((E x).transpose * G x)) := by
    intro x hx v
    have e := dm_congr hW hE hx v
    rw [dm_const, dm_mul (sH.dif hW hx) (sE.dif hW hx)] at e
    have e2 := congrArg (· * ((E x).transpose * G x)) e
    simp only [add_mul, zero_mul] at e2
    rw [Matrix.mul_assoc _ (E x), hE' x hx, Matrix.mul_one] at e2
    exact eq_neg_of_add_eq_zero_left e2
  refine ⟨hW, sE, sH, fun v => sH.mul (sN v), hE, ?_, ?_, ?_, ?_⟩
  · intro x c
    have e1 : dm (WithLp.toLp 2 c) E x = ∑ i, c i • dm (EuclideanSpace.single i 1) E x := by
      ext a b
      simp only [dm, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [dir]; rfl
    have e2 : Gam G (WithLp.toLp 2 c) x = ∑ i, c i • Gam G (EuclideanSpace.single i 1) x := by
      ext a b
      simp [Gam, Matrix.sum_apply, Pi.single_apply]
    simp only [e1, e2, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, ← smul_add, Matrix.mul_smul]
  · intro x hx v
    have e := dm_congr hW hE hx v
    rw [dm_const, dm_mul (sH.dif hW hx) (sE.dif hW hx), dm_mul (sE.tr.dif hW hx) (sG.dif hW hx),
      compat h (hWU hx), dm_transpose] at e
    simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose, Gt]
    rw [eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ e
    noncomm_ring
  · intro x hx v w
    have key : ∀ v, dm v (fun x => (E x).transpose * G x) x + (E x).transpose * G x *
        (dm v E x + Gam G v x * E x) * ((E x).transpose * G x) =
        (E x).transpose * G x * Gam G v x := by
      intro v
      rw [dH x hx v]
      calc _ = (E x).transpose * G x * Gam G v x * (E x * ((E x).transpose * G x)) := by noncomm_ring
        _ = _ := by rw [hE' x hx, Matrix.mul_one]
    rw [key, key]
    have := congrArg (((E x).transpose * G x) *ᵥ ·) (tor h (hWU hx) v w)
    simpa only [Matrix.mulVec_mulVec] using this
  · intro x hx v w
    have hK : ∀ v w, dm v (fun x => (E x).transpose * G x * (dm w E x + Gam G w x * E x)) x =
        -((E x).transpose * G x * dm v E x * ((E x).transpose * G x)) * (dm w E x + Gam G w x * E x) +
        (E x).transpose * G x * (dm v (dm w E) x + (dm v (Gam G w) x * E x + Gam G w x * dm v E x)) := by
      intro v w
      rw [dm_mul (sH.dif hW hx) ((sN w).dif hW hx), dH x hx v,
        dm_add ((sE.dm hW w).dif hW hx) (((sGa w).mul sE).dif hW hx),
        dm_mul ((sGa w).dif hW hx) (sE.dif hW hx)]
    have hF := curvF h (hWU hx) v w
    have hX : (E x).transpose * G x * Fv G v w x * E x =
        Xi k (((E x).transpose * G x) *ᵥ (v : V)) (((E x).transpose * G x) *ᵥ (w : V)) := by
      have e1 : ∀ i j, OsH1.Tm k i j = (E x).transpose * G x *
          Fv G (WithLp.toLp 2 fun p => E x p i) (WithLp.toLp 2 fun p => E x p j) x * E x := by
        intro i j
        ext l r
        rw [OsH1.Tm, Matrix.of_apply, ← hT x hx]
        exact frame_entry h (E x) i j r l x
      have hv : ∀ v : Model 4, (v : V) = fun p => ∑ i, (((E x).transpose * G x) *ᵥ (v : V)) i * E x p i := by
        intro v
        have : (v : V) = E x *ᵥ (((E x).transpose * G x) *ᵥ (v : V)) := by
          rw [Matrix.mulVec_mulVec, hE' x hx, Matrix.one_mulVec]
        funext p
        conv_lhs => rw [this]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      generalize (E x).transpose * G x = H at *
      rw [fv_bil v w (H *ᵥ (v : V)) (H *ᵥ (w : V)) (E x) (hv v) (hv w)]
      simp only [Xi, e1, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← hX, hF, hK, hK, dm_comm sE hW hx w v]
    have i1 := hE' x hx
    generalize dm v (dm w E) x = Z
    generalize (E x).transpose * G x = H at *
    generalize dm v E x = P at *
    generalize dm w E x = Q at *
    generalize Gam G v x = A at *
    generalize Gam G w x = C at *
    generalize dm v (Gam G w) x = A' at *
    generalize dm w (Gam G v) x = C' at *
    generalize E x = E at *
    have t : ∀ N : Mat, E * (H * N) = N := fun N => by rw [← Matrix.mul_assoc, i1, Matrix.one_mul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc, t, Matrix.neg_mul]
    abel

end OsG

namespace OsG
open Matrix OMA.S_wp_osserman_conjecture OMA.R_wp_osserman_conjecture_R2_H2_R1
open scoped BigOperators ContDiff

variable {k : Fin 3 → ℝ}

lemma tm_anti (i j : Fin 4) : OsH1.Tm k i j = -OsH1.Tm k j i := by
  ext l r
  simp only [OsH1.Tm, OsH1.T, Matrix.of_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : OsH1.Q s i j = -OsH1.Q s j i := by
    fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [OsH1.Q]
  rw [this]; ring

lemma xi_anti (a b : V) : Xi k a b = -Xi k b a := by
  unfold Xi
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tm_anti j i, smul_neg, mul_comm]

lemma xi_addl (a a' b : V) : Xi k (a + a') b = Xi k a b + Xi k a' b := by
  simp only [Xi, ← Finset.sum_add_distrib, Pi.add_apply, add_mul, add_smul]

lemma xi_addr (a b b' : V) : Xi k a (b + b') = Xi k a b + Xi k a b' := by
  simp only [Xi, ← Finset.sum_add_distrib, Pi.add_apply, mul_add, add_smul]

lemma xi_single (i j : Fin 4) : Xi k (Pi.single i 1) (Pi.single j 1) = OsH1.Tm k i j := by
  simp [Xi, Pi.single_apply, ite_smul]

lemma xi_sl (a : V) (j : Fin 4) : Xi k a (Pi.single j 1) = ∑ m, a m • OsH1.Tm k m j := by
  simp [Xi, Pi.single_apply, ite_smul]

lemma xi_sr (a : V) (i : Fin 4) : Xi k (Pi.single i 1) a = ∑ m, a m • OsH1.Tm k i m := by
  simp [Xi, Pi.single_apply, ite_smul]

lemma dm_xi {H : Model 4 → Mat} {x : Model 4} (hH : Dif H x) (u v w : Model 4) :
    dm u (fun y => Xi k (H y *ᵥ (v : V)) (H y *ᵥ (w : V))) x =
      Xi k (dm u H x *ᵥ (v : V)) (H x *ᵥ (w : V)) + Xi k (H x *ᵥ (v : V)) (dm u H x *ᵥ (w : V)) := by
  have hd : ∀ (v : Model 4) i, HasFDerivAt (fun y => (H y *ᵥ (v : V)) i)
      (∑ p, (v p) • fderiv ℝ (fun y => H y i p) x) x := by
    intro v i
    simp only [Matrix.mulVec, dotProduct]
    exact HasFDerivAt.fun_sum fun p _ => (hH i p).hasFDerivAt.mul_const (v p)
  have hu : ∀ (v : Model 4) i, (∑ p, (v p) • fderiv ℝ (fun y => H y i p) x) u =
      (dm u H x *ᵥ (v : V)) i := by
    intro v i
    simp only [_root_.sum_apply, Matrix.mulVec, dotProduct, dm, Matrix.of_apply]
    exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]
  ext l r
  simp only [dm, Matrix.of_apply, Xi, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  have h' : fderiv ℝ (fun y => ∑ i, ∑ j, (H y *ᵥ (v : V)) i * (H y *ᵥ (w : V)) j *
      OsH1.Tm k i j l r) x = _ :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => HasFDerivAt.fun_sum (u := Finset.univ)
      fun j _ => ((hd v i).mul (hd w j)).mul_const (OsH1.Tm k i j l r)).fderiv
  rw [h']
  simp only [_root_.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e1 := hu v i
  have e2 := hu w j
  simp only [_root_.sum_apply] at e1 e2
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sum_apply, smul_eq_mul] at e1 e2 ⊢
  rw [e1, e2]
  simp only [dm]
  ring

variable {W : Set (Model 4)} {E H : Model 4 → Mat} {B : Model 4 → Model 4 → Mat}

/-- Frame vector with constant coordinates. -/
noncomputable def ev (E : Model 4 → Mat) (x : Model 4) (i : Fin 4) : Model 4 :=
  WithLp.toLp 2 fun p => E x p i

lemma H_ev (C : Cartan W k E H B) {x : Model 4} (hx : x ∈ W) (i : Fin 4) :
    H x *ᵥ (ev E x i : V) = Pi.single i 1 := by
  funext l
  have := congrFun (congrFun (C.inv x hx) l) i
  rw [Matrix.one_apply] at this
  rw [Pi.single_apply]
  exact this

lemma bianchi (C : Cartan W k E H B) {x : Model 4} (hx : x ∈ W) (u i j : Fin 4) :
    OsH1.D k (fun j => B (ev E x j) x) u i j + OsH1.D k (fun j => B (ev E x j) x) i j u +
      OsH1.D k (fun j => B (ev E x j) x) j u i = 0 := by
  have hc : ∀ u v w : Model 4, dm u (dm v (B w)) x - dm u (dm w (B v)) x +
      ((dm u (B v) x * B w x + B v x * dm u (B w) x) - (dm u (B w) x * B v x + B w x * dm u (B v) x)) =
      Xi k (dm u H x *ᵥ (v : V)) (H x *ᵥ (w : V)) + Xi k (H x *ᵥ (v : V)) (dm u H x *ᵥ (w : V)) := by
    intro u v w
    have e := dm_congr C.op (fun y hy => C.curv y hy v w) hx u
    have d : ∀ v, Dif (B v) x := fun v => (C.sB v).dif C.op hx
    have dd : ∀ v w, Dif (dm v (B w)) x := fun v w => ((C.sB w).dm C.op v).dif C.op hx
    rw [dm_xi (C.sH.dif C.op hx),
      dm_add (((C.sB w).dm C.op v).sub ((C.sB v).dm C.op w) |>.dif C.op hx)
        (((C.sB v).mul (C.sB w)).sub ((C.sB w).mul (C.sB v)) |>.dif C.op hx),
      dm_sub (dd v w) (dd w v), dm_sub (dif_mul (d v) (d w)) (dif_mul (d w) (d v)),
      dm_mul (d v) (d w), dm_mul (d w) (d v)] at e
    exact e
  have h1 := hc (ev E x u) (ev E x i) (ev E x j)
  have h2 := hc (ev E x i) (ev E x j) (ev E x u)
  have h3 := hc (ev E x j) (ev E x u) (ev E x i)
  have c := fun v w => C.curv x hx (ev E x v) (ev E x w)
  have t := fun v w => C.tors x hx (ev E x v) (ev E x w)
  have cm := fun a b c => dm_comm (C.sB (ev E x c)) C.op hx (ev E x a) (ev E x b)
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, H_ev C hx] at h1 h2 h3 c t
  have c1 := c i j
  have c2 := c j u
  have c3 := c u i
  have t1 := t u i
  have t2 := t i j
  have t3 := t j u
  rw [cm u j i, cm u i j] at h1
  rw [cm i j u] at h2
  clear hc c t cm
  have col : ∀ (M : Mat) (i : Fin 4), M *ᵥ Pi.single i 1 = fun m => M m i := by
    intro M i; funext m; simp
  have hD : ∀ a b c, OsH1.D k (fun j => B (ev E x j) x) a b c =
      B (ev E x a) x * Xi k (Pi.single b 1) (Pi.single c 1) -
      Xi k (Pi.single b 1) (Pi.single c 1) * B (ev E x a) x -
      Xi k (B (ev E x a) x *ᵥ Pi.single b 1) (Pi.single c 1) -
      Xi k (Pi.single b 1) (B (ev E x a) x *ᵥ Pi.single c 1) := by
    intro a b c
    rw [xi_single, xi_sl, xi_sr, col, col]
    rfl
  rw [hD, hD, hD]
  have x1 := congrArg (fun a => Xi k a (Pi.single j 1)) t1
  have x2 := congrArg (fun a => Xi k a (Pi.single u 1)) t2
  have x3 := congrArg (fun a => Xi k a (Pi.single i 1)) t3
  simp only [xi_addl] at x1 x2 x3
  rw [xi_anti (dm (ev E x i) H x *ᵥ _), xi_anti (B (ev E x i) x *ᵥ Pi.single u 1)] at x1
  rw [xi_anti (dm (ev E x j) H x *ᵥ _), xi_anti (B (ev E x j) x *ᵥ Pi.single i 1)] at x2
  rw [xi_anti (dm (ev E x u) H x *ᵥ _), xi_anti (B (ev E x u) x *ᵥ Pi.single j 1)] at x3
  have m1 := congrArg (fun M => B (ev E x u) x * M - M * B (ev E x u) x) c1
  have m2 := congrArg (fun M => B (ev E x i) x * M - M * B (ev E x i) x) c2
  have m3 := congrArg (fun M => B (ev E x j) x * M - M * B (ev E x j) x) c3
  beta_reduce at m1 m2 m3
  rw [← m1, ← m2, ← m3]
  have key := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
  beta_reduce at key
  have key2 := congrArg₂ (· + ·) (congrArg₂ (· + ·) x1 x2) x3
  beta_reduce at key2
  rw [← sub_eq_zero] at key key2
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (congrArg₂ (fun a b => -a - b) key key2 |>.trans (by simp))
  beta_reduce
  noncomm_ring

end OsG

namespace OsG
open Matrix OMA.S_wp_osserman_conjecture OMA.R_wp_osserman_conjecture_R2_H2_R1
open scoped BigOperators ContDiff

variable {k : Fin 3 → ℝ}
variable {W : Set (Model 4)} {E H : Model 4 → Mat} {B : Model 4 → Model 4 → Mat}

lemma ph_add (s : Fin 3) (M N : Mat) : OsH1.ph s (M + N) = OsH1.ph s M + OsH1.ph s N := by
  simp only [OsH1.ph, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma ph_sub (s : Fin 3) (M N : Mat) : OsH1.ph s (M - N) = OsH1.ph s M - OsH1.ph s N := by
  simp only [OsH1.ph, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma ph_sum (s : Fin 3) (c : V) (M : Fin 4 → Mat) :
    OsH1.ph s (∑ j, c j • M j) = ∑ j, c j * OsH1.ph s (M j) := by
  simp only [Fin.sum_univ_four, ph_add]
  have : ∀ (c : ℝ) (M : Mat), OsH1.ph s (c • M) = c * OsH1.ph s M := by
    intro c M
    simp only [OsH1.ph, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [this]

lemma ph_tm (s : Fin 3) (i j : Fin 4) :
    OsH1.ph s (OsH1.Tm k i j) = -(OsH1.mu k s * OsH1.Q s i j) := by
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [OsH1.ph, OsH1.Tm, OsH1.T, OsH1.mu, OsH1.Q, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

lemma fd_ph {F : Model 4 → Mat} {x : Model 4} (hF : Dif F x) (s : Fin 3) (v : Model 4) :
    fderiv ℝ (fun y => OsH1.ph s (F y)) x v = OsH1.ph s (dm v F x) := by
  have h' : fderiv ℝ (fun y => -(1/4 : ℝ) * ∑ i, ∑ j, OsH1.Q s i j * F y j i) x = _ :=
    ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => HasFDerivAt.fun_sum (u := Finset.univ)
      fun j _ => (hF j i).hasFDerivAt.const_mul (OsH1.Q s i j)).const_mul (-(1/4 : ℝ))).fderiv
  simp only [OsH1.ph]
  rw [h']
  simp [dm, _root_.sum_apply]

/-- b as a one-column matrix. -/
noncomputable def bb (k : Fin 3 → ℝ) (E : Model 4 → Mat) (B : Model 4 → Model 4 → Mat) (x : Model 4) : Mat :=
  Matrix.of fun m _ => OsH1.bv k (fun j => B (ev E x j) x) m

lemma bev (C : Cartan W k E H B) (x : Model 4) (j : Fin 4) :
    B (ev E x j) x = ∑ p, E x p j • B (EuclideanSpace.single p 1) x := C.lin x _

lemma bb_smooth (C : Cartan W k E H B) : Sm (bb k E B) W := by
  have h1 : ∀ s j, ContDiffOn ℝ ∞ (fun x => OsH1.ph s (B (ev E x j) x)) W := by
    intro s j
    simp only [bev C, OsH1.ph, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ =>
      contDiffOn_const.mul (ContDiffOn.sum fun p _ => (C.sE p j).mul (C.sB _ l i)))
  intro m n
  simp only [bb, Matrix.of_apply, OsH1.bv, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
  exact contDiffOn_const.mul (ContDiffOn.sum fun j _ => contDiffOn_const.mul (h1 0 j))

lemma alph (C : Cartan W k E H B) {x : Model 4} (hx : x ∈ W) (s : Fin 3) (j : Fin 4) :
    OsH1.ph s (B (ev E x j) x) * OsH1.g k s =
      (OsH1.Q s *ᵥ OsH1.bv k (fun j => B (ev E x j) x)) j :=
  OsH1.alg1 k _ (fun j => C.skew x hx _) (fun u i j => bianchi C hx u i j) s j

lemma alph' (C : Cartan W k E H B) {x : Model 4} (hx : x ∈ W) (s : Fin 3) (w : Model 4) :
    OsH1.ph s (B w x) * OsH1.g k s = ((H x * Matrix.of fun p (_ : Fin 4) => (w : V) p).transpose *
      (OsH1.Q s * bb k E B x)) 0 0 := by
  have hw : (w : V) = fun p => ∑ j, (H x *ᵥ (w : V)) j * E x p j := by
    have : (w : V) = E x *ᵥ (H x *ᵥ (w : V)) := by
      rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 (C.inv x hx), Matrix.one_mulVec]
    funext p
    conv_lhs => rw [this]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e : B w x = ∑ j, (H x *ᵥ (w : V)) j • B (ev E x j) x := by
    have h1 := C.lin x (w : V)
    rw [show WithLp.toLp 2 (w : V) = w from rfl] at h1
    rw [h1]
    simp only [bev C, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_lhs => rw [congrFun hw p]
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
  rw [e, ph_sum, Finset.sum_mul]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, alph C hx]
  rfl

lemma step (C : Cartan W k E H B) {x : Model 4} (hx : x ∈ W) (s : Fin 3) (i j : Fin 4) :
    OsH1.ph s (dm (ev E x i) (B (ev E x j)) x) * OsH1.g k s =
      (∑ m, (dm (ev E x i) H x *ᵥ (ev E x j : V)) m * (OsH1.Q s *ᵥ OsH1.bv k (fun j => B (ev E x j) x)) m) +
        (OsH1.Q s *ᵥ fun m => dm (ev E x i) (bb k E B) x m 0) j := by
  have hB : Dif (B (ev E x j)) x := (C.sB _).dif C.op hx
  have hH := C.sH.dif C.op hx
  have hb := (bb_smooth C).dif C.op hx
  have hc : ∀ M : Mat, Dif (fun _ => M) x := fun M _ _ => differentiableAt_const _
  have e : fderiv ℝ (fun y => OsH1.ph s (B (ev E x j) y) * OsH1.g k s) x (ev E x i) =
      dm (ev E x i) (fun y => (H y * Matrix.of fun p (_ : Fin 4) => (ev E x j : V) p).transpose *
      (OsH1.Q s * bb k E B y)) x 0 0 := by
    simp only [dm, Matrix.of_apply]
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (C.op.mem_nhds hx)
      (fun y hy => alph' C hy s (ev E x j)))]
  have hp : DifferentiableAt ℝ (fun y => OsH1.ph s (B (ev E x j) y)) x := by
    simp only [OsH1.ph]
    exact (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun l _ =>
      (hB l i).const_mul _).const_mul _
  rw [fderiv_mul_const hp] at e
  have hM : Dif (fun y => (H y * Matrix.of fun p (_ : Fin 4) => (ev E x j : V) p).transpose) x :=
    fun a b => dif_mul hH (hc _) b a
  rw [dm_mul hM (dif_mul (hc _) hb), dm_transpose, dm_mul hH (hc _), dm_mul (hc _) hb, dm_const,
    dm_const, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add] at e
  have e2 : OsH1.ph s (dm (ev E x i) (B (ev E x j)) x) * OsH1.g k s = _ :=
    (by rw [← fd_ph hB, mul_comm]; rfl : _ = (OsH1.g k s • fderiv ℝ (fun y => OsH1.ph s (B (ev E x j) y)) x) (ev E x i)).trans e
  rw [e2, Matrix.add_apply]
  congr 1
  have : ∀ N : Mat, ((H x * Matrix.of fun p (_ : Fin 4) => (ev E x j : V) p).transpose * N) 0 0 = N j 0 := by
    intro N
    have h1 : ∀ m, (H x * Matrix.of fun p (_ : Fin 4) => (ev E x j : V) p) m 0 = (Pi.single j 1 : V) m :=
      fun m => congrFun (H_ev C hx j) m
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, h1]
    simp [Pi.single_apply]
  rw [this]
  rfl

end OsG

namespace OsG
open Matrix OMA.S_wp_osserman_conjecture OMA.R_wp_osserman_conjecture_R2_H2_R1
open scoped BigOperators ContDiff

variable {k : Fin 3 → ℝ}
variable {W : Set (Model 4)} {E H : Model 4 → Mat} {B : Model 4 → Model 4 → Mat}

noncomputable def bf (k : Fin 3 → ℝ) (E : Model 4 → Mat) (B : Model 4 → Model 4 → Mat) (x : Model 4) : V :=
  -3 • OsH1.bv k (fun j => B (ev E x j) x)

noncomputable def Sf (k : Fin 3 → ℝ) (E : Model 4 → Mat) (B : Model 4 → Model 4 → Mat) (x : Model 4) : Mat :=
  -3 • Matrix.of fun m i => dm (ev E x i) (bb k E B) x m 0 +
    (B (ev E x i) x *ᵥ OsH1.bv k (fun j => B (ev E x j) x)) m

lemma core (C : Cartan W k E H B) (hg : ∀ s, OsH1.g k s ≠ 0) {x : Model 4} (hx : x ∈ W) (s : Fin 3) :
    OsH1.ce (OsH1.mu k) OsH1.Q (bf k E B x) (Sf k E B x) s := by
  have gz : OsH1.g k 0 + OsH1.g k 1 + OsH1.g k 2 = 0 := by
    change (k 1 - k 2) + (k 2 - k 0) + (k 0 - k 1) = 0
    ring
  refine OsH1.alg2 k (fun j => B (ev E x j) x) (fun j => C.skew x hx _) _
    (fun i m => dm (ev E x i) (bb k E B) x m 0) (fun s => (OsH1.g k s)⁻¹) ?_ ?_ ?_ ?_ s
  · have h0 := hg 0
    have h1 := hg 1
    have h2 := hg 2
    field_simp
    linarith
  · intro s
    have : OsH1.gp (OsH1.mu k) s = -3 * OsH1.g k s := by
      simp only [OsH1.gp, OsH1.mu, OsH1.nx, OsH1.g]; ring
    rw [this, mul_inv]
    norm_num
  · intro s j
    rw [← alph C hx s j, mul_comm, mul_assoc, mul_inv_cancel₀ (hg s), mul_one]
  · intro i j s
    have c := congrArg (OsH1.ph s) (C.curv x hx (ev E x i) (ev E x j))
    rw [H_ev C hx, H_ev C hx, xi_single, ph_tm, ph_add, ph_sub] at c
    have s1 := step C hx s i j
    have s2 := step C hx s j i
    have t := C.tors x hx (ev E x i) (ev E x j)
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, H_ev C hx] at t
    generalize OsH1.bv k (fun j => B (ev E x j) x) = b at *
    have t' : ∀ m, (dm (ev E x i) H x *ᵥ (ev E x j : V)) m - (dm (ev E x j) H x *ᵥ (ev E x i : V)) m =
        B (ev E x j) x m i - B (ev E x i) x m j := by
      intro m
      have := congrFun t m
      simp only [Pi.add_apply, Matrix.mulVec_single_one, Matrix.col_apply] at this
      linarith
    have hs : ∑ m, (B (ev E x j) x m i - B (ev E x i) x m j) * ((OsH1.g k s)⁻¹ * (OsH1.Q s *ᵥ b) m) =
        (OsH1.g k s)⁻¹ * ((∑ m, (dm (ev E x i) H x *ᵥ (ev E x j : V)) m * (OsH1.Q s *ᵥ b) m) -
          ∑ m, (dm (ev E x j) H x *ᵥ (ev E x i : V)) m * (OsH1.Q s *ᵥ b) m) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← t' m]; ring
    rw [hs, ← c]
    have hi := mul_inv_cancel₀ (hg s)
    linear_combination (OsH1.g k s)⁻¹ * s1 - (OsH1.g k s)⁻¹ * s2 +
      (OsH1.ph s (dm (ev E x j) (B (ev E x i)) x) - OsH1.ph s (dm (ev E x i) (B (ev E x j)) x)) * hi

lemma aux (M z : Fin 4 → V) (b u : V) :
    (-3 • Matrix.of fun m i => M i m + z i m : Mat) *ᵥ u ⬝ᵥ (-3 • b) =
      9 * ∑ i, u i * ((∑ m, M i m * b m) + ∑ m, z i m * b m) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, zsmul_eq_mul]
  push_cast
  ring

lemma norm_step (C : Cartan W k E H B) (hq : ∃ q : ℝ, ∀ x ∈ W, bf k E B x ⬝ᵥ bf k E B x = q)
    {x : Model 4} (hx : x ∈ W) (u : V) : Sf k E B x *ᵥ u ⬝ᵥ bf k E B x = 0 := by
  obtain ⟨q, hq⟩ := hq
  have hb := (bb_smooth C).dif C.op hx
  have e0 : ∀ y ∈ W, ((bb k E B y).transpose * bb k E B y) 0 0 = q / 9 := by
    intro y hy
    rw [← hq y hy, Matrix.mul_apply]
    simp only [bf, bb, Matrix.transpose_apply, Matrix.of_apply, dotProduct, Pi.smul_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => by simp; ring
  have e1 : ∀ v, ∑ m, dm v (bb k E B) x m 0 * bb k E B x m 0 = 0 := by
    intro v
    have h1 : dm v (fun y => (bb k E B y).transpose * bb k E B y) x 0 0 = 0 := by
      simp only [dm, Matrix.of_apply]
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (C.op.mem_nhds hx) e0)]
      simp
    have hbt : Dif (fun y => (bb k E B y).transpose) x := fun a b => hb b a
    rw [dm_mul hbt hb, dm_transpose, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h1
    simp only [Matrix.transpose_apply] at h1
    have h2 : ∑ m, bb k E B x m 0 * dm v (bb k E B) x m 0 = ∑ m, dm v (bb k E B) x m 0 * bb k E B x m 0 :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h2] at h1
    linarith
  have e2 : ∀ v, ∑ m, (B v x *ᵥ OsH1.bv k (fun j => B (ev E x j) x)) m * bb k E B x m 0 = 0 := by
    intro v
    have h1 : ∀ (M : Mat) (b : V), M.transpose = -M → M *ᵥ b ⬝ᵥ b = 0 := by
      intro M b hM
      have h3 : M *ᵥ b ⬝ᵥ b = -(M *ᵥ b ⬝ᵥ b) := by
        conv_lhs => rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM,
          Matrix.neg_mulVec, neg_dotProduct]
      linarith
    exact h1 _ _ (C.skew x hx v)
  have e3 : Sf k E B x *ᵥ u ⬝ᵥ bf k E B x = 9 * ∑ i, u i * ((∑ m, dm (ev E x i) (bb k E B) x m 0 * bb k E B x m 0) +
      ∑ m, (B (ev E x i) x *ᵥ OsH1.bv k (fun j => B (ev E x j) x)) m * bb k E B x m 0) := by
    exact aux _ _ _ u
  rw [e3]
  simp [e1, e2]

end OsG

namespace OsP

open scoped BigOperators
open Matrix Polynomial
open OMA.R_wp_osserman_conjecture_R2_H2_R1

variable {n : ℕ}

abbrev Ten (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def T4 (E : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) : Ten n := fun p q r s =>
  ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b

lemma hT : ∀ (E : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b := fun _ _ _ _ _ _ => rfl

lemma nest (E : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) (p q r s : Fin n) : T4 E X p q r s =
      ∑ i, E i p * ∑ j, E j q * ∑ k, E k r * ∑ b, E b s * X i j k b := T4_nest hT E X p q r s

/-- Clifford form. -/
def Phi {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ) : Ten n :=
  fun i j k l => a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))

def Cliff {m : ℕ} (J : Fin m → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ s, (J s).transpose = -J s) ∧ (∀ s, J s * J s = -1) ∧
    (∀ s t, s ≠ t → J s * J t = -(J t * J s))

lemma swap (e f : Fin n → ℝ) (g : Fin n → Fin n → ℝ) :
    ∑ p, e p * ∑ q, f q * g p q = ∑ q, f q * ∑ p, e p * g p q := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma con (E O : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (i : Fin n) :
    ∑ p, (E * O) p i * f p = ∑ a, O a i * ∑ p, E p a * f p := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma T4_comp (E O : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) : T4 (E * O) X = T4 O (T4 E X) := by
  funext i j k l
  have h2 : ∀ p q, ∑ r, (E * O) r k * ∑ b, (E * O) b l * X p q r b =
      ∑ r', O r' k * ∑ b', O b' l * ∑ r, E r r' * ∑ b, E b b' * X p q r b := by
    intro p q
    rw [con]
    refine Finset.sum_congr rfl fun r' _ => ?_
    congr 1
    simp only [con]
    exact swap _ _ _
  have h3 : ∀ p, ∑ q, (E * O) q j * ∑ r, (E * O) r k * ∑ b, (E * O) b l * X p q r b =
      ∑ q', O q' j * ∑ r', O r' k * ∑ b', O b' l *
        ∑ q, E q q' * ∑ r, E r r' * ∑ b, E b b' * X p q r b := by
    intro p
    rw [con]
    refine Finset.sum_congr rfl fun r' _ => ?_
    simp only [h2]
    rw [swap]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [swap]
  rw [nest, nest, con]
  refine Finset.sum_congr rfl fun p' _ => ?_
  simp only [h3]
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [nest]

lemma sand (O M : Matrix (Fin n) (Fin n) ℝ) (i l : Fin n) :
    ∑ p, ∑ b, O p i * O b l * M p b = (O.transpose * M * O) i l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma T4_pq (O M N : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    T4 O (fun p q r b => M p q * N r b) i j k l =
      (O.transpose * M * O) i j * (O.transpose * N * O) k l := by
  rw [← sand, ← sand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma T4_pb (O M N : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    T4 O (fun p q r b => M p b * N q r) i j k l =
      (O.transpose * M * O) i l * (O.transpose * N * O) j k := by
  rw [← sand, ← sand, ← sum_prod1]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring

lemma T4_qb (O M N : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    T4 O (fun p q r b => M q b * N p r) i j k l =
      (O.transpose * M * O) j l * (O.transpose * N * O) i k := by
  rw [← sand, ← sand, ← sum_prod1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring

lemma T4_add (O : Matrix (Fin n) (Fin n) ℝ) (X Y : Ten n) (i j k l : Fin n) :
    T4 O (fun p q r b => X p q r b + Y p q r b) i j k l = T4 O X i j k l + T4 O Y i j k l := by
  simp only [T4, mul_add, Finset.sum_add_distrib]

lemma T4_smul (O : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) (X : Ten n) (i j k l : Fin n) :
    T4 O (fun p q r b => K * X p q r b) i j k l = K * T4 O X i j k l := by
  simp only [T4, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring

lemma T4_sum {m : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (X : Fin m → Ten n) (i j k l : Fin n) :
    T4 O (fun p q r b => ∑ s, X s p q r b) i j k l = ∑ s, T4 O (X s) i j k l := by
  simp only [T4, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]

lemma Phi_frame {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (O : Matrix (Fin n) (Fin n) ℝ) (hO : O.transpose * O = 1) :
    T4 O (Phi a c J) = Phi a c (fun s => O.transpose * J s * O) := by
  funext i j k l
  have h1 : ∀ s, T4 O (fun p q r b => c s * (J s p b * J s q r - J s q b * J s p r -
      2 * (J s p q * J s r b))) i j k l = c s * ((O.transpose * J s * O) i l *
        (O.transpose * J s * O) j k - (O.transpose * J s * O) j l * (O.transpose * J s * O) i k -
        2 * ((O.transpose * J s * O) i j * (O.transpose * J s * O) k l)) := by
    intro s
    have e : (fun p q r b => c s * (J s p b * J s q r - J s q b * J s p r -
      2 * (J s p q * J s r b))) = fun p q r b => c s * ((J s p b * J s q r +
        (-1) * (J s q b * J s p r)) + (-2) * (J s p q * J s r b)) := by
      funext p q r b; ring
    rw [e, T4_smul, T4_add, T4_add, T4_smul, T4_smul, T4_pb, T4_qb, T4_pq]
    ring
  have h2 := T4_form (hT (n := n)) (A := 1) (E := O) (by rw [Matrix.mul_one, hO]) a i j k l
  unfold Phi
  rw [T4_add, T4_sum]
  simp only [h1]
  congr 1

lemma cliff_frame {m : ℕ} {J : Fin m → Matrix (Fin n) (Fin n) ℝ} (hJ : Cliff J)
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O.transpose * O = 1) :
    Cliff (fun s => O.transpose * J s * O) := by
  have hO' : O * O.transpose = 1 := mul_eq_one_comm.1 hO
  have key : ∀ A B : Matrix (Fin n) (Fin n) ℝ, (O.transpose * A * O) * (O.transpose * B * O) =
      O.transpose * (A * B) * O := by
    intro A B
    calc _ = O.transpose * A * (O * O.transpose) * B * O := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hO']; simp only [Matrix.mul_assoc, Matrix.one_mul]
  refine ⟨fun s => ?_, fun s => ?_, fun s t hst => ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJ.1 s]
    simp [Matrix.mul_assoc]
  · rw [key, hJ.2.1 s]
    simp [hO]
  · rw [key, key, hJ.2.2 s t hst]
    simp

/-- One contraction with a frame that moves by -N. -/

def jac (R : Ten n) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

lemma skew_dot {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (u w : Fin n → ℝ) :
    A *ᵥ u ⬝ᵥ w = -(u ⬝ᵥ A *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
    neg_dotProduct, neg_neg]

lemma skew_self {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (u : Fin n → ℝ) :
    u ⬝ᵥ A *ᵥ u = 0 := by
  have h := skew_dot hA u u
  rw [dotProduct_comm] at h
  linarith

section
variable {m : ℕ} {J : Fin m → Matrix (Fin n) (Fin n) ℝ} {u : Fin n → ℝ}

lemma orth (hJ : Cliff J) (hu : u ⬝ᵥ u = 1) (s t : Fin m) :
    J s *ᵥ u ⬝ᵥ J t *ᵥ u = if s = t then 1 else 0 := by
  rw [skew_dot (hJ.1 s), Matrix.mulVec_mulVec]
  split_ifs with h
  · subst h
    rw [hJ.2.1, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, hu, neg_neg]
  · rw [skew_self, neg_zero]
    rw [Matrix.transpose_mul, hJ.1, hJ.1, neg_mul_neg, hJ.2.2 s t h, neg_neg]

/-- The row matrix of u and the vectors J u. -/
def rows (J : Fin m → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    Matrix (Option (Fin m)) (Fin n) ℝ := Matrix.of fun o => o.elim u (fun s => J s *ᵥ u)

lemma rows_mul (hJ : Cliff J) (hu : u ⬝ᵥ u = 1) : rows J u * (rows J u).transpose = 1 := by
  ext o p
  have h0 : (rows J u * (rows J u).transpose) o p =
      (rows J u o) ⬝ᵥ (rows J u p) := rfl
  rw [h0, Matrix.one_apply]
  cases o with
  | none =>
    cases p with
    | none => rw [if_pos rfl]; exact hu
    | some t => rw [if_neg (by simp)]; exact skew_self (hJ.1 t) u
  | some s =>
    cases p with
    | none =>
      have := skew_self (hJ.1 s) u
      rw [dotProduct_comm] at this
      rw [if_neg (by simp)]; exact this
    | some t => simp only [Option.some_inj]; exact orth hJ hu s t

lemma card_le (hJ : Cliff J) (hu : u ⬝ᵥ u = 1) : m + 1 ≤ n := by
  have h1 := Matrix.rank_mul_le_left (rows J u) (rows J u).transpose
  rw [rows_mul hJ hu, Matrix.rank_one, Fintype.card_option, Fintype.card_fin] at h1
  exact h1.trans ((Matrix.rank_le_card_width _).trans (by simp))

/-- With n - 1 complex structures the vectors u, J u are a basis. -/
lemma full_quad (hJ : Cliff J) (hm : m + 1 = n) (u : Fin n → ℝ) (i l : Fin n) :
    u i * u l + ∑ s, (J s *ᵥ u) i * (J s *ᵥ u) l = (u ⬝ᵥ u) * if i = l then 1 else 0 := by
  by_cases h0 : u = 0
  · subst h0; simp
  have hp : 0 < u ⬝ᵥ u := by
    rcases (show 0 ≤ u ⬝ᵥ u from Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) h0
  set r := (√(u ⬝ᵥ u))⁻¹ with hr
  have hrr : r * r * (u ⬝ᵥ u) = 1 := by
    rw [hr, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hv : (r • u) ⬝ᵥ (r • u) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hrr]
  have h1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [hm]))).1 (rows_mul hJ hv)
  have h2 := congrFun (congrFun h1 i) l
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply] at h2
  simp only [rows, Matrix.transpose_apply, Matrix.of_apply, Option.elim, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul] at h2
  rw [← h2, mul_add, Finset.mul_sum, ← sub_eq_zero]
  have e : ∀ a b : ℝ, (u ⬝ᵥ u) * (r * a * (r * b)) = a * b := by
    intro a b
    linear_combination a * b * hrr
  simp only [e, sub_self]

lemma mv (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) : (A *ᵥ Pi.single j 1) i = A i j := by
  simp

lemma full_polar (hJ : Cliff J) (hm : m + 1 = n) (i l j k : Fin n) :
    (∑ s, J s i j * J s l k) + ∑ s, J s i k * J s l j =
      2 * ((if i = l then 1 else 0) * (if j = k then 1 else 0)) -
      (if i = j then 1 else 0) * (if l = k then 1 else 0) -
      (if i = k then 1 else 0) * (if l = j then 1 else 0) := by
  have h1 := full_quad hJ hm (Pi.single j 1) i l
  have h2 := full_quad hJ hm (Pi.single k 1) i l
  have h3 := full_quad hJ hm (Pi.single j 1 + Pi.single k 1) i l
  simp only [Matrix.mulVec_add, Pi.add_apply, mv, dotProduct_add, add_dotProduct,
    dotProduct_single, Pi.single_apply, mul_one] at h1 h2 h3
  have e : ∑ s, (J s i j + J s i k) * (J s l j + J s l k) = (∑ s, J s i j * J s l j) +
      (∑ s, J s i k * J s l k) + ((∑ s, J s i j * J s l k) + ∑ s, J s i k * J s l j) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h3
  have hjk : (if k = j then (1 : ℝ) else 0) = if j = k then 1 else 0 := by simp [eq_comm]
  rw [hjk] at h3
  linear_combination h3 - h1 - h2

/-- With n - 1 complex structures the parameter a is free. -/
lemma shift (hJ : Cliff J) (hm : m + 1 = n) (a d : ℝ) (c : Fin m → ℝ) :
    Phi a c J = Phi (a + 3 * d) (fun s => c s - d) J := by
  funext i j k l
  have sk : ∀ s i j, J s i j = -J s j i := fun s i j => by
    have := congrFun (congrFun (hJ.1 s) j) i
    simpa using this
  have h1 := full_polar hJ hm i l j k
  have h2 := full_polar hJ hm i k j l
  have e : ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
      ((∑ s, J s i j * J s l k) + ∑ s, J s i k * J s l j) -
        ((∑ s, J s i j * J s k l) + ∑ s, J s i l * J s k j) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sk s k j, sk s l j, sk s l k]; ring
  have e2 : ∑ s, (c s - d) * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
      (∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) -
        d * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs : ∀ a b : Fin n, (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 := by
    intro a b; simp [eq_comm]
  unfold Phi
  beta_reduce
  rw [e2, e, h1, h2, hs l k, hs l j, hs k j]
  ring

lemma c1 (M N : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) (l : Fin n) :
    ∑ i, (∑ j, ∑ k, u j * u k * (M i l * N j k)) * w i =
      (M.transpose *ᵥ w) l * (u ⬝ᵥ N *ᵥ u) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma c2 (M N : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) (l : Fin n) :
    ∑ i, (∑ j, ∑ k, u j * u k * (M j l * N i k)) * w i =
      (M.transpose *ᵥ u) l * (w ⬝ᵥ N *ᵥ u) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma c3 (M N : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) (l : Fin n) :
    ∑ i, (∑ j, ∑ k, u j * u k * (M i j * N k l)) * w i =
      (w ⬝ᵥ M *ᵥ u) * (N.transpose *ᵥ u) l := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma jac_mul (hJ : Cliff J) (hu : u ⬝ᵥ u = 1) (a : ℝ) (c : Fin m → ℝ) (w : Fin n → ℝ)
    (l : Fin n) : (jac (Phi a c J) u *ᵥ w) l =
      a * (w l - (w ⬝ᵥ u) * u l) + ∑ s, 3 * c s * (w ⬝ᵥ J s *ᵥ u) * (J s *ᵥ u) l := by
  have h0 : (jac (Phi a c J) u *ᵥ w) l =
      ∑ i, (∑ j, ∑ k, u j * u k * Phi a c J i j k l) * w i := rfl
  have h1 : ∀ i, (∑ j, ∑ k, u j * u k * Phi a c J i j k l) * w i =
      a * ((∑ j, ∑ k, u j * u k * ((1 : Matrix (Fin n) (Fin n) ℝ) i l *
        (1 : Matrix (Fin n) (Fin n) ℝ) j k)) * w i -
      (∑ j, ∑ k, u j * u k * ((1 : Matrix (Fin n) (Fin n) ℝ) j l *
        (1 : Matrix (Fin n) (Fin n) ℝ) i k)) * w i) +
      ∑ s, c s * ((∑ j, ∑ k, u j * u k * (J s i l * J s j k)) * w i -
        (∑ j, ∑ k, u j * u k * (J s j l * J s i k)) * w i -
        2 * ((∑ j, ∑ k, u j * u k * (J s i j * J s k l)) * w i)) := by
    intro i
    have h2 : ∀ s, c s * ((∑ j, ∑ k, u j * u k * (J s i l * J s j k)) * w i -
        (∑ j, ∑ k, u j * u k * (J s j l * J s i k)) * w i -
        2 * ((∑ j, ∑ k, u j * u k * (J s i j * J s k l)) * w i)) =
        ∑ j, ∑ k, u j * u k * (c s * (J s i l * J s j k - J s j l * J s i k -
          2 * (J s i j * J s k l))) * w i := by
      intro s
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h3 : ∀ F : Fin m → Fin n → Fin n → ℝ, ∑ s, ∑ j, ∑ k, F s j k = ∑ j, ∑ k, ∑ s, F s j k := by
      intro F
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h4 : a * ((∑ j, ∑ k, u j * u k * ((1 : Matrix (Fin n) (Fin n) ℝ) i l *
        (1 : Matrix (Fin n) (Fin n) ℝ) j k)) * w i -
      (∑ j, ∑ k, u j * u k * ((1 : Matrix (Fin n) (Fin n) ℝ) j l *
        (1 : Matrix (Fin n) (Fin n) ℝ) i k)) * w i) =
        ∑ j, ∑ k, u j * u k * (a * ((1 : Matrix (Fin n) (Fin n) ℝ) i l *
        (1 : Matrix (Fin n) (Fin n) ℝ) j k - (1 : Matrix (Fin n) (Fin n) ℝ) j l *
        (1 : Matrix (Fin n) (Fin n) ℝ) i k)) * w i := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [h2]
    rw [h3, h4, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [Phi, Matrix.one_apply]
    ring
  rw [h0]
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, c1, c2, Finset.sum_comm]
  congr 1
  · simp only [Matrix.transpose_one, Matrix.one_mulVec, hu]
    ring
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      c1, c2, c3, skew_self (hJ.1 s), hJ.1 s, Matrix.neg_mulVec, Matrix.neg_mulVec]
    simp only [Pi.neg_apply]
    ring

end

def e0 : Fin 4 → ℝ := Pi.single 0 1

lemma e0_unit : e0 ⬝ᵥ e0 = 1 := by simp [e0]

lemma j_isometry {J : Matrix (Fin 4) (Fin 4) ℝ} (hs : J.transpose = -J)
    (hj : J * J = -1) (u v : Fin 4 → ℝ) : J *ᵥ u ⬝ᵥ J *ᵥ v = u ⬝ᵥ v := by
  rw [skew_dot hs, Matrix.mulVec_mulVec, hj, Matrix.neg_mulVec, Matrix.one_mulVec,
    dotProduct_neg, neg_neg]

lemma perpendicular (u v : Fin 4 → ℝ) :
    ∃ w : Fin 4 → ℝ, w ⬝ᵥ w = 1 ∧ u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun i => ![u, v, 0, 0] i
  obtain ⟨w, hwn, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (Matrix.det_eq_zero_of_row_eq_zero (A := M) 2 (by intro j; simp [M]))
  have hw0 : u ⬝ᵥ w = 0 := congrFun hw 0
  have hw1 : v ⬝ᵥ w = 0 := congrFun hw 1
  have hp : 0 < w ⬝ᵥ w := by
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
      (Ne.symm (fun h => hwn (dotProduct_self_eq_zero.1 h)))
  let r := (Real.sqrt (w ⬝ᵥ w))⁻¹
  have hr : r * r * (w ⬝ᵥ w) = 1 := by
    dsimp [r]
    rw [← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  refine ⟨r • w, ?_, ?_, ?_⟩
  · simpa only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc] using hr
  · simp [dotProduct_smul, hw0]
  · simp [dotProduct_smul, hw1]

def stdJ : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then -1 else 0

def spaceForm : Ten 4 := fun i j k l =>
  (if i = l then 1 else 0) * (if j = k then 1 else 0) -
    (if j = l then 1 else 0) * (if i = k then 1 else 0)

def twist : Ten 4 := fun i j k l =>
  stdJ i l * stdJ j k - stdJ j l * stdJ i k -
    2 * (stdJ i j * stdJ k l)

def normal (a c : ℝ) : Ten 4 := fun i j k l =>
  a * spaceForm i j k l + c * twist i j k l

lemma j_frame (J : Matrix (Fin 4) (Fin 4) ℝ) (hs : J.transpose = -J)
    (hj : J * J = -1) :
    ∃ O : Matrix (Fin 4) (Fin 4) ℝ, O.transpose * O = 1 ∧ O.transpose * J * O = stdJ := by
  let u := e0
  let v := J *ᵥ u
  obtain ⟨w, hww, huw, hvw⟩ := perpendicular u v
  let z := J *ᵥ w
  let B : Matrix (Fin 4) (Fin 4) ℝ := fun i => ![u, v, w, z] i
  let O := B.transpose
  have huu : u ⬝ᵥ u = 1 := e0_unit
  have hvv : v ⬝ᵥ v = 1 := (j_isometry hs hj u u).trans huu
  have hzz : z ⬝ᵥ z = 1 := (j_isometry hs hj w w).trans hww
  have huv : u ⬝ᵥ v = 0 := skew_self hs u
  have hwz : w ⬝ᵥ z = 0 := skew_self hs w
  have huz : u ⬝ᵥ z = 0 := by
    have h := skew_dot hs u w
    change v ⬝ᵥ w = -(u ⬝ᵥ z) at h
    linarith
  have hvz : v ⬝ᵥ z = 0 := (j_isometry hs hj u w).trans huw
  have ort : O.transpose * O = 1 := by
    ext i j
    change B i ⬝ᵥ B j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
    have sym (a b : Fin 4 → ℝ) : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm _ _
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.one_apply, huu, hvv, hww, hzz, huv, huw, huz, hvw, hvz, hwz,
        sym u v, sym u w, sym u z, sym v w, sym v z, sym w z]
  have hv' : J *ᵥ v = -u := by
    change J *ᵥ (J *ᵥ u) = -u
    rw [Matrix.mulVec_mulVec, hj, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hz' : J *ᵥ z = -w := by
    change J *ᵥ (J *ᵥ w) = -w
    rw [Matrix.mulVec_mulVec, hj, Matrix.neg_mulVec, Matrix.one_mulVec]
  have eqprod : J * O = O * stdJ := by
    ext i j
    change (J *ᵥ B j) i = (O * stdJ) i j
    fin_cases j
    · change v i = (O * stdJ) i 0
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      change v i = u i * 0 + v i * 1 + w i * 0 + z i * 0
      ring
    · change (J *ᵥ v) i = (O * stdJ) i 1
      rw [hv']
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      change -u i = u i * (-1) + v i * 0 + w i * 0 + z i * 0
      ring
    · change z i = (O * stdJ) i 2
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      change z i = u i * 0 + v i * 0 + w i * 0 + z i * 1
      ring
    · change (J *ᵥ z) i = (O * stdJ) i 3
      rw [hz']
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      change -w i = u i * 0 + v i * 0 + w i * (-1) + z i * 0
      ring
  exact ⟨O, ort, by rw [Matrix.mul_assoc, eqprod, ← Matrix.mul_assoc, ort, Matrix.one_mul]⟩

lemma complete_two {J : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ} (h : Cliff J) :
    Cliff (![J 0, J 1, J 0 * J 1] : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) := by
  have ha : J 0 * J 1 = -(J 1 * J 0) := h.2.2 0 1 (by decide)
  have hb : J 1 * J 0 = -(J 0 * J 1) := h.2.2 1 0 (by decide)
  have square : (J 0 * J 1) * (J 0 * J 1) = -1 := by
    calc
      _ = J 0 * (J 1 * J 0) * J 1 := by noncomm_ring
      _ = -(J 0 * J 0 * (J 1 * J 1)) := by rw [hb]; noncomm_ring
      _ = -1 := by rw [h.2.1 0, h.2.1 1, neg_mul_neg, Matrix.one_mul]
  have ac0 : J 0 * (J 0 * J 1) = -((J 0 * J 1) * J 0) := by
    rw [Matrix.mul_assoc (J 0) (J 1) (J 0), hb]
    noncomm_ring
  have ac1 : J 1 * (J 0 * J 1) = -((J 0 * J 1) * J 1) := by
    rw [← Matrix.mul_assoc (J 1), hb, Matrix.neg_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact h.1 0
    · exact h.1 1
    · change (J 0 * J 1).transpose = -(J 0 * J 1)
      rw [Matrix.transpose_mul, h.1, h.1, neg_mul_neg, hb]
  · intro i
    fin_cases i
    · exact h.2.1 0
    · exact h.2.1 1
    · exact square
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact ha
    · exact ac0
    · exact hb
    · exact ac1
    · change (J 0 * J 1) * J 0 = -(J 0 * (J 0 * J 1))
      rw [ac0, neg_neg]
    · change (J 0 * J 1) * J 1 = -(J 1 * (J 0 * J 1))
      rw [ac1, neg_neg]

noncomputable def linearFactor (t : ℝ) : Polynomial ℝ := X - C t

lemma factored (a : ℝ) (c : Fin 3 → ℝ) (J : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
    (hJ : Cliff J) :
    (jac (Phi a c J) e0).charpoly =
      X * (linearFactor (a+3*c 0) * linearFactor (a+3*c 1) * linearFactor (a+3*c 2)) := by
  let B := rows J e0
  let M := jac (Phi a c J) e0
  let d : Option (Fin 3) → ℝ := fun o => o.elim 0 (fun s => a + 3*c s)
  have hB : B * B.transpose = 1 := rows_mul hJ e0_unit
  have hBt : B.transpose * B = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp))).1 hB
  have hm : M * B.transpose = B.transpose * Matrix.diagonal d := by
    ext i j
    change (M *ᵥ B j) i = (B.transpose * Matrix.diagonal d) i j
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    cases j with
    | none =>
      change (M *ᵥ e0) i = e0 i * 0
      rw [jac_mul hJ e0_unit]
      simp [e0_unit, skew_self (hJ.1 _)]
    | some s =>
      change (M *ᵥ (J s *ᵥ e0)) i = (J s *ᵥ e0) i * (a + 3*c s)
      rw [jac_mul hJ e0_unit]
      have hs : J s *ᵥ e0 ⬝ᵥ e0 = 0 := by rw [dotProduct_comm]; exact skew_self (hJ.1 s) e0
      have hsum (t : Fin 3) : 3*c t * (J s *ᵥ e0 ⬝ᵥ J t *ᵥ e0) * (J t *ᵥ e0) i =
          if s = t then 3*c t * (J t *ᵥ e0) i else 0 := by
        rw [orth hJ e0_unit]
        split_ifs <;> ring
      simp only [hs, zero_mul, sub_zero, hsum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
  have hm' : M = B.transpose * (Matrix.diagonal d * B) := by
    rw [← Matrix.mul_assoc, ← hm, Matrix.mul_assoc, hBt, Matrix.mul_one]
  change M.charpoly = _
  rw [hm', Matrix.charpoly_mul_comm_of_le _ _ (by simp), Matrix.mul_assoc, hB, Matrix.mul_one,
    Matrix.charpoly_diagonal, Fintype.prod_option, Fin.prod_univ_three]
  simp [d, linearFactor]

lemma root_product (x y z : ℝ) :
    (linearFactor x * linearFactor y * linearFactor z).roots = {x,y,z} := by
  have hn (r : ℝ) : linearFactor r ≠ 0 := Polynomial.X_sub_C_ne_zero r
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hn _) (hn _)) (hn _)),
    Polynomial.roots_mul (mul_ne_zero (hn _) (hn _))]
  simp only [linearFactor, Polynomial.roots_X_sub_C]
  ac_rfl

lemma repeated (a : ℝ) (c : Fin 3 → ℝ)
    (J : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (hJ : Cliff J)
    (hP : ∃ α β : ℝ, (jac (Phi a c J) e0).charpoly = X * (X - C α)^2 * (X - C β)) :
    c 0 = c 1 ∨ c 0 = c 2 ∨ c 1 = c 2 := by
  obtain ⟨α, β, h⟩ := hP
  rw [factored a c J hJ, pow_two, mul_assoc X] at h
  have h' := mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℝ)) h
  change linearFactor (a+3*c 0) * linearFactor (a+3*c 1) * linearFactor (a+3*c 2) =
    linearFactor α * linearFactor α * linearFactor β at h'
  have hc := congrArg Polynomial.roots h'
  rw [root_product, root_product] at hc
  have count := congrArg (Multiset.count α) hc
  change Multiset.count α ((a+3*c 0) ::ₘ (a+3*c 1) ::ₘ {a+3*c 2}) =
    Multiset.count α (α ::ₘ α ::ₘ {β}) at count
  simp only [Multiset.count_cons, Multiset.count_singleton] at count
  by_contra! hneq
  rcases hneq with ⟨h01, h02, h12⟩
  split_ifs at count <;>
    first | omega | (apply h01; linarith) | (apply h02; linarith) | (apply h12; linarith)

end OsP

namespace OsP
open scoped BigOperators
open Matrix Polynomial
open OMA.R_wp_osserman_conjecture_R2_H2_R1

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

lemma q_cliff : Cliff OsH1.Q := by
  refine ⟨fun s => ?_, fun s => ?_, fun s t h => ?_⟩
  · ext i j; fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [OsH1.Q]
  · ext i j; fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [OsH1.Q, Matrix.mul_apply, Fin.sum_univ_four]
  · fin_cases s <;> fin_cases t <;> first | exact absurd rfl h | skip
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OsH1.Q, Matrix.mul_apply, Fin.sum_univ_four]

lemma q_prod : OsH1.Q 0 * OsH1.Q 1 = OsH1.Q 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OsH1.Q, Matrix.mul_apply, Fin.sum_univ_four]

lemma std_q : stdJ = OsH1.Q 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OsH1.Q, stdJ]

/-- Replace the third structure by the product of the first two. -/
lemma to_prod (a : ℝ) (c : Fin 3 → ℝ) (J : Fin 3 → M4) (hJ : Cliff J) :
    ∃ K : Fin 3 → M4, Cliff K ∧ K 0 * K 1 = K 2 ∧ Phi a c J = Phi a c K := by
  have h2 : Cliff (![J 0, J 1] : Fin 2 → M4) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s t h => ?_⟩
    · fin_cases s; exacts [hJ.1 0, hJ.1 1]
    · fin_cases s; exacts [hJ.2.1 0, hJ.2.1 1]
    · fin_cases s <;> fin_cases t <;> first | exact absurd rfl h | skip
      · exact hJ.2.2 0 1 (by decide)
      · exact hJ.2.2 1 0 (by decide)
  have hK : Cliff (![J 0, J 1, J 0 * J 1] : Fin 3 → M4) := complete_two h2
  refine ⟨_, hK, rfl, ?_⟩
  have p1 := full_polar hJ rfl
  have p2 := full_polar hK rfl
  have s1 : ∀ s i j, J s i j = -J s j i := fun s i j => by
    simpa using congrFun (congrFun (hJ.1 s) j) i
  have s2 : ∀ i j, (J 0 * J 1) i j = -(J 0 * J 1) j i := fun i j => by
    have := congrFun (congrFun (hK.1 2) j) i
    exact this
  have key : ∀ i l j k, J 2 i j * J 2 l k + J 2 i k * J 2 l j =
      (J 0 * J 1) i j * (J 0 * J 1) l k + (J 0 * J 1) i k * (J 0 * J 1) l j := by
    intro i l j k
    have h := (p1 i l j k).trans (p2 i l j k).symm
    simp only [Fin.sum_univ_three] at h
    change J 0 i j * J 0 l k + J 1 i j * J 1 l k + J 2 i j * J 2 l k +
      (J 0 i k * J 0 l j + J 1 i k * J 1 l j + J 2 i k * J 2 l j) =
      J 0 i j * J 0 l k + J 1 i j * J 1 l k + (J 0 * J 1) i j * (J 0 * J 1) l k +
      (J 0 i k * J 0 l j + J 1 i k * J 1 l j + (J 0 * J 1) i k * (J 0 * J 1) l j) at h
    linarith
  funext i j k l
  simp only [Phi, Fin.sum_univ_three]
  change _ = a * _ + (c 0 * (J 0 i l * J 0 j k - J 0 j l * J 0 i k - 2 * (J 0 i j * J 0 k l)) +
    c 1 * (J 1 i l * J 1 j k - J 1 j l * J 1 i k - 2 * (J 1 i j * J 1 k l)) +
    c 2 * ((J 0 * J 1) i l * (J 0 * J 1) j k - (J 0 * J 1) j l * (J 0 * J 1) i k -
      2 * ((J 0 * J 1) i j * (J 0 * J 1) k l)))
  have k1 := key i l j k
  have k2 := key i k j l
  rw [s1 2 l k, s1 2 l j, s2 l k, s2 l j] at k1
  rw [s1 2 k j, s2 k j] at k2
  linear_combination c 2 * (k1 - k2)

/-- Any Clifford family in dimension four extends to a full quaternion triple. -/
lemma to_three {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → M4) (hJ : Cliff J) :
    ∃ (c' : Fin 3 → ℝ) (K : Fin 3 → M4), Cliff K ∧ K 0 * K 1 = K 2 ∧ Phi a c J = Phi a c' K := by
  have hm := card_le hJ e0_unit
  have hm' : m ≤ 3 := by omega
  interval_cases m
  · exact ⟨0, OsH1.Q, q_cliff, q_prod, by funext i j k l; simp [Phi]⟩
  · obtain ⟨O, hO, h⟩ := j_frame (J 0) (hJ.1 0) (hJ.2.1 0)
    have hO' : O * O.transpose = 1 := mul_eq_one_comm.1 hO
    have hOt : O.transpose.transpose * O.transpose = 1 := by rw [Matrix.transpose_transpose, hO']
    have hK := cliff_frame q_cliff hOt
    have h0 : O.transpose.transpose * OsH1.Q 0 * O.transpose = J 0 := by
      rw [← std_q, ← h, Matrix.transpose_transpose]
      calc _ = (O * O.transpose) * J 0 * (O * O.transpose) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hO', Matrix.one_mul, Matrix.mul_one]
    obtain ⟨K, hK1, hK2, hK3⟩ := to_prod a ![c 0, 0, 0] _ hK
    refine ⟨![c 0, 0, 0], K, hK1, hK2, ?_⟩
    rw [← hK3]
    funext i j k l
    simp only [Phi, Fin.sum_univ_three, Fin.sum_univ_one, h0]
    simp
  · obtain ⟨K, hK1, hK2, hK3⟩ := to_prod a ![c 0, c 1, 0] _ (complete_two hJ)
    refine ⟨![c 0, c 1, 0], K, hK1, hK2, ?_⟩
    rw [← hK3]
    funext i j k l
    simp [Phi, Fin.sum_univ_two, Fin.sum_univ_three]
  · obtain ⟨K, hK1, hK2, hK3⟩ := to_prod a c J hJ
    exact ⟨c, K, hK1, hK2, hK3⟩

lemma norm0 (a : ℝ) (c : Fin 3 → ℝ) (K : Fin 3 → M4) (hK : Cliff K) :
    Phi a c K = Phi 0 (fun s => c s + a / 3) K := by
  rw [shift hK rfl a (-(a/3)) c]
  congr 1
  · ring
  · funext s; ring

lemma cliff_perm (K : Fin 3 → M4) (hK : Cliff K) (σ : Fin 3 → Fin 3) (hσ : Function.Injective σ)
    (e : Fin 3 → ℝ) (he : ∀ s, e s * e s = 1) : Cliff (fun s => e s • K (σ s)) := by
  refine ⟨fun s => ?_, fun s => ?_, fun s t h => ?_⟩
  · simp [Matrix.transpose_smul, hK.1]
  · simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, hK.2.1]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hK.2.2 _ _ (fun h' => h (hσ h')), smul_neg, mul_comm]

/-- Reorder the triple. -/
lemma reorder (κ κ' : Fin 3 → ℝ) (K : Fin 3 → M4) (hK : Cliff K) (hp : K 0 * K 1 = K 2)
    (hi : Function.Injective κ) (h : ∀ s, κ s = κ' 0 ∨ κ s = κ' 1 ∨ κ s = κ' 2) :
    ∃ K' : Fin 3 → M4, Cliff K' ∧ K' 0 * K' 1 = K' 2 ∧ Phi 0 κ K = Phi 0 κ' K' := by
  have a01 := hK.2.2 0 1 (by decide)
  have p12 : K 1 * K 2 = K 0 := by
    rw [← hp, a01, Matrix.mul_neg, ← Matrix.mul_assoc, hK.2.1]; simp
  have p20 : K 2 * K 0 = K 1 := by
    rw [← hp, a01, Matrix.neg_mul, Matrix.mul_assoc, hK.2.1]; simp
  have p10 : K 1 * K 0 = -K 2 := by rw [hK.2.2 1 0 (by decide), hp]
  have p21 : K 2 * K 1 = -K 0 := by rw [hK.2.2 2 1 (by decide), p12]
  have p02 : K 0 * K 2 = -K 1 := by rw [hK.2.2 0 2 (by decide), p20]
  have n01 : κ 0 ≠ κ 1 := fun h => absurd (hi h) (by decide)
  have n02 : κ 0 ≠ κ 2 := fun h => absurd (hi h) (by decide)
  have n12 : κ 1 ≠ κ 2 := fun h => absurd (hi h) (by decide)
  have fin : ∀ (σ : Fin 3 → Fin 3) (e : Fin 3 → ℝ), Function.Injective σ → (∀ s, e s * e s = 1) →
      (e 0 • K (σ 0)) * (e 1 • K (σ 1)) = e 2 • K (σ 2) → (∀ s, κ' s = κ (σ s)) →
      ∃ K' : Fin 3 → M4, Cliff K' ∧ K' 0 * K' 1 = K' 2 ∧ Phi 0 κ K = Phi 0 κ' K' := by
    intro σ e hσ he hpr hk
    refine ⟨_, cliff_perm K hK σ hσ e he, hpr, ?_⟩
    funext i j k l
    simp only [Phi]
    congr 1
    rw [← Equiv.sum_comp (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ))]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Equiv.ofBijective_apply, hk, Matrix.smul_apply, smul_eq_mul]
    linear_combination (-(κ (σ s)) * (K (σ s) i l * K (σ s) j k - K (σ s) j l * K (σ s) i k -
      2 * (K (σ s) i j * K (σ s) k l))) * he s
  rcases h 0 with h0 | h0 | h0 <;> rcases h 1 with h1 | h1 | h1 <;> rcases h 2 with h2 | h2 | h2 <;>
    first
    | exact absurd (h0.trans h1.symm) n01
    | exact absurd (h0.trans h2.symm) n02
    | exact absurd (h1.trans h2.symm) n12
    | skip
  · refine fin ![0,1,2] ![1,1,1] (by decide) (by intro s; fin_cases s <;> simp) (by simp [hp]) ?_
    intro s; fin_cases s; exacts [h0.symm, h1.symm, h2.symm]
  · refine fin ![0,2,1] ![1,-1,1] (by decide) (by intro s; fin_cases s <;> simp) (by simp [p02]) ?_
    intro s; fin_cases s; exacts [h0.symm, h2.symm, h1.symm]
  · refine fin ![1,0,2] ![1,1,-1] (by decide) (by intro s; fin_cases s <;> simp) (by simp [p10]) ?_
    intro s; fin_cases s; exacts [h1.symm, h0.symm, h2.symm]
  · refine fin ![2,0,1] ![1,1,1] (by decide) (by intro s; fin_cases s <;> simp) (by simp [p20]) ?_
    intro s; fin_cases s; exacts [h2.symm, h0.symm, h1.symm]
  · refine fin ![1,2,0] ![1,1,1] (by decide) (by intro s; fin_cases s <;> simp) (by simp [p12]) ?_
    intro s; fin_cases s; exacts [h1.symm, h2.symm, h0.symm]
  · refine fin ![2,1,0] ![1,1,-1] (by decide) (by intro s; fin_cases s <;> simp) (by simp [p21]) ?_
    intro s; fin_cases s; exacts [h2.symm, h1.symm, h0.symm]

/-- The orthogonal matrix with columns w, K0 w, K1 w, K2 w moves the triple to Q. -/
lemma q_frame (K : Fin 3 → M4) (hK : Cliff K) (hp : K 0 * K 1 = K 2) (w : Fin 4 → ℝ)
    (hw : w ⬝ᵥ w = 1) : ∃ O : M4, O.transpose * O = 1 ∧ (∀ p, O p 0 = w p) ∧
      ∀ s, O.transpose * K s * O = OsH1.Q s := by
  have a01 := hK.2.2 0 1 (by decide)
  have p12 : K 1 * K 2 = K 0 := by
    rw [← hp, a01, Matrix.mul_neg, ← Matrix.mul_assoc, hK.2.1]; simp
  have p20 : K 2 * K 0 = K 1 := by
    rw [← hp, a01, Matrix.neg_mul, Matrix.mul_assoc, hK.2.1]; simp
  have p10 : K 1 * K 0 = -K 2 := by rw [hK.2.2 1 0 (by decide), hp]
  have p21 : K 2 * K 1 = -K 0 := by rw [hK.2.2 2 1 (by decide), p12]
  have p02 : K 0 * K 2 = -K 1 := by rw [hK.2.2 0 2 (by decide), p20]
  let C : M4 := fun j => ![w, K 0 *ᵥ w, K 1 *ᵥ w, K 2 *ᵥ w] j
  have ort : C * C.transpose = 1 := by
    have o := orth hK hw
    have z := fun s => skew_self (hK.1 s) w
    have z' : ∀ s, K s *ᵥ w ⬝ᵥ w = 0 := fun s => by rw [dotProduct_comm]; exact z s
    ext i j
    change C i ⬝ᵥ C j = (1 : M4) i j
    fin_cases i <;> fin_cases j <;> simp [C, hw, o, z, z']
  have hO : C.transpose.transpose * C.transpose = 1 := by rw [Matrix.transpose_transpose, ort]
  refine ⟨C.transpose, hO, fun p => rfl, fun s => ?_⟩
  have e : K s * C.transpose = C.transpose * OsH1.Q s := by
    ext i j
    change (K s *ᵥ C j) i = _
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    change _ = w i * _ + (K 0 *ᵥ w) i * _ + (K 1 *ᵥ w) i * _ + (K 2 *ᵥ w) i * _
    fin_cases s <;> fin_cases j <;>
      simp [C, OsH1.Q, Matrix.mulVec_mulVec, hp, p12, p20, p10, p21, p02, hK.2.1, Matrix.neg_mulVec]
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, hO, Matrix.one_mul]

lemma phi_T (κ : Fin 3 → ℝ) : Phi 0 κ OsH1.Q = OsH1.T κ := by
  funext i j k l
  simp [Phi, OsH1.T]

end OsP

namespace OsP
open scoped BigOperators ContDiff
open Matrix Polynomial
open OMA.R_wp_osserman_conjecture_R2_H2_R1 OMA.S_wp_osserman_conjecture

lemma lf_roots (κ : Fin 3 → ℝ) (y : ℝ) :
    y ∈ (linearFactor (0+3*κ 0) * linearFactor (0+3*κ 1) * linearFactor (0+3*κ 2)).roots ↔
      y = 3 * κ 0 ∨ y = 3 * κ 1 ∨ y = 3 * κ 2 := by
  rw [root_product]; simp

lemma char_cases {κ κ' : Fin 3 → ℝ} {P : Polynomial ℝ}
    (h : P = X * (linearFactor (0+3*κ 0) * linearFactor (0+3*κ 1) * linearFactor (0+3*κ 2)))
    (h' : P = X * (linearFactor (0+3*κ' 0) * linearFactor (0+3*κ' 1) * linearFactor (0+3*κ' 2)))
    (s : Fin 3) : κ s = κ' 0 ∨ κ s = κ' 1 ∨ κ s = κ' 2 := by
  have e := mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℝ)) (h.symm.trans h')
  have : 3 * κ s ∈ (linearFactor (0+3*κ 0) * linearFactor (0+3*κ 1) * linearFactor (0+3*κ 2)).roots := by
    rw [lf_roots]; fin_cases s <;> simp
  rw [e, lf_roots] at this
  rcases this with h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; linarith

lemma simple_inj {κ : Fin 3 → ℝ} {P : Polynomial ℝ}
    (h : P = X * (linearFactor (0+3*κ 0) * linearFactor (0+3*κ 1) * linearFactor (0+3*κ 2)))
    (hs : ¬ ∃ α β : ℝ, P = X * (X - C α)^2 * (X - C β)) : Function.Injective κ := by
  have a01 : κ 0 ≠ κ 1 := fun e => hs ⟨3 * κ 0, 3 * κ 2, by
    rw [h, ← e]; simp only [linearFactor, zero_add]; ring⟩
  have a02 : κ 0 ≠ κ 2 := fun e => hs ⟨3 * κ 0, 3 * κ 1, by
    rw [h, ← e]; simp only [linearFactor, zero_add]; ring⟩
  have a12 : κ 1 ≠ κ 2 := fun e => hs ⟨3 * κ 1, 3 * κ 0, by
    rw [h, ← e]; simp only [linearFactor, zero_add]; ring⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact absurd hij a01 | exact absurd hij a02 | exact absurd hij a12
    | exact absurd hij.symm a01 | exact absurd hij.symm a02 | exact absurd hij.symm a12

/-- Lowered curvature at x. -/
noncomputable def Lw (G : Model 4 → M4) (x : Model 4) : Ten 4 :=
  fun p q r b => ∑ d, G x d b * curvature G x d p q r

lemma e0_eq (E : M4) : E *ᵥ e0 = fun p => E p 0 := by
  funext p; simp [e0]

/-- Normal form at one point, with any chosen first frame vector and any order of the values. -/
lemma point {G : Model 4 → M4} {x : Model 4} {P : Polynomial ℝ}
    (hs : ∀ i j, G x i j = G x j i)
    (hP : ∀ u : Model 4, (∑ i, ∑ j, u i * u j * G x i j) = 1 → (jacobi G x u).charpoly = P)
    (hC : ∃ E : M4, E.transpose * G x * E = 1 ∧
      ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → M4), Cliff J ∧ T4 E (Lw G x) = Phi a c J) :
    (∃ κ : Fin 3 → ℝ, P = X * (linearFactor (0+3*κ 0) * linearFactor (0+3*κ 1) * linearFactor (0+3*κ 2))) ∧
    ∀ κ' : Fin 3 → ℝ, Function.Injective κ' →
      P = X * (linearFactor (0+3*κ' 0) * linearFactor (0+3*κ' 1) * linearFactor (0+3*κ' 2)) →
      (¬ ∃ α β : ℝ, P = X * (X - C α)^2 * (X - C β)) →
      ∀ u : Fin 4 → ℝ, u ⬝ᵥ G x *ᵥ u = 1 → ∃ E : M4, E.transpose * G x * E = 1 ∧
        (∀ p, E p 0 = u p) ∧ T4 E (Lw G x) = OsH1.T κ' := by
  obtain ⟨F, hF, m, a, c, J, hJ, hR⟩ := hC
  obtain ⟨c', K, hK, hp, hc⟩ := to_three a c J hJ
  rw [hc, norm0 a c' K hK] at hR
  generalize (fun s => c' s + a / 3) = κ at hR
  have hFF : F * (F.transpose * G x) = 1 := mul_eq_one_comm.1 hF
  have hpoly : P = X * (linearFactor (0+3*κ 0) * linearFactor (0+3*κ 1) * linearFactor (0+3*κ 2)) := by
    rw [← factored 0 κ K hK, ← hR]
    have he := jacobi_frame hT (E := F) hs (curvature G x) e0
    change (jac (T4 F (Lw G x)) e0) = _ at he
    rw [he, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hFF, Matrix.one_mul]
    exact (hP (WithLp.toLp 2 (F.mulVec e0)) (frame_unit hF e0 e0_unit)).symm
  refine ⟨⟨κ, hpoly⟩, fun κ' hi' h' hsim u hu => ?_⟩
  obtain ⟨K', hK', hp', he⟩ := reorder κ κ' K hK hp (simple_inj hpoly hsim) (char_cases hpoly h')
  have hw : ((F.transpose * G x) *ᵥ u) ⬝ᵥ ((F.transpose * G x) *ᵥ u) = 1 := by
    rw [← hu, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    congr 1
    have Gt : (G x).transpose = G x := by ext i j; exact hs j i
    have : (F.transpose * G x).transpose * (F.transpose * G x) = G x := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Gt, Matrix.mul_assoc, hFF, Matrix.mul_one]
    rw [this]
  obtain ⟨O, hO, hO0, hOK⟩ := q_frame K' hK' hp' _ hw
  refine ⟨F * O, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul]
    calc _ = O.transpose * (F.transpose * G x * F) * O := by noncomm_ring
      _ = 1 := by rw [hF, Matrix.mul_one, hO]
  · intro p
    have : (F * O) p 0 = (F *ᵥ ((F.transpose * G x) *ᵥ u)) p := by
      rw [Matrix.mul_apply]
      simp only [hO0]
      rfl
    rw [this, Matrix.mulVec_mulVec, hFF, Matrix.one_mulVec]
  · rw [T4_comp, hR, he, Phi_frame _ _ _ _ hO]
    simp only [hOK]
    exact phi_T κ'

/-- The Jacobi matrix along the first frame vector is diagonal in the frame. -/
lemma jac_diag {G : Model 4 → M4} {x : Model 4} (hs : ∀ i j, G x i j = G x j i) {E : M4}
    (hE : E.transpose * G x * E = 1) {κ : Fin 3 → ℝ} (hT' : T4 E (Lw G x) = OsH1.T κ) :
    jacobi G x (WithLp.toLp 2 fun p => E p 0) =
      E * Matrix.diagonal ![0, 3 * κ 0, 3 * κ 1, 3 * κ 2] * (E.transpose * G x) := by
  have he := jacobi_frame hT (E := E) hs (curvature G x) e0
  change jac (T4 E (Lw G x)) e0 = E.transpose * G x * jacobi G x (WithLp.toLp 2 (E *ᵥ e0)) * E at he
  rw [e0_eq] at he
  have hEE : E * (E.transpose * G x) = 1 := mul_eq_one_comm.1 hE
  have hd : jac (T4 E (Lw G x)) e0 = Matrix.diagonal ![0, 3 * κ 0, 3 * κ 1, 3 * κ 2] := by
    rw [hT']
    ext l i
    simp only [jac, Matrix.of_apply, e0]
    rw [Finset.sum_eq_single 0 (by intro j _ hj; simp [hj]) (by simp),
      Finset.sum_eq_single 0 (by intro j _ hj; simp [hj]) (by simp)]
    fin_cases l <;> fin_cases i <;> simp [OsH1.T, OsH1.Q, Fin.sum_univ_three] <;> ring
  rw [← hd, he]
  calc _ = (E * (E.transpose * G x)) * jacobi G x (WithLp.toLp 2 fun p => E p 0) *
        (E * (E.transpose * G x)) := by rw [hEE, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Sign changes with product one preserve the normal form. -/
lemma sign_T (κ : Fin 3 → ℝ) (e : Fin 3 → ℝ) (he : ∀ s, e s * e s = 1) (hp : e 0 * e 1 = e 2) :
    T4 (Matrix.diagonal ![1, e 0, e 1, e 2]) (OsH1.T κ) = OsH1.T κ := by
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have p1 : e 1 * e 2 = e 0 := by rw [← hp]; linear_combination e 0 * h1
  have p2 : e 0 * e 2 = e 1 := by rw [← hp]; linear_combination e 1 * h0
  rw [← phi_T, Phi_frame]
  · have : ∀ s, (Matrix.diagonal ![1, e 0, e 1, e 2]).transpose * OsH1.Q s *
        Matrix.diagonal ![1, e 0, e 1, e 2] = e s • OsH1.Q s := by
      intro s
      rw [Matrix.diagonal_transpose]
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [OsH1.Q] <;> linarith
    simp only [this]
    funext i j k l
    simp only [Phi, Matrix.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    linear_combination (κ s * (OsH1.Q s i l * OsH1.Q s j k - OsH1.Q s j l * OsH1.Q s i k -
      2 * (OsH1.Q s i j * OsH1.Q s k l))) * he s
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [he]

end OsP

namespace OsP
open scoped BigOperators ContDiff
open Matrix Polynomial
open OMA.R_wp_osserman_conjecture_R2_H2_R1 OMA.S_wp_osserman_conjecture

def QF (J : Fin 3 → M4) : Prop :=
  (∀ i, (J i).transpose = -J i) ∧ (∀ i, J i * J i = -1) ∧
  (∀ i j, i ≠ j → J i * J j = -(J j * J i)) ∧
  (∀ i, J i * J (OsH1.nx i) = J (OsH1.nx (OsH1.nx i)))

lemma q_qf : QF OsH1.Q := by
  refine ⟨q_cliff.1, q_cliff.2.1, q_cliff.2.2, fun i => ?_⟩
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [OsH1.Q, OsH1.nx, Matrix.mul_apply, Fin.sum_univ_four]

def Goal : Prop := ∃ W : Set (Model 4), W.Nonempty ∧
      ∃ (μ : Fin 3 → ℝ) (J : Model 4 → Fin 3 → M4)
        (b : Model 4 → (Fin 4 → ℝ)) (S : Model 4 → M4),
        Function.Injective μ ∧
        (∀ x ∈ W, QF (J x) ∧ ∀ i, OsH1.ce μ (J x) (b x) (S x) i) ∧
        ((∃ q : ℝ, ∀ x ∈ W, b x ⬝ᵥ b x = q) →
          ∀ x ∈ W, ∀ u : Fin 4 → ℝ, S x *ᵥ u ⬝ᵥ b x = 0)

variable {G : Model 4 → M4} {U : Set (Model 4)}

lemma finish (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j))
    {κ : Fin 3 → ℝ} (hi : Function.Injective κ) {W : Set (Model 4)} (hW : IsOpen W) (hWU : W ⊆ U)
    (hne : W.Nonempty) (E : Model 4 → M4) (sE : OsG.Sm E W)
    (hE : ∀ x ∈ W, (E x).transpose * G x * E x = 1)
    (hT' : ∀ x ∈ W, T4 (E x) (Lw G x) = OsH1.T κ) : Goal := by
  have C := OsG.cartan_of_frame h hW hWU κ E sE hE (fun x hx i j k l =>
    congrFun (congrFun (congrFun (congrFun (hT' x hx) i) j) k) l)
  have hg : ∀ s, OsH1.g κ s ≠ 0 := by
    intro s h0
    have := hi (sub_eq_zero.1 h0)
    revert this
    fin_cases s <;> decide
  refine ⟨W, hne, OsH1.mu κ, fun _ => OsH1.Q, _, _, ?_, fun x hx => ⟨q_qf, fun i => OsG.core C hg hx i⟩,
    fun hq x hx u => OsG.norm_step C hq hx u⟩
  intro a b hab
  apply hi
  simp only [OsH1.mu] at hab
  linarith

lemma curv_smooth (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (a i j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => curvature G x a i j k) U := by
  unfold curvature
  exact ((cd_smooth h.1 (loc_chr_smooth h a j k) i).sub (cd_smooth h.1 (loc_chr_smooth h a i k) j)).add
    (ContDiffOn.sum fun b _ => ((loc_chr_smooth h a i b).mul (loc_chr_smooth h b j k)).sub
      ((loc_chr_smooth h a j b).mul (loc_chr_smooth h b i k)))

noncomputable def u0 (G : Model 4 → M4) (x : Model 4) : Fin 4 → ℝ :=
  fun p => (Pi.single 0 1 : Fin 4 → ℝ) p / √(G x 0 0)

/-- Spectral projection times a constant. -/
noncomputable def Pj (κ : Fin 3 → ℝ) (G : Model 4 → M4) (s : Fin 3) (x : Model 4) : M4 :=
  (jacobi G x (WithLp.toLp 2 (u0 G x)) - (3 * κ (s+1)) • 1) *
    ((jacobi G x (WithLp.toLp 2 (u0 G x)) - (3 * κ (s+1+1)) • 1) * (1 - vecMulVec (u0 G x) (u0 G x) * G x))

noncomputable def cf (κ : Fin 3 → ℝ) (s : Fin 3) : ℝ := (3 * κ s - 3 * κ (s+1)) * (3 * κ s - 3 * κ (s+1+1))

lemma pj_eq {κ : Fin 3 → ℝ} {x : Model 4} (hs : ∀ i j, G x i j = G x j i) {E : M4}
    (hE : E.transpose * G x * E = 1) (hu : ∀ p, E p 0 = u0 G x p) (hT' : T4 E (Lw G x) = OsH1.T κ)
    (s : Fin 3) (p q : Fin 4) : Pj κ G s x p q = cf κ s * (E.transpose * G x) s.succ q * E p s.succ := by
  have hEE : E * (E.transpose * G x) = 1 := mul_eq_one_comm.1 hE
  have hj := jac_diag hs hE hT'
  have hu' : u0 G x = fun p => E p 0 := funext fun p => (hu p).symm
  rw [← hu'] at hj
  have d1 : ∀ c : ℝ, (c • (1 : M4)) = E * Matrix.diagonal (fun _ => c) * (E.transpose * G x) := by
    intro c
    have : Matrix.diagonal (fun _ : Fin 4 => c) = c • (1 : M4) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hEE]
  have d2 : vecMulVec (u0 G x) (u0 G x) * G x =
      E * Matrix.diagonal ![1,0,0,0] * (E.transpose * G x) := by
    rw [← Matrix.mul_assoc]
    congr 1
    ext a b
    rw [hu', vecMulVec_apply, Matrix.mul_apply]
    simp [Matrix.mul_diagonal, Fin.sum_univ_four]
  have mm : ∀ a b : Fin 4 → ℝ, E * Matrix.diagonal a * (E.transpose * G x) *
      (E * Matrix.diagonal b * (E.transpose * G x)) =
      E * Matrix.diagonal (fun i => a i * b i) * (E.transpose * G x) := by
    intro a b
    rw [← Matrix.diagonal_mul_diagonal]
    calc _ = E * Matrix.diagonal a * (E.transpose * G x * E) * Matrix.diagonal b * (E.transpose * G x) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have ms : ∀ a b : Fin 4 → ℝ, E * Matrix.diagonal a * (E.transpose * G x) -
      E * Matrix.diagonal b * (E.transpose * G x) =
      E * Matrix.diagonal (fun i => a i - b i) * (E.transpose * G x) := by
    intro a b
    rw [← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]
  have d3 : (1 : M4) = E * Matrix.diagonal (fun _ => (1:ℝ)) * (E.transpose * G x) := by
    rw [← d1 1, one_smul]
  unfold Pj
  rw [hj, d2, d1, d1]
  conv_lhs => rw [d3]
  rw [ms, ms, ms, mm, mm]
  generalize E.transpose * G x = H
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_diagonal]
  fin_cases s <;> simp [cf] <;> ring

end OsP

namespace OsP
open scoped BigOperators ContDiff
open Matrix Polynomial
open OMA.R_wp_osserman_conjecture_R2_H2_R1 OMA.S_wp_osserman_conjecture

variable {G : Model 4 → M4} {U : Set (Model 4)}

/-- Entry p of the normalized s-th eigenvector. -/
noncomputable def nr (κ : Fin 3 → ℝ) (G : Model 4 → M4) (qq : Fin 3 → Fin 4) (s : Fin 3) (x : Model 4) : ℝ :=
  ∑ a, ∑ b, Pj κ G s x a (qq s) * G x a b * Pj κ G s x b (qq s)

noncomputable def E1 (κ : Fin 3 → ℝ) (G : Model 4 → M4) (qq : Fin 3 → Fin 4) (x : Model 4) : M4 :=
  Matrix.of fun p j => (Fin.cons (u0 G x p) (fun s : Fin 3 => Pj κ G s x p (qq s) / √(nr κ G qq s x)) : Fin 4 → ℝ) j

lemma g00 (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model 4} (hx : x ∈ U) :
    0 < G x 0 0 := by
  have := h.2.2.2 x hx (Pi.single 0 1) (by
    intro h0; have := congrFun h0 0; simp at this)
  simpa [Pi.single_apply] using this

lemma u0_unit (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model 4} (hx : x ∈ U) :
    u0 G x ⬝ᵥ G x *ᵥ u0 G x = 1 := by
  have hp := g00 h hx
  have hs := Real.mul_self_sqrt hp.le
  have hn : √(G x 0 0) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  simp [u0, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  field_simp
  linarith

lemma u0_smooth (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (p : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => u0 G x p) U := by
  unfold u0
  exact contDiffOn_const.div ((h.2.1 0 0).sqrt fun x hx => (g00 h hx).ne')
    fun x hx => (Real.sqrt_pos.2 (g00 h hx)).ne'

lemma pj_smooth (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (κ : Fin 3 → ℝ) (s : Fin 3) :
    OsG.Sm (Pj κ G s) U := by
  have hc : ∀ M : M4, OsG.Sm (fun _ => M) U := fun M i j => contDiffOn_const
  have hj : OsG.Sm (fun x => jacobi G x (WithLp.toLp 2 (u0 G x))) U := by
    intro a i
    unfold jacobi
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
      ((u0_smooth h j).mul (u0_smooth h k)).mul (curv_smooth h a i j k)
  have hv : OsG.Sm (fun x => vecMulVec (u0 G x) (u0 G x)) U := by
    intro a b
    simp only [vecMulVec_apply]
    exact (u0_smooth h a).mul (u0_smooth h b)
  have hG : OsG.Sm G U := h.2.1
  exact (hj.sub (hc _)).mul ((hj.sub (hc _)).mul ((hc 1).sub (hv.mul hG)))

lemma nr_smooth (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (κ : Fin 3 → ℝ)
    (qq : Fin 3 → Fin 4) (s : Fin 3) : ContDiffOn ℝ ∞ (nr κ G qq s) U := by
  unfold nr
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    ((pj_smooth h κ s a _).mul (h.2.1 a b)).mul (pj_smooth h κ s b _)

/-- The norm of the projected vector. -/
lemma nr_eq {κ : Fin 3 → ℝ} {x : Model 4} (hs : ∀ i j, G x i j = G x j i) {E : M4}
    (hE : E.transpose * G x * E = 1) (hu : ∀ p, E p 0 = u0 G x p) (hT' : T4 E (Lw G x) = OsH1.T κ)
    (qq : Fin 3 → Fin 4) (s : Fin 3) :
    nr κ G qq s x = (cf κ s * (E.transpose * G x) s.succ (qq s)) * (cf κ s * (E.transpose * G x) s.succ (qq s)) := by
  unfold nr
  simp only [pj_eq hs hE hu hT']
  generalize cf κ s * (E.transpose * G x) s.succ (qq s) = t
  have h1 := congrFun (congrFun hE s.succ) s.succ
  rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h1
  rw [Finset.sum_comm] at h1
  rw [← mul_one (t * t), ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma E1_eq {κ : Fin 3 → ℝ} {x : Model 4} (hs : ∀ i j, G x i j = G x j i) {E : M4}
    (hE : E.transpose * G x * E = 1) (hu : ∀ p, E p 0 = u0 G x p) (hT' : T4 E (Lw G x) = OsH1.T κ)
    (qq : Fin 3 → Fin 4) (hn : ∀ s, 0 < nr κ G qq s x) :
    ∃ e : Fin 3 → ℝ, (∀ s, e s * e s = 1) ∧ E1 κ G qq x = E * Matrix.diagonal ![1, e 0, e 1, e 2] := by
  refine ⟨fun s => (cf κ s * (E.transpose * G x) s.succ (qq s)) / √(nr κ G qq s x), fun s => ?_, ?_⟩
  · rw [div_mul_div_comm, Real.mul_self_sqrt (hn s).le, ← nr_eq hs hE hu hT' qq s, div_self (hn s).ne']
  · ext p j
    rw [Matrix.mul_diagonal]
    unfold E1
    rw [Matrix.of_apply]
    simp only [pj_eq hs hE hu hT']
    fin_cases j
    · simp [hu]
    · change cf κ 0 * (E.transpose * G x) (Fin.succ 0) (qq 0) * E p 1 / √(nr κ G qq 0 x) = E p 1 * (_ / _)
      ring
    · change cf κ 1 * (E.transpose * G x) (Fin.succ 1) (qq 1) * E p 2 / √(nr κ G qq 1 x) = E p 2 * (_ / _)
      ring
    · change cf κ 2 * (E.transpose * G x) (Fin.succ 2) (qq 2) * E p 3 / √(nr κ G qq 2 x) = E p 3 * (_ / _)
      ring

theorem goal (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (hne : U.Nonempty)
    {κ : Fin 3 → ℝ} (hi : Function.Injective κ)
    (hF : ∀ x ∈ U, ∃ E : M4, E.transpose * G x * E = 1 ∧ (∀ p, E p 0 = u0 G x p) ∧
      T4 E (Lw G x) = OsH1.T κ) : Goal := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hcf : ∀ s, cf κ s ≠ 0 := by
    intro s
    refine mul_ne_zero (fun h0 => ?_) (fun h0 => ?_)
    · have := hi (show κ s = κ (s+1) by linarith)
      revert this; fin_cases s <;> decide
    · have := hi (show κ s = κ (s+1+1) by linarith)
      revert this; fin_cases s <;> decide
  obtain ⟨F, hF1, hF2, hF3⟩ := hF x₀ hx₀
  have hq : ∀ s : Fin 3, ∃ q, (F.transpose * G x₀) s.succ q ≠ 0 := by
    intro s
    by_contra! h0
    have := congrFun (congrFun hF1 s.succ) s.succ
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at this
    simp [h0] at this
  choose qq hqq using hq
  let W0 : Set (Model 4) := {x | x ∈ U ∧ ∀ s, 0 < nr κ G qq s x}
  have hW0U : W0 ⊆ U := fun x hx => hx.1
  have hW0 : IsOpen W0 := by
    have e : W0 = ⋂ s, (U ∩ (nr κ G qq s) ⁻¹' Set.Ioi 0) := by
      ext x
      simp only [W0, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
      exact ⟨fun hx s => ⟨hx.1, hx.2 s⟩, fun hx => ⟨(hx 0).1, fun s => (hx s).2⟩⟩
    rw [e]
    exact isOpen_iInter_of_finite fun s => (nr_smooth h κ qq s).continuousOn.isOpen_inter_preimage h.1 isOpen_Ioi
  have hx0 : x₀ ∈ W0 := by
    refine ⟨hx₀, fun s => ?_⟩
    rw [nr_eq (h.2.2.1 x₀) hF1 hF2 hF3]
    exact mul_self_pos.2 (mul_ne_zero (hcf s) (hqq s))
  have sE : OsG.Sm (E1 κ G qq) W0 := by
    intro p j
    unfold E1
    simp only [Matrix.of_apply]
    refine Fin.cases ?_ (fun s => ?_) j
    · simp only [Fin.cons_zero]
      exact (u0_smooth h p).mono hW0U
    · simp only [Fin.cons_succ]
      exact ((pj_smooth h κ s p _).mono hW0U).div (((nr_smooth h κ qq s).mono hW0U).sqrt
        fun x hx => (hx.2 s).ne') fun x hx => (Real.sqrt_pos.2 (hx.2 s)).ne'
  have str : ∀ x ∈ W0, ∃ E : M4, E.transpose * G x * E = 1 ∧ T4 E (Lw G x) = OsH1.T κ ∧
      ∃ e : Fin 3 → ℝ, (∀ s, e s * e s = 1) ∧ E1 κ G qq x = E * Matrix.diagonal ![1, e 0, e 1, e 2] := by
    intro x hx
    obtain ⟨E, hE1, hE2, hE3⟩ := hF x hx.1
    exact ⟨E, hE1, hE3, E1_eq (h.2.2.1 x) hE1 hE2 hE3 qq hx.2⟩
  have ortd : ∀ (g E : M4) (e : Fin 3 → ℝ), E.transpose * g * E = 1 → (∀ s, e s * e s = 1) →
      (E * Matrix.diagonal ![1, e 0, e 1, e 2]).transpose * g * (E * Matrix.diagonal ![1, e 0, e 1, e 2]) = 1 := by
    intro g E e hE he
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc _ = Matrix.diagonal ![1, e 0, e 1, e 2] * (E.transpose * g * E) * Matrix.diagonal ![1, e 0, e 1, e 2] := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hE, Matrix.mul_one, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext i
        fin_cases i <;> simp [he]
  let W1 : Set (Model 4) := {x | x ∈ W0 ∧ T4 (E1 κ G qq x) (Lw G x) ≠ OsH1.T κ}
  by_cases hW1 : W1.Nonempty
  · have oW1 : IsOpen W1 := by
      have e : W1 = ⋃ i, ⋃ j, ⋃ k, ⋃ l, (W0 ∩ (fun x => T4 (E1 κ G qq x) (Lw G x) i j k l) ⁻¹' {OsH1.T κ i j k l}ᶜ) := by
        ext x
        simp only [W1, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_compl_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          by_contra! h3
          exact h2 (funext fun i => funext fun j => funext fun k => funext fun l => h3 i j k l h1)
        · rintro ⟨i, j, k, l, h1, h2⟩
          exact ⟨h1, fun h3 => h2 (by rw [h3])⟩
      rw [e]
      refine isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun k => isOpen_iUnion fun l => ?_
      refine ContinuousOn.isOpen_inter_preimage (ContDiffOn.continuousOn (𝕜 := ℝ) (n := ∞) ?_) hW0
        isOpen_compl_singleton
      unfold T4 Lw
      exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ => ContDiffOn.sum fun r _ =>
        ContDiffOn.sum fun b _ => ((((sE p i).mul (sE q j)).mul (sE r k)).mul (sE b l)).mul
          (ContDiffOn.sum fun d _ => ((h.2.1 d b).mono hW0U).mul ((curv_smooth h d p q r).mono hW0U))
    have hdd : ∀ e : Fin 3 → ℝ, Matrix.diagonal ![1, e 0, e 1, e 2] * Matrix.diagonal ![1, 1, 1, -1] =
        Matrix.diagonal ![1, (![e 0, e 1, -e 2] : Fin 3 → ℝ) 0, (![e 0, e 1, -e 2] : Fin 3 → ℝ) 1,
          (![e 0, e 1, -e 2] : Fin 3 → ℝ) 2] := by
      intro e
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      fin_cases i <;> simp
    have hsq : ∀ e : Fin 3 → ℝ, (∀ s, e s * e s = 1) →
        ∀ s, (![e 0, e 1, -e 2] : Fin 3 → ℝ) s * (![e 0, e 1, -e 2] : Fin 3 → ℝ) s = 1 := by
      intro e he s
      fin_cases s <;> simp [he]
    refine finish h hi oW1 (fun x hx => hx.1.1) hW1 (fun x => E1 κ G qq x * Matrix.diagonal ![1, 1, 1, -1])
      ?_ ?_ ?_
    · exact (sE.mono fun x hx => hx.1).mul fun i j => contDiffOn_const
    · intro x hx
      obtain ⟨E, hE1, hE2, e, he, hE3⟩ := str x hx.1
      rw [hE3, Matrix.mul_assoc E, hdd]
      exact ortd _ _ _ hE1 (hsq e he)
    · intro x hx
      obtain ⟨E, hE1, hE2, e, he, hE3⟩ := str x hx.1
      have hx2 := hx.2
      rw [hE3, T4_comp, hE2] at hx2
      have hne' : e 0 * e 1 ≠ e 2 := fun h' => hx2 (sign_T κ e he h')
      have hm : e 0 * e 1 = -e 2 := by
        have h1 : (e 0 * e 1 - e 2) * (e 0 * e 1 + e 2) = 0 := by
          linear_combination (e 1 * e 1) * he 0 + he 1 - he 2
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact absurd (sub_eq_zero.1 h2) hne'
        · linarith
      rw [hE3, Matrix.mul_assoc E, hdd, T4_comp, hE2]
      exact sign_T κ _ (hsq e he) (by simpa using hm)
  · refine finish h hi hW0 hW0U ⟨x₀, hx0⟩ (E1 κ G qq) sE ?_ ?_
    · intro x hx
      obtain ⟨E, hE1, hE2, e, he, hE3⟩ := str x hx
      rw [hE3]
      exact ortd _ _ _ hE1 he
    · intro x hx
      by_contra h0
      exact hW1 ⟨x, hx, h0⟩

theorem solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro U G P hU hne hg hs hp hP hC hsim
  have h := And.intro hU (And.intro hg (And.intro hs hp))
  have pt := fun x (hx : x ∈ U) => point (x := x) (hs x) (hP x hx) (by
    obtain ⟨E, hE, m, a, c, J, h1, h2, h3, h4⟩ := hC x hx
    exact ⟨E, hE, m, a, c, J, ⟨h1, h2, h3⟩, funext fun i => funext fun j => funext fun k => funext fun l => h4 i j k l⟩)
  obtain ⟨κ, hκ⟩ := (pt _ hne.some_mem).1
  have hi := simple_inj hκ hsim
  exact goal h hne hi fun x hx => (pt x hx).2 κ hi hκ hsim _ (u0_unit h hx)

end OsP


end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1.H1 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H3_R1_H1.OsP.solution
