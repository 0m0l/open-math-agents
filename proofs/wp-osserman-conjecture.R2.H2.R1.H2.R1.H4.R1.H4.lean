import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H4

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

private def e0 : Fin 4 → ℝ := Pi.single 0 1

private lemma e0_unit : e0 ⬝ᵥ e0 = 1 := by simp [e0]

private lemma j_isometry {J : Matrix (Fin 4) (Fin 4) ℝ} (hs : J.transpose = -J)
    (hj : J * J = -1) (u v : Fin 4 → ℝ) : J *ᵥ u ⬝ᵥ J *ᵥ v = u ⬝ᵥ v := by
  rw [skew_dot hs, Matrix.mulVec_mulVec, hj, Matrix.neg_mulVec, Matrix.one_mulVec,
    dotProduct_neg, neg_neg]

private lemma perpendicular (u v : Fin 4 → ℝ) :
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

private def stdJ : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then -1 else 0

private def spaceForm : Ten 4 := fun i j k l =>
  (if i = l then 1 else 0) * (if j = k then 1 else 0) -
    (if j = l then 1 else 0) * (if i = k then 1 else 0)

private def twist : Ten 4 := fun i j k l =>
  stdJ i l * stdJ j k - stdJ j l * stdJ i k -
    2 * (stdJ i j * stdJ k l)

private def normal (a c : ℝ) : Ten 4 := fun i j k l =>
  a * spaceForm i j k l + c * twist i j k l

private lemma j_frame (J : Matrix (Fin 4) (Fin 4) ℝ) (hs : J.transpose = -J)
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

private lemma complete_two {J : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ} (h : Cliff J) :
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

private noncomputable def linearFactor (t : ℝ) : Polynomial ℝ := X - C t

private lemma factored (a : ℝ) (c : Fin 3 → ℝ) (J : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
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

private lemma root_product (x y z : ℝ) :
    (linearFactor x * linearFactor y * linearFactor z).roots = {x,y,z} := by
  have hn (r : ℝ) : linearFactor r ≠ 0 := Polynomial.X_sub_C_ne_zero r
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hn _) (hn _)) (hn _)),
    Polynomial.roots_mul (mul_ne_zero (hn _) (hn _))]
  simp only [linearFactor, Polynomial.roots_X_sub_C]
  ac_rfl

private lemma repeated (a : ℝ) (c : Fin 3 → ℝ)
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

private lemma single_mode {m : ℕ} (a : ℝ) (c : Fin m → ℝ)
    (J : Fin m → Matrix (Fin 4) (Fin 4) ℝ) (hJ : Cliff J)
    (t : Fin m) (hz : ∀ s, s ≠ t → c s = 0) :
    ∃ O : Matrix (Fin 4) (Fin 4) ℝ, O.transpose * O = 1 ∧
      ∃ b d : ℝ, T4 O (Phi a c J) = normal b d := by
  obtain ⟨O, hO, hJO⟩ := j_frame (J t) (hJ.1 t) (hJ.2.1 t)
  refine ⟨O, hO, a, c t, ?_⟩
  rw [Phi_frame a c J O hO]
  funext i j k l
  simp only [Phi, normal, spaceForm, twist]
  congr 1
  rw [Finset.sum_eq_single t]
  · rw [hJO]
  · intro s _ hs
    rw [hz s hs, zero_mul]
  · simp

private lemma triple_mode (a : ℝ) (c : Fin 3 → ℝ)
    (J : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (hJ : Cliff J)
    (hP : ∃ α β : ℝ, (jac (Phi a c J) e0).charpoly = X * (X - C α)^2 * (X - C β)) :
    ∃ O : Matrix (Fin 4) (Fin 4) ℝ, O.transpose * O = 1 ∧
      ∃ b d : ℝ, T4 O (Phi a c J) = normal b d := by
  obtain ⟨t, e, he⟩ : ∃ (t : Fin 3) (e : ℝ), ∀ s, s ≠ t → c s = e := by
    rcases repeated a c J hJ hP with h | h | h
    · refine ⟨2, c 0, ?_⟩
      intro s hs
      fin_cases s
      · rfl
      · exact h.symm
      · exact False.elim (hs rfl)
    · refine ⟨1, c 0, ?_⟩
      intro s hs
      fin_cases s
      · rfl
      · exact False.elim (hs rfl)
      · exact h.symm
    · refine ⟨0, c 1, ?_⟩
      intro s hs
      fin_cases s
      · exact False.elim (hs rfl)
      · rfl
      · exact h.symm
  rw [shift hJ rfl a e c]
  exact single_mode (a+3*e) (fun s => c s-e) J hJ t
    (fun s hs => sub_eq_zero.mpr (he s hs))

theorem solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1.H4 := by
  intro R m a c J hsk hsq hac hR hp
  have hJ : Cliff J := ⟨hsk, hsq, hac⟩
  have h : R = Phi a c J := by
    funext i j k l
    exact hR i j k l
  have hp' : ∃ α β : ℝ, (jac (Phi a c J) e0).charpoly =
      X * (X - C α)^2 * (X - C β) := by
    rw [← h]
    exact hp e0 e0_unit
  subst R
  have hm := card_le hJ e0_unit
  have hm' : m ≤ 3 := by omega
  change ∃ O : Matrix (Fin 4) (Fin 4) ℝ, O.transpose * O = 1 ∧
      ∃ b d : ℝ, T4 O (Phi a c J) = normal b d
  interval_cases m
  · refine ⟨1, by simp, a, 0, ?_⟩
    rw [Phi_frame _ _ _ _ (by simp)]
    funext i j k l
    simp [Phi, normal, spaceForm]
  · exact single_mode a c J hJ 0 (fun s hs => False.elim (hs (Subsingleton.elim s 0)))
  · let K : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := ![J 0, J 1, J 0 * J 1]
    let c' : Fin 3 → ℝ := ![c 0, c 1, 0]
    have hK : Cliff K := complete_two hJ
    have he : Phi a c J = Phi a c' K := by
      funext i j k l
      simp [Phi, c', K, Fin.sum_univ_two, Fin.sum_univ_three]
    rw [he] at hp' ⊢
    exact triple_mode a c' K hK hp'
  · exact triple_mode a c J hJ hp'

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1.H4 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H4.solution
