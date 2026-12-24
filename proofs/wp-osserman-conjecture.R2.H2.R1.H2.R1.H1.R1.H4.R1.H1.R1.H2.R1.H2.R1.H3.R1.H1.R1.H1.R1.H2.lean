import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-
For m = 2, 4, 5, 6 mod 8 every real module over the Clifford algebra with m negative generators extends to
m + 1 generators.
m = 2 mod 8: the product of all generators is the new generator.
m = 4, 5, 6 mod 8: average over the group of generator products. In the space of matrices that anticommute
with all generators, dim (symmetric) - dim (skew) = trace * Re((1 - i) (1 + i)^m) / 2^m, which is negative.
So there is a nonzero skew matrix Y. Reduce its rank until Y^3 = -t Y, split off its image, and repeat.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2
namespace Cl
open Matrix
section
variable {d : ℕ}

noncomputable def san (J : Matrix (Fin d) (Fin d) ℝ) (L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun X := J * L X * J
  map_add' X Y := by rw [map_add, mul_add, add_mul]
  map_smul' r X := by rw [map_smul, RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

noncomputable def EO (J : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ →
    (Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ) × (Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
  | 0 => (LinearMap.id, 0)
  | k + 1 => ((EO J k).1 + san (J k) (EO J k).2, (EO J k).2 + san (J k) (EO J k).1)

lemma e0 (J : ℕ → Matrix (Fin d) (Fin d) ℝ) (X) : (EO J 0).1 X = X := rfl
lemma o0 (J : ℕ → Matrix (Fin d) (Fin d) ℝ) (X) : (EO J 0).2 X = 0 := rfl
lemma e1 (J : ℕ → Matrix (Fin d) (Fin d) ℝ) (k) (X) :
    (EO J (k + 1)).1 X = (EO J k).1 X + J k * (EO J k).2 X * J k := rfl
lemma o1 (J : ℕ → Matrix (Fin d) (Fin d) ℝ) (k) (X) :
    (EO J (k + 1)).2 X = (EO J k).2 X + J k * (EO J k).1 X * J k := rfl

variable {m : ℕ} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} (hs : ∀ i < m, (J i)ᵀ = -J i) (hq : ∀ i < m, J i * J i = -1)
  (ha : ∀ i < m, ∀ j < m, i ≠ j → J i * J j = -(J j * J i))

include ha in
lemma left (k : ℕ) (hk : k ≤ m) (j : ℕ) (hj : j < m) (hkj : k ≤ j) (X) :
    (EO J k).1 (J j * X) = J j * (EO J k).1 X ∧ (EO J k).2 (J j * X) = -(J j * (EO J k).2 X) := by
  induction k with
  | zero => simp [e0, o0]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
    have h := ha j hj k (by omega) (by omega)
    constructor
    · rw [e1, e1, h1, h2, mul_add]
      have : J j * (J k * (EO J k).2 X * J k) = (J j * J k) * (EO J k).2 X * J k := by simp only [mul_assoc]
      rw [this, h]; simp only [mul_neg, neg_mul, mul_assoc]
    · rw [o1, o1, h1, h2, mul_add]
      have : J j * (J k * (EO J k).1 X * J k) = (J j * J k) * (EO J k).1 X * J k := by simp only [mul_assoc]
      rw [this, h]; simp only [mul_neg, neg_mul, mul_assoc, neg_add, neg_neg]

include ha in
lemma right (k : ℕ) (hk : k ≤ m) (j : ℕ) (hj : j < m) (hkj : k ≤ j) (X) :
    (EO J k).1 (X * J j) = (EO J k).1 X * J j ∧ (EO J k).2 (X * J j) = -((EO J k).2 X * J j) := by
  induction k with
  | zero => simp [e0, o0]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
    have h := ha k (by omega) j hj (by omega)
    constructor
    · rw [e1, e1, h1, h2, add_mul]
      have : J k * (EO J k).2 X * J k * J j = J k * (EO J k).2 X * (J k * J j) := by simp only [mul_assoc]
      rw [this, h]; simp only [mul_neg, neg_mul, mul_assoc]
    · rw [o1, o1, h1, h2, add_mul]
      have : J k * (EO J k).1 X * J k * J j = J k * (EO J k).1 X * (J k * J j) := by simp only [mul_assoc]
      rw [this, h]; simp only [mul_neg, neg_mul, mul_assoc, neg_add, neg_neg]

lemma pp (p : Matrix (Fin d) (Fin d) ℝ) (hp : ∀ i < m, J i * p = p * J i) (k : ℕ) (hk : k ≤ m) (X) :
    (EO J k).1 (p * X * p) = p * (EO J k).1 X * p ∧ (EO J k).2 (p * X * p) = p * (EO J k).2 X * p := by
  induction k with
  | zero => simp [e0, o0]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h := hp k (by omega)
    have key : ∀ Z, J k * (p * Z * p) * J k = p * (J k * Z * J k) * p := fun Z => by
      calc _ = (J k * p) * Z * (p * J k) := by simp only [mul_assoc]
        _ = (p * J k) * Z * (J k * p) := by rw [h]
        _ = _ := by simp only [mul_assoc]
    constructor
    · rw [e1, e1, h1, h2, key, mul_add, add_mul]
    · rw [o1, o1, h1, h2, key, mul_add, add_mul]

include hs in
lemma tran (k : ℕ) (hk : k ≤ m) (X) :
    ((EO J k).1 X)ᵀ = (EO J k).1 Xᵀ ∧ ((EO J k).2 X)ᵀ = (EO J k).2 Xᵀ := by
  induction k with
  | zero => simp [e0, o0]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h := hs k (by omega)
    constructor
    · rw [e1, e1, transpose_add, transpose_mul, transpose_mul, h, h1, h2]; simp [mul_assoc]
    · rw [o1, o1, transpose_add, transpose_mul, transpose_mul, h, h1, h2]; simp [mul_assoc]

noncomputable def A (J : ℕ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) := (EO J k).1 X + (EO J k).2 X

lemma A1 (k X) : A J (k + 1) X = A J k X + J k * A J k X * J k := by
  simp only [A, e1, o1, mul_add, add_mul]; abel

include hq ha in
lemma inv (k : ℕ) (hk : k ≤ m) (X) (i : ℕ) (hi : i < k) : J i * A J k X * J i = A J k X := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [A1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · have h1 := ih (by omega) h
      have h2 := ha i (by omega) k (by omega) (by omega)
      rw [mul_add, add_mul, h1]
      congr 1
      calc _ = (J i * J k) * A J k X * (J k * J i) := by simp only [mul_assoc]
        _ = (J k * J i) * A J k X * (J i * J k) := by
          rw [h2]; simp only [neg_mul, mul_neg, neg_neg]
        _ = J k * (J i * A J k X * J i) * J k := by simp only [mul_assoc]
        _ = _ := by rw [h1]
    · have h2 := hq i (by omega)
      rw [mul_add, add_mul, add_comm]
      congr 1
      calc _ = (J i * J i) * A J i X * (J i * J i) := by simp only [mul_assoc]
        _ = _ := by rw [h2]; simp

include hs hq ha in
lemma pos (k : ℕ) (hk : k ≤ m) (X) : 0 ≤ trace (Xᵀ * A J k X) := by
  induction k generalizing X with
  | zero =>
    simp only [A, e0, o0, add_zero, trace, diag, mul_apply, transpose_apply]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  | succ k ih =>
    have h := ih (by omega) (X + J k * X * J k)
    have h1 : A J k (J k * X * J k) = J k * A J k X * J k := by
      obtain ⟨a1, a2⟩ := right ha k (by omega) k (by omega) le_rfl (J k * X)
      obtain ⟨b1, b2⟩ := left ha k (by omega) k (by omega) le_rfl X
      simp only [A, a1, a2, b1, b2, mul_add, add_mul, neg_mul, neg_neg]
    have h2 : A J k (X + J k * X * J k) = A J k X + J k * A J k X * J k := by
      rw [← h1]; simp only [A, map_add]; abel
    have hsk := hs k (by omega)
    have hqk := hq k (by omega)
    have h3 : trace ((J k * X * J k)ᵀ * A J k X) = trace (Xᵀ * (J k * A J k X * J k)) := by
      rw [transpose_mul, transpose_mul, hsk]
      rw [show -J k * (Xᵀ * -J k) * A J k X = J k * (Xᵀ * J k * A J k X) by simp [mul_assoc], trace_mul_comm]
      simp only [mul_assoc]
    have h4 : trace ((J k * X * J k)ᵀ * (J k * A J k X * J k)) = trace (Xᵀ * A J k X) := by
      rw [transpose_mul, transpose_mul, hsk]
      rw [show -J k * (Xᵀ * -J k) * (J k * A J k X * J k) = J k * (Xᵀ * (J k * J k) * A J k X * J k) by simp [mul_assoc],
        trace_mul_comm, hqk]
      rw [show Xᵀ * -1 * A J k X * J k * J k = -(Xᵀ * A J k X * (J k * J k)) by simp [mul_assoc], hqk]
      simp
    rw [A1, mul_add, trace_add]
    rw [h2, transpose_add, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, h3, h4] at h
    linarith

noncomputable def tau (p : Matrix (Fin d) (Fin d) ℝ) (L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ k, ∑ l, L (p * single l k 1 * p) k l

lemma tau_step (p K : Matrix (Fin d) (Fin d) ℝ) (L) (s : ℝ) (hp : K * p = p * K) (hK : K * Kᵀ = 1)
    (hL : ∀ X, K * L X = s • L (K * X)) : tau p (san K L) = s * tau p L := by
  have key : ∀ n k : Fin d, ∑ l, K n l • L (K * (p * single l k 1 * p)) = L (p * single n k 1 * p) := by
    intro n k
    have h1 : ∑ l, K n l • (single l k 1 : Matrix (Fin d) (Fin d) ℝ) = Kᵀ * single n k 1 := by
      ext i j
      rw [Matrix.sum_apply]
      by_cases hj : k = j
      · subst hj
        simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_ite_eq]
      · simp [Matrix.mul_apply, Matrix.single_apply, hj]
    calc _ = L (K * p * (∑ l, K n l • (single l k 1 : Matrix (Fin d) (Fin d) ℝ)) * p) := by
          rw [Finset.mul_sum, Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [mul_smul_comm, smul_mul_assoc, map_smul]; simp only [mul_assoc]
      _ = L (p * (K * Kᵀ) * single n k 1 * p) := by rw [h1, hp]; simp only [mul_assoc]
      _ = _ := by rw [hK, mul_one]
  simp only [tau, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : ∀ l, (san K L) (p * single l k 1 * p) k l = ∑ n, s * (K n l • L (K * (p * single l k 1 * p))) k n := by
    intro l
    change (K * L (p * single l k 1 * p) * K) k l = _
    rw [hL, mul_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← key n k, Matrix.sum_apply, Finset.mul_sum]

def ab : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => ((ab k).1 - (ab k).2, (ab k).2 + (ab k).1)

lemma ab8 (c r : ℕ) : ab (8 * c + r) = (16 ^ c * (ab r).1, 16 ^ c * (ab r).2) := by
  induction r with
  | zero =>
    induction c with
    | zero => simp
    | succ c ih =>
      rw [add_zero] at ih
      rw [show 8 * (c + 1) + 0 = 8 * c + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
      simp only [ab, ih]
      ext <;> simp <;> ring
  | succ r ih =>
    rw [← add_assoc]
    simp only [ab]
    rw [ih]
    ext <;> simp <;> ring

lemma abneg (h : m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6) : (ab m).1 + (ab m).2 < 0 := by
  have h1 := ab8 (m / 8) (m % 8)
  rw [Nat.div_add_mod] at h1
  rw [h1]
  have h2 : (0 : ℤ) < 16 ^ (m / 8) := by positivity
  have h3 : (ab (m % 8)).1 + (ab (m % 8)).2 < 0 := by
    rcases h with h | h | h <;> rw [h] <;> decide
  change 16 ^ (m / 8) * _ + 16 ^ (m / 8) * _ < 0
  nlinarith

include hs hq ha in
lemma tau_ab (p : Matrix (Fin d) (Fin d) ℝ) (hp : ∀ i < m, J i * p = p * J i) (k : ℕ) (hk : k ≤ m) :
    tau p (EO J k).1 = (ab k).1 * tau p LinearMap.id ∧ tau p (EO J k).2 = (ab k).2 * tau p LinearMap.id := by
  induction k with
  | zero => simp [EO, ab, tau]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hK : J k * (J k)ᵀ = 1 := by rw [hs k (by omega), mul_neg, hq k (by omega), neg_neg]
    have add : ∀ L L', tau p (L + L') = tau p L + tau p L' := fun L L' => by
      simp only [tau, LinearMap.add_apply, Matrix.add_apply, Finset.sum_add_distrib]
    have t1 := tau_step p (J k) (EO J k).1 1 (hp k (by omega)) hK fun X => by
      rw [(left ha k (by omega) k (by omega) le_rfl X).1, one_smul]
    have t2 := tau_step p (J k) (EO J k).2 (-1) (hp k (by omega)) hK fun X => by
      rw [(left ha k (by omega) k (by omega) le_rfl X).2]; simp
    simp only [EO, ab, add, t1, t2, h1, h2]
    push_cast
    constructor <;> ring

include hs hq ha in
lemma exY (h : m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6) (p : Matrix (Fin d) (Fin d) ℝ) (hp : ∀ i < m, J i * p = p * J i)
    (ps : pᵀ = p) (pi : p * p = p) (p0 : p ≠ 0) :
    ∃ Y : Matrix (Fin d) (Fin d) ℝ, Y ≠ 0 ∧ Yᵀ = -Y ∧ (∀ i < m, J i * Y * J i = Y) ∧ p * Y * p = Y := by
  by_contra hc
  push Not at hc
  have hA : ∀ X, A J m (p * X * p) = p * A J m X * p := fun X => by
    simp only [A, (pp p hp m le_rfl X).1, (pp p hp m le_rfl X).2, mul_add, add_mul]
  have ht : ∀ X, (A J m X)ᵀ = A J m Xᵀ := fun X => by
    simp only [A, transpose_add, (tran hs m le_rfl X).1, (tran hs m le_rfl X).2]
  have e : ∀ X, A J m (p * X * p) = A J m (p * Xᵀ * p) := by
    intro X
    by_contra hne
    refine hc (A J m (p * X * p) - A J m (p * Xᵀ * p)) (sub_ne_zero.2 hne) ?_ ?_ ?_
    · rw [transpose_sub, ht, ht]
      simp only [transpose_mul, ps, transpose_transpose, mul_assoc, neg_sub]
    · intro i hi
      rw [mul_sub, sub_mul, inv hq ha m le_rfl _ i hi, inv hq ha m le_rfl _ i hi]
    · rw [mul_sub, sub_mul, ← hA, ← hA]
      have : ∀ Z, p * (p * Z * p) * p = p * Z * p := fun Z => by
        calc _ = (p * p) * Z * (p * p) := by simp only [mul_assoc]
          _ = _ := by rw [pi]
      rw [this, this]
  have h1 : 0 ≤ ∑ k, ∑ l, A J m (p * single k l 1 * p) k l := by
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
    have h2 := pos hs hq ha m le_rfl (p * single k l 1 * p)
    have h3 : trace ((p * single k l 1 * p)ᵀ * A J m (p * single k l 1 * p)) = A J m (p * single k l 1 * p) k l := by
      have e1 : p * A J m (p * single k l 1 * p) * p = A J m (p * single k l 1 * p) := by
        rw [← hA]; congr 1
        calc _ = (p * p) * single k l 1 * (p * p) := by simp only [mul_assoc]
          _ = _ := by rw [pi]
      generalize A J m (p * single k l 1 * p) = Z at e1
      rw [transpose_mul, transpose_mul, ps, mul_assoc, trace_mul_comm,
        show (single k l (1 : ℝ))ᵀ * p * Z * p = single l k 1 * (p * Z * p) by simp [mul_assoc], e1]
      simp [trace, mul_apply, single_apply, Finset.sum_ite_eq, ite_and]
    rwa [h3] at h2
  have h4 : ∑ k, ∑ l, A J m (p * single k l 1 * p) k l = tau p (EO J m).1 + tau p (EO J m).2 := by
    simp only [tau, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [e, transpose_single]; rfl
  obtain ⟨t1, t2⟩ := tau_ab hs hq ha p hp m le_rfl
  rw [h4, t1, t2, ← add_mul] at h1
  have h5 : 0 < tau p LinearMap.id := by
    have h6 : tau p LinearMap.id = ∑ k, ∑ l, p k l * p k l := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      change (p * (single l k 1 : Matrix (Fin d) (Fin d) ℝ) * p) k l = _
      simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
    rw [h6]
    obtain ⟨k, l, hkl⟩ : ∃ k l, p k l ≠ 0 := by
      by_contra hh; push Not at hh; exact p0 (by ext i j; exact hh i j)
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) ⟨k, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨l, Finset.mem_univ _, mul_self_pos.2 hkl⟩
  have h7 : ((ab m).1 : ℝ) + ((ab m).2 : ℝ) < 0 := by exact_mod_cast abneg h
  nlinarith
end
end Cl

namespace Cl
open Matrix
section
variable {d : ℕ}

noncomputable def kd (p : Matrix (Fin d) (Fin d) ℝ) : ℕ := Module.finrank ℝ (LinearMap.ker p.mulVecLin)

lemma kd_le (p : Matrix (Fin d) (Fin d) ℝ) : kd p ≤ d := by
  have := Submodule.finrank_le (LinearMap.ker p.mulVecLin)
  simpa [kd] using this

lemma kd_lt (p q : Matrix (Fin d) (Fin d) ℝ) (h : ∀ v, p *ᵥ v = 0 → q *ᵥ v = 0) (v : Fin d → ℝ)
    (h1 : q *ᵥ v = 0) (h2 : p *ᵥ v ≠ 0) : kd p < kd q := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)
  · intro u hu
    simp only [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
    exact h u hu
  · intro he
    have : v ∈ LinearMap.ker q.mulVecLin := by simpa using h1
    rw [← he] at this
    exact h2 (by simpa using this)

variable {m : ℕ} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} (hs : ∀ i < m, (J i)ᵀ = -J i) (hq : ∀ i < m, J i * J i = -1)
  (ha : ∀ i < m, ∀ j < m, i ≠ j → J i * J j = -(J j * J i))

include hq in
lemma anti (Y : Matrix (Fin d) (Fin d) ℝ) (i : ℕ) (hi : i < m) (h : J i * Y * J i = Y) : J i * Y = -(Y * J i) := by
  have h1 : J i * Y * J i * J i = Y * J i := by rw [h]
  rw [mul_assoc (J i * Y), hq i hi] at h1
  rw [← h1]; simp

lemma improve (p : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : ∀ (Y : Matrix (Fin d) (Fin d) ℝ), d ≤ kd Y + n → Y ≠ 0 → Yᵀ = -Y →
    (∀ i < m, J i * Y = -(Y * J i)) → p * Y = Y → Y * p = Y →
    ∃ K : Matrix (Fin d) (Fin d) ℝ, K ≠ 0 ∧ Kᵀ = -K ∧ (∀ i < m, J i * K = -(K * J i)) ∧ p * K = K ∧ K * p = K ∧
      K * K * K = -K := by
  induction n with
  | zero =>
    intro Y hn h0 h1 h2 h3 h4
    exfalso
    apply h0
    have h5 : kd Y = Module.finrank ℝ (Fin d → ℝ) := by
      have := kd_le Y; simp only [Module.finrank_fin_fun]; omega
    have h6 := Submodule.eq_top_of_finrank_eq h5
    have h7 : Y.mulVecLin = 0 := LinearMap.ker_eq_top.1 h6
    ext i j
    have := congrFun (LinearMap.congr_fun h7 (Pi.single j 1)) i
    simpa using this
  | succ n ih =>
    intro Y hn h0 h1 h2 h3 h4
    have hT0 : Yᵀ * Y ≠ 0 := by
      intro h
      apply h0
      have : Yᴴ * Y = 0 := by rwa [conjTranspose_eq_transpose_of_trivial]
      exact conjTranspose_mul_self_eq_zero.1 this
    have hTh : (Yᵀ * Y).IsHermitian := by
      change (Yᵀ * Y)ᴴ = _
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
    obtain ⟨v, t, ht, hv, hvt⟩ := hTh.exists_eigenvector_of_ne_zero hT0
    have hYv : Y *ᵥ v ≠ 0 := by
      intro h
      rw [← mulVec_mulVec, h, mulVec_zero] at hvt
      exact (smul_ne_zero ht hv) hvt.symm
    have htp : 0 < t := by
      have e1 : (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) = t * (v ⬝ᵥ v) := by
        rw [← smul_eq_mul, ← dotProduct_smul, ← hvt, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
      have e2 : 0 < (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (fun h => hYv (dotProduct_self_eq_zero.1 h.symm))
      have e3 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      by_contra h
      push Not at h
      nlinarith
    have hT : Yᵀ * Y = -(Y * Y) := by rw [h1, neg_mul]
    rw [hT] at hvt
    by_cases hz : Y * Y * Y + t • Y = 0
    · have hr : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htp.le
      have hr0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 htp).ne'
      generalize Real.sqrt t = r at hr hr0
      refine ⟨r⁻¹ • Y, smul_ne_zero (inv_ne_zero hr0) h0, by rw [transpose_smul, h1, smul_neg], fun i hi => ?_, ?_, ?_, ?_⟩
      · rw [mul_smul_comm, h2 i hi, smul_mul_assoc, smul_neg]
      · rw [mul_smul_comm, h3]
      · rw [smul_mul_assoc, h4]
      · rw [eq_neg_of_add_eq_zero_left hz |> fun h => show r⁻¹ • Y * r⁻¹ • Y * r⁻¹ • Y = (r⁻¹ * r⁻¹ * r⁻¹) • (-(t • Y)) by
          rw [← h]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring]
        rw [smul_neg, smul_smul, ← hr]
        congr 2
        field_simp
    · have hv0 : (Y * Y * Y + t • Y) *ᵥ v = 0 := by
        rw [add_mulVec, mul_assoc, ← mulVec_mulVec, show (Y * Y) *ᵥ v = -(t • v) by rw [← hvt, neg_mulVec, neg_neg],
          mulVec_neg, mulVec_smul, smul_mulVec, neg_add_cancel]
      have hlt := kd_lt Y (Y * Y * Y + t • Y) (fun u hu => by
        rw [add_mulVec, ← mulVec_mulVec, hu, mulVec_zero, smul_mulVec, hu, smul_zero, add_zero]) v hv0 hYv
      refine ih _ (by omega) hz ?_ (fun i hi => ?_) ?_ ?_
      · rw [transpose_add, transpose_mul, transpose_mul, transpose_smul, h1]
        simp only [neg_mul, mul_neg, neg_neg, smul_neg, mul_assoc, neg_add]
      · have := h2 i hi
        rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, this]
        have e : J i * (Y * Y * Y) = -(Y * Y * Y * J i) := by
          have a : ∀ Z, J i * (Y * Z) = -(Y * (J i * Z)) := fun Z => by rw [← mul_assoc, this, neg_mul, mul_assoc]
          simp only [mul_assoc, a, this, mul_neg, neg_neg]
        rw [e, smul_neg, neg_add]
      · rw [mul_add, mul_smul_comm, h3, ← mul_assoc, ← mul_assoc, h3]
      · rw [add_mul, smul_mul_assoc, h4, mul_assoc (Y * Y), h4]

include hs hq ha in
lemma fullJ (h : m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6) (n : ℕ) : ∀ p L : Matrix (Fin d) (Fin d) ℝ, d ≤ kd p + n →
    (∀ i < m, J i * p = p * J i) → pᵀ = p → p * p = p → Lᵀ = -L → (∀ i < m, J i * L = -(L * J i)) →
    L * p = 0 → p * L = 0 → L * L = p - 1 →
    ∃ K : Matrix (Fin d) (Fin d) ℝ, Kᵀ = -K ∧ (∀ i < m, J i * K = -(K * J i)) ∧ K * K = -1 := by
  induction n with
  | zero =>
    intro p L hn h1 h2 h3 h4 h5 h6 h7 h8
    have e5 : kd p = Module.finrank ℝ (Fin d → ℝ) := by
      have := kd_le p; simp only [Module.finrank_fin_fun]; omega
    have e7 : p.mulVecLin = 0 := LinearMap.ker_eq_top.1 (Submodule.eq_top_of_finrank_eq e5)
    have hp0 : p = 0 := by
      ext i j
      have := congrFun (LinearMap.congr_fun e7 (Pi.single j 1)) i
      simpa using this
    exact ⟨L, h4, h5, by rw [h8, hp0, zero_sub]⟩
  | succ n ih =>
    intro p L hn h1 h2 h3 h4 h5 h6 h7 h8
    by_cases hp0 : p = 0
    · exact ⟨L, h4, h5, by rw [h8, hp0, zero_sub]⟩
    obtain ⟨Y, y0, y1, y2, y3⟩ := exY hs hq ha h p h1 h2 h3 hp0
    have y4 : p * Y = Y := by rw [← y3, ← mul_assoc, ← mul_assoc, h3]
    have y5 : Y * p = Y := by rw [← y3, mul_assoc, h3]
    obtain ⟨K, k0, k1, k2, k3, k4, k5⟩ := improve (J := J) (m := m) p d Y (by omega) y0 y1 (fun i hi => anti hq Y i hi (y2 i hi)) y4 y5
    have c1 : ∀ i < m, J i * (K * K) = K * K * J i := fun i hi => by
      rw [← mul_assoc, k2 i hi, neg_mul, mul_assoc, k2 i hi, mul_neg, neg_neg, mul_assoc]
    have c2 : K * K * (K * K) = -(K * K) := by rw [← mul_assoc, k5, neg_mul]
    have c3 : L * K = 0 := by rw [← k3, ← mul_assoc, h6, zero_mul]
    have c4 : K * L = 0 := by rw [← k4, mul_assoc, h7, mul_zero]
    have c5 : p * (K * K) = K * K := by rw [← mul_assoc, k3]
    have c6 : K * K * p = K * K := by rw [mul_assoc, k4]
    obtain ⟨v, hv⟩ : ∃ v, K *ᵥ v ≠ 0 := by
      by_contra hh
      push Not at hh
      apply k0
      ext i j
      have := congrFun (hh (Pi.single j 1)) i
      simpa using this
    have hlt := kd_lt p (p + K * K) (fun u hu => by
      rw [add_mulVec, hu, ← c6, ← mulVec_mulVec, hu, mulVec_zero, add_zero]) (K *ᵥ v)
      (by rw [mulVec_mulVec, add_mul, k3, k5, add_neg_cancel, zero_mulVec]) (by rw [mulVec_mulVec, k3]; exact hv)
    refine ih (p + K * K) (L + K) (by omega) (fun i hi => ?_) ?_ ?_ ?_ (fun i hi => ?_) ?_ ?_ ?_
    · rw [mul_add, add_mul, h1 i hi, c1 i hi]
    · rw [transpose_add, transpose_mul, h2, k1, neg_mul_neg]
    · rw [add_mul, mul_add, mul_add, h3, c5, c6, c2]; abel
    · rw [transpose_add, h4, k1, neg_add]
    · rw [mul_add, add_mul, h5 i hi, k2 i hi, neg_add]
    · rw [add_mul, mul_add, mul_add, h6, k4, ← mul_assoc, c3, zero_mul, ← mul_assoc, k5]; abel
    · rw [add_mul, mul_add, mul_add, h7, k3, k5, mul_assoc, c4, mul_zero]; abel
    · rw [add_mul, mul_add, mul_add, h8, c3, c4]; abel

noncomputable def P (J : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | k + 1 => P J k * J k

include ha in
lemma P_hi (k : ℕ) (hk : k ≤ m) (j : ℕ) (hj : j < m) (hkj : k ≤ j) : J j * P J k = (-1 : ℝ) ^ k • (P J k * J j) := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P, ← mul_assoc, ih (by omega) (by omega), smul_mul_assoc, mul_assoc, ha j hj k (by omega) (by omega), pow_succ]
    simp [mul_assoc]

include ha in
lemma P_lo (k : ℕ) (hk : k ≤ m) (j : ℕ) (hkj : j < k) : J j * P J k = (-1 : ℝ) ^ (k + 1) • (P J k * J j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hkj with h | rfl
    · rw [P, ← mul_assoc, ih (by omega) h, smul_mul_assoc, mul_assoc, ha j (by omega) k (by omega) (by omega), pow_succ (-1 : ℝ) (k + 1)]
      simp [mul_assoc]
    · rw [P, ← mul_assoc, P_hi ha j (by omega) j (by omega) le_rfl, smul_mul_assoc, pow_succ, pow_succ]
      simp

include hs hq in
lemma P_orth (k : ℕ) (hk : k ≤ m) : (P J k)ᵀ * P J k = 1 := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P, transpose_mul, hs k (by omega), mul_assoc, ← mul_assoc _ (P J k), ih (by omega), one_mul, neg_mul, hq k (by omega), neg_neg]

include hq ha in
lemma P_sq (k : ℕ) (hk : k ≤ m) : P J k * P J k = (-1 : ℝ) ^ (k * (k + 1) / 2) • 1 := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    have e : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
    rw [P, mul_assoc, ← mul_assoc (J k), P_hi ha k (by omega) k (by omega) le_rfl, smul_mul_assoc, mul_assoc (P J k) (J k),
      hq k (by omega), mul_smul_comm, ← mul_assoc, ih (by omega), e, pow_add, pow_succ (-1 : ℝ) k]
    simp [smul_smul, mul_comm]

include hs hq ha in
theorem ext (h : m % 8 = 2 ∨ m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ K : Matrix (Fin d) (Fin d) ℝ, Kᵀ = -K ∧ (∀ i < m, J i * K = -(K * J i)) ∧ K * K = -1 := by
  rcases h with h | h
  · have o1 : Odd (m * (m + 1) / 2) := by
      obtain ⟨c, rfl⟩ : ∃ c, m = 8 * c + 2 := ⟨m / 8, by omega⟩
      rw [show (8 * c + 2) * (8 * c + 2 + 1) = ((4 * c + 1) * (8 * c + 3)) * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]
      exact Odd.mul ⟨2 * c, by ring⟩ ⟨4 * c + 1, by ring⟩
    have o2 : Odd (m + 1) := by
      obtain ⟨c, rfl⟩ : ∃ c, m = 8 * c + 2 := ⟨m / 8, by omega⟩
      exact ⟨4 * c + 1, by ring⟩
    have e1 := P_sq hq ha m le_rfl
    rw [o1.neg_one_pow, neg_smul, one_smul] at e1
    refine ⟨P J m, ?_, fun i hi => ?_, e1⟩
    · have e2 := P_orth hs hq m le_rfl
      calc (P J m)ᵀ = -((P J m)ᵀ * (P J m * P J m)) := by rw [e1]; simp
        _ = _ := by rw [← mul_assoc, e2, one_mul]
    · rw [P_lo ha m le_rfl i hi, o2.neg_one_pow, neg_smul, one_smul]
  · exact fullJ hs hq ha h d 1 0 (by omega) (fun i _ => by simp) (by simp) (by simp) (by simp) (fun i _ => by simp)
      (by simp) (by simp) (by simp)

theorem ext_c (h : m % 8 = 2 ∨ m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6)
    (c : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hc : ∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) :
    ∃ e : Matrix (Fin d) (Fin d) ℝ, eᵀ * e = 1 ∧ ∀ a, eᵀ * c a + (c a)ᵀ * e = 0 := by
  have pol : ∀ a b, (c a)ᵀ * c b + (c b)ᵀ * c a = (2 * dotProduct a b) • 1 := by
    intro a b
    have h1 := (hc (a + b)).2
    rw [map_add, transpose_add, add_mul, mul_add, mul_add, (hc a).2, (hc b).2, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_comm b a] at h1
    have h2 : (c a)ᵀ * c b + (c b)ᵀ * c a = (dotProduct a a • (1 : Matrix (Fin d) (Fin d) ℝ) + (c a)ᵀ * c b +
      ((c b)ᵀ * c a + dotProduct b b • 1)) - dotProduct a a • 1 - dotProduct b b • 1 := by abel
    rw [h2, h1]; module
  let u : ℕ → Fin (m + 1) → ℝ := fun i => if h : i < m then Pi.single (Fin.succ ⟨i, h⟩) 1 else 0
  let z : Fin (m + 1) → ℝ := Pi.single 0 1
  have uz : ∀ i < m, dotProduct z (u i) = 0 := fun i hi => by simp [u, z, hi]
  have uu : ∀ i < m, dotProduct (u i) (u i) = 1 := fun i hi => by simp [u, hi]
  have uv : ∀ i < m, ∀ j < m, i ≠ j → dotProduct (u i) (u j) = 0 := fun i hi j hj hij => by simp [u, hi, hj, hij, Pi.single_apply]
  have zz : dotProduct z z = 1 := by simp [z]
  have c0 : (c z)ᵀ * c z = 1 := by rw [(hc z).2, zz, one_smul]
  have c0' : c z * (c z)ᵀ = 1 := by rw [(hc z).1, zz, one_smul]
  let J : ℕ → Matrix (Fin d) (Fin d) ℝ := fun i => (c z)ᵀ * c (u i)
  have hs : ∀ i < m, (J i)ᵀ = -J i := fun i hi => by
    have := pol z (u i)
    rw [uz i hi, mul_zero, zero_smul] at this
    simp only [J, transpose_mul, transpose_transpose]
    exact eq_neg_of_add_eq_zero_right this
  have key : ∀ i < m, ∀ j, J i * J j = -((c (u i))ᵀ * c (u j)) := fun i hi j => by
    have h1 : J i = -(J i)ᵀ := by rw [hs i hi, neg_neg]
    rw [h1]
    simp only [J, transpose_mul, transpose_transpose, neg_mul]
    rw [show (c (u i))ᵀ * c z * ((c z)ᵀ * c (u j)) = (c (u i))ᵀ * (c z * (c z)ᵀ) * c (u j) by simp only [mul_assoc], c0', mul_one]
  have hq : ∀ i < m, J i * J i = -1 := fun i hi => by rw [key i hi, (hc _).2, uu i hi, one_smul]
  have ha : ∀ i < m, ∀ j < m, i ≠ j → J i * J j = -(J j * J i) := fun i hi j hj hij => by
    rw [key i hi, key j hj, neg_neg]
    have := pol (u i) (u j)
    rw [uv i hi j hj hij, mul_zero, zero_smul] at this
    exact neg_eq_of_add_eq_zero_right this
  obtain ⟨K, k1, k2, k3⟩ := ext hs hq ha h
  refine ⟨c z * K, ?_, ?_⟩
  · rw [transpose_mul, mul_assoc, ← mul_assoc _ (c z), c0, one_mul, k1, neg_mul, k3, neg_neg]
  · have hz : (c z * K)ᵀ * c z + (c z)ᵀ * (c z * K) = 0 := by
      rw [transpose_mul, mul_assoc, c0, ← mul_assoc, c0, k1]; simp
    have hu : ∀ i < m, (c z * K)ᵀ * c (u i) + (c (u i))ᵀ * (c z * K) = 0 := fun i hi => by
      have e1 : (c (u i))ᵀ * (c z * K) = (J i)ᵀ * K := by simp only [J, transpose_mul, transpose_transpose, mul_assoc]
      have e2 : (c z * K)ᵀ * c (u i) = Kᵀ * J i := by simp only [J, transpose_mul, mul_assoc]
      rw [e1, e2, k1, hs i hi, neg_mul, neg_mul, k2 i hi]; simp
    intro a
    let F : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      { toFun := fun a => (c z * K)ᵀ * c a + (c a)ᵀ * (c z * K)
        map_add' := fun a b => by simp only [map_add, transpose_add, mul_add, add_mul]; abel
        map_smul' := fun r a => by simp only [map_smul, transpose_smul, mul_smul_comm, smul_mul_assoc, smul_add, RingHom.id_apply] }
    have hF : F = 0 := by
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [F] using hz
      · have h1 := hu i.val i.isLt
        rw [show u i.val = Pi.single (Fin.succ i) 1 from dif_pos i.isLt] at h1
        simpa [F] using h1
    exact LinearMap.congr_fun hF a
end
end Cl

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 :=
  fun _ _ h c hc => OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2.Cl.ext_c h c hc
