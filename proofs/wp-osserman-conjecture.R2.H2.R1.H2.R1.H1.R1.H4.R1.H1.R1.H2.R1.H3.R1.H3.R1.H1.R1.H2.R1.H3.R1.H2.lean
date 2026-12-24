import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-
psi^3 on Clifford bundles over S^(2N): psi^3 b - s = 3^N (b - s).

1. Classification: a Clifford family of 2N+1 matrices is a sum of p copies of a standard family and q copies of
   its opposite, and p - q is given by the trace of the volume element (classify, tr_class).
2. Let f be the negative part of g 0. The third power of the complex b -> f, with Koszul signs, is a complex with
   a rotation of order three. An explicit matrix (vv, uu, big) compares it with the Clifford bundle of
   (y1 + y2 + y3) / sqrt 3, where y1, y2, y3 are the three anticommuting copies of the odd generators.
3. The mixed terms are induced, so their classes do not depend on the cube root of unity (ind_iso, cl_ev).
4. The trace of the volume element times the rotation is 3^N times the trace of the volume element of the given
   family (trk, gg_tr). So the difference of the two eigenbundles is 3^N b up to trivial summands.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2

open scoped BigOperators ContinuousMap Kronecker
open Matrix OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1 OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1

/-- Clifford relations for a finite family of matrices. -/
def Cl {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℂ) : Prop :=
  (∀ i, g i * g i = 1) ∧ ∀ i j, i ≠ j → g i * g j = -(g j * g i)

/-- Index type of the standard Clifford module. -/
def DT : ℕ → Type
  | 0 => Unit
  | N + 1 => DT N ⊕ DT N

def dtF : ∀ N, Fintype (DT N)
  | 0 => inferInstanceAs (Fintype Unit)
  | N + 1 => @instFintypeSum _ _ (dtF N) (dtF N)

def dtD : ∀ N, DecidableEq (DT N)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | N + 1 => @instDecidableEqSum _ _ (dtD N) (dtD N)

instance (N : ℕ) : Fintype (DT N) := dtF N
instance (N : ℕ) : DecidableEq (DT N) := dtD N

/-- The standard Clifford module. -/
def dl : ∀ N, Fin (2 * N + 1) → Matrix (DT N) (DT N) ℂ
  | 0 => fun _ => 1
  | N + 1 => Fin.cons (fromBlocks 0 1 1 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ)
      (Fin.cons (fromBlocks 0 (Complex.I • 1) (-(Complex.I • 1)) 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ)
        (fun i => (fromBlocks (dl N i) 0 0 (-(dl N i)) : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ)))

lemma col_act {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (g : Matrix ν ν ℂ)
    (A B : Matrix ν μ ℂ) (z : ℂ) (p q r s : Matrix μ μ ℂ) (h1 : g * A = z • (A * p + B * r))
    (h2 : g * B = z • (A * q + B * s)) :
    g * fromCols A B = z • (fromCols A B * fromBlocks p q r s) := by
  rw [mul_fromCols, fromCols_mul_fromBlocks, h1, h2]
  ext x (y | y) <;> simp [mul_add]

/-- Every Clifford family is a sum of copies of the standard one and its opposite. -/
lemma classify : ∀ (N : ℕ) {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℂ),
    Cl g → ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (ε : K → ℂ)
      (u : K → Matrix ν (DT N) ℂ) (v : K → Matrix (DT N) ν ℂ),
      (∀ k, ε k = 1 ∨ ε k = -1) ∧ (∀ k l, v k * u l = if k = l then 1 else 0) ∧
      ∑ k, u k * v k = 1 ∧ ∀ i k, g i * u k = ε k • (u k * dl N i) := by
  intro N
  induction N with
  | zero =>
    intro ν _ _ g hg
    have : Unique (DT 0) := inferInstanceAs (Unique Unit)
    have h0 := hg.1 0
    have i1 : ((1 / 2 : ℂ) • (1 + g 0)) * ((1 / 2 : ℂ) • (1 + g 0)) = (1 / 2 : ℂ) • (1 + g 0) := by
      rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, h0, one_mul, one_mul, mul_one]; module
    have i2 : ((1 / 2 : ℂ) • (1 - g 0)) * ((1 / 2 : ℂ) • (1 - g 0)) = (1 / 2 : ℂ) • (1 - g 0) := by
      rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, h0, one_mul, one_mul, mul_one]; module
    obtain ⟨a, U, V, UV, VU⟩ := factor _ i1
    obtain ⟨b, U', V', UV', VU'⟩ := factor _ i2
    have gU : g 0 * U = U := by
      have : U = (1 / 2 : ℂ) • (1 + g 0) * U := by rw [← UV, Matrix.mul_assoc, VU, Matrix.mul_one]
      have h : g 0 * ((1 / 2 : ℂ) • (1 + g 0)) = (1 / 2 : ℂ) • (1 + g 0) := by
        rw [mul_smul_comm, mul_add, h0, mul_one, add_comm]
      conv_lhs => rw [this]
      rw [← Matrix.mul_assoc, h, ← this]
    have gU' : g 0 * U' = -U' := by
      have : U' = (1 / 2 : ℂ) • (1 - g 0) * U' := by rw [← UV', Matrix.mul_assoc, VU', Matrix.mul_one]
      have h : g 0 * ((1 / 2 : ℂ) • (1 - g 0)) = -((1 / 2 : ℂ) • (1 - g 0)) := by
        rw [mul_smul_comm, mul_sub, h0, mul_one]; module
      conv_lhs => rw [this]
      rw [← Matrix.mul_assoc, h, Matrix.neg_mul, ← this]
    have c1 : V * U' = 0 := by
      have h : V * (g 0 * U') = V * U' := by
        have : V * g 0 = V := by
          have : V = V * ((1 / 2 : ℂ) • (1 + g 0)) := by rw [← UV, ← Matrix.mul_assoc, VU, Matrix.one_mul]
          have h : ((1 / 2 : ℂ) • (1 + g 0)) * g 0 = (1 / 2 : ℂ) • (1 + g 0) := by
            rw [smul_mul_assoc, add_mul, h0, one_mul, add_comm]
          conv_lhs => rw [this]
          rw [Matrix.mul_assoc, h, ← this]
        rw [← Matrix.mul_assoc, this]
      rw [gU', Matrix.mul_neg] at h
      have h2 : (2 : ℂ) • (V * U') = 0 := by rw [two_smul]; nth_rw 1 [← h]; simp
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have c2 : V' * U = 0 := by
      have h : V' * (g 0 * U) = -(V' * U) := by
        have : V' * g 0 = -V' := by
          have : V' = V' * ((1 / 2 : ℂ) • (1 - g 0)) := by rw [← UV', ← Matrix.mul_assoc, VU', Matrix.one_mul]
          have h : ((1 / 2 : ℂ) • (1 - g 0)) * g 0 = -((1 / 2 : ℂ) • (1 - g 0)) := by
            rw [smul_mul_assoc, sub_mul, h0, one_mul]; module
          conv_lhs => rw [this]
          rw [Matrix.mul_assoc, h, Matrix.mul_neg, ← this]
        rw [← Matrix.mul_assoc, this, Matrix.neg_mul]
      rw [gU] at h
      have h2 : (2 : ℂ) • (V' * U) = 0 := by rw [two_smul]; nth_rw 1 [h]; simp
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    refine ⟨Fin a ⊕ Fin b, inferInstance, inferInstance, Sum.elim (fun _ => 1) (fun _ => -1),
      Sum.elim (fun k => U.submatrix id fun _ => k) (fun k => U'.submatrix id fun _ => k),
      Sum.elim (fun k => V.submatrix (fun _ => k) id) (fun k => V'.submatrix (fun _ => k) id), ?_, ?_, ?_, ?_⟩
    · rintro (k | k) <;> simp
    · rintro (k | k) (l | l)
      · ext i j
        have := congrFun (congrFun VU k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V k x * U x l = _
        rw [this]; by_cases h : k = l <;> simp [h, Matrix.one_apply, Subsingleton.elim i j]
      · ext i j
        have := congrFun (congrFun c1 k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V k x * U' x l = _
        rw [this]; simp
      · ext i j
        have := congrFun (congrFun c2 k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V' k x * U x l = _
        rw [this]; simp
      · ext i j
        have := congrFun (congrFun VU' k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V' k x * U' x l = _
        rw [this]; by_cases h : k = l <;> simp [h, Matrix.one_apply, Subsingleton.elim i j]
    · have h : U * V + U' * V' = 1 := by rw [UV, UV']; module
      rw [← h, Fintype.sum_sum_type]
      refine congrArg₂ _ ?_ ?_
      · ext i j
        rw [Matrix.sum_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply]; exact Fintype.sum_unique _
      · ext i j
        rw [Matrix.sum_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply]; exact Fintype.sum_unique _
    · intro i k
      obtain rfl : i = 0 := Fin.ext (by have := i.isLt; simp at this ⊢)
      have hd : dl 0 0 = 1 := rfl
      rw [hd, Matrix.mul_one]
      rcases k with k | k
      · ext x j
        have := congrFun (congrFun gU x) k
        simpa [Matrix.mul_apply] using this
      · ext x j
        have := congrFun (congrFun gU' x) k
        simpa [Matrix.mul_apply] using this
  | succ N ih =>
    intro ν _ _ g hg
    let a : Matrix ν ν ℂ := g 0
    let b : Matrix ν ν ℂ := g 1
    let r : Fin (2 * N + 1) → Matrix ν ν ℂ := fun i => g i.succ.succ
    have aa : a * a = 1 := hg.1 0
    have bb : b * b = 1 := hg.1 1
    have ab : a * b = -(b * a) := hg.2 0 1 (by simp [Fin.ext_iff])
    have ar : ∀ i, a * r i = -(r i * a) := fun i => hg.2 0 _ (Fin.succ_ne_zero _).symm
    have br : ∀ i, b * r i = -(r i * b) := fun i => hg.2 1 _ (by
      intro h; have := congrArg Fin.val h; simp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
    have rr : Cl r := ⟨fun i => hg.1 _, fun i j h => hg.2 _ _ (by
      intro h'; exact h (Fin.succ_injective _ (Fin.succ_injective _ h')))⟩
    let J : Matrix ν ν ℂ := Complex.I • (a * b)
    have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have JJ : J * J = 1 := by
      simp only [J, smul_mul_smul_comm, I2]
      have : a * b * (a * b) = -1 := by
        calc a * b * (a * b) = a * (b * a) * b := by simp only [Matrix.mul_assoc]
          _ = -(a * a * (b * b)) := by
            have : b * a = -(a * b) := by rw [ab, neg_neg]
            rw [this]; simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
          _ = -1 := by rw [aa, bb, Matrix.one_mul]
      rw [this]; module
    have aJ : a * J = Complex.I • b := by
      simp only [J, mul_smul_comm, ← Matrix.mul_assoc, aa, Matrix.one_mul]
    have Ja : J * a = -(Complex.I • b) := by
      simp only [J, smul_mul_assoc, ab, Matrix.neg_mul, Matrix.mul_assoc, aa, Matrix.mul_one, smul_neg]
    have rJ : ∀ i, r i * J = J * r i := by
      intro i
      simp only [J, smul_mul_assoc, mul_smul_comm]
      congr 1
      calc r i * (a * b) = (r i * a) * b := by rw [Matrix.mul_assoc]
        _ = -(a * (r i * b)) := by rw [← neg_neg (r i * a), ← ar, Matrix.neg_mul, Matrix.mul_assoc]
        _ = a * b * r i := by rw [← neg_neg (r i * b), ← br, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    let E : Matrix ν ν ℂ := (1 / 2 : ℂ) • (1 + J)
    have EE : E * E = E := by
      simp only [E]
      rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, JJ, one_mul, one_mul, mul_one]; module
    have rE : ∀ i, r i * E = E * r i := by
      intro i; simp only [E, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, rJ, mul_one, one_mul]
    have JE : J * E = E := by
      simp only [E, mul_smul_comm, mul_add, JJ, mul_one, add_comm]
    have aE : a * E * a = 1 - E := by
      simp only [E, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, aJ, aa]
      have : b * a = -(a * b) := by rw [ab, neg_neg]
      rw [this]; simp only [J]; module
    have EaE : E * a * E = 0 := by
      have h1 : a * (E * a * E) = 0 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aE, sub_mul, one_mul, EE, sub_self]
      have h2 : a * (a * (E * a * E)) = E * a * E := by rw [← Matrix.mul_assoc, aa, Matrix.one_mul]
      rw [← h2, h1, Matrix.mul_zero]
    obtain ⟨m, U, V, UV, VU⟩ := factor E EE
    have EU : E * U = U := by rw [← UV, Matrix.mul_assoc, VU, Matrix.mul_one]
    have VE : V * E = V := by rw [← UV, ← Matrix.mul_assoc, VU, Matrix.one_mul]
    have JU : J * U = U := by rw [← EU, ← Matrix.mul_assoc, JE]
    have UVr : ∀ i, U * (V * r i * U) = r i * U := by
      intro i
      calc U * (V * r i * U) = U * V * r i * U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [UV, ← rE, Matrix.mul_assoc, EU]
    have VaU : V * a * U = 0 := by
      calc V * a * U = V * E * a * (E * U) := by rw [VE, EU]
        _ = V * (E * a * E) * U := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [EaE, Matrix.mul_zero, Matrix.zero_mul]
    have rho : Cl fun i => V * r i * U := by
      have key : ∀ i j, V * r i * U * (V * r j * U) = V * (r i * r j) * U := by
        intro i j
        rw [Matrix.mul_assoc (V * r i), UVr]; simp only [Matrix.mul_assoc]
      refine ⟨fun i => ?_, fun i j h => ?_⟩
      · beta_reduce; rw [key, rr.1, Matrix.mul_one, VU]
      · beta_reduce; rw [key, key, rr.2 i j h, Matrix.mul_neg, Matrix.neg_mul]
    obtain ⟨K, _, _, ε, u, v, hε, vu, uv, hu⟩ := ih _ rho
    have ee : ∀ k, ε k * ε k = 1 := by intro k; rcases hε k with h | h <;> rw [h] <;> norm_num
    refine ⟨K, inferInstance, inferInstance, ε,
      fun k => (fromCols (U * u k) (ε k • (a * (U * u k))) : Matrix ν (DT N ⊕ DT N) ℂ),
      fun k => (fromRows (v k * V) (ε k • (v k * V * a)) : Matrix (DT N ⊕ DT N) ν ℂ), hε, ?_, ?_, ?_⟩
    · intro k l
      have z1 : v k * V * (U * u l) = if k = l then 1 else 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, VU, Matrix.one_mul, vu]
      have z2 : v k * V * (a * (U * u l)) = 0 := by
        calc _ = v k * (V * a * U) * u l := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [VaU, Matrix.mul_zero, Matrix.zero_mul]
      have z3 : v k * V * a * (U * u l) = 0 := by rw [Matrix.mul_assoc, z2]
      have z4 : v k * V * a * (a * (U * u l)) = if k = l then 1 else 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc a, aa, Matrix.one_mul, z1]
      refine (fromRows_mul_fromCols _ _ _ _).trans ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul, z1, z2, z3, z4, smul_zero, smul_smul]
      by_cases h : k = l
      · subst h; simp only [if_true, ee, one_smul]; exact fromBlocks_one
      · simp only [h, if_false, smul_zero]; exact fromBlocks_zero
    · have hs : ∑ k, U * u k * (v k * V) = E := by
        have : ∀ k, U * u k * (v k * V) = U * (u k * v k) * V := fun k => by simp only [Matrix.mul_assoc]
        simp only [this]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, uv, Matrix.mul_one, UV]
      have h1 : ∀ k, (fromCols (U * u k) (ε k • (a * (U * u k))) : Matrix ν (DT N ⊕ DT N) ℂ) *
          (fromRows (v k * V) (ε k • (v k * V * a)) : Matrix (DT N ⊕ DT N) ν ℂ) =
          U * u k * (v k * V) + a * (U * u k * (v k * V)) * a := by
        intro k
        refine (fromCols_mul_fromRows _ _ _ _).trans ?_
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ee, one_smul, Matrix.mul_assoc]
      refine (Finset.sum_congr rfl fun k _ => h1 k).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs, aE]; abel
    · intro i k
      have bA : ∀ A : Matrix ν (DT N) ℂ, J * A = A → b * A = -(Complex.I • (a * A)) ∧
          b * (a * A) = Complex.I • A := by
        intro A hA
        have e1 : a * A = Complex.I • (b * A) := by
          conv_lhs => rw [← hA, ← Matrix.mul_assoc, aJ, Matrix.smul_mul]
        have e2 : b * A = -(Complex.I • (a * A)) := by rw [e1, smul_smul, I2]; module
        refine ⟨e2, ?_⟩
        have : b * a = -(a * b) := by rw [ab, neg_neg]
        rw [← Matrix.mul_assoc, this, Matrix.neg_mul, Matrix.mul_assoc, e2, Matrix.mul_neg, neg_neg,
          Matrix.mul_smul, ← Matrix.mul_assoc, aa, Matrix.one_mul]
      have JA : J * (U * u k) = U * u k := by rw [← Matrix.mul_assoc, JU]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · refine col_act a _ _ _ _ _ _ _ ?_ ?_
        · rw [Matrix.mul_zero, Matrix.mul_one, zero_add, smul_smul, ee, one_smul]
        · rw [Matrix.mul_zero, Matrix.mul_one, add_zero, Matrix.mul_smul, ← Matrix.mul_assoc, aa, Matrix.one_mul]
      · refine col_act b _ _ _ _ _ _ _ ?_ ?_
        · rw [Matrix.mul_zero, zero_add, (bA _ JA).1, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, smul_neg,
            smul_comm, smul_smul (ε k), ee, one_smul]
        · rw [Matrix.mul_zero, add_zero, Matrix.mul_smul, (bA _ JA).2, Matrix.mul_smul, Matrix.mul_one]
      · have h1 : r i * (U * u k) = ε k • (U * u k * dl N i) := by
          rw [← Matrix.mul_assoc, ← UVr, Matrix.mul_assoc, hu, Matrix.mul_smul, Matrix.mul_assoc]
        have h2 : r i * (a * (U * u k)) = -(ε k • (a * (U * u k) * dl N i)) := by
          rw [← Matrix.mul_assoc, ← neg_neg (r i * a), ← ar, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_smul,
            Matrix.mul_assoc a]
        refine col_act (r i) _ _ _ _ _ _ _ ?_ ?_
        · rw [Matrix.mul_zero, add_zero, h1]
        · rw [Matrix.mul_zero, zero_add, Matrix.mul_smul, h2, Matrix.mul_neg, Matrix.smul_mul]

/-- The volume element. -/
def vol {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (List.ofFn g).prod

lemma vol_int {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (z : ℂ) (u : Matrix ν μ ℂ) :
    ∀ (m : ℕ) (g : Fin m → Matrix ν ν ℂ) (d : Fin m → Matrix μ μ ℂ),
    (∀ i, g i * u = z • (u * d i)) → vol g * u = z ^ m • (u * vol d) := by
  intro m
  induction m with
  | zero => intro g d _; simp [vol]
  | succ m ih =>
    intro g d h
    have h1 := ih (fun i => g i.succ) (fun i => d i.succ) fun i => h _
    simp only [vol, List.ofFn_succ, List.prod_cons] at h1 ⊢
    rw [Matrix.mul_assoc, h1, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.smul_mul, smul_smul, pow_succ,
      Matrix.mul_assoc]

lemma vol_diag {μ : Type} [Fintype μ] [DecidableEq μ] : ∀ (m : ℕ) (d : Fin m → Matrix μ μ ℂ),
    vol (fun i => (fromBlocks (d i) 0 0 (-(d i)) : Matrix (μ ⊕ μ) (μ ⊕ μ) ℂ)) =
      fromBlocks (vol d) 0 0 ((-1 : ℂ) ^ m • vol d) := by
  intro m
  induction m with
  | zero => intro d; simp [vol, fromBlocks_one]
  | succ m ih =>
    intro d
    have h1 := ih (fun i => d i.succ)
    simp only [vol, List.ofFn_succ, List.prod_cons] at h1 ⊢
    rw [h1, fromBlocks_multiply]
    simp [pow_succ]

lemma tau_ne : ∀ N : ℕ, trace (vol (dl N)) ≠ 0 := by
  intro N
  induction N with
  | zero =>
    have : trace (1 : Matrix Unit Unit ℂ) = 1 := by simp
    have h : vol (dl 0) = (1 : Matrix Unit Unit ℂ) := by simp [vol, dl]; rfl
    rw [h]
    intro h2
    exact one_ne_zero (this.symm.trans h2)
  | succ N ih =>
    have h : vol (dl (N + 1)) = (fromBlocks 0 1 1 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ) *
        ((fromBlocks 0 (Complex.I • 1) (-(Complex.I • 1)) 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ) *
        vol (fun i => (fromBlocks (dl N i) 0 0 (-(dl N i)) : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ))) := by
      change (List.ofFn (n := 2 * N + 1 + 1 + 1) _).prod = _
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      rfl
    rw [h, vol_diag, fromBlocks_multiply, fromBlocks_multiply]
    intro h2
    have h4 : (-1 : ℂ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp only [h4, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.mul_smul, neg_smul, one_smul, smul_neg] at h2
    have h3 := (tr_blk _ _).symm.trans h2
    simp only [trace_neg, trace_smul, smul_eq_mul] at h3
    apply ih
    have h5 : (-2 * Complex.I) * trace (vol (dl N)) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h5).resolve_left (by simp)

lemma tr_class {N : ℕ} {ν K : Type} [Fintype ν] [DecidableEq ν] [Fintype K] [DecidableEq K]
    (g : Fin (2 * N + 1) → Matrix ν ν ℂ) (ε : K → ℂ)
    (u : K → Matrix ν (DT N) ℂ) (v : K → Matrix (DT N) ν ℂ) (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (vu : ∀ k l, v k * u l = if k = l then 1 else 0) (uv : ∑ k, u k * v k = 1)
    (hu : ∀ i k, g i * u k = ε k • (u k * dl N i)) :
    trace (vol g) = (∑ k, ε k) * trace (vol (dl N)) := by
  have h1 : vol g = ∑ k, ε k • (u k * vol (dl N) * v k) := by
    rw [← Matrix.mul_one (vol g), ← uv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc, vol_int (ε k) (u k) _ g (dl N) fun i => hu i k, Matrix.smul_mul]
    congr 1
    rcases hε k with h | h <;> rw [h]
    · simp
    · rw [pow_succ, pow_mul]; norm_num
  rw [h1, trace_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trace_smul, trace_mul_comm, ← Matrix.mul_assoc, vu, if_pos rfl, Matrix.one_mul, smul_eq_mul]

section
variable {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Triple Kronecker product. -/
def t3 (A B C : Matrix κ μ ℂ) : Matrix (κ × κ × κ) (μ × μ × μ) ℂ := A ⊗ₖ (B ⊗ₖ C)

lemma t3_mul {ν : Type} [Fintype ν] (A B C : Matrix κ μ ℂ) (A' B' C' : Matrix μ ν ℂ) :
    t3 A B C * t3 A' B' C' = t3 (A * A') (B * B') (C * C') := by
  simp only [t3, ← mul_kronecker_mul]

lemma t3_one : t3 (1 : Matrix κ κ ℂ) 1 1 = 1 := by simp only [t3, one_kronecker_one]
lemma t3_add1 (A A' B C : Matrix κ μ ℂ) : t3 (A + A') B C = t3 A B C + t3 A' B C := add_kronecker _ _ _
lemma t3_add2 (A B B' C : Matrix κ μ ℂ) : t3 A (B + B') C = t3 A B C + t3 A B' C := by
  simp only [t3, add_kronecker, kronecker_add]
lemma t3_add3 (A B C C' : Matrix κ μ ℂ) : t3 A B (C + C') = t3 A B C + t3 A B C' := by
  simp only [t3, add_kronecker, kronecker_add]
lemma t3_sm1 (z : ℂ) (A B C : Matrix κ μ ℂ) : t3 (z • A) B C = z • t3 A B C := by
  simp only [t3, smul_kronecker]
lemma t3_sm2 (z : ℂ) (A B C : Matrix κ μ ℂ) : t3 A (z • B) C = z • t3 A B C := by
  simp only [t3, smul_kronecker, kronecker_smul]
lemma t3_sm3 (z : ℂ) (A B C : Matrix κ μ ℂ) : t3 A B (z • C) = z • t3 A B C := by
  simp only [t3, kronecker_smul]
lemma t3_ng1 (A B C : Matrix κ μ ℂ) : t3 (-A) B C = -t3 A B C := by
  have := t3_sm1 (-1) A B C; simpa only [neg_smul, one_smul] using this
lemma t3_ng2 (A B C : Matrix κ μ ℂ) : t3 A (-B) C = -t3 A B C := by
  have := t3_sm2 (-1) A B C; simpa only [neg_smul, one_smul] using this
lemma t3_ng3 (A B C : Matrix κ μ ℂ) : t3 A B (-C) = -t3 A B C := by
  have := t3_sm3 (-1) A B C; simpa only [neg_smul, one_smul] using this
lemma t3_z1 (B C : Matrix κ μ ℂ) : t3 0 B C = 0 := by simp [t3]
lemma t3_z2 (A C : Matrix κ μ ℂ) : t3 A 0 C = 0 := by simp [t3]
lemma t3_z3 (A B : Matrix κ μ ℂ) : t3 A B 0 = 0 := by simp [t3]

/-- The cyclic permutation. -/
def ro (κ : Type) [Fintype κ] [DecidableEq κ] : Matrix (κ × κ × κ) (κ × κ × κ) ℂ :=
  (1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1))

lemma ro_t3 (A B C : Matrix κ μ ℂ) : ro κ * t3 A B C = t3 B C A * ro μ := by
  refine (rot_mul _).trans ?_
  refine Eq.trans ?_ (mul_rot _).symm
  ext p q
  simp only [t3, submatrix_apply, kroneckerMap_apply, id]
  ring

lemma ro3 : ro κ * ro κ * ro κ = 1 := by
  have := rot3 (κ := κ)
  exact this

lemma tr_ro (A B C : Matrix κ κ ℂ) : trace (t3 A B C * ro κ) = trace (A * B * C) := by
  have h : t3 A B C * ro κ = _ := mul_rot _
  rw [h]
  simp only [trace, diag_apply, submatrix_apply, t3, kroneckerMap_apply, id, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

lemma tr_ro2 (A B C : Matrix κ κ ℂ) : trace (t3 A B C * (ro κ * ro κ)) = trace (A * C * B) := by
  have h : t3 A B C * (ro κ * ro κ) = _ := (Matrix.mul_assoc _ _ _).symm.trans
    ((congrArg (· * ro κ) (mul_rot _)).trans (mul_rot _))
  rw [h]
  simp only [trace, diag_apply, submatrix_apply, t3, kroneckerMap_apply, id, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- Positive and negative part of an involution. -/
noncomputable def pp (γ : Matrix κ κ ℂ) : Matrix κ κ ℂ := (1 / 2 : ℂ) • (1 + γ)
noncomputable def mm (γ : Matrix κ κ ℂ) : Matrix κ κ ℂ := (1 / 2 : ℂ) • (1 - γ)

lemma pm (γ : Matrix κ κ ℂ) : pp γ + mm γ = 1 := by simp only [pp, mm]; module
section
variable {γ : Matrix κ κ ℂ} (hγ : γ * γ = 1)
include hγ
lemma gp : γ * pp γ = pp γ := by simp only [pp, mul_smul_comm, mul_add, hγ, mul_one, add_comm]
lemma pg : pp γ * γ = pp γ := by simp only [pp, smul_mul_assoc, add_mul, hγ, one_mul, add_comm]
lemma gm : γ * mm γ = -mm γ := by simp only [mm, mul_smul_comm, mul_sub, hγ, mul_one]; module
lemma mg : mm γ * γ = -mm γ := by simp only [mm, smul_mul_assoc, sub_mul, hγ, one_mul]; module
lemma p2 : pp γ * pp γ = pp γ := by
  nth_rw 1 [pp]; rw [smul_mul_assoc, add_mul, gp hγ, one_mul]; module
lemma m2 : mm γ * mm γ = mm γ := by
  nth_rw 1 [mm]; rw [smul_mul_assoc, sub_mul, gm hγ, one_mul]; module
lemma pm0 : pp γ * mm γ = 0 := by
  nth_rw 1 [pp]; rw [smul_mul_assoc, add_mul, gm hγ, one_mul]; module
lemma mp0 : mm γ * pp γ = 0 := by
  nth_rw 1 [mm]; rw [smul_mul_assoc, sub_mul, gp hγ, one_mul]; module
end

/-- Koszul sign and the graded rotation. -/
noncomputable def sg (γ : Matrix κ κ ℂ) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ := t3 1 1 (pp γ) + t3 γ γ (mm γ)
noncomputable def Rt (γ : Matrix κ κ ℂ) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ := sg γ * ro κ

/-- The three graded copies of an odd operator. -/
noncomputable def ct (γ : Matrix κ κ ℂ) (k : Fin 3) (y : Matrix κ κ ℂ) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ :=
  match k with
  | 0 => t3 y 1 1
  | 1 => t3 γ y 1
  | 2 => t3 γ γ y

section
variable {γ : Matrix κ κ ℂ} (hγ : γ * γ = 1)
include hγ

lemma sq2 : sg γ * (ro κ * sg γ) = (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) +
    t3 1 (mm γ) (mm γ)) * ro κ := by
  simp only [sg, mul_add, add_mul, ro_t3]
  simp only [← Matrix.mul_assoc, t3_mul, gp hγ, pg hγ, gm hγ, mg hγ, hγ, mul_one, one_mul, t3_ng1, t3_ng2, t3_ng3,
    neg_neg]
  abel

lemma Rt2 : Rt γ * Rt γ = (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) +
    t3 1 (mm γ) (mm γ)) * (ro κ * ro κ) := by
  rw [← Matrix.mul_assoc, ← sq2 hγ]; simp only [Rt, Matrix.mul_assoc]

lemma Rt3 : Rt γ * Rt γ * Rt γ = 1 := by
  have h : ro κ * ro κ * sg γ = (t3 (pp γ) 1 1 + t3 (mm γ) γ γ) * (ro κ * ro κ) := by
    simp only [sg, mul_add, add_mul, Matrix.mul_assoc, ro_t3]
    simp only [← Matrix.mul_assoc, ro_t3]
  have h2 : (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) + t3 1 (mm γ) (mm γ)) *
      (t3 (pp γ) 1 1 + t3 (mm γ) γ γ) = 1 := by
    simp only [mul_add, add_mul, t3_mul, gp hγ, pg hγ, gm hγ, mg hγ, hγ, mul_one, one_mul, t3_ng1, t3_ng2, t3_ng3,
      neg_neg]
    rw [← t3_one (κ := κ)]
    have h1 : t3 (1 : Matrix κ κ ℂ) 1 1 = t3 (pp γ + mm γ) (pp γ + mm γ) (pp γ + mm γ) := by rw [pm]
    rw [h1]
    simp only [t3_add1, t3_add2, t3_add3]
    abel
  rw [Rt2 hγ]
  calc _ = (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) + t3 1 (mm γ) (mm γ)) *
      (ro κ * ro κ * sg γ) * ro κ := by simp only [Rt, Matrix.mul_assoc]
    _ = (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) + t3 1 (mm γ) (mm γ)) *
      (t3 (pp γ) 1 1 + t3 (mm γ) γ γ) * (ro κ * ro κ * ro κ) := by rw [h]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, ro3, Matrix.one_mul]

omit hγ in
lemma sg_even (A B C : Matrix κ κ ℂ) (hA : γ * A = A * γ) (hB : γ * B = B * γ) (hC : γ * C = C * γ) :
    sg γ * t3 A B C = t3 A B C * sg γ := by
  have h1 : pp γ * C = C * pp γ := by simp only [pp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hC, one_mul, mul_one]
  have h2 : mm γ * C = C * mm γ := by simp only [mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hC, one_mul, mul_one]
  simp only [sg, add_mul, mul_add, t3_mul, one_mul, mul_one, hA, hB, h1, h2]

omit hγ in
lemma Rt_even (A B C : Matrix κ κ ℂ) (hA : γ * A = A * γ) (hB : γ * B = B * γ) (hC : γ * C = C * γ) :
    Rt γ * t3 A B C = t3 B C A * Rt γ := by
  rw [Rt, Matrix.mul_assoc, ro_t3, ← Matrix.mul_assoc, sg_even _ _ _ hB hC hA, Matrix.mul_assoc]

lemma Rt_ct (y : Matrix κ κ ℂ) (hy : γ * y = -(y * γ)) :
    Rt γ * ct γ 0 y = ct γ 2 y * Rt γ ∧ Rt γ * ct γ 1 y = ct γ 0 y * Rt γ ∧ Rt γ * ct γ 2 y = ct γ 1 y * Rt γ := by
  have yp : pp γ * y = y * mm γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, hy, one_mul, mul_one]; module
  have ym : mm γ * y = y * pp γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, hy, one_mul, mul_one]; module
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Rt, ct, Matrix.mul_assoc, ro_t3]
    simp only [← Matrix.mul_assoc]
    congr 1
    simp only [sg, add_mul, mul_add, t3_mul, one_mul, mul_one, yp, ym, hy, pg hγ, mg hγ, gp hγ, gm hγ, hγ,
      t3_ng1, t3_ng2, t3_ng3, neg_neg]
    try abel

lemma tr_Rt (A : Matrix κ κ ℂ) : trace (t3 A γ γ * Rt γ) = trace A := by
  rw [Rt, ← Matrix.mul_assoc, sg]
  simp only [mul_add, t3_mul, add_mul, trace_add, tr_ro, mul_one, gp hγ, gm hγ, hγ, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, trace_neg, neg_neg]
  rw [← trace_add, ← mul_add, pm, mul_one]

lemma tr_Rt2 (A : Matrix κ κ ℂ) : trace (t3 A γ γ * (Rt γ * Rt γ)) = trace A := by
  rw [Rt2 hγ, ← Matrix.mul_assoc]
  simp only [mul_add, t3_mul, add_mul, trace_add, tr_ro2, mul_one, gp hγ, gm hγ, hγ, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, p2 hγ, m2 hγ, pm0 hγ, mp0 hγ, Matrix.mul_zero, trace_zero, trace_neg, neg_zero, add_zero, neg_neg]
  rw [← trace_add, ← mul_add, pm, mul_one]

lemma ct_anti (j k : Fin 3) (y z : Matrix κ κ ℂ) (hy : γ * y = -(y * γ)) (hz : γ * z = -(z * γ))
    (h : y * z = -(z * y)) : ct γ j y * ct γ k z = -(ct γ k z * ct γ j y) := by
  fin_cases j <;> fin_cases k <;>
    simp only [ct, t3_mul, hy, hz, h, hγ, one_mul, mul_one, t3_ng1, t3_ng2, t3_ng3, neg_neg]

lemma ct_G (k : Fin 3) (y : Matrix κ κ ℂ) (hy : γ * y = -(y * γ)) :
    ct γ k y * t3 γ γ γ = -(t3 γ γ γ * ct γ k y) := by
  fin_cases k <;> simp only [ct, t3_mul, hy, hγ, one_mul, mul_one, t3_ng1, t3_ng2, t3_ng3, neg_neg]

/-- Sum of the three copies: square. -/
lemma ct_sq (y : Matrix κ κ ℂ) (hy : γ * y = -(y * γ)) :
    (ct γ 0 y + ct γ 1 y + ct γ 2 y) * (ct γ 0 y + ct γ 1 y + ct γ 2 y) =
      t3 (y * y) 1 1 + t3 1 (y * y) 1 + t3 1 1 (y * y) := by
  simp only [ct, add_mul, mul_add, t3_mul, hy, hγ, one_mul, mul_one, t3_ng1, t3_ng2, t3_ng3, neg_neg]
  abel
end
end

section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

noncomputable def vv (s : ℂ) (D : Matrix α α ℂ) (Q : Matrix β α ℂ) (Q' : Matrix α β ℂ) (Ep Em : Matrix α α ℂ)
    (Γ P : Matrix β β ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  fromBlocks (D * Ep) (s • (Q' * mm Γ)) (-(P * (pp Γ * Q))) (P * mm Γ)
noncomputable def uu (s : ℂ) (D : Matrix α α ℂ) (Q : Matrix β α ℂ) (Q' : Matrix α β ℂ) (Ep Em : Matrix α α ℂ)
    (Γ P : Matrix β β ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  fromBlocks (D * Em) (-(Q' * (pp Γ * P))) (s • (mm Γ * Q)) (mm Γ * P)

lemma cancel4 (s : ℂ) (h0 : s ≠ 0) (A : Matrix α β ℂ) (h : s • A = 0) : A = 0 :=
  (smul_eq_zero.1 h).resolve_left h0

/-- Sandwich relations for the involutions G and T = C + (2 s^2 - 1) G. -/
lemma sand (s : ℂ) (Γ C : Matrix β β ℂ) (hG : Γ * Γ = 1) (hCG : C * Γ = -(Γ * C))
    (hCC : C * C = (4 * s ^ 2 * (1 - s ^ 2)) • 1) :
    let T := C + (2 * s ^ 2 - 1) • Γ
    pp T * pp T = pp T ∧ pp Γ * pp T * pp Γ = s ^ 2 • pp Γ ∧ mm Γ * pp T * mm Γ = (1 - s ^ 2) • mm Γ ∧
    pp Γ * pp T * mm Γ = (1 / 2 : ℂ) • (C * mm Γ) ∧ mm Γ * pp T * pp Γ = (1 / 2 : ℂ) • (mm Γ * C) ∧
    pp T * pp Γ * pp T = s ^ 2 • pp T ∧ pp T * mm Γ * pp T = (1 - s ^ 2) • pp T ∧
    mm Γ * ((2 * s ^ 2) • 1 - C) = mm Γ * (1 - T) ∧ ((2 * s ^ 2) • 1 - C) * mm Γ = (1 - T) * mm Γ ∧
    T * T = 1 := by
  intro T
  have CG : C * Γ = -(Γ * C) := hCG
  have pC : pp Γ * C = C * mm Γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, CG, one_mul, mul_one]; module
  have mC : mm Γ * C = C * pp Γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, CG, one_mul, mul_one]; module
  have hTT : T * T = 1 := by
    simp only [T, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hG, hCC, CG]; module
  have eT : pp T = (1 / 2 : ℂ) • (1 + C + (2 * s ^ 2 - 1) • Γ) := by simp only [pp, T]; module
  have hTG : T * Γ + Γ * T = (2 * (2 * s ^ 2 - 1)) • 1 := by
    simp only [T, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hG, CG]; module
  have TGT : T * Γ * T = (2 * (2 * s ^ 2 - 1)) • T - Γ := by
    have : T * Γ = (2 * (2 * s ^ 2 - 1)) • 1 - Γ * T := by rw [← hTG]; abel
    rw [this, sub_mul, Matrix.mul_assoc, hTT, smul_mul_assoc, one_mul, mul_one]
  have c0 : pp Γ * (C * pp Γ) = 0 := by rw [← Matrix.mul_assoc, pC, Matrix.mul_assoc, mp0 hG, Matrix.mul_zero]
  have c1 : mm Γ * (C * mm Γ) = 0 := by rw [← Matrix.mul_assoc, mC, Matrix.mul_assoc, pm0 hG, Matrix.mul_zero]
  have k : pp T * Γ * pp T = (2 * s ^ 2 - 1) • pp T := by
    simp only [pp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, TGT]
    have : Γ * T = (2 * (2 * s ^ 2 - 1)) • 1 - T * Γ := by rw [← hTG]; abel
    rw [this]; module
  refine ⟨p2 hTT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTT⟩
  · rw [eT]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul, Matrix.mul_assoc, c0, gp hG, p2 hG]
    module
  · rw [eT]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul, Matrix.mul_assoc, c1, gm hG, m2 hG,
      Matrix.mul_neg]
    module
  · rw [eT]
    have : pp Γ * (C * mm Γ) = C * mm Γ := by rw [← Matrix.mul_assoc, pC, Matrix.mul_assoc, m2 hG]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul, Matrix.mul_assoc, this, gm hG, pm0 hG,
      Matrix.mul_neg]
    module
  · rw [eT]
    have : mm Γ * (C * pp Γ) = mm Γ * C := by rw [← mC, ← Matrix.mul_assoc, m2 hG]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul, Matrix.mul_assoc, this, gp hG, mp0 hG]
    module
  · have : pp Γ = (1 / 2 : ℂ) • (1 + Γ) := rfl
    rw [this, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, k, mul_one, p2 hTT]; module
  · have : mm Γ = (1 / 2 : ℂ) • (1 - Γ) := rfl
    rw [this, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, k, mul_one, p2 hTT]; module
  · simp only [T, mul_sub, mul_add, mul_smul_comm, mg hG, mul_one]; module
  · simp only [T, sub_mul, add_mul, smul_mul_assoc, gm hG, one_mul]; module

lemma big (s δ : ℂ) (D : Matrix α α ℂ) (Q : Matrix β α ℂ) (Q' : Matrix α β ℂ) (Ep Em : Matrix α α ℂ)
    (Γ C : Matrix β β ℂ) (hδ : δ = 1 - s ^ 2 + s ^ 8)
    (hG : Γ * Γ = 1) (hCG : C * Γ = -(Γ * C)) (hCC : C * C = (4 * s ^ 2 * (1 - s ^ 2)) • 1)
    (h0 : s = 0 → C = 0)
    (hDD : D * D = (1 - s ^ 2) • (Ep + Em)) (hDp : D * Ep = Em * D) (hDm : D * Em = Ep * D)
    (hpp : Ep * Ep = Ep) (hmm : Em * Em = Em) (hpm : Ep * Em = 0) (hmp : Em * Ep = 0)
    (hQQ : Q * Q' = (s ^ 6) • 1) (hQ : Q' * Q = (s ^ 6) • (Ep + Em))
    (hQp : Q * Ep = pp Γ * Q) (hQm : Q * Em = mm Γ * Q) (hQp' : Ep * Q' = Q' * pp Γ) (hQm' : Em * Q' = Q' * mm Γ)
    (hC : (2 * s) • (Q * D) = C * Q) (hC' : (2 * s) • (D * Q') = Q' * C) :
    let P := pp (C + (2 * s ^ 2 - 1) • Γ)
    uu s D Q Q' Ep Em Γ P * vv s D Q Q' Ep Em Γ P = δ • fromBlocks Ep 0 0 (mm Γ) ∧
    vv s D Q Q' Ep Em Γ P * uu s D Q Q' Ep Em Γ P = δ • fromBlocks Em 0 0 P := by
  obtain ⟨PP, a1, a2, a3, a4, a5, a6, a7, a8, TT⟩ := sand s Γ C hG hCG hCC
  intro P
  change P * P = P at PP
  change pp Γ * P * pp Γ = _ at a1
  change mm Γ * P * mm Γ = _ at a2
  change pp Γ * P * mm Γ = _ at a3
  change mm Γ * P * pp Γ = _ at a4
  change P * pp Γ * P = _ at a5
  change P * mm Γ * P = _ at a6
  have pC : pp Γ * C = C * mm Γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, hCG, one_mul, mul_one]; module
  have mC : mm Γ * C = C * pp Γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, hCG, one_mul, mul_one]; module
  have TP : (1 - (C + (2 * s ^ 2 - 1) • Γ)) * P = 0 := by
    have : 1 - (C + (2 * s ^ 2 - 1) • Γ) = (2 : ℂ) • mm (C + (2 * s ^ 2 - 1) • Γ) := by simp only [mm]; module
    rw [this, smul_mul_assoc, mp0 TT, smul_zero]
  have PT : P * (1 - (C + (2 * s ^ 2 - 1) • Γ)) = 0 := by
    have : 1 - (C + (2 * s ^ 2 - 1) • Γ) = (2 : ℂ) • mm (C + (2 * s ^ 2 - 1) • Γ) := by simp only [mm]; module
    rw [this, mul_smul_comm, pm0 TT, smul_zero]
  have DD2 : ∀ A : Matrix α α ℂ, D * (D * A) = (1 - s ^ 2) • ((Ep + Em) * A) := fun A => by
    rw [← Matrix.mul_assoc, hDD, smul_mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [uu, vv, fromBlocks_multiply, fromBlocks_smul]
    congr 1
    · have e1 : D * Em * (D * Ep) = (1 - s ^ 2) • Ep := by
        rw [hDp, ← Matrix.mul_assoc, Matrix.mul_assoc D Em Em, hmm, hDm, Matrix.mul_assoc, hDD, Matrix.mul_smul, mul_add,
          hpp, hpm, add_zero]
      have e2 : Q' * (pp Γ * P) * (P * (pp Γ * Q)) = (s ^ 8) • Ep := by
        calc _ = Q' * (pp Γ * (P * P) * pp Γ) * Q := by simp only [Matrix.mul_assoc]
          _ = s ^ 2 • (Q' * (pp Γ * Q)) := by
            rw [PP, a1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = _ := by rw [← Matrix.mul_assoc, ← hQp', Matrix.mul_assoc, hQ, Matrix.mul_smul, mul_add, hpp, hpm, add_zero,
                        smul_smul]; congr 1; ring
      rw [e1, Matrix.neg_mul, Matrix.mul_neg, neg_neg, e2, hδ]; module
    · have e1 : D * Em * (s • (Q' * mm Γ)) = (1 / 2 : ℂ) • (Q' * (C * mm Γ)) := by
        have : D * Em * (Q' * mm Γ) = D * Q' * mm Γ := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Em, hQm', Matrix.mul_assoc Q', m2 hG, Matrix.mul_assoc]
        rw [Matrix.mul_smul, this, ← Matrix.mul_assoc Q', ← hC', Matrix.smul_mul, smul_smul]; congr 1; ring
      have e2 : Q' * (pp Γ * P) * (P * mm Γ) = (1 / 2 : ℂ) • (Q' * (C * mm Γ)) := by
        calc _ = Q' * (pp Γ * (P * P) * mm Γ) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [PP, a3, Matrix.mul_smul]
      rw [e1, Matrix.neg_mul, e2, smul_zero, add_neg_cancel]
    · have e1 : s • (mm Γ * Q) * (D * Ep) = (1 / 2 : ℂ) • (mm Γ * C * Q) := by
        have : mm Γ * Q * (D * Ep) = mm Γ * (Q * D) := by
          rw [hDp, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQm, Matrix.mul_assoc (mm Γ) Q D, ← Matrix.mul_assoc, m2 hG]
        rw [Matrix.smul_mul, this, Matrix.mul_assoc, ← hC, Matrix.mul_smul, smul_smul]; congr 1; ring
      have e2 : mm Γ * P * (P * (pp Γ * Q)) = (1 / 2 : ℂ) • (mm Γ * C * Q) := by
        calc _ = (mm Γ * (P * P) * pp Γ) * Q := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [PP, a4, Matrix.smul_mul]
      rw [e1, Matrix.mul_neg, e2, smul_zero, add_neg_cancel]
    · have e1 : s • (mm Γ * Q) * (s • (Q' * mm Γ)) = s ^ 8 • mm Γ := by
        have : mm Γ * Q * (Q' * mm Γ) = s ^ 6 • mm Γ := by
          calc _ = mm Γ * (Q * Q') * mm Γ := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hQQ, Matrix.mul_smul, mul_one, Matrix.smul_mul, m2 hG]
        rw [Matrix.smul_mul, Matrix.mul_smul, this, smul_smul, smul_smul]; congr 1; ring
      have e2 : mm Γ * P * (P * mm Γ) = (1 - s ^ 2) • mm Γ := by
        calc _ = mm Γ * (P * P) * mm Γ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [PP, a2]
      rw [e1, e2, hδ]; module
  · rw [uu, vv, fromBlocks_multiply, fromBlocks_smul]
    congr 1
    · have e1 : D * Ep * (D * Em) = (1 - s ^ 2) • Em := by
        rw [hDm, ← Matrix.mul_assoc, Matrix.mul_assoc D Ep Ep, hpp, hDp, Matrix.mul_assoc, hDD, Matrix.mul_smul, mul_add,
          hmm, hmp, zero_add]
      have e2 : s • (Q' * mm Γ) * (s • (mm Γ * Q)) = s ^ 8 • Em := by
        have : Q' * mm Γ * (mm Γ * Q) = s ^ 6 • Em := by
          calc _ = Q' * (mm Γ * mm Γ) * Q := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [m2 hG, ← hQm', Matrix.mul_assoc, hQ, Matrix.mul_smul, mul_add, hmp, hmm, zero_add]
        rw [Matrix.smul_mul, Matrix.mul_smul, this, smul_smul, smul_smul]; congr 1; ring
      rw [e1, e2, hδ]; module
    · rw [smul_zero]
      by_cases hs : s = 0
      · have hP : P = mm Γ := by
          change pp _ = _
          rw [h0 hs, hs]; simp only [pp, mm]; module
        rw [hP, pm0 hG, hs]; simp
      · refine cancel4 (2 * s) (mul_ne_zero two_ne_zero hs) _ ?_
        have e1 : (2 * s) • (D * Ep * -(Q' * (pp Γ * P))) = -(Q' * (mm Γ * (C * P))) := by
          have : D * Ep * (Q' * (pp Γ * P)) = D * Q' * (pp Γ * P) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ep, hQp', Matrix.mul_assoc Q', ← Matrix.mul_assoc (pp Γ), p2 hG,
              ← Matrix.mul_assoc D]
          rw [Matrix.mul_neg, this, smul_neg, ← Matrix.smul_mul, hC', Matrix.mul_assoc, ← Matrix.mul_assoc C, ← mC,
            Matrix.mul_assoc]
        have e2 : (2 * s) • (s • (Q' * mm Γ) * (mm Γ * P)) = Q' * (mm Γ * ((2 * s ^ 2) • P)) := by
          have : Q' * mm Γ * (mm Γ * P) = Q' * (mm Γ * P) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (mm Γ), m2 hG]
          rw [Matrix.smul_mul, this, smul_smul, Matrix.mul_smul, Matrix.mul_smul]; congr 1; ring
        have e3 : mm Γ * ((2 * s ^ 2) • P) - mm Γ * (C * P) = 0 := by
          have : mm Γ * ((2 * s ^ 2) • P) - mm Γ * (C * P) = mm Γ * ((2 * s ^ 2) • 1 - C) * P := by
            simp only [Matrix.mul_assoc, sub_mul, mul_sub, Matrix.smul_mul, one_mul]
          rw [this, a7, Matrix.mul_assoc, TP, Matrix.mul_zero]
        rw [smul_add, e1, e2, neg_add_eq_sub, ← Matrix.mul_sub, e3, Matrix.mul_zero]
    · rw [smul_zero]
      by_cases hs : s = 0
      · have hP : P = mm Γ := by
          change pp _ = _
          rw [h0 hs, hs]; simp only [pp, mm]; module
        have h1 : mm Γ * (pp Γ * Q) = 0 := by rw [← Matrix.mul_assoc, mp0 hG, Matrix.zero_mul]
        rw [hP, h1, hs]; simp
      · refine cancel4 (2 * s) (mul_ne_zero two_ne_zero hs) _ ?_
        have e1 : (2 * s) • (-(P * (pp Γ * Q)) * (D * Em)) = -(P * (C * mm Γ) * Q) := by
          have : P * (pp Γ * Q) * (D * Em) = P * (pp Γ * (Q * D)) := by
            rw [hDm, Matrix.mul_assoc, Matrix.mul_assoc (pp Γ), ← Matrix.mul_assoc Q, hQp, Matrix.mul_assoc (pp Γ) Q D,
              ← Matrix.mul_assoc (pp Γ), p2 hG]
          rw [Matrix.neg_mul, this, smul_neg, ← Matrix.mul_smul, ← Matrix.mul_smul, hC, ← pC]
          simp only [Matrix.mul_assoc]
        have e2 : (2 * s) • (P * mm Γ * (s • (mm Γ * Q))) = P * ((2 * s ^ 2) • mm Γ) * Q := by
          have : P * mm Γ * (mm Γ * Q) = P * mm Γ * Q := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (mm Γ), m2 hG, Matrix.mul_assoc]
          rw [Matrix.mul_smul, this, smul_smul, Matrix.mul_smul, Matrix.smul_mul]; congr 1; ring
        have e3 : P * ((2 * s ^ 2) • mm Γ) - P * (C * mm Γ) = 0 := by
          have : P * ((2 * s ^ 2) • mm Γ) - P * (C * mm Γ) = P * (((2 * s ^ 2) • 1 - C) * mm Γ) := by
            simp only [sub_mul, mul_sub, Matrix.smul_mul, one_mul]
          rw [this, a8, ← Matrix.mul_assoc, PT, Matrix.zero_mul]
        rw [smul_add, e1, e2, neg_add_eq_sub, ← Matrix.sub_mul, e3, Matrix.zero_mul]
    · have e1 : P * (pp Γ * Q) * (Q' * (pp Γ * P)) = s ^ 8 • P := by
        calc _ = P * (pp Γ * (Q * Q') * pp Γ) * P := by simp only [Matrix.mul_assoc]
          _ = s ^ 6 • (P * pp Γ * P) := by
            rw [hQQ, Matrix.mul_smul, mul_one, Matrix.smul_mul, p2 hG, Matrix.mul_smul, Matrix.smul_mul]
          _ = _ := by rw [a5, smul_smul]; congr 1; ring
      have e2 : P * mm Γ * (mm Γ * P) = (1 - s ^ 2) • P := by
        calc _ = P * (mm Γ * mm Γ) * P := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [m2 hG, a6]
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, e1, e2, hδ]; module
end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma eY : (fromBlocks 1 0 0 (-1) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) * fromBlocks 1 0 0 (-1) = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one]; simp

/-- Pointwise data on the doubled space. -/
lemma ydata (s : ℂ) (γ x : Matrix κ κ ℂ) (hG : γ * γ = 1) (hx : x * γ = -(γ * x))
    (hxx : x * x = (4 * s ^ 2 * (1 - s ^ 2)) • 1) :
    let e := pp (x + (2 * s ^ 2 - 1) • γ)
    let ε : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fromBlocks 1 0 0 (-1)
    let E : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fromBlocks e 0 0 (mm γ)
    let h : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fromBlocks 0 (e * mm γ) (mm γ * e) 0
    let q : Matrix κ (κ ⊕ κ) ℂ := fromCols (pp γ * e) (s • mm γ)
    let q' : Matrix (κ ⊕ κ) κ ℂ := fromRows (e * pp γ) (s • mm γ)
    e * e = e ∧ E * E = E ∧ ε * E = E * ε ∧ h * E = h ∧ E * h = h ∧ ε * h = -(h * ε) ∧ h * h = (1 - s ^ 2) • E ∧
    q * E = q ∧ E * q' = q' ∧ γ * q = q * ε ∧ ε * q' = q' * γ ∧ q * q' = s ^ 2 • 1 ∧ q' * q = s ^ 2 • E ∧
    (2 * s) • (q * h) = x * q ∧ (2 * s) • (h * q') = q' * x := by
  obtain ⟨PP, a1, a2, a3, a4, a5, a6, a7, a8, TT⟩ := sand s γ x hG hx hxx
  intro e ε E h q q'
  change e * e = e at PP
  change pp γ * e * pp γ = _ at a1
  change mm γ * e * mm γ = _ at a2
  change pp γ * e * mm γ = _ at a3
  change mm γ * e * pp γ = _ at a4
  change e * pp γ * e = _ at a5
  change e * mm γ * e = _ at a6
  have ff := m2 hG
  have pC : pp γ * x = x * mm γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, hx, one_mul, mul_one]; module
  have mC : mm γ * x = x * pp γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, hx, one_mul, mul_one]; module
  have TP : (1 - (x + (2 * s ^ 2 - 1) • γ)) * e = 0 := by
    have : 1 - (x + (2 * s ^ 2 - 1) • γ) = (2 : ℂ) • mm (x + (2 * s ^ 2 - 1) • γ) := by simp only [mm]; module
    rw [this, smul_mul_assoc, mp0 TT, smul_zero]
  have PT : e * (1 - (x + (2 * s ^ 2 - 1) • γ)) = 0 := by
    have : 1 - (x + (2 * s ^ 2 - 1) • γ) = (2 : ℂ) • mm (x + (2 * s ^ 2 - 1) • γ) := by simp only [mm]; module
    rw [this, mul_smul_comm, pm0 TT, smul_zero]
  refine ⟨PP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [E, fromBlocks_multiply, PP, ff, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  · simp only [E, ε, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, neg_zero]
  · simp only [E, h, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc, PP, ff]
  · simp only [E, h, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_assoc, PP, ff]
  · simp only [ε, h, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, fromBlocks_neg, neg_neg, neg_zero]
  · simp only [E, h, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_smul, smul_zero]
    congr 1
    · rw [← a6, Matrix.mul_assoc, ← Matrix.mul_assoc (mm γ), ff, ← Matrix.mul_assoc]
    · rw [← a2, Matrix.mul_assoc, ← Matrix.mul_assoc e, PP, ← Matrix.mul_assoc]
  · simp only [E, q, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc, PP, ff,
      Matrix.smul_mul]
  · simp only [E, q', fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_assoc, PP, ff,
      Matrix.mul_smul, smul_zero]
  · simp only [ε, q, fromCols_mul_fromBlocks, mul_fromCols, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
      Matrix.mul_one, Matrix.mul_smul, gm hG, ← Matrix.mul_assoc, gp hG, smul_neg]
  · simp only [ε, q', fromBlocks_mul_fromRows, fromRows_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
      Matrix.one_mul, Matrix.smul_mul, mg hG, Matrix.mul_assoc, pg hG, smul_neg]
  · have e1 : pp γ * e * (e * pp γ) = s ^ 2 • pp γ := by
      rw [← a1, Matrix.mul_assoc, ← Matrix.mul_assoc e, PP, ← Matrix.mul_assoc]
    simp only [q, q', fromCols_mul_fromRows, e1, Matrix.smul_mul, Matrix.mul_smul, ff, smul_smul]
    rw [← pm γ]; module
  · have e1 : e * pp γ * (pp γ * e) = s ^ 2 • e := by
      rw [← a5, Matrix.mul_assoc, ← Matrix.mul_assoc (pp γ), p2 hG, ← Matrix.mul_assoc]
    have e2 : e * pp γ * mm γ = 0 := by rw [Matrix.mul_assoc, pm0 hG, Matrix.mul_zero]
    have e3 : mm γ * (pp γ * e) = 0 := by rw [← Matrix.mul_assoc, mp0 hG, Matrix.zero_mul]
    simp only [q, q', E, fromRows_mul_fromCols, e1, e2, e3, Matrix.smul_mul, Matrix.mul_smul, ff, smul_smul, smul_zero,
      fromBlocks_smul, pow_two]
  · have e1 : x * (pp γ * e) = (2 * s ^ 2) • (mm γ * e) := by
      have : mm γ * ((2 * s ^ 2) • 1 - x) * e = 0 := by rw [a7, Matrix.mul_assoc, TP, Matrix.mul_zero]
      rw [mul_sub, sub_mul, mul_smul_comm, mul_one, mC, smul_mul_assoc, sub_eq_zero] at this
      rw [this, Matrix.mul_assoc]
    have e2 : pp γ * e * (e * mm γ) = (1 / 2 : ℂ) • (x * mm γ) := by
      rw [← a3, Matrix.mul_assoc, ← Matrix.mul_assoc e, PP, ← Matrix.mul_assoc]
    have e3 : mm γ * (mm γ * e) = mm γ * e := by rw [← Matrix.mul_assoc, ff]
    simp only [q, h, fromCols_mul_fromBlocks, mul_fromCols, Matrix.mul_zero, add_zero, zero_add, e1, e2, e3,
      Matrix.smul_mul, Matrix.mul_smul]
    ext i (j | j)
    · simp only [Matrix.smul_apply, fromCols_apply_inl, smul_eq_mul]; ring
    · simp only [Matrix.smul_apply, fromCols_apply_inr, smul_eq_mul]; ring
  · have e1 : e * pp γ * x = (2 * s ^ 2) • (e * mm γ) := by
      have : e * (((2 * s ^ 2) • 1 - x) * mm γ) = 0 := by rw [a8, ← Matrix.mul_assoc, PT, Matrix.zero_mul]
      rw [sub_mul, mul_sub, smul_mul_assoc, one_mul, ← pC, mul_smul_comm, sub_eq_zero] at this
      rw [this, Matrix.mul_assoc]
    have e2 : mm γ * e * (e * pp γ) = (1 / 2 : ℂ) • (mm γ * x) := by
      rw [← a4, Matrix.mul_assoc, ← Matrix.mul_assoc e, PP, ← Matrix.mul_assoc]
    have e3 : e * mm γ * mm γ = e * mm γ := by rw [Matrix.mul_assoc, ff]
    simp only [q', h, fromBlocks_mul_fromRows, fromRows_mul, Matrix.zero_mul, add_zero, zero_add, e1, e2, e3,
      Matrix.smul_mul, Matrix.mul_smul, smul_zero]
    ext (i | i) j
    · simp only [Matrix.smul_apply, fromRows_apply_inl, smul_eq_mul]; ring
    · simp only [Matrix.smul_apply, fromRows_apply_inr, smul_eq_mul]; ring
end

section
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Even and odd part of the third tensor power. -/
def evp (A B : Matrix ι ι ℂ) : Matrix (ι × ι × ι) (ι × ι × ι) ℂ := t3 A A A + (t3 A B B + t3 B B A + t3 B A B)
/-- The odd operator on the third tensor power. -/
noncomputable def DD (r : ℂ) (ε E h : Matrix ι ι ℂ) : Matrix (ι × ι × ι) (ι × ι × ι) ℂ :=
  r • ((ct ε 0 h + ct ε 1 h + ct ε 2 h) * t3 E E E)
noncomputable def CC (r : ℂ) (γ x : Matrix κ κ ℂ) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ :=
  r • (ct γ 0 x + ct γ 1 x + ct γ 2 x)

lemma ev_eq (ε A B : Matrix ι ι ℂ) (h1 : ε * A = A) (h2 : ε * B = -B) :
    evp A B = pp (t3 ε ε ε) * t3 (A + B) (A + B) (A + B) ∧ evp B A = mm (t3 ε ε ε) * t3 (A + B) (A + B) (A + B) := by
  have h3 : ε * (A + B) = A + -B := by rw [mul_add, h1, h2]
  constructor
  · simp only [pp, smul_mul_assoc, add_mul, one_mul, t3_mul, h3]
    simp only [evp, t3_add1, t3_add2, t3_add3, t3_ng1, t3_ng2, t3_ng3]; module
  · simp only [mm, smul_mul_assoc, sub_mul, one_mul, t3_mul, h3]
    simp only [evp, t3_add1, t3_add2, t3_add3, t3_ng1, t3_ng2, t3_ng3]; module

/-- All hypotheses of `big` for the third tensor power. -/
lemma cubedata (s r : ℂ) (hr : r * r = 1 / 3) (γ x : Matrix κ κ ℂ) (ε A B h : Matrix ι ι ℂ) (q : Matrix κ ι ℂ)
    (q' : Matrix ι κ ℂ) (hG : γ * γ = 1) (hx : γ * x = -(x * γ)) (hxx : x * x = (4 * s ^ 2 * (1 - s ^ 2)) • 1)
    (hε : ε * ε = 1) (h1 : ε * A = A) (h2 : ε * B = -B)
    (EE : (A + B) * (A + B) = A + B) (εE : ε * (A + B) = (A + B) * ε) (hE : h * (A + B) = h) (Eh : (A + B) * h = h)
    (εh : ε * h = -(h * ε)) (hh : h * h = (1 - s ^ 2) • (A + B)) (qE : q * (A + B) = q) (Eq' : (A + B) * q' = q')
    (γq : γ * q = q * ε) (εq : ε * q' = q' * γ) (qq : q * q' = s ^ 2 • 1) (q'q : q' * q = s ^ 2 • (A + B))
    (qh : (2 * s) • (q * h) = x * q) (hq : (2 * s) • (h * q') = q' * x) :
    let D := DD r ε (A + B) h
    let Q := t3 q q q
    let Q' := t3 q' q' q'
    let Ep := evp A B
    let Em := evp B A
    let Γ := t3 γ γ γ
    let C := CC r γ x
    Γ * Γ = 1 ∧ C * Γ = -(Γ * C) ∧ C * C = (4 * s ^ 2 * (1 - s ^ 2)) • 1 ∧
    D * D = (1 - s ^ 2) • (Ep + Em) ∧ D * Ep = Em * D ∧ D * Em = Ep * D ∧
    Ep * Ep = Ep ∧ Em * Em = Em ∧ Ep * Em = 0 ∧ Em * Ep = 0 ∧
    Q * Q' = (s ^ 6) • 1 ∧ Q' * Q = (s ^ 6) • (Ep + Em) ∧
    Q * Ep = pp Γ * Q ∧ Q * Em = mm Γ * Q ∧ Ep * Q' = Q' * pp Γ ∧ Em * Q' = Q' * mm Γ ∧
    (2 * s) • (Q * D) = C * Q ∧ (2 * s) • (D * Q') = Q' * C := by
  obtain ⟨ep, em⟩ := ev_eq ε A B h1 h2
  intro D Q Q' Ep Em Γ C
  change Ep = _ at ep
  change Em = _ at em
  have hD : D = r • ((ct ε 0 h + ct ε 1 h + ct ε 2 h) * t3 (A + B) (A + B) (A + B)) := rfl
  generalize A + B = E at *
  have GG : Γ * Γ = 1 := by simp only [Γ, t3_mul, hG, t3_one]
  have ee : t3 ε ε ε * t3 ε ε ε = 1 := by simp only [t3_mul, hε, t3_one]
  have WW : t3 E E E * t3 E E E = t3 E E E := by simp only [t3_mul, EE]
  have eW : t3 ε ε ε * t3 E E E = t3 E E E * t3 ε ε ε := by simp only [t3_mul, εE]
  have pW : pp (t3 ε ε ε) * t3 E E E = t3 E E E * pp (t3 ε ε ε) := by
    simp only [pp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, eW]
  have mW : mm (t3 ε ε ε) * t3 E E E = t3 E E E * mm (t3 ε ε ε) := by
    simp only [mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, eW]
  let D0 := ct ε 0 h + ct ε 1 h + ct ε 2 h
  have DW : D0 * t3 E E E = t3 E E E * D0 := by
    simp only [D0, ct, add_mul, mul_add, t3_mul, one_mul, mul_one, hE, Eh, εE]
  have De : D0 * t3 ε ε ε = -(t3 ε ε ε * D0) := by
    simp only [D0, add_mul, mul_add, ct_G hε _ _ εh]; abel
  have Dp : D0 * pp (t3 ε ε ε) = mm (t3 ε ε ε) * D0 := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, De, one_mul, mul_one]; module
  have Dm : D0 * mm (t3 ε ε ε) = pp (t3 ε ε ε) * D0 := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, De, one_mul, mul_one]; module
  have hD' : D = r • (t3 E E E * D0) := by rw [hD, ← DW]
  have sum : Ep + Em = t3 E E E := by rw [ep, em, ← add_mul, pm, one_mul]
  have QW : Q * t3 E E E = Q := by simp only [Q, t3_mul, qE]
  have WQ : t3 E E E * Q' = Q' := by simp only [Q', t3_mul, Eq']
  have Qe : Q * t3 ε ε ε = Γ * Q := by simp only [Q, Γ, t3_mul, γq]
  have eQ : t3 ε ε ε * Q' = Q' * Γ := by simp only [Q', Γ, t3_mul, εq]
  have Qp : Q * pp (t3 ε ε ε) = pp Γ * Q := by
    simp only [pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Qe]
  have Qm : Q * mm (t3 ε ε ε) = mm Γ * Q := by
    simp only [mm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Qe]
  have pQ : pp (t3 ε ε ε) * Q' = Q' * pp Γ := by
    simp only [pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, eQ]
  have mQ : mm (t3 ε ε ε) * Q' = Q' * mm Γ := by
    simp only [mm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, eQ]
  refine ⟨GG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [C, CC, Γ, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, ct_G hG _ _ hx]; module
  · simp only [C, CC]
    rw [smul_mul_smul_comm, hr, ct_sq hG x hx, hxx]
    simp only [t3_sm1, t3_sm2, t3_sm3, t3_one]; module
  · have e1 : D0 * D0 * t3 E E E = (3 * (1 - s ^ 2)) • t3 E E E := by
      have : D0 * D0 = _ := ct_sq hε h εh
      rw [this, hh]
      simp only [t3_sm1, t3_sm2, t3_sm3, add_mul, smul_mul_assoc, t3_mul, EE, one_mul]; module
    rw [sum]
    calc D * D = (r * r) • (D0 * D0 * t3 E E E) := by
          rw [hD, smul_mul_smul_comm]; congr 1
          calc _ = D0 * (t3 E E E * D0) * t3 E E E := by simp only [Matrix.mul_assoc, D0]
            _ = D0 * D0 * (t3 E E E * t3 E E E) := by rw [← DW]; simp only [Matrix.mul_assoc]
            _ = _ := by rw [WW]
      _ = _ := by rw [e1, hr, smul_smul]; congr 1; ring
  · rw [ep, em, hD, smul_mul_assoc, mul_smul_comm]; congr 1
    calc _ = D0 * (t3 E E E * (pp (t3 ε ε ε) * t3 E E E)) := by simp only [Matrix.mul_assoc, D0]
      _ = D0 * pp (t3 ε ε ε) * (t3 E E E * t3 E E E) := by rw [← Matrix.mul_assoc (t3 E E E), ← pW]; simp only [Matrix.mul_assoc]
      _ = mm (t3 ε ε ε) * (D0 * t3 E E E) * t3 E E E := by rw [Dp]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [DW]; simp only [Matrix.mul_assoc]; rw [← DW]
  · rw [ep, em, hD, smul_mul_assoc, mul_smul_comm]; congr 1
    calc _ = D0 * (t3 E E E * (mm (t3 ε ε ε) * t3 E E E)) := by simp only [Matrix.mul_assoc, D0]
      _ = D0 * mm (t3 ε ε ε) * (t3 E E E * t3 E E E) := by rw [← Matrix.mul_assoc (t3 E E E), ← mW]; simp only [Matrix.mul_assoc]
      _ = pp (t3 ε ε ε) * (D0 * t3 E E E) * t3 E E E := by rw [Dm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [DW]; simp only [Matrix.mul_assoc]; rw [← DW]
  · rw [ep, Matrix.mul_assoc, ← Matrix.mul_assoc (t3 E E E), ← pW, Matrix.mul_assoc, WW, ← Matrix.mul_assoc, p2 ee]
  · rw [em, Matrix.mul_assoc, ← Matrix.mul_assoc (t3 E E E), ← mW, Matrix.mul_assoc, WW, ← Matrix.mul_assoc, m2 ee]
  · rw [ep, em, Matrix.mul_assoc, ← Matrix.mul_assoc (t3 E E E), ← mW, Matrix.mul_assoc, WW, ← Matrix.mul_assoc, pm0 ee,
      Matrix.zero_mul]
  · rw [ep, em, Matrix.mul_assoc, ← Matrix.mul_assoc (t3 E E E), ← pW, Matrix.mul_assoc, WW, ← Matrix.mul_assoc, mp0 ee,
      Matrix.zero_mul]
  · simp only [Q, Q', t3_mul, qq, t3_sm1, t3_sm2, t3_sm3, t3_one, smul_smul]; congr 1; ring
  · rw [sum]; simp only [Q, Q', t3_mul, q'q, t3_sm1, t3_sm2, t3_sm3, t3_one, smul_smul]; congr 1; ring
  · rw [ep, ← Matrix.mul_assoc, Qp, Matrix.mul_assoc, QW]
  · rw [em, ← Matrix.mul_assoc, Qm, Matrix.mul_assoc, QW]
  · rw [ep, Matrix.mul_assoc, WQ, pQ]
  · rw [em, Matrix.mul_assoc, WQ, mQ]
  · have e1 : (2 * s) • (Q * D0) = (ct γ 0 x + ct γ 1 x + ct γ 2 x) * Q := by
      simp only [Q, D0, ct, Matrix.mul_add, Matrix.add_mul, t3_mul, Matrix.mul_one, Matrix.one_mul, smul_add,
        ← t3_sm1, ← γq, ← qh]
      simp only [t3_sm1, t3_sm2, t3_sm3]
    rw [hD', Matrix.mul_smul, ← Matrix.mul_assoc, QW, smul_comm, e1]
    simp only [C, CC, Matrix.smul_mul]
  · have e1 : (2 * s) • (D0 * Q') = Q' * (ct γ 0 x + ct γ 1 x + ct γ 2 x) := by
      simp only [Q', D0, ct, Matrix.mul_add, Matrix.add_mul, t3_mul, Matrix.mul_one, Matrix.one_mul, smul_add,
        ← εq, ← hq]
      simp only [t3_sm1, t3_sm2, t3_sm3]
    rw [hD, Matrix.smul_mul, Matrix.mul_assoc, WQ, smul_comm, e1]
    simp only [C, CC, Matrix.mul_smul]
end

/-- Eigenprojection of a matrix of order three. -/
noncomputable def ex {κ : Type} [Fintype κ] [DecidableEq κ] (x : ℂ) (R : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (1 / 3 : ℂ) • (1 + x • R + x ^ 2 • (R * R))

section
variable {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

lemma ex_R (x : ℂ) (hx : x ^ 3 = 1) (R : Matrix κ κ ℂ) (hR : R * R * R = 1) : ex x R * R = x ^ 2 • ex x R := by
  have h6 : x ^ 2 * ((1 / 3) * x) = 1 / 3 := by linear_combination (1 / 3) * hx
  have h7 : x ^ 2 * ((1 / 3) * x ^ 2) = (1 / 3) * x := by linear_combination (1 / 3) * x * hx
  simp only [ex, smul_mul_assoc, add_mul, one_mul, hR, smul_add, smul_smul, h6, h7]
  module

lemma ex_idem (x : ℂ) (hx : x ^ 3 = 1) (R : Matrix κ κ ℂ) (hR : R * R * R = 1) : ex x R * ex x R = ex x R := by
  have h1 := ex_R x hx R hR
  have h4 : x * x ^ 2 = 1 := by rw [← hx]; ring
  have h5 : x ^ 2 * x ^ 2 * x ^ 2 = 1 := by linear_combination (x ^ 3 + 1) * hx
  have h : ex x R * ((1 / 3 : ℂ) • (1 + x • R + x ^ 2 • (R * R))) = ex x R := by
    rw [mul_smul_comm, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, ← Matrix.mul_assoc, h1, smul_mul_assoc, h1,
      smul_smul, smul_smul, smul_smul, h4, h5]
    module
  exact h

lemma ex_comm (x : ℂ) (A : Matrix κ μ ℂ) (R : Matrix κ κ ℂ) (R' : Matrix μ μ ℂ) (h : R * A = A * R') :
    ex x R * A = A * ex x R' := by
  have h2 : R * R * A = A * (R' * R') := by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  simp only [ex, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h, h2, Matrix.one_mul, Matrix.mul_one]
end

section
variable {X : Type} [TopologicalSpace X] {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- An induced C3-bundle has the class of its base in each eigenbundle. -/
lemma ind_iso (x : ℂ) (hx : x ^ 3 = 1) (R : Matrix κ κ ℂ) (hR : R * R * R = 1) (F I : X → Matrix κ κ ℂ)
    (hF : Continuous F) (hi : (∀ c, F c * F c = F c)) (h1 : ∀ c, F c * R * F c = 0) (h2 : ∀ c, F c * (R * R) * F c = 0)
    (hI : ∀ c, I c = F c + R * F c * (R * R) + R * R * F c * R) :
    (∃ (u : X → Matrix κ κ ℂ) (v : X → Matrix κ κ ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((I c * ex x R))) ∧ ∀ c, v c * u c = F c) := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r * r = 3 := ⟨((√3 : ℝ) : ℂ), by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num⟩
  have eR := ex_R x hx R hR
  have eRR : ex x R * (R * R) = x • ex x R := by
    rw [← Matrix.mul_assoc, eR, smul_mul_assoc, eR, smul_smul]; congr 1; linear_combination x * hx
  have hR' : R * (R * R) = 1 := by rw [← Matrix.mul_assoc, hR]
  refine ⟨fun c => r • (ex x R * F c), fun c => r • (F c * ex x R), (continuous_const.matrix_mul hF).const_smul r,
    (hF.matrix_mul continuous_const).const_smul r, fun c => ?_, fun c => ?_⟩
  · beta_reduce
    have c1 : I c * R = R * I c := by
      rw [hI]
      simp only [add_mul, mul_add, Matrix.mul_assoc]
      have e1 : R * (R * R) = 1 := hR'
      have e2 : R * (R * (R * (F c * R))) = F c * R := by
        rw [← Matrix.mul_assoc R R, ← Matrix.mul_assoc, hR, Matrix.one_mul]
      rw [e1, e2, mul_one]; abel
    have c2 : I c * ex x R = ex x R * I c := (ex_comm x (I c) R R c1.symm).symm
    have e3 : ex x R * F c * ex x R = (1 / 3 : ℂ) • (ex x R * I c) := by
      have : ex x R * I c = ex x R * F c + x ^ 2 • (ex x R * F c * (R * R)) + x • (ex x R * F c * R) := by
        rw [hI, mul_add, mul_add]
        congr 1
        · congr 1
          rw [Matrix.mul_assoc R, ← Matrix.mul_assoc, eR, smul_mul_assoc, Matrix.mul_assoc]
        · rw [Matrix.mul_assoc (R * R), ← Matrix.mul_assoc, eRR, smul_mul_assoc, Matrix.mul_assoc]
      rw [this]
      nth_rw 2 [ex]
      simp only [mul_smul_comm, mul_add, mul_one]; module
    rw [c2, smul_mul_smul_comm, hr]
    have : ex x R * F c * (F c * ex x R) = ex x R * F c * ex x R := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F c), hi, Matrix.mul_assoc]
    rw [this, e3, smul_smul]; norm_num
  · beta_reduce
    have : F c * ex x R * (ex x R * F c) = (1 / 3 : ℂ) • F c := by
      calc _ = F c * (ex x R * ex x R) * F c := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [ex_idem x hx R hR]
          simp only [ex, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, h1, h2, hi]; module
    rw [smul_mul_smul_comm, hr, this, smul_smul]; norm_num

/-- Sum of two orthogonal idempotents. -/
lemma orth_iso (F G : X → Matrix κ κ ℂ) (hF : Continuous F) (hG : Continuous G) (iF : (∀ c, F c * F c = F c)) (iG : (∀ c, G c * G c = G c))
    (h1 : ∀ c, F c * G c = 0) (h2 : ∀ c, G c * F c = 0) :
    (∃ (u : X → Matrix κ (κ ⊕ κ) ℂ) (v : X → Matrix (κ ⊕ κ) κ ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((F c + G c))) ∧ ∀ c, v c * u c = (fromBlocks (F c) 0 0 (G c))) := by
  refine ⟨fun c => fromCols (F c) (G c), fun c => fromRows (F c) (G c),
    continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_, fun c => ?_, fun c => ?_⟩
  · rcases j with j | j
    · exact hF.matrix_elem i j
    · exact hG.matrix_elem i j
  · rcases i with i | i
    · exact hF.matrix_elem i j
    · exact hG.matrix_elem i j
  · beta_reduce; rw [fromCols_mul_fromRows, iF, iG]
  · beta_reduce; rw [fromRows_mul_fromCols, iF, iG, h1, h2]
end

/-- The abstract class monoid, as a predicate on a family of classes. -/
def IsCl (X : Type) [TopologicalSpace X] (M : Type) [AddCommMonoid M]
    (cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℂ) → M) : Prop :=
    (∀ (κ μ : Type) [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (e : X → Matrix κ κ ℂ)
      (f : X → Matrix μ μ ℂ), Continuous e → (∀ c, e c * e c = e c) → Continuous f → (∀ c, f c * f c = f c) →
      (cl κ e = cl μ f ↔ (∃ (u : X → Matrix κ μ ℂ) (v : X → Matrix μ κ ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c))) ∧
    (∀ (κ μ : Type) [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (e : X → Matrix κ κ ℂ)
      (f : X → Matrix μ μ ℂ), Continuous e → (∀ c, e c * e c = e c) → Continuous f → (∀ c, f c * f c = f c) →
      cl (κ ⊕ μ) (fun c => fromBlocks (e c) 0 0 (f c)) = cl κ e + cl μ f)

section
variable {X : Type} [TopologicalSpace X] {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℂ) → M} (H : IsCl X M cl)
    {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
include H

lemma cl_orth (F G : X → Matrix κ κ ℂ) (hF : Continuous F) (hG : Continuous G) (iF : (∀ c, F c * F c = F c)) (iG : (∀ c, G c * G c = G c))
    (h1 : ∀ c, F c * G c = 0) (h2 : ∀ c, G c * F c = 0) :
    cl κ (fun c => F c + G c) = cl κ F + cl κ G := by
  rw [← H.2 κ κ F G hF iF hG iG]
  refine (H.1 _ _ _ _ (hF.add hG) (fun c => ?_) (jcont hF hG) (jid iF iG)).2 (orth_iso F G hF hG iF iG h1 h2)
  change (F c + G c) * (F c + G c) = F c + G c
  rw [add_mul, mul_add, mul_add, iF, iG, h1, h2, add_zero, zero_add]

lemma cl_zero (F : X → Matrix κ κ ℂ) (h : ∀ c, F c = 0) : cl κ F = cl (Fin 0) (fun _ => 1) := by
  refine (H.1 _ _ _ _ (by rw [show F = fun _ => 0 from funext h]; exact continuous_const) (fun c => by rw [h, mul_zero])
    continuous_const (fun _ => one_mul 1)).2 ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const,
      fun c => by simp [h], fun c => Subsingleton.elim _ _⟩

lemma cl_fin (p q : ℕ) : cl (Fin (p + q)) (fun _ => 1) = cl (Fin p) (fun _ => 1) + cl (Fin q) (fun _ => 1) := by
  rw [← H.2 _ _ _ _ continuous_const (fun _ => one_mul 1) continuous_const (fun _ => one_mul 1)]
  refine (H.1 _ _ _ _ continuous_const (fun _ => one_mul 1) (jcont continuous_const continuous_const)
    (jid (fun _ => one_mul 1) (fun _ => one_mul 1))).2 (jperm continuous_const (fun _ => one_mul 1) finSumFinEquiv
      fun c => ?_)
  rw [fromBlocks_one, submatrix_one_equiv]

/-- A finite orthogonal family. -/
lemma cl_sum {K : Type} [DecidableEq K] (F : K → X → Matrix κ κ ℂ) (hF : ∀ k, Continuous (F k))
    (hi : ∀ k, (∀ c, F k c * F k c = F k c)) (ho : ∀ k l, k ≠ l → ∀ c, F k c * F l c = 0) (s : Finset K) :
    cl κ (fun c => ∑ k ∈ s, F k c) = cl (Fin 0) (fun _ => 1) + ∑ k ∈ s, cl κ (F k) := by
  induction s using Finset.induction_on with
  | empty =>
    have h := cl_fin H 0 0
    simp only [Finset.sum_empty, add_zero]
    exact cl_zero H _ fun _ => rfl
  | insert k s hk ih =>
    have e1 : (fun c => ∑ l ∈ insert k s, F l c) = fun c => F k c + ∑ l ∈ s, F l c := by
      funext c; rw [Finset.sum_insert hk]
    rw [e1, Finset.sum_insert hk, add_left_comm, ← ih]
    refine cl_orth H (F k) (fun c => ∑ l ∈ s, F l c) (hF k) (continuous_finset_sum _ fun l _ => hF l) (hi k) ?_ ?_ ?_
    · intro c
      beta_reduce
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem l hl fun m _ hm => ho l m hm.symm c, hi]
    · intro c
      beta_reduce
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun l hl => ho k l (fun h => hk (h ▸ hl)) c
    · intro c
      beta_reduce
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun l hl => ho l k (fun h => hk (h ▸ hl)) c

lemma cl_const (E : Matrix κ κ ℂ) (hE : E * E = E) : ∃ n : ℕ, cl κ (fun _ => E) = cl (Fin n) (fun _ => 1) := by
  obtain ⟨n, h⟩ := const_triv (X := X) E hE
  exact ⟨n, (H.1 _ _ _ _ continuous_const (fun _ => hE) continuous_const (fun _ => one_mul 1)).2 h⟩

/-- An idempotent and its complement. -/
lemma cl_compl (F : X → Matrix κ κ ℂ) (hF : Continuous F) (hi : (∀ c, F c * F c = F c)) :
    ∃ G : M, ∃ n : ℕ, cl κ F + G = cl (Fin n) (fun _ => 1) := by
  obtain ⟨n, hn⟩ := cl_const H (1 : Matrix κ κ ℂ) (one_mul 1)
  refine ⟨cl κ (fun c => 1 - F c), n, ?_⟩
  rw [← hn, ← cl_orth H F (fun c => 1 - F c) hF (continuous_const.sub hF) hi]
  · congr 1; funext c; simp
  · intro c; beta_reduce; rw [mul_sub, sub_mul, sub_mul, hi, one_mul, one_mul, mul_one]; abel
  · intro c; beta_reduce; rw [mul_sub, hi, mul_one, sub_self]
  · intro c; beta_reduce; rw [sub_mul, hi, one_mul, sub_self]
end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma CC_ct (r : ℂ) {γ : Matrix κ κ ℂ} (hγ : γ * γ = 1) (k : Fin 3) (y z : Matrix κ κ ℂ) (hy : γ * y = -(y * γ))
    (hz : γ * z = -(z * γ)) (h : y * z = -(z * y)) : CC r γ y * ct γ k z = -(ct γ k z * CC r γ y) := by
  simp only [CC, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, ct_anti hγ _ k y z hy hz h]; module

lemma CC_anti (r : ℂ) {γ : Matrix κ κ ℂ} (hγ : γ * γ = 1) (y z : Matrix κ κ ℂ) (hy : γ * y = -(y * γ))
    (hz : γ * z = -(z * γ)) (h : y * z = -(z * y)) : CC r γ y * CC r γ z = -(CC r γ z * CC r γ y) := by
  have : CC r γ z = r • (ct γ 0 z + ct γ 1 z + ct γ 2 z) := rfl
  rw [this]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, CC_ct r hγ _ y z hy hz h]; module

lemma prod_ct {γ : Matrix κ κ ℂ} (hγ : γ * γ = 1) (r : ℂ) (k : Fin 3) (y : Matrix κ κ ℂ) (hy : γ * y = -(y * γ)) :
    ∀ L : List (Matrix κ κ ℂ), (∀ z ∈ L, γ * z = -(z * γ) ∧ y * z = -(z * y)) →
      (L.map (CC r γ)).prod * ct γ k y = (-1 : ℂ) ^ L.length • (ct γ k y * (L.map (CC r γ)).prod) := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons z L ih =>
    intro h
    have h1 := ih fun z' hz' => h z' (List.mem_cons_of_mem _ hz')
    obtain ⟨h2, h3⟩ := h z List.mem_cons_self
    have h4 : z * y = -(y * z) := by rw [h3, neg_neg]
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, h1, mul_smul_comm, ← Matrix.mul_assoc,
      CC_ct r hγ k z y h2 hy h4, List.length_cons, pow_succ, Matrix.neg_mul, Matrix.mul_assoc]
    module

/-- Trace of the volume element twisted by the rotation. -/
lemma trk {γ : Matrix κ κ ℂ} (hγ : γ * γ = 1) (r : ℂ) (R : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) (σ : Fin 3 → Fin 3)
    (hR : ∀ y, γ * y = -(y * γ) → ∀ k, R * ct γ k y = ct γ (σ k) y * R)
    (hσ : ∀ t : Fin 3 → ℂ, (∀ j, t j = t (σ j)) → ∀ j, t j = t 0) :
    ∀ L : List (Matrix κ κ ℂ), L.Pairwise (fun y z => y * z = -(z * y)) → (∀ y ∈ L, γ * y = -(y * γ)) →
    ∀ P : Matrix (κ × κ × κ) (κ × κ × κ) ℂ,
    (∀ y ∈ L, ∀ k, ct γ k y * P = (-1 : ℂ) ^ (L.length + 1) • (P * ct γ k y)) →
    trace (P * (L.map (CC r γ)).prod * R) = (3 * r) ^ L.length * trace (P * (L.map (ct γ 0)).prod * R) := by
  intro L
  induction L with
  | nil => intro _ _ P _; simp
  | cons y L ih =>
    intro hp ho P hP
    rw [List.pairwise_cons] at hp
    have oy := ho y List.mem_cons_self
    have oL : ∀ z ∈ L, γ * z = -(z * γ) := fun z hz => ho z (List.mem_cons_of_mem _ hz)
    have hPy := hP y List.mem_cons_self
    let S := (L.map (CC r γ)).prod
    have hS : ∀ k, S * ct γ k y = (-1 : ℂ) ^ L.length • (ct γ k y * S) := fun k =>
      prod_ct hγ r k y oy L fun z hz => ⟨oL z hz, hp.1 z hz⟩
    have pw : (-1 : ℂ) ^ (L.length + 1 + 1) = (-1) ^ L.length := by rw [pow_succ, pow_succ]; ring
    have pp1 : (-1 : ℂ) ^ L.length * (-1) ^ L.length = 1 := by rw [← mul_pow]; norm_num
    have key : ∀ k, trace (P * ct γ k y * S * R) = trace (P * ct γ (σ k) y * S * R) := by
      intro k
      have h1 : P * ct γ k y = (-1 : ℂ) ^ L.length • (ct γ k y * P) := by
        rw [hPy, List.length_cons, pw, smul_smul, pp1, one_smul]
      calc trace (P * ct γ k y * S * R) = (-1 : ℂ) ^ L.length * trace (ct γ k y * (P * S * R)) := by
            rw [h1]; simp only [smul_mul_assoc, trace_smul, smul_eq_mul, Matrix.mul_assoc]
        _ = (-1 : ℂ) ^ L.length * trace (P * (S * (R * ct γ k y))) := by
            rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (-1 : ℂ) ^ L.length * trace (P * ((S * ct γ (σ k) y) * R)) := by
            rw [hR y oy]; simp only [Matrix.mul_assoc]
        _ = ((-1 : ℂ) ^ L.length * (-1) ^ L.length) * trace (P * ct γ (σ k) y * S * R) := by
            rw [hS]; simp only [smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, Matrix.mul_assoc, mul_assoc]
        _ = _ := by rw [pp1, one_mul]
    have k0 := hσ _ key
    have hP' : ∀ z ∈ L, ∀ k, ct γ k z * (P * ct γ 0 y) = (-1 : ℂ) ^ (L.length + 1) • (P * ct γ 0 y * ct γ k z) := by
      intro z hz k
      have h2 : z * y = -(y * z) := by rw [hp.1 z hz, neg_neg]
      rw [← Matrix.mul_assoc, hP z (List.mem_cons_of_mem _ hz), smul_mul_assoc, Matrix.mul_assoc,
        ct_anti hγ k 0 z y (oL z hz) oy h2, List.length_cons, pw, pow_succ, Matrix.mul_neg, Matrix.mul_assoc]
      module
    have h3 := ih hp.2 oL (P * ct γ 0 y) hP'
    have h4 : trace (P * ((y :: L).map (CC r γ)).prod * R) = 3 * r * trace (P * ct γ 0 y * S * R) := by
      rw [List.map_cons, List.prod_cons]
      have : CC r γ y = r • (ct γ 0 y + ct γ 1 y + ct γ 2 y) := rfl
      rw [this]
      have h5 : P * (r • (ct γ 0 y + ct γ 1 y + ct γ 2 y) * S) * R = r • (P * ct γ 0 y * S * R + P * ct γ 1 y * S * R +
          P * ct γ 2 y * S * R) := by
        simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, Matrix.mul_assoc]
      rw [h5, trace_smul, trace_add, trace_add, k0 1, k0 2, smul_eq_mul]; ring
    rw [h4, h3, List.length_cons, pow_succ, List.map_cons, List.prod_cons, Matrix.mul_assoc P]; ring

lemma prod_t3 : ∀ (L : List (Matrix κ κ ℂ)) (γ : Matrix κ κ ℂ), (L.map (ct γ 0)).prod = t3 L.prod 1 1 := by
  intro L γ
  induction L with
  | nil => simp [t3_one]
  | cons y L ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons]; simp only [ct, t3_mul, mul_one]

/-- The Clifford family on the third tensor power. -/
noncomputable def gg {m : ℕ} (r : ℂ) (g : Fin (m + 1) → Matrix κ κ ℂ) : Fin (m + 1) → Matrix (κ × κ × κ) (κ × κ × κ) ℂ :=
  Fin.cons (t3 (g 0) (g 0) (g 0)) fun i => CC r (g 0) (g i.succ)

lemma gg_cl {m : ℕ} (r : ℂ) (hr : r * r = 1 / 3) (g : Fin (m + 1) → Matrix κ κ ℂ) (hg : Cl g) : Cl (gg r g) := by
  have h0 := hg.1 0
  have ho : ∀ i : Fin m, g 0 * g i.succ = -(g i.succ * g 0) := fun i => hg.2 _ _ (Fin.succ_ne_zero _).symm
  have hc : ∀ i : Fin m, CC r (g 0) (g i.succ) * t3 (g 0) (g 0) (g 0) = -(t3 (g 0) (g 0) (g 0) * CC r (g 0) (g i.succ)) := by
    intro i
    simp only [CC, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, ct_G h0 _ _ (ho i)]; module
  constructor
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [gg, Fin.cons_zero, t3_mul, h0, t3_one]
    · simp only [gg, Fin.cons_succ, CC]
      rw [smul_mul_smul_comm, hr, ct_sq h0 _ (ho i), hg.1]
      simp only [t3_one]; module
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _; simp only [gg, Fin.cons_succ, Fin.cons_zero]; rw [hc, neg_neg]
    · intro _; simp only [gg, Fin.cons_succ, Fin.cons_zero]; exact hc i
    · intro h; simp only [gg, Fin.cons_succ]
      exact CC_anti r h0 _ _ (ho i) (ho j) (hg.2 _ _ h)

lemma gg_tr {N : ℕ} (r : ℂ) (hr : r * r = 1 / 3) (g : Fin (2 * N + 1) → Matrix κ κ ℂ) (hg : Cl g) :
    trace (vol (gg r g) * Rt (g 0)) = 3 ^ N * trace (vol g) ∧
    trace (vol (gg r g) * (Rt (g 0) * Rt (g 0))) = 3 ^ N * trace (vol g) := by
  have h0 := hg.1 0
  let L := List.ofFn fun i : Fin (2 * N) => g i.succ
  have hL : L.length = 2 * N := List.length_ofFn
  have ho : ∀ y ∈ L, g 0 * y = -(y * g 0) := by
    intro y hy
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    exact hg.2 _ _ (Fin.succ_ne_zero _).symm
  have hp : L.Pairwise (fun y z => y * z = -(z * y)) := by
    refine List.pairwise_ofFn.2 fun i j hij => hg.2 _ _ fun h => ?_
    exact hij.ne (Fin.succ_injective _ h)
  have v1 : vol g = g 0 * L.prod := by simp only [vol, List.ofFn_succ, List.prod_cons, L]
  have v2 : vol (gg r g) = t3 (g 0) (g 0) (g 0) * (L.map (CC r (g 0))).prod := by
    simp only [vol, List.ofFn_succ, List.prod_cons, L, List.map_ofFn, gg, Fin.cons_zero, Fin.cons_succ]; rfl
  have hP : ∀ y ∈ L, ∀ k, ct (g 0) k y * t3 (g 0) (g 0) (g 0) =
      (-1 : ℂ) ^ (L.length + 1) • (t3 (g 0) (g 0) (g 0) * ct (g 0) k y) := by
    intro y hy k
    rw [ct_G h0 k y (ho y hy), hL, pow_succ, pow_mul]; norm_num
  have e3 : (3 * r) ^ L.length = 3 ^ N := by
    rw [hL, pow_mul]; congr 1; linear_combination 9 * hr
  have e4 : t3 (g 0) (g 0) (g 0) * (L.map (ct (g 0) 0)).prod = t3 (g 0 * L.prod) (g 0) (g 0) := by
    rw [prod_t3, t3_mul, mul_one]
  have R1 : ∀ y, g 0 * y = -(y * g 0) → ∀ k, Rt (g 0) * ct (g 0) k y = ct (g 0) (![2, 0, 1] k) y * Rt (g 0) := by
    intro y hy k
    obtain ⟨a, b, c⟩ := Rt_ct h0 y hy
    fin_cases k
    · exact a
    · exact b
    · exact c
  constructor
  · rw [v2, trk h0 r (Rt (g 0)) ![2, 0, 1] R1 ?_ L hp ho _ hP, e3, e4, tr_Rt h0, v1]
    intro t ht j
    have a := ht 0; have b := ht 1; have c := ht 2
    simp at a b c
    fin_cases j
    · rfl
    · exact b
    · exact c.trans b
  · rw [v2, trk h0 r (Rt (g 0) * Rt (g 0)) ![1, 2, 0] ?_ ?_ L hp ho _ hP, e3, e4, tr_Rt2 h0, v1]
    · intro y hy k
      rw [Matrix.mul_assoc, R1 y hy, ← Matrix.mul_assoc, R1 y hy, Matrix.mul_assoc]
      fin_cases k <;> rfl
    · intro t ht j
      have a := ht 0; have b := ht 1; have c := ht 2
      simp at a b c
      fin_cases j
      · rfl
      · exact a.symm
      · exact c
end

/-- Linear combination of a family. -/
noncomputable def lc {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℂ) (a : Fin m → ℝ) :
    Matrix ν ν ℂ := ∑ i, (a i : ℂ) • g i

lemma lc_sq {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℂ) (hg : Cl g) (a : Fin m → ℝ) :
    lc g a * lc g a = ((dotProduct a a : ℝ) : ℂ) • 1 := by
  have h1 : lc g a * lc g a = ∑ i, ∑ j, ((a i : ℂ) * a j) • (g i * g j) := by
    simp only [lc, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    first | rfl | exact Finset.sum_comm
  have h2 : lc g a * lc g a = ∑ i, ∑ j, ((a i : ℂ) * a j) • (g j * g i) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h3 : (2 : ℂ) • (lc g a * lc g a) = (2 : ℂ) • (((dotProduct a a : ℝ) : ℂ) • (1 : Matrix ν ν ℂ)) := by
    rw [two_smul]
    nth_rw 1 [h1]
    rw [h2, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ← smul_add]
    have h4 : ∀ i j, ((a i : ℂ) * a j) • (g i * g j + g j * g i) = if i = j then (2 * ((a i : ℂ) * a i)) • (1 : Matrix ν ν ℂ) else 0 := by
      intro i j
      by_cases h : i = j
      · subst h; rw [if_pos rfl, hg.1]; module
      · rw [if_neg h, hg.2 i j h, neg_add_cancel, smul_zero]
    simp only [h4, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_smul, ← Finset.mul_sum, smul_smul]
    simp [dotProduct]
  have h5 := congrArg (fun M => (1 / 2 : ℂ) • M) h3
  simpa [smul_smul] using h5

lemma lc_cont {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℂ) :
    Continuous (lc g) := by
  refine continuous_finsetSum _ fun i _ => ?_
  have h : Continuous fun a : Fin m → ℝ => ((a i : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_apply i)
  exact Continuous.smul (f := fun a : Fin m → ℝ => ((a i : ℝ) : ℂ)) (g := fun _ => g i) h continuous_const

lemma dl_cl : ∀ N, Cl (dl N) := by
  intro N
  induction N with
  | zero =>
    refine ⟨fun i => one_mul 1, fun i j h => absurd (Fin.ext ?_) h⟩
    have := i.isLt; have := j.isLt; simp at *
  | succ N ih =>
    have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    let A : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ := fromBlocks 0 1 1 0
    let B : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ := fromBlocks 0 (Complex.I • 1) (-(Complex.I • 1)) 0
    let C : Fin (2 * N + 1) → Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ := fun i => fromBlocks (dl N i) 0 0 (-(dl N i))
    have a1 : A * A = 1 := by simp only [A, fromBlocks_multiply]; rw [← fromBlocks_one]; simp
    have a2 : B * B = 1 := by simp only [B, fromBlocks_multiply]; rw [← fromBlocks_one]; simp [smul_smul, I2]
    have a3 : ∀ i, C i * C i = 1 := by
      intro i; simp only [C, fromBlocks_multiply]; rw [← fromBlocks_one]; simp [ih.1]
    have a4 : A * B = -(B * A) := by simp only [A, B, fromBlocks_multiply, fromBlocks_neg]; simp
    have a5 : ∀ i, A * C i = -(C i * A) := by
      intro i; simp only [A, C, fromBlocks_multiply, fromBlocks_neg]; simp
    have a6 : ∀ i, B * C i = -(C i * B) := by
      intro i; simp only [B, C, fromBlocks_multiply, fromBlocks_neg]; simp
    have a7 : ∀ i j, i ≠ j → C i * C j = -(C j * C i) := by
      intro i j h; simp only [C, fromBlocks_multiply, fromBlocks_neg]; simp [ih.2 i j h]
    constructor
    · intro i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · exact a1
      · exact a2
      · exact a3 i
    · intro i j
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
      · intro h; exact absurd rfl h
      · intro _; exact a4
      · intro _; exact a5 j
      · intro _; exact (neg_eq_iff_eq_neg.1 a4.symm)
      · intro h; exact absurd rfl h
      · intro _; exact a6 j
      · intro _; exact (neg_eq_iff_eq_neg.1 (a5 i).symm)
      · intro _; exact (neg_eq_iff_eq_neg.1 (a6 i).symm)
      · intro h; exact a7 i j fun e => h (by rw [e])

/-- The even-dimensional sphere. -/
abbrev Sp (N : ℕ) := {a : Fin (2 * N + 1) → ℝ // dotProduct a a = 1}

section
variable {N : ℕ} {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Sp N → Matrix κ κ ℂ) → M} (H : IsCl (Sp N) M cl)
include H

lemma lc_one {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℂ) (hg : Cl g) (a : Sp N) :
    lc g a.val * lc g a.val = 1 := by
  rw [lc_sq g hg, a.property]; simp

omit H in
lemma pp_cont {ν X : Type} [Fintype ν] [DecidableEq ν] [TopologicalSpace X] (f : X → Matrix ν ν ℂ) (h : Continuous f) :
    Continuous (fun a => pp (f a)) ∧ Continuous (fun a => mm (f a)) :=
  ⟨(continuous_const.add h).const_smul (1 / 2 : ℂ), (continuous_const.sub h).const_smul (1 / 2 : ℂ)⟩

omit H in
lemma lcS {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℂ) :
    Continuous fun a : Sp N => lc g a.val := (lc_cont g).comp continuous_subtype_val

/-- The class of a Clifford bundle. -/
lemma cl_cliff {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℂ) (hg : Cl g) :
    ∃ p q : ℕ, cl ν (fun a => pp (lc g a.val)) = cl (Fin 0) (fun _ => 1) +
      (p • cl (DT N) (fun a => pp (lc (dl N) a.val)) + q • cl (DT N) (fun a => mm (lc (dl N) a.val))) ∧
      trace (vol g) = ((p : ℂ) - q) * trace (vol (dl N)) := by
  classical
  obtain ⟨K, _, _, ε, u, v, hε, vu, uv, hu⟩ := classify N g hg
  have tr := tr_class g ε u v hε vu uv hu
  have dd := fun a : Sp N => lc_one H (dl N) (dl_cl N) a
  have gu : ∀ k (a : Sp N), lc g a.val * u k = ε k • (u k * lc (dl N) a.val) := by
    intro k a
    simp only [lc, Finset.sum_mul, Finset.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum, Matrix.smul_mul,
      Matrix.mul_smul, hu]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  let W : K → Sp N → Matrix (DT N) (DT N) ℂ := fun k a => pp (ε k • lc (dl N) a.val)
  have Wi : ∀ k a, W k a * W k a = W k a := by
    intro k a
    refine p2 ?_
    rw [smul_mul_smul_comm, dd]; rcases hε k with h | h <;> rw [h] <;> simp
  have Wc : ∀ k, Continuous (W k) := fun k => (pp_cont _ ((lcS (dl N)).const_smul (ε k))).1
  let F : K → Sp N → Matrix ν ν ℂ := fun k a => u k * W k a * v k
  have Fc : ∀ k, Continuous (F k) := fun k => (continuous_const.matrix_mul (Wc k)).matrix_mul continuous_const
  have FF : ∀ k l a, F k a * F l a = u k * W k a * (v k * u l) * W l a * v l := by
    intro k l a; simp only [F, Matrix.mul_assoc]
  have Fi : ∀ k a, F k a * F k a = F k a := by
    intro k a
    rw [FF, vu, if_pos rfl, Matrix.mul_one, Matrix.mul_assoc (u k), Wi]
  have Fo : ∀ k l, k ≠ l → ∀ a, F k a * F l a = 0 := by
    intro k l h a
    rw [FF, vu, if_neg h, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hs : (fun a : Sp N => pp (lc g a.val)) = fun a => ∑ k, F k a := by
    funext a
    rw [← Matrix.mul_one (pp (lc g a.val)), ← uv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc]
    congr 1
    simp only [pp, W, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, gu, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one]
  have hF : ∀ k, cl ν (F k) = cl (DT N) (W k) := by
    intro k
    refine (H.1 _ _ _ _ (Fc k) (Fi k) (Wc k) (Wi k)).2 ⟨fun a => u k * W k a, fun a => W k a * v k,
      continuous_const.matrix_mul (Wc k), (Wc k).matrix_mul continuous_const, fun a => ?_, fun a => ?_⟩
    · beta_reduce
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W k a), Wi, ← Matrix.mul_assoc]
    · beta_reduce
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (v k), vu, if_pos rfl, Matrix.one_mul, Wi]
  have hW : ∀ k, cl (DT N) (W k) = if ε k = 1 then cl (DT N) (fun a => pp (lc (dl N) a.val)) else
      cl (DT N) (fun a => mm (lc (dl N) a.val)) := by
    intro k
    rcases hε k with h | h
    · rw [if_pos h]; congr 1; funext a; simp only [W, h, one_smul]
    · have h1 : ¬ ((-1 : ℂ) = 1) := by norm_num
      rw [h, if_neg h1]; congr 1; funext a; simp only [W, h, pp, mm]; module
  refine ⟨(Finset.univ.filter fun k => ε k = 1).card, (Finset.univ.filter fun k => ¬ ε k = 1).card, ?_, ?_⟩
  · rw [hs, cl_sum H F Fc Fi Fo]
    congr 1
    simp only [hF, hW]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  · rw [tr]; congr 1
    have : ∀ k, ε k = if ε k = 1 then (1 : ℂ) else -1 := by
      intro k; rcases hε k with h | h
      · rw [if_pos h, h]
      · rw [h, if_neg (by norm_num)]
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp [sub_eq_add_neg]
end

lemma fin_alg {M : Type} [AddCommMonoid M] (A1 Aw f1 f2 f1' f2' P P' k1 kw n1 nw c0 : M) (p1 q1 pw qw p q T : ℕ)
    (h1 : A1 + f1 + k1 = n1 + f2 + (c0 + (p1 • P + q1 • P'))) (h2 : Aw + f1 + kw = nw + f2 + (c0 + (pw • P + qw • P')))
    (hn : p1 + qw + T * q = pw + q1 + T * p) :
    A1 + ((f1 + f1') + (f2 + f2') + k1 + nw + c0 + T • c0 + (pw + qw + T * q) • (P + P')) =
      Aw + T • (c0 + (p • P + q • P')) + ((f1 + f1') + (f2 + f2') + n1 + kw + c0 + (pw + q1) • (P + P')) := by
  calc _ = (A1 + f1 + k1) + (f1' + f2 + f2' + nw + c0 + T • c0 + (pw + qw + T * q) • (P + P')) := by abel
    _ = (nw + f2 + (c0 + (pw • P + qw • P'))) + (f1' + f2 + f2' + n1 + c0 + T • c0 + (p1 + qw + T * q) • P +
        (q1 + pw + T * q) • P') := by rw [h1]; module
    _ = _ := by rw [← h2, hn]; module

section
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

lemma Rt_int {γ : Matrix κ κ ℂ} {ε : Matrix ι ι ℂ} (q : Matrix κ ι ℂ) (h : γ * q = q * ε) :
    Rt γ * t3 q q q = t3 q q q * Rt ε := by
  have h1 : pp γ * q = q * pp ε := by
    simp only [pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h, Matrix.one_mul, Matrix.mul_one]
  have h2 : mm γ * q = q * mm ε := by
    simp only [mm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, h, Matrix.one_mul, Matrix.mul_one]
  rw [Rt, Rt, Matrix.mul_assoc, ro_t3, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; congr 1
  simp only [sg, Matrix.add_mul, Matrix.mul_add, t3_mul, h, h1, h2, Matrix.one_mul, Matrix.mul_one]

lemma ex_blk (x : ℂ) (R : Matrix κ κ ℂ) (R' : Matrix ι ι ℂ) :
    ex x (fromBlocks R 0 0 R') = fromBlocks (ex x R) 0 0 (ex x R') := by
  simp only [ex, fromBlocks_multiply, fromBlocks_smul, ← fromBlocks_one, fromBlocks_add]; simp

lemma Rt_ev {ε : Matrix ι ι ℂ} (A B : Matrix ι ι ℂ) (hA : ε * A = A * ε) (hB : ε * B = B * ε) :
    Rt ε * evp A B = evp A B * Rt ε := by
  simp only [evp, mul_add, add_mul, Rt_even _ _ _ hA hA hA, Rt_even _ _ _ hA hB hB, Rt_even _ _ _ hB hB hA,
    Rt_even _ _ _ hB hA hB]; abel

lemma Rt_CC (r : ℂ) {γ : Matrix κ κ ℂ} (hγ : γ * γ = 1) (y : Matrix κ κ ℂ) (hy : γ * y = -(y * γ)) :
    Rt γ * CC r γ y = CC r γ y * Rt γ := by
  obtain ⟨a, b, c⟩ := Rt_ct hγ y hy
  simp only [CC, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, a, b, c]; congr 1; abel

lemma Rt_G {γ : Matrix κ κ ℂ} : Rt γ * t3 γ γ γ = t3 γ γ γ * Rt γ := Rt_even _ _ _ rfl rfl rfl

lemma comm_pp {R G : Matrix κ κ ℂ} (h : R * G = G * R) : R * pp G = pp G * R ∧ R * mm G = mm G * R := by
  constructor
  · simp only [pp, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, one_mul, mul_one]
  · simp only [mm, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, h, one_mul, mul_one]

lemma CC_sum {m : ℕ} (r : ℂ) (γ : Matrix κ κ ℂ) (z : Fin m → ℂ) (y : Fin m → Matrix κ κ ℂ) :
    CC r γ (∑ i, z i • y i) = ∑ i, z i • CC r γ (y i) := by
  let φ : Matrix κ κ ℂ →ₗ[ℂ] Matrix (κ × κ × κ) (κ × κ × κ) ℂ :=
    { toFun := CC r γ
      map_add' := fun a b => by simp only [CC, ct, t3_add1, t3_add2, t3_add3]; module
      map_smul' := fun a b => by simp only [CC, ct, t3_sm1, t3_sm2, t3_sm3, RingHom.id_apply]; module }
  have h : φ (∑ i, z i • y i) = ∑ i, z i • φ (y i) := by rw [map_sum]; simp only [map_smul]
  exact h
end

section
variable {X : Type} [TopologicalSpace X] {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

lemma t3_cont {A B C : X → Matrix κ ι ℂ} (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) :
    Continuous fun a => t3 (A a) (B a) (C a) :=
  continuous_matrix fun i j => (hA.matrix_elem _ _).mul ((hB.matrix_elem _ _).mul (hC.matrix_elem _ _))

lemma CC_cont (r : ℂ) (γ : Matrix κ κ ℂ) {y : X → Matrix κ κ ℂ} (h : Continuous y) : Continuous fun a => CC r γ (y a) := by
  have h1 : Continuous fun a => t3 (y a) 1 1 := t3_cont h continuous_const continuous_const
  have h2 : Continuous fun a => t3 γ (y a) 1 := t3_cont continuous_const h continuous_const
  have h3 : Continuous fun a => t3 γ γ (y a) := t3_cont continuous_const continuous_const h
  exact ((h1.add h2).add h3).const_smul r

/-- Cut of an isomorphism by an eigenprojection of a commuting rotation. -/
lemma cut_iso (x : ℂ) (hx : x ^ 3 = 1) (R : Matrix κ κ ℂ) (hR : R * R * R = 1) (d : X → ℂ) (hd : Continuous d)
    (d0 : ∀ a, d a ≠ 0) (u v I J : X → Matrix κ κ ℂ) (hu : Continuous u) (hv : Continuous v)
    (h1 : ∀ a, u a * v a = d a • I a) (h2 : ∀ a, v a * u a = d a • J a) (Ru : ∀ a, R * u a = u a * R)
    (Rv : ∀ a, R * v a = v a * R) :
    (∃ (u : X → Matrix κ κ ℂ) (v : X → Matrix κ κ ℂ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fun a => (I a * ex x R)) c) ∧ ∀ c, v c * u c = (fun a => (J a * ex x R)) c) := by
  have ee := ex_idem x hx R hR
  have dc : Continuous fun a => (d a)⁻¹ := hd.inv₀ d0
  refine ⟨fun a => (d a)⁻¹ • (u a * ex x R), fun a => v a * ex x R, ?_, hv.matrix_mul continuous_const, fun a => ?_, fun a => ?_⟩
  · exact Continuous.smul (f := fun a => (d a)⁻¹) (g := fun a => u a * ex x R) dc (hu.matrix_mul continuous_const)
  · beta_reduce
    calc _ = (d a)⁻¹ • (u a * (ex x R * v a) * ex x R) := by simp only [smul_mul_assoc, Matrix.mul_assoc]
      _ = (d a)⁻¹ • (u a * v a * (ex x R * ex x R)) := by rw [ex_comm x _ R R (Rv a)]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [ee, h1, smul_mul_assoc, smul_smul, inv_mul_cancel₀ (d0 a), one_smul]
  · beta_reduce
    calc _ = (d a)⁻¹ • (v a * (ex x R * u a) * ex x R) := by simp only [mul_smul_comm, Matrix.mul_assoc]
      _ = (d a)⁻¹ • (v a * u a * (ex x R * ex x R)) := by rw [ex_comm x _ R R (Ru a)]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [ee, h2, smul_mul_assoc, smul_smul, inv_mul_cancel₀ (d0 a), one_smul]
end

section
variable {X : Type} [TopologicalSpace X] {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℂ) → M} (H : IsCl X M cl)
    {κ : Type} [Fintype κ] [DecidableEq κ]
include H

lemma cl_nsmul (T p q : ℕ) : cl (Fin q) (fun _ => 1) + T • cl (Fin p) (fun _ => 1) = cl (Fin (q + T * p)) (fun _ => 1) := by
  have cs : ∀ a b : ℕ, a = b → cl (Fin a) (fun _ => 1) = cl (Fin b) (fun _ => 1) := by rintro a b rfl; rfl
  induction T with
  | zero => rw [zero_nsmul, add_zero]; exact cs _ _ (by ring)
  | succ T ih => rw [succ_nsmul, ← add_assoc, ih, ← cl_fin H]; exact cs _ _ (by ring)

/-- The even part cut by an eigenprojection. -/
lemma cl_ev (x : ℂ) (hx : x ^ 3 = 1) (ε : Matrix κ κ ℂ) (hε : ε * ε = 1) (A B : X → Matrix κ κ ℂ) (hA : Continuous A)
    (hB : Continuous B) (iA : (∀ c, A c * A c = A c)) (iB : (∀ c, B c * B c = B c)) (AB : ∀ c, A c * B c = 0) (BA : ∀ c, B c * A c = 0)
    (eA : ∀ c, ε * A c = A c * ε) (eB : ∀ c, ε * B c = B c * ε) :
    cl (κ × κ × κ) (fun c => evp (A c) (B c) * ex x (Rt ε)) =
      cl (κ × κ × κ) (fun c => t3 (A c) (A c) (A c) * ex x (Rt ε)) + cl (κ × κ × κ) (fun c => t3 (A c) (B c) (B c)) := by
  have R3 := Rt3 hε
  have ee := ex_idem x hx _ R3
  let F : X → Matrix (κ × κ × κ) (κ × κ × κ) ℂ := fun c => t3 (A c) (A c) (A c)
  let I : X → Matrix (κ × κ × κ) (κ × κ × κ) ℂ := fun c =>
    t3 (A c) (B c) (B c) + t3 (B c) (B c) (A c) + t3 (B c) (A c) (B c)
  have Fc : Continuous F := t3_cont hA hA hA
  have Ic : Continuous I := ((t3_cont hA hB hB).add (t3_cont hB hB hA)).add (t3_cont hB hA hB)
  have FF : ∀ c, F c * F c = F c := fun c => by simp only [F, t3_mul, iA]
  have II : ∀ c, I c * I c = I c := fun c => by
    simp only [I, add_mul, mul_add, t3_mul, iA, iB, AB, BA, t3_z1, t3_z2, t3_z3, add_zero, zero_add]
  have FI : ∀ c, F c * I c = 0 := fun c => by
    simp only [F, I, mul_add, t3_mul, AB, BA, t3_z1, t3_z2, t3_z3, add_zero]
  have IF : ∀ c, I c * F c = 0 := fun c => by
    simp only [F, I, add_mul, t3_mul, AB, BA, t3_z1, t3_z2, t3_z3, add_zero]
  have RF : ∀ c, Rt ε * F c = F c * Rt ε := fun c => Rt_even _ _ _ (eA c) (eA c) (eA c)
  have RI : ∀ c, Rt ε * I c = I c * Rt ε := fun c => by
    simp only [I, mul_add, add_mul, Rt_even _ _ _ (eA c) (eB c) (eB c), Rt_even _ _ _ (eB c) (eB c) (eA c),
      Rt_even _ _ _ (eB c) (eA c) (eB c)]; abel
  have cF := fun c => ex_comm x _ _ _ (RF c)
  have cI := fun c => ex_comm x _ _ _ (RI c)
  have mul4 : ∀ P Q E : Matrix (κ × κ × κ) (κ × κ × κ) ℂ, E * E = E → E * Q = Q * E → P * E * (Q * E) = P * Q * E := by
    intro P Q E h1 h2
    calc _ = P * (E * Q) * E := by simp only [Matrix.mul_assoc]
      _ = P * Q * (E * E) := by rw [h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]
  have iFe : ∀ c, F c * ex x (Rt ε) * (F c * ex x (Rt ε)) = F c * ex x (Rt ε) := fun c => by rw [mul4 _ _ _ ee (cF c), FF]
  have iIe : ∀ c, I c * ex x (Rt ε) * (I c * ex x (Rt ε)) = I c * ex x (Rt ε) := fun c => by rw [mul4 _ _ _ ee (cI c), II]
  have e1 : (fun c => evp (A c) (B c) * ex x (Rt ε)) = fun c => F c * ex x (Rt ε) + I c * ex x (Rt ε) := by
    funext c; rw [← add_mul]; rfl
  rw [e1, cl_orth H (fun c => F c * ex x (Rt ε)) (fun c => I c * ex x (Rt ε)) (Fc.matrix_mul continuous_const)
    (Ic.matrix_mul continuous_const) iFe iIe
    (fun c => by beta_reduce; rw [mul4 _ _ _ ee (cI c), FI, zero_mul]) (fun c => by beta_reduce; rw [mul4 _ _ _ ee (cF c), IF, zero_mul])]
  congr 1
  have iG : ∀ c, t3 (A c) (B c) (B c) * t3 (A c) (B c) (B c) = t3 (A c) (B c) (B c) := fun c => by simp only [t3_mul, iA, iB]
  have r1 := fun c => Rt_even _ _ _ (eA c) (eB c) (eB c)
  have r2 := fun c => Rt_even _ _ _ (eB c) (eB c) (eA c)
  refine (H.1 _ _ _ _ (Ic.matrix_mul continuous_const) iIe (t3_cont hA hB hB) iG).2
    (ind_iso x hx (Rt ε) R3 (fun c => t3 (A c) (B c) (B c)) I (t3_cont hA hB hB) iG ?_ ?_ ?_)
  · intro c
    beta_reduce
    rw [Matrix.mul_assoc, r1, ← Matrix.mul_assoc, t3_mul, AB, t3_z1, zero_mul]
  · intro c
    beta_reduce
    have : t3 (A c) (B c) (B c) * (Rt ε * Rt ε) * t3 (A c) (B c) (B c) =
        t3 (A c) (B c) (B c) * (Rt ε * (Rt ε * t3 (A c) (B c) (B c))) := by simp only [Matrix.mul_assoc]
    rw [this, r1, ← Matrix.mul_assoc (Rt ε), r2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, t3_mul, AB, t3_z1, zero_mul, zero_mul]
  · intro c
    beta_reduce
    have R3' : Rt ε * (Rt ε * Rt ε) = 1 := by rw [← Matrix.mul_assoc, R3]
    have e1 : Rt ε * t3 (A c) (B c) (B c) * (Rt ε * Rt ε) = t3 (B c) (B c) (A c) := by
      rw [r1, Matrix.mul_assoc, R3', mul_one]
    have e2 : Rt ε * Rt ε * t3 (A c) (B c) (B c) * Rt ε = t3 (B c) (A c) (B c) := by
      rw [Matrix.mul_assoc (Rt ε), r1, ← Matrix.mul_assoc, r2, Matrix.mul_assoc, Matrix.mul_assoc, R3', mul_one]
    rw [e1, e2]

lemma cl_ten (T : ℕ) (e : X → Matrix κ κ ℂ) (he : Continuous e) (ie : (∀ c, e c * e c = e c)) :
    cl (κ × Fin T) (fun c => e c ⊗ₖ (1 : Matrix (Fin T) (Fin T) ℂ)) = cl (Fin 0) (fun _ => 1) + T • cl κ e := by
  let F : Fin T → X → Matrix (κ × Fin T) (κ × Fin T) ℂ := fun k c => e c ⊗ₖ Matrix.single k k 1
  have Fc : ∀ k, Continuous (F k) := fun k => continuous_matrix fun i j => (he.matrix_elem _ _).mul continuous_const
  have Fi : ∀ k c, F k c * F k c = F k c := fun k c => by
    simp only [F, ← mul_kronecker_mul, ie, Matrix.single_mul_single_same, mul_one]
  have Fo : ∀ k l, k ≠ l → ∀ c, F k c * F l c = 0 := fun k l h c => by
    simp only [F, ← mul_kronecker_mul]; rw [Matrix.single_mul_single_of_ne _ _ _ _ h, kronecker_zero]
  have hs : (fun c => e c ⊗ₖ (1 : Matrix (Fin T) (Fin T) ℂ)) = fun c => ∑ k, F k c := by
    funext c
    ext i j
    rw [Matrix.sum_apply]
    simp only [F, kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, ← Finset.mul_sum]
    congr 1
    by_cases h : i.2 = j.2
    · simp [h]
    · rw [if_neg h, Finset.sum_eq_zero]
      intro k _
      rw [if_neg]
      rintro ⟨h1, h2⟩; exact h (h1.symm.trans h2)
  rw [hs, cl_sum H F Fc Fi Fo]
  congr 1
  have : ∀ k, cl (κ × Fin T) (F k) = cl κ e := by
    intro k
    refine (H.1 _ _ _ _ (Fc k) (Fi k) he ie).2 ⟨fun c => Matrix.of fun (i : κ × Fin T) j => if i.2 = k then e c i.1 j else 0,
      fun c => Matrix.of fun i (j : κ × Fin T) => if j.2 = k then e c i j.1 else 0, ?_, ?_, fun c => ?_, fun c => ?_⟩
    · refine continuous_matrix fun i j => ?_
      by_cases h : i.2 = k
      · simp only [of_apply, h, if_true]; exact he.matrix_elem _ _
      · simp only [of_apply, h, if_false]; exact continuous_const
    · refine continuous_matrix fun i j => ?_
      by_cases h : j.2 = k
      · simp only [of_apply, h, if_true]; exact he.matrix_elem _ _
      · simp only [of_apply, h, if_false]; exact continuous_const
    · ext i j
      have h1 := congrFun (congrFun (ie c) i.1) j.1
      rw [Matrix.mul_apply] at h1 ⊢
      simp only [of_apply, F, kroneckerMap_apply, Matrix.single_apply]
      by_cases h2 : i.2 = k
      · by_cases h3 : j.2 = k
        · simp [h2, h3, h1]
        · have h3' : ¬ k = j.2 := fun h => h3 h.symm
          simp [h2, h3, h3']
      · have h2' : ¬ k = i.2 := fun h => h2 h.symm
        simp [h2, h2']
    · ext i j
      have h1 := congrFun (congrFun (ie c) i) j
      rw [Matrix.mul_apply] at h1 ⊢
      simp only [of_apply, Fintype.sum_prod_type]
      rw [← h1]
      exact Finset.sum_congr rfl fun a _ => by simp
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
end

lemma cut_id {κ : Type} [Fintype κ] [DecidableEq κ] (x : ℂ) (hx : x ^ 3 = 1) (R : Matrix κ κ ℂ) (hR : R * R * R = 1)
    (P : Matrix κ κ ℂ) (hP : P * P = P) (h : R * P = P * R) : P * ex x R * (P * ex x R) = P * ex x R := by
  calc _ = P * (ex x R * P) * ex x R := by simp only [Matrix.mul_assoc]
    _ = P * P * (ex x R * ex x R) := by rw [ex_comm x _ _ _ h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP, ex_idem x hx R hR]

section
variable {X : Type} [TopologicalSpace X] {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℂ) → M} (H : IsCl X M cl)
    {κ : Type} [Fintype κ] [DecidableEq κ]
include H

lemma cl_cu (x : ℂ) (hx : x ^ 3 = 1) (e : X → Matrix κ κ ℂ) (he : Continuous e) (ie : (∀ c, e c * e c = e c)) :
    let ε : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fromBlocks 1 0 0 (-1)
    let A : X → Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fun c => fromBlocks (e c) 0 0 0
    cl ((κ ⊕ κ) × (κ ⊕ κ) × (κ ⊕ κ)) (fun c => t3 (A c) (A c) (A c) * ex x (Rt ε)) = cl (κ × κ × κ) (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) := by
  intro ε A
  have Ac : Continuous A := he.matrix_fromBlocks continuous_const continuous_const continuous_const
  have iA : ∀ c, A c * A c = A c := fun c => by simp only [A, fromBlocks_multiply, ie]; simp
  have Ae : ∀ c, A c * ε = A c := fun c => by simp only [A, ε, fromBlocks_multiply]; simp
  have Ap : ∀ c, A c * pp ε = A c := fun c => by simp only [pp, mul_smul_comm, mul_add, mul_one, Ae]; module
  have Am : ∀ c, A c * mm ε = 0 := fun c => by simp only [mm, mul_smul_comm, mul_sub, mul_one, Ae]; module
  have t1 : ∀ c, t3 (A c) (A c) (A c) * Rt ε = t3 (A c) (A c) (A c) * ro _ := fun c => by
    rw [Rt, ← Matrix.mul_assoc, sg, mul_add, t3_mul, t3_mul, Ap, Am, t3_z3, add_zero, mul_one]
  have t2 : ∀ c, t3 (A c) (A c) (A c) * (Rt ε * Rt ε) = t3 (A c) (A c) (A c) * (ro _ * ro _) := fun c => by
    rw [← Matrix.mul_assoc, t1, ← ro_t3, Matrix.mul_assoc, t1, ← Matrix.mul_assoc, ro_t3, Matrix.mul_assoc]
  have h1 : (fun c => t3 (A c) (A c) (A c) * ex x (Rt ε)) = (fun c => (Matrix.of fun p q : (κ ⊕ κ) × (κ ⊕ κ) × (κ ⊕ κ) => (A c p.1 q.1 * (A c p.2.1 q.2.1 * A c p.2.2 q.2.2) + x * (A c p.1 q.2.1 * (A c p.2.1 q.2.2 * A c p.2.2 q.1)) + x ^ 2 * (A c p.1 q.2.2 * (A c p.2.1 q.1 * A c p.2.2 q.2.1))) / 3 : Matrix ((κ ⊕ κ) × (κ ⊕ κ) × (κ ⊕ κ)) ((κ ⊕ κ) × (κ ⊕ κ) × (κ ⊕ κ)) ℂ)) := by
    funext c
    refine Eq.trans ?_ (cu_eq x A c).symm
    change _ = t3 (A c) (A c) (A c) * ((1 / 3 : ℂ) • (1 + x • ro _ + x ^ 2 • (ro _ * ro _)))
    simp only [ex, mul_smul_comm, mul_add, t1, t2]
  rw [h1]
  refine (H.1 _ _ _ _ (cu_cont x A Ac) (cu_id x hx A iA) (cu_cont x e he) (cu_id x hx e ie)).2 (cu_iso x hx A e ?_)
  refine ⟨fun c => fromRows (e c) 0, fun c => fromCols (e c) 0, continuous_matrix ?_, continuous_matrix ?_, fun c => ?_, fun c => ?_⟩
  · rintro (i | i) j
    · exact he.matrix_elem i j
    · exact continuous_const
  · rintro i (j | j)
    · exact he.matrix_elem i j
    · exact continuous_const
  · beta_reduce; rw [fromRows_mul_fromCols, ie]; simp [A]
  · beta_reduce; rw [fromCols_mul_fromRows, ie]; simp
end

section
variable {N : ℕ} {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Sp N → Matrix κ κ ℂ) → M} (H : IsCl (Sp N) M cl)
include H

/-- The Clifford bundle on an eigenspace of the rotation. -/
lemma cl_part {κ : Type} [Fintype κ] [DecidableEq κ] (r : ℂ) (hr : r * r = 1 / 3) (g : Fin (2 * N + 1) → Matrix κ κ ℂ)
    (hg : Cl g) (x : ℂ) (hx : x ^ 3 = 1) :
    ∃ p q : ℕ, cl (κ × κ × κ) (fun a => pp (lc (gg r g) a.val) * ex x (Rt (g 0))) = cl (Fin 0) (fun _ => 1) +
      (p • cl (DT N) (fun a => pp (lc (dl N) a.val)) + q • cl (DT N) (fun a => mm (lc (dl N) a.val))) ∧
      trace (vol (gg r g) * ex x (Rt (g 0))) = ((p : ℂ) - q) * trace (vol (dl N)) := by
  have R3 := Rt3 (hg.1 0)
  have hG := gg_cl r hr g hg
  have ho : ∀ i : Fin (2 * N), g 0 * g i.succ = -(g i.succ * g 0) := fun i => hg.2 _ _ (Fin.succ_ne_zero _).symm
  have cm : ∀ i, Rt (g 0) * gg r g i = gg r g i * Rt (g 0) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [gg, Fin.cons_zero]; exact Rt_G
    · simp only [gg, Fin.cons_succ]; exact Rt_CC r (hg.1 0) _ (ho i)
  have ce := fun i => ex_comm x _ _ _ (cm i)
  have ee := ex_idem x hx _ R3
  generalize ex x (Rt (g 0)) = E at *
  obtain ⟨m, U, V, UV, VU⟩ := factor E ee
  have EU : E * U = U := by rw [← UV, Matrix.mul_assoc, VU, Matrix.mul_one]
  have VE : V * E = V := by rw [← UV, ← Matrix.mul_assoc, VU, Matrix.one_mul]
  let ρ : Fin (2 * N + 1) → Matrix (Fin m) (Fin m) ℂ := fun i => V * gg r g i * U
  have Uρ : ∀ i, gg r g i * U = U * ρ i := by
    intro i
    calc gg r g i * U = gg r g i * E * U := by rw [Matrix.mul_assoc, EU]
      _ = U * V * gg r g i * U := by rw [← ce, UV]
      _ = _ := by simp only [ρ, Matrix.mul_assoc]
  have hm : ∀ i j, ρ i * ρ j = V * (gg r g i * gg r g j) * U := by
    intro i j
    calc ρ i * ρ j = V * gg r g i * (U * ρ j) := by simp only [ρ, Matrix.mul_assoc]
      _ = _ := by rw [← Uρ]; simp only [Matrix.mul_assoc]
  have hρ : Cl ρ := by
    refine ⟨fun i => by rw [hm, hG.1, Matrix.mul_one, VU], fun i j h => by
      rw [hm, hm, hG.2 i j h, Matrix.mul_neg, Matrix.neg_mul]⟩
  have hlc : ∀ a : Fin (2 * N + 1) → ℝ, V * lc (gg r g) a * U = lc ρ a := by
    intro a
    simp only [lc, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ρ]
  have cl2 : ∀ a : Fin (2 * N + 1) → ℝ, E * lc (gg r g) a = lc (gg r g) a * E := by
    intro a
    simp only [lc, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ce]
  have cp : ∀ a : Sp N, E * pp (lc (gg r g) a.val) = pp (lc (gg r g) a.val) * E := fun a => (comm_pp (cl2 a.val)).1
  have ip : ∀ a : Sp N, pp (lc (gg r g) a.val) * pp (lc (gg r g) a.val) = pp (lc (gg r g) a.val) := fun a =>
    p2 (lc_one H _ hG a)
  obtain ⟨p, q, h1, h2⟩ := cl_cliff H ρ hρ
  refine ⟨p, q, ?_, ?_⟩
  · rw [← h1]
    have pc := (pp_cont _ (lcS (N := N) (gg r g))).1
    refine (H.1 _ _ _ _ (pc.matrix_mul continuous_const) (fun a => ?_) (pp_cont _ (lcS ρ)).1
      (fun a => p2 (lc_one H _ hρ a))).2 ⟨fun a => pp (lc (gg r g) a.val) * U, fun a => V * pp (lc (gg r g) a.val),
        pc.matrix_mul continuous_const, continuous_const.matrix_mul pc, fun a => ?_, fun a => ?_⟩
    · beta_reduce
      calc _ = pp (lc (gg r g) a.val) * (E * pp (lc (gg r g) a.val)) * E := by simp only [Matrix.mul_assoc]
        _ = pp (lc (gg r g) a.val) * pp (lc (gg r g) a.val) * (E * E) := by rw [cp]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [ip, ee]
    · beta_reduce
      calc _ = pp (lc (gg r g) a.val) * (U * V * pp (lc (gg r g) a.val)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [UV, cp, ← Matrix.mul_assoc, ip]
    · beta_reduce
      calc _ = V * (pp (lc (gg r g) a.val) * pp (lc (gg r g) a.val)) * U := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [ip]
          simp only [pp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, VU, hlc]
  · rw [← h2]
    have h3 := vol_int 1 U _ (gg r g) ρ fun i => by rw [one_smul]; exact Uρ i
    rw [one_pow, one_smul] at h3
    rw [← UV, ← Matrix.mul_assoc, trace_mul_comm, h3, ← Matrix.mul_assoc, VU, Matrix.one_mul]

set_option maxHeartbeats 1600000 in
/-- The class equation in the eigenspace of a cube root of unity. -/
lemma step {κ : Type} [Fintype κ] [DecidableEq κ] (r : ℂ) (hr : r * r = 1 / 3) (g : Fin (2 * N + 1) → Matrix κ κ ℂ)
    (hg : Cl g) : ∃ f1 f2 : M, (∃ f1' : M, ∃ n : ℕ, f1 + f1' = cl (Fin n) (fun _ => 1)) ∧
      (∃ f2' : M, ∃ n : ℕ, f2 + f2' = cl (Fin n) (fun _ => 1)) ∧
      ∀ x : ℂ, x ^ 3 = 1 → ∃ k n : ℕ,
        cl (κ × κ × κ) (fun c => (Matrix.of fun p q : κ × κ × κ => ((fun a : Sp N => pp (lc g a.val)) c p.1 q.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.2) + x * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.2 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.1)) + x ^ 2 * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.2 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) + f1 + cl (Fin k) (fun _ => 1) =
        cl (Fin n) (fun _ => 1) + f2 + cl (κ × κ × κ) (fun a => pp (lc (gg r g) a.val) * ex x (Rt (g 0))) := by
  have hG := hg.1 0
  have ho : ∀ i : Fin (2 * N), g 0 * g i.succ = -(g i.succ * g 0) := fun i => hg.2 _ _ (Fin.succ_ne_zero _).symm
  let γ := g 0
  let y : Fin (2 * N) → Matrix κ κ ℂ := fun i => g i.succ
  have hy : Cl y := ⟨fun i => hg.1 _, fun i j h => hg.2 _ _ fun h' => h (Fin.succ_injective _ h')⟩
  let x : Sp N → Matrix κ κ ℂ := fun a => lc y fun i => a.val i.succ
  let s : Sp N → ℂ := fun a => ((√((1 + a.val 0) / 2) : ℝ) : ℂ)
  have nrm : ∀ a : Sp N, a.val 0 * a.val 0 + ∑ i : Fin (2 * N), a.val i.succ * a.val i.succ = 1 := fun a => by
    have := a.property
    rw [dotProduct, Fin.sum_univ_succ] at this; exact this
  have nn : ∀ a : Sp N, 0 ≤ ∑ i : Fin (2 * N), a.val i.succ * a.val i.succ := fun a =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have lo : ∀ a : Sp N, 0 ≤ (1 + a.val 0) / 2 := fun a => by nlinarith [nrm a, nn a]
  have hi : ∀ a : Sp N, (1 + a.val 0) / 2 ≤ 1 := fun a => by nlinarith [nrm a, nn a]
  have s2 : ∀ a, s a ^ 2 = (((1 + a.val 0) / 2 : ℝ) : ℂ) := fun a => by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (lo a)]
  have s2' : ∀ a, 2 * s a ^ 2 - 1 = ((a.val 0 : ℝ) : ℂ) := fun a => by rw [s2]; push_cast; ring
  have hx : ∀ a, γ * x a = -(x a * γ) := fun a => by
    simp only [x, lc, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, y, γ, ho, smul_neg, Finset.sum_neg_distrib]
  have hx' : ∀ a, x a * γ = -(γ * x a) := fun a => by rw [hx, neg_neg]
  have hxx : ∀ a, x a * x a = (4 * s a ^ 2 * (1 - s a ^ 2)) • 1 := fun a => by
    rw [lc_sq y hy]; congr 1
    have h1 : 4 * s a ^ 2 * (1 - s a ^ 2) = ((1 - a.val 0 * a.val 0 : ℝ) : ℂ) := by rw [s2]; push_cast; ring
    rw [h1]; congr 1
    have := nrm a
    rw [dotProduct]; linarith
  have x0 : ∀ a, s a = 0 → x a = 0 := fun a h => by
    have h1 : a.val 0 = -1 := by
      have h2 := s2' a
      rw [h] at h2
      have h3 : ((a.val 0 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by rw [← h2]; push_cast; ring
      exact Complex.ofReal_injective h3
    have h2 : ∑ i : Fin (2 * N), a.val i.succ * a.val i.succ = 0 := by have := nrm a; rw [h1] at this; linarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h2
    refine Finset.sum_eq_zero fun i _ => ?_
    beta_reduce
    rw [mul_self_eq_zero.1 (h3 i (Finset.mem_univ i))]; simp
  have a0c : Continuous fun a : Sp N => a.val 0 := (continuous_apply 0).comp continuous_subtype_val
  have sc : Continuous s := Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp ((continuous_const.add a0c).div_const 2))
  have xc : Continuous x := (lc_cont y).comp (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)
  have t0 : ∀ a : Sp N, x a + (2 * s a ^ 2 - 1) • γ = lc g a.val := fun a => by
    rw [s2', lc, Fin.sum_univ_succ, add_comm]; rfl
  have T0 : ∀ a : Sp N, CC r γ (x a) + (2 * s a ^ 2 - 1) • t3 γ γ γ = lc (gg r g) a.val := fun a => by
    rw [s2', lc, Fin.sum_univ_succ, add_comm]
    simp only [x, lc, CC_sum, gg, Fin.cons_zero, Fin.cons_succ]; rfl
  let e : Sp N → Matrix κ κ ℂ := fun a => pp (lc g a.val)
  have ec : Continuous e := (pp_cont _ (lcS g)).1
  let ε : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fromBlocks 1 0 0 (-1)
  let A : Sp N → Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fun a => fromBlocks (e a) 0 0 0
  let B : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fromBlocks 0 0 0 (mm γ)
  let h : Sp N → Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fun a => fromBlocks 0 (e a * mm γ) (mm γ * e a) 0
  let q : Sp N → Matrix κ (κ ⊕ κ) ℂ := fun a => fromCols (pp γ * e a) (s a • mm γ)
  let q' : Sp N → Matrix (κ ⊕ κ) κ ℂ := fun a => fromRows (e a * pp γ) (s a • mm γ)
  have AB : ∀ a, A a + B = fromBlocks (e a) 0 0 (mm γ) := fun a => by simp only [A, B, fromBlocks_add]; simp
  have hε : ε * ε = 1 := eY
  have eA : ∀ a, ε * A a = A a := fun a => by simp only [ε, A, fromBlocks_multiply]; simp
  have Ae : ∀ a, A a * ε = A a := fun a => by simp only [ε, A, fromBlocks_multiply]; simp
  have eB : ε * B = -B := by simp only [ε, B, fromBlocks_multiply, fromBlocks_neg]; simp
  have Be : B * ε = -B := by simp only [ε, B, fromBlocks_multiply, fromBlocks_neg]; simp
  have eAc : ∀ a, ε * A a = A a * ε := fun a => by rw [eA, Ae]
  have eBc : ε * B = B * ε := by rw [eB, Be]
  have AB0 : ∀ a, A a * B = 0 := fun a => by simp only [A, B, fromBlocks_multiply]; simp
  have BA0 : ∀ a, B * A a = 0 := fun a => by simp only [A, B, fromBlocks_multiply]; simp
  have ie : ∀ a, e a * e a = e a := fun a => p2 (lc_one H g hg a)
  have iA : ∀ a, A a * A a = A a := fun a => by simp only [A, fromBlocks_multiply, ie]; simp
  have iB : B * B = B := by simp only [B, fromBlocks_multiply, m2 hG, γ]; simp
  have Ac : Continuous A := ec.matrix_fromBlocks continuous_const continuous_const continuous_const
  have hc : Continuous h := continuous_const.matrix_fromBlocks (ec.matrix_mul continuous_const)
    (continuous_const.matrix_mul ec) continuous_const
  have smc : Continuous fun a => s a • mm γ := Continuous.smul (f := s) (g := fun _ => mm γ) sc continuous_const
  have qc : Continuous q := continuous_matrix fun i j => by
    rcases j with j | j
    · exact (continuous_const.matrix_mul ec).matrix_elem i j
    · exact smc.matrix_elem i j
  have qc' : Continuous q' := continuous_matrix fun i j => by
    rcases i with i | i
    · exact (ec.matrix_mul continuous_const).matrix_elem i j
    · exact smc.matrix_elem i j
  have yd := fun a => ydata (s a) γ (x a) hG (hx' a) (hxx a)
  simp only [t0] at yd
  have cu := fun a => cubedata (s a) r hr γ (x a) ε (A a) B (h a) (q a) (q' a) hG (hx a) (hxx a) hε (eA a) eB
    (by rw [AB]; exact (yd a).2.1) (by rw [AB]; exact (yd a).2.2.1) (by rw [AB]; exact (yd a).2.2.2.1)
    (by rw [AB]; exact (yd a).2.2.2.2.1) (yd a).2.2.2.2.2.1 (by rw [AB]; exact (yd a).2.2.2.2.2.2.1)
    (by rw [AB]; exact (yd a).2.2.2.2.2.2.2.1) (by rw [AB]; exact (yd a).2.2.2.2.2.2.2.2.1)
    (yd a).2.2.2.2.2.2.2.2.2.1 (yd a).2.2.2.2.2.2.2.2.2.2.1 (yd a).2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [AB]; exact (yd a).2.2.2.2.2.2.2.2.2.2.2.2.1) (yd a).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (yd a).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let δ : Sp N → ℂ := fun a => 1 - s a ^ 2 + s a ^ 8
  have δc : Continuous δ := (continuous_const.sub (sc.pow 2)).add (sc.pow 8)
  have δ0 : ∀ a, δ a ≠ 0 := fun a => by
    have h1 : δ a = ((1 - (1 + a.val 0) / 2 + ((1 + a.val 0) / 2) ^ 4 : ℝ) : ℂ) := by
      have : s a ^ 8 = (s a ^ 2) ^ 4 := by ring
      simp only [δ]; rw [this, s2]; push_cast; ring
    rw [h1]
    refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    have h2 := lo a; have h3 := hi a
    rcases h2.eq_or_lt with h4 | h4
    · rw [← h4]; norm_num
    · have := pow_pos h4 4; linarith
  let D := fun a => DD r ε (A a + B) (h a)
  let Q := fun a => t3 (q a) (q a) (q a)
  let Q' := fun a => t3 (q' a) (q' a) (q' a)
  let Ep := fun a => evp (A a) B
  let Em := fun a => evp B (A a)
  let Γ := t3 γ γ γ
  let P := fun a : Sp N => pp (lc (gg r g) a.val)
  have bg := fun a => big (s a) (δ a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (CC r γ (x a)) rfl (cu a).1 (cu a).2.1 (cu a).2.2.1
    (fun h => by rw [x0 a h]; simp only [CC, ct, t3_z1, t3_z2, t3_z3]; simp)
    (cu a).2.2.2.1 (cu a).2.2.2.2.1 (cu a).2.2.2.2.2.1 (cu a).2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.1
    (cu a).2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.2.1
    (cu a).2.2.2.2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (cu a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have iEp := fun a => (cu a).2.2.2.2.2.2.1
  have iEm := fun a => (cu a).2.2.2.2.2.2.2.1
  have GG : Γ * Γ = 1 := by simp only [Γ, t3_mul]; rw [show γ * γ = 1 from hG, t3_one]
  have PE : ∀ a : Sp N, pp (CC r γ (x a) + (2 * s a ^ 2 - 1) • Γ) = P a := fun a => congrArg pp (T0 a)
  simp only [PE] at bg
  clear PE
  -- continuity
  have Pc : Continuous P := (pp_cont _ (lcS (gg r g))).1
  have Wc : Continuous fun a => A a + B := Ac.add continuous_const
  have Dc : Continuous D := by
    have h1 : Continuous fun a => t3 (h a) 1 1 := t3_cont hc continuous_const continuous_const
    have h2 : Continuous fun a => t3 ε (h a) 1 := t3_cont continuous_const hc continuous_const
    have h3 : Continuous fun a => t3 ε ε (h a) := t3_cont continuous_const continuous_const hc
    exact (((h1.add h2).add h3).matrix_mul (t3_cont Wc Wc Wc)).const_smul r
  have Qc : Continuous Q := t3_cont qc qc qc
  have Qc' : Continuous Q' := t3_cont qc' qc' qc'
  have Epc : Continuous Ep := (t3_cont Ac Ac Ac).add (((t3_cont Ac continuous_const continuous_const).add
    (t3_cont continuous_const continuous_const Ac)).add (t3_cont continuous_const Ac continuous_const))
  have Emc : Continuous Em := (t3_cont continuous_const continuous_const continuous_const).add
    (((t3_cont continuous_const Ac Ac).add (t3_cont Ac Ac continuous_const)).add (t3_cont Ac continuous_const Ac))
  have scm : ∀ {α β : Type} [Fintype α] [Fintype β] (F : Sp N → Matrix α β ℂ), Continuous F → Continuous fun a => s a • F a := by
    intro α β _ _ F hF; exact Continuous.smul (f := s) (g := F) sc hF
  have vc : Continuous fun a => vv (s a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (P a) :=
    (Dc.matrix_mul Epc).matrix_fromBlocks (scm _ (Qc'.matrix_mul continuous_const))
      (Pc.matrix_mul (continuous_const.matrix_mul Qc)).neg (Pc.matrix_mul continuous_const)
  have uc : Continuous fun a => uu (s a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (P a) :=
    (Dc.matrix_mul Emc).matrix_fromBlocks (Qc'.matrix_mul (continuous_const.matrix_mul Pc)).neg
      (scm _ (continuous_const.matrix_mul Qc)) (continuous_const.matrix_mul Pc)
  -- equivariance
  have rEp : ∀ a, Rt ε * Ep a = Ep a * Rt ε := fun a => Rt_ev _ _ (eAc a) eBc
  have rEm : ∀ a, Rt ε * Em a = Em a * Rt ε := fun a => Rt_ev _ _ eBc (eAc a)
  have rD : ∀ a, Rt ε * D a = D a * Rt ε := fun a => by
    obtain ⟨a1, a2, a3⟩ := Rt_ct hε (h a) (yd a).2.2.2.2.2.1
    have eW : ε * (A a + B) = (A a + B) * ε := by rw [mul_add, add_mul, eAc, eBc]
    have a4 := Rt_even _ _ _ eW eW eW
    simp only [D, DD, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (t3 _ _ _) (Rt ε), ← a4, ← Matrix.mul_assoc]; congr 1
    simp only [mul_add, add_mul, a1, a2, a3]; abel
  have rQ : ∀ a, Rt γ * Q a = Q a * Rt ε := fun a => Rt_int _ (yd a).2.2.2.2.2.2.2.2.2.1
  have rQ' : ∀ a, Rt ε * Q' a = Q' a * Rt γ := fun a => Rt_int _ (yd a).2.2.2.2.2.2.2.2.2.2.1
  have rG : Rt γ * Γ = Γ * Rt γ := Rt_G
  have rT : ∀ a : Sp N, Rt γ * lc (gg r g) a.val = lc (gg r g) a.val * Rt γ := fun a => by
    rw [← T0, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Rt_CC r hG _ (hx a), Rt_G]
  have rP : ∀ a, Rt γ * P a = P a * Rt γ := fun a => (comm_pp (rT a)).1
  obtain ⟨rp, rm⟩ := comm_pp rG
  clear cu yd t0 T0
  clear_value D Q Q' δ s
  let R : Matrix _ _ ℂ := fromBlocks (Rt ε) 0 0 (Rt γ)
  have R3 : R * R * R = 1 := by
    simp only [R, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [Rt3 hε, Rt3 hG, fromBlocks_one]
  have Rv : ∀ a, R * vv (s a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (P a) = vv (s a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (P a) * R := by
    intro a
    simp only [R, vv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, rD, Matrix.mul_assoc, rEp, Matrix.mul_assoc]
    · rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, rQ', Matrix.mul_assoc, rm, Matrix.mul_assoc]
    · rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, rP, Matrix.mul_assoc, ← Matrix.mul_assoc (Rt γ), rp,
        Matrix.mul_assoc (pp Γ), rQ]; simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, rP, Matrix.mul_assoc, rm, Matrix.mul_assoc]
  have Ru : ∀ a, R * uu (s a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (P a) = uu (s a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (P a) * R := by
    intro a
    simp only [R, uu, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, rD, Matrix.mul_assoc, rEm, Matrix.mul_assoc]
    · rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, rQ', Matrix.mul_assoc, ← Matrix.mul_assoc (Rt γ), rp,
        Matrix.mul_assoc (pp Γ), rP]; simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, rm, Matrix.mul_assoc, rQ, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, rm, Matrix.mul_assoc, rP, Matrix.mul_assoc]
  have c3 : ∀ {A B C : Sp N → Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ}, (∀ a, A a * A a = A a) → (∀ a, B a * B a = B a) →
      (∀ a, C a * C a = C a) → ∀ a, t3 (A a) (B a) (C a) * t3 (A a) (B a) (C a) = t3 (A a) (B a) (C a) :=
    fun h1 h2 h3 a => by rw [t3_mul, h1, h2, h3]
  refine ⟨cl _ (fun a => t3 (A a) B B), cl _ (fun a => t3 B (A a) (A a)),
    cl_compl H _ (t3_cont Ac continuous_const continuous_const) (c3 iA (fun _ => iB) fun _ => iB),
    cl_compl H _ (t3_cont continuous_const Ac Ac) (c3 (fun _ => iB) iA iA), fun z hz => ?_⟩
  have cut := cut_iso z hz R R3 δ δc δ0 _ _ _ _ uc vc (fun a => (bg a).1) (fun a => (bg a).2) Ru Rv
  have e1 : ∀ (I : Sp N → Matrix ((κ ⊕ κ) × (κ ⊕ κ) × (κ ⊕ κ)) ((κ ⊕ κ) × (κ ⊕ κ) × (κ ⊕ κ)) ℂ)
      (J : Sp N → Matrix (κ × κ × κ) (κ × κ × κ) ℂ), (fun a => fromBlocks (I a) 0 0 (J a) * ex z R) =
      fun a => fromBlocks (I a * ex z (Rt ε)) 0 0 (J a * ex z (Rt γ)) := by
    intro I J; funext a
    simp only [R, ex_blk, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [e1 Ep fun _ => mm Γ, e1 Em P] at cut
  have i1 := fun a => cut_id z hz _ (Rt3 hε) _ (iEp a) (rEp a)
  have i2 := fun a => cut_id z hz _ (Rt3 hε) _ (iEm a) (rEm a)
  have i3 := cut_id z hz _ (Rt3 hG) _ (m2 GG) rm
  have i4 := fun a : Sp N => cut_id z hz _ (Rt3 hG) (P a) (p2 (lc_one H _ (gg_cl r hr g hg) a)) (rP a)
  have k1 : Continuous fun a => Ep a * ex z (Rt ε) := Epc.matrix_mul continuous_const
  have k2 : Continuous fun a => Em a * ex z (Rt ε) := Emc.matrix_mul continuous_const
  have k4 : Continuous fun a => P a * ex z (Rt γ) := Pc.matrix_mul continuous_const
  have E1 := (H.1 _ _ _ _ (jcont k1 continuous_const) (jid i1 fun _ => i3) (jcont k2 k4) (jid i2 i4)).2 cut
  rw [H.2 _ _ _ _ k1 i1 continuous_const fun _ => i3, H.2 _ _ _ _ k2 i2 k4 i4] at E1
  have E2 := cl_ev H z hz ε hε A (fun _ => B) Ac continuous_const iA (fun _ => iB) AB0 BA0 eAc fun _ => eBc
  have E3 := cl_ev H z hz ε hε (fun _ => B) A continuous_const Ac (fun _ => iB) iA BA0 AB0 (fun _ => eBc) eAc
  have E4 := cl_cu H z hz e ec ie
  obtain ⟨k, hk⟩ := cl_const H _ i3
  obtain ⟨m, hm⟩ := cl_const H _ (cut_id z hz _ (Rt3 hε) (t3 B B B) (by rw [t3_mul, iB]) (Rt_even _ _ _ eBc eBc eBc))
  refine ⟨k, m, ?_⟩
  rw [← hk, ← hm]
  refine Eq.trans ?_ (E1.trans ?_)
  · refine Eq.trans ?_ (congrArg (· + _) E2.symm)
    beta_reduce
    exact congrArg (· + _ + _) E4.symm
  · exact congrArg (· + _) E3
end

set_option maxHeartbeats 1600000 in
/-- psi^3 on Clifford bundles. -/
theorem psi3 : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro N hN n c hc S e
  let g : Fin (2 * N + 1) → Matrix (Fin n) (Fin n) ℂ := fun i => c (Pi.single i 1)
  have hcg : ∀ a, c a = lc g a := by
    intro a
    have h : a = ∑ i, a i • (Pi.single i (1 : ℝ) : Fin (2 * N + 1) → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; ext x y; simp [g]
  have hg : Cl g := by
    have pol : ∀ a b, c a * c b + c b * c a = ((2 * dotProduct a b : ℝ) : ℂ) • 1 := by
      intro a b
      have h := hc (a + b)
      have h1 : dotProduct (a + b) (a + b) = dotProduct a a + 2 * dotProduct a b + dotProduct b b := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b a]; ring
      rw [map_add, add_mul, mul_add, mul_add, hc a, hc b, h1] at h
      have h2 : c a * c b + c b * c a = (((dotProduct a a : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + c a * c b +
        (c b * c a + ((dotProduct b b : ℝ) : ℂ) • 1)) - ((dotProduct a a : ℝ) : ℂ) • 1 - ((dotProduct b b : ℝ) : ℂ) • 1 := by abel
      rw [h2, h]; push_cast; module
    constructor
    · intro i
      have := hc (Pi.single i 1)
      simpa using this
    · intro i j h
      have := pol (Pi.single i 1) (Pi.single j 1)
      have h1 : dotProduct (Pi.single i (1 : ℝ) : Fin (2 * N + 1) → ℝ) (Pi.single j 1) = 0 := by simp [h]
      rw [h1] at this
      exact eq_neg_of_add_eq_zero_left (by simpa using this)
  have he : e = fun a : Sp N => pp (lc g a.val) := by funext a; simp only [e, pp, hcg]
  clear_value e
  subst he
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r * r = 1 / 3 := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 3 : ℂ) two_pos
    exact ⟨z, by rw [← pow_two, hz]⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 + w + 1 = 0 := ⟨(-1 + z) / 2, by linear_combination hz / 4⟩
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  obtain ⟨M, _, cl, HH⟩ := mon (Sp N)
  have H : IsCl (Sp N) M cl := HH
  have ec : Continuous fun a : Sp N => pp (lc g a.val) := (pp_cont _ (lcS g)).1
  have ie : ∀ a : Sp N, pp (lc g a.val) * pp (lc g a.val) = pp (lc g a.val) := fun a => p2 (lc_one H g hg a)
  obtain ⟨f1, f2, ⟨f1', n1, hf1⟩, ⟨f2', n2, hf2⟩, st⟩ := step H r hr g hg
  obtain ⟨k1, m1, s1⟩ := st 1 (one_pow 3)
  obtain ⟨kw, mw, sw⟩ := st w hw3
  obtain ⟨p1, q1, u1, v1⟩ := cl_part H r hr g hg 1 (one_pow 3)
  obtain ⟨pw, qw, u2, v2⟩ := cl_part H r hr g hg w hw3
  obtain ⟨p, q, u3, v3⟩ := cl_cliff H g hg
  obtain ⟨g1, g2⟩ := gg_tr r hr g hg
  rw [u1] at s1
  rw [u2] at sw
  have hn : p1 + qw + 3 ^ N * q = pw + q1 + 3 ^ N * p := by
    have h1 : trace (vol (gg r g) * ex 1 (Rt (g 0))) - trace (vol (gg r g) * ex w (Rt (g 0))) = 3 ^ N * trace (vol g) := by
      simp only [ex, mul_smul_comm, mul_add, trace_smul, trace_add, smul_eq_mul, g1, g2]
      linear_combination (-(1 / 3) * (3 ^ N * trace (vol g))) * hw
    rw [v1, v2, v3] at h1
    have h2 : (((p1 : ℂ) - q1) - (pw - qw) - 3 ^ N * (p - q)) * trace (vol (dl N)) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_right (tau_ne N)
    have h4 : ((p1 + qw + 3 ^ N * q : ℕ) : ℂ) = ((pw + q1 + 3 ^ N * p : ℕ) : ℂ) := by push_cast; linear_combination h3
    exact_mod_cast h4
  have key := fin_alg _ _ f1 f2 f1' f2' _ _ _ _ _ _ _ p1 q1 pw qw p q (3 ^ N) s1 sw hn
  -- P + P' is trivial
  have dd := fun a : Sp N => lc_one H (dl N) (dl_cl N) a
  obtain ⟨dc1, dc2⟩ := pp_cont _ (lcS (N := N) (dl N))
  obtain ⟨d, hd⟩ := cl_const H (1 : Matrix (DT N) (DT N) ℂ) (one_mul 1)
  have PP : cl (DT N) (fun a => pp (lc (dl N) a.val)) + cl (DT N) (fun a => mm (lc (dl N) a.val)) = cl (Fin d) (fun _ => 1) := by
    rw [← hd, ← cl_orth H _ _ dc1 dc2 (fun a => p2 (dd a)) (fun a => m2 (dd a)) (fun a => pm0 (dd a)) (fun a => mp0 (dd a))]
    congr 1; funext a; exact pm _
  have ten := cl_ten H (3 ^ N) _ ec ie
  rw [← u3, hf1, hf2, PP] at key
  -- collect trivial summands
  have ns : ∀ T p : ℕ, cl (Fin 0) (fun _ => 1) + T • cl (Fin p) (fun _ => 1) = cl (Fin (0 + T * p)) (fun _ => 1) :=
    fun T p => cl_nsmul H T p 0
  let c1 := fun m : ℕ => cl (Fin m) (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ))
  have ca : ∀ a b, c1 a + c1 b = c1 (a + b) := fun a b => (cl_fin H a b).symm
  have cm : ∀ T p q : ℕ, c1 q + T • c1 p = c1 (q + T * p) := fun T p q => cl_nsmul H T p q
  obtain ⟨X, Y, key2⟩ : ∃ X Y : ℕ, cl _ (fun c => (Matrix.of fun p q : (Fin n) × (Fin n) × (Fin n) => ((fun a : Sp N => pp (lc g a.val)) c p.1 q.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.2) + 1 * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.2 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.1)) + 1 ^ 2 * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.2 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.1))) / 3 : Matrix ((Fin n) × (Fin n) × (Fin n)) ((Fin n) × (Fin n) × (Fin n)) ℂ)) + c1 X =
      cl _ (fun c => (Matrix.of fun p q : (Fin n) × (Fin n) × (Fin n) => ((fun a : Sp N => pp (lc g a.val)) c p.1 q.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.2) + w * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.2 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.1)) + w ^ 2 * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.2 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.1))) / 3 : Matrix ((Fin n) × (Fin n) × (Fin n)) ((Fin n) × (Fin n) × (Fin n)) ℂ)) +
      (cl (Fin n × Fin (3 ^ N)) (fun a : Sp N => pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℂ)) + c1 Y) := by
    refine ⟨n1 + n2 + k1 + mw + 0 + 3 ^ N * 0 + (pw + qw + 3 ^ N * q) * d, n1 + n2 + m1 + kw + 0 + (pw + q1) * d, ?_⟩
    rw [ten]
    simp only [← cm, ← ca]
    refine Eq.trans ?_ (key.trans ?_)
    · rfl
    · simp only [c1]
      have h0 : cl (Fin 0) (fun _ => 1) + cl (Fin 0) (fun _ => 1) = cl (Fin 0) (fun _ => 1) := ca 0 0
      have h1 : c1 kw + c1 0 = c1 kw := ca kw 0
      have h2 : cl (Fin kw) (fun _ => 1) + cl (Fin 0) (fun _ => 1) + cl (Fin 0) (fun _ => 1) =
        cl (Fin kw) (fun _ => 1) + cl (Fin 0) (fun _ => 1) := by rw [add_assoc, h0]
      calc _ = cl _ (fun c => (Matrix.of fun p q : (Fin n) × (Fin n) × (Fin n) => ((fun a : Sp N => pp (lc g a.val)) c p.1 q.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.2) + w * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.2 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.1)) + w ^ 2 * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.2 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.1))) / 3 : Matrix ((Fin n) × (Fin n) × (Fin n)) ((Fin n) × (Fin n) × (Fin n)) ℂ)) + 3 ^ N • cl _ (fun a : Sp N => pp (lc g a.val)) +
            (cl (Fin n1) (fun _ => 1) + cl (Fin n2) (fun _ => 1) + cl (Fin m1) (fun _ => 1) +
            (cl (Fin kw) (fun _ => 1) + cl (Fin 0) (fun _ => 1)) + (pw + q1) • cl (Fin d) (fun _ => 1)) := by abel
        _ = _ := by rw [← h2]; abel
  -- ranks
  have base : Sp N := ⟨Pi.single 0 1, by simp⟩
  obtain ⟨s, us, vs, UV, VU⟩ := factor (pp (lc g base.val)) (ie base)
  have tb : trace (pp (lc g base.val)) = s := by rw [← UV, trace_mul_comm, VU, trace_one, Fintype.card_fin]
  have tg : ∀ i, trace (g i) = 0 := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin (2 * N + 1), i ≠ j := by
      have : Nontrivial (Fin (2 * N + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, hj.symm⟩
    have h1 : trace (g i) = trace (g i * g j * g j) := by rw [Matrix.mul_assoc, hg.1, Matrix.mul_one]
    have h2 : trace (g i * g j * g j) = -trace (g i) := by
      rw [hg.2 i j hj, Matrix.neg_mul, trace_neg, trace_mul_comm, ← Matrix.mul_assoc, hg.1, Matrix.one_mul]
    have h3 : trace (g i) = -trace (g i) := h1.trans h2
    linear_combination (1 / 2 : ℂ) * h3
  have te : ∀ a : Sp N, trace (pp (lc g a.val)) = (1 / 2 : ℂ) * n := by
    intro a
    simp only [pp, lc, trace_smul, trace_add, trace_one, trace_sum, tg, smul_eq_mul, mul_zero, Finset.sum_const_zero,
      add_zero, Fintype.card_fin]
  have ts : ∀ a : Sp N, trace (pp (lc g a.val)) = s := fun a => by rw [te, ← tb, te]
  have oc : ∀ m : ℕ, ∀ c : Sp N, (1 : Matrix (Fin m) (Fin m) ℂ) * 1 = 1 := fun m _ => one_mul 1
  have A1c := cu_cont (1 : ℂ) _ ec
  have A1i := cu_id (1 : ℂ) (one_pow 3) _ ie
  have Awc := cu_cont w _ ec
  have Awi := cu_id w hw3 _ ie
  have tc : Continuous fun a : Sp N => pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℂ) :=
    continuous_matrix fun i j => (ec.matrix_elem _ _).mul continuous_const
  have ti : ∀ a : Sp N, pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℂ) * (pp (lc g a.val) ⊗ₖ 1) =
      pp (lc g a.val) ⊗ₖ 1 := fun a => by rw [← mul_kronecker_mul, ie, one_mul]
  have back : ∀ X Y : ℕ, cl _ (fun c => (Matrix.of fun p q : (Fin n) × (Fin n) × (Fin n) => ((fun a : Sp N => pp (lc g a.val)) c p.1 q.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.2) + 1 * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.2 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.1)) + 1 ^ 2 * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.2 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.1))) / 3 : Matrix ((Fin n) × (Fin n) × (Fin n)) ((Fin n) × (Fin n) × (Fin n)) ℂ)) + c1 X =
      cl _ (fun c => (Matrix.of fun p q : (Fin n) × (Fin n) × (Fin n) => ((fun a : Sp N => pp (lc g a.val)) c p.1 q.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.2) + w * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.2 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.1)) + w ^ 2 * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.2 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.1))) / 3 : Matrix ((Fin n) × (Fin n) × (Fin n)) ((Fin n) × (Fin n) × (Fin n)) ℂ)) +
      (cl (Fin n × Fin (3 ^ N)) (fun a : Sp N => pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℂ)) + c1 Y) →
      _ := fun X Y h => by
    rw [← H.2 _ _ _ _ A1c A1i continuous_const (oc X), ← H.2 _ _ _ _ tc ti continuous_const (oc Y),
      ← H.2 _ _ _ _ Awc Awi (jcont tc continuous_const) (jid ti (oc Y))] at h
    exact (H.1 _ _ _ _ (jcont A1c continuous_const) (jid A1i (oc X)) (jcont Awc (jcont tc continuous_const))
      (jid Awi (jid ti (oc Y)))).1 h
  have rk : X + s = 3 ^ N * s + Y := by
    obtain ⟨u, v, -, -, h1, h2⟩ := back X Y key2
    have h3 : trace (u base * v base) = trace (v base * u base) := trace_mul_comm _ _
    rw [h1, h2] at h3
    rw [tr_blk, tr_blk, tr_blk] at h3
    have q1 := cu_tr 1 (one_pow 3) (fun a : Sp N => pp (lc g a.val)) base (ie base)
    have q2 := cu_tr w hw3 (fun a : Sp N => pp (lc g a.val)) base (ie base)
    replace h3 := (congrArg (· + trace (1 : Matrix (Fin X) (Fin X) ℂ)) q1).symm.trans (h3.trans (congrArg (· + (trace (pp (lc g base.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℂ)) + trace (1 : Matrix (Fin Y) (Fin Y) ℂ))) q2))
    beta_reduce at h3
    rw [trace_kronecker] at h3
    simp only [ts, trace_one, Fintype.card_fin] at h3
    have h4 : ((X + s : ℕ) : ℂ) = ((3 ^ N * s + Y : ℕ) : ℂ) := by
      push_cast at h3 ⊢
      linear_combination h3 + (1 / 3) * s * hw
    exact_mod_cast h4
  have key3 : cl _ (fun c => (Matrix.of fun p q : (Fin n) × (Fin n) × (Fin n) => ((fun a : Sp N => pp (lc g a.val)) c p.1 q.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.2) + 1 * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.2 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.1)) + 1 ^ 2 * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.2 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.1))) / 3 : Matrix ((Fin n) × (Fin n) × (Fin n)) ((Fin n) × (Fin n) × (Fin n)) ℂ)) + c1 (3 ^ N * s + Y) =
      cl _ (fun c => (Matrix.of fun p q : (Fin n) × (Fin n) × (Fin n) => ((fun a : Sp N => pp (lc g a.val)) c p.1 q.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.2) + w * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.1 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.2.2 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.1)) + w ^ 2 * ((fun a : Sp N => pp (lc g a.val)) c p.1 q.2.2 * ((fun a : Sp N => pp (lc g a.val)) c p.2.1 q.1 * (fun a : Sp N => pp (lc g a.val)) c p.2.2 q.2.1))) / 3 : Matrix ((Fin n) × (Fin n) × (Fin n)) ((Fin n) × (Fin n) × (Fin n)) ℂ)) +
      (cl (Fin n × Fin (3 ^ N)) (fun a : Sp N => pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℂ)) + c1 (s + Y)) := by
    rw [← rk, ← ca, ← add_assoc, key2, ← ca s Y]; abel
  obtain ⟨u, v, hu, hv, h1, h2⟩ := back _ _ key3
  exact ⟨w, s, Y, hw, ts, u, v, hu, hv, h1, h2⟩

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2.psi3
