/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit d989918e4733db2ebd0b928a5cbf2e0c09a22c23).
Proof from @shubhamphal (PR #183818, commit a8db1b29f14f6f6d19b383f0c59be3d377b1c09b).
Source: https://github.com/shubhamphal/open-math-agents/blob/a8db1b29f14f6f6d19b383f0c59be3d377b1c09b/proofs/mo-390312.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_390312

/-!
# MathOverflow 390312: Integral Domains with Prescribed Maximal Division-Chain Length

Unconditional affirmative resolution of MathOverflow question 390312 (Pace P. Nielsen, April 2021):
for every `n ≥ 3` (in particular all `n > 5`), we construct a countable characteristic-zero
integral domain `R` with unit group `ℚˣ` in which every comaximal pair admits a terminating
division chain of length at most `n`, while a polynomial continuant pair `(q_{n+1}, q_n)` admits no
terminating division chain of length strictly less than `n`.
-/

namespace OMA.S_mo_390312

section Proof

open Polynomial

/-! ### Part 1: Division-chain identities and `2 × 2` step-matrix block collapse -/

lemma map_rem {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) (s : ℕ → R) :
    ∀ k : ℕ, f (rem a b s k) = rem (f a) (f b) (fun i => f (s i)) k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by simp [rem, map_rem f a b s (k + 1), map_rem f a b s k]

lemma termBy_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a b : R} {m : ℕ}
    (h : TermBy a b m) : TermBy (f a) (f b) m := by
  rcases h with ⟨s, hs⟩
  exact ⟨fun i => f (s i), by rw [← map_rem, hs, map_zero]⟩

lemma rem_congr {R : Type} [CommRing R] (a b : R) {s t : ℕ → R} :
    ∀ {k : ℕ}, (∀ i, 2 ≤ i → i ≤ k → s i = t i) → rem a b s k = rem a b t k
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, h => by
    have h1 : rem a b s (k + 1) = rem a b t (k + 1) :=
      rem_congr a b fun i hi1 hi2 => h i hi1 (by omega)
    have h2 : rem a b s k = rem a b t k :=
      rem_congr a b fun i hi1 hi2 => h i hi1 (by omega)
    simp [rem, h1, h2, h (k + 2) (by omega) (by omega)]

lemma isCoprime_rem {R : Type} [CommRing R] {a b : R} (hab : IsCoprime a b) (s : ℕ → R) :
    ∀ k : ℕ, IsCoprime (rem a b s k) (rem a b s (k + 1))
  | 0 => hab
  | k + 1 => by
    rcases isCoprime_rem hab s k with ⟨u, v, huv⟩
    refine ⟨v - u * s (k + 2), u, ?_⟩
    simp only [rem]
    linear_combination huv

lemma isUnit_rem_of_zero {R : Type} [CommRing R] {a b : R} (hab : IsCoprime a b) {s : ℕ → R}
    {m : ℕ} (h : rem a b s (m + 1) = 0) : IsUnit (rem a b s m) := by
  have hc := isCoprime_rem hab s m
  rw [h] at hc
  exact isCoprime_zero_right.mp hc

lemma termBy_of_isUnit_rem {R : Type} [CommRing R] {a b : R} {s : ℕ → R} {m : ℕ}
    (hm : 1 ≤ m) (hu : IsUnit (rem a b s m)) : TermBy a b m := by
  rcases m with _ | m'
  · omega
  rcases hu.exists_right_inv with ⟨v, hv⟩
  let t : ℕ → R := fun i => if i = m' + 2 then -(v * rem a b s m') else s i
  refine ⟨t, ?_⟩
  have h1 : rem a b t (m' + 1) = rem a b s (m' + 1) :=
    rem_congr a b fun i _ hi => if_neg (by omega)
  have h2 : rem a b t m' = rem a b s m' :=
    rem_congr a b fun i _ hi => if_neg (by omega)
  have ht : t (m' + 2) = -(v * rem a b s m') := if_pos rfl
  simp only [rem, h1, h2, ht]
  calc rem a b s (m' + 1) * -(v * rem a b s m') + rem a b s m'
      = -(rem a b s (m' + 1) * v) * rem a b s m' + rem a b s m' := by ring
    _ = 0 := by rw [hv]; ring

lemma termBy_zero_iff {R : Type} [CommRing R] (a b : R) : TermBy a b 0 ↔ b = 0 :=
  ⟨fun ⟨_, hs⟩ => hs, fun hb => ⟨0, hb⟩⟩

lemma termBy_one_of_isUnit {R : Type} [CommRing R] (a : R) {b : R} (hb : IsUnit b) :
    TermBy a b 1 :=
  termBy_of_isUnit_rem (s := 0) (m := 1) le_rfl hb

lemma termBy_two_of_isUnit {R : Type} [CommRing R] {a : R} (ha : IsUnit a) (b : R) :
    TermBy a b 2 :=
  termBy_of_isUnit_rem (s := 0) (m := 2) (by omega) (by simpa [rem] using ha)

def stepMat {R : Type} [CommRing R] (q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, q]

def stepList {R : Type} [CommRing R] (qs : List R) : Matrix (Fin 2) (Fin 2) R :=
  (qs.map stepMat).prod

lemma stepList_nil {R : Type} [CommRing R] : stepList ([] : List R) = 1 := rfl

lemma stepList_cons {R : Type} [CommRing R] (q : R) (qs : List R) :
    stepList (q :: qs) = stepMat q * stepList qs := by
  simp [stepList]

lemma stepList_append {R : Type} [CommRing R] (xs ys : List R) :
    stepList (xs ++ ys) = stepList xs * stepList ys := by
  simp [stepList, List.prod_append]

lemma det_stepMat {R : Type} [CommRing R] (q : R) : (stepMat q).det = -1 := by
  simp [stepMat, Matrix.det_fin_two]

lemma det_stepList {R : Type} [CommRing R] :
    ∀ qs : List R, (stepList qs).det = (-1 : R) ^ qs.length
  | [] => by simp [stepList_nil]
  | q :: qs => by simp [stepList_cons, det_stepMat, det_stepList qs, pow_succ, mul_comm]

lemma stepMat_mulVec {R : Type} [CommRing R] (q u v : R) :
    (stepMat q).mulVec ![u, v] = ![v, v * q + u] := by
  ext i
  fin_cases i <;> simp [stepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm, add_comm]

def chainQuotes {R : Type} (s : ℕ → R) : ℕ → List R
  | 0 => []
  | k + 1 => s (k + 2) :: chainQuotes s k

lemma length_chainQuotes {R : Type} (s : ℕ → R) :
    ∀ k : ℕ, (chainQuotes s k).length = k
  | 0 => rfl
  | k + 1 => by simp [chainQuotes, length_chainQuotes s k]

lemma stepList_chainQuotes_mulVec {R : Type} [CommRing R] (a b : R) (s : ℕ → R) :
    ∀ k : ℕ, (stepList (chainQuotes s k)).mulVec ![a, b] = ![rem a b s k, rem a b s (k + 1)]
  | 0 => by simp [chainQuotes, stepList_nil, rem]
  | k + 1 => by
    rw [chainQuotes, stepList_cons, ← Matrix.mulVec_mulVec, stepList_chainQuotes_mulVec a b s k,
      stepMat_mulVec]
    rfl

lemma chainQuotes_split {R : Type} (s : ℕ → R) {a b : ℕ} (h : a ≤ b) :
    ∃ pre : List R, pre.length = b - a ∧ chainQuotes s b = pre ++ chainQuotes s a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact ⟨[], rfl, rfl⟩
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab
      exact ⟨[], by simp, rfl⟩
    · rcases ih (by omega) with ⟨pre, hlen, hq⟩
      refine ⟨s (b + 2) :: pre, by simp [hlen]; omega, ?_⟩
      simp [chainQuotes, hq]

lemma chainQuotes_five_split {R : Type} (s : ℕ → R) {j₀ j₁ m : ℕ}
    (h1 : 2 ≤ j₀) (h2 : j₀ ≤ j₁) (h3 : j₁ + 1 ≤ m) :
    ∃ pre mid suf : List R,
      pre.length = m - j₁ - 1 ∧
      mid.length = j₁ - j₀ + 1 ∧
      suf.length = j₀ - 2 ∧
      (∀ i : Fin mid.length, mid[i] = s (j₁ + 1 - i.val)) ∧
      chainQuotes s m = pre ++ (s (j₁ + 2) :: (mid ++ (s j₀ :: suf))) := by
  have hsuf : chainQuotes s (j₀ - 1) = s j₀ :: chainQuotes s (j₀ - 2) := by
    have hk : j₀ - 1 = (j₀ - 2) + 1 := by omega
    have hk2 : (j₀ - 2) + 2 = j₀ := by omega
    rw [hk, chainQuotes, hk2]
  have hmid : ∀ L : ℕ, ∃ mid : List R, mid.length = L ∧
      (∀ i : Fin mid.length, mid[i] = s (j₀ + L - i.val)) ∧
      chainQuotes s (j₀ - 1 + L) = mid ++ chainQuotes s (j₀ - 1) := by
    intro L
    induction L with
    | zero => exact ⟨[], rfl, fun i => i.elim0, by simp⟩
    | succ L ih =>
      rcases ih with ⟨mid, hlen, hget, hq⟩
      refine ⟨s (j₀ + L + 1) :: mid, by simp [hlen], ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [Nat.add_assoc]
        · intro i'
          change mid[i'.val] = s (j₀ + (L + 1) - (i'.val + 1))
          rw [show mid[i'.val] = mid[i'] from rfl, hget i']
          congr 1
          omega
      · have hk : j₀ - 1 + (L + 1) = (j₀ - 1 + L) + 1 := by omega
        have hk2 : (j₀ - 1 + L) + 2 = j₀ + L + 1 := by omega
        rw [hk, chainQuotes, hk2, hq, List.cons_append]
  rcases hmid (j₁ - j₀ + 1) with ⟨mid, hmlen, hmget, hmq⟩
  have hidx1 : j₀ - 1 + (j₁ - j₀ + 1) = j₁ := by omega
  have hidx2 : j₀ + (j₁ - j₀ + 1) = j₁ + 1 := by omega
  rw [hidx1] at hmq
  have hleft :
      chainQuotes s (j₁ + 1) = s (j₁ + 2) :: (mid ++ (s j₀ :: chainQuotes s (j₀ - 2))) := by
    rw [chainQuotes, hmq, hsuf]
  rcases chainQuotes_split s h3 with ⟨pre, hplen, hpq⟩
  refine ⟨pre, mid, chainQuotes s (j₀ - 2), by omega, hmlen, length_chainQuotes s _, ?_, ?_⟩
  · intro i
    rw [hmget i, hidx2]
  · rw [hpq, hleft]

lemma termBy_of_stepList {R : Type} [CommRing R] (a b : R) :
    ∀ (qs : List R), ((stepList qs).mulVec ![a, b]) 1 = 0 → TermBy a b qs.length
  | [], h => ⟨0, by simpa [stepList_nil, rem] using h⟩
  | q :: qs, h => by
    have ih : ∀ (k : ℕ) (xs : List R), xs.length = k →
        ∃ s : ℕ → R, chainQuotes s k = xs := by
      intro k
      induction k with
      | zero =>
        intro xs hxs
        obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hxs
        exact ⟨fun _ => 0, rfl⟩
      | succ k ihk =>
        intro xs hxs
        rcases xs with _ | ⟨x, xs'⟩
        · simp at hxs
        rcases ihk xs' (by simpa using hxs) with ⟨s, hs⟩
        let t : ℕ → R := fun i => if i = k + 2 then x else s i
        have hcq : ∀ j ≤ k, chainQuotes t j = chainQuotes s j := by
          intro j hj
          induction j with
          | zero => rfl
          | succ j ihj =>
            have hne : j + 2 ≠ k + 2 := by omega
            simp only [chainQuotes, t, if_neg hne, ihj (by omega)]
        exact ⟨t, by simp [chainQuotes, t, hcq k le_rfl, hs]⟩
    rcases ih (q :: qs).length (q :: qs) rfl with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have hv := stepList_chainQuotes_mulVec a b s (q :: qs).length
    rw [hs] at hv
    have h1 := congr_fun hv 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact h1.symm.trans h

lemma stepMat_mul_diagonal {R : Type} [CommRing R] (q : R) (u₁ u₂ : Rˣ) :
    stepMat q * Matrix.diagonal ![(u₁ : R), (u₂ : R)] =
      Matrix.diagonal ![(u₂ : R), (u₁ : R)] * stepMat ((↑u₁⁻¹ : R) * (u₂ : R) * q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stepMat, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-(u₂ : R) * q) * u₁.mul_inv

lemma stepList_mul_diagonal {R : Type} [CommRing R] :
    ∀ (qs : List R) (u₁ u₂ : Rˣ), ∃ (v₁ v₂ : Rˣ) (qs' : List R),
      qs'.length = qs.length ∧
      stepList qs * Matrix.diagonal ![(u₁ : R), (u₂ : R)] =
        Matrix.diagonal ![(v₁ : R), (v₂ : R)] * stepList qs'
  | [], u₁, u₂ => ⟨u₁, u₂, [], rfl, by simp [stepList_nil]⟩
  | q :: qs, u₁, u₂ => by
    rcases stepList_mul_diagonal qs u₁ u₂ with ⟨w₁, w₂, qs', hlen, heq⟩
    refine ⟨w₂, w₁, ((↑w₁⁻¹ : R) * (w₂ : R) * q) :: qs', by simp [hlen], ?_⟩
    rw [stepList_cons, mul_assoc, heq, ← mul_assoc, stepMat_mul_diagonal, mul_assoc,
      ← stepList_cons]

lemma stepMat_block_collapse {R : Type} [CommRing R] (qL qR : R) (M : Matrix (Fin 2) (Fin 2) R)
    (h11 : M 1 1 = 0) (hdet : IsUnit M.det) :
    ∃ (u₁ u₂ : Rˣ) (qNew : R),
      stepMat qL * (M * stepMat qR) =
        Matrix.diagonal ![(u₁ : R), (u₂ : R)] * stepMat qNew := by
  have hd : M.det = -(M 0 1 * M 1 0) := by simp [Matrix.det_fin_two, h11]
  have hprod : IsUnit (M 0 1 * M 1 0) := by
    rcases hdet with ⟨u, hu⟩
    refine IsUnit.of_mul_eq_one (-(↑u⁻¹ : R)) ?_
    calc M 0 1 * M 1 0 * -(↑u⁻¹ : R) = -(M 0 1 * M 1 0) * (↑u⁻¹ : R) := by ring
      _ = (u : R) * (↑u⁻¹ : R) := by rw [← hd, ← hu]
      _ = 1 := u.mul_inv
  have hu₂ : IsUnit (M 0 1) := isUnit_of_mul_isUnit_left hprod
  have hu₁ : IsUnit (M 1 0) := isUnit_of_mul_isUnit_right hprod
  let u₁ : Rˣ := hu₁.unit
  let u₂ : Rˣ := hu₂.unit
  have h1 : (u₁ : R) = M 1 0 := rfl
  have h2 : (u₂ : R) = M 0 1 := rfl
  have hu2inv : M 0 1 * (↑u₂⁻¹ : R) = 1 := u₂.mul_inv
  refine ⟨u₁, u₂, (↑u₂⁻¹ : R) * M 0 0 + (↑u₂⁻¹ : R) * (u₁ : R) * qL + qR, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stepMat, Matrix.mul_apply, Fin.sum_univ_two, h11, h1, h2]
  linear_combination -(M 0 0 + M 1 0 * qL) * hu2inv

lemma termBy_collapse {R : Type} [CommRing R] {a b : R} (pre mid suf : List R) (qL qR : R)
    (h11 : (stepList mid) 1 1 = 0)
    (hend : ((stepList (pre ++ (qL :: (mid ++ (qR :: suf))))).mulVec ![a, b]) 1 = 0) :
    TermBy a b (pre.length + 1 + suf.length) := by
  have hdet : IsUnit (stepList mid).det := by
    rw [det_stepList]
    exact (isUnit_one.neg).pow _
  rcases stepMat_block_collapse qL qR (stepList mid) h11 hdet with ⟨u₁, u₂, qNew, hcol⟩
  rcases stepList_mul_diagonal pre u₁ u₂ with ⟨v₁, v₂, pre', hplen, hcomm⟩
  have hmat : stepList (pre ++ (qL :: (mid ++ (qR :: suf)))) =
      Matrix.diagonal ![(v₁ : R), (v₂ : R)] * stepList (pre' ++ (qNew :: suf)) := by
    simp only [stepList_append, stepList_cons]
    calc stepList pre * (stepMat qL * (stepList mid * (stepMat qR * stepList suf)))
        = stepList pre * ((stepMat qL * (stepList mid * stepMat qR)) * stepList suf) := by
          simp only [mul_assoc]
      _ = (stepList pre * Matrix.diagonal ![(u₁ : R), (u₂ : R)]) *
            (stepMat qNew * stepList suf) := by
          rw [hcol]; simp only [mul_assoc]
      _ = Matrix.diagonal ![(v₁ : R), (v₂ : R)] *
            (stepList pre' * (stepMat qNew * stepList suf)) := by
          rw [hcomm, mul_assoc]
  rw [hmat, ← Matrix.mulVec_mulVec] at hend
  simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hend
  have hzero : ((stepList (pre' ++ (qNew :: suf))).mulVec ![a, b]) 1 = 0 := by
    have := congr_arg ((↑v₂⁻¹ : R) * ·) hend
    simpa [← mul_assoc] using this
  have htb := termBy_of_stepList a b (pre' ++ (qNew :: suf)) hzero
  have hlen : (pre' ++ (qNew :: suf)).length = pre.length + 1 + suf.length := by
    simp [hplen]; omega
  rwa [hlen] at htb

/-! ### Part 2: Polynomial continuants in `ℚ[X]` have exact chain length `n` -/

noncomputable def contQ : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 1
  | k + 2 => X * contQ (k + 1) + contQ k

lemma contQ_ne_zero : ∀ k : ℕ, contQ (k + 1) ≠ 0 ∧ (contQ (k + 1)).natDegree = k
  | 0 => ⟨one_ne_zero, natDegree_one⟩
  | 1 => by
    have h : contQ 2 = X := by simp [contQ]
    rw [h]
    exact ⟨X_ne_zero, natDegree_X⟩
  | k + 2 => by
    rcases contQ_ne_zero (k + 1) with ⟨h1, hd1⟩
    rcases contQ_ne_zero k with ⟨h0, hd0⟩
    have hdeg1 : (X * contQ (k + 2)).natDegree = k + 2 := by
      rw [natDegree_mul X_ne_zero h1, natDegree_X, hd1, add_comm]
    have hlt : (contQ (k + 1)).natDegree < (X * contQ (k + 2)).natDegree := by omega
    have hd : (contQ (k + 3)).natDegree = k + 2 := by
      change (X * contQ (k + 2) + contQ (k + 1)).natDegree = k + 2
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdeg1]
    exact ⟨fun hz => by simp [hz] at hd, hd⟩

lemma isCoprime_contQ : ∀ k : ℕ, IsCoprime (contQ (k + 1)) (contQ k)
  | 0 => isCoprime_one_left
  | k + 1 => by
    rcases isCoprime_contQ k with ⟨u, v, huv⟩
    refine ⟨v, u - v * X, ?_⟩
    change v * (X * contQ (k + 1) + contQ k) + (u - v * X) * contQ (k + 1) = 1
    linear_combination huv

def invStep {R : Type} [CommRing R] (p : R) : Matrix (Fin 2) (Fin 2) R :=
  !![p, 1; 1, 0]

def invList {R : Type} [CommRing R] (ps : List R) : Matrix (Fin 2) (Fin 2) R :=
  (ps.map invStep).prod

lemma invStep_mul_stepMat {R : Type} [CommRing R] (q : R) :
    invStep (-q) * stepMat q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [invStep, stepMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma invList_of_stepList {R : Type} [CommRing R] :
    ∀ (qs : List R) (a b u v : R),
      (stepList qs).mulVec ![a, b] = ![u, v] →
      (invList (qs.reverse.map Neg.neg)).mulVec ![u, v] = ![a, b]
  | [], a, b, u, v, h => by simpa [stepList_nil, invList] using h.symm
  | q :: qs, a, b, u, v, h => by
    rw [stepList_cons, ← Matrix.mulVec_mulVec] at h
    let w := (invStep (-q)).mulVec ![u, v]
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    have h1 : (stepList qs).mulVec ![a, b] = ![w 0, w 1] := by
      rw [← hw]
      change (stepList qs).mulVec ![a, b] = (invStep (-q)).mulVec ![u, v]
      rw [← h, Matrix.mulVec_mulVec, invStep_mul_stepMat, Matrix.one_mulVec]
    have h2 := invList_of_stepList qs a b (w 0) (w 1) h1
    rw [← hw] at h2
    simpa [w, invList, List.prod_append, ← Matrix.mulVec_mulVec] using h2

lemma invStep_zero_collapse {R : Type} [CommRing R] (g h : R) :
    invStep g * (invStep 0 * invStep h) = invStep (g + h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [invStep, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma invStep_zero_end {R : Type} [CommRing R] (g w : R) :
    (invStep g * invStep 0).mulVec ![w, 0] = ![w, 0] := by
  ext i
  fin_cases i <;> simp [invStep, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma invStep_unit_collapse {R : Type} [CommRing R] (g h : R) (c : Rˣ) :
    invStep g * (invStep (c : R) * invStep h) =
      invStep (g + (↑c⁻¹ : R)) *
        (Matrix.diagonal ![(c : R), -(↑c⁻¹ : R)] * invStep (h + (↑c⁻¹ : R))) := by
  have hc : (c : R) * (↑c⁻¹ : R) = 1 := c.mul_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [invStep, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -(g + h + (↑c⁻¹ : R)) * hc
  · linear_combination -hc
  · linear_combination -hc

lemma invStep_unit_end {R : Type} [CommRing R] (g w : R) (c : Rˣ) :
    (invStep g * invStep (c : R)).mulVec ![w, 0] =
      (invStep (g + (↑c⁻¹ : R))).mulVec ![(c : R) * w, 0] := by
  ext i
  fin_cases i <;>
    simp [invStep, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination -w * c.mul_inv

lemma diagonal_mul_invStep {R : Type} [CommRing R] (d₁ d₂ : Rˣ) (p : R) :
    Matrix.diagonal ![(d₁ : R), (d₂ : R)] * invStep p =
      invStep ((d₁ : R) * (↑d₂⁻¹ : R) * p) * Matrix.diagonal ![(d₂ : R), (d₁ : R)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [invStep, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -(d₁ : R) * p * d₂.mul_inv

lemma diagonal_mul_invList {R : Type} [CommRing R] :
    ∀ (ps : List R) (d₁ d₂ : Rˣ), ∃ (ps' : List R) (e₁ e₂ : Rˣ),
      ps'.length = ps.length ∧
      Matrix.diagonal ![(d₁ : R), (d₂ : R)] * invList ps =
        invList ps' * Matrix.diagonal ![(e₁ : R), (e₂ : R)]
  | [], d₁, d₂ => ⟨[], d₁, d₂, rfl, by simp [invList]⟩
  | p :: ps, d₁, d₂ => by
    rcases diagonal_mul_invList ps d₂ d₁ with ⟨ps', e₁, e₂, hlen, heq⟩
    refine ⟨((d₁ : R) * (↑d₂⁻¹ : R) * p) :: ps', e₁, e₂, by simp [hlen], ?_⟩
    have hcons : ∀ (x : R) (xs : List R), invList (x :: xs) = invStep x * invList xs :=
      fun _ _ => by simp [invList]
    rw [hcons, hcons, ← mul_assoc, diagonal_mul_invStep, mul_assoc, heq, ← mul_assoc]

lemma invList_reduce_tail (ps : List ℚ[X]) (u : ℚˣ)
    (hex : ∃ p ∈ ps.tail, p.natDegree = 0) :
    ∃ (ps' : List ℚ[X]) (u' : ℚˣ), ps'.length < ps.length ∧
      (invList ps').mulVec ![C (u' : ℚ), 0] = (invList ps).mulVec ![C (u : ℚ), 0] := by
  rcases ps with _ | ⟨p₀, tl⟩
  · simp at hex
  rcases hex with ⟨p, hpmem, hdeg⟩
  rcases List.append_of_mem hpmem with ⟨l₁, l₂, rfl⟩
  clear hpmem
  have hsplit : ∃ pre : List ℚ[X], ∃ g : ℚ[X], p₀ :: (l₁ ++ p :: l₂) = pre ++ (g :: p :: l₂) := by
    induction l₁ generalizing p₀ with
    | nil => exact ⟨[], p₀, rfl⟩
    | cons x xs ih =>
      rcases ih x with ⟨pre, g, h⟩
      exact ⟨p₀ :: pre, g, by simp [h]⟩
  rcases hsplit with ⟨pre, g, hform⟩
  rw [hform]
  have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hinv_app : ∀ xs ys : List ℚ[X], invList (xs ++ ys) = invList xs * invList ys :=
    fun xs ys => by simp [invList, List.prod_append]
  have hinv_cons : ∀ (x : ℚ[X]) (xs : List ℚ[X]), invList (x :: xs) = invStep x * invList xs :=
    fun x xs => by simp [invList]
  by_cases hp0 : p.coeff 0 = 0
  · have hpz : p = 0 := by rw [hpC, hp0, map_zero]
    rw [hpz]
    rcases l₂ with _ | ⟨h, rest⟩
    · refine ⟨pre, u, by simp, ?_⟩
      have htail : invList [g, (0 : ℚ[X])] = invStep g * invStep 0 := by simp [invList]
      rw [hinv_app, htail, ← Matrix.mulVec_mulVec, invStep_zero_end]
    · refine ⟨pre ++ ((g + h) :: rest), u, by simp, ?_⟩
      simp only [hinv_app, hinv_cons]
      rw [← mul_assoc (invStep 0), ← mul_assoc (invStep g), invStep_zero_collapse]
  · let cu : ℚˣ := Units.mk0 (p.coeff 0) hp0
    let cuP : ℚ[X]ˣ := Units.map C.toMonoidHom cu
    have hpcu : p = (cuP : ℚ[X]) := hpC
    rw [hpcu]
    rcases l₂ with _ | ⟨h, rest⟩
    · refine ⟨pre ++ [g + (↑cuP⁻¹ : ℚ[X])], cu * u, by simp, ?_⟩
      have ht1 : invList [g, (cuP : ℚ[X])] = invStep g * invStep (cuP : ℚ[X]) := by simp [invList]
      have ht2 : invList [g + (↑cuP⁻¹ : ℚ[X])] = invStep (g + (↑cuP⁻¹ : ℚ[X])) := by simp [invList]
      rw [hinv_app, hinv_app, ht1, ht2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        invStep_unit_end]
      simp [cuP, Units.val_mul]
    · rcases diagonal_mul_invList ((h + (↑cuP⁻¹ : ℚ[X])) :: rest) cuP (-cuP⁻¹) with
        ⟨rest', e₁, e₂, hrlen, hcomm⟩
      have he₁ : ∃ q₁ : ℚˣ, (e₁ : ℚ[X]) = C (q₁ : ℚ) := by
        rcases Polynomial.isUnit_iff.mp e₁.isUnit with ⟨r, hr, hreq⟩
        exact ⟨hr.unit, hreq.symm⟩
      rcases he₁ with ⟨q₁, hq₁⟩
      refine ⟨pre ++ ((g + (↑cuP⁻¹ : ℚ[X])) :: rest'), q₁ * u, by simp [hrlen], ?_⟩
      have hmat : invList (pre ++ (g :: (cuP : ℚ[X]) :: h :: rest)) =
          invList (pre ++ ((g + (↑cuP⁻¹ : ℚ[X])) :: rest')) *
            Matrix.diagonal ![(e₁ : ℚ[X]), (e₂ : ℚ[X])] := by
        simp only [hinv_app, hinv_cons]
        rw [← mul_assoc (invStep (cuP : ℚ[X])), ← mul_assoc (invStep g), invStep_unit_collapse]
        rw [hinv_cons] at hcomm
        have hcomm' : Matrix.diagonal ![(cuP : ℚ[X]), -(↑cuP⁻¹ : ℚ[X])] *
            (invStep (h + (↑cuP⁻¹ : ℚ[X])) * invList rest) =
            invList rest' * Matrix.diagonal ![(e₁ : ℚ[X]), (e₂ : ℚ[X])] := hcomm
        calc invList pre * (invStep (g + (↑cuP⁻¹ : ℚ[X])) *
                (Matrix.diagonal ![(cuP : ℚ[X]), -(↑cuP⁻¹ : ℚ[X])] *
                  invStep (h + (↑cuP⁻¹ : ℚ[X]))) * invList rest)
            = invList pre * (invStep (g + (↑cuP⁻¹ : ℚ[X])) *
                (Matrix.diagonal ![(cuP : ℚ[X]), -(↑cuP⁻¹ : ℚ[X])] *
                  (invStep (h + (↑cuP⁻¹ : ℚ[X])) * invList rest))) := by simp only [mul_assoc]
          _ = (invList pre * (invStep (g + (↑cuP⁻¹ : ℚ[X])) * invList rest')) *
                Matrix.diagonal ![(e₁ : ℚ[X]), (e₂ : ℚ[X])] := by
              rw [hcomm']; simp only [mul_assoc]
      have hdiag : (Matrix.diagonal ![(e₁ : ℚ[X]), (e₂ : ℚ[X])]).mulVec ![C (u : ℚ), 0] =
          ![C ((q₁ * u : ℚˣ) : ℚ), 0] := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hq₁]
      rw [hmat, ← Matrix.mulVec_mulVec, hdiag]

private lemma invStep_mulVec (p a b : ℚ[X]) :
    (invStep p).mulVec ![a, b] = ![p * a + b, a] := by
  funext i
  fin_cases i
  · simp [invStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [invStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma invList_degree_strict :
    ∀ (rs : List ℚ[X]) (u : ℚˣ), rs ≠ [] → (∀ p ∈ rs, 1 ≤ p.natDegree) →
      let v := (invList rs).mulVec ![C (u : ℚ), 0]
      v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ (v 1).degree < (v 0).degree := by
  intro rs
  induction rs with
  | nil => intro _ hne _; exact (hne rfl).elim
  | cons p tl ih =>
    intro u _ hpos
    have hp1 : 1 ≤ p.natDegree := hpos p (List.mem_cons_self ..)
    have hp0 : p ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hp1; omega
    cases tl with
    | nil =>
      have hu0 : (C (u : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr u.ne_zero
      have hmul : (invList [p]).mulVec ![C (u : ℚ), 0] = ![p * C (u : ℚ), C (u : ℚ)] := by
        have h1 : invList [p] = invStep p := Matrix.mul_one (invStep p)
        rw [h1, invStep_mulVec, add_zero]
      dsimp only
      rw [hmul]
      have hnd : (C (u : ℚ) : ℚ[X]).natDegree < (p * C (u : ℚ)).natDegree := by
        rw [natDegree_mul hp0 hu0, natDegree_C]; omega
      exact ⟨mul_ne_zero hp0 hu0, hu0, degree_lt_degree hnd⟩
    | cons q rest =>
      have hih := ih u (List.cons_ne_nil q rest)
        (fun r hr => hpos r (List.mem_cons_of_mem p hr))
      dsimp only at hih ⊢
      set w := (invList (q :: rest)).mulVec ![C (u : ℚ), 0]
      rcases hih with ⟨hw0, _, hwlt⟩
      have hstep : (invList (p :: q :: rest)).mulVec ![C (u : ℚ), 0] =
          ![p * w 0 + w 1, w 0] := by
        change (invStep p * invList (q :: rest)).mulVec ![C (u : ℚ), 0] = _
        rw [← Matrix.mulVec_mulVec]
        change (invStep p).mulVec w = _
        have hw_eq : w = ![w 0, w 1] := List.ofFn_inj.mp rfl
        conv_lhs => rw [hw_eq]
        exact invStep_mulVec p (w 0) (w 1)
      rw [hstep]
      have hlt2 : (w 0).degree < (p * w 0).degree :=
        degree_lt_degree (by rw [natDegree_mul hp0 hw0]; omega)
      have hdegadd : (p * w 0 + w 1).degree = (p * w 0).degree :=
        degree_add_eq_left_of_degree_lt (lt_trans hwlt hlt2)
      have hsum0 : p * w 0 + w 1 ≠ 0 := fun hz => by
        rw [hz, degree_zero] at hdegadd
        exact degree_ne_bot.mpr (mul_ne_zero hp0 hw0) hdegadd.symm
      exact ⟨hsum0, hw0, hlt2.trans_eq hdegadd.symm⟩

lemma contQ_invList_length_ge :
    ∀ (L : ℕ) (ps : List ℚ[X]) (u c₁ c₂ : ℚˣ) (n : ℕ),
      ps.length = L → 1 ≤ n →
      (invList ps).mulVec ![C (u : ℚ), 0] = ![C (c₁ : ℚ) * contQ (n + 1), C (c₂ : ℚ) * contQ n] →
      n ≤ L := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro ps u c₁ c₂ n hlen hn hvec
    by_cases hred : ∃ p ∈ ps.tail, p.natDegree = 0
    · rcases invList_reduce_tail ps u hred with ⟨ps', u', hlt, heq⟩
      have hle := ih ps'.length (hlen ▸ hlt) ps' u' c₁ c₂ n rfl hn (heq.trans hvec)
      omega
    · rcases ps with _ | ⟨p₀, rs⟩
      · have h1 := congr_fun hvec 1
        simp only [invList, List.map_nil, List.prod_nil, Matrix.one_mulVec, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h1
        rcases n with _ | n'
        · omega
        exact (mul_ne_zero (C_ne_zero.mpr c₂.ne_zero) (contQ_ne_zero n').1 h1.symm).elim
      · rcases n with _ | n'
        · omega
        rcases n' with _ | n''
        · simp [← hlen]
        have hrs_ne : rs ≠ [] := by
          rintro rfl
          have h1 : C (u : ℚ) = C (c₂ : ℚ) * contQ (n'' + 2) := by
            simpa [invList, invStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
              congr_fun hvec 1
          have hd := congr_arg natDegree h1
          rw [natDegree_C, natDegree_mul (C_ne_zero.mpr c₂.ne_zero) (contQ_ne_zero (n'' + 1)).1,
            natDegree_C, zero_add, (contQ_ne_zero (n'' + 1)).2] at hd
          omega
        have hrs_pos : ∀ p ∈ rs, 1 ≤ p.natDegree := by
          intro p hp
          have hne0 : p.natDegree ≠ 0 := fun h0 => hred ⟨p, hp, h0⟩
          omega
        rcases invList_degree_strict rs u hrs_ne hrs_pos with ⟨hw0, _, hwlt⟩
        set w := (invList rs).mulVec ![C (u : ℚ), 0]
        have hstep : ![p₀ * w 0 + w 1, w 0] =
            ![C (c₁ : ℚ) * contQ (n'' + 3), C (c₂ : ℚ) * contQ (n'' + 2)] := by
          rw [← hvec]
          change _ = (invStep p₀ * invList rs).mulVec ![C (u : ℚ), 0]
          rw [← Matrix.mulVec_mulVec]
          ext i
          fin_cases i <;> simp [invStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two, w]
        have he0 : p₀ * w 0 + w 1 = C (c₁ : ℚ) * contQ (n'' + 3) := congr_fun hstep 0
        have he1 : w 0 = C (c₂ : ℚ) * contQ (n'' + 2) := congr_fun hstep 1
        have hdeg_lhs : (C (c₁ : ℚ) * contQ (n'' + 3)).degree = ((n'' + 2 : ℕ) : WithBot ℕ) := by
          have hc10 : (C (c₁ : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr c₁.ne_zero
          rw [degree_eq_natDegree (mul_ne_zero hc10 (contQ_ne_zero (n'' + 2)).1),
            natDegree_mul hc10 (contQ_ne_zero (n'' + 2)).1, natDegree_C, zero_add,
            (contQ_ne_zero (n'' + 2)).2]
        have hdeg_w0 : (w 0).degree = ((n'' + 1 : ℕ) : WithBot ℕ) := by
          have hc20 : (C (c₂ : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr c₂.ne_zero
          rw [he1, degree_eq_natDegree (mul_ne_zero hc20 (contQ_ne_zero (n'' + 1)).1),
            natDegree_mul hc20 (contQ_ne_zero (n'' + 1)).1, natDegree_C, zero_add,
            (contQ_ne_zero (n'' + 1)).2]
        have hp₀_pos : 1 ≤ p₀.natDegree := by
          by_contra hle
          have hp0d : p₀.natDegree = 0 := by omega
          rw [eq_C_of_natDegree_eq_zero hp0d] at he0
          by_cases hc0 : p₀.coeff 0 = 0
          · rw [hc0, map_zero, zero_mul, zero_add] at he0
            rw [he0, hdeg_lhs, hdeg_w0] at hwlt
            exact not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.le_succ (n'' + 1))) hwlt
          · have hcd : (C (p₀.coeff 0) * w 0).degree = (w 0).degree := by
              rw [degree_mul, degree_C hc0, zero_add]
            have hda : (C (p₀.coeff 0) * w 0 + w 1).degree = (w 0).degree := by
              rw [degree_add_eq_left_of_degree_lt (hcd.symm ▸ hwlt), hcd]
            rw [he0, hdeg_lhs, hdeg_w0] at hda
            exact (by omega : n'' + 2 ≠ n'' + 1) (WithBot.coe_inj.mp hda)
        have hrec : C (c₁ : ℚ) * contQ (n'' + 3) =
            (C ((c₁ : ℚ) * (↑c₂⁻¹ : ℚ)) * X) * w 0 + C (c₁ : ℚ) * contQ (n'' + 1) := by
          rw [he1]
          change C (c₁ : ℚ) * (X * contQ (n'' + 2) + contQ (n'' + 1)) = _
          have hmul : C ((c₁ : ℚ) * (↑c₂⁻¹ : ℚ)) * C (c₂ : ℚ) = C (c₁ : ℚ) := by
            rw [← map_mul, mul_assoc, c₂.inv_mul, mul_one]
          calc C (c₁ : ℚ) * (X * contQ (n'' + 2) + contQ (n'' + 1))
              = (C ((c₁ : ℚ) * (↑c₂⁻¹ : ℚ)) * C (c₂ : ℚ)) * X * contQ (n'' + 2) +
                  C (c₁ : ℚ) * contQ (n'' + 1) := by rw [hmul]; ring
            _ = (C ((c₁ : ℚ) * (↑c₂⁻¹ : ℚ)) * X) * (C (c₂ : ℚ) * contQ (n'' + 2)) +
                  C (c₁ : ℚ) * contQ (n'' + 1) := by ring
        have hdiff : (p₀ - C ((c₁ : ℚ) * (↑c₂⁻¹ : ℚ)) * X) * w 0 =
            C (c₁ : ℚ) * contQ (n'' + 1) - w 1 := by
          have h0 : p₀ * w 0 + w 1 =
              (C ((c₁ : ℚ) * (↑c₂⁻¹ : ℚ)) * X) * w 0 + C (c₁ : ℚ) * contQ (n'' + 1) :=
            he0.trans hrec
          linear_combination h0
        have hdeg_r : (C (c₁ : ℚ) * contQ (n'' + 1)).degree < (w 0).degree := by
          have hc10 : (C (c₁ : ℚ) : ℚ[X]) ≠ 0 := C_ne_zero.mpr c₁.ne_zero
          rw [hdeg_w0, degree_eq_natDegree (mul_ne_zero hc10 (contQ_ne_zero n'').1),
            natDegree_mul hc10 (contQ_ne_zero n'').1, natDegree_C, zero_add,
            (contQ_ne_zero n'').2]
          exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n'')
        have hq_zero : p₀ - C ((c₁ : ℚ) * (↑c₂⁻¹ : ℚ)) * X = 0 := by
          by_contra hne
          have hge : (w 0).degree ≤ ((p₀ - C ((c₁ : ℚ) * (↑c₂⁻¹ : ℚ)) * X) * w 0).degree := by
            rw [degree_mul]
            have h0le : (0 : WithBot ℕ) ≤ (p₀ - C ((c₁ : ℚ) * (↑c₂⁻¹ : ℚ)) * X).degree :=
              Polynomial.zero_le_degree_iff.mpr hne
            exact le_add_of_nonneg_left h0le
          have hlt_rhs : (C (c₁ : ℚ) * contQ (n'' + 1) - w 1).degree < (w 0).degree :=
            lt_of_le_of_lt (degree_sub_le _ _) (max_lt hdeg_r hwlt)
          rw [hdiff] at hge
          exact (not_lt_of_ge hge) hlt_rhs
        have hw1_eq : w 1 = C (c₁ : ℚ) * contQ (n'' + 1) := by
          rw [hq_zero, zero_mul] at hdiff
          exact (sub_eq_zero.mp hdiff.symm).symm
        have hw_vec : w = ![C (c₂ : ℚ) * contQ (n'' + 2), C (c₁ : ℚ) * contQ (n'' + 1)] := by
          refine funext fun i => ?_
          rcases i with ⟨v, hv⟩
          match v, hv with
          | 0, _ => exact he1
          | 1, _ => exact hw1_eq
        have hsub := ih rs.length (by simp [← hlen]) rs u c₂ c₁ (n'' + 1) rfl (by omega) hw_vec
        simp only [List.length_cons] at hlen
        omega

lemma not_termBy_contQ_lt {n m : ℕ} (hm : m < n) : ¬ TermBy (contQ (n + 1)) (contQ n) m := by
  rintro ⟨s, hs⟩
  have hu : IsUnit (rem (contQ (n + 1)) (contQ n) s m) :=
    isUnit_rem_of_zero (isCoprime_contQ n) hs
  rcases Polynomial.isUnit_iff.mp hu with ⟨r, hr, hreq⟩
  have hstep : (stepList (chainQuotes s m)).mulVec ![contQ (n + 1), contQ n] = ![C r, 0] := by
    rw [stepList_chainQuotes_mulVec, hs, hreq]
  have hinv := invList_of_stepList (chainQuotes s m) (contQ (n + 1)) (contQ n) (C r) 0 hstep
  have hinv' : (invList ((chainQuotes s m).reverse.map Neg.neg)).mulVec ![C (hr.unit : ℚ), 0] =
      ![C ((1 : ℚˣ) : ℚ) * contQ (n + 1), C ((1 : ℚˣ) : ℚ) * contQ n] := by
    simpa using hinv
  have hlen : ((chainQuotes s m).reverse.map Neg.neg).length = m := by
    simp [length_chainQuotes]
  have hge := contQ_invList_length_ge m _ hr.unit 1 1 n hlen (by omega) hinv'
  omega

/-! ### Part 3: Rational-unit domains, iterated polynomial rings, and prime linear continuants -/

def HasRatUnits (R : Type) [CommRing R] [Algebra ℚ R] : Prop :=
  ∀ u : R, IsUnit u ↔ ∃ c : ℚ, c ≠ 0 ∧ u = algebraMap ℚ R c

lemma hasRatUnits_ratPoly : HasRatUnits ℚ[X] := by
  intro u
  constructor
  · intro hu
    rcases Polynomial.isUnit_iff.mp hu with ⟨c, hc, hceq⟩
    exact ⟨c, isUnit_iff_ne_zero.mp hc, hceq.symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℚ ℚ[X])

lemma hasRatUnits_poly {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
    (hR : HasRatUnits R) : HasRatUnits R[X] := by
  intro u
  constructor
  · intro hu
    rcases Polynomial.isUnit_iff.mp hu with ⟨r, hr, hreq⟩
    rcases (hR r).mp hr with ⟨c, hc, rfl⟩
    exact ⟨c, hc, hreq.symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℚ R[X])

lemma not_isUnit_one_sub {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
    (hR : HasRatUnits R) {b : R} (hb0 : b ≠ 0) (hbu : ¬ IsUnit b) : ¬ IsUnit (1 - b) := by
  intro h
  rcases (hR (1 - b)).mp h with ⟨c, _, hc⟩
  have hb : b = algebraMap ℚ R (1 - c) := by
    rw [map_sub, map_one]
    linear_combination -hc
  by_cases h1 : 1 - c = 0
  · rw [h1, map_zero] at hb
    exact hb0 hb
  · exact hbu ((hR b).mpr ⟨1 - c, h1, hb⟩)

noncomputable def iterPolyPair (R : Type) [CommRing R] : ℕ → Σ A : Type, CommRing A
  | 0 => ⟨R, inferInstance⟩
  | j + 1 =>
    ⟨@Polynomial (iterPolyPair R j).1 (iterPolyPair R j).2.toSemiring,
      @Polynomial.commRing (iterPolyPair R j).1 (iterPolyPair R j).2⟩

def IterPoly (R : Type) [CommRing R] (j : ℕ) : Type :=
  (iterPolyPair R j).1

noncomputable instance instCommRingIterPoly (R : Type) [CommRing R] (j : ℕ) :
    CommRing (IterPoly R j) :=
  (iterPolyPair R j).2

instance instIsDomainIterPoly (R : Type) [CommRing R] [IsDomain R] (j : ℕ) :
    IsDomain (IterPoly R j) :=
  match j with
  | 0 => inferInstanceAs (IsDomain R)
  | k + 1 =>
    have : IsDomain (IterPoly R k) := instIsDomainIterPoly R k
    inferInstanceAs (IsDomain (Polynomial (IterPoly R k)))

noncomputable instance instAlgebraRatIterPoly (R : Type) [CommRing R] [Algebra ℚ R] (j : ℕ) :
    Algebra ℚ (IterPoly R j) :=
  match j with
  | 0 => inferInstanceAs (Algebra ℚ R)
  | k + 1 =>
    have : Algebra ℚ (IterPoly R k) := instAlgebraRatIterPoly R k
    inferInstanceAs (Algebra ℚ (Polynomial (IterPoly R k)))

lemma countable_poly (A : Type) [CommRing A] [Countable A] : Countable A[X] := by
  let enc : A[X] → Σ d : ℕ, Fin d → A := fun p => ⟨p.natDegree + 1, fun i => p.coeff i.val⟩
  have hval : ∀ (n₁ n₂ : ℕ) (f₁ : Fin n₁ → A) (f₂ : Fin n₂ → A),
      (⟨n₁, f₁⟩ : Σ d : ℕ, Fin d → A) = ⟨n₂, f₂⟩ →
      ∀ (k : ℕ) (h1 : k < n₁) (h2 : k < n₂), f₁ ⟨k, h1⟩ = f₂ ⟨k, h2⟩ := by
    rintro n _ f₁ _ h k h1 _
    cases h
    rfl
  refine Function.Injective.countable (f := enc) fun p q hpq => ?_
  have hd : p.natDegree = q.natDegree := Nat.succ.inj (congr_arg Sigma.fst hpq)
  ext i
  by_cases hi : i < p.natDegree + 1
  · exact hval _ _ _ _ hpq i hi (hd ▸ hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

instance instCountableIterPoly (R : Type) [CommRing R] [Countable R] (j : ℕ) :
    Countable (IterPoly R j) :=
  match j with
  | 0 => inferInstanceAs (Countable R)
  | k + 1 =>
    have : Countable (IterPoly R k) := instCountableIterPoly R k
    countable_poly (IterPoly R k)

noncomputable def iterC {R : Type} [CommRing R] {j : ℕ} :
    IterPoly R j →+* IterPoly R (j + 1) :=
  @Polynomial.C (IterPoly R j) _

noncomputable def iterX {R : Type} [CommRing R] {j : ℕ} : IterPoly R (j + 1) :=
  @Polynomial.X (IterPoly R j) _

noncomputable def iterEval {R S : Type} [CommRing R] [CommRing S] {j : ℕ}
    (f : IterPoly R j →+* S) (x : S) : IterPoly R (j + 1) →+* S :=
  @Polynomial.eval₂RingHom (IterPoly R j) S _ _ f x

@[simp] lemma iterEval_C {R S : Type} [CommRing R] [CommRing S] {j : ℕ}
    (f : IterPoly R j →+* S) (x : S) (p : IterPoly R j) :
    iterEval f x (iterC p) = f p := by
  change @Polynomial.eval₂ (IterPoly R j) S _ _ f x (@Polynomial.C (IterPoly R j) _ p) = f p
  exact eval₂_C f x

@[simp] lemma iterEval_X {R S : Type} [CommRing R] [CommRing S] {j : ℕ}
    (f : IterPoly R j →+* S) (x : S) :
    iterEval f x (iterX (R := R) (j := j)) = x :=
  @eval₂_X (IterPoly R j) S _ _ f x

noncomputable def iterNatDeg {R : Type} [CommRing R] {j : ℕ} (p : IterPoly R (j + 1)) : ℕ :=
  @Polynomial.natDegree (IterPoly R j) _ p

lemma iterC_injective {R : Type} [CommRing R] {j : ℕ} :
    Function.Injective (iterC (R := R) (j := j)) :=
  @Polynomial.C_injective (IterPoly R j) _

noncomputable def embedIter (R : Type) [CommRing R] : ∀ j : ℕ, R →+* IterPoly R j
  | 0 => RingHom.id R
  | j + 1 => iterC.comp (embedIter R j)

lemma embedIter_injective (R : Type) [CommRing R] :
    ∀ j : ℕ, Function.Injective (embedIter R j)
  | 0 => Function.injective_id
  | j + 1 => iterC_injective.comp (embedIter_injective R j)

lemma embedIter_algebraMap (R : Type) [CommRing R] [Algebra ℚ R] :
    ∀ (j : ℕ) (c : ℚ), embedIter R j (algebraMap ℚ R c) = algebraMap ℚ (IterPoly R j) c
  | 0, _ => rfl
  | j + 1, c => by
    have hl : embedIter R (j + 1) (algebraMap ℚ R c) =
        iterC (embedIter R j (algebraMap ℚ R c)) := rfl
    have hr : algebraMap ℚ (IterPoly R (j + 1)) c =
        iterC (algebraMap ℚ (IterPoly R j) c) := rfl
    rw [hl, hr, embedIter_algebraMap R j c]

noncomputable def evalZeroIter (R : Type) [CommRing R] : ∀ j : ℕ, IterPoly R j →+* R
  | 0 => RingHom.id R
  | j + 1 => iterEval (evalZeroIter R j) 0

lemma evalZeroIter_embedIter (R : Type) [CommRing R] :
    ∀ (j : ℕ) (r : R), evalZeroIter R j (embedIter R j r) = r
  | 0, _ => rfl
  | j + 1, r => by
    have h : embedIter R (j + 1) r = iterC (embedIter R j r) := rfl
    rw [h]
    change iterEval (evalZeroIter R j) 0 (iterC (embedIter R j r)) = r
    rw [iterEval_C, evalZeroIter_embedIter R j r]

lemma hasRatUnits_iterPoly {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
    (hR : HasRatUnits R) : ∀ j : ℕ, HasRatUnits (IterPoly R j)
  | 0 => hR
  | j + 1 => hasRatUnits_poly (R := IterPoly R j) (hasRatUnits_iterPoly hR j)

lemma eq_C_of_mul_eq_C {A : Type} [CommRing A] [IsDomain A] {f g : A[X]} {r : A}
    (hr : r ≠ 0) (h : f * g = C r) : ∃ a : A, a ≠ 0 ∧ f = C a := by
  have hf : f ≠ 0 := fun hz => hr (C_injective (by rw [← h, hz, zero_mul, map_zero]))
  have hg : g ≠ 0 := fun hz => hr (C_injective (by rw [← h, hz, mul_zero, map_zero]))
  have hd := congr_arg natDegree h
  rw [natDegree_mul hf hg, natDegree_C] at hd
  have hfd : f.natDegree = 0 := by omega
  refine ⟨f.coeff 0, ?_, eq_C_of_natDegree_eq_zero hfd⟩
  intro h0
  exact hf ((eq_C_of_natDegree_eq_zero hfd).trans (by simp [h0]))

lemma natDegree_linear {A : Type} [CommRing A] [IsDomain A] {p : A} (q : A) (hp : p ≠ 0) :
    (C p * X + C q : A[X]).natDegree = 1 := by
  have hd : (C p * X : A[X]).natDegree = 1 := natDegree_C_mul_X p hp
  rw [natDegree_add_eq_left_of_natDegree_lt, hd]
  rw [natDegree_C, hd]
  exact Nat.zero_lt_one

lemma prime_linear_of_isCoprime {A : Type} [CommRing A] [IsDomain A] {p q : A}
    (hp : p ≠ 0) (hpq : IsCoprime p q) : Prime (C p * X + C q : A[X]) := by
  have hdeg : (C p * X + C q : A[X]).natDegree = 1 := natDegree_linear q hp
  have hne : (C p * X + C q : A[X]) ≠ 0 := fun hz => by simp [hz] at hdeg
  have hnu : ¬ IsUnit (C p * X + C q : A[X]) := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hne, hnu, ?_⟩
  intro f g hdvd
  let K := FractionRing A
  let ι : A →+* K := algebraMap A K
  have hι : Function.Injective ι := IsFractionRing.injective A K
  have hpK : ι p ≠ 0 := fun hz => hp (hι (hz.trans (map_zero ι).symm))
  have hlin_map : (C p * X + C q : A[X]).map ι = C (ι p) * X + C (ι q) := by simp
  have hdegK : (C (ι p) * X + C (ι q) : K[X]).degree = 1 := by
    have hnd : (C (ι p) * X + C (ι q) : K[X]).natDegree = 1 := natDegree_linear (ι q) hpK
    have hnz : (C (ι p) * X + C (ι q) : K[X]) ≠ 0 := fun hz => by simp [hz] at hnd
    rw [degree_eq_natDegree hnz, hnd]; rfl
  have hprimeK : Prime (C (ι p) * X + C (ι q) : K[X]) :=
    (irreducible_of_degree_eq_one hdegK).prime
  have hdvdK : (C (ι p) * X + C (ι q) : K[X]) ∣ f.map ι * g.map ι := by
    rw [← Polynomial.map_mul, ← hlin_map]
    exact Polynomial.map_dvd ι hdvd
  have descend : ∀ w : A[X], (C (ι p) * X + C (ι q) : K[X]) ∣ w.map ι →
      (C p * X + C q : A[X]) ∣ w := by
    intro w ⟨h, hh⟩
    have hcoeff : ∀ i : ℕ, ι p * h.coeff i + ι q * h.coeff (i + 1) = ι (w.coeff (i + 1)) := by
      intro i
      have hc := congr_arg (fun P : K[X] => P.coeff (i + 1)) hh
      simp only [coeff_map, add_mul, coeff_add, coeff_C_mul, mul_assoc, mul_comm X h,
        coeff_mul_X] at hc
      exact hc.symm
    have hcoeff0 : ι q * h.coeff 0 = ι (w.coeff 0) := by
      have hc := congr_arg (fun P : K[X] => P.coeff 0) hh
      simp only [coeff_map, add_mul, coeff_add, coeff_C_mul, mul_assoc, mul_comm X h,
        coeff_mul_X_zero, mul_zero, zero_add] at hc
      exact hc.symm
    have hqpow : ∀ i : ℕ, ∃ a : A, (ι q) ^ (i + 1) * h.coeff i = ι a := by
      intro i
      induction i with
      | zero => exact ⟨w.coeff 0, by simpa using hcoeff0⟩
      | succ i ihi =>
        rcases ihi with ⟨a, ha⟩
        refine ⟨q ^ (i + 1) * w.coeff (i + 1) - p * a, ?_⟩
        rw [map_sub, map_mul, map_mul, map_pow, ← ha]
        linear_combination (ι q) ^ (i + 1) * hcoeff i
    let D := h.natDegree
    have hppow : ∀ t : ℕ, t ≤ D → ∃ a : A, (ι p) ^ (t + 1) * h.coeff (D - t) = ι a := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨w.coeff (D + 1), ?_⟩
        have hc := hcoeff D
        rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self D), mul_zero, add_zero] at hc
        simpa using hc
      | succ t iht =>
        intro ht
        rcases iht (by omega) with ⟨a, ha⟩
        have hidx : D - (t + 1) + 1 = D - t := by omega
        have hc := hcoeff (D - (t + 1))
        rw [hidx] at hc
        refine ⟨p ^ (t + 1) * w.coeff (D - t) - q * a, ?_⟩
        rw [map_sub, map_mul, map_mul, map_pow, ← ha]
        linear_combination (ι p) ^ (t + 1) * hc
    have hmem : ∀ i : ℕ, ∃ a : A, h.coeff i = ι a := by
      intro i
      by_cases hi : i ≤ D
      · rcases hqpow i with ⟨a₁, ha₁⟩
        rcases hppow (D - i) (by omega) with ⟨a₂, ha₂⟩
        have hsub : D - (D - i) = i := by omega
        rw [hsub] at ha₂
        rcases (hpq.pow (m := D - i + 1) (n := i + 1)) with ⟨u, v, huv⟩
        refine ⟨u * a₂ + v * a₁, ?_⟩
        have huvK : ι u * (ι p) ^ (D - i + 1) + ι v * (ι q) ^ (i + 1) = 1 := by
          simpa using congr_arg ι huv
        rw [map_add, map_mul, map_mul, ← ha₂, ← ha₁]
        calc h.coeff i
            = (ι u * (ι p) ^ (D - i + 1) + ι v * (ι q) ^ (i + 1)) * h.coeff i := by
              rw [huvK, one_mul]
          _ = ι u * ((ι p) ^ (D - i + 1) * h.coeff i) +
                ι v * ((ι q) ^ (i + 1) * h.coeff i) := by ring
      · exact ⟨0, by rw [map_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)⟩
    choose c hc using hmem
    let h₀ : A[X] := ∑ i ∈ Finset.range (D + 1), monomial i (c i)
    have hh₀ : h₀.map ι = h := by
      ext i
      simp only [h₀, Polynomial.map_sum, map_monomial, finsetSum_coeff, coeff_monomial,
        Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with hi
      · exact (hc i).symm
      · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    refine ⟨h₀, Polynomial.map_injective ι hι ?_⟩
    rw [Polynomial.map_mul, hlin_map, hh₀, hh]
  exact (hprimeK.dvd_or_dvd hdvdK).imp (descend f) (descend g)

noncomputable def univR {R : Type} [CommRing R] (a b : R) : ∀ j : ℕ, IterPoly R j
  | 0 => b
  | 1 => iterC (j := 0) b * iterX + iterC (j := 0) a
  | j + 2 => iterC (univR a b (j + 1)) * iterX + iterC (iterC (univR a b j))

lemma univR_one {R : Type} [CommRing R] (a b : R) :
    univR a b 1 = iterC (j := 0) b * iterX + iterC (j := 0) a := rfl

lemma univR_succ_succ {R : Type} [CommRing R] (a b : R) (j : ℕ) :
    univR a b (j + 2) =
      iterC (univR a b (j + 1)) * iterX + iterC (iterC (univR a b j)) := rfl

lemma iterNatDeg_linear {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {p : IterPoly R j}
    (q : IterPoly R j) (hp : p ≠ 0) :
    iterNatDeg (iterC p * iterX + iterC q) = 1 :=
  @natDegree_linear (IterPoly R j) _ _ p q hp

lemma univR_ne_zero {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0) :
    ∀ j : ℕ, univR a b j ≠ 0
  | 0 => hb
  | 1 => by
    have hd : iterNatDeg (univR a b 1) = 1 := iterNatDeg_linear (j := 0) a hb
    intro hz
    rw [hz] at hd
    exact Nat.zero_ne_one hd
  | j + 2 => by
    have hd : iterNatDeg (univR a b (j + 2)) = 1 :=
      iterNatDeg_linear (j := j + 1) (iterC (univR a b j)) (univR_ne_zero hb (j + 1))
    intro hz
    rw [hz] at hd
    exact Nat.zero_ne_one hd

lemma univR_natDegree {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0) :
    ∀ j : ℕ, iterNatDeg (univR a b (j + 1)) = 1
  | 0 => iterNatDeg_linear (j := 0) a hb
  | j + 1 => iterNatDeg_linear (j := j + 1) (iterC (univR a b j)) (univR_ne_zero hb (j + 1))

lemma one_sub_univR_ne_zero {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (hb : b ≠ 0) (hbu : ¬ IsUnit b) : ∀ j : ℕ, 1 - univR a b j ≠ 0
  | 0 => fun h => hbu (by
      have hb1 : b = 1 := (sub_eq_zero.mp h).symm
      exact hb1 ▸ isUnit_one)
  | j + 1 => by
    intro h
    have heq : univR a b (j + 1) = 1 := (sub_eq_zero.mp h).symm
    have hd := univR_natDegree (a := a) hb j
    rw [heq] at hd
    have h10 : iterNatDeg (1 : IterPoly R (j + 1)) = 0 :=
      @Polynomial.natDegree_one (IterPoly R j) _
    omega

lemma univR_isCoprime {R : Type} [CommRing R] {a b : R} (hab : IsCoprime a b) :
    ∀ j : ℕ, IsCoprime (univR a b (j + 1)) (iterC (univR a b j))
  | 0 => by
    rcases hab with ⟨u, v, huv⟩
    refine ⟨iterC (j := 0) u, iterC (j := 0) v - iterC (j := 0) u * iterX, ?_⟩
    rw [univR_one]
    calc iterC (j := 0) u * (iterC (j := 0) b * iterX + iterC (j := 0) a) +
          (iterC (j := 0) v - iterC (j := 0) u * iterX) * iterC (j := 0) b
        = iterC (j := 0) u * iterC (j := 0) a + iterC (j := 0) v * iterC (j := 0) b := by ring
      _ = iterC (j := 0) (u * a + v * b) := by
          symm
          exact ((iterC (R := R) (j := 0)).map_add (u * a) (v * b)).trans
            (congr_arg₂ (· + ·) ((iterC (R := R) (j := 0)).map_mul u a)
              ((iterC (R := R) (j := 0)).map_mul v b))
      _ = 1 := by rw [huv]; exact (iterC (R := R) (j := 0)).map_one
  | j + 1 => by
    rcases univR_isCoprime hab j with ⟨u, v, huv⟩
    refine ⟨iterC v, iterC u - iterC v * iterX, ?_⟩
    rw [univR_succ_succ]
    calc iterC v * (iterC (univR a b (j + 1)) * iterX + iterC (iterC (univR a b j))) +
          (iterC u - iterC v * iterX) * iterC (univR a b (j + 1))
        = iterC u * iterC (univR a b (j + 1)) +
            iterC v * iterC (iterC (univR a b j)) := by ring
      _ = iterC (u * univR a b (j + 1) + v * iterC (univR a b j)) := by
          rw [map_add, map_mul, map_mul]
      _ = 1 := by rw [huv, map_one]

lemma univR_prime {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (hab : IsCoprime a b) (hb : b ≠ 0) :
    ∀ j : ℕ, Prime (univR a b (j + 1))
  | 0 => prime_linear_of_isCoprime (A := R) hb hab.symm
  | j + 1 =>
    prime_linear_of_isCoprime (A := IterPoly R (j + 1))
      (univR_ne_zero hb (j + 1)) (univR_isCoprime hab j)

lemma not_univR_dvd_C {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0)
    (j : ℕ) {c : IterPoly R j} (hc : c ≠ 0) :
    ¬ (univR a b (j + 1) ∣ iterC c) := by
  rintro ⟨q, hq⟩
  let αP : (IterPoly R j)[X] := univR a b (j + 1)
  let qP : (IterPoly R j)[X] := q
  have hqP : (C c : (IterPoly R j)[X]) = αP * qP := hq
  have hC0 : (C c : (IterPoly R j)[X]) ≠ 0 := C_ne_zero.mpr hc
  have hα0 : αP ≠ 0 := univR_ne_zero hb (j + 1)
  have hq0 : qP ≠ 0 := fun hz => hC0 (by rw [hqP, hz, mul_zero])
  have hd := congr_arg natDegree hqP
  have hαd : αP.natDegree = 1 := univR_natDegree hb j
  rw [natDegree_C, natDegree_mul hα0 hq0, hαd] at hd
  omega

lemma not_univR_dvd_one_sub_beta {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (hb : b ≠ 0) (hbu : ¬ IsUnit b) (j : ℕ) :
    ¬ (univR a b (j + 1) ∣ 1 - iterC (univR a b j)) := by
  have heq : (1 : IterPoly R (j + 1)) - iterC (univR a b j) = iterC (1 - univR a b j) := by
    rw [map_sub, map_one]
  rw [heq]
  exact not_univR_dvd_C hb j (one_sub_univR_ne_zero hb hbu j)

lemma not_univR_dvd_embed {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0)
    (j : ℕ) {r : R} (hr : r ≠ 0) :
    ¬ (univR a b (j + 1) ∣ embedIter R (j + 1) r) :=
  not_univR_dvd_C hb j fun hz => hr (embedIter_injective R j (hz.trans (map_zero _).symm))

/-! ### Part 4: The universal length-`(d + 3)` chain extension and non-shortening -/

section Ext

noncomputable def betaPoly {R : Type} [CommRing R] (a b : R) (d : ℕ) : IterPoly R (d + 1) :=
  iterC (univR a b d)

noncomputable def zFrac {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) :
    FractionRing (IterPoly R (d + 1)) :=
  algebraMap (IterPoly R (d + 1)) (FractionRing (IterPoly R (d + 1))) (1 - betaPoly a b d) *
    (algebraMap (IterPoly R (d + 1)) (FractionRing (IterPoly R (d + 1))) (univR a b (d + 1)))⁻¹

noncomputable def extSubalgebra {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) :
    Subalgebra (IterPoly R (d + 1)) (FractionRing (IterPoly R (d + 1))) :=
  Algebra.adjoin (IterPoly R (d + 1)) {zFrac a b d}

def ExtRing (R : Type) [CommRing R] [IsDomain R] (a b : R) (d : ℕ) : Type :=
  extSubalgebra a b d

noncomputable instance instCommRingExtRing (R : Type) [CommRing R] [IsDomain R] (a b : R)
    (d : ℕ) : CommRing (ExtRing R a b d) :=
  inferInstanceAs (CommRing (extSubalgebra a b d))

instance instIsDomainExtRing (R : Type) [CommRing R] [IsDomain R] (a b : R) (d : ℕ) :
    IsDomain (ExtRing R a b d) :=
  inferInstanceAs (IsDomain (extSubalgebra a b d))

noncomputable def iterToExt {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) :
    IterPoly R (d + 1) →+* ExtRing R a b d :=
  algebraMap (IterPoly R (d + 1)) (extSubalgebra a b d)

lemma iterToExt_injective {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) :
    Function.Injective (iterToExt a b d) := by
  intro x y h
  apply IsFractionRing.injective (IterPoly R (d + 1)) (FractionRing (IterPoly R (d + 1)))
  exact congr_arg Subtype.val h

noncomputable def baseToExt {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) :
    R →+* ExtRing R a b d :=
  (iterToExt a b d).comp (embedIter R (d + 1))

lemma baseToExt_injective {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) :
    Function.Injective (baseToExt a b d) :=
  (iterToExt_injective a b d).comp (embedIter_injective R (d + 1))

noncomputable instance instAlgebraRatExtRing (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R]
    (a b : R) (d : ℕ) : Algebra ℚ (ExtRing R a b d) :=
  RingHom.toAlgebra ((baseToExt a b d).comp (algebraMap ℚ R))

lemma algebraMap_extRing {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R] (a b : R) (d : ℕ)
    (c : ℚ) :
    algebraMap ℚ (ExtRing R a b d) c = baseToExt a b d (algebraMap ℚ R c) := rfl

noncomputable def zExt {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) :
    ExtRing R a b d :=
  ⟨zFrac a b d, Algebra.self_mem_adjoin_singleton _ _⟩

noncomputable def evalZ {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) :
    Polynomial (IterPoly R (d + 1)) →+* ExtRing R a b d :=
  Polynomial.eval₂RingHom (iterToExt a b d) (zExt a b d)

lemma evalZ_surjective {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) :
    Function.Surjective (evalZ a b d) := by
  rintro ⟨x, hx⟩
  have hgen : ∀ y (hy : y ∈ extSubalgebra a b d),
      ∃ P : Polynomial (IterPoly R (d + 1)), evalZ a b d P = ⟨y, hy⟩ := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain rfl : z = zFrac a b d := Set.mem_singleton_iff.mp hz
      exact ⟨X, eval₂_X (iterToExt a b d) (zExt a b d)⟩
    | algebraMap r =>
      exact ⟨C r, eval₂_C (iterToExt a b d) (zExt a b d)⟩
    | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨P₁, hP₁⟩
      rcases ih₂ with ⟨P₂, hP₂⟩
      exact ⟨P₁ + P₂, by rw [map_add, hP₁, hP₂]; rfl⟩
    | mul y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨P₁, hP₁⟩
      rcases ih₂ with ⟨P₂, hP₂⟩
      exact ⟨P₁ * P₂, by rw [map_mul, hP₁, hP₂]; rfl⟩
  exact hgen x hx

instance instCountableExtRing (R : Type) [CommRing R] [IsDomain R] [Countable R]
    (a b : R) (d : ℕ) : Countable (ExtRing R a b d) :=
  have : Countable (Polynomial (IterPoly R (d + 1))) := countable_poly (IterPoly R (d + 1))
  (evalZ_surjective a b d).countable

lemma alpha_mul_zExt {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0) (d : ℕ) :
    iterToExt a b d (univR a b (d + 1)) * zExt a b d = iterToExt a b d (1 - betaPoly a b d) := by
  apply Subtype.ext
  change algebraMap (IterPoly R (d + 1)) _ (univR a b (d + 1)) * zFrac a b d =
    algebraMap (IterPoly R (d + 1)) _ (1 - betaPoly a b d)
  have hne : algebraMap (IterPoly R (d + 1)) (FractionRing (IterPoly R (d + 1)))
      (univR a b (d + 1)) ≠ 0 := by
    intro hz
    exact univR_ne_zero hb (d + 1)
      (IsFractionRing.injective _ _ (hz.trans (map_zero _).symm))
  simp only [zFrac]
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ hne, mul_one]

noncomputable def liftIter (R : Type) [CommRing R] :
    ∀ {i j : ℕ}, i ≤ j → IterPoly R i →+* IterPoly R j
  | i, 0, h => by
    obtain rfl : i = 0 := by omega
    exact RingHom.id R
  | i, j + 1, h =>
    if hij : i = j + 1 then hij ▸ RingHom.id _
    else iterC.comp (liftIter R (by omega))

lemma liftIter_self (R : Type) [CommRing R] (j : ℕ) :
    liftIter R (le_refl j) = RingHom.id (IterPoly R j) := by
  cases j with
  | zero => rfl
  | succ j => simp [liftIter]

lemma liftIter_step (R : Type) [CommRing R] {i j : ℕ} (h : i ≤ j) :
    liftIter R (Nat.le_succ_of_le h) = iterC.comp (liftIter R h) := by
  have hne : i ≠ j + 1 := by omega
  simp [liftIter, hne]

lemma liftIter_zero (R : Type) [CommRing R] (j : ℕ) :
    liftIter R (Nat.zero_le j) = embedIter R j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [liftIter_step R (Nat.zero_le j), ih]; rfl

lemma liftIter_comp (R : Type) [CommRing R] {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r)
    (x : IterPoly R p) :
    liftIter R hqr (liftIter R hpq x) = liftIter R (le_trans hpq hqr) x := by
  induction r with
  | zero =>
    obtain rfl : q = 0 := by omega
    obtain rfl : p = 0 := by omega
    rfl
  | succ r ihr =>
    by_cases hq : q = r + 1
    · subst hq; rw [liftIter_self]; rfl
    · have hqr' : q ≤ r := by omega
      rw [liftIter_step R hqr', liftIter_step R (le_trans hpq hqr'),
        RingHom.comp_apply, RingHom.comp_apply, ihr hqr']

lemma liftIter_C (R : Type) [CommRing R] {j r : ℕ} (h : j + 1 ≤ r) (x : IterPoly R j) :
    liftIter R h (iterC x) = liftIter R (Nat.le_of_succ_le h) x := by
  have hc := liftIter_comp R (Nat.le_succ j) h x
  rw [liftIter_step R (le_refl j), liftIter_self] at hc
  exact hc

lemma termBy_extRing {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0) (d : ℕ) :
    TermBy (baseToExt a b d a) (baseToExt a b d b) (d + 3) := by
  let ι := iterToExt a b d
  let varAt : (j : ℕ) → (hj : j ≤ d) → IterPoly R (d + 1) := fun j hj =>
    liftIter R (Nat.succ_le_succ hj) (iterX (R := R) (j := j))
  let s : ℕ → ExtRing R a b d := fun i =>
    if h : 2 ≤ i ∧ i ≤ d + 2 then ι (varAt (i - 2) (by omega))
    else if i = d + 3 then zExt a b d
    else -ι (univR a b (d + 1))
  have hrem : ∀ j : ℕ, (hj : j ≤ d + 1) →
      rem (baseToExt a b d a) (baseToExt a b d b) s (j + 1) =
        ι (liftIter R hj (univR a b j)) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j with
      | 0 =>
        change baseToExt a b d b = ι (liftIter R hj (b : IterPoly R 0))
        rw [liftIter_zero]; rfl
      | 1 =>
        have hs2 : s 2 = ι (varAt 0 (by omega)) := dif_pos ⟨le_rfl, by omega⟩
        have h1 : liftIter R hj (univR a b 1) =
            embedIter R (d + 1) b * varAt 0 (by omega) + embedIter R (d + 1) a := by
          rw [univR_one, map_add, map_mul, liftIter_C R hj (b : IterPoly R 0),
            liftIter_C R hj (a : IterPoly R 0), liftIter_zero]
          rfl
        change ι (embedIter R (d + 1) b) * s 2 + ι (embedIter R (d + 1) a) =
          ι (liftIter R hj (univR a b 1))
        rw [h1, hs2, map_add, map_mul]
      | j' + 2 =>
        have hs : s (j' + 3) = ι (varAt (j' + 1) (by omega)) := dif_pos ⟨by omega, by omega⟩
        change rem _ _ s (j' + 2) * s (j' + 3) + rem _ _ s (j' + 1) = _
        rw [ih (j' + 1) (by omega) (by omega), ih j' (by omega) (by omega), hs]
        simp only [← map_mul, ← map_add, varAt, univR_succ_succ]
        congr 1
        rw [map_add, map_mul, liftIter_C R hj (univR a b (j' + 1)),
          liftIter_C R hj (iterC (univR a b j')),
          liftIter_C R (Nat.le_of_succ_le hj) (univR a b j')]
  have hd1 : rem (baseToExt a b d a) (baseToExt a b d b) s (d + 2) = ι (univR a b (d + 1)) := by
    rw [hrem (d + 1) le_rfl, liftIter_self]; rfl
  have hd0 : rem (baseToExt a b d a) (baseToExt a b d b) s (d + 1) = ι (betaPoly a b d) := by
    rw [hrem d (Nat.le_succ d), liftIter_step R (le_refl d), liftIter_self]; rfl
  have hsd3 : s (d + 3) = zExt a b d := by
    have hnot : ¬ (2 ≤ d + 3 ∧ d + 3 ≤ d + 2) := by omega
    simp only [s, dif_neg hnot, ↓reduceIte]
  have hd2 : rem (baseToExt a b d a) (baseToExt a b d b) s (d + 3) = 1 := by
    change rem _ _ s (d + 2) * s (d + 3) + rem _ _ s (d + 1) = 1
    rw [hd1, hsd3, hd0, alpha_mul_zExt hb d, map_sub, map_one, sub_add_cancel]
  have hsd4 : s (d + 4) = -ι (univR a b (d + 1)) := by
    have hnot1 : ¬ (2 ≤ d + 4 ∧ d + 4 ≤ d + 2) := by omega
    have hnot2 : d + 4 ≠ d + 3 := by omega
    simp only [s, dif_neg hnot1, if_neg hnot2]
  refine ⟨s, ?_⟩
  change rem _ _ s (d + 3) * s (d + 4) + rem _ _ s (d + 2) = 0
  rw [hd2, hsd4, hd1, one_mul, neg_add_cancel]

/-! #### Pole order at `α = univR a b (d + 1)` and specialization homomorphisms -/

noncomputable def clearPoly {R : Type} [CommRing R] (a b : R) (d E : ℕ)
    (P : Polynomial (IterPoly R (d + 1))) : IterPoly R (d + 1) :=
  ∑ i ∈ Finset.range (E + 1),
    P.coeff i * (1 - betaPoly a b d) ^ i * (univR a b (d + 1)) ^ (E - i)

lemma iterToExt_clearPoly {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0)
    (d E : ℕ) {P : Polynomial (IterPoly R (d + 1))} (hP : P.natDegree ≤ E) :
    iterToExt a b d (clearPoly a b d E P) =
      (iterToExt a b d (univR a b (d + 1))) ^ E * evalZ a b d P := by
  have hsum : evalZ a b d P =
      ∑ i ∈ Finset.range (E + 1), iterToExt a b d (P.coeff i) * (zExt a b d) ^ i := by
    have hPsum := Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hP)
    conv_lhs => rw [hPsum]
    simp [evalZ]
  rw [hsum, Finset.mul_sum, clearPoly, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (iterToExt a b d (univR a b (d + 1))) ^ i * (zExt a b d) ^ i =
      (iterToExt a b d (1 - betaPoly a b d)) ^ i := by
    rw [← mul_pow, alpha_mul_zExt hb d]
  have hsplit : E = (E - i) + i := (Nat.sub_add_cancel hle).symm
  simp only [map_mul, map_pow]
  conv_rhs => rw [hsplit, pow_add]
  calc iterToExt a b d (P.coeff i) * iterToExt a b d (1 - betaPoly a b d) ^ i *
          iterToExt a b d (univR a b (d + 1)) ^ (E - i)
      = iterToExt a b d (P.coeff i) *
          (iterToExt a b d (univR a b (d + 1)) ^ i * zExt a b d ^ i) *
          iterToExt a b d (univR a b (d + 1)) ^ (E - i) := by rw [hpow]
    _ = iterToExt a b d (univR a b (d + 1)) ^ (E - i) *
          iterToExt a b d (univR a b (d + 1)) ^ i *
          (iterToExt a b d (P.coeff i) * zExt a b d ^ i) := by ring

lemma exists_poly_rep {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ)
    (g : ExtRing R a b d) :
    ∃ n : ℕ, ∃ P : Polynomial (IterPoly R (d + 1)), P.natDegree ≤ n ∧ evalZ a b d P = g := by
  rcases evalZ_surjective a b d g with ⟨P, rfl⟩
  exact ⟨P.natDegree, P, le_rfl, rfl⟩

noncomputable def poleOrd {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ)
    (g : ExtRing R a b d) : ℕ :=
  letI := Classical.decPred fun n : ℕ =>
    ∃ P : Polynomial (IterPoly R (d + 1)), P.natDegree ≤ n ∧ evalZ a b d P = g
  Nat.find (exists_poly_rep a b d g)

lemma poleOrd_spec {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ)
    (g : ExtRing R a b d) :
    ∃ P : Polynomial (IterPoly R (d + 1)),
      P.natDegree ≤ poleOrd a b d g ∧ evalZ a b d P = g := by
  classical
  exact Nat.find_spec (exists_poly_rep a b d g)

lemma poleOrd_le {R : Type} [CommRing R] [IsDomain R] (a b : R) (d n : ℕ)
    {g : ExtRing R a b d} (P : Polynomial (IterPoly R (d + 1)))
    (hdeg : P.natDegree ≤ n) (heq : evalZ a b d P = g) :
    poleOrd a b d g ≤ n := by
  classical
  exact Nat.find_min' (exists_poly_rep a b d g) ⟨P, hdeg, heq⟩

lemma poleOrd_iterToExt {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ)
    (p : IterPoly R (d + 1)) : poleOrd a b d (iterToExt a b d p) = 0 :=
  Nat.eq_zero_of_le_zero (poleOrd_le a b d 0 (C p) (by rw [natDegree_C]) (by simp [evalZ]))

lemma poleOrd_baseToExt {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) (r : R) :
    poleOrd a b d (baseToExt a b d r) = 0 :=
  poleOrd_iterToExt a b d (embedIter R (d + 1) r)

lemma poleOrd_eq_zero_iff {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ)
    (g : ExtRing R a b d) :
    poleOrd a b d g = 0 ↔ ∃ p : IterPoly R (d + 1), iterToExt a b d p = g := by
  constructor
  · intro h0
    rcases poleOrd_spec a b d g with ⟨P, hdeg, rfl⟩
    rw [h0] at hdeg
    refine ⟨P.coeff 0, ?_⟩
    conv_rhs => rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)]
    simp [evalZ]
  · rintro ⟨p, rfl⟩
    exact poleOrd_iterToExt a b d p

lemma poleOrd_add_le {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ)
    (g h : ExtRing R a b d) :
    poleOrd a b d (g + h) ≤ max (poleOrd a b d g) (poleOrd a b d h) := by
  rcases poleOrd_spec a b d g with ⟨P, hP, rfl⟩
  rcases poleOrd_spec a b d h with ⟨Q, hQ, rfl⟩
  refine poleOrd_le a b d _ (P + Q) ?_ (map_add _ P Q)
  exact le_trans (natDegree_add_le P Q) (max_le_max hP hQ)

lemma poleOrd_neg {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ)
    (g : ExtRing R a b d) : poleOrd a b d (-g) = poleOrd a b d g := by
  have hle : ∀ x : ExtRing R a b d, poleOrd a b d (-x) ≤ poleOrd a b d x := by
    intro x
    rcases poleOrd_spec a b d x with ⟨P, hP, rfl⟩
    exact poleOrd_le a b d _ (-P) (by simpa using hP) (map_neg _ P)
  exact le_antisymm (hle g) (by simpa using hle (-g))

lemma poleOrd_sub_le {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ)
    (g h : ExtRing R a b d) :
    poleOrd a b d (g - h) ≤ max (poleOrd a b d g) (poleOrd a b d h) := by
  rw [sub_eq_add_neg, ← poleOrd_neg a b d h]
  exact poleOrd_add_le a b d g (-h)

lemma exists_cleared {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0) (d : ℕ)
    (g : ExtRing R a b d) {E : ℕ} (hE : poleOrd a b d g ≤ E) :
    ∃ c : IterPoly R (d + 1),
      iterToExt a b d c = (iterToExt a b d (univR a b (d + 1))) ^ E * g := by
  rcases poleOrd_spec a b d g with ⟨P, hP, rfl⟩
  exact ⟨clearPoly a b d E P, iterToExt_clearPoly hb d E (le_trans hP hE)⟩

noncomputable def cleared {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0) (d : ℕ)
    (g : ExtRing R a b d) {E : ℕ} (hE : poleOrd a b d g ≤ E) : IterPoly R (d + 1) :=
  (exists_cleared hb d g hE).choose

lemma iterToExt_cleared {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0) (d : ℕ)
    (g : ExtRing R a b d) {E : ℕ} (hE : poleOrd a b d g ≤ E) :
    iterToExt a b d (cleared hb d g hE) = (iterToExt a b d (univR a b (d + 1))) ^ E * g :=
  (exists_cleared hb d g hE).choose_spec

lemma alpha_dvd_cleared_of_lt {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0)
    (d : ℕ) (g : ExtRing R a b d) {E : ℕ} (hE : poleOrd a b d g < E) :
    univR a b (d + 1) ∣ cleared hb d g hE.le := by
  have hle : poleOrd a b d g ≤ E - 1 := by omega
  refine ⟨cleared hb d g hle, iterToExt_injective a b d ?_⟩
  rw [iterToExt_cleared, map_mul, iterToExt_cleared, ← mul_assoc, ← pow_succ']
  have hsub : E - 1 + 1 = E := by omega
  rw [hsub]

lemma not_alpha_dvd_cleared {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (hab : IsCoprime a b) (hb : b ≠ 0) (hbu : ¬ IsUnit b) (d : ℕ)
    (g : ExtRing R a b d) {E : ℕ} (hEq : poleOrd a b d g = E) (hpos : 0 < E) :
    ¬ (univR a b (d + 1) ∣ cleared hb d g hEq.le) := by
  rcases poleOrd_spec a b d g with ⟨P, hP, hPg⟩
  rw [hEq] at hP
  have hceq : cleared hb d g hEq.le = clearPoly a b d E P := by
    apply iterToExt_injective a b d
    rw [iterToExt_cleared, iterToExt_clearPoly hb d E hP, hPg]
  rw [hceq]
  intro hdvd
  have hsplit : clearPoly a b d E P =
      (∑ i ∈ Finset.range E,
        P.coeff i * (1 - betaPoly a b d) ^ i * (univR a b (d + 1)) ^ (E - i)) +
      P.coeff E * (1 - betaPoly a b d) ^ E := by
    simp [clearPoly, Finset.sum_range_succ]
  have hsum_dvd : univR a b (d + 1) ∣ ∑ i ∈ Finset.range E,
      P.coeff i * (1 - betaPoly a b d) ^ i * (univR a b (d + 1)) ^ (E - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hlt : i < E := Finset.mem_range.mp hi
    refine dvd_mul_of_dvd_right ?_ _
    have hexp : E - i = (E - i - 1) + 1 := by omega
    rw [hexp, pow_succ']
    exact dvd_mul_right _ _
  have hlast_dvd : univR a b (d + 1) ∣ P.coeff E * (1 - betaPoly a b d) ^ E := by
    rw [hsplit] at hdvd
    exact (dvd_add_right hsum_dvd).mp hdvd
  have hpr := univR_prime hab hb d
  have hcoeff_dvd : univR a b (d + 1) ∣ P.coeff E := by
    rcases hpr.dvd_or_dvd hlast_dvd with h1 | h2
    · exact h1
    · exact (not_univR_dvd_one_sub_beta hb hbu d (hpr.dvd_of_dvd_pow h2)).elim
  rcases hcoeff_dvd with ⟨q, hq⟩
  obtain ⟨e, rfl⟩ : ∃ e, E = e + 1 := ⟨E - 1, by omega⟩
  let Q : Polynomial (IterPoly R (d + 1)) :=
    P.erase (e + 1) + monomial e (q * (1 - betaPoly a b d))
  have hQdeg : Q.natDegree ≤ e := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (natDegree_monomial_le _))
    by_cases h0 : P.erase (e + 1) = 0
    · simp [h0]
    · refine (natDegree_le_iff_coeff_eq_zero).mpr fun N hN => ?_
      by_cases hNe : N = e + 1
      · subst hNe; exact P.erase_same (e + 1)
      · rw [P.erase_ne hNe]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hQeval : evalZ a b d Q = g := by
    have hPe : P = P.erase (e + 1) + monomial (e + 1) (P.coeff (e + 1)) :=
      (P.monomial_add_erase (e + 1)).symm.trans (add_comm _ _)
    rw [← hPg]
    conv_rhs => rw [hPe]
    simp only [Q, map_add, evalZ, coe_eval₂RingHom, eval₂_monomial, hq, map_mul]
    congr 1
    calc iterToExt a b d q * iterToExt a b d (1 - betaPoly a b d) * zExt a b d ^ e
        = iterToExt a b d q * (iterToExt a b d (univR a b (d + 1)) * zExt a b d) *
            zExt a b d ^ e := by rw [alpha_mul_zExt hb d]
      _ = iterToExt a b d (univR a b (d + 1)) * iterToExt a b d q *
            zExt a b d ^ (e + 1) := by rw [pow_succ']; ring
  have hle := poleOrd_le a b d e Q hQdeg hQeval
  omega

lemma cleared_kill {R S : Type} [CommRing R] [IsDomain R] [CommRing S] {a b : R} (hb : b ≠ 0)
    (d : ℕ) (g : ExtRing R a b d) {E : ℕ} (hEq : poleOrd a b d g = E) (hpos : 0 < E)
    (φ : IterPoly R (d + 1) →+* S) (hα : φ (univR a b (d + 1)) = 0)
    (hβ : φ (1 - betaPoly a b d) = 0) :
    φ (cleared hb d g hEq.le) = 0 := by
  rcases poleOrd_spec a b d g with ⟨P, hP, hPg⟩
  rw [hEq] at hP
  have hceq : cleared hb d g hEq.le = clearPoly a b d E P := by
    apply iterToExt_injective a b d
    rw [iterToExt_cleared, iterToExt_clearPoly hb d E hP, hPg]
  rw [hceq, clearPoly, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [map_mul, map_pow, hα, hβ]
  by_cases hi0 : i = 0
  · subst hi0
    rw [Nat.sub_zero, zero_pow (Nat.ne_zero_of_lt hpos), mul_zero]
  · rw [zero_pow hi0, mul_zero, zero_mul]

lemma poleOrd_mul_le {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ)
    (g h : ExtRing R a b d) :
    poleOrd a b d (g * h) ≤ poleOrd a b d g + poleOrd a b d h := by
  rcases poleOrd_spec a b d g with ⟨P, hP, rfl⟩
  rcases poleOrd_spec a b d h with ⟨Q, hQ, rfl⟩
  exact poleOrd_le a b d _ (P * Q)
    (le_trans natDegree_mul_le (add_le_add hP hQ)) (map_mul _ P Q)

lemma poleOrd_mul_eq_of_pos {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (hab : IsCoprime a b) (hb : b ≠ 0) (hbu : ¬ IsUnit b) (d : ℕ)
    {g h : ExtRing R a b d} (hg : 0 < poleOrd a b d g) (hh : 0 < poleOrd a b d h) :
    poleOrd a b d (g * h) = poleOrd a b d g + poleOrd a b d h := by
  have hle := poleOrd_mul_le a b d g h
  by_contra hne
  have hlt : poleOrd a b d (g * h) < poleOrd a b d g + poleOrd a b d h :=
    lt_of_le_of_ne hle hne
  have hprod : cleared hb d (g * h) hle =
      cleared hb d g le_rfl * cleared hb d h le_rfl := by
    apply iterToExt_injective a b d
    rw [iterToExt_cleared, map_mul, iterToExt_cleared, iterToExt_cleared, pow_add]
    ring
  have hdvd := alpha_dvd_cleared_of_lt hb d (g * h) hlt
  rw [hprod] at hdvd
  rcases (univR_prime hab hb d).dvd_or_dvd hdvd with h1 | h2
  · exact not_alpha_dvd_cleared hab hb hbu d g rfl hg h1
  · exact not_alpha_dvd_cleared hab hb hbu d h rfl hh h2

lemma evalZ_kernel_lift {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    {a b : R} (hab : IsCoprime a b) (hb : b ≠ 0) (hbu : ¬ IsUnit b) (d : ℕ)
    (ψ : IterPoly R (d + 1) →+* S) (hβ : ψ (1 - betaPoly a b d) = 0) :
    ∀ P : Polynomial (IterPoly R (d + 1)), evalZ a b d P = 0 →
      Polynomial.eval₂RingHom ψ 0 P = 0 := by
  suffices ∀ (N : ℕ) (P : Polynomial (IterPoly R (d + 1))),
      P.natDegree ≤ N → evalZ a b d P = 0 → Polynomial.eval₂RingHom ψ 0 P = 0 from
    fun P hP => this P.natDegree P le_rfl hP
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro P hdeg hP
    rcases N with _ | e
    · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hP ⊢
      have h0 : P.coeff 0 = 0 := iterToExt_injective a b d (by simpa [evalZ] using hP)
      simp [h0]
    · by_cases hle : P.natDegree ≤ e
      · exact ih e (Nat.lt_succ_self e) P hle hP
      · have hclr : clearPoly a b d (e + 1) P = 0 := by
          apply iterToExt_injective a b d
          rw [iterToExt_clearPoly hb d (e + 1) hdeg, hP, mul_zero, map_zero]
        have hsum_dvd : univR a b (d + 1) ∣ ∑ i ∈ Finset.range (e + 1),
            P.coeff i * (1 - betaPoly a b d) ^ i * (univR a b (d + 1)) ^ (e + 1 - i) := by
          refine Finset.dvd_sum fun i hi => ?_
          have hlt : i < e + 1 := Finset.mem_range.mp hi
          refine dvd_mul_of_dvd_right ?_ _
          have hexp : e + 1 - i = (e - i) + 1 := by omega
          rw [hexp, pow_succ']
          exact dvd_mul_right _ _
        have hlast : univR a b (d + 1) ∣ P.coeff (e + 1) * (1 - betaPoly a b d) ^ (e + 1) := by
          have hsp : (∑ i ∈ Finset.range (e + 1),
              P.coeff i * (1 - betaPoly a b d) ^ i * (univR a b (d + 1)) ^ (e + 1 - i)) +
              P.coeff (e + 1) * (1 - betaPoly a b d) ^ (e + 1) = 0 := by
            simpa [clearPoly, Finset.sum_range_succ] using hclr
          exact (dvd_add_right hsum_dvd).mp ⟨0, by rw [hsp, mul_zero]⟩
        have hpr := univR_prime hab hb d
        have hcd : univR a b (d + 1) ∣ P.coeff (e + 1) := by
          rcases hpr.dvd_or_dvd hlast with h1 | h2
          · exact h1
          · exact (not_univR_dvd_one_sub_beta hb hbu d (hpr.dvd_of_dvd_pow h2)).elim
        rcases hcd with ⟨q, hq⟩
        let Q : Polynomial (IterPoly R (d + 1)) :=
          P.erase (e + 1) + monomial e (q * (1 - betaPoly a b d))
        have hQdeg : Q.natDegree ≤ e := by
          refine le_trans (natDegree_add_le _ _) (max_le ?_ (natDegree_monomial_le _))
          refine (natDegree_le_iff_coeff_eq_zero).mpr fun M hM => ?_
          by_cases hMe : M = e + 1
          · subst hMe; exact P.erase_same (e + 1)
          · rw [P.erase_ne hMe]
            exact coeff_eq_zero_of_natDegree_lt (by omega)
        have hPe : P = P.erase (e + 1) + monomial (e + 1) (P.coeff (e + 1)) :=
          (P.monomial_add_erase (e + 1)).symm.trans (add_comm _ _)
        have hQeval : evalZ a b d Q = 0 := by
          have h1 : evalZ a b d Q = evalZ a b d P := by
            conv_rhs => rw [hPe]
            simp only [Q, map_add, evalZ, coe_eval₂RingHom, eval₂_monomial, hq, map_mul]
            congr 1
            calc iterToExt a b d q * iterToExt a b d (1 - betaPoly a b d) * zExt a b d ^ e
                = iterToExt a b d q * (iterToExt a b d (univR a b (d + 1)) * zExt a b d) *
                    zExt a b d ^ e := by rw [alpha_mul_zExt hb d]
              _ = iterToExt a b d (univR a b (d + 1)) * iterToExt a b d q *
                    zExt a b d ^ (e + 1) := by rw [pow_succ']; ring
          exact h1.trans hP
        have hQψ : Polynomial.eval₂RingHom ψ 0 Q = 0 := ih e (Nat.lt_succ_self e) Q hQdeg hQeval
        have hdiff : Polynomial.eval₂RingHom ψ 0 P = Polynomial.eval₂RingHom ψ 0 Q := by
          conv_lhs => rw [hPe]
          simp only [Q, map_add, coe_eval₂RingHom, eval₂_monomial, map_mul, hβ, mul_zero,
            zero_mul, zero_pow (Nat.succ_ne_zero e)]
        exact hdiff.trans hQψ

noncomputable def iterSpecHom {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) :
    IterPoly R (d + 3) →+* ExtRing R a b d :=
  iterEval (iterEval (iterToExt a b d) (zExt a b d)) (-iterToExt a b d (univR a b (d + 1)))

lemma iterSpecHom_alpha {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0) (d : ℕ) :
    iterSpecHom a b d (univR a b (d + 3)) = 0 := by
  let ψ₁ := iterEval (iterToExt a b d) (zExt a b d)
  have h1 : ψ₁ (univR a b (d + 2)) = 1 := by
    rw [univR_succ_succ, map_add, map_mul, iterEval_C, iterEval_X, iterEval_C,
      alpha_mul_zExt hb d, betaPoly, map_sub, map_one, sub_add_cancel]
  change iterEval ψ₁ (-iterToExt a b d (univR a b (d + 1))) (univR a b (d + 3)) = 0
  rw [univR_succ_succ, map_add, map_mul, iterEval_C, iterEval_X, iterEval_C, iterEval_C,
    h1, one_mul, neg_add_cancel]

lemma iterSpecHom_one_sub_beta {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0)
    (d : ℕ) :
    iterSpecHom a b d (1 - betaPoly a b (d + 2)) = 0 := by
  simp only [iterSpecHom, betaPoly, map_sub, map_one, iterEval_C, univR_succ_succ, map_add,
    map_mul, iterEval_X]
  rw [alpha_mul_zExt hb d, betaPoly, map_sub, map_one, sub_add_cancel, sub_self]

lemma iterSpecHom_embed {R : Type} [CommRing R] [IsDomain R] (a b : R) (d : ℕ) (r : R) :
    iterSpecHom a b d (embedIter R (d + 3) r) = baseToExt a b d r := by
  change iterEval (iterEval (iterToExt a b d) (zExt a b d))
    (-iterToExt a b d (univR a b (d + 1))) (iterC (iterC (embedIter R (d + 1) r))) =
    baseToExt a b d r
  simp [baseToExt]

noncomputable def specHom {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (hab : IsCoprime a b) (hb : b ≠ 0) (hbu : ¬ IsUnit b) (d : ℕ) :
    ExtRing R a b (d + 2) →+* ExtRing R a b d := by
  let Φ : Polynomial (IterPoly R (d + 3)) →+* ExtRing R a b d :=
    Polynomial.eval₂RingHom (iterSpecHom a b d) 0
  refine RingHom.liftOfRightInverse (evalZ a b (d + 2))
    (Function.surjInv (evalZ_surjective a b (d + 2)))
    (Function.rightInverse_surjInv (evalZ_surjective a b (d + 2)))
    ⟨Φ, fun P hP => evalZ_kernel_lift hab hb hbu (d + 2) (iterSpecHom a b d)
      (iterSpecHom_one_sub_beta hb d) P hP⟩

lemma specHom_evalZ {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (hab : IsCoprime a b) (hb : b ≠ 0) (hbu : ¬ IsUnit b) (d : ℕ)
    (P : Polynomial (IterPoly R (d + 3))) :
    specHom hab hb hbu d (evalZ a b (d + 2) P) =
      Polynomial.eval₂RingHom (iterSpecHom a b d) 0 P := by
  exact RingHom.liftOfRightInverse_comp_apply _ _ _ _ P

lemma specHom_iterToExt {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (hab : IsCoprime a b) (hb : b ≠ 0) (hbu : ¬ IsUnit b) (d : ℕ)
    (p : IterPoly R (d + 3)) :
    specHom hab hb hbu d (iterToExt a b (d + 2) p) = iterSpecHom a b d p := by
  have h : iterToExt a b (d + 2) p = evalZ a b (d + 2) (C p) := by simp [evalZ]
  rw [h, specHom_evalZ]
  simp

lemma specHom_baseToExt {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (hab : IsCoprime a b) (hb : b ≠ 0) (hbu : ¬ IsUnit b) (d : ℕ) (r : R) :
    specHom hab hb hbu d (baseToExt a b (d + 2) r) = baseToExt a b d r := by
  rw [baseToExt, RingHom.comp_apply, specHom_iterToExt, iterSpecHom_embed]

lemma specHom_alpha {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (hab : IsCoprime a b) (hb : b ≠ 0) (hbu : ¬ IsUnit b) (d : ℕ) :
    specHom hab hb hbu d (iterToExt a b (d + 2) (univR a b (d + 3))) = 0 := by
  rw [specHom_iterToExt, iterSpecHom_alpha hb d]

noncomputable def iterSpecFour {R : Type} [CommRing R] [IsDomain R] (a b : R) :
    IterPoly R 2 →+* FractionRing R :=
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  let ι₀ : IterPoly R 0 →+* FractionRing R := ι
  iterEval (iterEval ι₀ (ι (1 - a) * (ι b)⁻¹)) (-ι b)

lemma iterSpecFour_alpha {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0) :
    iterSpecFour a b (univR a b 2) = 0 := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  let ι₀ : IterPoly R 0 →+* FractionRing R := ι
  let t : FractionRing R := ι (1 - a) * (ι b)⁻¹
  have hbK : ι b ≠ 0 := fun hz =>
    hb (IsFractionRing.injective R (FractionRing R) (hz.trans (map_zero ι).symm))
  have hr1 : iterEval ι₀ t (univR a b 1) = 1 := by
    rw [univR_one, map_add, map_mul, iterEval_C ι₀ t (b : IterPoly R 0), iterEval_X,
      iterEval_C ι₀ t (a : IterPoly R 0)]
    change ι b * (ι (1 - a) * (ι b)⁻¹) + ι a = 1
    rw [mul_comm (ι (1 - a)), ← mul_assoc, mul_inv_cancel₀ hbK, one_mul,
      map_sub, map_one, sub_add_cancel]
  change iterEval (iterEval ι₀ t) (-ι b) (univR a b 2) = 0
  rw [univR_succ_succ, map_add, map_mul, iterEval_C, iterEval_X, iterEval_C, hr1, one_mul]
  change -ι b + iterEval ι₀ t (iterC (j := 0) (b : IterPoly R 0)) = 0
  exact (congr_arg (-ι b + ·) (eval₂_C ι₀ t)).trans (neg_add_cancel (ι b))

lemma iterSpecFour_one_sub_beta {R : Type} [CommRing R] [IsDomain R] {a b : R} (hb : b ≠ 0) :
    iterSpecFour a b (1 - betaPoly a b 1) = 0 := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  let ι₀ : IterPoly R 0 →+* FractionRing R := ι
  let t : FractionRing R := ι (1 - a) * (ι b)⁻¹
  have hbK : ι b ≠ 0 := fun hz =>
    hb (IsFractionRing.injective R (FractionRing R) (hz.trans (map_zero ι).symm))
  have hr1 : iterEval ι₀ t (univR a b 1) = 1 := by
    rw [univR_one, map_add, map_mul, iterEval_C ι₀ t (b : IterPoly R 0), iterEval_X,
      iterEval_C ι₀ t (a : IterPoly R 0)]
    change ι b * (ι (1 - a) * (ι b)⁻¹) + ι a = 1
    rw [mul_comm (ι (1 - a)), ← mul_assoc, mul_inv_cancel₀ hbK, one_mul,
      map_sub, map_one, sub_add_cancel]
  change iterEval (iterEval ι₀ t) (-ι b) (1 - betaPoly a b 1) = 0
  rw [map_sub, map_one, betaPoly, iterEval_C, hr1, sub_self]

lemma iterSpecFour_embed {R : Type} [CommRing R] [IsDomain R] (a b r : R) :
    iterSpecFour a b (embedIter R 2 r) = algebraMap R (FractionRing R) r := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  let ι₀ : IterPoly R 0 →+* FractionRing R := ι
  let t : FractionRing R := ι (1 - a) * (ι b)⁻¹
  change iterEval (iterEval ι₀ t) (-ι b) (iterC (iterC (embedIter R 0 r))) = ι r
  rw [iterEval_C, iterEval_C]
  rfl

lemma exists_kill_hom {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
    (hR : HasRatUnits R) {a b : R} (hb : b ≠ 0) (hbu : ¬ IsUnit b) (d : ℕ) :
    ∃ (S : Type) (_ : CommRing S) (_ : Nontrivial S) (φ : IterPoly R (d + 1) →+* S),
      φ (univR a b (d + 1)) = 0 ∧ φ (1 - betaPoly a b d) = 0 := by
  match d with
  | 0 =>
    let I : Ideal R := Ideal.span {1 - b}
    have hnu : ¬ IsUnit (1 - b) := not_isUnit_one_sub hR hb hbu
    have hItop : I ≠ ⊤ := fun htop =>
      hnu (Ideal.span_singleton_eq_top.mp htop)
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
    let mk : R →+* R ⧸ I := Ideal.Quotient.mk I
    let mk₀ : IterPoly R 0 →+* R ⧸ I := mk
    have hmk1b : mk (1 - b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hmkb : mk b = 1 := by
      have : 1 - mk b = 0 := by simpa [map_sub, map_one] using hmk1b
      exact (sub_eq_zero.mp this).symm
    let φ : IterPoly R 1 →+* R ⧸ I := iterEval mk₀ (-mk a)
    refine ⟨R ⧸ I, inferInstance, inferInstance, φ, ?_, ?_⟩
    · change iterEval mk₀ (-mk a) (univR a b 1) = 0
      rw [univR_one, map_add, map_mul, iterEval_C mk₀ (-mk a) (b : IterPoly R 0), iterEval_X,
        iterEval_C mk₀ (-mk a) (a : IterPoly R 0)]
      change mk b * (-mk a) + mk a = 0
      rw [hmkb, one_mul, neg_add_cancel]
    · change iterEval mk₀ (-mk a) (1 - betaPoly a b 0) = 0
      rw [map_sub, map_one, betaPoly]
      change 1 - iterEval mk₀ (-mk a) (iterC (j := 0) (b : IterPoly R 0)) = 0
      exact (congr_arg (1 - ·) (eval₂_C mk₀ (-mk a))).trans
        (by change 1 - mk b = 0; rw [hmkb, sub_self])
  | 1 =>
    exact ⟨FractionRing R, inferInstance, inferInstance, iterSpecFour a b,
      iterSpecFour_alpha hb, iterSpecFour_one_sub_beta hb⟩
  | d' + 2 =>
    exact ⟨ExtRing R a b d', inferInstance, inferInstance, iterSpecHom a b d',
      iterSpecHom_alpha hb d', iterSpecHom_one_sub_beta hb d'⟩

lemma hasRatUnits_extRing {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
    (hR : HasRatUnits R) {a b : R} (hab : IsCoprime a b) (hb : b ≠ 0) (hbu : ¬ IsUnit b)
    (d : ℕ) : HasRatUnits (ExtRing R a b d) := by
  intro g
  constructor
  · intro hg
    rcases hg.exists_right_inv with ⟨h, hgh⟩
    have not_pos : ∀ (u v : ExtRing R a b d), u * v = 1 → poleOrd a b d u = 0 := by
      intro u v huv
      by_contra hu0
      have hupos : 0 < poleOrd a b d u := Nat.pos_of_ne_zero hu0
      set e₁ := poleOrd a b d u with he₁
      set e₂ := poleOrd a b d v with he₂
      by_cases hv0 : e₂ = 0
      · rcases (poleOrd_eq_zero_iff a b d v).mp hv0 with ⟨v₀, rfl⟩
        have hmul : cleared hb d u he₁.symm.le * v₀ = (univR a b (d + 1)) ^ e₁ := by
          apply iterToExt_injective a b d
          rw [map_mul, iterToExt_cleared, map_pow, mul_assoc, huv, mul_one]
        have hpr := univR_prime hab hb d
        have hdvd_pow : (univR a b (d + 1)) ^ e₁ ∣ v₀ := by
          have hnd := not_alpha_dvd_cleared hab hb hbu d u he₁.symm hupos
          have hpow : ∀ k (x y : IterPoly R (d + 1)), ¬ (univR a b (d + 1) ∣ x) →
              x * y = (univR a b (d + 1)) ^ k → (univR a b (d + 1)) ^ k ∣ y := by
            intro k
            induction k with
            | zero => intros; simp
            | succ k ihk =>
              intro x y hnx hxy
              have hd1 : univR a b (d + 1) ∣ x * y := ⟨(univR a b (d + 1)) ^ k, by
                rw [hxy, pow_succ']⟩
              rcases hpr.dvd_or_dvd hd1 with hx | ⟨y', rfl⟩
              · exact (hnx hx).elim
              · have hxy' : x * y' = (univR a b (d + 1)) ^ k :=
                  mul_left_cancel₀ (univR_ne_zero hb (d + 1)) (by
                    calc univR a b (d + 1) * (x * y') = x * (univR a b (d + 1) * y') := by ring
                      _ = (univR a b (d + 1)) ^ (k + 1) := hxy
                      _ = univR a b (d + 1) * (univR a b (d + 1)) ^ k := pow_succ' _ _)
                rcases ihk x y' hnx hxy' with ⟨z, rfl⟩
                exact ⟨z, by rw [pow_succ', mul_assoc]⟩
          exact hpow e₁ _ v₀ hnd hmul
        rcases hdvd_pow with ⟨q, rfl⟩
        have hunit : cleared hb d u he₁.symm.le * q = 1 :=
          mul_left_cancel₀ (pow_ne_zero e₁ (univR_ne_zero hb (d + 1))) (by
            calc (univR a b (d + 1)) ^ e₁ * (cleared hb d u he₁.symm.le * q)
                = cleared hb d u he₁.symm.le * ((univR a b (d + 1)) ^ e₁ * q) := by ring
              _ = (univR a b (d + 1)) ^ e₁ * 1 := by rw [hmul, mul_one])
        rcases exists_kill_hom hR hb hbu d with ⟨S, _, _, φ, hα, hβ⟩
        have hkill := cleared_kill hb d u he₁.symm hupos φ hα hβ
        have h10 : (0 : S) = 1 := by
          calc (0 : S) = φ (cleared hb d u he₁.symm.le) * φ q := by rw [hkill, zero_mul]
            _ = φ (cleared hb d u he₁.symm.le * q) := (map_mul _ _ _).symm
            _ = 1 := by rw [hunit, map_one]
        exact zero_ne_one h10
      · have hvpos : 0 < e₂ := Nat.pos_of_ne_zero hv0
        have hp1 := poleOrd_mul_eq_of_pos hab hb hbu d hupos hvpos
        rw [huv, ← map_one (iterToExt a b d), poleOrd_iterToExt] at hp1
        omega
    have hpg : poleOrd a b d g = 0 := not_pos g h hgh
    have hph : poleOrd a b d h = 0 := not_pos h g (mul_comm g h ▸ hgh)
    rcases (poleOrd_eq_zero_iff a b d g).mp hpg with ⟨g₀, rfl⟩
    rcases (poleOrd_eq_zero_iff a b d h).mp hph with ⟨h₀, rfl⟩
    have hgh0 : g₀ * h₀ = 1 := iterToExt_injective a b d (by rw [map_mul, hgh, map_one])
    have hug0 : IsUnit g₀ := IsUnit.of_mul_eq_one h₀ hgh0
    rcases (hasRatUnits_iterPoly hR (d + 1) g₀).mp hug0 with ⟨c, hc, rfl⟩
    exact ⟨c, hc, by rw [algebraMap_extRing, baseToExt, RingHom.comp_apply, embedIter_algebraMap]⟩
  · rintro ⟨c, hc, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℚ (ExtRing R a b d))

lemma dvd_pow_of_prime_not_dvd {A : Type} [CommRing A] [IsDomain A] {p x y z : A}
    (hp : Prime p) (hnx : ¬ (p ∣ x)) :
    ∀ {e : ℕ}, x * y = p ^ e * z → p ^ e ∣ y
  | 0, _ => by simp
  | e + 1, h => by
    have hd : p ∣ x * y := ⟨p ^ e * z, by rw [h, pow_succ', mul_assoc]⟩
    rcases hp.dvd_or_dvd hd with hx | ⟨y', rfl⟩
    · exact (hnx hx).elim
    · have h' : x * y' = p ^ e * z :=
        mul_left_cancel₀ hp.ne_zero (by
          calc p * (x * y') = x * (p * y') := by ring
            _ = p ^ (e + 1) * z := h
            _ = p * (p ^ e * z) := by rw [pow_succ', mul_assoc])
      rcases dvd_pow_of_prime_not_dvd hp hnx h' with ⟨w, rfl⟩
      exact ⟨w, by rw [pow_succ', mul_assoc]⟩

lemma eq_embedIter_two_of_mul {R : Type} [CommRing R] [IsDomain R] {f g : IterPoly R 2} {r : R}
    (hr : r ≠ 0) (h : f * g = embedIter R 2 r) : ∃ w : R, w ≠ 0 ∧ f = embedIter R 2 w := by
  have hr1 : embedIter R 1 r ≠ 0 := fun hz =>
    hr (embedIter_injective R 1 (hz.trans (map_zero _).symm))
  have h2 : (show (IterPoly R 1)[X] from f) * (show (IterPoly R 1)[X] from g) =
      C (embedIter R 1 r) := h
  rcases eq_C_of_mul_eq_C (A := IterPoly R 1) hr1 h2 with ⟨w₁, _, hfw₁⟩
  rcases eq_C_of_mul_eq_C (A := IterPoly R 1) hr1 (mul_comm f g ▸ h2) with ⟨q₁, _, hgq₁⟩
  have h1 : (show R[X] from w₁) * (show R[X] from q₁) = C r :=
    iterC_injective (R := R) (j := 1) (by
      change iterC (w₁ * q₁) = embedIter R 2 r
      rw [map_mul]
      exact (congr_arg₂ (· * ·) hfw₁.symm hgq₁.symm).trans h)
  rcases eq_C_of_mul_eq_C (A := R) hr h1 with ⟨w, hw, hw₁⟩
  exact ⟨w, hw, hfw₁.trans (congr_arg (iterC (R := R) (j := 1)) hw₁)⟩

/-- Master non-shortening theorem: in the universal length-`(d + 3)` extension `ExtRing R a b d`,
no comaximal pair `(x, y)` from `R` acquires a division chain of length `m < d + 3` unless it
already had a chain of length `≤ m` in `R`. -/
lemma termBy_extRing_lt {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
    (hR : HasRatUnits R) {a b : R} (hab : IsCoprime a b) (hb : b ≠ 0) (hbu : ¬ IsUnit b) :
    ∀ (d : ℕ) {x y : R}, IsCoprime x y → ∀ {m : ℕ}, m < d + 3 →
      TermBy (baseToExt a b d x) (baseToExt a b d y) m → ∃ m' ≤ m, TermBy x y m' := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x y hxy m hm htm
    have hU : HasRatUnits (ExtRing R a b d) := hasRatUnits_extRing hR hab hb hbu d
    have hcopE : IsCoprime (baseToExt a b d x) (baseToExt a b d y) := hxy.map (baseToExt a b d)
    -- Small lengths m ≤ 2 hold uniformly for all d ≥ 0
    by_cases hm2 : m ≤ 2
    · rcases m with _ | m₁
      · rw [termBy_zero_iff] at htm
        have hy0 : y = 0 := baseToExt_injective a b d (htm.trans (map_zero _).symm)
        exact ⟨0, le_rfl, (termBy_zero_iff x y).mpr hy0⟩
      · rcases m₁ with _ | m₂
        · rcases htm with ⟨s, hs⟩
          have hu : IsUnit (baseToExt a b d y) := isUnit_rem_of_zero hcopE hs
          rcases (hU _).mp hu with ⟨c, hc, hceq⟩
          have hyc : y = algebraMap ℚ R c := baseToExt_injective a b d hceq
          exact ⟨1, le_rfl, termBy_one_of_isUnit x ((hR y).mpr ⟨c, hc, hyc⟩)⟩
        · obtain rfl : m₂ = 0 := by omega
          by_cases hy0 : y = 0
          · exact ⟨0, by omega, (termBy_zero_iff x y).mpr hy0⟩
          rcases htm with ⟨s, hs⟩
          have hu : IsUnit (baseToExt a b d y * s 2 + baseToExt a b d x) :=
            isUnit_rem_of_zero hcopE hs
          rcases (hU _).mp hu with ⟨c, hc, hceq⟩
          have hys : baseToExt a b d y * s 2 = baseToExt a b d (algebraMap ℚ R c - x) := by
            rw [map_sub, ← algebraMap_extRing]
            linear_combination hceq
          have hps : poleOrd a b d (s 2) = 0 := by
            by_contra hne
            have hpos : 0 < poleOrd a b d (s 2) := Nat.pos_of_ne_zero hne
            set e := poleOrd a b d (s 2) with he
            have hclr : embedIter R (d + 1) y * cleared hb d (s 2) he.symm.le =
                (univR a b (d + 1)) ^ e * embedIter R (d + 1) (algebraMap ℚ R c - x) := by
              apply iterToExt_injective a b d
              rw [map_mul, map_mul, map_pow, iterToExt_cleared]
              change baseToExt a b d y * (iterToExt a b d (univR a b (d + 1)) ^ e * s 2) =
                iterToExt a b d (univR a b (d + 1)) ^ e * baseToExt a b d (algebraMap ℚ R c - x)
              rw [← hys]; ring
            have hdvd : univR a b (d + 1) ∣
                embedIter R (d + 1) y * cleared hb d (s 2) he.symm.le := by
              obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
              exact ⟨(univR a b (d + 1)) ^ e' * embedIter R (d + 1) (algebraMap ℚ R c - x), by
                rw [hclr, he', pow_succ', mul_assoc]⟩
            rcases (univR_prime hab hb d).dvd_or_dvd hdvd with h1 | h2
            · exact not_univR_dvd_embed hb d hy0 h1
            · exact not_alpha_dvd_cleared hab hb hbu d (s 2) he.symm hpos h2
          rcases (poleOrd_eq_zero_iff a b d (s 2)).mp hps with ⟨p₂, hp₂⟩
          rw [← hp₂] at hys
          have hpoly : embedIter R (d + 1) y * p₂ + embedIter R (d + 1) x =
              embedIter R (d + 1) (algebraMap ℚ R c) := by
            apply iterToExt_injective a b d
            rw [map_add, map_mul]
            change baseToExt a b d y * iterToExt a b d p₂ + baseToExt a b d x =
              baseToExt a b d (algebraMap ℚ R c)
            rw [hys, map_sub, sub_add_cancel]
          have hev := congr_arg (evalZeroIter R (d + 1)) hpoly
          simp only [map_add, map_mul, evalZeroIter_embedIter] at hev
          let t : ℕ → R := fun _ => evalZeroIter R (d + 1) p₂
          have hrem2 : rem x y t 2 = algebraMap ℚ R c := hev
          refine ⟨2, le_rfl, termBy_of_isUnit_rem (s := t) (m := 2) (by omega) ?_⟩
          rw [hrem2]
          exact (hR _).mpr ⟨c, hc, rfl⟩
    -- Now m ≥ 3, so d ≥ 1
    match d with
    | 0 => omega
    | 1 =>
      -- Base case k = 4 (d = 1), m = 3
      obtain rfl : m = 3 := by omega
      by_cases hy0 : y = 0
      · exact ⟨0, by omega, (termBy_zero_iff x y).mpr hy0⟩
      by_cases hyu : IsUnit y
      · exact ⟨1, by omega, termBy_one_of_isUnit x hyu⟩
      rcases htm with ⟨s, hs⟩
      have hu : IsUnit (rem (baseToExt a b 1 x) (baseToExt a b 1 y) s 3) :=
        isUnit_rem_of_zero hcopE hs
      rcases (hU _).mp hu with ⟨c, hc, hceq⟩
      have hcy : algebraMap ℚ R c - y ≠ 0 := fun hz =>
        hyu ((hR y).mpr ⟨c, hc, (sub_eq_zero.mp hz).symm⟩)
      have heq3 : (baseToExt a b 1 y * s 2 + baseToExt a b 1 x) * s 3 =
          baseToExt a b 1 (algebraMap ℚ R c - y) := by
        have hr3 : (baseToExt a b 1 y * s 2 + baseToExt a b 1 x) * s 3 + baseToExt a b 1 y =
            baseToExt a b 1 (algebraMap ℚ R c) := hceq
        rw [map_sub]
        linear_combination hr3
      set e₂ := poleOrd a b 1 (s 2) with he₂
      set e₃ := poleOrd a b 1 (s 3) with he₃
      by_cases h20 : e₂ = 0
      · rcases (poleOrd_eq_zero_iff a b 1 (s 2)).mp h20 with ⟨p₂, hp₂⟩
        by_cases h30 : e₃ = 0
        · rcases (poleOrd_eq_zero_iff a b 1 (s 3)).mp h30 with ⟨p₃, hp₃⟩
          rw [← hp₂, ← hp₃] at heq3
          have hpoly : (embedIter R 2 y * p₂ + embedIter R 2 x) * p₃ + embedIter R 2 y =
              embedIter R 2 (algebraMap ℚ R c) := by
            apply iterToExt_injective a b 1
            simp only [map_add, map_mul]
            change (baseToExt a b 1 y * iterToExt a b 1 p₂ + baseToExt a b 1 x) *
              iterToExt a b 1 p₃ + baseToExt a b 1 y = baseToExt a b 1 (algebraMap ℚ R c)
            rw [heq3, map_sub, sub_add_cancel]
          have hev := congr_arg (evalZeroIter R 2) hpoly
          simp only [map_add, map_mul, evalZeroIter_embedIter] at hev
          let t : ℕ → R := fun i => if i = 2 then evalZeroIter R 2 p₂ else evalZeroIter R 2 p₃
          have ht3 : rem x y t 3 = algebraMap ℚ R c := by simpa [rem, t] using hev
          refine ⟨3, le_rfl, termBy_of_isUnit_rem (s := t) (m := 3) (by omega) ?_⟩
          rw [ht3]; exact (hR _).mpr ⟨c, hc, rfl⟩
        · have h3pos : 0 < e₃ := Nat.pos_of_ne_zero h30
          let c₃ := cleared hb 1 (s 3) he₃.symm.le
          have hmul : c₃ * (embedIter R 2 y * p₂ + embedIter R 2 x) =
              (univR a b 2) ^ e₃ * embedIter R 2 (algebraMap ℚ R c - y) := by
            apply iterToExt_injective a b 1
            simp only [map_mul, map_add, map_pow, c₃, iterToExt_cleared]
            change (iterToExt a b 1 (univR a b 2) ^ e₃ * s 3) *
              (baseToExt a b 1 y * iterToExt a b 1 p₂ + baseToExt a b 1 x) =
              iterToExt a b 1 (univR a b 2) ^ e₃ * baseToExt a b 1 (algebraMap ℚ R c - y)
            rw [hp₂, ← heq3]; ring
          have hnd : ¬ (univR a b 2 ∣ c₃) :=
            not_alpha_dvd_cleared hab hb hbu 1 (s 3) he₃.symm h3pos
          rcases dvd_pow_of_prime_not_dvd (univR_prime hab hb 1) hnd hmul with ⟨q, hq⟩
          have hprod : c₃ * q = embedIter R 2 (algebraMap ℚ R c - y) :=
            mul_left_cancel₀ (pow_ne_zero e₃ (univR_ne_zero hb 2)) (by
              calc (univR a b 2) ^ e₃ * (c₃ * q) = c₃ * ((univR a b 2) ^ e₃ * q) := by ring
                _ = (univR a b 2) ^ e₃ * embedIter R 2 (algebraMap ℚ R c - y) := by rw [← hq, hmul])
          rcases eq_embedIter_two_of_mul hcy hprod with ⟨w, hw, hcw⟩
          have hkill := cleared_kill hb 1 (s 3) he₃.symm h3pos (iterSpecFour a b)
            (iterSpecFour_alpha hb) (iterSpecFour_one_sub_beta hb)
          change iterSpecFour a b c₃ = 0 at hkill
          rw [hcw, iterSpecFour_embed] at hkill
          exact (hw (IsFractionRing.injective R _ (hkill.trans (map_zero _).symm))).elim
      · have h2pos : 0 < e₂ := Nat.pos_of_ne_zero h20
        let r₂ := baseToExt a b 1 y * s 2 + baseToExt a b 1 x
        have hr₂_le : poleOrd a b 1 r₂ ≤ e₂ := by
          refine le_trans (poleOrd_add_le a b 1 _ _) (max_le ?_ ?_)
          · simpa [poleOrd_baseToExt] using poleOrd_mul_le a b 1 (baseToExt a b 1 y) (s 2)
          · simp [poleOrd_baseToExt]
        have hr₂_clr : cleared hb 1 r₂ hr₂_le =
            embedIter R 2 y * cleared hb 1 (s 2) he₂.symm.le +
              (univR a b 2) ^ e₂ * embedIter R 2 x := by
          apply iterToExt_injective a b 1
          simp only [iterToExt_cleared, map_add, map_mul, map_pow, r₂]
          change _ = baseToExt a b 1 y * (iterToExt a b 1 (univR a b 2) ^ e₂ * s 2) +
            iterToExt a b 1 (univR a b 2) ^ e₂ * baseToExt a b 1 x
          ring
        have hr₂_nd : ¬ (univR a b 2 ∣ cleared hb 1 r₂ hr₂_le) := by
          rw [hr₂_clr]
          intro hd
          have hpow_dvd : univR a b 2 ∣ (univR a b 2) ^ e₂ * embedIter R 2 x :=
            dvd_mul_of_dvd_left (dvd_pow_self _ h20) _
          have hd1 : univR a b 2 ∣ embedIter R 2 y * cleared hb 1 (s 2) he₂.symm.le :=
            (dvd_add_left hpow_dvd).mp hd
          rcases (univR_prime hab hb 1).dvd_or_dvd hd1 with h1 | h2
          · exact not_univR_dvd_embed hb 1 hy0 h1
          · exact not_alpha_dvd_cleared hab hb hbu 1 (s 2) he₂.symm h2pos h2
        have hr₂_eq : poleOrd a b 1 r₂ = e₂ := by
          by_contra hne
          exact hr₂_nd (alpha_dvd_cleared_of_lt hb 1 r₂ (lt_of_le_of_ne hr₂_le hne))
        have h30 : e₃ = 0 := by
          by_contra hne
          have h3pos : 0 < e₃ := Nat.pos_of_ne_zero hne
          have hp := poleOrd_mul_eq_of_pos hab hb hbu 1
            (hr₂_eq ▸ h2pos : 0 < poleOrd a b 1 r₂) h3pos
          change poleOrd a b 1 ((baseToExt a b 1 y * s 2 + baseToExt a b 1 x) * s 3) = _ at hp
          rw [heq3, poleOrd_baseToExt, hr₂_eq] at hp
          omega
        rcases (poleOrd_eq_zero_iff a b 1 (s 3)).mp h30 with ⟨p₃, hp₃⟩
        let c₂ := cleared hb 1 r₂ hr₂_le
        have hmul : c₂ * p₃ = (univR a b 2) ^ e₂ * embedIter R 2 (algebraMap ℚ R c - y) := by
          apply iterToExt_injective a b 1
          simp only [map_mul, map_pow, c₂, iterToExt_cleared, hp₃]
          change (iterToExt a b 1 (univR a b 2) ^ e₂ * r₂) * s 3 =
            iterToExt a b 1 (univR a b 2) ^ e₂ * baseToExt a b 1 (algebraMap ℚ R c - y)
          rw [mul_assoc, heq3]
        rcases dvd_pow_of_prime_not_dvd (univR_prime hab hb 1) hr₂_nd hmul with ⟨q, hq⟩
        have hprod : c₂ * q = embedIter R 2 (algebraMap ℚ R c - y) :=
          mul_left_cancel₀ (pow_ne_zero e₂ (univR_ne_zero hb 2)) (by
            calc (univR a b 2) ^ e₂ * (c₂ * q) = c₂ * ((univR a b 2) ^ e₂ * q) := by ring
              _ = (univR a b 2) ^ e₂ * embedIter R 2 (algebraMap ℚ R c - y) := by rw [← hq, hmul])
        rcases eq_embedIter_two_of_mul hcy hprod with ⟨w, hw, hcw⟩
        have hkill2 := cleared_kill hb 1 (s 2) he₂.symm h2pos (iterSpecFour a b)
          (iterSpecFour_alpha hb) (iterSpecFour_one_sub_beta hb)
        have hkillc : iterSpecFour a b c₂ = 0 := by
          change iterSpecFour a b (cleared hb 1 r₂ hr₂_le) = 0
          rw [hr₂_clr, map_add, map_mul, map_mul, map_pow, hkill2, iterSpecFour_alpha hb,
            zero_pow h20, mul_zero, zero_mul, add_zero]
        rw [hcw, iterSpecFour_embed] at hkillc
        exact (hw (IsFractionRing.injective R _ (hkillc.trans (map_zero _).symm))).elim
    | d' + 2 =>
      -- Inductive step k = d' + 5 ↦ d' + 3 via specHom and max-pole block collapse
      have hm_min : ∃ m₀ ≤ m, TermBy (baseToExt a b (d' + 2) x) (baseToExt a b (d' + 2) y) m₀ ∧
          ∀ l < m₀, ¬ TermBy (baseToExt a b (d' + 2) x) (baseToExt a b (d' + 2) y) l := by
        classical
        let m₀ := Nat.find (⟨m, htm⟩ :
          ∃ l, TermBy (baseToExt a b (d' + 2) x) (baseToExt a b (d' + 2) y) l)
        exact ⟨m₀, Nat.find_min' _ htm, Nat.find_spec _, fun l hl => Nat.find_min _ hl⟩
      rcases hm_min with ⟨m₀, hm₀le, htm₀, hmin⟩
      clear htm hm2
      by_cases hm₀2 : m₀ ≤ 2
      · have hspec := termBy_map (specHom hab hb hbu d') htm₀
        rw [specHom_baseToExt, specHom_baseToExt] at hspec
        rcases ih d' (by omega) hxy (by omega : m₀ < d' + 3) hspec with ⟨m', hm', htb⟩
        exact ⟨m', le_trans hm' hm₀le, htb⟩
      · have hm₀_lt : m₀ < d' + 5 := by omega
        have hm₀3 : 3 ≤ m₀ := by omega
        suffices ∃ m' ≤ m₀, TermBy x y m' from
          let ⟨m', hm', htb⟩ := this; ⟨m', le_trans hm' hm₀le, htb⟩
        clear hm hm₀le hm₀2 m
        rename' m₀ => m, hm₀_lt => hm, hm₀3 => hm3
        rcases htm₀ with ⟨s, hs⟩
        let ρ : ℕ → ExtRing R a b (d' + 2) :=
          rem (baseToExt a b (d' + 2) x) (baseToExt a b (d' + 2) y) s
        have hρm_unit : IsUnit (ρ m) := isUnit_rem_of_zero hcopE hs
        rcases (hU (ρ m)).mp hρm_unit with ⟨c, hc, hρmc⟩
        -- Case A: all quotients s 2 .. s m lie in IterPoly R (d' + 3)
        by_cases hall : ∀ j, 2 ≤ j → j ≤ m → poleOrd a b (d' + 2) (s j) = 0
        · have hmem : ∀ j, ∃ p : IterPoly R (d' + 3),
              2 ≤ j → j ≤ m → iterToExt a b (d' + 2) p = s j := by
            intro j
            by_cases hj : 2 ≤ j ∧ j ≤ m
            · rcases (poleOrd_eq_zero_iff a b (d' + 2) (s j)).mp (hall j hj.1 hj.2) with ⟨p, hp⟩
              exact ⟨p, fun _ _ => hp⟩
            · exact ⟨0, fun h1 h2 => (hj ⟨h1, h2⟩).elim⟩
          choose p hp using hmem
          have hremB : ∀ k ≤ m, ρ k =
              iterToExt a b (d' + 2)
                (rem (embedIter R (d' + 3) x) (embedIter R (d' + 3) y) p k) := by
            intro k
            induction k using Nat.strong_induction_on with
            | h k ihk =>
              intro hk
              match k with
              | 0 => rfl
              | 1 => rfl
              | k' + 2 =>
                change ρ (k' + 1) * s (k' + 2) + ρ k' = _
                rw [ihk (k' + 1) (by omega) (by omega), ihk k' (by omega) (by omega),
                  ← hp (k' + 2) (by omega) hk, rem, map_add, map_mul]
          have hpoly : rem (embedIter R (d' + 3) x) (embedIter R (d' + 3) y) p m =
              embedIter R (d' + 3) (algebraMap ℚ R c) :=
            iterToExt_injective a b (d' + 2) ((hremB m le_rfl).symm.trans hρmc)
          have hev := congr_arg (evalZeroIter R (d' + 3)) hpoly
          rw [map_rem, evalZeroIter_embedIter, evalZeroIter_embedIter,
            evalZeroIter_embedIter] at hev
          refine ⟨m, le_rfl,
            termBy_of_isUnit_rem (s := fun i => evalZeroIter R (d' + 3) (p i)) (m := m)
              (by omega) ?_⟩
          rw [hev]; exact (hR _).mpr ⟨c, hc, rfl⟩
        · obtain ⟨j_bad, hjbad1, hjbad2, hjbad_ne⟩ :
              ∃ j, 2 ≤ j ∧ j ≤ m ∧ poleOrd a b (d' + 2) (s j) ≠ 0 := by
            by_contra hno
            exact hall fun j h1 h2 =>
              Classical.not_not.mp fun hne => hno ⟨j, h1, h2, hne⟩
          let poSet : Finset ℕ :=
            (Finset.range (m + 1)).image (fun k => poleOrd a b (d' + 2) (ρ k))
          have hpoNe : poSet.Nonempty := by simp [poSet]
          let E : ℕ := poSet.max' hpoNe
          have hEle : ∀ j ≤ m, poleOrd a b (d' + 2) (ρ j) ≤ E := fun j hj =>
            Finset.le_max' poSet (poleOrd a b (d' + 2) (ρ j))
              (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩)
          have hEatt : ∃ j ≤ m, poleOrd a b (d' + 2) (ρ j) = E := by
            rcases Finset.mem_image.mp (Finset.max'_mem poSet hpoNe) with ⟨j, hj, hjeq⟩
            exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hjeq⟩
          let Φ := specHom hab hb hbu d'
          -- Subcase B1: E = 0, so α ∣ ρ (j_bad - 1)
          by_cases hE0 : E = 0
          · have hρ0 : ∀ j ≤ m, poleOrd a b (d' + 2) (ρ j) = 0 := fun j hj =>
              Nat.eq_zero_of_le_zero (hE0 ▸ hEle j hj)
            rcases (poleOrd_eq_zero_iff a b (d' + 2) (ρ (j_bad - 1))).mp
              (hρ0 (j_bad - 1) (by omega)) with ⟨rPrev, hrPrev⟩
            rcases (poleOrd_eq_zero_iff a b (d' + 2) (ρ j_bad)).mp
              (hρ0 j_bad hjbad2) with ⟨rCur, hrCur⟩
            rcases (poleOrd_eq_zero_iff a b (d' + 2) (ρ (j_bad - 2))).mp
              (hρ0 (j_bad - 2) (by omega)) with ⟨rOld, hrOld⟩
            have hstep_bad : ρ j_bad = ρ (j_bad - 1) * s j_bad + ρ (j_bad - 2) := by
              obtain ⟨jb, rfl⟩ : ∃ jb, j_bad = jb + 2 := ⟨j_bad - 2, by omega⟩
              rfl
            set eb := poleOrd a b (d' + 2) (s j_bad) with heb
            have heb_pos : 0 < eb := Nat.pos_of_ne_zero hjbad_ne
            have hmul : rPrev * cleared hb (d' + 2) (s j_bad) heb.symm.le =
                (univR a b (d' + 3)) ^ eb * (rCur - rOld) := by
              apply iterToExt_injective a b (d' + 2)
              simp only [map_mul, map_pow, map_sub, iterToExt_cleared, hrPrev, hrCur, hrOld]
              have : ρ (j_bad - 1) * s j_bad = ρ j_bad - ρ (j_bad - 2) := by
                rw [hstep_bad]; ring
              rw [← this]; ring
            have hdvd : univR a b (d' + 3) ∣
                rPrev * cleared hb (d' + 2) (s j_bad) heb.symm.le :=
              ⟨(univR a b (d' + 3)) ^ (eb - 1) * (rCur - rOld), by
                rw [hmul, ← mul_assoc, ← pow_succ', show eb - 1 + 1 = eb by omega]⟩
            have hdvd_prev : univR a b (d' + 3) ∣ rPrev := by
              rcases (univR_prime hab hb (d' + 2)).dvd_or_dvd hdvd with h1 | h2
              · exact h1
              · exact (not_alpha_dvd_cleared hab hb hbu (d' + 2) (s j_bad)
                  heb.symm heb_pos h2).elim
            have hjbad3 : 3 ≤ j_bad := by
              by_contra hlt3
              obtain rfl : j_bad = 2 := by omega
              have hy0 : y ≠ 0 := fun hz =>
                hmin 0 (by omega) ((termBy_zero_iff _ _).mpr (by simp [hz]))
              have hrP : rPrev = embedIter R (d' + 3) y :=
                iterToExt_injective a b (d' + 2) hrPrev
              rw [hrP] at hdvd_prev
              exact not_univR_dvd_embed hb (d' + 2) hy0 hdvd_prev
            rcases hdvd_prev with ⟨q, hq⟩
            have hΦzero : Φ (ρ (j_bad - 1)) = 0 := by
              rw [← hrPrev, hq, map_mul, map_mul, specHom_alpha, zero_mul]
            have htb_sub : TermBy (baseToExt a b d' x) (baseToExt a b d' y) (j_bad - 2) := by
              refine ⟨fun i => Φ (s i), ?_⟩
              have hidx : j_bad - 2 + 1 = j_bad - 1 := by omega
              rw [hidx, ← specHom_baseToExt hab hb hbu d' x,
                ← specHom_baseToExt hab hb hbu d' y, ← map_rem]
              exact hΦzero
            rcases ih d' (by omega) hxy (by omega : j_bad - 2 < d' + 3) htb_sub with
              ⟨m', hm', htb⟩
            exact ⟨m', by omega, htb⟩
          -- Subcase B2: E > 0, maximal-pole contiguous block [j₀, j₁] collapses via Φ
          · have hEpos : 0 < E := Nat.pos_of_ne_zero hE0
            have hρ0_po : poleOrd a b (d' + 2) (ρ 0) = 0 := poleOrd_baseToExt _ _ _ x
            have hρ1_po : poleOrd a b (d' + 2) (ρ 1) = 0 := poleOrd_baseToExt _ _ _ y
            have hρm_po : poleOrd a b (d' + 2) (ρ m) = 0 := by
              rw [hρmc, algebraMap_extRing, poleOrd_baseToExt]
            classical
            let j₀ : ℕ := Nat.find hEatt
            have hj₀_le : j₀ ≤ m := (Nat.find_spec hEatt).1
            have hj₀_eq : poleOrd a b (d' + 2) (ρ j₀) = E := (Nat.find_spec hEatt).2
            have hj₀_ge : 2 ≤ j₀ := by
              by_contra hlt
              have h01 : j₀ = 0 ∨ j₀ = 1 := by omega
              rcases h01 with h0 | h1
              · rw [h0] at hj₀_eq; omega
              · rw [h1] at hj₀_eq; omega
            have hj₀_lt_m : j₀ < m := by
              by_contra hge
              have hjm : j₀ = m := by omega
              rw [hjm] at hj₀_eq
              omega
            have hj₀_prev : poleOrd a b (d' + 2) (ρ (j₀ - 1)) < E := by
              have hne : poleOrd a b (d' + 2) (ρ (j₀ - 1)) ≠ E := fun he =>
                Nat.find_min hEatt (by omega : j₀ - 1 < j₀) ⟨by omega, he⟩
              exact lt_of_le_of_ne (hEle (j₀ - 1) (by omega)) hne
            have hex_end : ∃ t, j₀ < t ∧ t ≤ m ∧ poleOrd a b (d' + 2) (ρ t) < E :=
              ⟨m, hj₀_lt_m, le_rfl, hρm_po ▸ hEpos⟩
            let t₁ : ℕ := Nat.find hex_end
            rcases Nat.find_spec hex_end with ⟨ht₁_gt, ht₁_le, ht₁_lt⟩
            let j₁ : ℕ := t₁ - 1
            have hj₁_ge : j₀ ≤ j₁ := by omega
            have hj₁_succ : j₁ + 1 = t₁ := by omega
            have hj₁_le : j₁ + 1 ≤ m := by omega
            have hblock : ∀ j, j₀ ≤ j → j ≤ j₁ → poleOrd a b (d' + 2) (ρ j) = E := by
              intro j h1 h2
              by_cases hje : j = j₀
              · exact hje ▸ hj₀_eq
              · have hnot : ¬ (poleOrd a b (d' + 2) (ρ j) < E) := fun hlt =>
                  Nat.find_min hex_end (by omega : j < t₁) ⟨by omega, by omega, hlt⟩
                exact le_antisymm (hEle j (by omega)) (not_lt.mp hnot)
            have hs_in_B : ∀ j, j₀ + 1 ≤ j → j ≤ j₁ + 1 →
                ∃ p : IterPoly R (d' + 3), iterToExt a b (d' + 2) p = s j := by
              intro j h1 h2
              rw [← poleOrd_eq_zero_iff]
              by_contra hne
              have hspos : 0 < poleOrd a b (d' + 2) (s j) := Nat.pos_of_ne_zero hne
              have hρprev : poleOrd a b (d' + 2) (ρ (j - 1)) = E :=
                hblock (j - 1) (by omega) (by omega)
              have hmul_po := poleOrd_mul_eq_of_pos hab hb hbu (d' + 2)
                (hρprev ▸ hEpos : 0 < poleOrd a b (d' + 2) (ρ (j - 1))) hspos
              have hstep : ρ (j - 1) * s j = ρ j - ρ (j - 2) := by
                have hrj : ρ j = ρ (j - 1) * s j + ρ (j - 2) := by
                  obtain ⟨j', hj'⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
                  have hj1 : j - 1 = j' + 1 := by omega
                  have hj2 : j - 2 = j' := by omega
                  calc ρ j = ρ (j' + 2) := congr_arg ρ hj'
                    _ = ρ (j' + 1) * s (j' + 2) + ρ j' := rfl
                    _ = ρ (j - 1) * s j + ρ (j - 2) := by rw [← hj1, ← hj', ← hj2]
                rw [hrj]; ring
              have hle_max : poleOrd a b (d' + 2) (ρ (j - 1) * s j) ≤ E := by
                rw [hstep]
                exact le_trans (poleOrd_sub_le _ _ _ _ _)
                  (max_le (hEle j (by omega)) (hEle (j - 2) (by omega)))
              omega
            rcases chainQuotes_five_split s hj₀_ge hj₁_ge hj₁_le with
              ⟨pre, mid, suf, hplen, hmlen, hslen, hmget, hsplit⟩
            let L := j₁ - j₀ + 1
            have hmidB : ∃ midB : List (IterPoly R (d' + 3)),
                midB.map (iterToExt a b (d' + 2)) = mid := by
              have hmem : ∀ q ∈ mid,
                  ∃ p : IterPoly R (d' + 3), iterToExt a b (d' + 2) p = q := by
                intro q hq
                rcases List.getElem_of_mem hq with ⟨i, hi, rfl⟩
                have hgi : mid[i] = s (j₁ + 1 - i) := hmget ⟨i, hi⟩
                rw [hgi]
                exact hs_in_B (j₁ + 1 - i) (by omega) (by omega)
              clear hmget hsplit hmlen
              induction mid with
              | nil => exact ⟨[], rfl⟩
              | cons q qs ihq =>
                rcases hmem q (by simp) with ⟨p, rfl⟩
                rcases ihq (fun r hr => hmem r (List.mem_cons_of_mem _ hr)) with ⟨ps, rfl⟩
                exact ⟨p :: ps, rfl⟩
            rcases hmidB with ⟨midB, hmidB_eq⟩
            -- Verify (stepList mid).mulVec ![ρ (j₀ - 1), ρ j₀] = ![ρ j₁, ρ (j₁ + 1)]
            have hmid_vec : (stepList mid).mulVec ![ρ (j₀ - 1), ρ j₀] = ![ρ j₁, ρ (j₁ + 1)] := by
              have hbuild : ∀ t ≤ L,
                  (stepList (mid.drop (L - t))).mulVec ![ρ (j₀ - 1), ρ j₀] =
                    ![ρ (j₀ - 1 + t), ρ (j₀ + t)] := by
                intro t
                induction t with
                | zero =>
                  intro _
                  have hdr : mid.drop L = [] := List.drop_eq_nil_of_le (by omega)
                  simp [hdr, stepList_nil]
                | succ t iht =>
                  intro ht
                  have hlt : L - (t + 1) < mid.length := by omega
                  have hdr : mid.drop (L - (t + 1)) = mid[L - (t + 1)] :: mid.drop (L - t) := by
                    have h1 : L - t = (L - (t + 1)) + 1 := by omega
                    rw [h1, ← List.cons_getElem_drop_succ (h := hlt)]
                  have hval : mid[L - (t + 1)] = s (j₀ + t + 1) := by
                    have hidx : j₁ + 1 - (L - (t + 1)) = j₀ + t + 1 := by
                      change j₁ + 1 - (j₁ - j₀ + 1 - (t + 1)) = j₀ + t + 1
                      omega
                    exact (hmget ⟨L - (t + 1), hlt⟩).trans (congr_arg s hidx)
                  rw [hdr, hval, stepList_cons, ← Matrix.mulVec_mulVec, iht (by omega),
                    stepMat_mulVec]
                  have hi1 : j₀ - 1 + (t + 1) = j₀ + t := by omega
                  have hr : ρ (j₀ + (t + 1)) = ρ (j₀ + t) * s (j₀ + t + 1) + ρ (j₀ - 1 + t) := by
                    have hk : j₀ + (t + 1) = (j₀ - 1 + t) + 2 := by omega
                    have hk1 : (j₀ - 1 + t) + 1 = j₀ + t := by omega
                    have hk2 : (j₀ - 1 + t) + 2 = j₀ + t + 1 := by omega
                    conv_lhs => rw [hk]
                    change ρ ((j₀ - 1 + t) + 1) * s ((j₀ - 1 + t) + 2) + ρ (j₀ - 1 + t) = _
                    rw [hk1, hk2]
                  rw [hi1, hr]
              have hL := hbuild L le_rfl
              simp only [Nat.sub_self, List.drop_zero] at hL
              have hi1 : j₀ - 1 + L = j₁ := by omega
              have hi2 : j₀ + L = j₁ + 1 := by omega
              rwa [hi1, hi2] at hL
            let M : Matrix (Fin 2) (Fin 2) (IterPoly R (d' + 3)) := stepList midB
            have hMmap : M.map (iterToExt a b (d' + 2)) = stepList mid := by
              rw [← hmidB_eq]
              clear hmidB_eq hmid_vec
              induction midB with
              | nil => ext i j; fin_cases i <;> fin_cases j <;> simp [M, stepList_nil]
              | cons p ps ihp =>
                simp only [M, List.map_cons, stepList_cons] at ihp ⊢
                rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
                  RingHom.mapMatrix_apply, ihp]
                congr 1
                ext i j; fin_cases i <;> fin_cases j <;> simp [stepMat]
            have hEnd_lt : poleOrd a b (d' + 2) (ρ (j₁ + 1)) < E := by rwa [hj₁_succ]
            let cPrev := cleared hb (d' + 2) (ρ (j₀ - 1)) hj₀_prev.le
            let cStart := cleared hb (d' + 2) (ρ j₀) hj₀_eq.le
            let cEnd := cleared hb (d' + 2) (ρ (j₁ + 1)) hEnd_lt.le
            have hM11_eq : M 1 0 * cPrev + M 1 1 * cStart = cEnd := by
              apply iterToExt_injective a b (d' + 2)
              simp only [map_add, map_mul, cPrev, cStart, cEnd, iterToExt_cleared]
              have h1 := congr_fun hmid_vec 1
              rw [← hMmap] at h1
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
              rw [← h1]; ring
            have hdvd_prev : univR a b (d' + 3) ∣ cPrev :=
              alpha_dvd_cleared_of_lt hb (d' + 2) (ρ (j₀ - 1)) hj₀_prev
            have hdvd_end : univR a b (d' + 3) ∣ cEnd :=
              alpha_dvd_cleared_of_lt hb (d' + 2) (ρ (j₁ + 1)) hEnd_lt
            have hdvd_prod : univR a b (d' + 3) ∣ M 1 1 * cStart := by
              have : M 1 1 * cStart = cEnd - M 1 0 * cPrev := by linear_combination hM11_eq
              rw [this]
              exact dvd_sub hdvd_end (dvd_mul_of_dvd_right hdvd_prev _)
            have hdvd_M11 : univR a b (d' + 3) ∣ M 1 1 := by
              rcases (univR_prime hab hb (d' + 2)).dvd_or_dvd hdvd_prod with h1 | h2
              · exact h1
              · exact (not_alpha_dvd_cleared hab hb hbu (d' + 2) (ρ j₀) hj₀_eq hEpos h2).elim
            have hΦM11 : (stepList (mid.map Φ)) 1 1 = 0 := by
              have hmapΦ : ∀ xs : List (ExtRing R a b (d' + 2)),
                  (stepList xs).map Φ = stepList (xs.map Φ) := by
                intro xs
                induction xs with
                | nil => ext i j; fin_cases i <;> fin_cases j <;> simp [stepList_nil]
                | cons q qs ihq =>
                  simp only [List.map_cons, stepList_cons, ← RingHom.mapMatrix_apply, map_mul]
                  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ihq]
                  congr 1
                  ext i j; fin_cases i <;> fin_cases j <;> simp [stepMat]
              have h11 : (stepList (mid.map Φ)) 1 1 = Φ (iterToExt a b (d' + 2) (M 1 1)) := by
                rw [← hmapΦ, ← hMmap]; rfl
              rcases hdvd_M11 with ⟨q, hq⟩
              rw [h11, hq, map_mul, map_mul, specHom_alpha, zero_mul]
            have hendΦ : ((stepList (pre.map Φ ++
                (Φ (s (j₁ + 2)) :: (mid.map Φ ++ (Φ (s j₀) :: suf.map Φ))))).mulVec
                ![baseToExt a b d' x, baseToExt a b d' y]) 1 = 0 := by
              have hlist : pre.map Φ ++
                  (Φ (s (j₁ + 2)) :: (mid.map Φ ++ (Φ (s j₀) :: suf.map Φ))) =
                  (chainQuotes s m).map Φ := by
                simp [hsplit]
              have hcqΦ : ∀ k : ℕ, chainQuotes (fun i => Φ (s i)) k =
                  (chainQuotes s k).map Φ := by
                intro k
                induction k with
                | zero => rfl
                | succ k ihk => simp [chainQuotes, ihk]
              rw [hlist, ← hcqΦ m, ← specHom_baseToExt hab hb hbu d' x,
                ← specHom_baseToExt hab hb hbu d' y, stepList_chainQuotes_mulVec]
              simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
              change rem (Φ (baseToExt a b (d' + 2) x)) (Φ (baseToExt a b (d' + 2) y))
                (fun i => Φ (s i)) (m + 1) = 0
              rw [← map_rem, hs, map_zero]
            have hcol := termBy_collapse (pre.map Φ) (mid.map Φ) (suf.map Φ)
              (Φ (s (j₁ + 2))) (Φ (s j₀)) hΦM11 hendΦ
            have hnew_len : (pre.map Φ).length + 1 + (suf.map Φ).length = m - L - 1 := by
              simp only [List.length_map, hplen, hslen]; omega
            rw [hnew_len] at hcol
            have hsub_lt : m - L - 1 < d' + 3 := by omega
            rcases ih d' (by omega) hxy hsub_lt hcol with ⟨m', hm', htb⟩
            exact ⟨m', by omega, htb⟩

end Ext

/-! ### Part 5: Countable directed colimits of rational-unit integral domains -/

section DirLim

def transHom (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1)) :
    ∀ {i j : ℕ}, i ≤ j → G i →+* G j
  | i, 0, h => Nat.eq_zero_of_le_zero h ▸ RingHom.id _
  | i, j + 1, h =>
    if hij : i = j + 1 then hij ▸ RingHom.id _
    else (f j).comp (transHom G f (by omega))

@[simp] lemma transHom_self (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1))
    (i : ℕ) : transHom G f (le_refl i) = RingHom.id (G i) := by
  cases i with
  | zero => rfl
  | succ i => simp [transHom]

lemma transHom_step (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1))
    {i j : ℕ} (h : i ≤ j) :
    transHom G f (Nat.le_succ_of_le h) = (f j).comp (transHom G f h) := by
  have hne : i ≠ j + 1 := by omega
  simp [transHom, hne]

lemma transHom_comp (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1))
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : G i) :
    transHom G f hjk (transHom G f hij x) = transHom G f (le_trans hij hjk) x := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    rfl
  | succ k ihk =>
    by_cases hjk' : j = k + 1
    · subst hjk'; rw [transHom_self]; rfl
    · have hle : j ≤ k := by omega
      rw [transHom_step G f hle, transHom_step G f (le_trans hij hle),
        RingHom.comp_apply, RingHom.comp_apply, ihk hle]

lemma transHom_injective (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1))
    (hf : ∀ i, Function.Injective (f i)) {i j : ℕ} (hij : i ≤ j) :
    Function.Injective (transHom G f hij) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Function.injective_id
  | succ j ihj =>
    by_cases hij' : i = j + 1
    · subst hij'; rw [transHom_self]; exact Function.injective_id
    · have hle : i ≤ j := by omega
      rw [transHom_step G f hle]
      exact (hf j).comp (ihj hle)

def dirSetoid (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1)) :
    Setoid (Σ i : ℕ, G i) where
  r x y := ∃ (k : ℕ) (hx : x.1 ≤ k) (hy : y.1 ≤ k),
    transHom G f hx x.2 = transHom G f hy y.2
  iseqv := by
    refine ⟨fun x => ⟨x.1, le_rfl, le_rfl, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨k, hx, hy, h⟩
      exact ⟨k, hy, hx, h.symm⟩
    · rintro x y z ⟨k₁, hx, hy₁, h₁⟩ ⟨k₂, hy₂, hz, h₂⟩
      refine ⟨max k₁ k₂, le_trans hx (le_max_left _ _), le_trans hz (le_max_right _ _), ?_⟩
      rw [← transHom_comp G f hx (le_max_left k₁ k₂), h₁,
        transHom_comp G f hy₁ (le_max_left k₁ k₂),
        ← transHom_comp G f hy₂ (le_max_right k₁ k₂), h₂,
        transHom_comp G f hz (le_max_right k₁ k₂)]

def DirLim (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1)) : Type :=
  Quotient (dirSetoid G f)

instance instCountableDirLim (G : ℕ → Type) [∀ i, CommRing (G i)] [∀ i, Countable (G i)]
    (f : ∀ i, G i →+* G (i + 1)) : Countable (DirLim G f) :=
  Quotient.countable

def dirAdd {G : ℕ → Type} [∀ i, CommRing (G i)] {f : ∀ i, G i →+* G (i + 1)}
    (x y : Σ i : ℕ, G i) : Σ i : ℕ, G i :=
  ⟨x.1 + y.1, transHom G f (Nat.le_add_right _ _) x.2 + transHom G f (Nat.le_add_left _ _) y.2⟩

def dirMul {G : ℕ → Type} [∀ i, CommRing (G i)] {f : ∀ i, G i →+* G (i + 1)}
    (x y : Σ i : ℕ, G i) : Σ i : ℕ, G i :=
  ⟨x.1 + y.1, transHom G f (Nat.le_add_right _ _) x.2 * transHom G f (Nat.le_add_left _ _) y.2⟩

lemma dirAdd_to (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1))
    (x y : Σ i : ℕ, G i) {k : ℕ} (hxy : (dirAdd (f := f) x y).1 ≤ k) (hx : x.1 ≤ k)
    (hy : y.1 ≤ k) :
    transHom G f hxy (dirAdd (f := f) x y).2 =
      transHom G f hx x.2 + transHom G f hy y.2 :=
  ((transHom G f hxy).map_add _ _).trans
    (congr_arg₂ (· + ·) (transHom_comp G f _ hxy x.2) (transHom_comp G f _ hxy y.2))

lemma dirMul_to (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1))
    (x y : Σ i : ℕ, G i) {k : ℕ} (hxy : (dirMul (f := f) x y).1 ≤ k) (hx : x.1 ≤ k)
    (hy : y.1 ≤ k) :
    transHom G f hxy (dirMul (f := f) x y).2 =
      transHom G f hx x.2 * transHom G f hy y.2 :=
  ((transHom G f hxy).map_mul _ _).trans
    (congr_arg₂ (· * ·) (transHom_comp G f _ hxy x.2) (transHom_comp G f _ hxy y.2))

lemma dirSound (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1))
    (x y : Σ i : ℕ, G i) (k : ℕ) (hx : x.1 ≤ k) (hy : y.1 ≤ k)
    (h : transHom G f hx x.2 = transHom G f hy y.2) :
    (Quotient.mk (dirSetoid G f) x : DirLim G f) = Quotient.mk (dirSetoid G f) y :=
  Quotient.sound ⟨k, hx, hy, h⟩

noncomputable instance instCommRingDirLim (G : ℕ → Type) [∀ i, CommRing (G i)]
    (f : ∀ i, G i →+* G (i + 1)) : CommRing (DirLim G f) where
  zero := Quotient.mk (dirSetoid G f) ⟨0, 0⟩
  one := Quotient.mk (dirSetoid G f) ⟨0, 1⟩
  add := Quotient.map₂ (sa := dirSetoid G f) (sb := dirSetoid G f) (sc := dirSetoid G f) dirAdd
    fun a₁ a₂ ⟨ka, ha₁, ha₂, ha⟩ b₁ b₂ ⟨kb, hb₁, hb₂, hb⟩ => by
      have hL : a₁.1 + b₁.1 ≤ ka + kb := Nat.add_le_add ha₁ hb₁
      have hR : a₂.1 + b₂.1 ≤ ka + kb := Nat.add_le_add ha₂ hb₂
      refine ⟨ka + kb, hL, hR, ?_⟩
      change transHom G f hL
          (transHom G f (Nat.le_add_right a₁.1 b₁.1) a₁.2 +
            transHom G f (Nat.le_add_left b₁.1 a₁.1) b₁.2) =
        transHom G f hR
          (transHom G f (Nat.le_add_right a₂.1 b₂.1) a₂.2 +
            transHom G f (Nat.le_add_left b₂.1 a₂.1) b₂.2)
      rw [map_add, map_add, transHom_comp, transHom_comp, transHom_comp, transHom_comp]
      have h1 : transHom G f (Nat.le_trans ha₁ (Nat.le_add_right ka kb)) a₁.2 =
          transHom G f (Nat.le_trans ha₂ (Nat.le_add_right ka kb)) a₂.2 := by
        rw [← transHom_comp G f ha₁ (Nat.le_add_right ka kb), ha, transHom_comp]
      have h2 : transHom G f (Nat.le_trans hb₁ (Nat.le_add_left kb ka)) b₁.2 =
          transHom G f (Nat.le_trans hb₂ (Nat.le_add_left kb ka)) b₂.2 := by
        rw [← transHom_comp G f hb₁ (Nat.le_add_left kb ka), hb, transHom_comp]
      exact congr_arg₂ (· + ·) h1 h2
  mul := Quotient.map₂ (sa := dirSetoid G f) (sb := dirSetoid G f) (sc := dirSetoid G f) dirMul
    fun a₁ a₂ ⟨ka, ha₁, ha₂, ha⟩ b₁ b₂ ⟨kb, hb₁, hb₂, hb⟩ => by
      have hL : a₁.1 + b₁.1 ≤ ka + kb := Nat.add_le_add ha₁ hb₁
      have hR : a₂.1 + b₂.1 ≤ ka + kb := Nat.add_le_add ha₂ hb₂
      refine ⟨ka + kb, hL, hR, ?_⟩
      change transHom G f hL
          (transHom G f (Nat.le_add_right a₁.1 b₁.1) a₁.2 *
            transHom G f (Nat.le_add_left b₁.1 a₁.1) b₁.2) =
        transHom G f hR
          (transHom G f (Nat.le_add_right a₂.1 b₂.1) a₂.2 *
            transHom G f (Nat.le_add_left b₂.1 a₂.1) b₂.2)
      rw [map_mul, map_mul, transHom_comp, transHom_comp, transHom_comp, transHom_comp]
      have h1 : transHom G f (Nat.le_trans ha₁ (Nat.le_add_right ka kb)) a₁.2 =
          transHom G f (Nat.le_trans ha₂ (Nat.le_add_right ka kb)) a₂.2 := by
        rw [← transHom_comp G f ha₁ (Nat.le_add_right ka kb), ha, transHom_comp]
      have h2 : transHom G f (Nat.le_trans hb₁ (Nat.le_add_left kb ka)) b₁.2 =
          transHom G f (Nat.le_trans hb₂ (Nat.le_add_left kb ka)) b₂.2 := by
        rw [← transHom_comp G f hb₁ (Nat.le_add_left kb ka), hb, transHom_comp]
      exact congr_arg₂ (· * ·) h1 h2
  neg := Quotient.map (sa := dirSetoid G f) (sb := dirSetoid G f) (fun x => ⟨x.1, -x.2⟩)
    fun a₁ a₂ ⟨k, h₁, h₂, h⟩ => ⟨k, h₁, h₂, by simp [h]⟩
  nsmul n x := Quotient.map (sa := dirSetoid G f) (sb := dirSetoid G f) (fun a => ⟨a.1, n • a.2⟩)
    (fun a₁ a₂ ⟨k, h₁, h₂, h⟩ => ⟨k, h₁, h₂, by simp [h]⟩) x
  zsmul n x := Quotient.map (sa := dirSetoid G f) (sb := dirSetoid G f) (fun a => ⟨a.1, n • a.2⟩)
    (fun a₁ a₂ ⟨k, h₁, h₂, h⟩ => ⟨k, h₁, h₂, by simp [h]⟩) x
  npow n x := Quotient.map (sa := dirSetoid G f) (sb := dirSetoid G f) (fun a => ⟨a.1, a.2 ^ n⟩)
    (fun a₁ a₂ ⟨k, h₁, h₂, h⟩ => ⟨k, h₁, h₂, by simp [h]⟩) x
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    let k := x.1 + y.1 + z.1
    have h1 : (dirAdd (f := f) (dirAdd (f := f) x y) z).1 ≤ k := Nat.le_refl k
    have h2 : (dirAdd (f := f) x (dirAdd (f := f) y z)).1 ≤ k :=
      Nat.le_of_eq (Nat.add_assoc x.1 y.1 z.1).symm
    have hxy : (dirAdd (f := f) x y).1 ≤ k := Nat.le_add_right _ _
    have hyz : (dirAdd (f := f) y z).1 ≤ k := by change y.1 + z.1 ≤ k; omega
    have hx : x.1 ≤ k := by omega
    have hy : y.1 ≤ k := by omega
    have hz : z.1 ≤ k := by omega
    exact dirSound G f _ _ k h1 h2
      (((dirAdd_to G f _ z h1 hxy hz).trans
        (congr_arg (· + _) (dirAdd_to G f x y hxy hx hy))).trans
        ((add_assoc _ _ _).trans
          ((dirAdd_to G f x _ h2 hx hyz).trans
            (congr_arg (_ + ·) (dirAdd_to G f y z hyz hy hz))).symm))
  zero_add a := Quotient.inductionOn a fun x =>
    dirSound G f (dirAdd ⟨0, 0⟩ x) x x.1 (Nat.le_of_eq (Nat.zero_add x.1)) (Nat.le_refl _)
      ((dirAdd_to G f ⟨0, 0⟩ x _ (Nat.zero_le x.1) (Nat.le_refl x.1)).trans
        (by rw [map_zero, zero_add]))
  add_zero a := Quotient.inductionOn a fun x =>
    dirSound G f (dirAdd x ⟨0, 0⟩) x x.1 (Nat.le_refl x.1) (Nat.le_refl x.1)
      ((dirAdd_to G f x ⟨0, 0⟩ _ (Nat.le_refl x.1) (Nat.zero_le x.1)).trans
        (by rw [map_zero, add_zero]))
  add_comm a b := Quotient.inductionOn₂ a b fun x y =>
    dirSound G f (dirAdd (f := f) x y) (dirAdd y x) (x.1 + y.1)
      (Nat.le_refl _) (Nat.le_of_eq (Nat.add_comm y.1 x.1))
      ((dirAdd_to G f x y _ (Nat.le_add_right x.1 y.1) (Nat.le_add_left y.1 x.1)).trans
        ((add_comm _ _).trans
          (dirAdd_to G f y x _ (Nat.le_add_left y.1 x.1) (Nat.le_add_right x.1 y.1)).symm))
  neg_add_cancel a := Quotient.inductionOn a fun x =>
    dirSound G f (dirAdd ⟨x.1, -x.2⟩ x) ⟨0, 0⟩ (x.1 + x.1) (Nat.le_refl _) (Nat.zero_le _)
      ((dirAdd_to G f ⟨x.1, -x.2⟩ x _ (Nat.le_add_right x.1 x.1) (Nat.le_add_right x.1 x.1)).trans
        (by rw [map_neg, map_zero, neg_add_cancel]))
  nsmul_zero a := Quotient.inductionOn a fun x =>
    dirSound G f ⟨x.1, (0 : ℕ) • x.2⟩ ⟨0, 0⟩ x.1 (Nat.le_refl _) (Nat.zero_le _) (by simp)
  nsmul_succ n a := Quotient.inductionOn a fun x =>
    dirSound G f ⟨x.1, (n + 1) • x.2⟩ (dirAdd ⟨x.1, n • x.2⟩ x)
      (x.1 + x.1) (Nat.le_add_right x.1 x.1) (Nat.le_refl _)
      ((by rw [succ_nsmul, map_add] :
          transHom G f (Nat.le_add_right x.1 x.1) ((n + 1) • x.2) = _).trans
        (dirAdd_to G f ⟨x.1, n • x.2⟩ x _ (Nat.le_add_right x.1 x.1)
          (Nat.le_add_right x.1 x.1)).symm)
  zsmul_zero' a := Quotient.inductionOn a fun x =>
    dirSound G f ⟨x.1, (0 : ℤ) • x.2⟩ ⟨0, 0⟩ x.1 (Nat.le_refl _) (Nat.zero_le _) (by simp)
  zsmul_succ' n a := Quotient.inductionOn a fun x =>
    dirSound G f ⟨x.1, (↑(n + 1) : ℤ) • x.2⟩ (dirAdd ⟨x.1, (n : ℤ) • x.2⟩ x)
      (x.1 + x.1) (Nat.le_add_right x.1 x.1) (Nat.le_refl _)
      ((by rw [Nat.cast_succ, add_smul, one_smul, map_add] :
          transHom G f (Nat.le_add_right x.1 x.1) ((↑(n + 1) : ℤ) • x.2) = _).trans
        (dirAdd_to G f ⟨x.1, (n : ℤ) • x.2⟩ x _ (Nat.le_add_right x.1 x.1)
          (Nat.le_add_right x.1 x.1)).symm)
  zsmul_neg' n a := Quotient.inductionOn a fun x =>
    dirSound G f ⟨x.1, Int.negSucc n • x.2⟩ ⟨x.1, -((↑(n + 1) : ℤ) • x.2)⟩
      x.1 (Nat.le_refl _) (Nat.le_refl _)
      (congr_arg (transHom G f (Nat.le_refl _)) (SubNegMonoid.zsmul_neg' n x.2))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    let k := x.1 + y.1 + z.1
    have h1 : (dirMul (f := f) (dirMul (f := f) x y) z).1 ≤ k := Nat.le_refl k
    have h2 : (dirMul (f := f) x (dirMul (f := f) y z)).1 ≤ k :=
      Nat.le_of_eq (Nat.add_assoc x.1 y.1 z.1).symm
    have hxy : (dirMul (f := f) x y).1 ≤ k := Nat.le_add_right _ _
    have hyz : (dirMul (f := f) y z).1 ≤ k := by change y.1 + z.1 ≤ k; omega
    have hx : x.1 ≤ k := by omega
    have hy : y.1 ≤ k := by omega
    have hz : z.1 ≤ k := by omega
    exact dirSound G f _ _ k h1 h2
      (((dirMul_to G f _ z h1 hxy hz).trans
        (congr_arg (· * _) (dirMul_to G f x y hxy hx hy))).trans
        ((mul_assoc _ _ _).trans
          ((dirMul_to G f x _ h2 hx hyz).trans
            (congr_arg (_ * ·) (dirMul_to G f y z hyz hy hz))).symm))
  one_mul a := Quotient.inductionOn a fun x =>
    dirSound G f (dirMul ⟨0, 1⟩ x) x x.1 (Nat.le_of_eq (Nat.zero_add x.1)) (Nat.le_refl _)
      ((dirMul_to G f ⟨0, 1⟩ x _ (Nat.zero_le x.1) (Nat.le_refl x.1)).trans
        (by rw [map_one, one_mul]))
  mul_one a := Quotient.inductionOn a fun x =>
    dirSound G f (dirMul x ⟨0, 1⟩) x x.1 (Nat.le_refl x.1) (Nat.le_refl x.1)
      ((dirMul_to G f x ⟨0, 1⟩ _ (Nat.le_refl x.1) (Nat.zero_le x.1)).trans
        (by rw [map_one, mul_one]))
  mul_comm a b := Quotient.inductionOn₂ a b fun x y =>
    dirSound G f (dirMul (f := f) x y) (dirMul y x) (x.1 + y.1)
      (Nat.le_refl _) (Nat.le_of_eq (Nat.add_comm y.1 x.1))
      ((dirMul_to G f x y _ (Nat.le_add_right x.1 y.1) (Nat.le_add_left y.1 x.1)).trans
        ((mul_comm _ _).trans
          (dirMul_to G f y x _ (Nat.le_add_left y.1 x.1) (Nat.le_add_right x.1 y.1)).symm))
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    let k := x.1 + y.1 + (x.1 + z.1)
    have h1 : (dirMul (f :=
      f) x (dirAdd (f := f) y z)).1 ≤ k := by change x.1 + (y.1 + z.1) ≤ k; omega
    have h2 : (dirAdd (f := f) (dirMul (f := f) x y) (dirMul (f := f) x z)).1 ≤ k := Nat.le_refl k
    have hyz : (dirAdd (f := f) y z).1 ≤ k := by change y.1 + z.1 ≤ k; omega
    have hxy : (dirMul (f := f) x y).1 ≤ k := Nat.le_add_right _ _
    have hxz : (dirMul (f := f) x z).1 ≤ k := Nat.le_add_left _ _
    have hx : x.1 ≤ k := by omega
    have hy : y.1 ≤ k := by omega
    have hz : z.1 ≤ k := by omega
    exact dirSound G f _ _ k h1 h2
      (((dirMul_to G f x _ h1 hx hyz).trans
        (congr_arg (_ * ·) (dirAdd_to G f y z hyz hy hz))).trans
        ((mul_add _ _ _).trans
          ((dirAdd_to G f _ _ h2 hxy hxz).trans
            (congr_arg₂ (· + ·) (dirMul_to G f x y hxy hx hy)
              (dirMul_to G f x z hxz hx hz))).symm))
  right_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    let k := x.1 + z.1 + (y.1 + z.1)
    have h1 : (dirMul (f :=
      f) (dirAdd (f := f) x y) z).1 ≤ k := by change x.1 + y.1 + z.1 ≤ k; omega
    have h2 : (dirAdd (f := f) (dirMul (f := f) x z) (dirMul (f := f) y z)).1 ≤ k := Nat.le_refl k
    have hxy : (dirAdd (f := f) x y).1 ≤ k := by change x.1 + y.1 ≤ k; omega
    have hxz : (dirMul (f := f) x z).1 ≤ k := Nat.le_add_right _ _
    have hyz : (dirMul (f := f) y z).1 ≤ k := by change y.1 + z.1 ≤ k; omega
    have hx : x.1 ≤ k := by omega
    have hy : y.1 ≤ k := by omega
    have hz : z.1 ≤ k := by omega
    exact dirSound G f _ _ k h1 h2
      (((dirMul_to G f _ z h1 hxy hz).trans
        (congr_arg (· * _) (dirAdd_to G f x y hxy hx hy))).trans
        ((add_mul _ _ _).trans
          ((dirAdd_to G f _ _ h2 hxz hyz).trans
            (congr_arg₂ (· + ·) (dirMul_to G f x z hxz hx hz)
              (dirMul_to G f y z hyz hy hz))).symm))
  zero_mul a := Quotient.inductionOn a fun x =>
    dirSound G f (dirMul ⟨0, 0⟩ x) ⟨0, 0⟩ x.1
      (Nat.le_of_eq (Nat.zero_add x.1)) (Nat.zero_le x.1)
      ((dirMul_to G f ⟨0, 0⟩ x _ (Nat.zero_le x.1) (Nat.le_refl x.1)).trans
        (by rw [map_zero, zero_mul]))
  mul_zero a := Quotient.inductionOn a fun x =>
    dirSound G f (dirMul x ⟨0, 0⟩) ⟨0, 0⟩ x.1 (Nat.le_refl x.1) (Nat.zero_le x.1)
      ((dirMul_to G f x ⟨0, 0⟩ _ (Nat.le_refl x.1) (Nat.zero_le x.1)).trans
        (by rw [map_zero, mul_zero]))
  npow_zero a := Quotient.inductionOn a fun x =>
    dirSound G f ⟨x.1, x.2 ^ 0⟩ ⟨0, 1⟩ x.1 (Nat.le_refl _) (Nat.zero_le _) (by simp)
  npow_succ n a := Quotient.inductionOn a fun x =>
    dirSound G f ⟨x.1, x.2 ^ (n + 1)⟩ (dirMul ⟨x.1, x.2 ^ n⟩ x)
      (x.1 + x.1) (Nat.le_add_right x.1 x.1) (Nat.le_refl _)
      ((by rw [pow_succ, map_mul] :
          transHom G f (Nat.le_add_right x.1 x.1) (x.2 ^ (n + 1)) = _).trans
        (dirMul_to G f ⟨x.1, x.2 ^ n⟩ x _ (Nat.le_add_right x.1 x.1)
          (Nat.le_add_right x.1 x.1)).symm)

noncomputable def dirOf (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1))
    (i : ℕ) : G i →+* DirLim G f where
  toFun x := Quotient.mk (dirSetoid G f) ⟨i, x⟩
  map_one' := dirSound G f ⟨i, 1⟩ ⟨0, 1⟩ i (Nat.le_refl _) (Nat.zero_le _) (by simp)
  map_mul' x y := dirSound G f ⟨i, x * y⟩ (dirMul (f := f) ⟨i, x⟩ ⟨i, y⟩)
    (i + i) (Nat.le_add_right i i) (Nat.le_refl (i + i))
    (((transHom G f (Nat.le_add_right i i)).map_mul x y).trans
      (dirMul_to G f ⟨i, x⟩ ⟨i, y⟩ _ (Nat.le_add_right i i) (Nat.le_add_right i i)).symm)
  map_zero' := dirSound G f ⟨i, 0⟩ ⟨0, 0⟩ i (Nat.le_refl _) (Nat.zero_le _) (by simp)
  map_add' x y := dirSound G f ⟨i, x + y⟩ (dirAdd (f := f) ⟨i, x⟩ ⟨i, y⟩)
    (i + i) (Nat.le_add_right i i) (Nat.le_refl (i + i))
    (((transHom G f (Nat.le_add_right i i)).map_add x y).trans
      (dirAdd_to G f ⟨i, x⟩ ⟨i, y⟩ _ (Nat.le_add_right i i) (Nat.le_add_right i i)).symm)

lemma dirOf_trans (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1))
    {i j : ℕ} (hij : i ≤ j) (x : G i) :
    dirOf G f j (transHom G f hij x) = dirOf G f i x :=
  Quotient.sound ⟨j, le_rfl, hij, by simp [transHom_self]⟩

lemma dirOf_step (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1))
    (i : ℕ) (x : G i) :
    dirOf G f (i + 1) (f i x) = dirOf G f i x := by
  have := dirOf_trans G f (Nat.le_succ i) x
  simpa [transHom_step G f (le_refl i), transHom_self] using this

lemma dirOf_injective (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1))
    (hf : ∀ i, Function.Injective (f i)) (i : ℕ) :
    Function.Injective (dirOf G f i) := by
  intro x y h
  rcases Quotient.exact h with ⟨k, hx, hy, heq⟩
  exact transHom_injective G f hf hx heq

lemma dirLim_common_stage (G : ℕ → Type) [∀ i, CommRing (G i)] (f : ∀ i, G i →+* G (i + 1)) :
    ∀ (k : ℕ) (v : Fin k → DirLim G f), ∃ (N : ℕ) (w : Fin k → G N),
      ∀ t, dirOf G f N (w t) = v t
  | 0, _ => ⟨0, Fin.elim0, fun t => t.elim0⟩
  | k + 1, v => by
    rcases dirLim_common_stage G f k (fun t => v t.castSucc) with ⟨N₁, w₁, hw₁⟩
    rcases Quotient.exists_rep (v (Fin.last k)) with ⟨⟨N₂, x₂⟩, hx₂⟩
    refine ⟨max N₁ N₂, Fin.snoc (fun t => transHom G f (le_max_left _ _) (w₁ t))
      (transHom G f (le_max_right _ _) x₂), ?_⟩
    intro t
    refine Fin.lastCases ?_ ?_ t
    · simp only [Fin.snoc_last, dirOf_trans]
      exact hx₂
    · intro t'
      simp only [Fin.snoc_castSucc, dirOf_trans]
      exact hw₁ t'

lemma isDomain_dirLim (G : ℕ → Type) [∀ i, CommRing (G i)] [∀ i, IsDomain (G i)]
    (f : ∀ i, G i →+* G (i + 1)) (hf : ∀ i, Function.Injective (f i)) :
    IsDomain (DirLim G f) := by
  have hnt : Nontrivial (DirLim G f) :=
    ⟨⟨dirOf G f 0 0, dirOf G f 0 1, fun h => zero_ne_one (dirOf_injective G f hf 0 h)⟩⟩
  have hnz : NoZeroDivisors (DirLim G f) := ⟨fun {a b} hab => by
    rcases dirLim_common_stage G f 2 ![a, b] with ⟨N, w, hw⟩
    have hw0 : dirOf G f N (w 0) = a := hw 0
    have hw1 : dirOf G f N (w 1) = b := hw 1
    have hmul : dirOf G f N (w 0 * w 1) = dirOf G f N 0 := by
      rw [map_mul, hw0, hw1, map_zero]; exact hab
    rcases mul_eq_zero.mp (dirOf_injective G f hf N hmul) with h0 | h1
    · left; rw [← hw0, h0, map_zero]
    · right; rw [← hw1, h1, map_zero]⟩
  exact @NoZeroDivisors.to_isDomain (DirLim G f) _ hnt hnz

end DirLim

/-! ### Part 6: Iterated colimit construction and proof of `main` -/

structure GoodDom (d : ℕ) where
  R : Type
  instRing : CommRing R
  instDom : IsDomain R
  instAlg : Algebra ℚ R
  instCount : Countable R
  ratUnits : ∀ u : R, @IsUnit R instRing.toMonoid u ↔
    ∃ c : ℚ, c ≠ 0 ∧ u = @algebraMap ℚ R _ instRing.toCommSemiring.toSemiring instAlg c
  aStar : R
  bStar : R
  copStar : @IsCoprime R instRing.toCommSemiring aStar bStar
  noShort : ∀ m < d + 3, ¬ @TermBy R instRing aStar bStar m

instance {d : ℕ} (D : GoodDom d) : CommRing D.R := D.instRing
instance {d : ℕ} (D : GoodDom d) : IsDomain D.R := D.instDom
instance {d : ℕ} (D : GoodDom d) : Algebra ℚ D.R := D.instAlg
instance {d : ℕ} (D : GoodDom d) : Countable D.R := D.instCount

structure GoodStep {d : ℕ} (D : GoodDom d) where
  target : GoodDom d
  hom : D.R →+* target.R
  inj : Function.Injective hom
  map_alg : ∀ c : ℚ, hom (algebraMap ℚ D.R c) = algebraMap ℚ target.R c
  map_a : hom D.aStar = target.aStar
  map_b : hom D.bStar = target.bStar

noncomputable def killPairPkg {d : ℕ} (D : GoodDom d) (a b : D.R) :
    { S : GoodStep D // IsCoprime a b → ∃ m ≤ d + 3, TermBy (S.hom a) (S.hom b) m } := by
  classical
  by_cases hneed : IsCoprime a b ∧ ∀ l ≤ 2, ¬ TermBy a b l
  · rcases hneed with ⟨hab, hno2⟩
    have hb0 : b ≠ 0 := fun hz => hno2 0 (by omega) ((termBy_zero_iff a b).mpr hz)
    have hbu : ¬ IsUnit b := fun hu => hno2 1 (by omega) (termBy_one_of_isUnit a hu)
    refine ⟨
      { target :=
          { R := ExtRing D.R a b d
            instRing := inferInstance
            instDom := inferInstance
            instAlg := inferInstance
            instCount := inferInstance
            ratUnits := hasRatUnits_extRing D.ratUnits hab hb0 hbu d
            aStar := baseToExt a b d D.aStar
            bStar := baseToExt a b d D.bStar
            copStar := D.copStar.map (baseToExt a b d)
            noShort := fun m hm htm => by
              rcases termBy_extRing_lt D.ratUnits hab hb0 hbu d D.copStar hm htm with
                ⟨m', hm', htb⟩
              exact D.noShort m' (by omega) htb }
        hom := baseToExt a b d
        inj := baseToExt_injective a b d
        map_alg := fun _ => rfl
        map_a := rfl
        map_b := rfl },
      fun _ => ⟨d + 3, le_rfl, termBy_extRing hb0 d⟩⟩
  · refine ⟨
      { target := D
        hom := RingHom.id D.R
        inj := Function.injective_id
        map_alg := fun _ => rfl
        map_a := rfl
        map_b := rfl },
      fun hab => ?_⟩
    have hex : ∃ l ≤ 2, TermBy a b l := by
      by_contra h
      exact hneed ⟨hab, fun l hl htb => h ⟨l, hl, htb⟩⟩
    rcases hex with ⟨l, hl, htb⟩
    exact ⟨l, by omega, htb⟩

noncomputable def killPair {d : ℕ} (D : GoodDom d) (a b : D.R) : GoodStep D :=
  (killPairPkg D a b).1

lemma killPair_spec {d : ℕ} (D : GoodDom d) {a b : D.R} (hab : IsCoprime a b) :
    ∃ m ≤ d + 3, TermBy ((killPair D a b).hom a) ((killPair D a b).hom b) m :=
  (killPairPkg D a b).2 hab

noncomputable def colimitGoodDom {d : ℕ} (seq : ℕ → GoodDom d)
    (f : ∀ i, (seq i).R →+* (seq (i + 1)).R)
    (hf_inj : ∀ i, Function.Injective (f i))
    (hf_alg : ∀ i (c : ℚ), f i (algebraMap ℚ (seq i).R c) = algebraMap ℚ (seq (i + 1)).R c)
    (hf_a : ∀ i, f i (seq i).aStar = (seq (i + 1)).aStar)
    (hf_b : ∀ i, f i (seq i).bStar = (seq (i + 1)).bStar) :
    GoodDom d where
  R := DirLim (fun i => (seq i).R) f
  instRing := inferInstance
  instDom := isDomain_dirLim (fun i => (seq i).R) f hf_inj
  instAlg := RingHom.toAlgebra ((dirOf (fun i => (seq i).R) f 0).comp (algebraMap ℚ (seq 0).R))
  instCount := inferInstance
  aStar := dirOf (fun i => (seq i).R) f 0 (seq 0).aStar
  bStar := dirOf (fun i => (seq i).R) f 0 (seq 0).bStar
  copStar := (seq 0).copStar.map (dirOf (fun i => (seq i).R) f 0)
  ratUnits := by
    let algL : Algebra ℚ (DirLim (fun i => (seq i).R) f) :=
      RingHom.toAlgebra ((dirOf (fun i => (seq i).R) f 0).comp (algebraMap ℚ (seq 0).R))
    have htr_alg : ∀ j (c : ℚ),
        transHom (fun i => (seq i).R) f (Nat.zero_le j) (algebraMap ℚ (seq 0).R c) =
          algebraMap ℚ (seq j).R c := by
      intro j c
      induction j with
      | zero => rfl
      | succ j ih => rw [transHom_step _ f (Nat.zero_le j), RingHom.comp_apply, ih, hf_alg]
    intro u
    constructor
    · intro hu
      rcases hu.exists_right_inv with ⟨v, huv⟩
      rcases dirLim_common_stage (fun i => (seq i).R) f 2 ![u, v] with ⟨N, w, hw⟩
      have hw0 : dirOf (fun i => (seq i).R) f N (w 0) = u := hw 0
      have hw1 : dirOf (fun i => (seq i).R) f N (w 1) = v := hw 1
      have h1 : w 0 * w 1 = 1 :=
        dirOf_injective (fun i => (seq i).R) f hf_inj N (by
          rw [map_mul, hw0, hw1, huv, map_one])
      rcases ((seq N).ratUnits (w 0)).mp (IsUnit.of_mul_eq_one _ h1) with ⟨c, hc, hwc⟩
      refine ⟨c, hc, ?_⟩
      rw [← hw0, hwc, ← htr_alg N c, dirOf_trans]
      rfl
    · rintro ⟨c, hc, rfl⟩
      exact (isUnit_iff_ne_zero.mpr hc).map (@algebraMap ℚ _ _ _ algL)
  noShort := by
    have htr_a : ∀ j,
        transHom (fun i => (seq i).R) f (Nat.zero_le j) (seq 0).aStar = (seq j).aStar := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [transHom_step _ f (Nat.zero_le j), RingHom.comp_apply, ih, hf_a]
    have htr_b : ∀ j,
        transHom (fun i => (seq i).R) f (Nat.zero_le j) (seq 0).bStar = (seq j).bStar := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [transHom_step _ f (Nat.zero_le j), RingHom.comp_apply, ih, hf_b]
    intro m hm ⟨s, hs⟩
    rcases dirLim_common_stage (fun i => (seq i).R) f (m + 2) (fun t => s t.val) with ⟨N, w, hw⟩
    let sN : ℕ → (seq N).R := fun i => if h : i < m + 2 then w ⟨i, h⟩ else 0
    have hmap : dirOf (fun i => (seq i).R) f N (rem (seq N).aStar (seq N).bStar sN (m + 1)) =
        rem (dirOf (fun i => (seq i).R) f 0 (seq 0).aStar)
          (dirOf (fun i => (seq i).R) f 0 (seq 0).bStar) s (m + 1) := by
      rw [map_rem, ← htr_a N, ← htr_b N, dirOf_trans, dirOf_trans]
      refine rem_congr _ _ fun i _ hi => ?_
      have hlt : i < m + 2 := by omega
      simp only [sN, dif_pos hlt, hw ⟨i, hlt⟩]
    rw [hs, ← map_zero (dirOf (fun i => (seq i).R) f N)] at hmap
    exact (seq N).noShort m hm
      ⟨sN, dirOf_injective (fun i => (seq i).R) f hf_inj N hmap⟩

noncomputable def killAllPairs {d : ℕ} (D : GoodDom d) :
    { S : GoodStep D // ∀ a b : D.R, IsCoprime a b →
      ∃ m ≤ d + 3, TermBy (S.hom a) (S.hom b) m } := by
  have : Nonempty (D.R × D.R) := ⟨(0, 0)⟩
  have hsurj : ∃ e : ℕ → D.R × D.R, Function.Surjective e := exists_surjective_nat (D.R × D.R)
  let e : ℕ → D.R × D.R := hsurj.choose
  have he : Function.Surjective e := hsurj.choose_spec
  let chain : ∀ _ : ℕ, Σ Di : GoodDom d, D.R →+* Di.R :=
    Nat.rec ⟨D, RingHom.id D.R⟩ fun i cur =>
      let st := killPair cur.1 (cur.2 (e i).1) (cur.2 (e i).2)
      ⟨st.target, st.hom.comp cur.2⟩
  let seq : ℕ → GoodDom d := fun i => (chain i).1
  let st : ∀ i : ℕ, GoodStep (seq i) := fun i =>
    killPair (chain i).1 ((chain i).2 (e i).1) ((chain i).2 (e i).2)
  let f : ∀ i : ℕ, (seq i).R →+* (seq (i + 1)).R := fun i => (st i).hom
  let hf_inj : ∀ i : ℕ, Function.Injective (f i) := fun i => (st i).inj
  let T : GoodDom d := colimitGoodDom seq f hf_inj
    (fun i => (st i).map_alg) (fun i => (st i).map_a) (fun i => (st i).map_b)
  let S : GoodStep D :=
    { target := T
      hom := dirOf (fun j => (seq j).R) f 0
      inj := dirOf_injective (fun j => (seq j).R) f hf_inj 0
      map_alg := fun _ => rfl
      map_a := rfl
      map_b := rfl }
  refine ⟨S, fun a b hab => ?_⟩
  rcases he (a, b) with ⟨i, hi⟩
  have ha : (e i).1 = a := congr_arg Prod.fst hi
  have hb : (e i).2 = b := congr_arg Prod.snd hi
  have hchain : ∀ k (x : D.R), (chain k).2 x =
      transHom (fun j => (seq j).R) f (Nat.zero_le k) x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      have hst := transHom_step (fun j => (seq j).R) f (Nat.zero_le k)
      change f k ((chain k).2 x) = _
      rw [hst, RingHom.comp_apply, ih]
  have hcop_i : IsCoprime ((chain i).2 (e i).1) ((chain i).2 (e i).2) := by
    rw [ha, hb]; exact hab.map (chain i).2
  rcases killPair_spec (chain i).1 hcop_i with ⟨m, hm, htb⟩
  refine ⟨m, hm, ?_⟩
  have hpush := termBy_map (dirOf (fun j => (seq j).R) f (i + 1)) htb
  have hxa : dirOf (fun j => (seq j).R) f (i + 1) ((st i).hom ((chain i).2 (e i).1)) =
      S.hom a := by
    change dirOf (fun j => (seq j).R) f (i + 1) ((chain (i + 1)).2 (e i).1) =
      dirOf (fun j => (seq j).R) f 0 a
    rw [ha, hchain (i + 1) a, dirOf_trans]
  have hxb : dirOf (fun j => (seq j).R) f (i + 1) ((st i).hom ((chain i).2 (e i).2)) =
      S.hom b := by
    change dirOf (fun j => (seq j).R) f (i + 1) ((chain (i + 1)).2 (e i).2) =
      dirOf (fun j => (seq j).R) f 0 b
    rw [hb, hchain (i + 1) b, dirOf_trans]
  rwa [hxa, hxb] at hpush

noncomputable def baseGoodDom (d : ℕ) : GoodDom d where
  R := ℚ[X]
  instRing := inferInstance
  instDom := inferInstance
  instAlg := inferInstance
  instCount := countable_poly ℚ
  ratUnits := hasRatUnits_ratPoly
  aStar := contQ (d + 4)
  bStar := contQ (d + 3)
  copStar := isCoprime_contQ (d + 3)
  noShort := fun _ hm => not_termBy_contQ_lt hm

noncomputable def univSeq (d : ℕ) : ℕ → GoodDom d
  | 0 => baseGoodDom d
  | i + 1 => (killAllPairs (univSeq d i)).1.target

/-- For every `d : ℕ` (setting `n = d + 3 ≥ 3`), constructs a countable `ℚ`-algebra integral
domain with unit group `ℚˣ` in which every comaximal pair has a terminating division chain of
length at most `d + 3`, while `(aStar, bStar)` has no terminating division chain of length
`< d + 3`. -/
noncomputable def universalChainDom (d : ℕ) :
    { D : GoodDom d // ∀ a b : D.R, IsCoprime a b → ∃ m ≤ d + 3, TermBy a b m } := by
  let seq : ℕ → GoodDom d := univSeq d
  let st : ∀ i : ℕ, GoodStep (seq i) := fun i => (killAllPairs (univSeq d i)).1
  let f : ∀ i : ℕ, (seq i).R →+* (seq (i + 1)).R := fun i => (st i).hom
  have hf_inj : ∀ i : ℕ, Function.Injective (f i) := fun i => (st i).inj
  let T : GoodDom d := colimitGoodDom seq f hf_inj
    (fun i => (st i).map_alg) (fun i => (st i).map_a) (fun i => (st i).map_b)
  refine ⟨T, fun a b hab => ?_⟩
  rcases hab with ⟨u, v, huv⟩
  rcases dirLim_common_stage (fun i => (seq i).R) f 4 ![a, b, u, v] with ⟨N, w, hw⟩
  have hwa : dirOf (fun i => (seq i).R) f N (w 0) = a := hw 0
  have hwb : dirOf (fun i => (seq i).R) f N (w 1) = b := hw 1
  have hwu : dirOf (fun i => (seq i).R) f N (w 2) = u := hw 2
  have hwv : dirOf (fun i => (seq i).R) f N (w 3) = v := hw 3
  have hcopN : IsCoprime (w 0) (w 1) := by
    refine ⟨w 2, w 3, dirOf_injective (fun i => (seq i).R) f hf_inj N ?_⟩
    rw [map_add, map_mul, map_mul, map_one, hwa, hwb, hwu, hwv]
    exact huv
  rcases (killAllPairs (seq N)).2 (w 0) (w 1) hcopN with ⟨m, hm, htb⟩
  refine ⟨m, hm, ?_⟩
  have hpush := termBy_map (dirOf (fun i => (seq i).R) f (N + 1)) htb
  change TermBy (dirOf (fun i => (seq i).R) f (N + 1) (f N (w 0)))
    (dirOf (fun i => (seq i).R) f (N + 1) (f N (w 1))) m at hpush
  rw [dirOf_step, dirOf_step, hwa, hwb] at hpush
  exact hpush

theorem exists_domain_of_ge_three (n : ℕ) (hn : 3 ≤ n) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
      (∀ a b : R, IsCoprime a b → ∃ m ≤ n, TermBy a b m) ∧
      (∃ a b : R, IsCoprime a b ∧ ∀ m < n, ¬ TermBy a b m) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 3 := ⟨n - 3, by omega⟩
  rcases universalChainDom d with ⟨D, hD⟩
  exact ⟨D.R, D.instRing, D.instDom, hD, ⟨D.aStar, D.bStar, D.copStar, D.noShort⟩⟩

/-- Stretch any proper terminating chain of length `1 ≤ m ≤ n` for a comaximal pair to a strict
terminating chain of exact length `n` (`r_n = 0` and `r_i ≠ 0` for all `0 ≤ i < n`). -/
lemma stretch_strict_chain {R : Type} [CommRing R] [Nontrivial R] {a b : R}
    (hab : IsCoprime a b) :
    ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
      (∃ s : ℕ → R, rem a b s (m + 1) = 0 ∧ ∀ i < m, rem a b s (i + 1) ≠ 0) →
      ∃ s : ℕ → R, rem a b s (n + 1) = 0 ∧ ∀ i < n, rem a b s (i + 1) ≠ 0 := by
  intro m n hm hmn hex
  induction hmn with
  | refl => exact hex
  | @step k hmk ih =>
    rcases ih with ⟨s, hzero, hnz⟩
    have hk1 : 1 ≤ k := le_trans hm hmk
    have hu : IsUnit (rem a b s k) := isUnit_rem_of_zero hab hzero
    rcases hu.exists_right_inv with ⟨v, hv⟩
    let t : ℕ → R := fun j =>
      if j = k + 1 then v * (1 - rem a b s (k - 1))
      else if j = k + 2 then -rem a b s k
      else s j
    have hagree : ∀ j ≤ k, rem a b t j = rem a b s j := fun j hj =>
      rem_congr a b fun i _ hi => by
        simp only [t, if_neg (by omega : i ≠ k + 1), if_neg (by omega : i ≠ k + 2)]
    have htk1 : rem a b t (k + 1) = 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      change rem a b t (k' + 1) * t (k' + 2) + rem a b t k' = 1
      rw [hagree (k' + 1) le_rfl, hagree k' (by omega)]
      have ht1 : t (k' + 2) = v * (1 - rem a b s k') := if_pos rfl
      rw [ht1, ← mul_assoc, hv, one_mul, sub_add_cancel]
    have htk2 : rem a b t (k + 2) = 0 := by
      change rem a b t (k + 1) * t (k + 2) + rem a b t k = 0
      rw [htk1, hagree k le_rfl, one_mul]
      have ht2 : t (k + 2) = -rem a b s k := by
        have hne : k + 2 ≠ k + 1 := by omega
        simp only [t, if_neg hne, ↓reduceIte]
      rw [ht2, neg_add_cancel]
    refine ⟨t, htk2, fun i hi => ?_⟩
    by_cases hik : i < k
    · rw [hagree (i + 1) (by omega)]; exact hnz i hik
    · obtain rfl : i = k := by omega
      rw [htk1]; exact one_ne_zero

theorem exists_domain_all_pos (n : ℕ) (hn : 1 ≤ n) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
      (∀ a b : R, IsCoprime a b → ∃ m ≤ n, TermBy a b m) ∧
      (∀ a b : R, IsCoprime a b → b ≠ 0 →
        ∃ s : ℕ → R, rem a b s (n + 1) = 0 ∧ ∀ i < n, rem a b s (i + 1) ≠ 0) ∧
      (∃ a b : R, IsCoprime a b ∧ ∀ m < n, ¬ TermBy a b m) := by
  have strict_of_le : ∀ (R : Type) [CommRing R] [IsDomain R],
      (∀ a b : R, IsCoprime a b → ∃ m ≤ n, TermBy a b m) →
      ∀ a b : R, IsCoprime a b → b ≠ 0 →
        ∃ s : ℕ → R, rem a b s (n + 1) = 0 ∧ ∀ i < n, rem a b s (i + 1) ≠ 0 := by
    intro R _ _ hall a b hab hb
    classical
    rcases hall a b hab with ⟨m, hm, htm⟩
    let m₀ := Nat.find (⟨m, htm⟩ : ∃ l, TermBy a b l)
    have hm₀_le : m₀ ≤ n := le_trans (Nat.find_min' _ htm) hm
    rcases Nat.find_spec (⟨m, htm⟩ : ∃ l, TermBy a b l) with ⟨s, hs⟩
    have hm₀_pos : 1 ≤ m₀ := by
      by_contra h0
      have hm0z : m₀ = 0 := by omega
      have hsz : rem a b s (m₀ + 1) = 0 := hs
      rw [hm0z] at hsz
      exact hb hsz
    refine stretch_strict_chain hab hm₀_pos hm₀_le ⟨s, hs, fun i hi hzi => ?_⟩
    exact Nat.find_min (⟨m, htm⟩ : ∃ l, TermBy a b l) hi ⟨s, hzi⟩
  match n with
  | 0 => omega
  | 1 =>
    have hall : ∀ a b : ℚ, IsCoprime a b → ∃ m ≤ 1, TermBy a b m := fun a b _ => by
      by_cases hb : b = 0
      · exact ⟨0, by omega, (termBy_zero_iff a b).mpr hb⟩
      · exact ⟨1, le_rfl, termBy_one_of_isUnit a (isUnit_iff_ne_zero.mpr hb)⟩
    refine ⟨ℚ, inferInstance, inferInstance, hall, strict_of_le ℚ hall,
      ⟨1, 1, isCoprime_one_left, fun m hm htm => ?_⟩⟩
    obtain rfl : m = 0 := by omega
    exact one_ne_zero ((termBy_zero_iff (1 : ℚ) 1).mp htm)
  | 2 =>
    let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
    have : P.IsPrime :=
      Ideal.span_singleton_prime (by omega : (2 : ℤ) ≠ 0) |>.mpr Int.prime_two
    let R := Localization.AtPrime P
    have hall : ∀ a b : R, IsCoprime a b → ∃ m ≤ 2, TermBy a b m := by
      intro a b ⟨u, v, huv⟩
      by_cases hb : IsUnit b
      · exact ⟨1, by omega, termBy_one_of_isUnit a hb⟩
      · have ha : IsUnit a := by
          by_contra hna
          let M : Ideal R := IsLocalRing.maximalIdeal R
          have hma : a ∈ M := hna
          have hmb : b ∈ M := hb
          have h1 : (1 : R) ∈ M := by
            rw [← huv]
            exact M.add_mem (M.mul_mem_left u hma) (M.mul_mem_left v hmb)
          exact h1 isUnit_one
        exact ⟨2, le_rfl, termBy_two_of_isUnit ha b⟩
    have h2mem : (2 : ℤ) ∈ P := Ideal.subset_span rfl
    have h2nu : ¬ IsUnit (algebraMap ℤ R 2) := fun hu =>
      (IsLocalization.AtPrime.isUnit_to_map_iff R P 2).mp hu h2mem
    have h2nz : (algebraMap ℤ R 2) ≠ 0 := fun hz =>
      (by omega : (2 : ℤ) ≠ 0)
        (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors (hz.trans (map_zero _).symm))
    refine ⟨R, inferInstance, inferInstance, hall, strict_of_le R hall,
      ⟨1, algebraMap ℤ R 2, isCoprime_one_left, fun m hm htm => ?_⟩⟩
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · exact h2nz ((termBy_zero_iff _ _).mp htm)
    · rcases htm with ⟨s, hs⟩
      exact h2nu (isUnit_rem_of_zero isCoprime_one_left hs)
  | d + 3 =>
    rcases universalChainDom d with ⟨D, hD⟩
    exact ⟨D.R, D.instRing, D.instDom, hD, strict_of_le D.R hD,
      ⟨D.aStar, D.bStar, D.copStar, D.noShort⟩⟩

end Proof

end OMA.S_mo_390312

/-- Unconditional affirmative solution to MathOverflow 390312 (`OMA.S_mo_390312.main`). -/
theorem OMA.solution : type_of% @OMA.S_mo_390312.main :=
  fun n hn => OMA.S_mo_390312.exists_domain_of_ge_three n (by omega)
