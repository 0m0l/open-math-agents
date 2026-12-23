import OMAStatements.S_arxiv_2610_41155
import Mathlib

namespace ARXIV2610_41155

open scoped BigOperators
open Polynomial

-- === Basic ===

/-!
# Basic q-combinatorics for arXiv:2610.41155

Provides nonnegative integer polynomials, q-integers, q-factorials, q-binomials,
the q-binomial vanishing identity, inversion-count generating functions on
permutations and subsets, and conjugate partition coefficients.
-/



/-- A polynomial over `ℤ` has nonnegative integer coefficients. -/
def NonnegPoly (p : Polynomial ℤ) : Prop :=
  ∀ k : ℕ, 0 ≤ p.coeff k

lemma nonnegPoly_zero : NonnegPoly 0 := by
  intro k; simp

lemma nonnegPoly_one : NonnegPoly 1 := by
  intro k; rw [Polynomial.coeff_one]; split_ifs <;> omega

lemma nonnegPoly_X : NonnegPoly Polynomial.X := by
  intro k; rw [Polynomial.coeff_X]; split_ifs <;> omega

lemma nonnegPoly_C {c : ℤ} (hc : 0 ≤ c) : NonnegPoly (Polynomial.C c) := by
  intro k; rw [Polynomial.coeff_C]; split_ifs <;> omega

lemma nonnegPoly_add {p q : Polynomial ℤ} (hp : NonnegPoly p) (hq : NonnegPoly q) :
    NonnegPoly (p + q) := by
  intro k; rw [Polynomial.coeff_add]; linarith [hp k, hq k]

lemma nonnegPoly_mul {p q : Polynomial ℤ} (hp : NonnegPoly p) (hq : NonnegPoly q) :
    NonnegPoly (p * q) := by
  intro k
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

lemma nonnegPoly_pow {p : Polynomial ℤ} (hp : NonnegPoly p) (n : ℕ) :
    NonnegPoly (p ^ n) := by
  induction n with
  | zero => simpa using nonnegPoly_one
  | succ n ih => rw [pow_succ]; exact nonnegPoly_mul ih hp

lemma nonnegPoly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, NonnegPoly (f i)) : NonnegPoly (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonnegPoly_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact nonnegPoly_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma nonnegPoly_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, NonnegPoly (f i)) : NonnegPoly (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonnegPoly_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact nonnegPoly_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The q-integer `[m]_t = 1 + t + ... + t^(m-1)`. -/
noncomputable def qInt (m : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range m, Polynomial.X ^ k

/-- The q-factorial `[m]_t! = ∏_{j < m} [j + 1]_t`. -/
noncomputable def qFact (m : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range m, qInt (j + 1)

lemma qInt_zero : qInt 0 = 0 := by simp [qInt]

lemma qInt_one : qInt 1 = 1 := by simp [qInt]

lemma qInt_succ (m : ℕ) : qInt (m + 1) = qInt m + Polynomial.X ^ m := by
  simp [qInt, Finset.sum_range_succ]

lemma qInt_add (a b : ℕ) : qInt (a + b) = qInt a + Polynomial.X ^ a * qInt b := by
  induction b with
  | zero => simp [qInt_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, qInt_succ, qInt_succ, ih, mul_add, ← pow_add, add_assoc]

lemma qFact_zero : qFact 0 = 1 := by simp [qFact]

lemma qFact_succ (m : ℕ) : qFact (m + 1) = qFact m * qInt (m + 1) := by
  simp [qFact, Finset.prod_range_succ]

lemma nonnegPoly_qInt (m : ℕ) : NonnegPoly (qInt m) :=
  nonnegPoly_sum _ _ fun _ _ => nonnegPoly_pow nonnegPoly_X _

lemma nonnegPoly_qFact (m : ℕ) : NonnegPoly (qFact m) :=
  nonnegPoly_prod _ _ fun _ _ => nonnegPoly_qInt _

lemma qInt_eval_one (m : ℕ) : (qInt m).eval 1 = m := by
  simp [qInt, Polynomial.eval_finsetSum]

lemma qFact_eval_one (m : ℕ) : (qFact m).eval 1 = m.factorial := by
  induction m with
  | zero => simp [qFact_zero]
  | succ m ih =>
    rw [qFact_succ, Polynomial.eval_mul, ih, qInt_eval_one, Nat.factorial_succ]
    push_cast; ring

lemma qFact_ne_zero (m : ℕ) : qFact m ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  rw [qFact_eval_one, Polynomial.eval_zero] at h1
  have hpos : (0 : ℤ) < (m.factorial : ℤ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  linarith

/-- The Gaussian q-binomial polynomial `qBinom a b`. -/
noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, b + 1 => Polynomial.X ^ (b + 1) * qBinom a (b + 1) + qBinom a b

lemma qBinom_zero_right (a : ℕ) : qBinom a 0 = 1 := by
  cases a <;> rfl

lemma qBinom_zero_succ (b : ℕ) : qBinom 0 (b + 1) = 0 := rfl

lemma qBinom_succ_succ (a b : ℕ) :
    qBinom (a + 1) (b + 1) = Polynomial.X ^ (b + 1) * qBinom a (b + 1) + qBinom a b := rfl

lemma nonnegPoly_qBinom (a b : ℕ) : NonnegPoly (qBinom a b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact nonnegPoly_one
    | succ b => exact nonnegPoly_zero
  | succ a ih =>
    cases b with
    | zero => exact nonnegPoly_one
    | succ b =>
      rw [qBinom_succ_succ]
      exact nonnegPoly_add (nonnegPoly_mul (nonnegPoly_pow nonnegPoly_X _) (ih _)) (ih _)

lemma qBinom_eq_zero_of_lt : ∀ {a b : ℕ}, a < b → qBinom a b = 0
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => by
    rw [qBinom_succ_succ, qBinom_eq_zero_of_lt (by omega), qBinom_eq_zero_of_lt (by omega)]
    ring

lemma qBinom_self : ∀ a : ℕ, qBinom a a = 1
  | 0 => rfl
  | a + 1 => by
    rw [qBinom_succ_succ, qBinom_eq_zero_of_lt (Nat.lt_succ_self a), qBinom_self a]
    ring

lemma qBinom_mul_qFact : ∀ {a b : ℕ}, b ≤ a →
    qBinom a b * qFact b * qFact (a - b) = qFact a
  | a, 0, _ => by simp [qBinom_zero_right, qFact_zero]
  | 0, _ + 1, h => by omega
  | a + 1, b + 1, h => by
    have hba : b ≤ a := by omega
    by_cases hlt : b + 1 ≤ a
    · have hsub : a - b = (a - (b + 1)) + 1 := by omega
      have h1 := qBinom_mul_qFact hlt
      have h2 := qBinom_mul_qFact hba
      rw [qBinom_succ_succ, Nat.succ_sub_succ]
      calc (Polynomial.X ^ (b + 1) * qBinom a (b + 1) + qBinom a b) *
              qFact (b + 1) * qFact (a - b)
          = Polynomial.X ^ (b + 1) * (qBinom a (b + 1) * qFact (b + 1) *
              qFact (a - (b + 1))) * qInt (a - b) +
            (qBinom a b * qFact b * qFact (a - b)) * qInt (b + 1) := by
              rw [hsub, qFact_succ (a - (b + 1)), qFact_succ b]
              have hsub2 : a - (b + 1) + 1 = a - b := hsub.symm
              rw [hsub2]; ring
        _ = qFact a * (qInt (b + 1) + Polynomial.X ^ (b + 1) * qInt (a - b)) := by
              rw [h1, h2]; ring
        _ = qFact a * qInt (a + 1) := by
              rw [← qInt_add, show b + 1 + (a - b) = a + 1 by omega]
        _ = qFact (a + 1) := (qFact_succ a).symm
    · have heq : b = a := by omega
      subst heq
      rw [qBinom_self, Nat.sub_self, qFact_zero]; ring

lemma qBinom_symm {a b : ℕ} (h : b ≤ a) : qBinom a (a - b) = qBinom a b := by
  have h1 := qBinom_mul_qFact h
  have h2 := qBinom_mul_qFact (Nat.sub_le a b)
  rw [Nat.sub_sub_self h] at h2
  have hmul : qBinom a (a - b) * (qFact (a - b) * qFact b) =
      qBinom a b * (qFact (a - b) * qFact b) := by
    calc qBinom a (a - b) * (qFact (a - b) * qFact b)
        = qBinom a (a - b) * qFact (a - b) * qFact b := by ring
      _ = qFact a := h2
      _ = qBinom a b * qFact b * qFact (a - b) := h1.symm
      _ = qBinom a b * (qFact (a - b) * qFact b) := by ring
  exact mul_right_cancel₀ (mul_ne_zero (qFact_ne_zero _) (qFact_ne_zero _)) hmul

lemma qBinom_mul_qBinom {d m k : ℕ} (hk : k ≤ d) :
    qBinom (d + m) (d - k) * qBinom (m + k) k = qBinom (d + m) d * qBinom d k := by
  have h1 := qBinom_mul_qFact (show d - k ≤ d + m by omega)
  have h2 := qBinom_mul_qFact (show k ≤ m + k by omega)
  have h3 := qBinom_mul_qFact (show d ≤ d + m by omega)
  have h4 := qBinom_mul_qFact hk
  rw [show d + m - (d - k) = m + k by omega] at h1
  rw [show m + k - k = m by omega] at h2
  rw [show d + m - d = m by omega] at h3
  have hne : qFact (d - k) * qFact k * qFact m * qFact (m + k) * qFact d ≠ 0 := by
    repeat apply mul_ne_zero
    all_goals exact qFact_ne_zero _
  apply mul_right_cancel₀ hne
  calc qBinom (d + m) (d - k) * qBinom (m + k) k *
        (qFact (d - k) * qFact k * qFact m * qFact (m + k) * qFact d)
      = (qBinom (d + m) (d - k) * qFact (d - k) * qFact (m + k)) *
        (qBinom (m + k) k * qFact k * qFact m) * qFact d := by ring
    _ = qFact (d + m) * qFact (m + k) * qFact d := by rw [h1, h2]
    _ = (qBinom (d + m) d * qFact d * qFact m) *
        (qBinom d k * qFact k * qFact (d - k)) * qFact (m + k) := by rw [h3, h4]; ring
    _ = qBinom (d + m) d * qBinom d k *
        (qFact (d - k) * qFact k * qFact m * qFact (m + k) * qFact d) := by ring

/-- The q-binomial vanishing identity: `∑_{k=0}^d (-1)^(d-k) t^(k(k-1)/2) [d; k]_t = 0` for `d ≥ 1`. -/
lemma qBinom_alt_sum_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range (d + 1),
      (-1 : Polynomial ℤ) ^ (d - k) * Polynomial.X ^ (k * (k - 1) / 2) * qBinom d k = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let g : ℕ → Polynomial ℤ := fun j =>
    (-1 : Polynomial ℤ) ^ (r - j) * Polynomial.X ^ (j * (j + 1) / 2) * qBinom r j
  have hsplit : ∀ k ∈ Finset.range (r + 1 + 1),
      (-1 : Polynomial ℤ) ^ (r + 1 - k) * Polynomial.X ^ (k * (k - 1) / 2) * qBinom (r + 1) k =
        (if k = 0 then 0 else g (k - 1)) - (if k = r + 1 then 0 else g k) := by
    intro k hk
    have hkle : k ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    cases k with
    | zero =>
      simp only [↓reduceIte, zero_sub, qBinom_zero_right, Nat.sub_zero, Nat.zero_mul,
        Nat.zero_div, pow_zero, mul_one, show (0 : ℕ) ≠ r + 1 by omega, g]
      rw [pow_succ]; ring
    | succ j =>
      have hj : j ≤ r := by omega
      by_cases hjr : j = r
      · subst hjr
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero,
          Nat.add_sub_cancel, qBinom_self, Nat.sub_self, pow_zero, one_mul, mul_one, g]
        congr 1; congr 1; ring
      · have hjlt : j < r := by omega
        have h1 : (j + 1) * j / 2 + (j + 1) = (j + 1) * (j + 1 + 1) / 2 := by
          have hmul : (j + 1) * (j + 1 + 1) = (j + 1) * j + 2 * (j + 1) := by ring
          rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        have h2 : r + 1 - (j + 1) = r - j := by omega
        have h3 : r - j = (r - (j + 1)) + 1 := by omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show j + 1 ≠ r + 1 by omega, Nat.add_sub_cancel, qBinom_succ_succ, g]
        rw [h2, mul_add]
        have heq1 : (-1 : Polynomial ℤ) ^ (r - j) * Polynomial.X ^ ((j + 1) * j / 2) *
            (Polynomial.X ^ (j + 1) * qBinom r (j + 1)) =
            -((-1 : Polynomial ℤ) ^ (r - (j + 1)) * Polynomial.X ^ ((j + 1) * (j + 1 + 1) / 2) *
              qBinom r (j + 1)) := by
          rw [h3, pow_succ]
          have hX : (Polynomial.X : Polynomial ℤ) ^ ((j + 1) * j / 2) * Polynomial.X ^ (j + 1) =
              Polynomial.X ^ ((j + 1) * (j + 1 + 1) / 2) := by
            rw [← pow_add, h1]
          calc (-1 : Polynomial ℤ) ^ (r - (j + 1)) * -1 * Polynomial.X ^ ((j + 1) * j / 2) *
                (Polynomial.X ^ (j + 1) * qBinom r (j + 1))
              = -((-1 : Polynomial ℤ) ^ (r - (j + 1)) *
                  (Polynomial.X ^ ((j + 1) * j / 2) * Polynomial.X ^ (j + 1)) *
                  qBinom r (j + 1)) := by ring
            _ = _ := by rw [hX]
        have heq2 : (-1 : Polynomial ℤ) ^ (r - j) * Polynomial.X ^ ((j + 1) * j / 2) * qBinom r j =
            (-1 : Polynomial ℤ) ^ (r - j) * Polynomial.X ^ (j * (j + 1) / 2) * qBinom r j := by
          rw [mul_comm (j + 1) j]
        rw [heq1, heq2]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  have hL : ∑ k ∈ Finset.range (r + 1 + 1), (if k = 0 then (0 : Polynomial ℤ) else g (k - 1)) =
      ∑ j ∈ Finset.range (r + 1), g j := by
    rw [Finset.sum_range_succ']
    simp
  have hR : ∑ k ∈ Finset.range (r + 1 + 1), (if k = r + 1 then (0 : Polynomial ℤ) else g k) =
      ∑ j ∈ Finset.range (r + 1), g j := by
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (by have := Finset.mem_range.mp hj; omega)]
  rw [hL, hR, sub_self]

/-- Inversion count of a permutation of `Fin m`. -/
def invCount {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m =>
    p.1 < p.2 ∧ σ p.2 < σ p.1).card

lemma invCount_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) : invCount σ⁻¹ = invCount σ := by
  unfold invCount
  refine Finset.card_bij (fun p _ => (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (σ⁻¹.injective h.2) (σ⁻¹.injective h.1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    refine ⟨(σ q.2, σ q.1), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hq.2, by simpa using hq.1⟩

/-- Inverse of `k.succAbove` on elements different from `k`. -/
private def predOfNe {m : ℕ} (k x : Fin (m + 1)) (h : x ≠ k) : Fin m :=
  if hlt : x.val < k.val then
    ⟨x.val, by have := k.isLt; omega⟩
  else
    ⟨x.val - 1, by
      have hx : x.val ≠ k.val := fun he => h (Fin.ext he)
      have := x.isLt; omega⟩

private lemma succAbove_predOfNe {m : ℕ} (k x : Fin (m + 1)) (h : x ≠ k) :
    k.succAbove (predOfNe k x h) = x := by
  unfold predOfNe
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt]
    · exact Fin.ext rfl
    · exact hlt
  · have hx : k.val < x.val := by
      have hne : x.val ≠ k.val := fun he => h (Fin.ext he)
      omega
    rw [Fin.succAbove_of_le_castSucc]
    · apply Fin.ext; dsimp [Fin.succ]; omega
    · show k.val ≤ x.val - 1; omega

private lemma predOfNe_succAbove {m : ℕ} (k : Fin (m + 1)) (i : Fin m) :
    predOfNe k (k.succAbove i) (Fin.succAbove_ne k i) = i := by
  apply k.succAbove_right_injective
  exact succAbove_predOfNe k (k.succAbove i) (Fin.succAbove_ne k i)

/-- Order-preserving decomposition `Perm (Fin (m + 1)) ≃ Fin (m + 1) × Perm (Fin m)`. -/
private def orderDecomposePerm (m : ℕ) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun p :=
    { toFun := Fin.cases p.1 (fun i => p.1.succAbove (p.2 i))
      invFun := fun x =>
        if hx : x = p.1 then 0 else (p.2.symm (predOfNe p.1 x hx)).succ
      left_inv := fun i => by
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp only [Fin.cases_succ, Fin.succAbove_ne, ↓reduceDIte, predOfNe_succAbove,
            Equiv.symm_apply_apply]
      right_inv := fun x => by
        by_cases hx : x = p.1
        · simp [hx]
        · simp [hx, succAbove_predOfNe] }
  invFun σ :=
    (σ 0,
      { toFun := fun i => predOfNe (σ 0) (σ i.succ)
          (fun h => Fin.succ_ne_zero i (σ.injective h))
        invFun := fun j =>
          (σ.symm ((σ 0).succAbove j)).pred (fun h => by
            have := congrArg σ h
            simp only [Equiv.apply_symm_apply] at this
            exact Fin.succAbove_ne (σ 0) j this)
        left_inv := fun i => by
          apply Fin.succ_injective
          rw [Fin.succ_pred, succAbove_predOfNe, Equiv.symm_apply_apply]
        right_inv := fun j => by
          simp only [Fin.succ_pred, Equiv.apply_symm_apply, predOfNe_succAbove] })
  left_inv := fun ⟨k, τ⟩ => by
    apply Prod.ext
    · simp
    · ext i; simp [predOfNe_succAbove]
  right_inv := fun σ => by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i; simp [succAbove_predOfNe]

/-- Permutation inversion generating function `∑_{σ ∈ S_m} X^(invCount σ) = [m]_t!`. -/
lemma sum_X_pow_invCount : ∀ m : ℕ,
    ∑ σ : Equiv.Perm (Fin m), Polynomial.X ^ invCount σ = qFact m
  | 0 => by
    simp only [qFact_zero]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
    · simp [invCount]
    · intro σ _ hσ; exact absurd (Subsingleton.elim σ 1) hσ
    · intro h; exact absurd (Finset.mem_univ _) h
  | m + 1 => by
    rw [qFact_succ, ← sum_X_pow_invCount m]
    let e := orderDecomposePerm m
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinv : ∀ (k : Fin (m + 1)) (τ : Equiv.Perm (Fin m)),
        invCount (e (k, τ)) = k.val + invCount τ := by
      intro k τ
      let σ : Equiv.Perm (Fin (m + 1)) := e (k, τ)
      have h0 : σ 0 = k := by simp [σ, e, orderDecomposePerm]
      have hsucc : ∀ i : Fin m, σ i.succ = k.succAbove (τ i) := by
        intro i; simp [σ, e, orderDecomposePerm]
      unfold invCount
      let S := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin (m + 1) × Fin (m + 1) =>
        p.1 < p.2 ∧ σ p.2 < σ p.1
      have hpart : S = S.filter (fun p => p.1 = 0) ∪ S.filter (fun p => p.1 ≠ 0) :=
        (Finset.filter_union_filter_not_eq _ _).symm
      have hdisj : Disjoint (S.filter (fun p => p.1 = 0)) (S.filter (fun p => p.1 ≠ 0)) :=
        Finset.disjoint_filter_filter_not _ _ _
      change S.card = k.val + _
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      congr 1
      · have hcard1 : (S.filter (fun p => p.1 = 0)).card =
            (Finset.univ.filter fun x : Fin (m + 1) => x < k).card := by
          refine Finset.card_bij (fun p _ => σ p.2) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, S] at hp ⊢
            rw [hp.2, h0] at hp
            exact hp.1.2
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_filter, S] at hp₁ hp₂
            exact Prod.ext (hp₁.2.trans hp₂.2.symm) (σ.injective heq)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hne0 : σ.symm x ≠ 0 := by
              intro h
              have : x = k := by rw [← σ.apply_symm_apply x, h, h0]
              exact (ne_of_lt hx) this
            refine ⟨(0, σ.symm x), ?_, σ.apply_symm_apply x⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, S]
            exact ⟨⟨Fin.pos_iff_ne_zero.mpr hne0, by rw [σ.apply_symm_apply, h0]; exact hx⟩, trivial⟩
        rw [hcard1]
        have hlt : (Finset.univ.filter fun x : Fin (m + 1) => x < k).card =
            (Finset.range k.val).card := by
          refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
            exact hx
          · intro x₁ _ x₂ _ h; exact Fin.ext h
          · intro a ha
            have ha' : a < k.val := Finset.mem_range.mp ha
            refine ⟨⟨a, lt_trans ha' k.isLt⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ha'
        rw [hlt, Finset.card_range]
      · refine Finset.card_bij
          (fun p hp => (p.1.pred (by simp only [Finset.mem_filter] at hp; exact hp.2),
            p.2.pred (by
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, S] at hp
              exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hp.1.1)))) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, S] at hp ⊢
          have hp1 : p.1 ≠ 0 := hp.2
          have hp2 : p.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hp.1.1)
          have h1 : p.1.pred hp1 < p.2.pred hp2 := by
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact hp.1.1
          have h2 : τ (p.2.pred hp2) < τ (p.1.pred hp1) := by
            rw [← Fin.succAbove_lt_succAbove_iff (p := k), ← hsucc, ← hsucc,
              Fin.succ_pred, Fin.succ_pred]
            exact hp.1.2
          exact ⟨h1, h2⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Prod.mk.injEq] at heq
          have h1 : p₁.1 = p₂.1 := by
            have := congrArg Fin.succ heq.1
            simpa [Fin.succ_pred] using this
          have h2 : p₁.2 = p₂.2 := by
            have := congrArg Fin.succ heq.2
            simpa [Fin.succ_pred] using this
          exact Prod.ext h1 h2
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
          refine ⟨(q.1.succ, q.2.succ), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, S]
          refine ⟨⟨Fin.succ_lt_succ_iff.mpr hq.1, ?_⟩, Fin.succ_ne_zero _⟩
          rw [hsucc, hsucc]
          exact Fin.succAbove_lt_succAbove_iff.mpr hq.2
    simp_rw [hinv, pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [mul_comm]
    congr 1
    unfold qInt
    exact Fin.sum_univ_eq_sum_range (fun k => Polynomial.X ^ k) (m + 1)

/-- Number of pairs `(i, j)` with `i ∈ B`, `j ∉ B`, and `i < j`. -/
def subsetInv {m : ℕ} (B : Finset (Fin m)) : ℕ :=
  ((B ×ˢ Bᶜ).filter fun p : Fin m × Fin m => p.1 < p.2).card

/-- Subset inversion generating function equals `qBinom m b`. -/
lemma sum_X_pow_subsetInv : ∀ (m b : ℕ),
    ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, Polynomial.X ^ subsetInv B = qBinom m b
  | m, 0 => by
    rw [qBinom_zero_right, Finset.powersetCard_zero, Finset.sum_singleton]
    simp [subsetInv]
  | 0, b + 1 => by
    rw [qBinom_zero_succ]
    have hempty : (Finset.univ : Finset (Fin 0)).powersetCard (b + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro B hB
      have hcard := (Finset.mem_powersetCard.mp hB).2
      have hle : B.card ≤ 0 := by simpa using Finset.card_le_univ B
      omega
    rw [hempty, Finset.sum_empty]
  | m + 1, b + 1 => by
    rw [qBinom_succ_succ, ← sum_X_pow_subsetInv m (b + 1), ← sum_X_pow_subsetInv m b]
    let P := (Finset.univ : Finset (Fin (m + 1))).powersetCard (b + 1)
    let L := Fin.last m
    rw [← Finset.sum_filter_add_sum_filter_not P (fun B => L ∈ B)]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun B _ => (Finset.univ : Finset (Fin m)).filter fun i => i.castSucc ∈ B)
        ?_ ?_ ?_ ?_
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, P] at hB ⊢
        have hcard : ((Finset.univ : Finset (Fin m)).filter fun i => i.castSucc ∈ B).card = B.card := by
          refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective m h
          · intro x hx
            have hxne : x ≠ L := fun h => hB.2 (h ▸ hx)
            refine ⟨x.castPred hxne, ?_, Fin.castSucc_castPred x hxne⟩
            simp [Fin.castSucc_castPred, hx]
        rw [hcard, hB.1]
      · intro B₁ hB₁ B₂ hB₂ heq
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, P] at hB₁ hB₂
        ext x
        by_cases hx : x = L
        · subst hx; simp [hB₁.2, hB₂.2]
        · have hx' : x = (x.castPred hx).castSucc := (Fin.castSucc_castPred x hx).symm
          rw [hx']
          have := Finset.ext_iff.mp heq (x.castPred hx)
          simpa using this
      · intro B' hB'
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hB'
        refine ⟨B'.map Fin.castSuccEmb, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, P,
            Finset.card_map, hB', Finset.mem_map]
          rintro ⟨i, _, hi⟩
          exact Fin.castSucc_ne_last i hi
        · ext i; simp
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, P] at hB
        let B' := (Finset.univ : Finset (Fin m)).filter fun i => i.castSucc ∈ B
        have hinv : subsetInv B = (b + 1) + subsetInv B' := by
          unfold subsetInv
          let S := (B ×ˢ Bᶜ).filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2
          have hpart : S = S.filter (fun p => p.2 = L) ∪ S.filter (fun p => p.2 ≠ L) :=
            (Finset.filter_union_filter_not_eq _ _).symm
          have hdisj : Disjoint (S.filter (fun p => p.2 = L)) (S.filter (fun p => p.2 ≠ L)) :=
            Finset.disjoint_filter_filter_not _ _ _
          change S.card = (b + 1) + _
          rw [hpart, Finset.card_union_of_disjoint hdisj]
          congr 1
          · rw [← hB.1]
            refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_product, S] at hp
              exact hp.1.1.1
            · intro p₁ hp₁ p₂ hp₂ h
              simp only [Finset.mem_filter, S] at hp₁ hp₂
              exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
            · intro x hx
              refine ⟨(x, L), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, S]
              have hne : x ≠ L := fun h => hB.2 (h ▸ hx)
              exact ⟨⟨⟨hx, hB.2⟩, lt_of_le_of_ne (Fin.le_last x) hne⟩, trivial⟩
          · refine Finset.card_bij
              (fun p hp => (p.1.castPred (by
                  simp only [Finset.mem_filter, Finset.mem_product, S] at hp
                  intro h; exact hB.2 (by dsimp only [L]; rw [← h]; exact hp.1.1.1)),
                p.2.castPred (by simp only [Finset.mem_filter] at hp; exact hp.2))) ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, S, B'] at hp ⊢
              refine ⟨⟨⟨Finset.mem_univ _, by simpa [Fin.castSucc_castPred] using hp.1.1.1⟩, ?_⟩, ?_⟩
              · intro hmem; exact hp.1.1.2 (by simpa [Fin.castSucc_castPred] using hmem.2)
              · rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
                exact hp.1.2
            · intro p₁ _ p₂ _ h
              simp only [Prod.mk.injEq] at h
              have h1 : p₁.1 = p₂.1 := by
                have := congrArg Fin.castSucc h.1
                simpa [Fin.castSucc_castPred] using this
              have h2 : p₁.2 = p₂.2 := by
                have := congrArg Fin.castSucc h.2
                simpa [Fin.castSucc_castPred] using this
              exact Prod.ext h1 h2
            · intro q hq
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, B', Finset.mem_univ,
                true_and] at hq
              refine ⟨(q.1.castSucc, q.2.castSucc), ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, S]
              exact ⟨⟨⟨hq.1.1, hq.1.2⟩, Fin.castSucc_lt_castSucc_iff.mpr hq.2⟩, Fin.castSucc_ne_last _⟩
        rw [hinv, pow_add]
    · refine Finset.sum_bij (fun B _ => (Finset.univ : Finset (Fin m)).filter fun i => i.castSucc ∈ B)
        ?_ ?_ ?_ ?_
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, P] at hB ⊢
        have hcard : ((Finset.univ : Finset (Fin m)).filter fun i => i.castSucc ∈ B).card =
            (B.erase L).card := by
          refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective m h
          · intro x hx
            obtain ⟨hne, hxb⟩ := Finset.mem_erase.mp hx
            refine ⟨x.castPred hne, ?_, Fin.castSucc_castPred x hne⟩
            simp [Fin.castSucc_castPred, hxb]
        rw [hcard, Finset.card_erase_of_mem hB.2, hB.1]; omega
      · intro B₁ hB₁ B₂ hB₂ heq
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, P] at hB₁ hB₂
        ext x
        by_cases hx : x = L
        · subst hx; simp [hB₁.2, hB₂.2]
        · have hx' : x = (x.castPred hx).castSucc := (Fin.castSucc_castPred x hx).symm
          rw [hx']
          have := Finset.ext_iff.mp heq (x.castPred hx)
          simpa using this
      · intro B' hB'
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hB'
        refine ⟨insert L (B'.map Fin.castSuccEmb), ?_, ?_⟩
        · have hLnot : L ∉ B'.map Fin.castSuccEmb := by
            simp only [Finset.mem_map]; rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, P,
            Finset.card_insert_of_notMem hLnot, Finset.card_map, hB', Finset.mem_insert_self, and_self]
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_map, Fin.castSuccEmb_apply]
          constructor
          · rintro (h | ⟨j, hj, hji⟩)
            · exact absurd h (Fin.castSucc_ne_last i)
            · exact Fin.castSucc_injective m hji ▸ hj
          · intro hi; exact Or.inr ⟨i, hi, rfl⟩
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, P] at hB
        let B' := (Finset.univ : Finset (Fin m)).filter fun i => i.castSucc ∈ B
        have hinv : subsetInv B = subsetInv B' := by
          unfold subsetInv
          refine Finset.card_bij
            (fun p hp => (p.1.castPred (by
                simp only [Finset.mem_filter, Finset.mem_product] at hp
                exact ne_of_lt (lt_of_lt_of_le hp.2 (Fin.le_last _))),
              p.2.castPred (by
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
                exact fun h => hp.1.2 (h ▸ hB.2)))) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, B'] at hp ⊢
            refine ⟨⟨⟨Finset.mem_univ _, by simpa [Fin.castSucc_castPred] using hp.1.1⟩, ?_⟩, ?_⟩
            · intro hm; exact hp.1.2 (by simpa [Fin.castSucc_castPred] using hm.2)
            · rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
              exact hp.2
          · intro p₁ _ p₂ _ h
            simp only [Prod.mk.injEq] at h
            have h1 : p₁.1 = p₂.1 := by
              have := congrArg Fin.castSucc h.1
              simpa [Fin.castSucc_castPred] using this
            have h2 : p₁.2 = p₂.2 := by
              have := congrArg Fin.castSucc h.2
              simpa [Fin.castSucc_castPred] using this
            exact Prod.ext h1 h2
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, B', Finset.mem_univ,
              true_and] at hq
            refine ⟨(q.1.castSucc, q.2.castSucc), ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
            exact ⟨⟨hq.1.1, hq.1.2⟩, Fin.castSucc_lt_castSucc_iff.mpr hq.2⟩
        rw [hinv]

/-- Transfer `sum_X_pow_invCount` to arbitrary finite subsets `S, T : Finset (Fin n)` of equal size. -/
lemma sum_X_pow_bijInv {n : ℕ} (S T : Finset (Fin n)) (hcard : S.card = T.card) :
    ∑ e : S ≃ T,
      Polynomial.X ^ ((Finset.univ ×ˢ Finset.univ).filter fun p : S × S =>
        p.1 < p.2 ∧ e p.2 < e p.1).card = qFact S.card := by
  let isoS : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let isoT : Fin S.card ≃o T := T.orderIsoOfFin hcard.symm
  let Φ : Equiv.Perm (Fin S.card) ≃ (S ≃ T) :=
    { toFun := fun σ => (isoS.toEquiv.symm.trans σ).trans isoT.toEquiv
      invFun := fun e => (isoS.toEquiv.trans e).trans isoT.toEquiv.symm
      left_inv := fun σ => by ext x; simp
      right_inv := fun e => by ext x; simp }
  rw [← Equiv.sum_comp Φ, ← sum_X_pow_invCount S.card]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  unfold invCount
  refine Finset.card_bij (fun p _ => (isoS.symm p.1, isoS.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Φ] at hp ⊢
    exact ⟨isoS.symm.lt_iff_lt.mpr hp.1, isoT.lt_iff_lt.mp hp.2⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (isoS.symm.injective h.1) (isoS.symm.injective h.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    refine ⟨(isoS q.1, isoS q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Φ]
    exact ⟨isoS.lt_iff_lt.mpr hq.1, by simpa using isoT.lt_iff_lt.mpr hq.2⟩

/-- Transfer `sum_X_pow_subsetInv` to any `L : Finset (Fin n)`. -/
lemma sum_X_pow_finsetSubsetInv {n : ℕ} (L : Finset (Fin n)) (b : ℕ) :
    ∑ B ∈ L.powersetCard b,
      Polynomial.X ^ ((B ×ˢ (L \ B)).filter fun p : Fin n × Fin n => p.1 < p.2).card =
    qBinom L.card b := by
  let iso : Fin L.card ≃o L := L.orderIsoOfFin rfl
  let f : Fin L.card → Fin n := fun i => (iso i).1
  have hf_inj : Function.Injective f := fun i j h => iso.injective (Subtype.ext h)
  rw [← sum_X_pow_subsetInv L.card b]
  refine Finset.sum_bij (fun B _ => (Finset.univ : Finset (Fin L.card)).filter fun i => f i ∈ B)
    ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hBL, hBc⟩ := Finset.mem_powersetCard.mp hB
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← hBc]
    refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact hf_inj h
    · intro x hx
      refine ⟨iso.symm ⟨x, hBL hx⟩, ?_, by simp [f]⟩
      simp [f, hx]
  · intro B₁ hB₁ B₂ hB₂ heq
    obtain ⟨hB₁L, _⟩ := Finset.mem_powersetCard.mp hB₁
    obtain ⟨hB₂L, _⟩ := Finset.mem_powersetCard.mp hB₂
    ext x
    by_cases hxL : x ∈ L
    · have hx : x = f (iso.symm ⟨x, hxL⟩) := by simp [f]
      have hiff := Finset.ext_iff.mp heq (iso.symm ⟨x, hxL⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      simpa [← hx] using hiff
    · exact ⟨fun h => absurd (hB₁L h) hxL, fun h => absurd (hB₂L h) hxL⟩
  · intro B' hB'
    obtain ⟨_, hB'c⟩ := Finset.mem_powersetCard.mp hB'
    refine ⟨B'.map ⟨f, hf_inj⟩, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, by rw [Finset.card_map, hB'c]⟩
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact (iso i).2
    · ext i; simp
  · intro B hB
    obtain ⟨hBL, _⟩ := Finset.mem_powersetCard.mp hB
    congr 1
    let B' := (Finset.univ : Finset (Fin L.card)).filter fun i => f i ∈ B
    unfold subsetInv
    refine Finset.card_bij
      (fun p hp => (iso.symm ⟨p.1, hBL (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
        iso.symm ⟨p.2, (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1⟩))
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_univ,
        true_and, f]
      refine ⟨⟨by simpa using hp.1.1, by simpa using hp.1.2.2⟩, ?_⟩
      exact iso.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hp.2)
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (congrArg Subtype.val (iso.symm.injective h.1))
        (congrArg Subtype.val (iso.symm.injective h.2))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_univ,
        true_and] at hq
      refine ⟨(f q.1, f q.2), ?_, by simp [f]⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
      refine ⟨⟨hq.1.1, (iso q.2).2, hq.1.2⟩, ?_⟩
      exact Subtype.mk_lt_mk.mp (iso.lt_iff_lt.mpr hq.2)

/-- Conjugate partition column length `μ'_c = |{i : μ i ≥ c}|`. -/
def conjPart {n : ℕ} (μ : Fin n → ℕ) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => c ≤ μ i).card

/-- Multiplicity of part `c` in `μ`. -/
def partMult {n : ℕ} (μ : Fin n → ℕ) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => μ i = c).card

lemma conjPart_anti {n : ℕ} (μ : Fin n → ℕ) : Antitone (conjPart μ) := by
  intro a b hab
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

lemma conjPart_eq_partMult_add {n : ℕ} (μ : Fin n → ℕ) (c : ℕ) :
    conjPart μ c = partMult μ c + conjPart μ (c + 1) := by
  unfold conjPart partMult
  have hpart : (Finset.univ.filter fun i : Fin n => c ≤ μ i) =
      (Finset.univ.filter fun i : Fin n => μ i = c) ∪
      (Finset.univ.filter fun i : Fin n => c + 1 ≤ μ i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => μ i = c)
      (Finset.univ.filter fun i : Fin n => c + 1 ≤ μ i) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]

lemma conjPart_zero_of_gt {n : ℕ} (μ : Fin n → ℕ) {c : ℕ} (hc : ∀ i, μ i < c) :
    conjPart μ c = 0 := by
  unfold conjPart
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; exact Nat.not_le.mpr (hc i)

lemma conjPart_mono_part {n : ℕ} {μ lam : Fin n → ℕ} (h : ∀ i, μ i ≤ lam i) (c : ℕ) :
    conjPart μ c ≤ conjPart lam c :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact le_trans hi (h i)

lemma sum_conjPart_eq_sum {n : ℕ} (μ : Fin n → ℕ) (M : ℕ) (hM : ∀ i, μ i ≤ M) :
    ∑ c ∈ Finset.range M, conjPart μ (c + 1) = ∑ i : Fin n, μ i := by
  unfold conjPart
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : (Finset.range M).filter (fun c => c + 1 ≤ μ i) = Finset.range (μ i) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_range]; have := hM i; omega
  calc ∑ c ∈ Finset.range M, (if c + 1 ≤ μ i then 1 else 0)
      = ((Finset.range M).filter (fun c => c + 1 ≤ μ i)).card := by
          rw [Finset.card_filter]
    _ = μ i := by rw [hsub, Finset.card_range]

/-- Vertical strip predicate: `ν i ≤ lam i ≤ ν i + 1` for all `i`. -/
def IsVertStrip {n : ℕ} (ν lam : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, ν i ≤ lam i ∧ lam i ≤ ν i + 1

/-- Vertical-strip Pieri coefficient `ψ'_{lam/ν}(t) = ∏_{c ≥ 1} [m_c(lam); lam'_c - ν'_c]_t`. -/
noncomputable def psiPrime {n : ℕ} (M : ℕ) (ν lam : Fin n → ℕ) : Polynomial ℤ :=
  ∏ c ∈ Finset.range M, qBinom (partMult lam (c + 1)) (conjPart lam (c + 1) - conjPart ν (c + 1))

/-- Konvalinka–Lauve Pieri coefficient `c_{lam, μ}(t)` for `h_r * P_μ(t)`. -/
noncomputable def cCoeff {n : ℕ} (M : ℕ) (lam μ : Fin n → ℕ) : Polynomial ℤ :=
  Polynomial.X ^ (∑ c ∈ Finset.range M,
      (conjPart lam (c + 1) - conjPart μ (c + 1)) *
      (conjPart lam (c + 1) - conjPart μ (c + 1) - 1) / 2) *
  ∏ c ∈ Finset.range M,
    qBinom (conjPart lam (c + 1) - conjPart μ (c + 2))
      (conjPart lam (c + 1) - conjPart μ (c + 1))

lemma nonnegPoly_cCoeff {n : ℕ} (M : ℕ) (lam μ : Fin n → ℕ) :
    NonnegPoly (cCoeff M lam μ) :=
  nonnegPoly_mul (nonnegPoly_pow nonnegPoly_X _)
    (nonnegPoly_prod _ _ fun _ _ => nonnegPoly_qBinom _ _)


-- === HallPoly ===

/-!
# Polynomial Hall–Littlewood Functions and Truncated Kernel for arXiv:2610.41155

Defines the Vandermonde determinant, proves Vandermonde divisibility for alternating
multivariate polynomials, constructs the polynomial Hall–Littlewood functions `hallP`,
the truncated duality kernel `wKernel`, its exact multiplication identities with
`vandermonde` and `hallNum`, and the lexicographic leading-term uniqueness lemma.
-/



/-- Rational functions in `t` over `ℤ`. -/
abbrev CoeffK := FractionRing (Polynomial ℤ)

/-- Multivariate polynomials in `n` variables over `ℤ[t]`. -/
abbrev PolyX (n : ℕ) := MvPolynomial (Fin n) (Polynomial ℤ)

/-- Multivariate polynomials in `n` variables over `Frac(ℤ[t])`. -/
abbrev PolyXK (n : ℕ) := MvPolynomial (Fin n) CoeffK

/-- Canonical embedding `ℤ[t] →+* Frac(ℤ[t])`. -/
noncomputable def toK : Polynomial ℤ →+* CoeffK :=
  algebraMap (Polynomial ℤ) CoeffK

/-- Coefficient map `PolyX n →+* PolyXK n`. -/
noncomputable def mapToK {n : ℕ} : PolyX n →+* PolyXK n :=
  MvPolynomial.map toK

lemma toK_injective : Function.Injective toK :=
  IsFractionRing.injective (Polynomial ℤ) CoeffK

lemma mapToK_injective {n : ℕ} : Function.Injective (@mapToK n) :=
  MvPolynomial.map_injective toK toK_injective

/-- Ordered pairs `(i, j)` with `i < j` in `Fin n`. -/
def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n => p.1 < p.2

/-- The staircase vector `ρ_i = n - 1 - i`. -/
def rho (n : ℕ) (i : Fin n) : ℕ := n - 1 - i.val

/-- The staircase exponent as a `Finsupp`. -/
noncomputable def rhoFinsupp (n : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (rho n)

@[simp] lemma equivFunOnFinite_symm_apply {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (Finsupp.equivFunOnFinite.symm f) i = f i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) i

/-- The Vandermonde determinant `∏_{i < j} (X_i - X_j)` in `PolyX n`. -/
noncomputable def vandermonde (n : ℕ) : PolyX n :=
  ∏ p ∈ upperPairs n, (MvPolynomial.X p.1 - MvPolynomial.X p.2)

/-- Elementary substitution sending `X i ↦ X j` and fixing all other variables. -/
noncomputable def subVar {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R :=
  (MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)
    i (MvPolynomial.X j))).toRingHom

lemma subVar_X {n : ℕ} {R : Type*} [CommRing R] (i j k : Fin n) :
    subVar i j (MvPolynomial.X k : MvPolynomial (Fin n) R) =
      if k = i then MvPolynomial.X j else MvPolynomial.X k := by
  unfold subVar
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Function.update]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- If substituting `X i ↦ X j` kills `p`, then `X i - X j ∣ p`. -/
lemma sub_X_dvd_of_subVar_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (i j : Fin n) (p : MvPolynomial (Fin n) R) (h : subVar i j p = 0) :
    (MvPolynomial.X i - MvPolynomial.X j) ∣ p := by
  let φ : MvPolynomial (Fin n) R →+* Polynomial (MvPolynomial (Fin n) R) :=
    (MvPolynomial.aeval (Function.update
      (fun k : Fin n => Polynomial.C (MvPolynomial.X k : MvPolynomial (Fin n) R))
      i Polynomial.X)).toRingHom
  have hcomp_i : (Polynomial.evalRingHom (MvPolynomial.X i)).comp φ = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ]
    · intro k
      simp only [RingHom.comp_apply, RingHom.id_apply, φ, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_X, Function.update, Polynomial.coe_evalRingHom]
      split_ifs with hk
      · subst hk; simp
      · simp
  have hcomp_j : (Polynomial.evalRingHom (MvPolynomial.X j)).comp φ = subVar i j := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ, subVar]
    · intro k
      simp only [RingHom.comp_apply, φ, subVar, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_X, Function.update, Polynomial.coe_evalRingHom]
      split_ifs <;> simp
  have hroot : Polynomial.IsRoot (φ p) (MvPolynomial.X j) := by
    rw [Polynomial.IsRoot.def]
    have := RingHom.congr_fun hcomp_j p
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom] at this
    rw [this, h]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨Polynomial.eval (MvPolynomial.X i) q, ?_⟩
  have hev := congrArg (Polynomial.evalRingHom (MvPolynomial.X i)) hq
  have hlhs : Polynomial.evalRingHom (MvPolynomial.X i) (φ p) = p := by
    have := RingHom.congr_fun hcomp_i p
    simpa only [RingHom.comp_apply, RingHom.id_apply] using this
  rw [hlhs, map_mul, map_sub] at hev
  simpa using hev

/-- Substituting `X i ↦ X j` kills any polynomial negated by `Equiv.swap i j`. -/
lemma subVar_eq_zero_of_rename_swap {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {i j : Fin n} (p : MvPolynomial (Fin n) R)
    (h : MvPolynomial.rename (Equiv.swap i j) p = -p) :
    subVar i j p = 0 := by
  have hcomp : (subVar i j).comp
      ((MvPolynomial.rename (Equiv.swap i j) : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R).toRingHom) =
      subVar i j := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [subVar]
    · intro k
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, subVar_X]
      by_cases hki : k = i
      · subst hki; simp [Equiv.swap_apply_left]
      · by_cases hkj : k = j
        · subst hkj; simp [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, if_neg hki]
  have h1 : subVar i j p = -subVar i j p := by
    have := congrArg (subVar i j) h
    have hc := RingHom.congr_fun hcomp p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hc
    rw [hc, map_neg] at this
    exact this
  have h2 : (2 : MvPolynomial (Fin n) R) * subVar i j p = 0 := by
    calc (2 : MvPolynomial (Fin n) R) * subVar i j p
        = subVar i j p + subVar i j p := two_mul _
      _ = subVar i j p + -subVar i j p := by nth_rw 2 [h1]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Vandermonde divisibility: any alternating polynomial over a char-0 domain is divisible by `∏_{i<j}(X_i - X_j)`. -/
lemma prod_sub_dvd_of_subVar_eq_zero {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (S : Finset (Fin n × Fin n)) (hS : S ⊆ upperPairs n)
    (p : MvPolynomial (Fin n) R)
    (hkill : ∀ q ∈ S, subVar q.1 q.2 p = 0) :
    (∏ q ∈ S, (MvPolynomial.X q.1 - MvPolynomial.X q.2 : MvPolynomial (Fin n) R)) ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hSsub : S ⊆ upperPairs n := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have ha_up : a ∈ upperPairs n := hS (Finset.mem_insert_self a S)
    have ha_lt : a.1 < a.2 := (Finset.mem_filter.mp ha_up).2
    obtain ⟨q, hq⟩ := ih hSsub fun x hx => hkill x (Finset.mem_insert_of_mem hx)
    have hkill_a : subVar a.1 a.2 p = 0 := hkill a (Finset.mem_insert_self a S)
    rw [hq, map_mul] at hkill_a
    have hprod_ne : subVar a.1 a.2
        (∏ x ∈ S, (MvPolynomial.X x.1 - MvPolynomial.X x.2 : MvPolynomial (Fin n) R)) ≠ 0 := by
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
      have hx_lt : x.1 < x.2 := (Finset.mem_filter.mp (hSsub hx)).2
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      rw [map_sub, subVar_X, subVar_X]
      intro hsub
      have hXeq : (MvPolynomial.X (if x.1 = a.1 then a.2 else x.1) : MvPolynomial (Fin n) R) =
          MvPolynomial.X (if x.2 = a.1 then a.2 else x.2) := by
        split_ifs at hsub ⊢ <;> exact sub_eq_zero.mp hsub
      have hind := MvPolynomial.X_injective hXeq
      split_ifs at hind with h1 h2 h2
      · exact ne_of_lt hx_lt (h1.trans h2.symm)
      · exact hne (Prod.ext h1 hind.symm)
      · exact ne_of_lt (lt_trans hx_lt (h2 ▸ ha_lt)) hind
      · exact ne_of_lt hx_lt hind
    have hq0 : subVar a.1 a.2 q = 0 := (mul_eq_zero.mp hkill_a).resolve_left hprod_ne
    obtain ⟨r, hr⟩ := sub_X_dvd_of_subVar_eq_zero a.1 a.2 q hq0
    refine ⟨r, ?_⟩
    rw [Finset.prod_insert ha, hq, hr]
    ring

lemma vandermonde_ne_zero (n : ℕ) : vandermonde n ≠ 0 := by
  unfold vandermonde
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  intro h
  exact ne_of_lt hlt (MvPolynomial.X_injective (sub_eq_zero.mp h))

/-- Action of any permutation on `vandermonde n` multiplies by `(-1)^(invCount σ)`. -/
lemma vandermonde_rename_invCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (vandermonde n) =
      MvPolynomial.C ((-1 : Polynomial ℤ) ^ invCount σ) * vandermonde n := by
  unfold vandermonde
  rw [map_prod]
  let f : Fin n × Fin n → Fin n × Fin n := fun p =>
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  have hfactor : ∀ p ∈ upperPairs n,
      MvPolynomial.rename σ (MvPolynomial.X p.1 - MvPolynomial.X p.2 : PolyX n) =
        (if σ p.2 < σ p.1 then (-1 : PolyX n) else 1) *
          (MvPolynomial.X (f p).1 - MvPolynomial.X (f p).2) := by
    intro p hp
    have hne : σ p.1 ≠ σ p.2 := fun h => ne_of_lt (Finset.mem_filter.mp hp).2 (σ.injective h)
    rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X]
    dsimp only [f]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_pos hlt, if_neg (not_lt.mpr (le_of_lt hlt)), one_mul]
    · rw [if_neg (not_lt.mpr (le_of_lt hgt)), if_pos hgt]; ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
  congr 1
  · have hsign : (∏ p ∈ upperPairs n, if σ p.2 < σ p.1 then (-1 : PolyX n) else 1) =
        (-1 : PolyX n) ^ ((upperPairs n).filter fun p => σ p.2 < σ p.1).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hsign, map_pow, map_neg, map_one]
    congr 1
    unfold invCount upperPairs
    rw [Finset.filter_filter]
  · refine Finset.prod_bij (fun p _ => f p) ?_ ?_ ?_ ?_
    · intro p hp
      have hne : σ p.1 ≠ σ p.2 := fun h => ne_of_lt (Finset.mem_filter.mp hp).2 (σ.injective h)
      simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, f]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hlt, ↓reduceIte]
      · simp only [not_lt.mpr (le_of_lt hgt), ↓reduceIte, hgt]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      dsimp only [f] at heq
      split_ifs at heq with h1 h2 h2
      · exact Prod.ext (σ.injective (congrArg Prod.fst heq)) (σ.injective (congrArg Prod.snd heq))
      · exfalso
        have e1 : p₁.1 = p₂.2 := σ.injective (congrArg Prod.fst heq)
        have e2 : p₁.2 = p₂.1 := σ.injective (congrArg Prod.snd heq)
        exact absurd (lt_trans hlt₁ (e2 ▸ hlt₂)) (not_lt.mpr (le_of_eq e1.symm))
      · exfalso
        have e1 : p₁.2 = p₂.1 := σ.injective (congrArg Prod.fst heq)
        have e2 : p₁.1 = p₂.2 := σ.injective (congrArg Prod.snd heq)
        exact absurd (lt_trans hlt₁ (e1 ▸ hlt₂)) (not_lt.mpr (le_of_eq e2.symm))
      · exact Prod.ext (σ.injective (congrArg Prod.snd heq)) (σ.injective (congrArg Prod.fst heq))
    · intro q hq
      have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have hne : σ⁻¹ q.1 ≠ σ⁻¹ q.2 := fun h => ne_of_lt hqlt (σ⁻¹.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(σ⁻¹ q.1, σ⁻¹ q.2), ?_, ?_⟩
        · simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact hlt
        · simp [f, hqlt]
      · refine ⟨(σ⁻¹ q.2, σ⁻¹ q.1), ?_, ?_⟩
        · simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact hgt
        · simp [f, not_lt.mpr (le_of_lt hqlt)]
    · intro _ _; rfl

/-- `(-1 : ℤ) ^ invCount σ = Equiv.Perm.sign σ`. -/
lemma neg_one_pow_invCount_eq_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((-1 : ℤ) ^ invCount σ) = (Equiv.Perm.sign σ : ℤ) := by
  have hmul : ∀ τ₁ τ₂ : Equiv.Perm (Fin n),
      ((-1 : ℤ) ^ invCount (τ₁ * τ₂)) = ((-1 : ℤ) ^ invCount τ₁) * ((-1 : ℤ) ^ invCount τ₂) := by
    intro τ₁ τ₂
    have h1 := vandermonde_rename_invCount (τ₁ * τ₂)
    have h2 : MvPolynomial.rename (τ₁ * τ₂) (vandermonde n) =
        MvPolynomial.rename τ₁ (MvPolynomial.rename τ₂ (vandermonde n)) := by
      have hcoe : (⇑(τ₁ * τ₂) : Fin n → Fin n) = ⇑τ₁ ∘ ⇑τ₂ := rfl
      rw [hcoe, ← MvPolynomial.rename_comp_rename]
      rfl
    rw [h2, vandermonde_rename_invCount τ₂, map_mul, MvPolynomial.rename_C,
      vandermonde_rename_invCount τ₁] at h1
    have h3 : MvPolynomial.C ((-1 : Polynomial ℤ) ^ invCount (τ₁ * τ₂)) * vandermonde n =
        MvPolynomial.C ((-1 : Polynomial ℤ) ^ invCount τ₁ * (-1 : Polynomial ℤ) ^ invCount τ₂) *
          vandermonde n := by
      rw [← h1, map_mul, ← mul_assoc, mul_comm (MvPolynomial.C ((-1 : Polynomial ℤ) ^ invCount τ₂))]
    have hC := mul_right_cancel₀ (vandermonde_ne_zero n) h3
    have hP : ((-1 : Polynomial ℤ) ^ invCount (τ₁ * τ₂)) =
        ((-1 : Polynomial ℤ) ^ invCount τ₁ * (-1 : Polynomial ℤ) ^ invCount τ₂) := by
      have := congrArg (MvPolynomial.eval 0) hC
      simpa only [MvPolynomial.eval_C] using this
    have hZ := congrArg (Polynomial.eval 0) hP
    simpa [Polynomial.eval_pow, Polynomial.eval_mul] using hZ
  have hswap : ∀ (i j : Fin n), i ≠ j → ((-1 : ℤ) ^ invCount (Equiv.swap i j)) = -1 := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · rw [Equiv.swap_comm]
      exact this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    -- Compute parity of `invCount (swap i j)` directly: pairs inverted are `(i, j)` plus
    -- `(i, k)` and `(k, j)` for each `k` strictly between `i` and `j`.
    let S := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ Equiv.swap i j p.2 < Equiv.swap i j p.1
    let M := Finset.univ.filter fun k : Fin n => i < k ∧ k < j
    have hS : S = insert (i, j) ((M.image fun k => (i, k)) ∪ (M.image fun k => (k, j))) := by
      ext ⟨a, b⟩
      simp only [S, M, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, hinv⟩
        by_cases ha1 : a = i
        · subst ha1
          by_cases hb2 : b = j
          · exact Or.inl ⟨rfl, hb2⟩
          · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hab) hb2] at hinv
            exact Or.inr (Or.inl ⟨b, ⟨hab, hinv⟩, rfl, rfl⟩)
        · by_cases ha2 : a = j
          · subst ha2
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
              (ne_of_gt (lt_trans hlt hab)) (ne_of_gt hab)] at hinv
            exact absurd (lt_trans hlt hab) (not_lt.mpr (le_of_lt hinv))
          · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2] at hinv
            by_cases hb1 : b = i
            · subst hb1; rw [Equiv.swap_apply_left] at hinv
              exact absurd (lt_trans hab hlt) (not_lt.mpr (le_of_lt hinv))
            · by_cases hb2 : b = j
              · subst hb2; rw [Equiv.swap_apply_right] at hinv
                exact Or.inr (Or.inr ⟨a, ⟨hinv, hab⟩, rfl, rfl⟩)
              · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2] at hinv
                exact absurd hab (not_lt.mpr (le_of_lt hinv))
      · rintro (⟨rfl, rfl⟩ | ⟨k, ⟨hik, hkj⟩, rfl, rfl⟩ | ⟨k, ⟨hik, hkj⟩, rfl, rfl⟩)
        · exact ⟨hlt, by simp [hlt]⟩
        · exact ⟨hik, by rw [Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (ne_of_gt hik) (ne_of_lt hkj)]; exact hkj⟩
        · exact ⟨hkj, by rw [Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (ne_of_gt hik) (ne_of_lt hkj)]; exact hik⟩
    have hdisj : Disjoint (M.image fun k => (i, k)) (M.image fun k => (k, j)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hp2
      have hki : k₂ = i := (Prod.mk.inj heq).1
      exact ne_of_lt (Finset.mem_filter.mp hk₂).2.1 hki.symm
    have hnotmem : (i, j) ∉ (M.image fun k => (i, k)) ∪ (M.image fun k => (k, j)) := by
      simp only [Finset.mem_union, Finset.mem_image, Prod.mk.injEq, not_or]
      constructor
      · rintro ⟨k, hk, _, hkj⟩; exact ne_of_lt (Finset.mem_filter.mp hk).2.2 hkj
      · rintro ⟨k, hk, hki, _⟩; exact ne_of_gt (Finset.mem_filter.mp hk).2.1 hki
    have hcard : invCount (Equiv.swap i j) = 2 * M.card + 1 := by
      change S.card = _
      rw [hS, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
      omega
    rw [hcard, pow_add, pow_mul]
    norm_num
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h0 : invCount (1 : Equiv.Perm (Fin n)) = 0 := by
      unfold invCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨h1, h2⟩
      exact lt_asymm h1 h2
    simp [h0]
  | swap_mul σ x y hxy ih =>
    rw [hmul, hswap x y hxy, ih, map_mul, Equiv.Perm.sign_swap hxy]
    simp

lemma vandermonde_rename {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (vandermonde n) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) * vandermonde n := by
  rw [vandermonde_rename_invCount, ← neg_one_pow_invCount_eq_sign σ]
  simp

/-- The alternating numerator `A_n(part, u)` of `hallLittlewoodP`. -/
noncomputable def hallNum {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) : PolyX n :=
  ∑ σ : Equiv.Perm (Fin n),
    MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) *
    (∏ i : Fin n, MvPolynomial.X (σ i) ^ part i) *
    ∏ p ∈ upperPairs n,
      (MvPolynomial.X (σ p.1) - MvPolynomial.C u * MvPolynomial.X (σ p.2))

lemma hallNum_rename {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (hallNum part u) =
      MvPolynomial.C ((Equiv.Perm.sign τ : ℤ) : Polynomial ℤ) * hallNum part u := by
  unfold hallNum
  rw [map_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hmul_app : ∀ x : Fin n, τ ((Equiv.mulLeft τ⁻¹ σ) x) = σ x := by
    intro x; change (τ * (τ⁻¹ * σ)) x = σ x; simp
  simp only [map_mul, map_prod, map_pow, map_sub,
    MvPolynomial.rename_C, MvPolynomial.rename_X, hmul_app]
  have hsign : ((Equiv.Perm.sign (Equiv.mulLeft τ⁻¹ σ) : ℤ) : Polynomial ℤ) =
      ((Equiv.Perm.sign τ : ℤ) : Polynomial ℤ) * ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) := by
    change ((Equiv.Perm.sign (τ⁻¹ * σ) : ℤ) : Polynomial ℤ) = _
    rw [map_mul, map_inv, Units.val_mul, Int.units_inv_eq_self]
    push_cast; rfl
  rw [hsign, map_mul]
  ring

lemma vandermonde_dvd_hallNum {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) :
    vandermonde n ∣ hallNum part u := by
  apply prod_sub_dvd_of_subVar_eq_zero (upperPairs n) Finset.Subset.rfl
  intro q hq
  have hne : q.1 ≠ q.2 := ne_of_lt (Finset.mem_filter.mp hq).2
  apply subVar_eq_zero_of_rename_swap
  rw [hallNum_rename, Equiv.Perm.sign_swap hne]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_neg, map_one]
  ring

/-- The polynomial Hall–Littlewood numerator divided by Vandermonde: `hallNum = vandermonde * hallPolyInt`. -/
noncomputable def hallPolyInt {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) : PolyX n :=
  Classical.choose (vandermonde_dvd_hallNum part u)

lemma hallNum_eq_vandermonde_mul_hallPolyInt {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) :
    hallNum part u = vandermonde n * hallPolyInt part u :=
  Classical.choose_spec (vandermonde_dvd_hallNum part u)

/-- `hallPolyInt` is symmetric in `X_0, ..., X_{n-1}`. -/
lemma hallPolyInt_rename {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (hallPolyInt part u) = hallPolyInt part u := by
  have h1 := congrArg (MvPolynomial.rename σ) (hallNum_eq_vandermonde_mul_hallPolyInt part u)
  rw [hallNum_rename, map_mul, vandermonde_rename, hallNum_eq_vandermonde_mul_hallPolyInt] at h1
  have h2 : MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) * vandermonde n *
      MvPolynomial.rename σ (hallPolyInt part u) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) * vandermonde n *
      hallPolyInt part u := by
    calc _ = _ := h1.symm
      _ = _ := by ring
  have hne : MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) * vandermonde n ≠ 0 := by
    apply mul_ne_zero _ (vandermonde_ne_zero n)
    intro hC
    have hP : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) = 0 := by
      have := congrArg (MvPolynomial.eval 0) hC
      simpa only [MvPolynomial.eval_C, map_zero] using this
    have hZ := congrArg (Polynomial.eval 0) hP
    simp only [Polynomial.eval_intCast, Polynomial.eval_zero] at hZ
    exact Units.ne_zero _ (Int.cast_eq_zero.mp hZ)
  exact mul_left_cancel₀ hne h2

/-- Multiplicity normalization `v_part(u) = ∏_a [m_a(part)]_u!`. -/
noncomputable def vNorm {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) : Polynomial ℤ :=
  ∏ a ∈ Finset.image part Finset.univ, (qFact (partMult part a)).comp u

lemma vNorm_eq_prod_of_subset {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ)
    (S : Finset ℕ) (hS : Finset.image part Finset.univ ⊆ S) :
    vNorm part u = ∏ a ∈ S, (qFact (partMult part a)).comp u := by
  unfold vNorm
  refine Finset.prod_subset hS fun a _ ha => ?_
  have h0 : partMult part a = 0 := by
    unfold partMult
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hia
    exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hia⟩)
  rw [h0, qFact_zero, Polynomial.one_comp]

lemma vNorm_ne_zero {n : ℕ} (part : Fin n → ℕ) {u : Polynomial ℤ}
    (hu : ∀ m : ℕ, (qFact m).comp u ≠ 0) :
    vNorm part u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => hu _

lemma qFact_comp_X_ne_zero (m : ℕ) : (qFact m).comp Polynomial.X ≠ 0 := by
  rw [Polynomial.comp_X]; exact qFact_ne_zero m

lemma qFact_comp_X_add_one_ne_zero (m : ℕ) : (qFact m).comp (Polynomial.X + 1) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    zero_add, qFact_eval_one, Polynomial.eval_zero] at h0
  have hpos : (0 : ℤ) < (m.factorial : ℤ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  linarith

/-- Normalized polynomial Hall–Littlewood function `P_part(x; u)` in `PolyXK n`. -/
noncomputable def hallP {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) : PolyXK n :=
  (toK (vNorm part u))⁻¹ • mapToK (hallPolyInt part u)

lemma hallP_rename {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (hallP part u) = hallP part u := by
  unfold hallP
  rw [map_smul]
  congr 1
  have hcomm : ((MvPolynomial.rename σ : PolyXK n →ₐ[CoeffK] PolyXK n).toRingHom).comp mapToK =
      mapToK.comp ((MvPolynomial.rename σ : PolyX n →ₐ[Polynomial ℤ] PolyX n).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [mapToK]
    · intro i; simp [mapToK]
  have h := RingHom.congr_fun hcomm (hallPolyInt part u)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [h, hallPolyInt_rename]

lemma vandermonde_mul_hallP {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) :
    mapToK (vandermonde n) * hallP part u =
      (toK (vNorm part u))⁻¹ • mapToK (hallNum part u) := by
  unfold hallP
  rw [hallNum_eq_vandermonde_mul_hallPolyInt, map_mul, mul_smul_comm]

/-- Homogeneity of `vandermonde n` (degree `(upperPairs n).card`). -/
lemma vandermonde_isHomogeneous (n : ℕ) :
    (vandermonde n).IsHomogeneous (upperPairs n).card := by
  unfold vandermonde
  have hprod : ∀ S : Finset (Fin n × Fin n),
      (∏ p ∈ S, (MvPolynomial.X p.1 - MvPolynomial.X p.2 : PolyX n)).IsHomogeneous S.card := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) (Polynomial ℤ)
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, add_comm]
      have h1 : (MvPolynomial.X p.1 - MvPolynomial.X p.2 : PolyX n).IsHomogeneous 1 :=
        (MvPolynomial.isHomogeneous_X (Polynomial ℤ) p.1).sub
          (MvPolynomial.isHomogeneous_X (Polynomial ℤ) p.2)
      exact h1.mul ih
  exact hprod (upperPairs n)

/-- Homogeneity of `hallNum part u` (degree `∑ i, part i + (upperPairs n).card`). -/
lemma hallNum_isHomogeneous {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) :
    (hallNum part u).IsHomogeneous ((∑ i : Fin n, part i) + (upperPairs n).card) := by
  unfold hallNum
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hC : (MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) : PolyX n).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hmon : (∏ i : Fin n, (MvPolynomial.X (σ i) : PolyX n) ^ part i).IsHomogeneous
      (∑ i : Fin n, part i) := by
    have hprod : ∀ S : Finset (Fin n),
        (∏ i ∈ S, (MvPolynomial.X (σ i) : PolyX n) ^ part i).IsHomogeneous (∑ i ∈ S, part i) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) (Polynomial ℤ)
      | @insert i S hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        have hpow : ((MvPolynomial.X (σ i) : PolyX n) ^ part i).IsHomogeneous (part i) := by
          simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℤ) (σ i)).pow (part i)
        exact hpow.mul ih
    exact hprod Finset.univ
  have hfac : (∏ p ∈ upperPairs n,
      (MvPolynomial.X (σ p.1) - MvPolynomial.C u * MvPolynomial.X (σ p.2) : PolyX n)).IsHomogeneous
      (upperPairs n).card := by
    have hprod : ∀ S : Finset (Fin n × Fin n),
        (∏ p ∈ S, (MvPolynomial.X (σ p.1) - MvPolynomial.C u * MvPolynomial.X (σ p.2) : PolyX n)).IsHomogeneous
          S.card := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) (Polynomial ℤ)
      | @insert p S hp ih =>
        rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, add_comm]
        have h1 : (MvPolynomial.X (σ p.1) - MvPolynomial.C u * MvPolynomial.X (σ p.2) : PolyX n).IsHomogeneous 1 := by
          refine (MvPolynomial.isHomogeneous_X (Polynomial ℤ) (σ p.1)).sub ?_
          simpa using (MvPolynomial.isHomogeneous_C (Fin n) u).mul
            (MvPolynomial.isHomogeneous_X (Polynomial ℤ) (σ p.2))
        exact h1.mul ih
    exact hprod (upperPairs n)
  have h12 := hC.mul hmon
  rw [zero_add] at h12
  exact h12.mul hfac

/-- If `f` is homogeneous of degree `a`, `f ≠ 0`, and `f * g` is homogeneous of degree `a + b`,
then `g` is homogeneous of degree `b`. -/
lemma isHomogeneous_of_mul {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {f g : MvPolynomial (Fin n) R} {a b : ℕ}
    (hf : f.IsHomogeneous a) (hf0 : f ≠ 0) (hfg : (f * g).IsHomogeneous (a + b)) :
    g.IsHomogeneous b := by
  intro d hd
  by_contra hne
  let k := Finsupp.degree d
  have hdeg_eq : ∀ e : Fin n →₀ ℕ, Finsupp.degree e = (Finsupp.weight (1 : Fin n → ℕ)) e := by
    intro e; rw [Finsupp.degree_eq_weight_one]; rfl
  have hkne : k ≠ b := by rw [← hdeg_eq d] at hne; exact hne
  let gk := MvPolynomial.homogeneousComponent k g
  have hgk_ne : gk ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.coeff d) h0
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at this
    exact hd this
  have hprod_ne : f * gk ≠ 0 := mul_ne_zero hf0 hgk_ne
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  have he_nz : (f * gk).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have hprod_hom : (f * gk).IsHomogeneous (a + k) :=
    hf.mul (MvPolynomial.homogeneousComponent_isHomogeneous k g)
  have he_deg : Finsupp.degree e = a + k := by
    rw [hdeg_eq]; exact hprod_hom he_nz
  have hcoeff_eq : (f * gk).coeff e = (f * g).coeff e := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hfx : f.coeff x.1 = 0
    · rw [hfx, zero_mul, zero_mul]
    · have hx1 : Finsupp.degree x.1 = a := by rw [hdeg_eq]; exact hf hfx
      have hx2 : Finsupp.degree x.2 = k := by
        have hadd : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree e := by
          rw [← map_add, hsum]
        omega
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos hx2]
  have hfg0 : (f * g).coeff e = 0 := by
    by_contra hnz
    have := hfg hnz
    rw [← hdeg_eq, he_deg] at this
    omega
  rw [hcoeff_eq, hfg0] at he_nz
  exact he_nz rfl

lemma hallPolyInt_isHomogeneous {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) :
    (hallPolyInt part u).IsHomogeneous (∑ i : Fin n, part i) := by
  apply isHomogeneous_of_mul (vandermonde_isHomogeneous n) (vandermonde_ne_zero n)
  rw [← hallNum_eq_vandermonde_mul_hallPolyInt, add_comm]
  exact hallNum_isHomogeneous part u

lemma hallP_isHomogeneous {n : ℕ} (part : Fin n → ℕ) (u : Polynomial ℤ) :
    (hallP part u).IsHomogeneous (∑ i : Fin n, part i) := by
  unfold hallP mapToK
  have h1 : (MvPolynomial.map toK (hallPolyInt part u)).IsHomogeneous (∑ i : Fin n, part i) :=
    (hallPolyInt_isHomogeneous part u).map toK
  intro d hd
  rw [MvPolynomial.coeff_smul] at hd
  exact h1 (right_ne_zero_of_smul hd)

/-- The truncated duality kernel `W_M(u) = ∏_{i < j} ∑_{k=0}^M u^k X_i^(M-k) X_j^k`. -/
noncomputable def wKernel (n M : ℕ) (u : Polynomial ℤ) : PolyX n :=
  ∏ p ∈ upperPairs n, ∑ k ∈ Finset.range (M + 1),
    MvPolynomial.C (u ^ k) * MvPolynomial.X p.1 ^ (M - k) * MvPolynomial.X p.2 ^ k

/-- Raising-operator weight `β(u, 0) = 1`, `β(u, c + 1) = u^c * (u - 1)`. -/
noncomputable def betaPoly (u : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | c + 1 => u ^ c * (u - 1)

/-- Extended factor coefficient for `(X_i - X_j) * ∑_{k=0}^M u^k X_i^(M-k) X_j^k`. -/
noncomputable def betaExt (u : Polynomial ℤ) (M k : ℕ) : Polynomial ℤ :=
  if k ≤ M then betaPoly u k else -u ^ M

/-- Factor identity `(X_i - X_j) * ∑_{k=0}^M u^k X_i^(M-k) X_j^k = ∑_{k=0}^{M+1} betaExt u M k X_i^(M+1-k) X_j^k`. -/
lemma sub_mul_wFactor {n : ℕ} (M : ℕ) (u : Polynomial ℤ) (i j : Fin n) :
    (MvPolynomial.X i - MvPolynomial.X j : PolyX n) *
      (∑ k ∈ Finset.range (M + 1),
        MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ k) =
    ∑ k ∈ Finset.range (M + 2),
      MvPolynomial.C (betaExt u M k) * MvPolynomial.X i ^ (M + 1 - k) * MvPolynomial.X j ^ k := by
  rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
  have h1 : (∑ k ∈ Finset.range (M + 1),
      MvPolynomial.X i * (MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ k)) =
      ∑ k ∈ Finset.range (M + 1),
        MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M + 1 - k) * MvPolynomial.X j ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show M + 1 - k = (M - k) + 1 by omega, pow_succ]
    ring
  have h2 : (∑ k ∈ Finset.range (M + 1),
      MvPolynomial.X j * (MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ k)) =
      ∑ k ∈ Finset.range (M + 1),
        MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring
  rw [h1, h2]
  -- Split LHS sums at `k = 0` and `k = M`, and RHS at `k = 0` and `k = M + 1`.
  rw [Finset.sum_range_succ' (f := fun k => MvPolynomial.C (u ^ k) *
      MvPolynomial.X i ^ (M + 1 - k) * MvPolynomial.X j ^ k)]
  rw [Finset.sum_range_succ (f := fun k => MvPolynomial.C (u ^ k) *
      MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ (k + 1))]
  rw [Finset.sum_range_succ' (f := fun k => MvPolynomial.C (betaExt u M k) *
      MvPolynomial.X i ^ (M + 1 - k) * MvPolynomial.X j ^ k)]
  rw [Finset.sum_range_succ (f := fun k => MvPolynomial.C (betaExt u M (k + 1)) *
      MvPolynomial.X i ^ (M + 1 - (k + 1)) * MvPolynomial.X j ^ (k + 1))]
  have hmid : (∑ k ∈ Finset.range M,
        MvPolynomial.C (u ^ (k + 1)) * MvPolynomial.X i ^ (M + 1 - (k + 1)) * MvPolynomial.X j ^ (k + 1)) -
      (∑ k ∈ Finset.range M,
        MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ (k + 1)) =
      ∑ k ∈ Finset.range M,
        MvPolynomial.C (betaExt u M (k + 1)) * MvPolynomial.X i ^ (M + 1 - (k + 1)) *
          MvPolynomial.X j ^ (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < M := Finset.mem_range.mp hk
    rw [show M + 1 - (k + 1) = M - k by omega]
    unfold betaExt
    rw [if_pos (by omega : k + 1 ≤ M)]
    simp only [betaPoly, pow_succ, mul_sub, mul_one, map_sub, map_mul]
    ring
  have h0 : betaExt u M 0 = 1 := by simp [betaExt, betaPoly]
  have hlast : betaExt u M (M + 1) = -u ^ M := by simp [betaExt]
  rw [h0, hlast, Nat.sub_zero, Nat.sub_self, pow_zero, map_one, map_neg]
  have heq_last : M + 1 - (M + 1) = 0 := Nat.sub_self _
  rw [heq_last, pow_zero]
  linear_combination hmid

lemma vandermonde_mul_wKernel (n M : ℕ) (u : Polynomial ℤ) :
    vandermonde n * wKernel n M u =
      ∏ p ∈ upperPairs n, ∑ k ∈ Finset.range (M + 2),
        MvPolynomial.C (betaExt u M k) * MvPolynomial.X p.1 ^ (M + 1 - k) * MvPolynomial.X p.2 ^ k := by
  unfold vandermonde wKernel
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => sub_mul_wFactor M u p.1 p.2

/-- Factor coefficient in `hallNum * wKernel` for a pair `p ∈ upperPairs n` under `σ`. -/
noncomputable def rhsCoeff {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Polynomial ℤ) (M : ℕ)
    (p : Fin n × Fin n) (r : ℕ) : Polynomial ℤ :=
  if σ⁻¹ p.1 < σ⁻¹ p.2 then
    if r = 0 then 1 else if r = M + 1 then -(u ^ (M + 1)) else 0
  else
    if r = 0 then u else if r ≤ M then u ^ (r - 1) * (u ^ 2 - 1) else -(u ^ M)

lemma noninv_mul_wFactor {n : ℕ} (M : ℕ) (u : Polynomial ℤ) (i j : Fin n) :
    (MvPolynomial.X i - MvPolynomial.C u * MvPolynomial.X j : PolyX n) *
      (∑ k ∈ Finset.range (M + 1),
        MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ k) =
    MvPolynomial.X i ^ (M + 1) - MvPolynomial.C (u ^ (M + 1)) * MvPolynomial.X j ^ (M + 1) := by
  rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
  have h1 : (∑ k ∈ Finset.range (M + 1),
      MvPolynomial.X i * (MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ k)) =
      ∑ k ∈ Finset.range (M + 1),
        MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M + 1 - k) * MvPolynomial.X j ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show M + 1 - k = (M - k) + 1 by omega, pow_succ]
    ring
  have h2 : (∑ k ∈ Finset.range (M + 1),
      MvPolynomial.C u * MvPolynomial.X j *
        (MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ k)) =
      ∑ k ∈ Finset.range (M + 1),
        MvPolynomial.C (u ^ (k + 1)) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ, pow_succ, map_mul]; ring
  rw [h1, h2,
    Finset.sum_range_succ' (f := fun k => MvPolynomial.C (u ^ k) *
      MvPolynomial.X i ^ (M + 1 - k) * MvPolynomial.X j ^ k),
    Finset.sum_range_succ (f := fun k => MvPolynomial.C (u ^ (k + 1)) *
      MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ (k + 1))]
  have hcancel : (∑ k ∈ Finset.range M,
      MvPolynomial.C (u ^ (k + 1)) * MvPolynomial.X i ^ (M + 1 - (k + 1)) * MvPolynomial.X j ^ (k + 1)) =
      ∑ k ∈ Finset.range M,
      MvPolynomial.C (u ^ (k + 1)) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show M + 1 - (k + 1) = M - k by omega]
  rw [hcancel, Nat.sub_zero, Nat.sub_self, pow_zero, pow_zero, map_one]
  ring

lemma inv_mul_wFactor {n : ℕ} (M : ℕ) (u : Polynomial ℤ) (i j : Fin n) :
    (MvPolynomial.C u * MvPolynomial.X i - MvPolynomial.X j : PolyX n) *
      (∑ k ∈ Finset.range (M + 1),
        MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ k) =
    ∑ r ∈ Finset.range (M + 2),
      MvPolynomial.C (if r = 0 then u else if r ≤ M then u ^ (r - 1) * (u ^ 2 - 1) else -(u ^ M)) *
        MvPolynomial.X i ^ (M + 1 - r) * MvPolynomial.X j ^ r := by
  rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
  have h1 : (∑ k ∈ Finset.range (M + 1),
      MvPolynomial.C u * MvPolynomial.X i *
        (MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ k)) =
      ∑ k ∈ Finset.range (M + 1),
        MvPolynomial.C (u ^ (k + 1)) * MvPolynomial.X i ^ (M + 1 - k) * MvPolynomial.X j ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show M + 1 - k = (M - k) + 1 by omega, pow_succ, pow_succ, map_mul]
    ring
  have h2 : (∑ k ∈ Finset.range (M + 1),
      MvPolynomial.X j * (MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ k)) =
      ∑ k ∈ Finset.range (M + 1),
        MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring
  rw [h1, h2,
    Finset.sum_range_succ' (f := fun k => MvPolynomial.C (u ^ (k + 1)) *
      MvPolynomial.X i ^ (M + 1 - k) * MvPolynomial.X j ^ k),
    Finset.sum_range_succ (f := fun k => MvPolynomial.C (u ^ k) *
      MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ (k + 1)),
    Finset.sum_range_succ' (f := fun r =>
      MvPolynomial.C (if r = 0 then u else if r ≤ M then u ^ (r - 1) * (u ^ 2 - 1) else -(u ^ M)) *
        MvPolynomial.X i ^ (M + 1 - r) * MvPolynomial.X j ^ r),
    Finset.sum_range_succ (f := fun k =>
      MvPolynomial.C (if k + 1 = 0 then u else if k + 1 ≤ M then u ^ (k + 1 - 1) * (u ^ 2 - 1) else -(u ^ M)) *
        MvPolynomial.X i ^ (M + 1 - (k + 1)) * MvPolynomial.X j ^ (k + 1))]
  have hmid : (∑ k ∈ Finset.range M,
        MvPolynomial.C (u ^ (k + 1 + 1)) * MvPolynomial.X i ^ (M + 1 - (k + 1)) * MvPolynomial.X j ^ (k + 1)) -
      (∑ k ∈ Finset.range M,
        MvPolynomial.C (u ^ k) * MvPolynomial.X i ^ (M - k) * MvPolynomial.X j ^ (k + 1)) =
      ∑ k ∈ Finset.range M,
        MvPolynomial.C (if k + 1 ≤ M then u ^ (k + 1 - 1) * (u ^ 2 - 1) else -(u ^ M)) *
          MvPolynomial.X i ^ (M + 1 - (k + 1)) * MvPolynomial.X j ^ (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < M := Finset.mem_range.mp hk
    rw [if_pos (by omega : k + 1 ≤ M),
      show k + 1 - 1 = k by omega, show M + 1 - (k + 1) = M - k by omega]
    have hp : u ^ (k + 1 + 1) = u ^ k * u ^ 2 := by rw [← pow_add]
    rw [hp, mul_sub, mul_one, map_sub, map_mul]
    ring
  simp only [↓reduceIte, Nat.sub_zero, Nat.sub_self, pow_zero, zero_add, pow_one,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, show ¬ (M + 1 ≤ M) by omega,
    show M + 1 - (M + 1) = 0 by omega, map_neg]
  linear_combination hmid

/-- Exact expansion of `hallNum part u * wKernel n M u`. -/
lemma hallNum_mul_wKernel {n : ℕ} (part : Fin n → ℕ) (M : ℕ) (u : Polynomial ℤ) :
    hallNum part u * wKernel n M u =
      ∑ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, MvPolynomial.X (σ i) ^ part i) *
        ∏ p ∈ upperPairs n, ∑ r ∈ Finset.range (M + 2),
          MvPolynomial.C (rhsCoeff σ u M p r) *
            MvPolynomial.X p.1 ^ (M + 1 - r) * MvPolynomial.X p.2 ^ r := by
  unfold hallNum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, mul_assoc]
  have hpair : MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) *
      ((∏ i : Fin n, MvPolynomial.X (σ i) ^ part i) *
        ((∏ q ∈ upperPairs n, (MvPolynomial.X (σ q.1) - MvPolynomial.C u * MvPolynomial.X (σ q.2))) *
          wKernel n M u)) =
      (∏ i : Fin n, MvPolynomial.X (σ i) ^ part i) *
        (MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) *
          (∏ q ∈ upperPairs n, (MvPolynomial.X (σ q.1) - MvPolynomial.C u * MvPolynomial.X (σ q.2))) *
          wKernel n M u) := by ring
  rw [hpair]
  congr 1
  -- Re-index `q ∈ upperPairs n` to `p ∈ upperPairs n` with `{p.1, p.2} = {σ q.1, σ q.2}`.
  let g : Fin n × Fin n → Fin n × Fin n := fun p =>
    if σ⁻¹ p.1 < σ⁻¹ p.2 then (σ⁻¹ p.1, σ⁻¹ p.2) else (σ⁻¹ p.2, σ⁻¹ p.1)
  have hprod_reindex :
      (∏ q ∈ upperPairs n, (MvPolynomial.X (σ q.1) - MvPolynomial.C u * MvPolynomial.X (σ q.2) : PolyX n)) =
      ∏ p ∈ upperPairs n,
        (if σ⁻¹ p.1 < σ⁻¹ p.2 then
          MvPolynomial.X p.1 - MvPolynomial.C u * MvPolynomial.X p.2
        else
          -(MvPolynomial.C u * MvPolynomial.X p.1 - MvPolynomial.X p.2)) := by
    symm
    refine Finset.prod_bij (fun p _ => g p) ?_ ?_ ?_ ?_
    · intro p hp
      have hne : σ⁻¹ p.1 ≠ σ⁻¹ p.2 := fun h => ne_of_lt (Finset.mem_filter.mp hp).2 (σ⁻¹.injective h)
      simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, g]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hlt, ↓reduceIte]
      · simp only [not_lt.mpr (le_of_lt hgt), ↓reduceIte, hgt]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      dsimp only [g] at heq
      split_ifs at heq with h1 h2 h2
      · exact Prod.ext (σ⁻¹.injective (congrArg Prod.fst heq)) (σ⁻¹.injective (congrArg Prod.snd heq))
      · exfalso
        have e1 : p₁.1 = p₂.2 := σ⁻¹.injective (congrArg Prod.fst heq)
        have e2 : p₁.2 = p₂.1 := σ⁻¹.injective (congrArg Prod.snd heq)
        exact absurd (lt_trans hlt₁ (e2 ▸ hlt₂)) (not_lt.mpr (le_of_eq e1.symm))
      · exfalso
        have e1 : p₁.2 = p₂.1 := σ⁻¹.injective (congrArg Prod.fst heq)
        have e2 : p₁.1 = p₂.2 := σ⁻¹.injective (congrArg Prod.snd heq)
        exact absurd (lt_trans hlt₁ (e1 ▸ hlt₂)) (not_lt.mpr (le_of_eq e2.symm))
      · exact Prod.ext (σ⁻¹.injective (congrArg Prod.snd heq)) (σ⁻¹.injective (congrArg Prod.fst heq))
    · intro q hq
      have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have hne : σ q.1 ≠ σ q.2 := fun h => ne_of_lt hqlt (σ.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(σ q.1, σ q.2), ?_, ?_⟩
        · simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact hlt
        · simp [g, hqlt]
      · refine ⟨(σ q.2, σ q.1), ?_, ?_⟩
        · simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact hgt
        · simp [g, not_lt.mpr (le_of_lt hqlt)]
    · intro p _
      dsimp only [g]
      split_ifs with hlt
      · simp
      · simp [sub_eq_add_neg, add_comm]
  rw [hprod_reindex]
  have hpull_sign :
      (∏ p ∈ upperPairs n,
        (if σ⁻¹ p.1 < σ⁻¹ p.2 then
          MvPolynomial.X p.1 - MvPolynomial.C u * MvPolynomial.X p.2
        else
          -(MvPolynomial.C u * MvPolynomial.X p.1 - MvPolynomial.X p.2) : PolyX n)) =
      MvPolynomial.C ((-1 : Polynomial ℤ) ^ invCount σ⁻¹) *
        ∏ p ∈ upperPairs n,
          (if σ⁻¹ p.1 < σ⁻¹ p.2 then
            MvPolynomial.X p.1 - MvPolynomial.C u * MvPolynomial.X p.2
          else
            MvPolynomial.C u * MvPolynomial.X p.1 - MvPolynomial.X p.2) := by
    have hrewrite : ∀ p ∈ upperPairs n,
        (if σ⁻¹ p.1 < σ⁻¹ p.2 then
          MvPolynomial.X p.1 - MvPolynomial.C u * MvPolynomial.X p.2
        else
          -(MvPolynomial.C u * MvPolynomial.X p.1 - MvPolynomial.X p.2) : PolyX n) =
        (if σ⁻¹ p.2 < σ⁻¹ p.1 then (-1 : PolyX n) else 1) *
          (if σ⁻¹ p.1 < σ⁻¹ p.2 then
            MvPolynomial.X p.1 - MvPolynomial.C u * MvPolynomial.X p.2
          else
            MvPolynomial.C u * MvPolynomial.X p.1 - MvPolynomial.X p.2) := by
      intro p hp
      have hne : σ⁻¹ p.1 ≠ σ⁻¹ p.2 := fun h => ne_of_lt (Finset.mem_filter.mp hp).2 (σ⁻¹.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hlt, not_lt.mpr (le_of_lt hlt), ↓reduceIte, one_mul]
      · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte]
        ring
    rw [Finset.prod_congr rfl hrewrite, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      map_pow, map_neg, map_one]
    congr 1
    unfold invCount upperPairs
    rw [Finset.filter_filter]
  rw [hpull_sign]
  have hsign_cancel :
      (MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) : PolyX n) *
        MvPolynomial.C ((-1 : Polynomial ℤ) ^ invCount σ⁻¹) = 1 := by
    rw [invCount_inv, ← map_mul]
    have hZ : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ invCount σ = 1 := by
      rw [← neg_one_pow_invCount_eq_sign σ]
      push_cast
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hZ, map_one]
  calc MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) *
        (MvPolynomial.C ((-1 : Polynomial ℤ) ^ invCount σ⁻¹) *
          ∏ p ∈ upperPairs n,
            (if σ⁻¹ p.1 < σ⁻¹ p.2 then
              MvPolynomial.X p.1 - MvPolynomial.C u * MvPolynomial.X p.2
            else
              MvPolynomial.C u * MvPolynomial.X p.1 - MvPolynomial.X p.2)) *
        wKernel n M u
      = (MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) *
          MvPolynomial.C ((-1 : Polynomial ℤ) ^ invCount σ⁻¹)) *
        ((∏ p ∈ upperPairs n,
            (if σ⁻¹ p.1 < σ⁻¹ p.2 then
              MvPolynomial.X p.1 - MvPolynomial.C u * MvPolynomial.X p.2
            else
              MvPolynomial.C u * MvPolynomial.X p.1 - MvPolynomial.X p.2)) * wKernel n M u) := by ring
    _ = (∏ p ∈ upperPairs n,
          (if σ⁻¹ p.1 < σ⁻¹ p.2 then
            MvPolynomial.X p.1 - MvPolynomial.C u * MvPolynomial.X p.2
          else
            MvPolynomial.C u * MvPolynomial.X p.1 - MvPolynomial.X p.2)) * wKernel n M u := by
        rw [hsign_cancel, one_mul]
    _ = ∏ p ∈ upperPairs n, ∑ r ∈ Finset.range (M + 2),
          MvPolynomial.C (rhsCoeff σ u M p r) *
            MvPolynomial.X p.1 ^ (M + 1 - r) * MvPolynomial.X p.2 ^ r := by
        unfold wKernel
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        unfold rhsCoeff
        split_ifs with hlt
        · rw [noninv_mul_wFactor]
          rw [Finset.sum_range_succ' (f := fun r =>
            MvPolynomial.C (if r = 0 then (1 : Polynomial ℤ) else if r = M + 1 then -(u ^ (M + 1)) else 0) *
              MvPolynomial.X p.1 ^ (M + 1 - r) * MvPolynomial.X p.2 ^ r)]
          rw [Finset.sum_range_succ (f := fun k =>
            MvPolynomial.C (if k + 1 = 0 then (1 : Polynomial ℤ) else if k + 1 = M + 1 then -(u ^ (M + 1)) else 0) *
              MvPolynomial.X p.1 ^ (M + 1 - (k + 1)) * MvPolynomial.X p.2 ^ (k + 1))]
          have hmid0 : (∑ k ∈ Finset.range M,
              MvPolynomial.C (if k + 1 = 0 then (1 : Polynomial ℤ) else if k + 1 = M + 1 then -(u ^ (M + 1)) else 0) *
                MvPolynomial.X p.1 ^ (M + 1 - (k + 1)) * MvPolynomial.X p.2 ^ (k + 1)) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hklt : k < M := Finset.mem_range.mp hk
            rw [if_neg (Nat.succ_ne_zero k), if_neg (by omega : k + 1 ≠ M + 1), map_zero, zero_mul, zero_mul]
          rw [hmid0, zero_add]
          simp only [↓reduceIte, Nat.sub_zero, Nat.sub_self, pow_zero, map_one, one_mul, mul_one,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, map_neg]
          ring
        · exact inv_mul_wFactor M u p.1 p.2

/-! ### Lexicographic Leading-Term Uniqueness for Alternating Polynomials -/

/-- Lexicographic order on `Fin n →₀ ℕ` via `Pi.Lex`. -/
def lexLt {n : ℕ} (a b : Fin n →₀ ℕ) : Prop :=
  ∃ i : Fin n, (∀ j < i, a j = b j) ∧ a i < b i

def lexLe {n : ℕ} (a b : Fin n →₀ ℕ) : Prop :=
  a = b ∨ lexLt a b

lemma lexLt_irrefl {n : ℕ} (a : Fin n →₀ ℕ) : ¬ lexLt a a := by
  rintro ⟨i, _, hi⟩; exact lt_irrefl _ hi

lemma lexLt_trans {n : ℕ} {a b c : Fin n →₀ ℕ} (hab : lexLt a b) (hbc : lexLt b c) :
    lexLt a c := by
  obtain ⟨i, hi, hailt⟩ := hab
  obtain ⟨j, hj, hjb⟩ := hbc
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k (lt_trans hk hij)),
      by rwa [← hj i hij]⟩
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k hk), lt_trans hailt hjb⟩
  · exact ⟨j, fun k hk => (hi k (lt_trans hk hji)).trans (hj k hk),
      by rwa [hi j hji]⟩

lemma lexLt_trichotomy {n : ℕ} (a b : Fin n →₀ ℕ) :
    lexLt a b ∨ a = b ∨ lexLt b a := by
  classical
  by_cases h : a = b
  · exact Or.inr (Or.inl h)
  · have hne : (Finset.univ.filter fun i : Fin n => a i ≠ b i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply h; ext i
      by_contra hneq
      have hmem : i ∈ Finset.univ.filter fun j : Fin n => a j ≠ b j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneq⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    let i := (Finset.univ.filter fun i : Fin n => a i ≠ b i).min' hne
    have hi_ne : a i ≠ b i := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hlt_eq : ∀ j < i, a j = b j := by
      intro j hj
      by_contra hneq
      have hmem : j ∈ Finset.univ.filter fun i : Fin n => a i ≠ b i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneq⟩
      exact not_le_of_gt hj (Finset.min'_le _ j hmem)
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact Or.inl ⟨i, hlt_eq, hlt⟩
    · exact Or.inr (Or.inr ⟨i, fun j hj => (hlt_eq j hj).symm, hgt⟩)

lemma lexLe_add_left_cancel {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n →₀ ℕ}
    (ha : lexLe a₁ a₂) (hb : lexLe b₁ b₂) (heq : a₁ + b₁ = a₂ + b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases ha with rfl | ⟨i, hi, hailt⟩
  · exact ⟨rfl, add_left_cancel heq⟩
  · rcases hb with rfl | ⟨j, hj, hjb⟩
    · exfalso
      have := Finsupp.ext_iff.mp heq i
      simp only [Finsupp.add_apply] at this; omega
    · exfalso
      rcases lt_trichotomy i j with hij | rfl | hji
      · have := Finsupp.ext_iff.mp heq i
        simp only [Finsupp.add_apply, hj i hij] at this; omega
      · have := Finsupp.ext_iff.mp heq i
        simp only [Finsupp.add_apply] at this; omega
      · have := Finsupp.ext_iff.mp heq j
        simp only [Finsupp.add_apply, hi j hji] at this; omega

lemma exists_lexMax {n : ℕ} (S : Finset (Fin n →₀ ℕ)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, lexLe x m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a S ha ih =>
    by_cases hSn : S.Nonempty
    · obtain ⟨m, hmS, hmax⟩ := ih hSn
      rcases lexLt_trichotomy a m with hlt | rfl | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Or.inr hlt
        · exact hmax x hxS
      · refine ⟨a, Finset.mem_insert_self a S, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Or.inl rfl
        · exact hmax x hxS
      · refine ⟨a, Finset.mem_insert_self a S, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Or.inl rfl
        · rcases hmax x hxS with rfl | hxm
          · exact Or.inr hgt
          · exact Or.inr (lexLt_trans hxm hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSn
      subst hSn
      exact ⟨a, Finset.mem_singleton_self a, fun x hx => by
        rw [Finset.mem_singleton.mp hx]; exact Or.inl rfl⟩

/-- The lexicographically leading term of `wKernel n M u` is `M • rhoFinsupp n` with coefficient `1`. -/
lemma wKernel_lex_bound (n M : ℕ) (u : Polynomial ℤ) :
    (wKernel n M u).coeff (M • rhoFinsupp n) = 1 ∧
      ∀ β ∈ (wKernel n M u).support, lexLe β (M • rhoFinsupp n) := by
  -- Prove by induction on `S ⊆ upperPairs n` for partial products of `wKernel`.
  let f : Fin n × Fin n → PolyX n := fun p =>
    ∑ k ∈ Finset.range (M + 1),
      MvPolynomial.C (u ^ k) * MvPolynomial.X p.1 ^ (M - k) * MvPolynomial.X p.2 ^ k
  let e : Fin n × Fin n → (Fin n →₀ ℕ) := fun p => M • Finsupp.single p.1 1
  have hf_lead : ∀ p ∈ upperPairs n,
      (f p).coeff (e p) = 1 ∧ ∀ β ∈ (f p).support, lexLe β (e p) := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hf_mon : f p = ∑ k ∈ Finset.range (M + 1),
        MvPolynomial.monomial ((M - k) • Finsupp.single p.1 1 + k • Finsupp.single p.2 1) (u ^ k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul,
        Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
      simp only [mul_one]
    rw [hf_mon]
    constructor
    · rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single 0]
      · simp [e, MvPolynomial.coeff_monomial]
      · intro k hk hk0
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        have h2 := Finsupp.ext_iff.mp heq p.2
        simp [e, ne_of_gt hlt] at h2
        exact hk0 h2
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) h
    · intro β hβ
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hβ
      obtain ⟨k, hk, hknz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
      rw [MvPolynomial.coeff_monomial] at hknz
      split_ifs at hknz with heq
      · subst heq
        by_cases hk0 : k = 0
        · subst hk0; left; simp [e]
        · right
          refine ⟨p.1, fun j hj => ?_, ?_⟩
          · simp [e, ne_of_lt hj, ne_of_lt (lt_trans hj hlt)]
          · have hkle : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            simp [e, ne_of_lt hlt]
            omega
      · exact absurd rfl hknz
  have hprod : ∀ S : Finset (Fin n × Fin n), S ⊆ upperPairs n →
      (∏ p ∈ S, f p).coeff (∑ p ∈ S, e p) = 1 ∧
        ∀ β ∈ (∏ p ∈ S, f p).support, lexLe β (∑ p ∈ S, e p) := by
    intro S hS
    classical
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp, fun β hβ => ?_⟩
      rw [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hβ
      split_ifs at hβ with h0
      · subst h0; left; simp
      · exact absurd rfl hβ
    | @insert p S hp ih =>
      have hp_up : p ∈ upperPairs n := hS (Finset.mem_insert_self p S)
      obtain ⟨h1c, h1b⟩ := hf_lead p hp_up
      obtain ⟨h2c, h2b⟩ := ih fun x hx => hS (Finset.mem_insert_of_mem hx)
      rw [Finset.prod_insert hp, Finset.sum_insert hp]
      constructor
      · rw [MvPolynomial.coeff_mul]
        rw [Finset.sum_eq_single (e p, ∑ q ∈ S, e q)]
        · rw [h1c, h2c, mul_one]
        · intro x hx hxne
          have hsum : x.1 + x.2 = e p + ∑ q ∈ S, e q := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          by_cases hx1 : x.1 ∈ (f p).support
          · by_cases hx2 : x.2 ∈ (∏ q ∈ S, f q).support
            · exfalso
              have ⟨he1, he2⟩ := lexLe_add_left_cancel (h1b x.1 hx1) (h2b x.2 hx2) hsum
              exact hxne (Prod.ext he1 he2)
            · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
          · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
        · intro hnot
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : e p + ∑ q ∈ S, e q = e p + ∑ q ∈ S, e q)) hnot
      · intro β hβ
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hβ
        obtain ⟨x, hx, hxnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
        have hsum : x.1 + x.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hx1 : x.1 ∈ (f p).support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxnz)
        have hx2 : x.2 ∈ (∏ q ∈ S, f q).support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxnz)
        rw [← hsum]
        rcases h1b x.1 hx1 with h1e | ⟨i, hi, hilt⟩
        · rcases h2b x.2 hx2 with h2e | ⟨j, hj, hjlt⟩
          · left; rw [h1e, h2e]
          · right; refine ⟨j, fun k hk => ?_, ?_⟩
            · simp only [Finsupp.add_apply, h1e, hj k hk]
            · simp only [Finsupp.add_apply, h1e]; omega
        · rcases h2b x.2 hx2 with h2e | ⟨j, hj, hjlt⟩
          · right; refine ⟨i, fun k hk => ?_, ?_⟩
            · simp only [Finsupp.add_apply, h2e, hi k hk]
            · simp only [Finsupp.add_apply, h2e]; omega
          · right
            rcases lt_trichotomy i j with hij | rfl | hji
            · refine ⟨i, fun k hk => ?_, ?_⟩
              · simp only [Finsupp.add_apply, hi k hk, hj k (lt_trans hk hij)]
              · simp only [Finsupp.add_apply, hj i hij]; omega
            · refine ⟨i, fun k hk => ?_, ?_⟩
              · simp only [Finsupp.add_apply, hi k hk, hj k hk]
              · simp only [Finsupp.add_apply]; omega
            · refine ⟨j, fun k hk => ?_, ?_⟩
              · simp only [Finsupp.add_apply, hi k (lt_trans hk hji), hj k hk]
              · simp only [Finsupp.add_apply, hi j hji]; omega
  have hsum_e : (∑ p ∈ upperPairs n, e p) = M • rhoFinsupp n := by
    ext i
    simp only [e, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      rhoFinsupp, equivFunOnFinite_symm_apply, rho]
    rw [← Finset.mul_sum]
    congr 1
    calc ∑ p ∈ upperPairs n, (if p.1 = i then 1 else 0)
        = ((upperPairs n).filter fun p => p.1 = i).card := by rw [Finset.card_filter]
      _ = (Finset.univ.filter fun j : Fin n => i < j).card := by
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and] at hp ⊢
            rw [← hp.2]; exact hp.1
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨(i, j), ?_, rfl⟩
            simp [upperPairs, hj]
      _ = n - 1 - i.val := by
          have hbij : (Finset.univ.filter fun j : Fin n => i < j).card =
              (Finset.range (n - 1 - i.val)).card := by
            refine Finset.card_bij (fun j _ => j.val - (i.val + 1)) ?_ ?_ ?_
            · intro j hj
              have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
              have hjlt := j.isLt
              exact Finset.mem_range.mpr (by omega)
            · intro j₁ hj₁ j₂ hj₂ h
              have h1 : i.val < j₁.val := (Finset.mem_filter.mp hj₁).2
              have h2 : i.val < j₂.val := (Finset.mem_filter.mp hj₂).2
              exact Fin.ext (by omega)
            · intro k hk
              have hklt : k < n - 1 - i.val := Finset.mem_range.mp hk
              have hilt := i.isLt
              refine ⟨⟨i.val + 1 + k, by omega⟩, ?_, by dsimp; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact show i.val < i.val + 1 + k by omega
          rw [hbij, Finset.card_range]
  have hres := hprod (upperPairs n) Finset.Subset.rfl
  rw [hsum_e] at hres
  exact hres

/-- Lexicographic leading-term uniqueness: if `D ∈ PolyXK n` is alternating, homogeneous of degree
`d + (upperPairs n).card`, and `[x^(μ + (M+1)ρ)](D * W_M(u)) = 0` for every partition `μ` of `d`,
then `D = 0`. -/
lemma eq_zero_of_alt_mul_wKernel_eq_zero {n d M : ℕ} (u : Polynomial ℤ)
    (D : PolyXK n)
    (halt : ∀ i j : Fin n, i ≠ j → MvPolynomial.rename (Equiv.swap i j) D = -D)
    (hhom : D.IsHomogeneous (d + (upperPairs n).card))
    (hvanish : ∀ μ : Fin n → ℕ, Antitone μ → (∑ i : Fin n, μ i) = d →
      (D * mapToK (wKernel n M u)).coeff
        (Finsupp.equivFunOnFinite.symm μ + (M + 1) • rhoFinsupp n) = 0) :
    D = 0 := by
  classical
  by_contra hD
  have hsupp : D.support.Nonempty := MvPolynomial.support_nonempty.mpr hD
  obtain ⟨α, hα, hmax⟩ := exists_lexMax D.support hsupp
  have hα_nz : D.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  -- Helper: swapping variables `i, j` negates `D.coeff`.
  have hcoeff_swap : ∀ (i j : Fin n), i ≠ j →
      D.coeff (Finsupp.equivFunOnFinite.symm (fun k => α (Equiv.swap i j k))) = -D.coeff α := by
    intro i j hij
    have h := congrArg (MvPolynomial.coeff
      (Finsupp.equivFunOnFinite.symm (fun k => α (Equiv.swap i j k)))) (halt i j hij)
    rw [MvPolynomial.coeff_neg] at h
    have hren : (MvPolynomial.rename (Equiv.swap i j) D).coeff
        (Finsupp.equivFunOnFinite.symm (fun k => α (Equiv.swap i j k))) = D.coeff α := by
      have heq : Finsupp.equivFunOnFinite.symm (fun k => α (Equiv.swap i j k)) =
          Finsupp.mapDomain (Equiv.swap i j) α := by
        ext k
        rw [equivFunOnFinite_symm_apply]
        have hmd := Finsupp.mapDomain_apply (Equiv.swap i j).injective α (Equiv.swap i j k)
        simp only [Equiv.swap_apply_self] at hmd
        exact hmd.symm
      rw [heq, MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap i j).injective]
    rw [hren] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  -- `α` is strictly decreasing: `i < j → α j < α i`.
  have hstrict : ∀ i j : Fin n, i < j → α j < α i := by
    intro i j hij
    have hne : α i ≠ α j := by
      intro heq
      have hfix : Finsupp.equivFunOnFinite.symm (fun k => α (Equiv.swap i j k)) = α := by
        ext k
        simp only [equivFunOnFinite_symm_apply]
        by_cases hki : k = i
        · subst hki; rw [Equiv.swap_apply_left, heq]
        · by_cases hkj : k = j
          · subst hkj; rw [Equiv.swap_apply_right, heq]
          · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      have hneg := hcoeff_swap i j (ne_of_lt hij)
      rw [hfix] at hneg
      have h2 : (2 : CoeffK) * D.coeff α = 0 := by
        calc (2 : CoeffK) * D.coeff α = D.coeff α + D.coeff α := two_mul _
          _ = D.coeff α + -D.coeff α := by nth_rw 2 [hneg]
          _ = 0 := add_neg_cancel _
      exact hα_nz ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exfalso
      let α' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun k => α (Equiv.swap i j k))
      have hα'_mem : α' ∈ D.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff_swap i j (ne_of_lt hij)]
        exact neg_ne_zero.mpr hα_nz
      have hgt_lex : lexLt α α' := by
        refine ⟨i, fun k hk => ?_, ?_⟩
        · simp only [α', equivFunOnFinite_symm_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hk) (ne_of_lt (lt_trans hk hij))]
        · simp only [α', equivFunOnFinite_symm_apply, Equiv.swap_apply_left]
          exact hlt
      rcases hmax α' hα'_mem with heq | hlt_lex
      · exact lexLt_irrefl α (heq ▸ hgt_lex)
      · exact lexLt_irrefl α (lexLt_trans hgt_lex hlt_lex)
    · exact hgt
  -- Hence `α i ≥ rho n i`, and `μ i := α i - rho n i` is a partition of `d`.
  have hge_rho : ∀ i : Fin n, rho n i ≤ α i := by
    intro i
    -- Induction on `rho n i = n - 1 - i.val`.
    have hstep : ∀ k : ℕ, ∀ i : Fin n, n - 1 - i.val = k → k ≤ α i := by
      intro k
      induction k with
      | zero => intro _ _; exact Nat.zero_le _
      | succ k ih =>
        intro i hi
        have hilt : i.val + 1 < n := by have := i.isLt; omega
        let j : Fin n := ⟨i.val + 1, hilt⟩
        have hij : i < j := show i.val < i.val + 1 by omega
        have hj : k ≤ α j := ih j (by dsimp [j]; omega)
        have hlt := hstrict i j hij
        omega
    exact hstep (n - 1 - i.val) i rfl
  let μ : Fin n → ℕ := fun i => α i - rho n i
  have hμ_anti : Antitone μ := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hgap : ∀ d' : ℕ, ∀ a b : Fin n, b.val = a.val + d' → α b + d' ≤ α a := by
        intro d'
        induction d' with
        | zero => intro a b hab; have : a = b := Fin.ext (by omega); subst this; simp
        | succ d' ih =>
          intro a b hab
          have hlt1 : a.val + d' < n := by have := b.isLt; omega
          let c : Fin n := ⟨a.val + d', hlt1⟩
          have hc : α c + d' ≤ α a := ih a c rfl
          have hcb : c < b := show a.val + d' < b.val by omega
          have hlt_cb := hstrict c b hcb
          omega
      have hg := hgap (j.val - i.val) i j (by omega)
      have hri := hge_rho i
      have hrj := hge_rho j
      have hilt := i.isLt
      have hjlt := j.isLt
      dsimp only [μ, rho] at hri hrj ⊢
      omega
  have hα_eq : α = Finsupp.equivFunOnFinite.symm μ + rhoFinsupp n := by
    ext i
    simp only [Finsupp.add_apply, equivFunOnFinite_symm_apply, rhoFinsupp, μ]
    have := hge_rho i; omega
  have hsum_rho : ∑ i : Fin n, rho n i = (upperPairs n).card := by
    calc ∑ i : Fin n, rho n i
        = ∑ i : Fin n, (Finset.univ.filter fun j : Fin n => i < j).card := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hbij : (Finset.univ.filter fun j : Fin n => i < j).card =
                (Finset.range (n - 1 - i.val)).card := by
              refine Finset.card_bij (fun j _ => j.val - (i.val + 1)) ?_ ?_ ?_
              · intro j hj
                have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
                have hjlt := j.isLt
                exact Finset.mem_range.mpr (by omega)
              · intro j₁ hj₁ j₂ hj₂ h
                have h1 : i.val < j₁.val := (Finset.mem_filter.mp hj₁).2
                have h2 : i.val < j₂.val := (Finset.mem_filter.mp hj₂).2
                exact Fin.ext (by omega)
              · intro k hk
                have hklt : k < n - 1 - i.val := Finset.mem_range.mp hk
                have hilt := i.isLt
                refine ⟨⟨i.val + 1 + k, by omega⟩, ?_, by dsimp; omega⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact show i.val < i.val + 1 + k by omega
            rw [hbij, Finset.card_range]; rfl
      _ = (upperPairs n).card := by
            unfold upperPairs
            rw [Finset.card_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.card_filter]
  have hsum_α : ∑ i : Fin n, α i = d + (upperPairs n).card := by
    have hdeg := hhom hα_nz
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
    simpa using hdeg
  have hsum_μ : ∑ i : Fin n, μ i = d := by
    have h1 : ∑ i : Fin n, α i = (∑ i : Fin n, μ i) + ∑ i : Fin n, rho n i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hge_rho i; dsimp only [μ]; omega
    omega
  -- Now compare the coefficient of `α + M • rhoFinsupp n = μ + (M + 1) • rhoFinsupp n` in `D * W_M`.
  have htarget : Finsupp.equivFunOnFinite.symm μ + (M + 1) • rhoFinsupp n =
      α + M • rhoFinsupp n := by
    rw [hα_eq, add_smul, one_smul]; abel
  have h0 := hvanish μ hμ_anti hsum_μ
  rw [htarget, MvPolynomial.coeff_mul] at h0
  obtain ⟨hw1, hwb⟩ := wKernel_lex_bound n M u
  have hW_coeff : ∀ β : Fin n →₀ ℕ,
      (mapToK (wKernel n M u)).coeff β = toK ((wKernel n M u).coeff β) := by
    intro β; exact MvPolynomial.coeff_map toK (wKernel n M u) β
  have hsum_single :
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (α + M • rhoFinsupp n),
        D.coeff x.1 * (mapToK (wKernel n M u)).coeff x.2) =
      D.coeff α * (mapToK (wKernel n M u)).coeff (M • rhoFinsupp n) := by
    refine Finset.sum_eq_single (α, M • rhoFinsupp n) ?_ ?_
    · intro x hx hxne
      have hsum : x.1 + x.2 = α + M • rhoFinsupp n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 ∈ D.support
      · by_cases hx2 : x.2 ∈ (wKernel n M u).support
        · exfalso
          have ⟨he1, he2⟩ := lexLe_add_left_cancel (hmax x.1 hx1) (hwb x.2 hx2) hsum
          exact hxne (Prod.ext he1 he2)
        · rw [hW_coeff, MvPolynomial.notMem_support_iff.mp hx2, map_zero, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : α + M • rhoFinsupp n = α + M • rhoFinsupp n)) hnot
  rw [hsum_single, hW_coeff, hw1, map_one, mul_one] at h0
  exact hα_nz h0


-- === LambdaRing ===

/-!
# Symmetric Function Ring `Λ[t]`, Raising-Operator `Q'_a(u)`, `h_s^⊥`, and Operator `C_m`

Implements `LambdaT := MvPolynomial ℕ (Polynomial ℤ)` (where `X k` represents `h_k` for `k ≥ 1`),
the finite recursive definition of `Qprime u a`, the skewing ring homomorphism `HPerpPoly` / `hPerp`,
the positive insertion operator `C_op`, Jandhyala Lemma 3.2 (`hPerp_Qprime_cons_eq_C_op`),
and Jandhyala Lemma 3.3 (`Qprime_shift_cons`).
-/



/-- The polynomial ring `Λ[t] = ℤ[t][h_1, h_2, ...]`. Variable `0` is unused. -/
abbrev LambdaT := MvPolynomial ℕ (Polynomial ℤ)

/-- Complete homogeneous generator `h_m` in `Λ[t]`: `0` for `m < 0`, `1` for `m = 0`, `X m` for `m > 0`. -/
noncomputable def hGen (m : ℤ) : LambdaT :=
  if m < 0 then 0 else if m = 0 then 1 else MvPolynomial.X m.toNat

lemma hGen_neg {m : ℤ} (hm : m < 0) : hGen m = 0 := by
  unfold hGen; rw [if_pos hm]

lemma hGen_zero : hGen 0 = 1 := by
  unfold hGen; simp

lemma hGen_pos {m : ℤ} (hm : 0 < m) : hGen m = MvPolynomial.X m.toNat := by
  unfold hGen
  rw [if_neg (not_lt.mpr (le_of_lt hm)), if_neg (ne_of_gt hm)]

lemma hGen_natCast_succ (k : ℕ) : hGen ((k + 1 : ℕ) : ℤ) = MvPolynomial.X (k + 1) := by
  rw [hGen_pos (by positivity)]; simp

/-- Weighted degree of a monomial in `h_1, h_2, ...`. -/
def hWeight (d : ℕ →₀ ℕ) : ℕ :=
  d.sum fun k e => k * e

lemma hWeight_zero : hWeight 0 = 0 := by simp [hWeight]

lemma hWeight_single (k e : ℕ) : hWeight (Finsupp.single k e) = k * e := by
  unfold hWeight
  rw [Finsupp.sum_single_index (by simp)]

lemma hWeight_add (d₁ d₂ : ℕ →₀ ℕ) : hWeight (d₁ + d₂) = hWeight d₁ + hWeight d₂ := by
  unfold hWeight
  rw [Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)]

/-- Predicate that `f ∈ Λ[t]` uses only `h_k` with `k ≥ 1`. -/
def NoZeroVar (f : LambdaT) : Prop :=
  ∀ d ∈ f.support, d 0 = 0

/-- Predicate that `f ∈ Λ[t]` uses only `h_k` (`k ≥ 1`) and is weighted-homogeneous of weight `w`. -/
def IsWeightedHomog (w : ℕ) (f : LambdaT) : Prop :=
  ∀ d ∈ f.support, d 0 = 0 ∧ hWeight d = w

lemma noZeroVar_of_isWeightedHomog {w : ℕ} {f : LambdaT} (h : IsWeightedHomog w f) :
    NoZeroVar f :=
  fun d hd => (h d hd).1

lemma noZeroVar_zero : NoZeroVar 0 := by
  intro d hd; simp at hd

lemma noZeroVar_one : NoZeroVar 1 := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
  split_ifs at hd with h0
  · subst h0; rfl
  · exact absurd rfl hd

lemma noZeroVar_C (p : Polynomial ℤ) : NoZeroVar (MvPolynomial.C p) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  split_ifs at hd with h0
  · subst h0; rfl
  · exact absurd rfl hd

lemma noZeroVar_hGen (m : ℤ) : NoZeroVar (hGen m) := by
  unfold hGen
  split_ifs with h1 h2
  · exact noZeroVar_zero
  · exact noZeroVar_one
  · intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
    split_ifs at hd with h
    · subst h
      rw [Finsupp.single_apply, if_neg]
      omega
    · exact absurd rfl hd

lemma noZeroVar_add {f g : LambdaT} (hf : NoZeroVar f) (hg : NoZeroVar g) :
    NoZeroVar (f + g) := by
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
  · exact hf d h1
  · exact hg d h2

lemma noZeroVar_mul {f g : LambdaT} (hf : NoZeroVar f) (hg : NoZeroVar g) :
    NoZeroVar (f * g) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨x, hx, hxnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h1 := hf x.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxnz))
  have h2 := hg x.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxnz))
  rw [← hsum, Finsupp.add_apply, h1, h2]

lemma noZeroVar_sum {ι : Type*} (s : Finset ι) (f : ι → LambdaT)
    (hf : ∀ i ∈ s, NoZeroVar (f i)) : NoZeroVar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using noZeroVar_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact noZeroVar_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma noZeroVar_prod {ι : Type*} (s : Finset ι) (f : ι → LambdaT)
    (hf : ∀ i ∈ s, NoZeroVar (f i)) : NoZeroVar (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using noZeroVar_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact noZeroVar_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isWeightedHomog_zero (w : ℕ) : IsWeightedHomog w 0 := by
  intro d hd; simp at hd

lemma isWeightedHomog_one : IsWeightedHomog 0 1 := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
  split_ifs at hd with h0
  · subst h0; exact ⟨rfl, hWeight_zero⟩
  · exact absurd rfl hd

lemma isWeightedHomog_C (p : Polynomial ℤ) : IsWeightedHomog 0 (MvPolynomial.C p) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  split_ifs at hd with h0
  · subst h0; exact ⟨rfl, hWeight_zero⟩
  · exact absurd rfl hd

lemma isWeightedHomog_hGen {m : ℤ} (hm : 0 ≤ m) : IsWeightedHomog m.toNat (hGen m) := by
  by_cases h0 : m = 0
  · subst h0; simpa [hGen_zero] using isWeightedHomog_one
  · have hpos : 0 < m := lt_of_le_of_ne hm (Ne.symm h0)
    rw [hGen_pos hpos]
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
    split_ifs at hd with heq
    · subst heq
      refine ⟨?_, ?_⟩
      · rw [Finsupp.single_apply, if_neg]; omega
      · rw [hWeight_single, mul_one]
    · exact absurd rfl hd

lemma isWeightedHomog_add {w : ℕ} {f g : LambdaT}
    (hf : IsWeightedHomog w f) (hg : IsWeightedHomog w g) :
    IsWeightedHomog w (f + g) := by
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
  · exact hf d h1
  · exact hg d h2

lemma isWeightedHomog_mul {w₁ w₂ : ℕ} {f g : LambdaT}
    (hf : IsWeightedHomog w₁ f) (hg : IsWeightedHomog w₂ g) :
    IsWeightedHomog (w₁ + w₂) (f * g) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨x, hx, hxnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h1 := hf x.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxnz))
  have h2 := hg x.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxnz))
  rw [← hsum]
  exact ⟨by rw [Finsupp.add_apply, h1.1, h2.1], by rw [hWeight_add, h1.2, h2.2]⟩

lemma isWeightedHomog_sum {ι : Type*} (w : ℕ) (s : Finset ι) (f : ι → LambdaT)
    (hf : ∀ i ∈ s, IsWeightedHomog w (f i)) : IsWeightedHomog w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWeightedHomog_zero w
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isWeightedHomog_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### List helpers for integer index vectors -/

/-- Sum of positive parts of an integer list: bounds all valid raising-operator shifts. -/
def posSum (a : List ℤ) : ℕ :=
  (a.map Int.toNat).sum

/-- Componentwise subtraction of a `ℕ`-vector from an integer list. -/
def listSub (a : List ℤ) (k : Fin a.length → ℕ) : List ℤ :=
  List.ofFn fun j : Fin a.length => a.get j - (k j : ℤ)

@[simp] lemma listSub_length (a : List ℤ) (k : Fin a.length → ℕ) :
    (listSub a k).length = a.length := by
  simp [listSub]

@[simp] lemma fin_cast_cast {a b c : ℕ} (h1 : a = b) (h2 : b = c) (i : Fin a) :
    (i.cast h1).cast h2 = i.cast (h1.trans h2) := rfl

lemma listSub_get (a : List ℤ) (k : Fin a.length → ℕ) (j : Fin (listSub a k).length) :
    (listSub a k).get j = a.get (j.cast (listSub_length a k)) - (k (j.cast (listSub_length a k)) : ℤ) := by
  rw [List.get_eq_getElem]
  simp only [listSub, List.getElem_ofFn]
  rfl

lemma list_sum_eq_fin_sum (a : List ℤ) :
    a.sum = ∑ j : Fin a.length, a.get j := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, ih]
    change x + ∑ j : Fin xs.length, xs.get j = ∑ j : Fin (xs.length + 1), (x :: xs).get j
    rw [Fin.sum_univ_succ]
    rfl

lemma posSum_eq_fin_sum (a : List ℤ) :
    posSum a = ∑ j : Fin a.length, (a.get j).toNat := by
  unfold posSum
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change x.toNat + ∑ j : Fin xs.length, (xs.get j).toNat =
      ∑ j : Fin (xs.length + 1), ((x :: xs).get j).toNat
    rw [Fin.sum_univ_succ]
    rfl

lemma sum_le_posSum (a : List ℤ) : a.sum ≤ (posSum a : ℤ) := by
  rw [list_sum_eq_fin_sum, posSum_eq_fin_sum, Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  omega

lemma listSub_sum (a : List ℤ) (k : Fin a.length → ℕ) :
    (listSub a k).sum = a.sum - ∑ j : Fin a.length, (k j : ℤ) := by
  rw [list_sum_eq_fin_sum, list_sum_eq_fin_sum]
  rw [← Equiv.sum_comp (finCongr (listSub_length a k)).symm]
  simp only [finCongr_symm, finCongr_apply, listSub_get, fin_cast_cast, Fin.cast_eq_self]
  rw [Finset.sum_sub_distrib]

lemma listSub_posSum_le (a : List ℤ) (k : Fin a.length → ℕ) :
    posSum (listSub a k) ≤ posSum a := by
  rw [posSum_eq_fin_sum, posSum_eq_fin_sum]
  rw [← Equiv.sum_comp (finCongr (listSub_length a k)).symm]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [finCongr_symm, finCongr_apply, listSub_get, fin_cast_cast, Fin.cast_eq_self]
  omega

lemma listSub_zero (a : List ℤ) : listSub a (fun _ => 0) = a := by
  apply List.ext_get (listSub_length a _)
  intro i h1 h2
  simpa using listSub_get a (fun _ => 0) ⟨i, h1⟩

lemma listSub_listSub (a : List ℤ) (k : Fin a.length → ℕ) (r : Fin (listSub a k).length → ℕ) :
    listSub (listSub a k) r =
      listSub a (fun j => k j + r (j.cast (listSub_length a k).symm)) := by
  apply List.ext_get (by simp)
  intro i h1 h2
  simp only [List.get_eq_getElem]
  unfold listSub
  rw [List.getElem_ofFn, List.getElem_ofFn]
  simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.cast_mk, Nat.cast_add]
  ring

lemma drop_listSub_sum (a : List ℤ) (k : Fin a.length → ℕ) (p : ℕ) :
    ((listSub a k).drop p).sum ≤ (a.drop p).sum := by
  have hdrop : ∀ (L : List ℤ) (p : ℕ),
      (L.drop p).sum = ∑ j : Fin L.length, if p ≤ j.val then L.get j else 0 := by
    intro L
    induction L with
    | nil => intro p; simp
    | cons x xs ih =>
      intro p
      cases p with
      | zero =>
        simp only [List.drop_zero, Nat.zero_le, ↓reduceIte]
        exact list_sum_eq_fin_sum (x :: xs)
      | succ p =>
        rw [List.drop_succ_cons, ih p]
        change (∑ j : Fin xs.length, if p ≤ j.val then xs.get j else 0) =
          ∑ j : Fin (xs.length + 1), if p + 1 ≤ j.val then (x :: xs).get j else 0
        rw [Fin.sum_univ_succ]
        have hnot0 : ¬ (p + 1 ≤ (0 : Fin (xs.length + 1)).val) := by simp
        rw [if_neg hnot0, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Fin.val_succ]
  rw [hdrop, hdrop]
  rw [← Equiv.sum_comp (finCongr (listSub_length a k)).symm]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, listSub_get, fin_cast_cast, Fin.cast_eq_self]
  split_ifs <;> omega

/-! ### Finite Recursive Definition of `Q'_a(u)` -/

/-- Raising-operator polynomial `Q'_a(u) ∈ Λ[t]` for any integer vector `a : List ℤ`. -/
noncomputable def Qprime (u : Polynomial ℤ) : List ℤ → LambdaT
  | [] => 1
  | m :: β =>
    ∑ k : Fin β.length → Fin (posSum β + 1),
      MvPolynomial.C (∏ j : Fin β.length, betaPoly u (k j).val) *
      hGen (m + ∑ j : Fin β.length, ((k j).val : ℤ)) *
      Qprime u (listSub β fun j => (k j).val)
termination_by a => a.length
decreasing_by simp [listSub]

lemma Qprime_nil (u : Polynomial ℤ) : Qprime u [] = 1 := by
  rw [Qprime]

lemma Qprime_cons (u : Polynomial ℤ) (m : ℤ) (β : List ℤ) :
    Qprime u (m :: β) =
      ∑ k : Fin β.length → Fin (posSum β + 1),
        MvPolynomial.C (∏ j : Fin β.length, betaPoly u (k j).val) *
        hGen (m + ∑ j : Fin β.length, ((k j).val : ℤ)) *
        Qprime u (listSub β fun j => (k j).val) := by
  rw [Qprime]

/-- Vanishing when total sum is negative. -/
lemma Qprime_eq_zero_of_sum_neg (u : Polynomial ℤ) :
    ∀ (n : ℕ) (a : List ℤ), a.length = n → a.sum < 0 → Qprime u a = 0
  | 0, [], _, h => by simp at h
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, [], hlen, _ => by simp at hlen
  | n + 1, m :: β, hlen, hneg => by
    rw [Qprime_cons]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hm : m + ∑ j : Fin β.length, ((k j).val : ℤ) < 0
    · rw [hGen_neg hm, mul_zero, zero_mul]
    · have hsub_neg : (listSub β fun j => (k j).val).sum < 0 := by
        rw [listSub_sum]
        rw [List.sum_cons] at hneg
        omega
      have hlen' : (listSub β fun j => (k j).val).length = n := by
        rw [listSub_length]; simpa using hlen
      rw [Qprime_eq_zero_of_sum_neg u n _ hlen' hsub_neg, mul_zero]

lemma Qprime_eq_zero_of_sum_neg' (u : Polynomial ℤ) {a : List ℤ} (h : a.sum < 0) :
    Qprime u a = 0 :=
  Qprime_eq_zero_of_sum_neg u a.length a rfl h

/-- Vanishing when any suffix sum is negative (Jandhyala Lemma 2.1). -/
lemma Qprime_eq_zero_of_suffix_neg (u : Polynomial ℤ) :
    ∀ (n : ℕ) (a : List ℤ), a.length = n → ∀ p : ℕ, (a.drop p).sum < 0 → Qprime u a = 0
  | _, [], _, p, h => by simp at h
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | n + 1, m :: β, hlen, 0, h => Qprime_eq_zero_of_sum_neg' u (by simpa using h)
  | n + 1, m :: β, hlen, p + 1, h => by
    rw [Qprime_cons]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hdrop : ((listSub β fun j => (k j).val).drop p).sum < 0 := by
      have h1 := drop_listSub_sum β (fun j => (k j).val) p
      rw [List.drop_succ_cons] at h
      omega
    have hlen' : (listSub β fun j => (k j).val).length = n := by
      rw [listSub_length]; simpa using hlen
    rw [Qprime_eq_zero_of_suffix_neg u n _ hlen' p hdrop, mul_zero]

lemma Qprime_eq_zero_of_suffix_neg' (u : Polynomial ℤ) {a : List ℤ} {p : ℕ}
    (h : (a.drop p).sum < 0) : Qprime u a = 0 :=
  Qprime_eq_zero_of_suffix_neg u a.length a rfl p h

/-- Helper: enlarging the shift upper bound `B ≥ posSum β` for any sum multiplied by `Qprime u (listSub β k)`. -/
lemma sum_Qprime_listSub_eq_of_ge {M : Type*} [AddCommMonoid M]
    (u : Polynomial ℤ) (β : List ℤ) {B₁ B₂ : ℕ} (hB₁ : posSum β ≤ B₁) (hB : B₁ ≤ B₂)
    (F : (Fin β.length → ℕ) → LambdaT → M)
    (hF0 : ∀ k, F k 0 = 0) :
    (∑ k : Fin β.length → Fin (B₁ + 1),
        F (fun j => (k j).val) (Qprime u (listSub β fun j => (k j).val))) =
    ∑ k : Fin β.length → Fin (B₂ + 1),
        F (fun j => (k j).val) (Qprime u (listSub β fun j => (k j).val)) := by
  classical
  let good : Finset (Fin β.length → Fin (B₂ + 1)) :=
    Finset.univ.filter fun k => ∀ j : Fin β.length, (k j).val ≤ B₁
  have hsub : (∑ k ∈ good, F (fun j => (k j).val) (Qprime u (listSub β fun j => (k j).val))) =
      ∑ k : Fin β.length → Fin (B₂ + 1),
        F (fun j => (k j).val) (Qprime u (listSub β fun j => (k j).val)) := by
    refine Finset.sum_subset (Finset.subset_univ good) fun k _ hnot => ?_
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    have hneg : (listSub β fun j => (k j).val).sum < 0 := by
      rw [listSub_sum]
      have h1 := sum_le_posSum β
      have h2 : ((k j₀).val : ℤ) ≤ ∑ j : Fin β.length, ((k j).val : ℤ) :=
        Finset.single_le_sum (f := fun j : Fin β.length => ((k j).val : ℤ))
          (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ j₀)
      omega
    rw [Qprime_eq_zero_of_sum_neg' u hneg, hF0]
  rw [← hsub]
  refine Finset.sum_bij (fun k _ j => ⟨(k j).val, by have := (k j).isLt; omega⟩)
    ?_ ?_ ?_ ?_
  · intro k _
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j; have := (k j).isLt; omega
  · intro k₁ _ k₂ _ heq
    funext j
    apply Fin.ext
    exact congrArg (Fin.val : Fin (B₂ + 1) → ℕ) (congrFun heq j)
  · intro k hk
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨fun j => ⟨(k j).val, by have := hk j; omega⟩, Finset.mem_univ _, ?_⟩
    ext j; rfl
  · intro _ _; rfl

/-- Enlarging the shift upper bound `B ≥ posSum β` does not change `Qprime u (m :: β)`. -/
lemma Qprime_cons_eq_sum_of_ge (u : Polynomial ℤ) (m : ℤ) (β : List ℤ)
    {B : ℕ} (hB : posSum β ≤ B) :
    Qprime u (m :: β) =
      ∑ k : Fin β.length → Fin (B + 1),
        MvPolynomial.C (∏ j : Fin β.length, betaPoly u (k j).val) *
        hGen (m + ∑ j : Fin β.length, ((k j).val : ℤ)) *
        Qprime u (listSub β fun j => (k j).val) := by
  rw [Qprime_cons]
  exact sum_Qprime_listSub_eq_of_ge u β le_rfl hB
    (fun k q => MvPolynomial.C (∏ j : Fin β.length, betaPoly u (k j)) *
      hGen (m + ∑ j : Fin β.length, (k j : ℤ)) * q)
    (fun _ => mul_zero _)

/-- Weighted homogeneity of `Qprime u a`: every monomial has `d 0 = 0` and `(hWeight d : ℤ) = a.sum`. -/
lemma Qprime_support_weight (u : Polynomial ℤ) :
    ∀ (n : ℕ) (a : List ℤ), a.length = n →
      ∀ d ∈ (Qprime u a).support, d 0 = 0 ∧ (hWeight d : ℤ) = a.sum
  | 0, [], _, d, hd => by
    rw [Qprime_nil] at hd
    have h := isWeightedHomog_one d hd
    exact ⟨h.1, by simp [h.2]⟩
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | n + 1, [], hlen, _, _ => by simp at hlen
  | n + 1, m :: β, hlen, d, hd => by
    by_cases hneg : (m :: β).sum < 0
    · rw [Qprime_eq_zero_of_sum_neg' u hneg] at hd; simp at hd
    · have hnn : 0 ≤ (m :: β).sum := not_lt.mp hneg
      have hhom : IsWeightedHomog (m :: β).sum.toNat (Qprime u (m :: β)) := by
        rw [Qprime_cons]
        refine isWeightedHomog_sum _ _ _ fun k _ => ?_
        by_cases hm : m + ∑ j : Fin β.length, ((k j).val : ℤ) < 0
        · rw [hGen_neg hm, mul_zero, zero_mul]; exact isWeightedHomog_zero _
        · by_cases hs : (listSub β fun j => (k j).val).sum < 0
          · rw [Qprime_eq_zero_of_sum_neg' u hs, mul_zero]; exact isWeightedHomog_zero _
          · have h1 := isWeightedHomog_C (∏ j : Fin β.length, betaPoly u (k j).val)
            have h2 := isWeightedHomog_hGen (not_lt.mp hm)
            have h3 : IsWeightedHomog (listSub β fun j => (k j).val).sum.toNat
                (Qprime u (listSub β fun j => (k j).val)) := by
              intro d' hd'
              have hlen' : (listSub β fun j => (k j).val).length = n := by
                rw [listSub_length]; simpa using hlen
              have hw := Qprime_support_weight u n _ hlen' d' hd'
              exact ⟨hw.1, by omega⟩
            have h12 := isWeightedHomog_mul h1 h2
            rw [zero_add] at h12
            have h123 := isWeightedHomog_mul h12 h3
            have hsum_eq : (m + ∑ j : Fin β.length, ((k j).val : ℤ)).toNat +
                (listSub β fun j => (k j).val).sum.toNat = (m :: β).sum.toNat := by
              rw [listSub_sum] at hs ⊢
              rw [List.sum_cons]
              omega
            rwa [hsum_eq] at h123
      have h := hhom d hd
      exact ⟨h.1, by omega⟩

lemma Qprime_noZeroVar (u : Polynomial ℤ) (a : List ℤ) : NoZeroVar (Qprime u a) :=
  fun d hd => (Qprime_support_weight u a.length a rfl d hd).1

lemma Qprime_isWeightedHomog (u : Polynomial ℤ) {a : List ℤ} (h : 0 ≤ a.sum) :
    IsWeightedHomog a.sum.toNat (Qprime u a) := by
  intro d hd
  have hw := Qprime_support_weight u a.length a rfl d hd
  exact ⟨hw.1, by omega⟩

/-- Appending a trailing zero does not change `Qprime u a`. -/
lemma Qprime_append_zero (u : Polynomial ℤ) :
    ∀ (n : ℕ) (a : List ℤ), a.length = n → Qprime u (a ++ [0]) = Qprime u a
  | 0, [], _ => by
    simp only [List.nil_append]
    rw [Qprime_cons, Qprime_nil]
    rw [Fintype.sum_eq_single (fun j : Fin ([] : List ℤ).length => Fin.elim0 j)]
    · simp [listSub, hGen_zero, Qprime_nil]
    · intro k hk; exfalso; apply hk; funext j; exact Fin.elim0 j
  | 0, _ :: _, hlen => by simp at hlen
  | n + 1, [], hlen => by simp at hlen
  | n + 1, m :: β, hlen => by
    have hpos_eq : posSum (β ++ [0]) = posSum β := by
      simp [posSum]
    rw [List.cons_append, Qprime_cons_eq_sum_of_ge u m (β ++ [0]) (by rw [hpos_eq]),
      Qprime_cons]
    let B := posSum β
    -- Filter to `k` whose last coordinate is `0`.
    let lastIdx : Fin (β ++ [0]).length := ⟨β.length, by simp⟩
    let zeroLast : Finset (Fin (β ++ [0]).length → Fin (B + 1)) :=
      Finset.univ.filter fun k => (k lastIdx).val = 0
    have hfilter : (∑ k ∈ zeroLast,
        MvPolynomial.C (∏ j : Fin (β ++ [0]).length, betaPoly u (k j).val) *
        hGen (m + ∑ j : Fin (β ++ [0]).length, ((k j).val : ℤ)) *
        Qprime u (listSub (β ++ [0]) fun j => (k j).val)) =
      ∑ k : Fin (β ++ [0]).length → Fin (B + 1),
        MvPolynomial.C (∏ j : Fin (β ++ [0]).length, betaPoly u (k j).val) *
        hGen (m + ∑ j : Fin (β ++ [0]).length, ((k j).val : ℤ)) *
        Qprime u (listSub (β ++ [0]) fun j => (k j).val) := by
      refine Finset.sum_subset (Finset.subset_univ zeroLast) fun k _ hnot => ?_
      simp only [zeroLast, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hdrop_neg : ((listSub (β ++ [0]) fun j => (k j).val).drop β.length).sum < 0 := by
        have hlen_sub : (listSub (β ++ [0]) fun j => (k j).val).length = β.length + 1 := by
          simp [listSub]
        have hdrop_eq : (listSub (β ++ [0]) fun j => (k j).val).drop β.length =
            [-((k lastIdx).val : ℤ)] := by
          apply List.ext_get (by simp [hlen_sub])
          intro i h1 h2
          have hi0 : i = 0 := by simp at h2; omega
          subst hi0
          simp only [List.get_eq_getElem, List.getElem_drop, add_zero, List.getElem_singleton,
            listSub, List.getElem_ofFn, List.get_eq_getElem]
          have hget : (β ++ [0])[β.length]'(by simp) = 0 := by simp
          change (β ++ [0])[β.length]'(by simp) - ((k lastIdx).val : ℤ) = -((k lastIdx).val : ℤ)
          rw [hget, zero_sub]
        rw [hdrop_eq, List.sum_singleton]
        omega
      rw [Qprime_eq_zero_of_suffix_neg' u hdrop_neg, mul_zero]
    rw [← hfilter]
    symm
    refine Finset.sum_bij
      (fun (k : Fin β.length → Fin (B + 1)) _ (j : Fin (β ++ [0]).length) =>
        if h : j.val < β.length then k ⟨j.val, h⟩ else ⟨0, Nat.zero_lt_succ B⟩)
      ?_ ?_ ?_ ?_
    · intro k _
      simp only [zeroLast, Finset.mem_filter, Finset.mem_univ, true_and, lastIdx]
      simp
    · intro k₁ _ k₂ _ heq
      ext j
      have h := congrFun heq ⟨j.val, by simp⟩
      simpa [j.isLt] using congrArg Fin.val h
    · intro k hk
      simp only [zeroLast, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨fun j => k ⟨j.val, by simp⟩, Finset.mem_univ _, ?_⟩
      ext j
      by_cases hj : j.val < β.length
      · simp [hj]
      · have hj_eq : j = lastIdx := by
          apply Fin.ext; have := j.isLt; simp at this; dsimp [lastIdx]; omega
        subst hj_eq
        simp [lastIdx, hk]
    · intro k _
      let k' : Fin (β ++ [0]).length → Fin (B + 1) :=
        fun j => if h : j.val < β.length then k ⟨j.val, h⟩ else ⟨0, Nat.zero_lt_succ B⟩
      have hprod_eq : (∏ j : Fin (β ++ [0]).length, betaPoly u (k' j).val) =
          ∏ j : Fin β.length, betaPoly u (k j).val := by
        let e : Fin (β.length + 1) ≃ Fin (β ++ [0]).length := finCongr (by simp)
        rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
        have hlast : betaPoly u (k' (e (Fin.last β.length))).val = 1 := by
          have : ¬ (e (Fin.last β.length)).val < β.length := by simp [e]
          simp [k', this, betaPoly]
        rw [hlast, mul_one]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [k', e]
      have hsum_eq : (∑ j : Fin (β ++ [0]).length, ((k' j).val : ℤ)) =
          ∑ j : Fin β.length, ((k j).val : ℤ) := by
        let e : Fin (β.length + 1) ≃ Fin (β ++ [0]).length := finCongr (by simp)
        rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
        have hlast : ((k' (e (Fin.last β.length))).val : ℤ) = 0 := by
          have : ¬ (e (Fin.last β.length)).val < β.length := by simp [e]
          simp [k', this]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [k', e]
      have hsub_eq : listSub (β ++ [0]) (fun j => (k' j).val) =
          listSub β (fun j => (k j).val) ++ [0] := by
        apply List.ext_get (by simp [listSub])
        intro i h1 h2
        simp only [List.get_eq_getElem]
        by_cases hi : i < β.length
        · have hi_sub : i < (listSub β fun j => (k j).val).length := by simp [listSub, hi]
          rw [List.getElem_append_left hi_sub]
          simp only [listSub, List.getElem_ofFn, List.get_eq_getElem, List.getElem_append_left hi,
            k', hi, ↓reduceDIte]
        · have hi_eq : i = β.length := by simp [listSub] at h1; omega
          subst hi_eq
          have hge : (listSub β fun j => (k j).val).length ≤ β.length := by simp [listSub]
          rw [List.getElem_append_right hge]
          unfold listSub
          rw [List.getElem_ofFn]
          simp only [List.get_eq_getElem, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_singleton, List.length_ofFn, k', lt_irrefl, ↓reduceDIte, Fin.val_mk,
            Nat.cast_zero, sub_zero]
      have hlen' : (listSub β fun j => (k j).val).length = n := by
        rw [listSub_length]; simpa using hlen
      rw [hprod_eq, hsum_eq, hsub_eq, Qprime_append_zero u n _ hlen']

lemma Qprime_append_zero' (u : Polynomial ℤ) (a : List ℤ) :
    Qprime u (a ++ [0]) = Qprime u a :=
  Qprime_append_zero u a.length a rfl

/-- Upper-triangular raising-operator formula for `Qprime u (List.ofFn a)`. -/
lemma Qprime_eq_upper_sum (u : Polynomial ℤ) :
    ∀ (l : ℕ) (a : Fin l → ℤ) (M : ℕ), posSum (List.ofFn a) ≤ M →
      Qprime u (List.ofFn a) =
        ∑ κ : upperPairs l → Fin (M + 1),
          MvPolynomial.C (∏ p : upperPairs l, betaPoly u (κ p).val) *
          ∏ r : Fin l, hGen (a r +
            (∑ p : upperPairs l, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
            (∑ p : upperPairs l, if p.1.2 = r then ((κ p).val : ℤ) else 0))
  | 0, a, M, _ => by
    have hnil : List.ofFn a = [] := by simp
    rw [hnil, Qprime_nil]
    rw [Finset.sum_eq_single (fun p => Fin.elim0 p.1.1)]
    · simp
    · intro κ _ hκ; exfalso; apply hκ; ext p; exact Fin.elim0 p.1.1
    · intro h; exact absurd (Finset.mem_univ _) h
  | l + 1, a, M, hM => by
    rw [List.ofFn_succ]
    let β := List.ofFn (fun j : Fin l => a j.succ)
    have hMβ : posSum β ≤ M := by
      have h1 : posSum (a 0 :: β) = (a 0).toNat + posSum β := by simp [posSum]
      have h2 : posSum (a 0 :: β) ≤ M := by simpa [List.ofFn_succ, β] using hM
      omega
    rw [Qprime_cons_eq_sum_of_ge u (a 0) β hMβ]
    -- Split `upperPairs (l + 1)` into pairs `(0, j.succ)` and `(i.succ, j.succ)`.
    let ePair : (Fin l ⊕ upperPairs l) ≃ upperPairs (l + 1) :=
      { toFun := Sum.elim
          (fun j => ⟨(0, j.succ), by simp [upperPairs, Fin.succ_pos]⟩)
          (fun p => ⟨(p.1.1.succ, p.1.2.succ), by
            simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and]
            exact Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp p.2).2⟩)
        invFun := fun q =>
          if h0 : q.1.1 = 0 then
            Sum.inl (q.1.2.pred (by
              have hlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp q.2).2
              rw [h0] at hlt; exact ne_of_gt hlt))
          else
            Sum.inr ⟨(q.1.1.pred h0, q.1.2.pred (by
              have hlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp q.2).2
              exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt))), by
              simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                true_and]
              rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
              exact (Finset.mem_filter.mp q.2).2⟩
        left_inv := fun x => by
          cases x with
          | inl j => simp
          | inr p =>
            simp only [Sum.elim_inr, Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ]
        right_inv := fun q => by
          by_cases h0 : q.1.1 = 0
          · simp only [h0, ↓reduceDIte, Sum.elim_inl]
            apply Subtype.ext; apply Prod.ext
            · exact h0.symm
            · exact Fin.succ_pred q.1.2 (by
                have hlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp q.2).2
                rw [h0] at hlt; exact ne_of_gt hlt)
          · simp only [h0, ↓reduceDIte, Sum.elim_inr]
            apply Subtype.ext; apply Prod.ext
            · exact Fin.succ_pred q.1.1 h0
            · exact Fin.succ_pred q.1.2 (by
                have hlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp q.2).2
                exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt)) }
    let eFun : ((Fin l → Fin (M + 1)) × (upperPairs l → Fin (M + 1))) ≃
        (upperPairs (l + 1) → Fin (M + 1)) :=
      (Equiv.sumArrowEquivProdArrow (Fin l) (upperPairs l) (Fin (M + 1))).symm.trans
        (Equiv.arrowCongr ePair (Equiv.refl _))
    rw [← Equiv.sum_comp eFun, Fintype.sum_prod_type]
    -- Also align `Fin β.length` with `Fin l`.
    let eLen : Fin l ≃ Fin β.length := finCongr (by simp [β])
    rw [← Equiv.sum_comp (Equiv.arrowCongr eLen (Equiv.refl _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub_ofFn : listSub β (fun j => (k (eLen.symm j)).val) =
        List.ofFn (fun j : Fin l => a j.succ - ((k j).val : ℤ)) := by
      apply List.ext_get (by simp [listSub, β])
      intro i h1 h2
      simp [listSub, β, eLen]
    have hMsub : posSum (List.ofFn (fun j : Fin l => a j.succ - ((k j).val : ℤ))) ≤ M := by
      rw [← hsub_ofFn]
      exact le_trans (listSub_posSum_le β _) hMβ
    have hIH := Qprime_eq_upper_sum u l (fun j : Fin l => a j.succ - ((k j).val : ℤ)) M hMsub
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
    rw [hsub_ofFn, hIH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hprod_k : (∏ j : Fin β.length, betaPoly u (k (eLen.symm j)).val) =
        ∏ j : Fin l, betaPoly u (k j).val :=
      Equiv.prod_comp eLen.symm (fun j => betaPoly u (k j).val)
    have hsum_k : (∑ j : Fin β.length, ((k (eLen.symm j)).val : ℤ)) =
        ∑ j : Fin l, ((k j).val : ℤ) :=
      Equiv.sum_comp eLen.symm (fun j => ((k j).val : ℤ))
    have hprod_beta : (∏ p : upperPairs (l + 1), betaPoly u (eFun (k, κ) p).val) =
        (∏ j : Fin l, betaPoly u (k j).val) * (∏ p : upperPairs l, betaPoly u (κ p).val) := by
      rw [← Equiv.prod_comp ePair, Fintype.prod_sum_type]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j _ => by simp [eFun, ePair])
        (Finset.prod_congr rfl fun p _ => by simp [eFun, ePair])
    have hprod_h : (∏ r : Fin (l + 1), hGen (a r +
          (∑ p : upperPairs (l + 1), if p.1.1 = r then ((eFun (k, κ) p).val : ℤ) else 0) -
          (∑ p : upperPairs (l + 1), if p.1.2 = r then ((eFun (k, κ) p).val : ℤ) else 0))) =
        hGen (a 0 + ∑ j : Fin l, ((k j).val : ℤ)) *
        ∏ r : Fin l, hGen ((a r.succ - ((k r).val : ℤ)) +
          (∑ p : upperPairs l, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
          (∑ p : upperPairs l, if p.1.2 = r then ((κ p).val : ℤ) else 0)) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · congr 1
        have hs1 : (∑ p : upperPairs (l + 1), if p.1.1 = 0 then ((eFun (k, κ) p).val : ℤ) else 0) =
            ∑ j : Fin l, ((k j).val : ℤ) := by
          rw [← Equiv.sum_comp ePair, Fintype.sum_sum_type]
          have h1 : (∑ j : Fin l, if (ePair (Sum.inl j)).1.1 = 0 then
              ((eFun (k, κ) (ePair (Sum.inl j))).val : ℤ) else 0) =
              ∑ j : Fin l, ((k j).val : ℤ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [eFun, ePair]
          have h2 : (∑ p : upperPairs l, if (ePair (Sum.inr p)).1.1 = 0 then
              ((eFun (k, κ) (ePair (Sum.inr p))).val : ℤ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [ePair, Fin.succ_ne_zero]
          rw [h1, h2, add_zero]
        have hs2 : (∑ p : upperPairs (l + 1), if p.1.2 = 0 then ((eFun (k, κ) p).val : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          have hlt : p.1.1 < p.1.2 := (Finset.mem_filter.mp p.2).2
          have hne : p.1.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt)
          simp [hne]
        rw [hs1, hs2, sub_zero]
      · refine Finset.prod_congr rfl fun r _ => ?_
        congr 1
        have hs1 : (∑ p : upperPairs (l + 1),
              if p.1.1 = r.succ then ((eFun (k, κ) p).val : ℤ) else 0) =
            ∑ p : upperPairs l, if p.1.1 = r then ((κ p).val : ℤ) else 0 := by
          rw [← Equiv.sum_comp ePair, Fintype.sum_sum_type]
          have h1 : (∑ j : Fin l, if (ePair (Sum.inl j)).1.1 = r.succ then
              ((eFun (k, κ) (ePair (Sum.inl j))).val : ℤ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [ePair, (Fin.succ_ne_zero r).symm]
          have h2 : (∑ p : upperPairs l, if (ePair (Sum.inr p)).1.1 = r.succ then
              ((eFun (k, κ) (ePair (Sum.inr p))).val : ℤ) else 0) =
              ∑ p : upperPairs l, if p.1.1 = r then ((κ p).val : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp [eFun, ePair, Fin.succ_inj]
          rw [h1, zero_add, h2]
        have hs2 : (∑ p : upperPairs (l + 1),
              if p.1.2 = r.succ then ((eFun (k, κ) p).val : ℤ) else 0) =
            ((k r).val : ℤ) + ∑ p : upperPairs l, if p.1.2 = r then ((κ p).val : ℤ) else 0 := by
          rw [← Equiv.sum_comp ePair, Fintype.sum_sum_type]
          congr 1
          · rw [Finset.sum_eq_single r]
            · simp [eFun, ePair]
            · intro j _ hne
              simp [ePair, Fin.succ_inj, hne]
            · intro h; exact absurd (Finset.mem_univ r) h
          · refine Finset.sum_congr rfl fun p _ => ?_
            simp [eFun, ePair, Fin.succ_inj]
        rw [hs1, hs2]; ring
    rw [hprod_k, hsum_k, hprod_beta, hprod_h, map_mul]
    ring

/-! ### Skewing Ring Homomorphism `H^⊥(v)` and `h_s^⊥` -/

/-- Ring homomorphism `H^⊥(v) : Λ[t] →+* Λ[t][v]` sending `h_k ↦ ∑_{r=0}^k v^r h_{k - r}`. -/
noncomputable def HPerpPoly : LambdaT →+* Polynomial LambdaT :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun k =>
    if k = 0 then 0
    else ∑ r ∈ Finset.range (k + 1), Polynomial.monomial r (hGen ((k : ℤ) - (r : ℤ)))

/-- Skewing operator `h_s^⊥ : Λ[t] → Λ[t]` extracted as the `v^s`-coefficient of `H^⊥(v)`. -/
noncomputable def hPerp (s : ℕ) (f : LambdaT) : LambdaT :=
  (HPerpPoly f).coeff s

lemma hPerp_zero_arg (s : ℕ) : hPerp s 0 = 0 := by
  simp [hPerp]

lemma hPerp_add (s : ℕ) (f g : LambdaT) : hPerp s (f + g) = hPerp s f + hPerp s g := by
  simp [hPerp]

lemma hPerp_C_mul (s : ℕ) (p : Polynomial ℤ) (f : LambdaT) :
    hPerp s (MvPolynomial.C p * f) = MvPolynomial.C p * hPerp s f := by
  unfold hPerp
  rw [map_mul]
  have hC : HPerpPoly (MvPolynomial.C p) = Polynomial.C (MvPolynomial.C p) := by
    simp [HPerpPoly]
  rw [hC, Polynomial.coeff_C_mul]

lemma hPerp_sum {ι : Type*} (s : ℕ) (S : Finset ι) (f : ι → LambdaT) :
    hPerp s (∑ i ∈ S, f i) = ∑ i ∈ S, hPerp s (f i) := by
  unfold hPerp
  rw [map_sum, Polynomial.finsetSum_coeff]

/-- Exact action of `HPerpPoly` on `hGen m` for EVERY `m : ℤ` and `s : ℕ`. -/
lemma HPerpPoly_hGen_coeff (m : ℤ) (s : ℕ) :
    (HPerpPoly (hGen m)).coeff s = hGen (m - (s : ℤ)) := by
  by_cases hneg : m < 0
  · rw [hGen_neg hneg, map_zero, Polynomial.coeff_zero, hGen_neg (by omega)]
  · by_cases h0 : m = 0
    · subst h0
      rw [hGen_zero, map_one, Polynomial.coeff_one]
      cases s with
      | zero => simp [hGen_zero]
      | succ s =>
        rw [if_neg (Nat.succ_ne_zero s), hGen_neg (by omega)]
    · have hmpos : 0 < m := by omega
      have hne0 : m.toNat ≠ 0 := by omega
      rw [hGen_pos hmpos]
      have hval : HPerpPoly (MvPolynomial.X m.toNat) =
          ∑ r ∈ Finset.range (m.toNat + 1), Polynomial.monomial r (hGen ((m.toNat : ℤ) - (r : ℤ))) := by
        simp [HPerpPoly, hne0]
      rw [hval, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      by_cases hs : s ≤ m.toNat
      · rw [Finset.sum_eq_single s]
        · rw [if_pos rfl, show (m.toNat : ℤ) = m by omega]
        · intro r _ hne; rw [if_neg hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [Finset.sum_eq_zero, hGen_neg (by omega)]
        intro r hr
        have hlt : r < m.toNat + 1 := Finset.mem_range.mp hr
        rw [if_neg (by omega)]

/-- `HPerpPoly (hGen m)` as a finite sum over `Fin (B + 1)` whenever `m ≤ B`. -/
lemma HPerpPoly_hGen_eq_sum (m : ℤ) {B : ℕ} (hB : m ≤ (B : ℤ)) :
    HPerpPoly (hGen m) = ∑ r : Fin (B + 1), Polynomial.monomial r.val (hGen (m - (r.val : ℤ))) := by
  ext s
  rw [HPerpPoly_hGen_coeff, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hs : s ≤ B
  · rw [Finset.sum_eq_single ⟨s, by omega⟩]
    · simp
    · intro r _ hne; rw [if_neg (fun h => hne (Fin.ext h))]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [Finset.sum_eq_zero]
    · rw [hGen_neg (by omega)]
    · intro r _
      have hr : r.val < B + 1 := r.isLt
      rw [if_neg (by omega)]

/-- `HPerpPoly` applied to a monomial `d` with `d 0 = 0` has degree `≤ hWeight d`. -/
lemma HPerpPoly_monomial_coeff_eq_zero {d : ℕ →₀ ℕ} (hd0 : d 0 = 0)
    (c : Polynomial ℤ) {s : ℕ} (hs : hWeight d < s) :
    (HPerpPoly (MvPolynomial.monomial d c)).coeff s = 0 := by
  have hdeg : ∀ (f : ℕ →₀ ℕ), f 0 = 0 →
      (HPerpPoly (MvPolynomial.monomial f 1)).natDegree ≤ hWeight f := by
    intro f
    induction f using Finsupp.induction with
    | zero => intro _; simp [hWeight_zero]
    | single_add k e f hkf he ih =>
      intro hf0
      have hk0 : k ≠ 0 := by
        intro hk; subst hk
        have hadd : ((Finsupp.single (0 : ℕ) e + f : ℕ →₀ ℕ) 0) = e + f 0 := by simp
        rw [hf0] at hadd; omega
      have hf0' : f 0 = 0 := by
        have hadd : ((Finsupp.single k e + f : ℕ →₀ ℕ) 0) = f 0 := by simp [hk0.symm]
        rw [hf0] at hadd; exact hadd.symm
      have hmon : MvPolynomial.monomial (Finsupp.single k e + f) (1 : Polynomial ℤ) =
          (MvPolynomial.X k) ^ e * MvPolynomial.monomial f 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      rw [hmon, map_mul, map_pow, hWeight_add, hWeight_single]
      have hXk : (HPerpPoly (MvPolynomial.X k)).natDegree ≤ k := by
        have hval : HPerpPoly (MvPolynomial.X k) =
            ∑ r ∈ Finset.range (k + 1), Polynomial.monomial r (hGen ((k : ℤ) - (r : ℤ))) := by
          simp [HPerpPoly, hk0]
        rw [hval]
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le k, fun r hr => ?_⟩
        have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact le_trans (Polynomial.natDegree_monomial_le _) hrle
      calc (HPerpPoly (MvPolynomial.X k) ^ e * HPerpPoly (MvPolynomial.monomial f 1)).natDegree
          ≤ (HPerpPoly (MvPolynomial.X k) ^ e).natDegree +
            (HPerpPoly (MvPolynomial.monomial f 1)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ e * (HPerpPoly (MvPolynomial.X k)).natDegree + hWeight f :=
            add_le_add Polynomial.natDegree_pow_le (ih hf0')
        _ ≤ e * k + hWeight f := add_le_add (Nat.mul_le_mul_left e hXk) le_rfl
        _ = k * e + hWeight f := by rw [mul_comm]
  have hfac : MvPolynomial.monomial d c = MvPolynomial.C c * MvPolynomial.monomial d 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hfac, map_mul]
  have hC : HPerpPoly (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    simp [HPerpPoly]
  rw [hC, Polynomial.coeff_C_mul]
  have h0 : (HPerpPoly (MvPolynomial.monomial d 1)).coeff s = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg d hd0) hs)
  rw [h0, mul_zero]

/-- Maximum weighted degree of monomials in `f ∈ Λ[t]`. -/
noncomputable def maxWeight (f : LambdaT) : ℕ :=
  f.support.sup hWeight

lemma hPerp_eq_zero_of_gt_maxWeight {f : LambdaT} (hf : NoZeroVar f)
    {s : ℕ} (hs : maxWeight f < s) : hPerp s f = 0 := by
  unfold hPerp
  rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hle : hWeight d ≤ maxWeight f := Finset.le_sup (f := hWeight) hd
  exact HPerpPoly_monomial_coeff_eq_zero (hf d hd) (f.coeff d) (lt_of_le_of_lt hle hs)

/-- Key formula: `H^⊥(v)(Q'_a(u)) = ∑_r v^(∑ r_j) Q'_{a - r}(u)` for any `B ≥ posSum a`. -/
lemma HPerpPoly_Qprime (u : Polynomial ℤ) :
    ∀ (n : ℕ) (a : List ℤ), a.length = n → ∀ B : ℕ, posSum a ≤ B →
      HPerpPoly (Qprime u a) =
        ∑ r : Fin a.length → Fin (B + 1),
          Polynomial.monomial (∑ j : Fin a.length, (r j).val)
            (Qprime u (listSub a fun j => (r j).val))
  | 0, [], _, B, _ => by
    rw [Qprime_nil, map_one]
    rw [Fintype.sum_eq_single (fun j : Fin ([] : List ℤ).length => Fin.elim0 j)]
    · simp [listSub, Qprime_nil]
    · intro r hr; exfalso; apply hr; funext j; exact Fin.elim0 j
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | n + 1, [], hlen, _, _ => by simp at hlen
  | n + 1, m :: β, hlen, B, hB => by
    have hpos_split : posSum (m :: β) = m.toNat + posSum β := by simp [posSum]
    have hBβ : posSum β ≤ B := by omega
    rw [Qprime_cons_eq_sum_of_ge u m β hBβ, map_sum]
    -- Expand `HPerpPoly` on each summand `k`.
    have hterm : ∀ k : Fin β.length → Fin (B + 1),
        HPerpPoly (MvPolynomial.C (∏ j : Fin β.length, betaPoly u (k j).val) *
            hGen (m + ∑ j : Fin β.length, ((k j).val : ℤ)) *
            Qprime u (listSub β fun j => (k j).val)) =
        ∑ r₀ : Fin (B + 1), ∑ r : Fin β.length → Fin (B + 1),
          Polynomial.monomial (r₀.val + ∑ j : Fin β.length, (r j).val)
            (MvPolynomial.C (∏ j : Fin β.length, betaPoly u (k j).val) *
              hGen ((m - (r₀.val : ℤ)) + ∑ j : Fin β.length, ((k j).val : ℤ)) *
              Qprime u (listSub (listSub β fun j => (r j).val)
                (fun j => (k (j.cast (listSub_length β _))).val))) := by
      intro k
      by_cases hneg_sub : (listSub β fun j => (k j).val).sum < 0
      · rw [Qprime_eq_zero_of_sum_neg' u hneg_sub, mul_zero, map_zero]
        symm
        refine Finset.sum_eq_zero fun r₀ _ => Finset.sum_eq_zero fun r _ => ?_
        have hsub2 : (listSub (listSub β fun j => (r j).val)
            (fun j => (k (j.cast (listSub_length β _))).val)).sum < 0 := by
          rw [listSub_listSub, listSub_sum]
          rw [listSub_sum] at hneg_sub
          have hle : ∑ j : Fin β.length, ((k j).val : ℤ) ≤
              ∑ j : Fin β.length, (((r j).val + (k j).val : ℕ) : ℤ) := by
            refine Finset.sum_le_sum fun j _ => ?_; push_cast; omega
          simp only [fin_cast_cast, Fin.cast_eq_self]
          omega
        rw [Qprime_eq_zero_of_sum_neg' u hsub2, mul_zero, Polynomial.monomial_zero_right]
      · -- Here `∑ k_j ≤ posSum β`, so `m + ∑ k_j ≤ m.toNat + posSum β = posSum (m :: β) ≤ B`.
        have hsum_k_le : ∑ j : Fin β.length, ((k j).val : ℤ) ≤ (posSum β : ℤ) := by
          rw [listSub_sum] at hneg_sub
          have := sum_le_posSum β
          omega
        have hm_le_B : m + ∑ j : Fin β.length, ((k j).val : ℤ) ≤ (B : ℤ) := by omega
        have hlen' : (listSub β fun j => (k j).val).length = n := by
          rw [listSub_length]; simpa using hlen
        have hB' : posSum (listSub β fun j => (k j).val) ≤ B :=
          le_trans (listSub_posSum_le β _) hBβ
        have hIH := HPerpPoly_Qprime u n (listSub β fun j => (k j).val) hlen' B hB'
        rw [map_mul, map_mul]
        have hC : HPerpPoly (MvPolynomial.C (∏ j : Fin β.length, betaPoly u (k j).val)) =
            Polynomial.C (MvPolynomial.C (∏ j : Fin β.length, betaPoly u (k j).val)) := by
          simp [HPerpPoly]
        rw [hC, HPerpPoly_hGen_eq_sum _ hm_le_B, hIH]
        -- Re-index `Fin (listSub β _).length` to `Fin β.length` inside `hIH`.
        let eL : Fin β.length ≃ Fin (listSub β fun j => (k j).val).length :=
          finCongr (listSub_length β _).symm
        rw [← Equiv.sum_comp (Equiv.arrowCongr eL (Equiv.refl _))]
        rw [Finset.mul_sum (a := Polynomial.C (MvPolynomial.C (∏ j : Fin β.length, betaPoly u (k j).val)))]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsum_r : (∑ j : Fin (listSub β fun j => (k j).val).length,
            ((Equiv.arrowCongr eL (Equiv.refl _) r j).val : ℕ)) =
            ∑ j : Fin β.length, (r j).val :=
          Equiv.sum_comp eL.symm (fun j => (r j).val)
        have hsub_comm :
            listSub (listSub β fun j => (k j).val)
              (fun j => (Equiv.arrowCongr eL (Equiv.refl _) r j).val) =
            listSub (listSub β fun j => (r j).val)
              (fun j => (k (j.cast (listSub_length β _))).val) := by
          rw [listSub_listSub, listSub_listSub]
          congr 1; funext j
          simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, eL,
            finCongr_symm, finCongr_apply, fin_cast_cast, Fin.cast_eq_self]
          exact Nat.add_comm _ _
        rw [hsum_r, hsub_comm, Polynomial.C_mul_monomial, Polynomial.monomial_mul_monomial]
        refine congrArg (Polynomial.monomial _) ?_
        rw [show m + ∑ j : Fin β.length, ((k j).val : ℤ) - (r₀.val : ℤ) =
            (m - (r₀.val : ℤ)) + ∑ j : Fin β.length, ((k j).val : ℤ) by ring]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap : (∑ r₀ : Fin (B + 1), ∑ k : Fin β.length → Fin (B + 1),
          ∑ r : Fin β.length → Fin (B + 1),
            Polynomial.monomial (r₀.val + ∑ j : Fin β.length, (r j).val)
              (MvPolynomial.C (∏ j : Fin β.length, betaPoly u (k j).val) *
                hGen ((m - (r₀.val : ℤ)) + ∑ j : Fin β.length, ((k j).val : ℤ)) *
                Qprime u (listSub (listSub β fun j => (r j).val)
                  (fun j => (k (j.cast (listSub_length β _))).val)))) =
        ∑ r₀ : Fin (B + 1), ∑ r : Fin β.length → Fin (B + 1),
          Polynomial.monomial (r₀.val + ∑ j : Fin β.length, (r j).val)
            (Qprime u ((m - (r₀.val : ℤ)) :: listSub β fun j => (r j).val)) := by
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← map_sum (Polynomial.monomial (r₀.val + ∑ j : Fin β.length, (r j).val))]
      congr 1
      have hBr : posSum (listSub β fun j => (r j).val) ≤ B :=
        le_trans (listSub_posSum_le β _) hBβ
      rw [Qprime_cons_eq_sum_of_ge u (m - (r₀.val : ℤ)) (listSub β fun j => (r j).val) hBr]
      let eL : Fin β.length ≃ Fin (listSub β fun j => (r j).val).length :=
        finCongr (listSub_length β _).symm
      rw [← Equiv.sum_comp (Equiv.arrowCongr eL (Equiv.refl _))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hprod_k : (∏ j : Fin (listSub β fun j => (r j).val).length,
            betaPoly u ((Equiv.arrowCongr eL (Equiv.refl _) k j).val)) =
          ∏ j : Fin β.length, betaPoly u (k j).val :=
        Equiv.prod_comp eL.symm (fun j => betaPoly u (k j).val)
      have hsum_k : (∑ j : Fin (listSub β fun j => (r j).val).length,
            (((Equiv.arrowCongr eL (Equiv.refl _) k j).val : ℤ))) =
          ∑ j : Fin β.length, ((k j).val : ℤ) :=
        Equiv.sum_comp eL.symm (fun j => ((k j).val : ℤ))
      rw [hprod_k, hsum_k]
      rfl
    rw [hswap]
    -- Reassemble `(r₀, r)` into `Fin (m :: β).length → Fin (B + 1)`.
    let eHead : (Fin (B + 1) × (Fin β.length → Fin (B + 1))) ≃
        (Fin (m :: β).length → Fin (B + 1)) :=
      { toFun := fun p => Fin.cases p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨r₀, r⟩ => by simp
        right_inv := fun f => by
          ext j; refine Fin.cases ?_ ?_ j <;> simp }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eHead]
    refine Finset.sum_congr rfl fun ⟨r₀, r⟩ _ => ?_
    have hsum_eq : (∑ j : Fin (m :: β).length, (eHead (r₀, r) j).val) =
        r₀.val + ∑ j : Fin β.length, (r j).val := by
      change (∑ j : Fin (β.length + 1), (eHead (r₀, r) j).val) = _
      rw [Fin.sum_univ_succ]; rfl
    have hlist_eq : listSub (m :: β) (fun j => (eHead (r₀, r) j).val) =
        (m - (r₀.val : ℤ)) :: listSub β (fun j => (r j).val) := by
      rw [listSub, List.ofFn_succ]; rfl
    rw [hsum_eq, hlist_eq]

lemma hPerp_Qprime (u : Polynomial ℤ) (a : List ℤ) {B : ℕ} (hB : posSum a ≤ B) (s : ℕ) :
    hPerp s (Qprime u a) =
      ∑ r : Fin a.length → Fin (B + 1),
        if (∑ j : Fin a.length, (r j).val) = s then
          Qprime u (listSub a fun j => (r j).val)
        else 0 := by
  unfold hPerp
  rw [HPerpPoly_Qprime u a.length a rfl B hB, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.coeff_monomial]

/-! ### Positive Row-Insertion Operator `C_m`, Lemma 3.2, and Lemma 3.3 -/

/-- Positive row-insertion operator `C_m(f) = ∑_{s ≥ 0} X^s * h_{m + s} * h_s^⊥(f)`. -/
noncomputable def C_op (m : ℤ) (f : LambdaT) : LambdaT :=
  ∑ s ∈ Finset.range (maxWeight f + 1),
    MvPolynomial.C (Polynomial.X ^ s) * hGen (m + (s : ℤ)) * hPerp s f

lemma C_op_eq_sum_of_ge (m : ℤ) {f : LambdaT} (hf : NoZeroVar f)
    {D : ℕ} (hD : maxWeight f ≤ D) :
    C_op m f = ∑ s ∈ Finset.range (D + 1),
      MvPolynomial.C (Polynomial.X ^ s) * hGen (m + (s : ℤ)) * hPerp s f := by
  unfold C_op
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun s _ hnot => ?_
  have hgt : maxWeight f < s := by
    rw [Finset.mem_range] at hnot; omega
  rw [hPerp_eq_zero_of_gt_maxWeight hf hgt, mul_zero]

lemma C_op_zero (m : ℤ) : C_op m 0 = 0 := by
  simp [C_op, hPerp_zero_arg]

lemma C_op_add (m : ℤ) {f g : LambdaT} (hf : NoZeroVar f) (hg : NoZeroVar g) :
    C_op m (f + g) = C_op m f + C_op m g := by
  let D := max (maxWeight f) (maxWeight g)
  have hfg : maxWeight (f + g) ≤ D := by
    unfold maxWeight
    rw [Finset.sup_le_iff]
    intro d hd
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
    · exact le_trans (Finset.le_sup (f := hWeight) h1) (le_max_left _ _)
    · exact le_trans (Finset.le_sup (f := hWeight) h2) (le_max_right _ _)
  rw [C_op_eq_sum_of_ge m (noZeroVar_add hf hg) hfg,
    C_op_eq_sum_of_ge m hf (le_max_left _ _),
    C_op_eq_sum_of_ge m hg (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hPerp_add, mul_add]

lemma C_op_C_mul (m : ℤ) (p : Polynomial ℤ) {f : LambdaT} (hf : NoZeroVar f) :
    C_op m (MvPolynomial.C p * f) = MvPolynomial.C p * C_op m f := by
  have hle : maxWeight (MvPolynomial.C p * f) ≤ maxWeight f := by
    unfold maxWeight
    rw [Finset.sup_le_iff]
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd
    exact Finset.le_sup (f := hWeight) (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hd))
  rw [C_op_eq_sum_of_ge m (noZeroVar_mul (noZeroVar_C p) hf) hle, C_op, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hPerp_C_mul]; ring

lemma C_op_sum {ι : Type*} (m : ℤ) (S : Finset ι) (f : ι → LambdaT)
    (hf : ∀ i ∈ S, NoZeroVar (f i)) :
    C_op m (∑ i ∈ S, f i) = ∑ i ∈ S, C_op m (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [C_op_zero]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      C_op_add m (hf a (Finset.mem_insert_self a S))
        (noZeroVar_sum S f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Explicit action of `C_m` on `Q'_β(u)`. -/
lemma C_op_Qprime (u : Polynomial ℤ) (m : ℤ) (β : List ℤ) {B : ℕ} (hB : posSum β ≤ B) :
    C_op m (Qprime u β) =
      ∑ r : Fin β.length → Fin (B + 1),
        MvPolynomial.C (Polynomial.X ^ (∑ j : Fin β.length, (r j).val)) *
        hGen (m + ∑ j : Fin β.length, ((r j).val : ℤ)) *
        Qprime u (listSub β fun j => (r j).val) := by
  have hmw : maxWeight (Qprime u β) ≤ posSum β := by
    unfold maxWeight
    rw [Finset.sup_le_iff]
    intro d hd
    have hw := Qprime_support_weight u β.length β rfl d hd
    have hle := sum_le_posSum β
    omega
  rw [C_op_eq_sum_of_ge m (Qprime_noZeroVar u β) (le_trans hmw hB)]
  simp_rw [hPerp_Qprime u β hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr_le : ∑ j : Fin β.length, (r j).val ≤ B
  · rw [Finset.sum_eq_single (∑ j : Fin β.length, (r j).val)]
    · simp only [↓reduceIte, Nat.cast_sum]
    · intro s _ hne; rw [if_neg (Ne.symm hne), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have hneg : (listSub β fun j => (r j).val).sum < 0 := by
      rw [listSub_sum]
      have hle := sum_le_posSum β
      have hgt : (B : ℤ) < ∑ j : Fin β.length, ((r j).val : ℤ) := by
        rw [← Nat.cast_sum]; exact_mod_cast not_le.mp hr_le
      omega
    rw [Qprime_eq_zero_of_sum_neg' u hneg, mul_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs <;> simp

/-- Telescoping sum `∑_{k=0}^c β(X, k) = X^c`. -/
lemma sum_betaPoly_X (c : ℕ) :
    ∑ k ∈ Finset.range (c + 1), betaPoly Polynomial.X k = Polynomial.X ^ c := by
  induction c with
  | zero => simp [betaPoly]
  | succ c ih =>
    rw [Finset.sum_range_succ, ih, betaPoly, pow_succ]
    ring

/-- Jandhyala Lemma 3.2: `h^⊥_{N - m} Q'_{N :: η}(X) = C_m Q'_η(X)` whenever `m + posSum η ≤ N`. -/
lemma hPerp_Qprime_cons_eq_C_op (η : List ℤ) (m N : ℤ)
    (hN : m + (posSum η : ℤ) ≤ N) :
    hPerp (N - m).toNat (Qprime Polynomial.X (N :: η)) = C_op m (Qprime Polynomial.X η) := by
  let R : ℕ := (N - m).toNat
  have hR_eq : (R : ℤ) = N - m := Int.toNat_of_nonneg (by omega)
  have hpos_η_le_R : posSum η ≤ R := by omega
  let B : ℕ := max (posSum (N :: η)) R
  have hB_cons : posSum (N :: η) ≤ B := le_max_left _ _
  have hR_le_B : R ≤ B := le_max_right _ _
  have hpos_η_le_B : posSum η ≤ B := le_trans hpos_η_le_R hR_le_B
  rw [hPerp_Qprime Polynomial.X (N :: η) hB_cons R, C_op_Qprime Polynomial.X m η hpos_η_le_B]
  -- Split `Fin (N :: η).length → Fin (B + 1)` into `(r₀, r)`.
  let eHead : (Fin (B + 1) × (Fin η.length → Fin (B + 1))) ≃
      (Fin (N :: η).length → Fin (B + 1)) :=
    { toFun := fun p => Fin.cases p.1 p.2
      invFun := fun f => (f 0, fun j => f j.succ)
      left_inv := fun ⟨r₀, r⟩ => by simp
      right_inv := fun f => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
  rw [← Equiv.sum_comp eHead, Fintype.sum_prod_type]
  -- Collapse the `r₀` sum: for each `r` with `∑ r_j ≤ R`, unique `r₀ = R - ∑ r_j`.
  rw [Finset.sum_comm]
  have hcollapse :
      (∑ r : Fin η.length → Fin (B + 1), ∑ r₀ : Fin (B + 1),
        if (∑ j : Fin (N :: η).length, (eHead (r₀, r) j).val) = R then
          Qprime Polynomial.X (listSub (N :: η) fun j => (eHead (r₀, r) j).val)
        else 0) =
      ∑ r : Fin η.length → Fin (B + 1),
        Qprime Polynomial.X ((m + ∑ j : Fin η.length, ((r j).val : ℤ)) ::
          listSub η fun j => (r j).val) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsum_head : ∀ r₀ : Fin (B + 1),
        (∑ j : Fin (N :: η).length, (eHead (r₀, r) j).val) =
          r₀.val + ∑ j : Fin η.length, (r j).val := by
      intro r₀
      change (∑ j : Fin (η.length + 1), (eHead (r₀, r) j).val) = _
      rw [Fin.sum_univ_succ]; rfl
    have hlist_head : ∀ r₀ : Fin (B + 1),
        listSub (N :: η) (fun j => (eHead (r₀, r) j).val) =
          (N - (r₀.val : ℤ)) :: listSub η (fun j => (r j).val) := by
      intro r₀; rw [listSub, List.ofFn_succ]; rfl
    simp_rw [hsum_head, hlist_head]
    by_cases hr_le : ∑ j : Fin η.length, (r j).val ≤ R
    · let r₀' : Fin (B + 1) := ⟨R - ∑ j : Fin η.length, (r j).val, by omega⟩
      rw [Finset.sum_eq_single r₀']
      · have hsum_r0 : r₀'.val + ∑ j : Fin η.length, (r j).val = R := by
          dsimp [r₀']; omega
        rw [if_pos hsum_r0]
        congr 2
        have hN_sub : N - (r₀'.val : ℤ) = m + ∑ j : Fin η.length, ((r j).val : ℤ) := by
          dsimp [r₀']
          rw [Nat.cast_sub hr_le, Nat.cast_sum, hR_eq]
          ring
        rw [hN_sub]
      · intro r₀ _ hne
        rw [if_neg]
        intro heq
        apply hne; apply Fin.ext; dsimp [r₀']; omega
      · intro hnot; exact absurd (Finset.mem_univ r₀') hnot
    · have hsub_neg : (listSub η fun j => (r j).val).sum < 0 := by
        rw [listSub_sum]
        have hle := sum_le_posSum η
        have hgt : (R : ℤ) < ∑ j : Fin η.length, ((r j).val : ℤ) := by
          rw [← Nat.cast_sum]; exact_mod_cast not_le.mp hr_le
        omega
      have hzero_rhs : Qprime Polynomial.X ((m + ∑ j : Fin η.length, ((r j).val : ℤ)) ::
          listSub η fun j => (r j).val) = 0 :=
        Qprime_eq_zero_of_suffix_neg' Polynomial.X (p := 1) (by simpa using hsub_neg)
      rw [hzero_rhs]
      refine Finset.sum_eq_zero fun r₀ _ => ?_
      rw [if_neg (by omega)]
  rw [hcollapse]
  -- Expand each `Qprime X ((m + |r|) :: (η - r))` with bound `B` and group by `c_j = r_j + k_j`.
  have hexpand : ∀ r : Fin η.length → Fin (B + 1),
      Qprime Polynomial.X ((m + ∑ j : Fin η.length, ((r j).val : ℤ)) ::
          listSub η fun j => (r j).val) =
        ∑ k : Fin η.length → Fin (B + 1),
          MvPolynomial.C (∏ j : Fin η.length, betaPoly Polynomial.X (k j).val) *
          hGen (m + ∑ j : Fin η.length, (((r j).val + (k j).val : ℕ) : ℤ)) *
          Qprime Polynomial.X (listSub η fun j => (r j).val + (k j).val) := by
    intro r
    have hBr : posSum (listSub η fun j => (r j).val) ≤ B :=
      le_trans (listSub_posSum_le η _) hpos_η_le_B
    rw [Qprime_cons_eq_sum_of_ge Polynomial.X _ _ hBr]
    let eL : Fin η.length ≃ Fin (listSub η fun j => (r j).val).length :=
      finCongr (listSub_length η _).symm
    rw [← Equiv.sum_comp (Equiv.arrowCongr eL (Equiv.refl _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hprod_k : (∏ j : Fin (listSub η fun j => (r j).val).length,
          betaPoly Polynomial.X ((Equiv.arrowCongr eL (Equiv.refl _) k j).val)) =
        ∏ j : Fin η.length, betaPoly Polynomial.X (k j).val :=
      Equiv.prod_comp eL.symm (fun j => betaPoly Polynomial.X (k j).val)
    have hsum_k : (∑ j : Fin (listSub η fun j => (r j).val).length,
          (((Equiv.arrowCongr eL (Equiv.refl _) k j).val : ℤ))) =
        ∑ j : Fin η.length, ((k j).val : ℤ) :=
      Equiv.sum_comp eL.symm (fun j => ((k j).val : ℤ))
    have hsub2 : listSub (listSub η fun j => (r j).val)
          (fun j => (Equiv.arrowCongr eL (Equiv.refl _) k j).val) =
        listSub η (fun j => (r j).val + (k j).val) := by
      rw [listSub_listSub]
      refine congrArg (listSub η) (funext fun j => ?_)
      simp [eL]
    have hcast : (∑ j : Fin η.length, (((r j).val : ℤ) + ((k j).val : ℤ))) =
        ∑ j : Fin η.length, (((r j).val + (k j).val : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun j _ => by push_cast; rfl
    rw [hprod_k, hsum_k, hsub2, add_assoc, ← Finset.sum_add_distrib, hcast]
  simp_rw [hexpand]
  -- Group pairs `(r, k)` by `c = r + k` (`c j ≤ B` suffices since `posSum η ≤ B`).
  have hgroup :
      (∑ r : Fin η.length → Fin (B + 1), ∑ k : Fin η.length → Fin (B + 1),
        MvPolynomial.C (∏ j : Fin η.length, betaPoly Polynomial.X (k j).val) *
        hGen (m + ∑ j : Fin η.length, (((r j).val + (k j).val : ℕ) : ℤ)) *
        Qprime Polynomial.X (listSub η fun j => (r j).val + (k j).val)) =
      ∑ c : Fin η.length → Fin (B + 1),
        (∑ k ∈ Fintype.piFinset (fun j : Fin η.length => Finset.range ((c j).val + 1)),
          MvPolynomial.C (∏ j : Fin η.length, betaPoly Polynomial.X (k j))) *
        hGen (m + ∑ j : Fin η.length, ((c j).val : ℤ)) *
        Qprime Polynomial.X (listSub η fun j => (c j).val) := by
    -- Filter LHS to `∀ j, r j + k j ≤ B` (terms with some `r j + k j > B ≥ posSum η` vanish!).
    rw [← Fintype.sum_prod_type']
    let good : Finset ((Fin η.length → Fin (B + 1)) × (Fin η.length → Fin (B + 1))) :=
      Finset.univ.filter fun p => ∀ j : Fin η.length, (p.1 j).val + (p.2 j).val ≤ B
    have hsub_lhs : (∑ p ∈ good,
        MvPolynomial.C (∏ j : Fin η.length, betaPoly Polynomial.X (p.2 j).val) *
        hGen (m + ∑ j : Fin η.length, (((p.1 j).val + (p.2 j).val : ℕ) : ℤ)) *
        Qprime Polynomial.X (listSub η fun j => (p.1 j).val + (p.2 j).val)) =
      ∑ p : (Fin η.length → Fin (B + 1)) × (Fin η.length → Fin (B + 1)),
        MvPolynomial.C (∏ j : Fin η.length, betaPoly Polynomial.X (p.2 j).val) *
        hGen (m + ∑ j : Fin η.length, (((p.1 j).val + (p.2 j).val : ℕ) : ℤ)) *
        Qprime Polynomial.X (listSub η fun j => (p.1 j).val + (p.2 j).val) := by
      refine Finset.sum_subset (Finset.subset_univ good) fun p _ hnot => ?_
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      have hneg : (listSub η fun j => (p.1 j).val + (p.2 j).val).sum < 0 := by
        rw [listSub_sum]
        have h1 := sum_le_posSum η
        have h2 : (((p.1 j₀).val + (p.2 j₀).val : ℕ) : ℤ) ≤
            ∑ j : Fin η.length, (((p.1 j).val + (p.2 j).val : ℕ) : ℤ) :=
          Finset.single_le_sum (f := fun j => (((p.1 j).val + (p.2 j).val : ℕ) : ℤ))
            (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ j₀)
        omega
      rw [Qprime_eq_zero_of_sum_neg' Polynomial.X hneg, mul_zero]
    rw [← hsub_lhs]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p hp =>
        ⟨fun j => ⟨(p.1 j).val + (p.2 j).val, by
            have := (Finset.mem_filter.mp hp).2 j; omega⟩,
         fun j => (p.2 j).val⟩)
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.mem_range]
      intro j; omega
    · intro p₁ _ p₂ _ heq
      have h1 : ∀ j, (p₁.1 j).val + (p₁.2 j).val = (p₂.1 j).val + (p₂.2 j).val := fun j =>
        congrArg Fin.val (congrFun (Sigma.mk.inj_iff.mp heq).1 j)
      have h2 : ∀ j, (p₁.2 j).val = (p₂.2 j).val := fun j =>
        congrFun (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) j
      apply Prod.ext
      · ext j; have := h1 j; have := h2 j; omega
      · ext j; exact h2 j
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_range] at hx
      let r : Fin η.length → Fin (B + 1) := fun j =>
        ⟨(x.1 j).val - x.2 j, by have := (x.1 j).isLt; omega⟩
      let k : Fin η.length → Fin (B + 1) := fun j =>
        ⟨x.2 j, by have := (x.1 j).isLt; have := hx j; omega⟩
      refine ⟨(r, k), ?_, ?_⟩
      · simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, r, k]
        intro j; have := (x.1 j).isLt; have := hx j; omega
      · apply Sigma.ext
        · ext j; simp only [r, k]; have := hx j; omega
        · apply heq_of_eq; ext j; rfl
    · intro p _; rfl
  rw [hgroup]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  rw [← map_sum MvPolynomial.C]
  congr 1
  calc ∑ k ∈ Fintype.piFinset (fun j : Fin η.length => Finset.range ((c j).val + 1)),
        ∏ j : Fin η.length, betaPoly Polynomial.X (k j)
      = ∏ j : Fin η.length, ∑ k ∈ Finset.range ((c j).val + 1), betaPoly Polynomial.X k :=
          (Finset.prod_univ_sum _ _).symm
    _ = ∏ j : Fin η.length, Polynomial.X ^ (c j).val :=
          Finset.prod_congr rfl fun j _ => sum_betaPoly_X (c j).val
    _ = Polynomial.X ^ ∑ j : Fin η.length, (c j).val := Finset.prod_pow_eq_pow_sum _ _ _

/-! ### Jandhyala Lemma 3.3: Parameter-Shift Recurrence at `q = t + 1` -/

/-- Nonnegative transition weight `g_j(t)` in `(1 - R)/(1 - (1+t)R) = (1 - tR)⁻¹ ∑ g_j R^j`. -/
noncomputable def gCoeff : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 0
  | j + 2 => Polynomial.X * (Polynomial.X + 1) ^ j

lemma nonnegPoly_gCoeff : ∀ j : ℕ, NonnegPoly (gCoeff j)
  | 0 => nonnegPoly_one
  | 1 => nonnegPoly_zero
  | j + 2 => nonnegPoly_mul nonnegPoly_X
      (nonnegPoly_pow (nonnegPoly_add nonnegPoly_X nonnegPoly_one) j)

/-- Scalar convolution identity `β(X + 1, k) = ∑_{j=0}^k X^(k - j) * gCoeff j`. -/
lemma betaPoly_X_add_one_eq_sum : ∀ k : ℕ,
    betaPoly (Polynomial.X + 1) k =
      ∑ j ∈ Finset.range (k + 1), Polynomial.X ^ (k - j) * gCoeff j
  | 0 => by simp [betaPoly, gCoeff]
  | 1 => by simp [betaPoly, gCoeff, Finset.sum_range_succ]
  | k + 2 => by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hsplit : (∑ j ∈ Finset.range (k + 2), Polynomial.X ^ (k + 2 - j) * gCoeff j) =
        Polynomial.X * ∑ j ∈ Finset.range (k + 2), Polynomial.X ^ (k + 1 - j) * gCoeff j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show k + 2 - j = (k + 1 - j) + 1 by omega, pow_succ]
      ring
    rw [hsplit, ← betaPoly_X_add_one_eq_sum (k + 1)]
    simp only [betaPoly, gCoeff, pow_succ]
    ring

/-- Jandhyala Lemma 3.3: `Q'_{m :: β}(X + 1) = ∑_i (∏ g_{i_j}) C_{m + |i|}(Q'_{β - i}(X + 1))`. -/
lemma Qprime_shift_cons (m : ℤ) (β : List ℤ) :
    Qprime (Polynomial.X + 1) (m :: β) =
      ∑ i : Fin β.length → Fin (posSum β + 1),
        MvPolynomial.C (∏ j : Fin β.length, gCoeff (i j).val) *
        C_op (m + ∑ j : Fin β.length, ((i j).val : ℤ))
          (Qprime (Polynomial.X + 1) (listSub β fun j => (i j).val)) := by
  let B := posSum β
  rw [Qprime_cons]
  -- Expand RHS `C_op` using bound `B` (valid since `posSum (listSub β i) ≤ B`).
  have hrhs : ∀ i : Fin β.length → Fin (B + 1),
      MvPolynomial.C (∏ j : Fin β.length, gCoeff (i j).val) *
        C_op (m + ∑ j : Fin β.length, ((i j).val : ℤ))
          (Qprime (Polynomial.X + 1) (listSub β fun j => (i j).val)) =
      ∑ r : Fin β.length → Fin (B + 1),
        MvPolynomial.C ((∏ j : Fin β.length, gCoeff (i j).val) *
          Polynomial.X ^ (∑ j : Fin β.length, (r j).val)) *
        hGen (m + ∑ j : Fin β.length, (((i j).val + (r j).val : ℕ) : ℤ)) *
        Qprime (Polynomial.X + 1) (listSub β fun j => (i j).val + (r j).val) := by
    intro i
    have hBi : posSum (listSub β fun j => (i j).val) ≤ B := listSub_posSum_le β _
    rw [C_op_Qprime (Polynomial.X + 1) _ _ hBi, Finset.mul_sum]
    let eL : Fin β.length ≃ Fin (listSub β fun j => (i j).val).length :=
      finCongr (listSub_length β _).symm
    rw [← Equiv.sum_comp (Equiv.arrowCongr eL (Equiv.refl _))]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsum_r_nat : (∑ j : Fin (listSub β fun j => (i j).val).length,
          (Equiv.arrowCongr eL (Equiv.refl _) r j).val) =
        ∑ j : Fin β.length, (r j).val :=
      Equiv.sum_comp eL.symm (fun j => (r j).val)
    have hsum_r_int : (∑ j : Fin (listSub β fun j => (i j).val).length,
          ((Equiv.arrowCongr eL (Equiv.refl _) r j).val : ℤ)) =
        ∑ j : Fin β.length, ((r j).val : ℤ) :=
      Equiv.sum_comp eL.symm (fun j => ((r j).val : ℤ))
    have hsub2 : listSub (listSub β fun j => (i j).val)
          (fun j => (Equiv.arrowCongr eL (Equiv.refl _) r j).val) =
        listSub β (fun j => (i j).val + (r j).val) := by
      rw [listSub_listSub]
      refine congrArg (listSub β) (funext fun j => ?_)
      simp [eL]
    rw [hsum_r_nat, hsum_r_int, hsub2, map_mul, add_assoc, ← Finset.sum_add_distrib]
    have hcast : (∑ j : Fin β.length, (((i j).val : ℤ) + ((r j).val : ℤ))) =
        ∑ j : Fin β.length, (((i j).val + (r j).val : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun j _ => by push_cast; rfl
    rw [hcast]; ring
  simp_rw [hrhs]
  -- Group RHS pairs `(i, r)` by `k = i + r` (just like in Lemma 3.2!).
  symm
  rw [← Fintype.sum_prod_type']
  let good : Finset ((Fin β.length → Fin (B + 1)) × (Fin β.length → Fin (B + 1))) :=
    Finset.univ.filter fun p => ∀ j : Fin β.length, (p.1 j).val + (p.2 j).val ≤ B
  have hsub_rhs : (∑ p ∈ good,
      MvPolynomial.C ((∏ j : Fin β.length, gCoeff (p.1 j).val) *
        Polynomial.X ^ (∑ j : Fin β.length, (p.2 j).val)) *
      hGen (m + ∑ j : Fin β.length, (((p.1 j).val + (p.2 j).val : ℕ) : ℤ)) *
      Qprime (Polynomial.X + 1) (listSub β fun j => (p.1 j).val + (p.2 j).val)) =
    ∑ p : (Fin β.length → Fin (B + 1)) × (Fin β.length → Fin (B + 1)),
      MvPolynomial.C ((∏ j : Fin β.length, gCoeff (p.1 j).val) *
        Polynomial.X ^ (∑ j : Fin β.length, (p.2 j).val)) *
      hGen (m + ∑ j : Fin β.length, (((p.1 j).val + (p.2 j).val : ℕ) : ℤ)) *
      Qprime (Polynomial.X + 1) (listSub β fun j => (p.1 j).val + (p.2 j).val) := by
    refine Finset.sum_subset (Finset.subset_univ good) fun p _ hnot => ?_
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    have hneg : (listSub β fun j => (p.1 j).val + (p.2 j).val).sum < 0 := by
      rw [listSub_sum]
      have h1 := sum_le_posSum β
      have h2 : (((p.1 j₀).val + (p.2 j₀).val : ℕ) : ℤ) ≤
          ∑ j : Fin β.length, (((p.1 j).val + (p.2 j).val : ℕ) : ℤ) :=
        Finset.single_le_sum (f := fun j => (((p.1 j).val + (p.2 j).val : ℕ) : ℤ))
          (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ j₀)
      omega
    rw [Qprime_eq_zero_of_sum_neg' (Polynomial.X + 1) hneg, mul_zero]
  rw [← hsub_rhs]
  -- Rewrite target LHS by expanding `∏_j betaPoly (X + 1) (k j)`.
  have hlhs_exp :
      (∑ k : Fin β.length → Fin (B + 1),
        MvPolynomial.C (∏ j : Fin β.length, betaPoly (Polynomial.X + 1) (k j).val) *
        hGen (m + ∑ j : Fin β.length, ((k j).val : ℤ)) *
        Qprime (Polynomial.X + 1) (listSub β fun j => (k j).val)) =
      ∑ k : Fin β.length → Fin (B + 1),
        (∑ i ∈ Fintype.piFinset (fun j : Fin β.length => Finset.range ((k j).val + 1)),
          MvPolynomial.C (∏ j : Fin β.length, Polynomial.X ^ ((k j).val - i j) * gCoeff (i j))) *
        hGen (m + ∑ j : Fin β.length, ((k j).val : ℤ)) *
        Qprime (Polynomial.X + 1) (listSub β fun j => (k j).val) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    rw [← map_sum MvPolynomial.C]
    congr 1
    calc ∏ j : Fin β.length, betaPoly (Polynomial.X + 1) (k j).val
        = ∏ j : Fin β.length, ∑ i ∈ Finset.range ((k j).val + 1),
            Polynomial.X ^ ((k j).val - i) * gCoeff i :=
            Finset.prod_congr rfl fun j _ => betaPoly_X_add_one_eq_sum (k j).val
      _ = ∑ i ∈ Fintype.piFinset (fun j : Fin β.length => Finset.range ((k j).val + 1)),
            ∏ j : Fin β.length, Polynomial.X ^ ((k j).val - i j) * gCoeff (i j) :=
            Finset.prod_univ_sum _ _
  rw [hlhs_exp]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p hp =>
      ⟨fun j => ⟨(p.1 j).val + (p.2 j).val, by
          have := (Finset.mem_filter.mp hp).2 j; omega⟩,
       fun j => (p.1 j).val⟩)
    ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.mem_range]
    intro j; omega
  · intro p₁ _ p₂ _ heq
    have h1 : ∀ j, (p₁.1 j).val + (p₁.2 j).val = (p₂.1 j).val + (p₂.2 j).val := fun j =>
      congrArg Fin.val (congrFun (Sigma.mk.inj_iff.mp heq).1 j)
    have h2 : ∀ j, (p₁.1 j).val = (p₂.1 j).val := fun j =>
      congrFun (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) j
    apply Prod.ext
    · ext j; exact h2 j
    · ext j; have := h1 j; have := h2 j; omega
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_range] at hx
    let i : Fin β.length → Fin (B + 1) := fun j =>
      ⟨x.2 j, by have := (x.1 j).isLt; have := hx j; omega⟩
    let r : Fin β.length → Fin (B + 1) := fun j =>
      ⟨(x.1 j).val - x.2 j, by have := (x.1 j).isLt; omega⟩
    refine ⟨(i, r), ?_, ?_⟩
    · simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, i, r]
      intro j; have := (x.1 j).isLt; have := hx j; omega
    · apply Sigma.ext
      · ext j; simp only [i, r]; have := hx j; omega
      · apply heq_of_eq; ext j; rfl
  · intro p _
    congr 2
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_comm]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp


-- === PieriE ===

/-!
# Macdonald Vertical-Strip Pieri Rule via DAG-Extremal Cancellation

Proves the exact coefficient extraction formula for `e_r(x) * hallNum ν u * wKernel n M u`
using a short cut-sum bound + DAG-extremal argument (`a* = min' S`, `b* = max' R`),
factors the resulting permutation/subset sum into `psiPrime * vNorm`, and deduces
Macdonald's vertical-strip Pieri rule `e_r * P_ν(u) = ∑ ψ'_{λ/ν}(u) P_λ(u)` via
the lexicographic leading-term uniqueness lemma.
-/



/-- Helper to transport values across indexed equivalences along an index equality. -/
private lemma equiv_val_eq_of_idx {ι α : Type*} {A B : ι → Finset α}
    (φ : ∀ i, A i ≃ B i) {i j : ι} (hij : i = j) {a : α} (ha : a ∈ A i) (ha' : a ∈ A j) :
    (φ i ⟨a, ha⟩).1 = (φ j ⟨a, ha'⟩).1 := by
  subst hij; rfl

private lemma equiv_symm_val_eq_of_idx {ι α : Type*} {A B : ι → Finset α}
    (φ : ∀ i, A i ≃ B i) {i j : ι} (hij : i = j) {b : α} (hb : b ∈ B i) (hb' : b ∈ B j) :
    ((φ i).symm ⟨b, hb⟩).1 = ((φ j).symm ⟨b, hb'⟩).1 := by
  subst hij; rfl

/-- Decidability of `IsVertStrip`. -/
instance instDecidableIsVertStrip {n : ℕ} (ν lam : Fin n → ℕ) : Decidable (IsVertStrip ν lam) := by
  unfold IsVertStrip; infer_instance

/-- Finite set of partitions `lam : Fin n → ℕ` of weight `d`. -/
def natParts (n d : ℕ) : Finset (Fin n → ℕ) :=
  ((Finset.univ : Finset (Fin n → Fin (d + 1))).filter fun p =>
    Antitone p ∧ ∑ i : Fin n, (p i).val = d).image fun p i => (p i).val

lemma mem_natParts {n d : ℕ} {lam : Fin n → ℕ} :
    lam ∈ natParts n d ↔ Antitone lam ∧ ∑ i : Fin n, lam i = d := by
  unfold natParts
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨hanti, hsum⟩, rfl⟩
    exact ⟨fun i j hij => hanti hij, hsum⟩
  · rintro ⟨hanti, hsum⟩
    have hlt : ∀ i : Fin n, lam i < d + 1 := fun i => by
      have hle : lam i ≤ ∑ j : Fin n, lam j :=
        Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    refine ⟨fun i => ⟨lam i, hlt i⟩, ⟨?_, hsum⟩, rfl⟩
    intro i j hij
    exact hanti hij

/-- Elementary symmetric polynomial `e_r(X_0, ..., X_{n-1})` in `PolyX n`. -/
noncomputable def elemSymPoly (n r : ℕ) : PolyX n :=
  ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ J, MvPolynomial.X i

/-- Complete homogeneous symmetric polynomial `h_r(X_0, ..., X_{n-1})` in `PolyX n`. -/
noncomputable def compSymPoly (n r : ℕ) : PolyX n :=
  ∑ d ∈ (Finset.univ : Finset (Fin n → Fin (r + 1))).filter (fun d => ∑ i : Fin n, (d i).val = r),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (d i).val) 1

lemma elemSymPoly_zero (n : ℕ) : elemSymPoly n 0 = 1 := by
  simp [elemSymPoly]

lemma compSymPoly_zero (n : ℕ) : compSymPoly n 0 = 1 := by
  unfold compSymPoly
  have hsing : ((Finset.univ : Finset (Fin n → Fin 1)).filter fun d => ∑ i : Fin n, (d i).val = 0) =
      {fun _ => 0} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact Fin.eq_zero (d i)
    · intro h; subst h; simp
  rw [hsing, Finset.sum_singleton]
  have h0 : Finsupp.equivFunOnFinite.symm (fun i : Fin n => ((fun _ : Fin n => (0 : Fin 1)) i).val) = 0 := by
    ext i; simp
  rw [h0, MvPolynomial.monomial_zero']
  simp

lemma compSymPoly_coeff {n r : ℕ} (α : Fin n →₀ ℕ) :
    (compSymPoly n r).coeff α = if (∑ i : Fin n, α i) = r then 1 else 0 := by
  unfold compSymPoly
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hsum : (∑ i : Fin n, α i) = r
  · rw [if_pos hsum]
    have hlt : ∀ i : Fin n, α i < r + 1 := fun i => by
      have hle : α i ≤ ∑ j : Fin n, α j :=
        Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let d₀ : Fin n → Fin (r + 1) := fun i => ⟨α i, hlt i⟩
    rw [Finset.sum_eq_single d₀]
    · have heq : Finsupp.equivFunOnFinite.symm (fun i => (d₀ i).val) = α := by
        ext i; simp [d₀]
      rw [if_pos heq]
    · intro d _ hne
      rw [if_neg]
      intro heq
      apply hne; funext i; apply Fin.ext
      have := Finsupp.ext_iff.mp heq i
      simpa [d₀] using this
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hsum⟩) hnot
  · rw [if_neg hsum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [if_neg]
    intro heq
    apply hsum
    have hd_sum : ∑ i : Fin n, (d i).val = r := (Finset.mem_filter.mp hd).2
    rw [← hd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Finsupp.ext_iff.mp heq i
    simpa using this.symm

lemma elemSymPoly_rename {n r : ℕ} (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (elemSymPoly n r) = elemSymPoly n r := by
  unfold elemSymPoly
  rw [map_sum]
  refine Finset.sum_bij (fun J _ => J.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro J hJ
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hJ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, hcard]⟩
  · intro J₁ _ J₂ _ heq
    ext i
    have := Finset.ext_iff.mp heq (σ i)
    simpa using this
  · intro K hK
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hK
    refine ⟨K.map σ.symm.toEmbedding, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, hcard]⟩
    · ext x; simp
  · intro J _
    rw [map_prod, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp

lemma compSymPoly_rename {n r : ℕ} (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (compSymPoly n r) = compSymPoly n r := by
  ext α
  have h1 : (MvPolynomial.rename σ (compSymPoly n r)).coeff α =
      (compSymPoly n r).coeff (Finsupp.mapDomain σ.symm α) := by
    have heq : α = Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm α) := by
      rw [← Finsupp.mapDomain_comp]
      have : (⇑σ ∘ ⇑σ.symm : Fin n → Fin n) = id := by funext x; simp
      rw [this, Finsupp.mapDomain_id]
    nth_rw 1 [heq]
    exact MvPolynomial.coeff_rename_mapDomain (f := ⇑σ) σ.injective (compSymPoly n r) _
  rw [h1, compSymPoly_coeff, compSymPoly_coeff]
  have hsum : ∑ i : Fin n, (Finsupp.mapDomain σ.symm α) i = ∑ i : Fin n, α i := by
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finsupp.mapDomain_apply σ.symm.injective α i
  rw [hsum]

lemma elemSymPoly_isHomogeneous (n r : ℕ) : (elemSymPoly n r).IsHomogeneous r := by
  unfold elemSymPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun J hJ => ?_
  have hcard : J.card = r := (Finset.mem_powersetCard.mp hJ).2
  rw [← hcard]
  clear hJ hcard
  classical
  induction J using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) (Polynomial ℤ)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_comm]
    exact (MvPolynomial.isHomogeneous_X (Polynomial ℤ) i).mul ih

lemma compSymPoly_isHomogeneous (n r : ℕ) : (compSymPoly n r).IsHomogeneous r := by
  intro α hα
  rw [compSymPoly_coeff] at hα
  split_ifs at hα with hsum
  · rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simpa using hsum
  · exact absurd rfl hα

/-! ### Expansion of Products of Truncated Kernel Factors -/

/-- Monomial exponent contributed by edge-shifts `κ : upperPairs n → Fin (M + 2)`. -/
noncomputable def edgeExp (n M : ℕ) (κ : upperPairs n → Fin (M + 2)) : Fin n →₀ ℕ :=
  ∑ p : upperPairs n,
    ((M + 1 - (κ p).val) • Finsupp.single p.1.1 1 + (κ p).val • Finsupp.single p.1.2 1)

lemma edgeExp_apply (n M : ℕ) (κ : upperPairs n → Fin (M + 2)) (a : Fin n) :
    edgeExp n M κ a + (∑ p : upperPairs n, if p.1.1 = a then (κ p).val else 0) =
      (M + 1) * rho n a + (∑ p : upperPairs n, if p.1.2 = a then (κ p).val else 0) := by
  unfold edgeExp
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ p : upperPairs n, if p.1.1 = a then M + 1 - (κ p).val else 0) +
      (∑ p : upperPairs n, if p.1.1 = a then (κ p).val else 0) =
      (M + 1) * rho n a := by
    rw [← Finset.sum_add_distrib]
    calc ∑ p : upperPairs n,
          ((if p.1.1 = a then M + 1 - (κ p).val else 0) + (if p.1.1 = a then (κ p).val else 0))
        = ∑ p : upperPairs n, if p.1.1 = a then M + 1 else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            split_ifs
            · have := (κ p).isLt; omega
            · rfl
      _ = ∑ p ∈ upperPairs n, if p.1 = a then M + 1 else 0 :=
            Finset.sum_coe_sort (upperPairs n) (fun p => if p.1 = a then M + 1 else 0)
      _ = ((upperPairs n).filter fun p => p.1 = a).card * (M + 1) := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
      _ = (M + 1) * rho n a := by
            rw [mul_comm]
            congr 1
            have hcard : ((upperPairs n).filter fun p => p.1 = a).card =
                (Finset.univ.filter fun j : Fin n => a < j).card := by
              refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
              · intro p hp
                simp only [upperPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                  true_and] at hp ⊢
                rw [← hp.2]; exact hp.1
              · intro p₁ hp₁ p₂ hp₂ h
                simp only [Finset.mem_filter] at hp₁ hp₂
                exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact ⟨(a, j), by simp [upperPairs, hj], rfl⟩
            rw [hcard]
            have hbij : (Finset.univ.filter fun j : Fin n => a < j).card =
                (Finset.range (n - 1 - a.val)).card := by
              refine Finset.card_bij (fun j _ => j.val - (a.val + 1)) ?_ ?_ ?_
              · intro j hj
                have hlt : a.val < j.val := (Finset.mem_filter.mp hj).2
                have hjlt := j.isLt
                exact Finset.mem_range.mpr (by omega)
              · intro j₁ hj₁ j₂ hj₂ h
                have h1 : a.val < j₁.val := (Finset.mem_filter.mp hj₁).2
                have h2 : a.val < j₂.val := (Finset.mem_filter.mp hj₂).2
                exact Fin.ext (by omega)
              · intro k hk
                have hklt : k < n - 1 - a.val := Finset.mem_range.mp hk
                have halt := a.isLt
                refine ⟨⟨a.val + 1 + k, by omega⟩, ?_, by dsimp; omega⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact show a.val < a.val + 1 + k by omega
            rw [hbij, Finset.card_range]; rfl
  omega

/-- General expansion of `∏_{p ∈ upperPairs n} ∑_{k=0}^{M+1} c(p, k) X_{p.1}^{M+1-k} X_{p.2}^k`. -/
lemma expand_prod_wFactor (n M : ℕ) (c : Fin n × Fin n → ℕ → Polynomial ℤ) :
    (∏ p ∈ upperPairs n, ∑ k ∈ Finset.range (M + 2),
      MvPolynomial.C (c p k) * MvPolynomial.X p.1 ^ (M + 1 - k) * MvPolynomial.X p.2 ^ k) =
    ∑ κ : upperPairs n → Fin (M + 2),
      MvPolynomial.monomial (edgeExp n M κ) (∏ p : upperPairs n, c p.1 (κ p).val) := by
  have h1 : (∏ p ∈ upperPairs n, ∑ k ∈ Finset.range (M + 2),
      MvPolynomial.C (c p k) * MvPolynomial.X p.1 ^ (M + 1 - k) * MvPolynomial.X p.2 ^ k) =
      ∏ p : upperPairs n, ∑ k : Fin (M + 2),
        MvPolynomial.monomial
          ((M + 1 - k.val) • Finsupp.single p.1.1 1 + k.val • Finsupp.single p.1.2 1)
          (c p.1 k.val) := by
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]
    simp only [mul_one]
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  unfold edgeExp
  clear h1
  have hprod : ∀ S : Finset (upperPairs n),
      (∏ p ∈ S, MvPolynomial.monomial
        ((M + 1 - (κ p).val) • Finsupp.single p.1.1 1 + (κ p).val • Finsupp.single p.1.2 1)
        (c p.1 (κ p).val)) =
      MvPolynomial.monomial
        (∑ p ∈ S, ((M + 1 - (κ p).val) • Finsupp.single p.1.1 1 + (κ p).val • Finsupp.single p.1.2 1))
        (∏ p ∈ S, c p.1 (κ p).val) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.sum_insert hp, ih,
        MvPolynomial.monomial_mul]
  exact hprod Finset.univ

/-! ### DAG-Extremal Cancellation Lemma -/

/-- If `(J, σ, κ)` matches `lam + (M + 1) • ρ` and non-inversions of `σ⁻¹` have `κ ∈ {0, M + 1}`,
then EVERY edge shift `κ p = 0`. -/
lemma kappa_eq_zero_of_match {n r M : ℕ} {ν lam : Fin n → ℕ}
    (hν : Antitone ν) (hlam : Antitone lam)
    (hsum : ∑ i : Fin n, lam i = (∑ i : Fin n, ν i) + r)
    (hM : ∑ i : Fin n, lam i ≤ M)
    (J : Finset (Fin n)) (hJ : J.card = r)
    (σ : Equiv.Perm (Fin n))
    (κ : upperPairs n → Fin (M + 2))
    (hnoninv : ∀ p : upperPairs n, σ⁻¹ p.1.1 < σ⁻¹ p.1.2 → (κ p).val = 0 ∨ (κ p).val = M + 1)
    (hmatch : ∀ a : Fin n,
      lam a + (∑ p : upperPairs n, if p.1.1 = a then (κ p).val else 0) =
        ν (σ⁻¹ a) + (if a ∈ J then 1 else 0) +
          (∑ p : upperPairs n, if p.1.2 = a then (κ p).val else 0)) :
    ∀ p : upperPairs n, (κ p).val = 0 := by
  classical
  -- Step A: Cut-sum bound proves `(κ p).val ≤ ∑ i, lam i ≤ M < M + 1`, so non-inversions vanish.
  have hle_M : ∀ q : upperPairs n, (κ q).val ≤ M := by
    intro q
    let s := q.1.1
    have hcut : (∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ s), lam a) +
        (∑ p : upperPairs n, if p.1.1 ≤ s ∧ s < p.1.2 then (κ p).val else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ s),
          (ν (σ⁻¹ a) + if a ∈ J then 1 else 0) := by
      have hsum_match :
          ∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ s),
            (lam a + ∑ p : upperPairs n, if p.1.1 = a then (κ p).val else 0) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ s),
            ((ν (σ⁻¹ a) + if a ∈ J then 1 else 0) +
              ∑ p : upperPairs n, if p.1.2 = a then (κ p).val else 0) :=
        Finset.sum_congr rfl fun a _ => hmatch a
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_match
      have hL : (∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ s),
            ∑ p : upperPairs n, if p.1.1 = a then (κ p).val else 0) =
          (∑ p : upperPairs n, if p.1.1 ≤ s ∧ p.1.2 ≤ s then (κ p).val else 0) +
          (∑ p : upperPairs n, if p.1.1 ≤ s ∧ s < p.1.2 then (κ p).val else 0) := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : p.1.1 ≤ s
        · rw [Finset.sum_eq_single p.1.1]
          · simp only [↓reduceIte, h1, true_and]
            by_cases h2 : p.1.2 ≤ s
            · rw [if_pos h2, if_neg (not_lt.mpr h2), add_zero]
            · rw [if_neg h2, if_pos (not_le.mp h2), zero_add]
          · intro a _ hne; rw [if_neg (Ne.symm hne)]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p.1.1, h1⟩) hnot
        · rw [Finset.sum_eq_zero]
          · simp [h1]
          · intro a ha
            have ha_le : a ≤ s := (Finset.mem_filter.mp ha).2
            rw [if_neg (fun heq : p.1.1 = a => h1 (heq ▸ ha_le))]
      have hR : (∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ s),
            ∑ p : upperPairs n, if p.1.2 = a then (κ p).val else 0) =
          ∑ p : upperPairs n, if p.1.1 ≤ s ∧ p.1.2 ≤ s then (κ p).val else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hlt : p.1.1 < p.1.2 := (Finset.mem_filter.mp p.2).2
        by_cases h2 : p.1.2 ≤ s
        · have h1 : p.1.1 ≤ s := le_trans (le_of_lt hlt) h2
          rw [if_pos ⟨h1, h2⟩, Finset.sum_eq_single p.1.2]
          · simp
          · intro a _ hne; rw [if_neg (Ne.symm hne)]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p.1.2, h2⟩) hnot
        · rw [if_neg (fun h => h2 h.2), Finset.sum_eq_zero]
          intro a ha
          have ha_le : a ≤ s := (Finset.mem_filter.mp ha).2
          rw [if_neg (fun heq : p.1.2 = a => h2 (heq ▸ ha_le))]
      rw [hL, hR] at hsum_match
      omega
    have hq_le : (κ q).val ≤ ∑ p : upperPairs n, if p.1.1 ≤ s ∧ s < p.1.2 then (κ p).val else 0 := by
      have hq_cond : q.1.1 ≤ s ∧ s < q.1.2 := ⟨le_rfl, (Finset.mem_filter.mp q.2).2⟩
      calc (κ q).val = if q.1.1 ≤ s ∧ s < q.1.2 then (κ q).val else 0 := (if_pos hq_cond).symm
        _ ≤ _ := Finset.single_le_sum
            (f := fun p : upperPairs n => if p.1.1 ≤ s ∧ s < p.1.2 then (κ p).val else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    have hrhs_le : (∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ s),
          (ν (σ⁻¹ a) + if a ∈ J then 1 else 0)) ≤ (∑ i : Fin n, ν i) + r := by
      calc (∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ s),
              (ν (σ⁻¹ a) + if a ∈ J then 1 else 0))
          ≤ ∑ a : Fin n, (ν (σ⁻¹ a) + if a ∈ J then 1 else 0) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = (∑ a : Fin n, ν (σ⁻¹ a)) + ∑ a : Fin n, if a ∈ J then 1 else 0 :=
              Finset.sum_add_distrib
        _ = (∑ i : Fin n, ν i) + r := by
              rw [Equiv.sum_comp σ⁻¹ ν, ← Finset.card_filter]
              have : (Finset.univ.filter fun a : Fin n => a ∈ J) = J := by ext a; simp
              rw [this, hJ]
    omega
  -- Every edge with `κ p > 0` MUST be an inversion of `σ⁻¹` (`σ⁻¹ p.2 < σ⁻¹ p.1`).
  have hinv_of_pos : ∀ p : upperPairs n, 0 < (κ p).val → σ⁻¹ p.1.2 < σ⁻¹ p.1.1 := by
    intro p hpos
    have hne : σ⁻¹ p.1.1 ≠ σ⁻¹ p.1.2 :=
      fun h => ne_of_lt (Finset.mem_filter.mp p.2).2 (σ⁻¹.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exfalso
      have hle := hle_M p
      rcases hnoninv p hlt with h0 | hM1
      · omega
      · omega
    · exact hgt
  -- Step B: DAG-extremal argument (`a* = min' S`, `b* = max' R`).
  by_contra hnot
  push Not at hnot
  obtain ⟨p₀, hp₀⟩ := hnot
  let E : Fin n → Fin n → Prop := fun x y =>
    ∃ h : (x, y) ∈ upperPairs n, 0 < (κ ⟨(x, y), h⟩).val
  have hE_prop : ∀ x y, E x y → x < y ∧ σ⁻¹ y < σ⁻¹ x := by
    rintro x y ⟨hmem, hpos⟩
    exact ⟨(Finset.mem_filter.mp hmem).2, hinv_of_pos ⟨(x, y), hmem⟩ hpos⟩
  let S : Finset (Fin n) := Finset.univ.filter fun x => ∃ y : Fin n, E x y
  have hS : S.Nonempty := ⟨p₀.1.1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, p₀.1.2, p₀.2, Nat.pos_of_ne_zero hp₀⟩⟩
  let aStar := S.min' hS
  have haStar_mem : aStar ∈ S := Finset.min'_mem S hS
  obtain ⟨b₁, hb₁⟩ := (Finset.mem_filter.mp haStar_mem).2
  -- No incoming edges to `aStar`.
  have haStar_in : (∑ p : upperPairs n, if p.1.2 = aStar then (κ p).val else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with hp2
    · by_contra hnz
      have hpeq : (⟨(p.1.1, aStar), hp2 ▸ p.2⟩ : upperPairs n) = p :=
        Subtype.ext (Prod.ext rfl hp2.symm)
      have hEp : E p.1.1 aStar := ⟨hp2 ▸ p.2, by rw [hpeq]; exact Nat.pos_of_ne_zero hnz⟩
      have hp1_S : p.1.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, aStar, hEp⟩
      have hle := Finset.min'_le S p.1.1 hp1_S
      have hlt : p.1.1 < aStar := hp2 ▸ (Finset.mem_filter.mp p.2).2
      exact not_le_of_gt hlt hle
    · rfl
  -- At least one outgoing edge from `aStar`.
  have haStar_out : 1 ≤ ∑ p : upperPairs n, if p.1.1 = aStar then (κ p).val else 0 := by
    obtain ⟨hmem, hpos⟩ := hb₁
    let q : upperPairs n := ⟨(aStar, b₁), hmem⟩
    calc 1 ≤ (κ q).val := hpos
      _ = if q.1.1 = aStar then (κ q).val else 0 := by simp [q]
      _ ≤ _ := Finset.single_le_sum
          (f := fun p : upperPairs n => if p.1.1 = aStar then (κ p).val else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have haStar_le : lam aStar ≤ ν (σ⁻¹ aStar) := by
    have hm := hmatch aStar
    rw [haStar_in, add_zero] at hm
    split_ifs at hm <;> omega
  -- Reachable set `R` from `aStar` via `Relation.TransGen E`.
  let R : Finset (Fin n) := Finset.univ.filter fun y => Relation.TransGen E aStar y
  have hR : R.Nonempty := ⟨b₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single hb₁⟩⟩
  let bStar := R.max' hR
  have hbStar_mem : bStar ∈ R := Finset.max'_mem R hR
  have hbStar_reach : Relation.TransGen E aStar bStar := (Finset.mem_filter.mp hbStar_mem).2
  -- Transitivity along `TransGen E` gives `aStar < bStar` and `σ⁻¹ bStar < σ⁻¹ aStar`.
  have htrans_prop : ∀ y, Relation.TransGen E aStar y → aStar < y ∧ σ⁻¹ y < σ⁻¹ aStar := by
    intro y hy
    induction hy with
    | single h => exact hE_prop _ _ h
    | tail _ hstep ih =>
      have h2 := hE_prop _ _ hstep
      exact ⟨lt_trans ih.1 h2.1, lt_trans h2.2 ih.2⟩
  have ⟨hab_lt, hinv_ab⟩ := htrans_prop bStar hbStar_reach
  -- At least one incoming edge to `bStar`.
  have hbStar_in : 1 ≤ ∑ p : upperPairs n, if p.1.2 = bStar then (κ p).val else 0 := by
    have hex_in : ∃ c : Fin n, E c bStar := by
      cases hbStar_reach with
      | single h => exact ⟨aStar, h⟩
      | tail _ h => exact ⟨_, h⟩
    obtain ⟨c, hmem, hpos⟩ := hex_in
    let q : upperPairs n := ⟨(c, bStar), hmem⟩
    calc 1 ≤ (κ q).val := hpos
      _ = if q.1.2 = bStar then (κ q).val else 0 := by simp [q]
      _ ≤ _ := Finset.single_le_sum
          (f := fun p : upperPairs n => if p.1.2 = bStar then (κ p).val else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  -- No outgoing edges from `bStar`.
  have hbStar_out : (∑ p : upperPairs n, if p.1.1 = bStar then (κ p).val else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with hp1
    · by_contra hnz
      have hpeq : (⟨(bStar, p.1.2), hp1 ▸ p.2⟩ : upperPairs n) = p :=
        Subtype.ext (Prod.ext hp1.symm rfl)
      have hEp : E bStar p.1.2 := ⟨hp1 ▸ p.2, by rw [hpeq]; exact Nat.pos_of_ne_zero hnz⟩
      have hp2_R : p.1.2 ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Relation.TransGen.tail hbStar_reach hEp⟩
      have hle := Finset.le_max' R p.1.2 hp2_R
      have hlt : bStar < p.1.2 := hp1 ▸ (Finset.mem_filter.mp p.2).2
      exact not_le_of_gt hlt hle
    · rfl
  have hbStar_ge : ν (σ⁻¹ bStar) + 1 ≤ lam bStar := by
    have hm := hmatch bStar
    rw [hbStar_out, add_zero] at hm
    omega
  have hlam_anti : lam bStar ≤ lam aStar := hlam (le_of_lt hab_lt)
  have hν_anti : ν (σ⁻¹ aStar) ≤ ν (σ⁻¹ bStar) := hν (le_of_lt hinv_ab)
  omega

/-! ### Block-Factorized Counting of Valid `(J, τ)` Pairs -/

/-- For antitone `lam : Fin n → ℕ`, `c ≤ lam i ↔ i.val < conjPart lam c`. -/
lemma antitone_le_iff_lt_conjPart {n : ℕ} {lam : Fin n → ℕ} (hlam : Antitone lam)
    (i : Fin n) (c : ℕ) : c ≤ lam i ↔ i.val < conjPart lam c := by
  unfold conjPart
  let S := Finset.univ.filter fun j : Fin n => c ≤ lam j
  have hinit : ∀ j : Fin n, j ∈ S → ∀ k : Fin n, k ≤ j → k ∈ S := by
    intro j hj k hkj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact le_trans hj (hlam hkj)
  constructor
  · intro hi
    have hsub : (Finset.univ.filter fun k : Fin n => k ≤ i) ⊆ S := fun k hk =>
      hinit i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) k (Finset.mem_filter.mp hk).2
    have hcard : (Finset.univ.filter fun k : Fin n => k ≤ i).card = i.val + 1 := by
      have hbij : (Finset.univ.filter fun k : Fin n => k ≤ i).card = (Finset.range (i.val + 1)).card := by
        refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
        · intro k hk
          have hle : k.val ≤ i.val := (Finset.mem_filter.mp hk).2
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro m hm
          have hmle : m ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          refine ⟨⟨m, lt_of_le_of_lt hmle i.isLt⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hmle
      rw [hbij, Finset.card_range]
    have := Finset.card_le_card hsub
    change i.val < S.card
    omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun k : Fin n => k < i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      exact hnot (Finset.mem_filter.mp (hinit j hj i (not_lt.mp hge))).2
    have hcard : (Finset.univ.filter fun k : Fin n => k < i).card = i.val := by
      have hbij : (Finset.univ.filter fun k : Fin n => k < i).card = (Finset.range i.val).card := by
        refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro m hm
          have hmlt : m < i.val := Finset.mem_range.mp hm
          refine ⟨⟨m, lt_trans hmlt i.isLt⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hmlt
      rw [hbij, Finset.card_range]
    have := Finset.card_le_card hsub
    change i.val < S.card at hlt
    omega

/-- Vertical strip characterization in terms of conjugate columns for antitone sequences. -/
lemma isVertStrip_iff_conjPart {n : ℕ} {ν lam : Fin n → ℕ} (hν : Antitone ν) (hlam : Antitone lam) :
    IsVertStrip ν lam ↔ ∀ c : ℕ, 1 ≤ c → conjPart lam (c + 1) ≤ conjPart ν c ∧ conjPart ν c ≤ conjPart lam c := by
  constructor
  · intro h c _
    refine ⟨?_, conjPart_mono_part (fun i => (h i).1) c⟩
    exact Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := (h i).2; omega
  · intro h i
    constructor
    · by_cases h0 : ν i = 0
      · omega
      · exact (antitone_le_iff_lt_conjPart hlam i (ν i)).mpr
          (lt_of_lt_of_le ((antitone_le_iff_lt_conjPart hν i (ν i)).mp le_rfl) (h (ν i) (by omega)).2)
    · by_cases hle : lam i ≤ 1
      · omega
      · have hpos : 1 ≤ lam i - 1 := by omega
        have hlt : i.val < conjPart lam ((lam i - 1) + 1) := by
          rw [show lam i - 1 + 1 = lam i by omega]
          exact (antitone_le_iff_lt_conjPart hlam i (lam i)).mp le_rfl
        have hνge : lam i - 1 ≤ ν i :=
          (antitone_le_iff_lt_conjPart hν i (lam i - 1)).mpr
            (lt_of_lt_of_le hlt (h (lam i - 1) hpos).1)
        omega

/-- Block-factorized generating function of valid `(J, τ)` pairs at `u = Polynomial.X`. -/
lemma sum_valid_J_tau_X {n r M : ℕ} {ν lam : Fin n → ℕ}
    (hν : Antitone ν) (hlam : Antitone lam)
    (hsum : ∑ i : Fin n, lam i = (∑ i : Fin n, ν i) + r)
    (hM : ∑ i : Fin n, lam i ≤ M) :
    (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      ∑ τ : Equiv.Perm (Fin n),
        if (∀ a : Fin n, lam a = ν (τ a) + if a ∈ J then 1 else 0) then
          (Polynomial.X : Polynomial ℤ) ^ invCount τ
        else 0) =
    if IsVertStrip ν lam then
      psiPrime M ν lam * ∏ c ∈ Finset.range (M + 1), qFact (partMult ν c)
    else 0 := by
  classical
  have hlam_le : ∀ a : Fin n, lam a ≤ M := fun a =>
    le_trans (Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) hM
  have hν_le : ∀ a : Fin n, ν a ≤ M := fun a => by
    have hle : ν a ≤ ∑ i : Fin n, ν i :=
      Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  -- Define blocks `L c = {a | lam a = c}` and `N c = {b | ν b = c}`.
  let L : ℕ → Finset (Fin n) := fun c => Finset.univ.filter fun a : Fin n => lam a = c
  let N : ℕ → Finset (Fin n) := fun c => Finset.univ.filter fun b : Fin n => ν b = c
  -- For any valid `(J, τ)`, prove `IsVertStrip ν lam` and exact block cardinalities.
  have hvalid_props : ∀ (J : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
      (∀ a : Fin n, lam a = ν (τ a) + if a ∈ J then 1 else 0) →
      IsVertStrip ν lam ∧
      (∀ a ∈ J, 1 ≤ lam a) ∧
      (∀ c : ℕ, 1 ≤ c → (L c ∩ J).card = conjPart lam c - conjPart ν c) := by
    intro J τ hcond
    have hge1 : ∀ a ∈ J, 1 ≤ lam a := by
      intro a ha; have := hcond a; rw [if_pos ha] at this; omega
    have hcol : ∀ c : ℕ, 1 ≤ c →
        conjPart ν c + (L c ∩ J).card = conjPart lam c := by
      intro c hc
      have hbij : conjPart ν c = (Finset.univ.filter fun a : Fin n => c ≤ ν (τ a)).card := by
        unfold conjPart
        refine Finset.card_bij (fun b _ => τ⁻¹ b) ?_ ?_ ?_
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          simpa using hb
        · intro _ _ _ _ h; exact τ⁻¹.injective h
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact ⟨τ a, by simp [ha], by simp⟩
      rw [hbij]
      have hunion : (Finset.univ.filter fun a : Fin n => c ≤ lam a) =
          (Finset.univ.filter fun a : Fin n => c ≤ ν (τ a)) ∪ (L c ∩ J) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_univ,
          true_and, L]
        have ha := hcond a
        by_cases hJ : a ∈ J
        · rw [if_pos hJ] at ha
          constructor
          · intro h
            by_cases hlt : c ≤ ν (τ a)
            · exact Or.inl hlt
            · exact Or.inr ⟨by omega, hJ⟩
          · rintro (h | ⟨h, _⟩) <;> omega
        · rw [if_neg hJ] at ha; constructor <;> intro h
          · exact Or.inl (by omega)
          · rcases h with h1 | ⟨h2, h3⟩
            · omega
            · exact absurd h3 hJ
      have hdisj : Disjoint (Finset.univ.filter fun a : Fin n => c ≤ ν (τ a)) (L c ∩ J) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and, L] at ha1 ha2
        have ha := hcond a
        rw [if_pos ha2.2] at ha
        omega
      unfold conjPart
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hvs : IsVertStrip ν lam := by
      rw [isVertStrip_iff_conjPart hν hlam]
      intro c hc
      have h1 := hcol c hc
      have h2 : (L c ∩ J).card ≤ (L c).card := Finset.card_le_card Finset.inter_subset_left
      have h3 : conjPart lam c = (L c).card + conjPart lam (c + 1) := conjPart_eq_partMult_add lam c
      omega
    exact ⟨hvs, hge1, fun c hc => by have := hcol c hc; omega⟩
  -- Case 1: `¬ IsVertStrip ν lam`.
  by_cases hvs : IsVertStrip ν lam
  · rw [if_pos hvs]
    have hconj := (isVertStrip_iff_conjPart hν hlam).mp hvs
    -- Define the set of valid subsets `J`: `J ∩ L 0 = ∅` and `∀ c ∈ range M, (L (c+1) ∩ J).card = lam'_{c+1} - ν'_{c+1}`.
    let goodJ : Finset (Finset (Fin n)) :=
      (Finset.univ : Finset (Fin n)).powersetCard r |>.filter fun J =>
        (∀ a ∈ J, 1 ≤ lam a) ∧
        ∀ c ∈ Finset.range M, (L (c + 1) ∩ J).card = conjPart lam (c + 1) - conjPart ν (c + 1)
    -- Restrict outer sum to `goodJ`.
    have hrestrict_J :
        (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          ∑ τ : Equiv.Perm (Fin n),
            if (∀ a : Fin n, lam a = ν (τ a) + if a ∈ J then 1 else 0) then
              (Polynomial.X : Polynomial ℤ) ^ invCount τ
            else 0) =
        ∑ J ∈ goodJ,
          ∑ τ : Equiv.Perm (Fin n),
            if (∀ a : Fin n, lam a = ν (τ a) + if a ∈ J then 1 else 0) then
              (Polynomial.X : Polynomial ℤ) ^ invCount τ
            else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun J hJ hnot => ?_
      refine Finset.sum_eq_zero fun τ _ => ?_
      rw [if_neg]
      intro hcond
      have ⟨_, hge1, hcards⟩ := hvalid_props J τ hcond
      apply hnot
      exact Finset.mem_filter.mpr ⟨hJ, hge1, fun c _ => hcards (c + 1) (Nat.succ_pos c)⟩
    rw [hrestrict_J]
    -- Inner sum for each `J ∈ goodJ`: factors into `X^(crossInv J) * ∏_{c=0}^M qFact (N c).card`.
    let crossInv : Finset (Fin n) → ℕ := fun J =>
      ∑ c ∈ Finset.range M,
        (((L (c + 1) ∩ J) ×ˢ (L (c + 1) \ (L (c + 1) ∩ J))).filter fun p : Fin n × Fin n =>
          p.1 < p.2).card
    have hinner : ∀ J ∈ goodJ,
        (∑ τ : Equiv.Perm (Fin n),
          if (∀ a : Fin n, lam a = ν (τ a) + if a ∈ J then 1 else 0) then
            (Polynomial.X : Polynomial ℤ) ^ invCount τ
          else 0) =
        Polynomial.X ^ crossInv J * ∏ c ∈ Finset.range (M + 1), qFact (partMult ν c) := by
      intro J hJ
      have hJ_props := (Finset.mem_filter.mp hJ).2
      have hge1 : ∀ a ∈ J, 1 ≤ lam a := hJ_props.1
      have hcards : ∀ c ∈ Finset.range M,
          (L (c + 1) ∩ J).card = conjPart lam (c + 1) - conjPart ν (c + 1) := hJ_props.2
      -- Define source block `S c = {a | lam a - 1_{a ∈ J} = c}` for `c ∈ range (M + 1)`.
      let targetVal : Fin n → ℕ := fun a => lam a - if a ∈ J then 1 else 0
      let S : ℕ → Finset (Fin n) := fun c => Finset.univ.filter fun a : Fin n => targetVal a = c
      have htarget_le : ∀ a : Fin n, targetVal a ≤ M := fun a => le_trans (Nat.sub_le _ _) (hlam_le a)
      have hScard : ∀ c : Fin (M + 1), (S c.val).card = (N c.val).card := by
        intro c
        -- Count `{a | c ≤ targetVal a}` = `conjPart ν c`.
        have hge_eq : ∀ k : ℕ, k ≤ M + 1 →
            (Finset.univ.filter fun a : Fin n => k ≤ targetVal a).card = conjPart ν k := by
          intro k hk
          cases k with
          | zero => simp [conjPart]
          | succ k =>
            have hdecomp : (Finset.univ.filter fun a : Fin n => k + 1 ≤ lam a) =
                (Finset.univ.filter fun a : Fin n => k + 1 ≤ targetVal a) ∪ (L (k + 1) ∩ J) := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_univ,
                true_and, targetVal, L]
              by_cases haJ : a ∈ J
              · rw [if_pos haJ]
                constructor
                · intro h
                  by_cases hlt : k + 1 ≤ lam a - 1
                  · exact Or.inl hlt
                  · exact Or.inr ⟨by omega, haJ⟩
                · rintro (h | ⟨h, _⟩) <;> omega
              · rw [if_neg haJ]; constructor <;> intro h
                · exact Or.inl (by omega)
                · rcases h with h1 | ⟨_, h2⟩
                  · omega
                  · exact absurd h2 haJ
            have hdisj : Disjoint (Finset.univ.filter fun a : Fin n => k + 1 ≤ targetVal a)
                (L (k + 1) ∩ J) := by
              rw [Finset.disjoint_left]
              intro a ha1 ha2
              simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and,
                targetVal, L] at ha1 ha2
              rw [if_pos ha2.2] at ha1; omega
            have hcard_u : conjPart lam (k + 1) =
                (Finset.univ.filter fun a : Fin n => k + 1 ≤ targetVal a).card +
                  (L (k + 1) ∩ J).card := by
              unfold conjPart; rw [hdecomp, Finset.card_union_of_disjoint hdisj]
            by_cases hkM : k < M
            · have hc1 := hcards k (Finset.mem_range.mpr hkM)
              have hc2 := (hconj (k + 1) (Nat.succ_pos k)).2
              omega
            · have h0_lam : conjPart lam (k + 1) = 0 :=
                conjPart_zero_of_gt lam fun a => by have := hlam_le a; omega
              have h0_ν : conjPart ν (k + 1) = 0 :=
                conjPart_zero_of_gt ν fun a => by have := hν_le a; omega
              omega
        have hSsplit : (Finset.univ.filter fun a : Fin n => c.val ≤ targetVal a).card =
            (S c.val).card + (Finset.univ.filter fun a : Fin n => c.val + 1 ≤ targetVal a).card := by
          have hunion : (Finset.univ.filter fun a : Fin n => c.val ≤ targetVal a) =
              S c.val ∪ (Finset.univ.filter fun a : Fin n => c.val + 1 ≤ targetVal a) := by
            ext a; simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
          have hdisj : Disjoint (S c.val) (Finset.univ.filter fun a : Fin n => c.val + 1 ≤ targetVal a) := by
            rw [Finset.disjoint_filter]; intro a _ h1 h2; omega
          rw [hunion, Finset.card_union_of_disjoint hdisj]
        have h1 := hge_eq c.val (by have := c.isLt; omega)
        have h2 := hge_eq (c.val + 1) (by have := c.isLt; omega)
        have hNsplit := conjPart_eq_partMult_add ν c.val
        change (S c.val).card = partMult ν c.val
        omega
      -- Bijection between valid `τ : Perm (Fin n)` and families `φ : ∀ c : Fin (M + 1), S c ≃ N c`.
      let validPerms : Finset (Equiv.Perm (Fin n)) :=
        Finset.univ.filter fun τ => ∀ a : Fin n, lam a = ν (τ a) + if a ∈ J then 1 else 0
      have hvalid_iff : ∀ τ : Equiv.Perm (Fin n),
          τ ∈ validPerms ↔ ∀ a : Fin n, ν (τ a) = targetVal a := by
        intro τ
        simp only [validPerms, Finset.mem_filter, Finset.mem_univ, true_and, targetVal]
        constructor
        · intro h a; have := h a; split_ifs at this ⊢ <;> omega
        · intro h a
          have ha := h a
          by_cases haJ : a ∈ J
          · have h1 := hge1 a haJ
            rw [if_pos haJ] at ha ⊢; omega
          · rw [if_neg haJ] at ha ⊢; omega
      -- Reassemble block bijections into a permutation.
      let glue : (∀ c : Fin (M + 1), S c.val ≃ N c.val) → Equiv.Perm (Fin n) := fun φ =>
        { toFun := fun a => (φ ⟨targetVal a, Nat.lt_succ_of_le (htarget_le a)⟩
            ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩).1
          invFun := fun b => ((φ ⟨ν b, Nat.lt_succ_of_le (hν_le b)⟩).symm
            ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩⟩).1
          left_inv := fun a => by
            dsimp only
            let c : Fin (M + 1) := ⟨targetVal a, Nat.lt_succ_of_le (htarget_le a)⟩
            let y := φ c ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
            have hy : ν y.1 = c.val := (Finset.mem_filter.mp y.2).2
            have hc : (⟨ν y.1, Nat.lt_succ_of_le (hν_le y.1)⟩ : Fin (M + 1)) = c := Fin.ext hy
            change ((φ ⟨ν y.1, Nat.lt_succ_of_le (hν_le y.1)⟩).symm
              ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, rfl⟩⟩).1 = a
            rw [equiv_symm_val_eq_of_idx φ hc _ y.2, Equiv.symm_apply_apply]
          right_inv := fun b => by
            dsimp only
            let c : Fin (M + 1) := ⟨ν b, Nat.lt_succ_of_le (hν_le b)⟩
            let x := (φ c).symm ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩⟩
            have hx : targetVal x.1 = c.val := (Finset.mem_filter.mp x.2).2
            have hc : (⟨targetVal x.1, Nat.lt_succ_of_le (htarget_le x.1)⟩ : Fin (M + 1)) = c := Fin.ext hx
            change (φ ⟨targetVal x.1, Nat.lt_succ_of_le (htarget_le x.1)⟩
              ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, rfl⟩⟩).1 = b
            rw [equiv_val_eq_of_idx φ hc _ x.2, Equiv.apply_symm_apply] }
      -- Decompose `invCount (glue φ) = crossInv J + ∑ c, bijInv (φ c)`.
      have hinv_glue : ∀ φ : (∀ c : Fin (M + 1), S c.val ≃ N c.val),
          invCount (glue φ) =
            crossInv J + ∑ c : Fin (M + 1),
              ((Finset.univ ×ˢ Finset.univ).filter fun p : S c.val × S c.val =>
                p.1 < p.2 ∧ φ c p.2 < φ c p.1).card := by
        intro φ
        let τ := glue φ
        have hτ : ∀ a : Fin n, ν (τ a) = targetVal a := fun a =>
          (Finset.mem_filter.mp (φ ⟨targetVal a, Nat.lt_succ_of_le (htarget_le a)⟩
            ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩).2).2
        unfold invCount
        let P := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ τ p.2 < τ p.1
        have hpart : P = P.filter (fun p => targetVal p.1 ≠ targetVal p.2) ∪
            P.filter (fun p => targetVal p.1 = targetVal p.2) := by
          rw [Finset.union_comm]
          exact (Finset.filter_union_filter_not_eq (fun p : Fin n × Fin n => targetVal p.1 = targetVal p.2) P).symm
        have hdisj : Disjoint (P.filter fun p => targetVal p.1 ≠ targetVal p.2)
            (P.filter fun p => targetVal p.1 = targetVal p.2) :=
          (Finset.disjoint_filter_filter_not P P (fun p : Fin n × Fin n => targetVal p.1 = targetVal p.2)).symm
        change P.card = _
        rw [hpart, Finset.card_union_of_disjoint hdisj]
        congr 1
        · -- Cross-block inversions = `crossInv J`.
          unfold crossInv
          rw [← Finset.card_biUnion]
          · congr 1
            ext ⟨a₁, a₂⟩
            simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, Finset.mem_sdiff, L]
            constructor
            · rintro ⟨⟨hlt, hτlt⟩, hne⟩
              have hνle : ν (τ a₁) ≤ ν (τ a₂) := hν (le_of_lt hτlt)
              rw [hτ, hτ] at hνle
              have ht_lt : targetVal a₁ < targetVal a₂ := lt_of_le_of_ne hνle hne
              have hlam_le' : lam a₂ ≤ lam a₁ := hlam (le_of_lt hlt)
              have hsame : lam a₁ = lam a₂ ∧ a₁ ∈ J ∧ a₂ ∉ J := by
                dsimp only [targetVal] at ht_lt
                by_cases h1 : a₁ ∈ J <;> by_cases h2 : a₂ ∈ J
                · rw [if_pos h1, if_pos h2] at ht_lt; omega
                · rw [if_pos h1, if_neg h2] at ht_lt; exact ⟨by omega, h1, h2⟩
                · rw [if_neg h1, if_pos h2] at ht_lt; omega
                · rw [if_neg h1, if_neg h2] at ht_lt; omega
              have hpos1 : 1 ≤ lam a₁ := hge1 a₁ hsame.2.1
              have hltM : lam a₁ - 1 < M := by have := hlam_le a₁; omega
              refine ⟨lam a₁ - 1, hltM, ?_, hlt⟩
              have heqc : lam a₁ - 1 + 1 = lam a₁ := by omega
              rw [heqc]
              exact ⟨⟨rfl, hsame.2.1⟩, ⟨hsame.1.symm, fun h => hsame.2.2 h.2⟩⟩
            · rintro ⟨c, _, ⟨⟨h1, h1J⟩, ⟨h2, h2not⟩⟩, hlt⟩
              have h2nJ : a₂ ∉ J := fun h => h2not ⟨h2, h⟩
              have ht1 : targetVal a₁ = c := by dsimp [targetVal]; rw [if_pos h1J, h1]; omega
              have ht2 : targetVal a₂ = c + 1 := by dsimp [targetVal]; rw [if_neg h2nJ, h2]; omega
              have hτlt : τ a₂ < τ a₁ := by
                by_contra hge
                have hνle : ν (τ a₂) ≤ ν (τ a₁) := hν (not_lt.mp hge)
                rw [hτ, hτ, ht1, ht2] at hνle; omega
              exact ⟨⟨hlt, hτlt⟩, by omega⟩
          · intro c₁ _ c₂ _ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter, Finset.mem_univ,
              true_and, L] at hp1 hp2
            omega
        · -- Same-block inversions = `∑ c : Fin (M + 1), bijInv (φ c)`.
          have hdisj_b : ((Finset.univ : Finset (Fin (M + 1))) : Set (Fin (M + 1))).PairwiseDisjoint fun c =>
              P.filter (fun p => targetVal p.1 = c.val ∧ targetVal p.2 = c.val) := by
            intro c₁ _ c₂ _ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_filter] at hp1 hp2
            exact hne (Fin.ext (hp1.2.1.symm.trans hp2.2.1))
          have hunion_b : P.filter (fun p => targetVal p.1 = targetVal p.2) =
              Finset.univ.biUnion fun c : Fin (M + 1) =>
                P.filter (fun p => targetVal p.1 = c.val ∧ targetVal p.2 = c.val) := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hp, heq⟩
              exact ⟨⟨targetVal p.1, Nat.lt_succ_of_le (htarget_le p.1)⟩, hp, rfl, heq.symm⟩
            · rintro ⟨c, hp, h1, h2⟩
              exact ⟨hp, h1.trans h2.symm⟩
          rw [hunion_b, Finset.card_biUnion hdisj_b]
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.card_bij
            (fun p hp =>
              (⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩⟩,
               ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩⟩))
            ?_ ?_ ?_
          · intro p hp
            simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
            refine ⟨hp.1.1, ?_⟩
            have hτ1 : τ p.1 = (φ c ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩⟩).1 :=
              equiv_val_eq_of_idx φ (Fin.ext hp.2.1) _ _
            have hτ2 : τ p.2 = (φ c ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩⟩).1 :=
              equiv_val_eq_of_idx φ (Fin.ext hp.2.2) _ _
            exact Subtype.mk_lt_mk.mpr (by
              change (φ c ⟨p.2, _⟩).1 < (φ c ⟨p.1, _⟩).1
              rw [← hτ1, ← hτ2]; exact hp.1.2)
          · intro p₁ _ p₂ _ h
            simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
            exact Prod.ext h.1 h.2
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
            have hq1 : targetVal q.1.1 = c.val := (Finset.mem_filter.mp q.1.2).2
            have hq2 : targetVal q.2.1 = c.val := (Finset.mem_filter.mp q.2.2).2
            refine ⟨(q.1.1, q.2.1), ?_, by simp⟩
            simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            have hτ1 : τ q.1.1 = (φ c q.1).1 :=
              equiv_val_eq_of_idx φ (Fin.ext hq1) _ q.1.2
            have hτ2 : τ q.2.1 = (φ c q.2).1 :=
              equiv_val_eq_of_idx φ (Fin.ext hq2) _ q.2.2
            exact ⟨⟨hq.1, by rw [hτ1, hτ2]; exact hq.2⟩, hq1, hq2⟩
      -- Sum over `validPerms` via `glue`.
      rw [← Finset.sum_filter]
      change ∑ τ ∈ validPerms, (Polynomial.X : Polynomial ℤ) ^ invCount τ = _
      symm
      calc Polynomial.X ^ crossInv J * ∏ c ∈ Finset.range (M + 1), qFact (partMult ν c)
          = Polynomial.X ^ crossInv J * ∏ c : Fin (M + 1), qFact (S c.val).card := by
              congr 1
              rw [← Fin.prod_univ_eq_prod_range]
              refine Finset.prod_congr rfl fun c _ => ?_
              rw [hScard c]; rfl
        _ = Polynomial.X ^ crossInv J * ∏ c : Fin (M + 1),
              ∑ e : S c.val ≃ N c.val,
                Polynomial.X ^ ((Finset.univ ×ˢ Finset.univ).filter fun p : S c.val × S c.val =>
                  p.1 < p.2 ∧ e p.2 < e p.1).card := by
              congr 1
              refine Finset.prod_congr rfl fun c _ => (sum_X_pow_bijInv (S c.val) (N c.val) (hScard c)).symm
        _ = ∑ φ : (∀ c : Fin (M + 1), S c.val ≃ N c.val),
              Polynomial.X ^ (crossInv J + ∑ c : Fin (M + 1),
                ((Finset.univ ×ˢ Finset.univ).filter fun p : S c.val × S c.val =>
                  p.1 < p.2 ∧ φ c p.2 < φ c p.1).card) := by
              rw [Fintype.prod_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun φ _ => ?_
              rw [pow_add, Finset.prod_pow_eq_pow_sum]
        _ = ∑ τ ∈ validPerms, Polynomial.X ^ invCount τ := by
              refine Finset.sum_bij (fun φ _ => glue φ) ?_ ?_ ?_ ?_
              · intro φ _
                rw [hvalid_iff]
                intro a
                exact (Finset.mem_filter.mp (φ ⟨targetVal a, Nat.lt_succ_of_le (htarget_le a)⟩
                  ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩).2).2
              · intro φ₁ _ φ₂ _ heq
                funext c; apply Equiv.ext; intro x; apply Subtype.ext
                have hx : targetVal x.1 = c.val := (Finset.mem_filter.mp x.2).2
                have h := congrFun (congrArg DFunLike.coe heq) x.1
                have hc : (⟨targetVal x.1, Nat.lt_succ_of_le (htarget_le x.1)⟩ : Fin (M + 1)) = c :=
                  Fin.ext hx
                have h1 : (glue φ₁) x.1 = (φ₁ c x).1 :=
                  equiv_val_eq_of_idx φ₁ hc _ x.2
                have h2 : (glue φ₂) x.1 = (φ₂ c x).1 :=
                  equiv_val_eq_of_idx φ₂ hc _ x.2
                rw [h1, h2] at h
                exact h
              · intro τ hτ
                have hτv := (hvalid_iff τ).mp hτ
                let φ : ∀ c : Fin (M + 1), S c.val ≃ N c.val := fun c =>
                  { toFun := fun x => ⟨τ x.1, Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, by rw [hτv]; exact (Finset.mem_filter.mp x.2).2⟩⟩
                    invFun := fun y => ⟨τ⁻¹ y.1, Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, by
                        have h1 := hτv (τ⁻¹ y.1)
                        have h2 : τ (τ⁻¹ y.1) = y.1 := Equiv.apply_symm_apply τ y.1
                        rw [h2] at h1
                        rw [← h1]; exact (Finset.mem_filter.mp y.2).2⟩⟩
                    left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply τ x.1)
                    right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply τ y.1) }
                refine ⟨φ, Finset.mem_univ _, ?_⟩
                ext a; rfl
              · intro φ _; rw [hinv_glue φ]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    congr 1
    -- Outer sum over `J ∈ goodJ`: bijection with `∀ c : Fin M, (L (c+1)).powersetCard (lam'_{c+1} - ν'_{c+1})`.
    let blockFinset : Fin M → Finset (Finset (Fin n)) := fun c =>
      (L (c.val + 1)).powersetCard (conjPart lam (c.val + 1) - conjPart ν (c.val + 1))
    unfold psiPrime
    rw [← Fin.prod_univ_eq_prod_range]
    calc (∑ J ∈ goodJ, Polynomial.X ^ crossInv J)
        = ∑ B ∈ Fintype.piFinset blockFinset,
            ∏ c : Fin M, Polynomial.X ^
              ((B c ×ˢ (L (c.val + 1) \ B c)).filter fun p : Fin n × Fin n => p.1 < p.2).card := by
            symm
            refine Finset.sum_bij (fun B _ => Finset.univ.biUnion B) ?_ ?_ ?_ ?_
            · intro B hB
              have hBm : ∀ c : Fin M, B c ⊆ L (c.val + 1) ∧
                  (B c).card = conjPart lam (c.val + 1) - conjPart ν (c.val + 1) := fun c =>
                Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB) c)
              have hdisj_B : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint B := by
                intro c₁ _ c₂ _ hne
                show Disjoint _ _
                rw [Finset.disjoint_left]
                intro a ha1 ha2
                have h1 := (Finset.mem_filter.mp ((hBm c₁).1 ha1)).2
                have h2 := (Finset.mem_filter.mp ((hBm c₂).1 ha2)).2
                exact hne (Fin.ext (by omega))
              have hcard_J : (Finset.univ.biUnion B).card = r := by
                rw [Finset.card_biUnion hdisj_B]
                have h1 : (∑ c : Fin M, (B c).card) =
                    ∑ c ∈ Finset.range M, (conjPart lam (c + 1) - conjPart ν (c + 1)) := by
                  rw [← Fin.sum_univ_eq_sum_range]
                  exact Finset.sum_congr rfl fun c _ => (hBm c).2
                rw [h1]
                have h2 : (∑ c ∈ Finset.range M, (conjPart lam (c + 1) - conjPart ν (c + 1))) +
                    (∑ c ∈ Finset.range M, conjPart ν (c + 1)) =
                    ∑ c ∈ Finset.range M, conjPart lam (c + 1) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun c _ => ?_
                  have := (hconj (c + 1) (Nat.succ_pos c)).2
                  omega
                rw [sum_conjPart_eq_sum lam M hlam_le, sum_conjPart_eq_sum ν M hν_le] at h2
                omega
              simp only [goodJ, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                true_and, hcard_J]
              refine ⟨?_, ?_⟩
              · intro a ha
                obtain ⟨c, _, hac⟩ := Finset.mem_biUnion.mp ha
                have h1 := (Finset.mem_filter.mp ((hBm c).1 hac)).2
                omega
              · intro c hc
                have hlt : c < M := Finset.mem_range.mp hc
                have hinter : L (c + 1) ∩ Finset.univ.biUnion B = B ⟨c, hlt⟩ := by
                  ext a
                  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨haL, ⟨c', hac'⟩⟩
                    have h1 := (Finset.mem_filter.mp haL).2
                    have h2 := (Finset.mem_filter.mp ((hBm c').1 hac')).2
                    have heq : c' = ⟨c, hlt⟩ := Fin.ext (by dsimp; omega)
                    rwa [← heq]
                  · intro haB
                    exact ⟨(hBm ⟨c, hlt⟩).1 haB, ⟨⟨c, hlt⟩, haB⟩⟩
                rw [hinter]
                exact (hBm ⟨c, hlt⟩).2
            · intro B₁ hB₁ B₂ hB₂ heq
              have hBm₁ : ∀ c : Fin M, B₁ c ⊆ L (c.val + 1) := fun c =>
                (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB₁) c)).1
              have hBm₂ : ∀ c : Fin M, B₂ c ⊆ L (c.val + 1) := fun c =>
                (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB₂) c)).1
              funext c; ext a
              have h := Finset.ext_iff.mp heq a
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at h
              constructor
              · intro ha1
                obtain ⟨c', hac'⟩ := h.mp ⟨c, ha1⟩
                have h1 := (Finset.mem_filter.mp (hBm₁ c ha1)).2
                have h2 := (Finset.mem_filter.mp (hBm₂ c' hac')).2
                have heqc : c' = c := Fin.ext (by omega)
                rwa [← heqc]
              · intro ha2
                obtain ⟨c', hac'⟩ := h.mpr ⟨c, ha2⟩
                have h1 := (Finset.mem_filter.mp (hBm₁ c' hac')).2
                have h2 := (Finset.mem_filter.mp (hBm₂ c ha2)).2
                have heqc : c' = c := Fin.ext (by omega)
                rwa [← heqc]
            · intro J hJ
              have hJp := (Finset.mem_filter.mp hJ).2
              refine ⟨fun c => L (c.val + 1) ∩ J, ?_, ?_⟩
              · rw [Fintype.mem_piFinset]
                intro c
                exact Finset.mem_powersetCard.mpr
                  ⟨Finset.inter_subset_left, hJp.2 c.val (Finset.mem_range.mpr c.isLt)⟩
              · ext a
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, L,
                  Finset.mem_filter]
                constructor
                · rintro ⟨_, _, haJ⟩; exact haJ
                · intro haJ
                  have h1 := hJp.1 a haJ
                  have hle := hlam_le a
                  exact ⟨⟨lam a - 1, by omega⟩, by dsimp; omega, haJ⟩
            · intro B hB
              have hBm : ∀ c : Fin M, B c ⊆ L (c.val + 1) := fun c =>
                (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hB) c)).1
              rw [Finset.prod_pow_eq_pow_sum]
              congr 1
              unfold crossInv
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun c _ => ?_
              have hinter : L (c.val + 1) ∩ Finset.univ.biUnion B = B c := by
                ext a
                simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨haL, ⟨c', hac'⟩⟩
                  have h1 := (Finset.mem_filter.mp haL).2
                  have h2 := (Finset.mem_filter.mp (hBm c' hac')).2
                  have heqc : c' = c := Fin.ext (by omega)
                  rwa [← heqc]
                · intro haB; exact ⟨hBm c haB, ⟨c, haB⟩⟩
              rw [hinter]
      _ = ∏ c : Fin M, ∑ B ∈ blockFinset c,
            Polynomial.X ^ ((B ×ˢ (L (c.val + 1) \ B)).filter fun p : Fin n × Fin n => p.1 < p.2).card :=
            (Finset.prod_univ_sum blockFinset fun c B =>
              Polynomial.X ^ ((B ×ˢ (L (c.val + 1) \ B)).filter fun p : Fin n × Fin n => p.1 < p.2).card).symm
      _ = ∏ c : Fin M, qBinom (partMult lam (c.val + 1)) (conjPart lam (c.val + 1) - conjPart ν (c.val + 1)) := by
            refine Finset.prod_congr rfl fun c _ => ?_
            exact sum_X_pow_finsetSubsetInv (L (c.val + 1)) (conjPart lam (c.val + 1) - conjPart ν (c.val + 1))
  · rw [if_neg hvs]
    refine Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun τ _ => ?_
    rw [if_neg]
    intro hcond
    exact hvs (hvalid_props J τ hcond).1

/-! ### Master Coefficient Formula and Macdonald's Vertical-Strip Pieri Rule -/

/-- Exact coefficient of `x^(lam + (M+1)ρ)` in `e_r(x) * hallNum ν u * wKernel n M u`. -/
lemma coeff_elemSym_mul_hallNum_mul_wKernel {n r M : ℕ} (u : Polynomial ℤ)
    {ν lam : Fin n → ℕ}
    (hν : Antitone ν) (hlam : Antitone lam)
    (hsum : ∑ i : Fin n, lam i = (∑ i : Fin n, ν i) + r)
    (hM : ∑ i : Fin n, lam i ≤ M) :
    (elemSymPoly n r * hallNum ν u * wKernel n M u).coeff
      (Finsupp.equivFunOnFinite.symm lam + (M + 1) • rhoFinsupp n) =
    if IsVertStrip ν lam then (psiPrime M ν lam).comp u * vNorm ν u else 0 := by
  classical
  have hν_le : ∀ a : Fin n, ν a ≤ M := fun a => by
    have hle : ν a ≤ ∑ i : Fin n, ν i :=
      Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  rw [mul_assoc, hallNum_mul_wKernel ν M u]
  unfold elemSymPoly
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      ((∏ i ∈ J, (MvPolynomial.X i : PolyX n)) *
        ∑ σ : Equiv.Perm (Fin n),
          (∏ i : Fin n, MvPolynomial.X (σ i) ^ ν i) *
          ∏ p ∈ upperPairs n, ∑ k ∈ Finset.range (M + 2),
            MvPolynomial.C (rhsCoeff σ u M p k) *
              MvPolynomial.X p.1 ^ (M + 1 - k) * MvPolynomial.X p.2 ^ k).coeff
        (Finsupp.equivFunOnFinite.symm lam + (M + 1) • rhoFinsupp n) =
      ∑ τ : Equiv.Perm (Fin n),
        if (∀ a : Fin n, lam a = ν (τ a) + if a ∈ J then 1 else 0) then
          u ^ invCount τ
        else 0 := by
    intro J hJ
    have hJcard : J.card = r := (Finset.mem_powersetCard.mp hJ).2
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    let σ := τ⁻¹
    have hσinv : σ⁻¹ = τ := inv_inv τ
    -- Express `∏_{i ∈ J} X i * ∏_i X (σ i)^(ν i)` as a single monomial.
    have hmon_J : (∏ i ∈ J, (MvPolynomial.X i : PolyX n)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a => if a ∈ J then 1 else 0) 1 := by
      have hprod : ∀ S : Finset (Fin n),
          (∏ i ∈ S, (MvPolynomial.X i : PolyX n)) =
          MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
          have hX : (MvPolynomial.X i : PolyX n) = MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
          rw [hX, MvPolynomial.monomial_mul, one_mul]
      rw [hprod J]
      refine congrArg (fun e => MvPolynomial.monomial e (1 : Polynomial ℤ)) ?_
      ext a
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, equivFunOnFinite_symm_apply]
      by_cases ha : a ∈ J
      · rw [if_pos ha, Finset.sum_eq_single a]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exact absurd ha h
      · rw [if_neg ha, Finset.sum_eq_zero]
        intro i hi; simp [show i ≠ a from fun h => ha (h ▸ hi)]
    have hmon_ν : (∏ i : Fin n, (MvPolynomial.X (σ i) : PolyX n) ^ ν i) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a => ν (σ⁻¹ a)) 1 := by
      rw [← Equiv.prod_comp σ⁻¹]
      have hprod : ∀ S : Finset (Fin n),
          (∏ a ∈ S, (MvPolynomial.X a : PolyX n) ^ ν (σ⁻¹ a)) =
          MvPolynomial.monomial (∑ a ∈ S, Finsupp.single a (ν (σ⁻¹ a))) 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, one_mul]
      have hsimp : (∏ a : Fin n, (MvPolynomial.X (σ (σ⁻¹ a)) : PolyX n) ^ ν (σ⁻¹ a)) =
          ∏ a : Fin n, (MvPolynomial.X a : PolyX n) ^ ν (σ⁻¹ a) :=
        Finset.prod_congr rfl fun a _ => by simp
      rw [hsimp, hprod Finset.univ]
      refine congrArg (fun e => MvPolynomial.monomial e (1 : Polynomial ℤ)) ?_
      ext a
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, equivFunOnFinite_symm_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp only [Equiv.inv_apply]
    change ((∏ i ∈ J, (MvPolynomial.X i : PolyX n)) *
        ((∏ i : Fin n, MvPolynomial.X (σ i) ^ ν i) *
          ∏ p ∈ upperPairs n, ∑ k ∈ Finset.range (M + 2),
            MvPolynomial.C (rhsCoeff σ u M p k) *
              MvPolynomial.X p.1 ^ (M + 1 - k) * MvPolynomial.X p.2 ^ k)).coeff
        (Finsupp.equivFunOnFinite.symm lam + (M + 1) • rhoFinsupp n) = _
    rw [expand_prod_wFactor n M (rhsCoeff σ u M), ← mul_assoc, hmon_J, hmon_ν,
      MvPolynomial.monomial_mul, one_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
    -- Every nonzero term with matching exponent must have `κ = 0` by `kappa_eq_zero_of_match`.
    let κ₀ : upperPairs n → Fin (M + 2) := fun _ => ⟨0, Nat.zero_lt_succ _⟩
    have hzero_other : ∀ κ : upperPairs n → Fin (M + 2), κ ≠ κ₀ →
        (if Finsupp.equivFunOnFinite.symm (fun a => if a ∈ J then 1 else 0) +
              Finsupp.equivFunOnFinite.symm (fun a => ν (σ⁻¹ a)) + edgeExp n M κ =
            Finsupp.equivFunOnFinite.symm lam + (M + 1) • rhoFinsupp n
          then ∏ p : upperPairs n, rhsCoeff σ u M p.1 (κ p).val
          else 0) = 0 := by
      intro κ hκne
      split_ifs with heq
      · by_cases hprod0 : (∏ p : upperPairs n, rhsCoeff σ u M p.1 (κ p).val) = 0
        · exact hprod0
        · exfalso
          have hnoninv : ∀ p : upperPairs n, σ⁻¹ p.1.1 < σ⁻¹ p.1.2 →
              (κ p).val = 0 ∨ (κ p).val = M + 1 := by
            intro p hlt
            have hne0 : rhsCoeff σ u M p.1 (κ p).val ≠ 0 :=
              Finset.prod_ne_zero_iff.mp hprod0 p (Finset.mem_univ p)
            unfold rhsCoeff at hne0
            rw [if_pos hlt] at hne0
            by_cases h0 : (κ p).val = 0
            · exact Or.inl h0
            · by_cases hM1 : (κ p).val = M + 1
              · exact Or.inr hM1
              · rw [if_neg h0, if_neg hM1] at hne0; exact absurd rfl hne0
          have hmatch : ∀ a : Fin n,
              lam a + (∑ p : upperPairs n, if p.1.1 = a then (κ p).val else 0) =
                ν (σ⁻¹ a) + (if a ∈ J then 1 else 0) +
                  (∑ p : upperPairs n, if p.1.2 = a then (κ p).val else 0) := by
            intro a
            have ha := Finsupp.ext_iff.mp heq a
            simp only [Finsupp.add_apply, equivFunOnFinite_symm_apply, Finsupp.smul_apply,
              rhoFinsupp, smul_eq_mul] at ha
            have hedge := edgeExp_apply n M κ a
            omega
          have hall0 := kappa_eq_zero_of_match hν hlam hsum hM J hJcard σ κ hnoninv hmatch
          apply hκne; funext p; exact Fin.ext (hall0 p)
      · rfl
    rw [Finset.sum_eq_single κ₀ (fun κ _ hne => hzero_other κ hne)
      (fun h => absurd (Finset.mem_univ κ₀) h)]
    have hedge0 : edgeExp n M κ₀ = (M + 1) • rhoFinsupp n := by
      ext a
      have := edgeExp_apply n M κ₀ a
      simp only [κ₀, ite_self, Finset.sum_const_zero, add_zero] at this
      simp only [Finsupp.smul_apply, rhoFinsupp, equivFunOnFinite_symm_apply, smul_eq_mul]
      exact this
    rw [hedge0]
    have hcond_iff :
        (Finsupp.equivFunOnFinite.symm (fun a => if a ∈ J then 1 else 0) +
          Finsupp.equivFunOnFinite.symm (fun a => ν (σ⁻¹ a)) + (M + 1) • rhoFinsupp n =
          Finsupp.equivFunOnFinite.symm lam + (M + 1) • rhoFinsupp n) ↔
        (∀ a : Fin n, lam a = ν (τ a) + if a ∈ J then 1 else 0) := by
      rw [add_right_cancel_iff, Finsupp.ext_iff]
      constructor
      · intro h a
        have ha := h a
        simp only [Finsupp.add_apply, equivFunOnFinite_symm_apply, hσinv] at ha
        omega
      · intro h a
        simp only [Finsupp.add_apply, equivFunOnFinite_symm_apply, hσinv]
        have := h a; omega
    have hprod0 : (∏ p : upperPairs n, rhsCoeff σ u M p.1 (κ₀ p).val) = u ^ invCount τ := by
      have hfac : ∀ p : upperPairs n,
          rhsCoeff σ u M p.1 (κ₀ p).val = if τ p.1.2 < τ p.1.1 then u else 1 := by
        intro p
        have hne : τ p.1.1 ≠ τ p.1.2 :=
          fun h => ne_of_lt (Finset.mem_filter.mp p.2).2 (τ.injective h)
        unfold rhsCoeff
        simp only [κ₀, ↓reduceIte, hσinv]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [if_pos hlt, if_neg (not_lt.mpr (le_of_lt hlt))]
        · rw [if_neg (not_lt.mpr (le_of_lt hgt)), if_pos hgt]
      rw [Finset.prod_congr rfl fun p _ => hfac p,
        Finset.prod_coe_sort (upperPairs n) (fun p => if τ p.2 < τ p.1 then u else 1),
        Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      unfold invCount upperPairs
      rw [Finset.filter_filter]
    rw [hprod0]
    by_cases hcond : ∀ a : Fin n, lam a = ν (τ a) + if a ∈ J then 1 else 0
    · rw [if_pos (hcond_iff.mpr hcond), if_pos hcond]
    · rw [if_neg (fun h => hcond (hcond_iff.mp h)), if_neg hcond]
  rw [Finset.sum_congr rfl hterm]
  -- Transfer `sum_valid_J_tau_X` from `Polynomial.X` to arbitrary `u` via `Polynomial.comp · u`.
  have hX := congrArg (fun p : Polynomial ℤ => p.comp u) (sum_valid_J_tau_X hν hlam hsum hM)
  have hlhs_comp :
      (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ∑ τ : Equiv.Perm (Fin n),
          if (∀ a : Fin n, lam a = ν (τ a) + if a ∈ J then 1 else 0) then
            (Polynomial.X : Polynomial ℤ) ^ invCount τ
          else 0).comp u =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ∑ τ : Equiv.Perm (Fin n),
          if (∀ a : Fin n, lam a = ν (τ a) + if a ∈ J then 1 else 0) then
            u ^ invCount τ
          else 0 := by
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs
    · rw [Polynomial.pow_comp, Polynomial.X_comp]
    · exact Polynomial.zero_comp
  rw [hlhs_comp] at hX
  rw [hX]
  split_ifs with hvs
  · rw [Polynomial.mul_comp, Polynomial.prod_comp]
    congr 1
    rw [vNorm_eq_prod_of_subset ν u (Finset.range (M + 1))]
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hν_le i))
  · exact Polynomial.zero_comp

/-- Special case `r = 0`: orthogonality of `hallNum ν u * wKernel n M u` at `lam + (M+1)ρ`. -/
lemma coeff_hallNum_mul_wKernel {n M : ℕ} (u : Polynomial ℤ)
    {ν lam : Fin n → ℕ}
    (hν : Antitone ν) (hlam : Antitone lam)
    (hsum : ∑ i : Fin n, lam i = ∑ i : Fin n, ν i)
    (hM : ∑ i : Fin n, lam i ≤ M) :
    (hallNum ν u * wKernel n M u).coeff
      (Finsupp.equivFunOnFinite.symm lam + (M + 1) • rhoFinsupp n) =
    if lam = ν then vNorm ν u else 0 := by
  have h := coeff_elemSym_mul_hallNum_mul_wKernel (r := 0) u hν hlam (by omega) hM
  rw [elemSymPoly_zero, one_mul] at h
  rw [h]
  by_cases heq : lam = ν
  · subst heq
    have hvs : IsVertStrip lam lam := fun i => ⟨le_rfl, Nat.le_succ _⟩
    rw [if_pos hvs, if_pos rfl]
    have hpsi : psiPrime M lam lam = 1 := by
      unfold psiPrime
      refine Finset.prod_eq_one fun c _ => ?_
      rw [Nat.sub_self, qBinom_zero_right]
    rw [hpsi, Polynomial.one_comp, one_mul]
  · rw [if_neg heq]
    split_ifs with hvs
    · exfalso; apply heq; funext i
      by_contra hne
      have hlt : ν i < lam i := lt_of_le_of_ne (hvs i).1 (Ne.symm hne)
      have hgt : ∑ j : Fin n, ν j < ∑ j : Fin n, lam j :=
        Finset.sum_lt_sum (fun j _ => (hvs j).1) ⟨i, Finset.mem_univ i, hlt⟩
      omega
    · rfl

/-- Macdonald's vertical-strip Pieri rule `e_r * P_ν(u) = ∑_{λ/ν vert strip} ψ'_{λ/ν}(u) P_λ(u)`. -/
lemma elemSym_mul_hallP {n d r M : ℕ} {u : Polynomial ℤ}
    (hu : ∀ m : ℕ, (qFact m).comp u ≠ 0)
    {ν : Fin n → ℕ} (hν : ν ∈ natParts n d) (hM : d + r ≤ M) :
    mapToK (elemSymPoly n r) * hallP ν u =
      ∑ lam ∈ (natParts n (d + r)).filter (IsVertStrip ν),
        toK ((psiPrime M ν lam).comp u) • hallP lam u := by
  obtain ⟨hν_anti, hν_sum⟩ := mem_natParts.mp hν
  -- Multiply both sides by `mapToK (vandermonde n)` and apply `eq_zero_of_alt_mul_wKernel_eq_zero`.
  let D : PolyXK n :=
    mapToK (vandermonde n) *
      (mapToK (elemSymPoly n r) * hallP ν u -
        ∑ lam ∈ (natParts n (d + r)).filter (IsVertStrip ν),
          toK ((psiPrime M ν lam).comp u) • hallP lam u)
  have hD0 : D = 0 := by
    apply eq_zero_of_alt_mul_wKernel_eq_zero (d := d + r) (M := M) u D
    · -- `D` is alternating.
      intro i j hij
      have hsym_e : MvPolynomial.rename (Equiv.swap i j) (mapToK (elemSymPoly n r)) =
          mapToK (elemSymPoly n r) := by
        have hcomm : ((MvPolynomial.rename (Equiv.swap i j) : PolyXK n →ₐ[CoeffK] PolyXK n).toRingHom).comp mapToK =
            mapToK.comp ((MvPolynomial.rename (Equiv.swap i j) : PolyX n →ₐ[Polynomial ℤ] PolyX n).toRingHom) := by
          apply MvPolynomial.ringHom_ext <;> intro x <;> simp [mapToK]
        have h := RingHom.congr_fun hcomm (elemSymPoly n r)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
        rw [h, elemSymPoly_rename]
      have hvan_swap : MvPolynomial.rename (Equiv.swap i j) (mapToK (vandermonde n)) =
          -mapToK (vandermonde n) := by
        have hcomm : ((MvPolynomial.rename (Equiv.swap i j) : PolyXK n →ₐ[CoeffK] PolyXK n).toRingHom).comp mapToK =
            mapToK.comp ((MvPolynomial.rename (Equiv.swap i j) : PolyX n →ₐ[Polynomial ℤ] PolyX n).toRingHom) := by
          apply MvPolynomial.ringHom_ext <;> intro x <;> simp [mapToK]
        have h := RingHom.congr_fun hcomm (vandermonde n)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
        rw [h, vandermonde_rename, Equiv.Perm.sign_swap hij, map_mul]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_neg, map_one]
        ring
      dsimp only [D]
      rw [map_mul, hvan_swap, map_sub, map_mul, hsym_e, hallP_rename, map_sum]
      have hsum_fix : (∑ lam ∈ (natParts n (d + r)).filter (IsVertStrip ν),
          MvPolynomial.rename (Equiv.swap i j)
            (toK ((psiPrime M ν lam).comp u) • hallP lam u)) =
          ∑ lam ∈ (natParts n (d + r)).filter (IsVertStrip ν),
            toK ((psiPrime M ν lam).comp u) • hallP lam u := by
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [map_smul, hallP_rename]
      rw [hsum_fix]
      ring
    · -- `D` is homogeneous of degree `(d + r) + (upperPairs n).card`.
      have h1 : (mapToK (vandermonde n)).IsHomogeneous (upperPairs n).card :=
        (vandermonde_isHomogeneous n).map toK
      have h2 : (mapToK (elemSymPoly n r) * hallP ν u -
          ∑ lam ∈ (natParts n (d + r)).filter (IsVertStrip ν),
            toK ((psiPrime M ν lam).comp u) • hallP lam u).IsHomogeneous (d + r) := by
        apply MvPolynomial.IsHomogeneous.sub
        · have he : (mapToK (elemSymPoly n r)).IsHomogeneous r :=
            (elemSymPoly_isHomogeneous n r).map toK
          have hp : (hallP ν u).IsHomogeneous d := by
            rw [← hν_sum]; exact hallP_isHomogeneous ν u
          rw [add_comm]
          exact he.mul hp
        · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun lam hlam => ?_
          have hlam_sum : ∑ i : Fin n, lam i = d + r :=
            (mem_natParts.mp (Finset.mem_filter.mp hlam).1).2
          have hp : (hallP lam u).IsHomogeneous (d + r) := by
            rw [← hlam_sum]; exact hallP_isHomogeneous lam u
          intro e he
          rw [MvPolynomial.coeff_smul] at he
          exact hp (right_ne_zero_of_smul he)
      rw [add_comm]
      exact h1.mul h2
    · -- Coefficient at `μ + (M+1)ρ` vanishes for every partition `μ` of `d + r`.
      intro μ hμ_anti hμ_sum
      have hD_expand : D * mapToK (wKernel n M u) =
          (toK (vNorm ν u))⁻¹ • mapToK (elemSymPoly n r * hallNum ν u * wKernel n M u) -
          ∑ lam ∈ (natParts n (d + r)).filter (IsVertStrip ν),
            (toK ((psiPrime M ν lam).comp u) * (toK (vNorm lam u))⁻¹) •
              mapToK (hallNum lam u * wKernel n M u) := by
        dsimp only [D]
        rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · calc mapToK (vandermonde n) * (mapToK (elemSymPoly n r) * hallP ν u) * mapToK (wKernel n M u)
              = mapToK (elemSymPoly n r) * (mapToK (vandermonde n) * hallP ν u) * mapToK (wKernel n M u) := by ring
            _ = mapToK (elemSymPoly n r) * ((toK (vNorm ν u))⁻¹ • mapToK (hallNum ν u)) *
                  mapToK (wKernel n M u) := by rw [vandermonde_mul_hallP]
            _ = (toK (vNorm ν u))⁻¹ • mapToK (elemSymPoly n r * hallNum ν u * wKernel n M u) := by
                  rw [mul_smul_comm, smul_mul_assoc, map_mul, map_mul]
        · refine Finset.sum_congr rfl fun lam _ => ?_
          calc mapToK (vandermonde n) * (toK ((psiPrime M ν lam).comp u) • hallP lam u) *
                  mapToK (wKernel n M u)
              = toK ((psiPrime M ν lam).comp u) •
                  ((mapToK (vandermonde n) * hallP lam u) * mapToK (wKernel n M u)) := by
                    rw [mul_smul_comm, smul_mul_assoc]
            _ = toK ((psiPrime M ν lam).comp u) •
                  (((toK (vNorm lam u))⁻¹ • mapToK (hallNum lam u)) * mapToK (wKernel n M u)) := by
                    rw [vandermonde_mul_hallP]
            _ = (toK ((psiPrime M ν lam).comp u) * (toK (vNorm lam u))⁻¹) •
                  mapToK (hallNum lam u * wKernel n M u) := by
                    rw [smul_mul_assoc, smul_smul, map_mul]
      rw [hD_expand, MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_smul, mapToK, MvPolynomial.coeff_map]
      rw [coeff_elemSym_mul_hallNum_mul_wKernel u hν_anti hμ_anti (by omega) (by omega)]
      have hsum_rhs :
          (∑ lam ∈ (natParts n (d + r)).filter (IsVertStrip ν),
            (toK ((psiPrime M ν lam).comp u) * (toK (vNorm lam u))⁻¹) •
              toK ((hallNum lam u * wKernel n M u).coeff
                (Finsupp.equivFunOnFinite.symm μ + (M + 1) • rhoFinsupp n))) =
          if IsVertStrip ν μ then toK ((psiPrime M ν μ).comp u) else 0 := by
        have hterm_eq : ∀ lam ∈ (natParts n (d + r)).filter (IsVertStrip ν),
            (toK ((psiPrime M ν lam).comp u) * (toK (vNorm lam u))⁻¹) •
              toK ((hallNum lam u * wKernel n M u).coeff
                (Finsupp.equivFunOnFinite.symm μ + (M + 1) • rhoFinsupp n)) =
            if μ = lam then toK ((psiPrime M ν lam).comp u) else 0 := by
          intro lam hlam
          obtain ⟨hlam_anti, hlam_sum⟩ := mem_natParts.mp (Finset.mem_filter.mp hlam).1
          rw [coeff_hallNum_mul_wKernel u hlam_anti hμ_anti (by omega) (by omega)]
          split_ifs with heq
          · have hv_ne : toK (vNorm lam u) ≠ 0 := by
              intro h0
              exact vNorm_ne_zero lam hu (toK_injective (h0.trans (map_zero toK).symm))
            simp only [smul_eq_mul]
            rw [mul_assoc, inv_mul_cancel₀ hv_ne, mul_one]
          · simp
        rw [Finset.sum_congr rfl hterm_eq]
        by_cases hvs : IsVertStrip ν μ
        · rw [if_pos hvs, Finset.sum_eq_single μ]
          · rw [if_pos rfl]
          · intro lam _ hne; rw [if_neg (Ne.symm hne)]
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨mem_natParts.mpr ⟨hμ_anti, hμ_sum⟩, hvs⟩) hnot
        · rw [if_neg hvs]
          refine Finset.sum_eq_zero fun lam hlam => ?_
          rw [if_neg]
          intro heq
          exact hvs (heq ▸ (Finset.mem_filter.mp hlam).2)
      rw [hsum_rhs]
      split_ifs with hvs
      · have hv_ne : toK (vNorm ν u) ≠ 0 := by
          intro h0
          exact vNorm_ne_zero ν hu (toK_injective (h0.trans (map_zero toK).symm))
        rw [map_mul, smul_eq_mul]
        calc (toK (vNorm ν u))⁻¹ * (toK ((psiPrime M ν μ).comp u) * toK (vNorm ν u)) -
              toK ((psiPrime M ν μ).comp u)
            = toK ((psiPrime M ν μ).comp u) * ((toK (vNorm ν u))⁻¹ * toK (vNorm ν u)) -
              toK ((psiPrime M ν μ).comp u) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ hv_ne, mul_one, sub_self]
      · simp
  have hvan_ne : mapToK (vandermonde n) ≠ 0 := by
    intro h0
    exact vandermonde_ne_zero n (mapToK_injective (h0.trans (map_zero mapToK).symm))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hD0).resolve_left hvan_ne)


-- === Duality ===

/-!
# Hall–Littlewood Duality, Spanning, Adjointness of `h_r^⊥`, and Nondegeneracy

Defines the finite bilinear pairing `pair n g f` between symmetric polynomials in
`PolyXK n` and `f ∈ LambdaT`, proves:
1. `pair_Qprime_eq_coeff_mul_wKernel`: `⟨g, Q'_μ(u)⟩ = [x^(μ + (M+1)ρ)](g * Δ_n * W_M(u))`,
2. `pair_hallP_Qprime`: `⟨P_λ(u), Q'_μ(u)⟩ = δ_{λ,μ}`,
3. `hallP_span_sym`: `{P_μ(u) : μ ⊢ d}` spans symmetric homogeneous polynomials of degree `d`,
4. `pair_compSym_mul_eq_hPerp`: `⟨h_r * g, f⟩ = ⟨g, h_r^⊥ f⟩`,
5. `eq_zero_of_pair_hallP_eq_zero`: nondegeneracy of `pair n` on `LambdaT` of weight `w ≤ n`.
-/



/-- Sorted part list associated to a monomial `d : ℕ →₀ ℕ` in `h_1, h_2, ...`. -/
noncomputable def partList (d : ℕ →₀ ℕ) : List ℕ :=
  (d.support.sort (· ≥ ·)).flatMap fun k => List.replicate (d k) k

lemma list_map_toList_sum {α : Type*} (S : Finset α) (f : α → ℕ) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

lemma list_flatMap_sum {α : Type*} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma partList_length (d : ℕ →₀ ℕ) :
    (partList d).length = d.sum fun _ e => e := by
  unfold partList
  rw [List.length_flatMap]
  simp only [List.length_replicate, Finsupp.sum]
  have hperm : (d.support.sort (· ≥ ·)).Perm d.support.toList :=
    Finset.sort_perm_toList d.support (· ≥ ·)
  rw [(hperm.map _).sum_eq, list_map_toList_sum]

lemma partList_count (d : ℕ →₀ ℕ) (k : ℕ) : (partList d).count k = d k := by
  unfold partList
  rw [List.count_flatMap]
  have hperm : (d.support.sort (· ≥ ·)).Perm d.support.toList :=
    Finset.sort_perm_toList d.support (· ≥ ·)
  rw [(hperm.map _).sum_eq, list_map_toList_sum]
  by_cases hk : k ∈ d.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [List.count_replicate, hne]
    · intro h; exact absurd hk h
  · rw [Finsupp.notMem_support_iff.mp hk]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : m ≠ k := fun h => hk (h ▸ hm)
    simp [List.count_replicate, hne]

/-- Exponent vector in `Fin n →₀ ℕ` representing monomial `d : ℕ →₀ ℕ`. -/
noncomputable def vecOfMonomial (n : ℕ) (d : ℕ →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin n => (partList d).getD i.val 0

lemma list_count_eq_card_filter (L : List ℕ) (k : ℕ) :
    L.count k = ((Finset.univ : Finset (Fin L.length)).filter fun i => L[i.val] = k).card := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, ih]
    have hsplit : ((Finset.univ : Finset (Fin (x :: xs).length)).filter fun i =>
        (x :: xs)[i.val] = k).card =
      (if x = k then 1 else 0) +
        ((Finset.univ : Finset (Fin xs.length)).filter fun i => xs[i.val] = k).card := by
      rw [Finset.card_filter, Finset.card_filter]
      change (∑ i : Fin (xs.length + 1), if (x :: xs)[i.val] = k then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit]
    by_cases hx : x = k <;> simp [hx, add_comm]

lemma list_sum_eq_fin_getElem_sum (L : List ℕ) :
    (∑ i : Fin L.length, L[i.val]) = L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, ← ih]
    change (∑ i : Fin (xs.length + 1), (x :: xs)[i.val]) = _
    rw [Fin.sum_univ_succ]
    rfl

lemma vecOfMonomial_count_pos {n : ℕ} {d : ℕ →₀ ℕ} (hle : (d.sum fun _ e => e) ≤ n)
    {k : ℕ} (hk : k ≠ 0) :
    (Finset.univ.filter fun i : Fin n => vecOfMonomial n d i = k).card = d k := by
  have hlen : (partList d).length ≤ n := by rwa [partList_length]
  rw [← partList_count d k, list_count_eq_card_filter]
  refine Finset.card_bij (fun i _ => ⟨i.val, by
      have hi : (partList d).getD i.val 0 = k := by
        have := (Finset.mem_filter.mp ‹_›).2
        simpa [vecOfMonomial] using this
      by_contra hge
      rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hi
      exact hk hi.symm⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vecOfMonomial,
      equivFunOnFinite_symm_apply] at hi ⊢
    have hilt : i.val < (partList d).length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hi
      exact hk hi.symm
    rwa [List.getD_eq_getElem _ _ hilt] at hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin (partList d).length → ℕ) h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hlen⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vecOfMonomial,
      equivFunOnFinite_symm_apply]
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact hj

lemma vecOfMonomial_sum {n : ℕ} {d : ℕ →₀ ℕ}
    (hle : (d.sum fun _ e => e) ≤ n) :
    (∑ i : Fin n, vecOfMonomial n d i) = hWeight d := by
  have hlen : (partList d).length ≤ n := by rwa [partList_length]
  have hlist_sum : (partList d).sum = hWeight d := by
    unfold partList hWeight
    rw [list_flatMap_sum]
    have hperm : (d.support.sort (· ≥ ·)).Perm d.support.toList :=
      Finset.sort_perm_toList d.support (· ≥ ·)
    rw [(hperm.map _).sum_eq, list_map_toList_sum]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [List.sum_replicate, smul_eq_mul, mul_comm]
  rw [← hlist_sum, ← list_sum_eq_fin_getElem_sum]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < (partList d).length
  have hsub : (∑ i ∈ S, vecOfMonomial n d i) = ∑ i : Fin n, vecOfMonomial n d i := by
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hnot => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    simp only [vecOfMonomial, equivFunOnFinite_symm_apply]
    exact List.getD_eq_default _ _ hnot
  rw [← hsub]
  refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (partList d).length → ℕ) h)
  · intro j _
    exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hlen⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
  · intro i hi
    simp only [vecOfMonomial, equivFunOnFinite_symm_apply]
    rw [List.getD_eq_getElem _ _ (Finset.mem_filter.mp hi).2]

/-- Two functions `f, g : Fin n → ℕ` with equal positive-value multiplicities differ by a permutation. -/
lemma exists_perm_of_pos_count_eq {n : ℕ} (f g : Fin n → ℕ)
    (hpos : ∀ k : ℕ, k ≠ 0 →
      (Finset.univ.filter fun i : Fin n => f i = k).card =
      (Finset.univ.filter fun i : Fin n => g i = k).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, g (σ i) = f i := by
  classical
  -- First deduce the `k = 0` fiber counts also agree.
  let M : ℕ := max (Finset.univ.sup f) (Finset.univ.sup g)
  have hf_le : ∀ i : Fin n, f i ≤ M := fun i =>
    le_trans (Finset.le_sup (f := f) (Finset.mem_univ i)) (le_max_left _ _)
  have hg_le : ∀ i : Fin n, g i ≤ M := fun i =>
    le_trans (Finset.le_sup (f := g) (Finset.mem_univ i)) (le_max_right _ _)
  have hpart_card : ∀ h : Fin n → ℕ, (∀ i, h i ≤ M) →
      ∑ k ∈ Finset.range (M + 1), (Finset.univ.filter fun i : Fin n => h i = k).card = n := by
    intro h hh
    have hunion : (Finset.univ : Finset (Fin n)) =
        (Finset.range (M + 1)).biUnion fun k => Finset.univ.filter fun i : Fin n => h i = k := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨h i, Nat.lt_succ_of_le (hh i), rfl⟩
    have hdisj : ((Finset.range (M + 1)) : Set ℕ).PairwiseDisjoint
        fun k => Finset.univ.filter fun i : Fin n => h i = k := by
      intro k₁ _ k₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj, ← hunion, Finset.card_univ, Fintype.card_fin]
  have hall : ∀ k : ℕ,
      (Finset.univ.filter fun i : Fin n => f i = k).card =
      (Finset.univ.filter fun i : Fin n => g i = k).card := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hf_sum := hpart_card f hf_le
      have hg_sum := hpart_card g hg_le
      rw [Finset.sum_range_succ'] at hf_sum hg_sum
      have htail : (∑ m ∈ Finset.range M, (Finset.univ.filter fun i : Fin n => f i = m + 1).card) =
          ∑ m ∈ Finset.range M, (Finset.univ.filter fun i : Fin n => g i = m + 1).card :=
        Finset.sum_congr rfl fun m _ => hpos (m + 1) (Nat.succ_ne_zero m)
      omega
    · exact hpos k hk
  -- Build a bijection on each fiber `k` via `Finset.equivOfCardEq` and glue.
  let Ff : ℕ → Finset (Fin n) := fun k => Finset.univ.filter fun i : Fin n => f i = k
  let Fg : ℕ → Finset (Fin n) := fun k => Finset.univ.filter fun i : Fin n => g i = k
  let φ : ∀ k : ℕ, Ff k ≃ Fg k := fun k =>
    ((Ff k).orderIsoOfFin rfl).toEquiv.symm.trans ((Fg k).orderIsoOfFin (hall k).symm).toEquiv
  have htrans : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) {a : Fin n} (h1 : a ∈ Ff k₁) (h2 : a ∈ Ff k₂),
      (φ k₁ ⟨a, h1⟩).1 = (φ k₂ ⟨a, h2⟩).1 := by
    intro k₁ k₂ hk a h1 h2; subst hk; rfl
  have htrans_symm : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) {b : Fin n} (h1 : b ∈ Fg k₁) (h2 : b ∈ Fg k₂),
      ((φ k₁).symm ⟨b, h1⟩).1 = ((φ k₂).symm ⟨b, h2⟩).1 := by
    intro k₁ k₂ hk b h1 h2; subst hk; rfl
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => (φ (f i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).1
      invFun := fun j => ((φ (g j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).1
      left_inv := fun i => by
        dsimp only
        let y := φ (f i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        have hy : g y.1 = f i := (Finset.mem_filter.mp y.2).2
        change ((φ (g y.1)).symm ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, rfl⟩⟩).1 = i
        rw [htrans_symm hy _ y.2, Equiv.symm_apply_apply]
      right_inv := fun j => by
        dsimp only
        let x := (φ (g j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        have hx : f x.1 = g j := (Finset.mem_filter.mp x.2).2
        change (φ (f x.1) ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, rfl⟩⟩).1 = j
        rw [htrans hx _ x.2, Equiv.apply_symm_apply] }
  exact ⟨σ, fun i => (Finset.mem_filter.mp (φ (f i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).2).2⟩

/-- Symmetry of `g : PolyXK n` implies permutation-invariance of its monomial coefficients. -/
lemma coeff_eq_of_sym_perm {n : ℕ} {g : PolyXK n}
    (hsym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ g = g)
    (a b : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (h : ∀ i : Fin n, b (σ i) = a i) :
    g.coeff (Finsupp.equivFunOnFinite.symm b) = g.coeff (Finsupp.equivFunOnFinite.symm a) := by
  have hmap : Finsupp.equivFunOnFinite.symm b =
      Finsupp.mapDomain σ (Finsupp.equivFunOnFinite.symm a) := by
    ext j
    have hmd := Finsupp.mapDomain_apply σ.injective (Finsupp.equivFunOnFinite.symm a) (σ⁻¹ j)
    have hσj : σ (σ⁻¹ j) = j := Equiv.apply_symm_apply σ j
    rw [hσj] at hmd
    simp only [equivFunOnFinite_symm_apply] at hmd ⊢
    rw [hmd, ← h (σ⁻¹ j), hσj]
  rw [hmap]
  nth_rw 1 [← hsym σ]
  exact MvPolynomial.coeff_rename_mapDomain (f := ⇑σ) σ.injective g _

/-! ### Finite Bilinear Pairing `pair n g f` -/

/-- Finite bilinear pairing `⟨g, f⟩` between `g ∈ PolyXK n` and `f ∈ LambdaT`. -/
noncomputable def pair (n : ℕ) (g : PolyXK n) (f : LambdaT) : CoeffK :=
  ∑ d ∈ f.support, toK (f.coeff d) * g.coeff (vecOfMonomial n d)

lemma pair_eq_sum_of_subset {n : ℕ} (g : PolyXK n) {f : LambdaT} {S : Finset (ℕ →₀ ℕ)}
    (hS : f.support ⊆ S) :
    pair n g f = ∑ d ∈ S, toK (f.coeff d) * g.coeff (vecOfMonomial n d) := by
  unfold pair
  refine Finset.sum_subset hS fun d _ hnot => ?_
  rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, zero_mul]

lemma pair_zero_right (n : ℕ) (g : PolyXK n) : pair n g 0 = 0 := by
  simp [pair]

lemma pair_add_right (n : ℕ) (g : PolyXK n) (f₁ f₂ : LambdaT) :
    pair n g (f₁ + f₂) = pair n g f₁ + pair n g f₂ := by
  classical
  let S := f₁.support ∪ f₂.support
  rw [pair_eq_sum_of_subset g (MvPolynomial.support_add : (f₁ + f₂).support ⊆ S),
    pair_eq_sum_of_subset g (Finset.subset_union_left : f₁.support ⊆ S),
    pair_eq_sum_of_subset g (Finset.subset_union_right : f₂.support ⊆ S),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_add, map_add, add_mul]

lemma pair_C_mul_right (n : ℕ) (g : PolyXK n) (p : Polynomial ℤ) (f : LambdaT) :
    pair n g (MvPolynomial.C p * f) = toK p * pair n g f := by
  have hsub : (MvPolynomial.C p * f).support ⊆ f.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hd)
  rw [pair_eq_sum_of_subset g hsub, pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_C_mul, map_mul, mul_assoc]

lemma pair_sum_right {ι : Type*} (n : ℕ) (g : PolyXK n) (S : Finset ι) (f : ι → LambdaT) :
    pair n g (∑ i ∈ S, f i) = ∑ i ∈ S, pair n g (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pair_zero_right]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add_right, ih]

lemma pair_monomial_right (n : ℕ) (g : PolyXK n) (d : ℕ →₀ ℕ) (c : Polynomial ℤ) :
    pair n g (MvPolynomial.monomial d c) = toK c * g.coeff (vecOfMonomial n d) := by
  by_cases hc : c = 0
  · subst hc; simp [pair]
  · unfold pair
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

lemma pair_zero_left (n : ℕ) (f : LambdaT) : pair n 0 f = 0 := by
  unfold pair
  refine Finset.sum_eq_zero fun d _ => by simp

lemma pair_add_left (n : ℕ) (g₁ g₂ : PolyXK n) (f : LambdaT) :
    pair n (g₁ + g₂) f = pair n g₁ f + pair n g₂ f := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by rw [MvPolynomial.coeff_add, mul_add]

lemma pair_sub_left (n : ℕ) (g₁ g₂ : PolyXK n) (f : LambdaT) :
    pair n (g₁ - g₂) f = pair n g₁ f - pair n g₂ f := by
  unfold pair
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => by rw [MvPolynomial.coeff_sub, mul_sub]

lemma pair_smul_left (n : ℕ) (c : CoeffK) (g : PolyXK n) (f : LambdaT) :
    pair n (c • g) f = c * pair n g f := by
  unfold pair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring

lemma pair_sum_left {ι : Type*} (n : ℕ) (S : Finset ι) (g : ι → PolyXK n) (f : LambdaT) :
    pair n (∑ i ∈ S, g i) f = ∑ i ∈ S, pair n (g i) f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pair_zero_left]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add_left, ih]

/-- Product of `n` generators `hGen (a i)` equals `MvPolynomial.monomial d_a 1` when `∀ i, 0 ≤ a i`. -/
lemma prod_hGen_nat_eq_monomial {n : ℕ} (a : Fin n → ℕ) :
    (∏ i : Fin n, hGen (a i : ℤ)) =
      MvPolynomial.monomial (∑ i ∈ Finset.univ.filter (fun i : Fin n => a i ≠ 0),
        Finsupp.single (a i) 1) 1 := by
  have hprod : ∀ S : Finset (Fin n),
      (∏ i ∈ S, hGen (a i : ℤ)) =
      MvPolynomial.monomial (∑ i ∈ S.filter (fun i => a i ≠ 0), Finsupp.single (a i) 1) 1 := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.filter_insert, ih]
      by_cases hai : a i = 0
      · rw [if_neg (not_not.mpr hai), hai, Nat.cast_zero, hGen_zero, one_mul]
      · rw [if_pos hai, Finset.sum_insert (fun h => hi (Finset.mem_filter.mp h).1)]
        have hpos : (0 : ℤ) < (a i : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hai)
        rw [hGen_pos hpos, Int.toNat_natCast]
        have hX : (MvPolynomial.X (a i) : LambdaT) = MvPolynomial.monomial (Finsupp.single (a i) 1) 1 := rfl
        rw [hX, MvPolynomial.monomial_mul, one_mul]
  exact hprod Finset.univ

/-- Pairing a symmetric `g` with `∏ r : Fin n, hGen (a r)` extracts `g.coeff a` (or `0` if any `a r < 0`). -/
lemma pair_prod_hGen {n : ℕ} {g : PolyXK n}
    (hsym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ g = g)
    (a : Fin n → ℤ) :
    pair n g (∏ r : Fin n, hGen (a r)) =
      if ∀ r : Fin n, 0 ≤ a r then
        g.coeff (Finsupp.equivFunOnFinite.symm fun r => (a r).toNat)
      else 0 := by
  classical
  by_cases hnn : ∀ r : Fin n, 0 ≤ a r
  · rw [if_pos hnn]
    let b : Fin n → ℕ := fun r => (a r).toNat
    have hprod_eq : (∏ r : Fin n, hGen (a r)) = ∏ r : Fin n, hGen (b r : ℤ) :=
      Finset.prod_congr rfl fun r _ => by
        dsimp [b]; rw [Int.toNat_of_nonneg (hnn r)]
    rw [hprod_eq, prod_hGen_nat_eq_monomial b, pair_monomial_right, map_one, one_mul]
    let d : ℕ →₀ ℕ := ∑ i ∈ Finset.univ.filter (fun i : Fin n => b i ≠ 0), Finsupp.single (b i) 1
    have hd_sum_le : (d.sum fun _ e => e) ≤ n := by
      have h1 : ∀ S : Finset (Fin n),
          ((∑ i ∈ S, Finsupp.single (b i) 1 : ℕ →₀ ℕ).sum fun _ e => e) = S.card := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
            Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl, ih, add_comm]
      rw [h1]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hd_apply : ∀ k : ℕ, k ≠ 0 → d k = (Finset.univ.filter fun i : Fin n => b i = k).card := by
      intro k hk
      simp only [d, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.card_filter]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      rw [if_neg (hnot ▸ Ne.symm hk)]
    have hcounts : ∀ k : ℕ, k ≠ 0 →
        (Finset.univ.filter fun i : Fin n => b i = k).card =
        (Finset.univ.filter fun i : Fin n => vecOfMonomial n d i = k).card := by
      intro k hk
      rw [vecOfMonomial_count_pos hd_sum_le hk, hd_apply k hk]
    obtain ⟨σ, hσ⟩ := exists_perm_of_pos_count_eq b (fun i => vecOfMonomial n d i) hcounts
    have hvec : vecOfMonomial n d = Finsupp.equivFunOnFinite.symm (fun i => vecOfMonomial n d i) := by
      ext i; simp
    rw [hvec]
    exact coeff_eq_of_sym_perm hsym b (fun i => vecOfMonomial n d i) σ hσ
  · rw [if_neg hnn]
    push Not at hnn
    obtain ⟨r₀, hr₀⟩ := hnn
    have hprod0 : (∏ r : Fin n, hGen (a r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (hGen_neg hr₀)
    rw [hprod0, pair_zero_right]

/-! ### Exact Duality: `⟨g, Q'_μ(u)⟩ = [x^(μ + (M+1)ρ)](g * Δ_n * W_M(u))` -/

/-- For any symmetric homogeneous `g ∈ PolyXK n` of degree `d ≤ M` and partition `μ ∈ natParts n d`,
`pair n g (Qprime u μ) = (g * mapToK (vandermonde n * wKernel n M u)).coeff (μ + (M + 1) • ρ)`. -/
lemma pair_Qprime_eq_coeff_mul_wKernel {n d M : ℕ} (u : Polynomial ℤ)
    {g : PolyXK n}
    (hsym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ g = g)
    (hhom : g.IsHomogeneous d)
    {μ : Fin n → ℕ} (hμ : μ ∈ natParts n d) (hM : d ≤ M) :
    pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) =
      (g * mapToK (vandermonde n * wKernel n M u)).coeff
        (Finsupp.equivFunOnFinite.symm μ + (M + 1) • rhoFinsupp n) := by
  classical
  obtain ⟨_, hμ_sum⟩ := mem_natParts.mp hμ
  have hpos_μ : posSum (List.ofFn fun i : Fin n => (μ i : ℤ)) = d := by
    rw [posSum_eq_fin_sum, ← hμ_sum]
    let e : Fin n ≃ Fin (List.ofFn fun i : Fin n => (μ i : ℤ)).length := finCongr (by simp)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [e]
  -- Expand LHS via `Qprime_eq_upper_sum` with bound `M`.
  rw [Qprime_eq_upper_sum u n (fun i => (μ i : ℤ)) M (by omega), pair_sum_right]
  simp_rw [pair_C_mul_right, pair_prod_hGen hsym]
  -- Expand RHS via `vandermonde_mul_wKernel` + `expand_prod_wFactor`.
  rw [vandermonde_mul_wKernel n M u, expand_prod_wFactor n M (fun _ k => betaExt u M k),
    map_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hrhs_term : ∀ κ : upperPairs n → Fin (M + 2),
      (g * mapToK (MvPolynomial.monomial (edgeExp n M κ)
          (∏ p : upperPairs n, betaExt u M (κ p).val))).coeff
        (Finsupp.equivFunOnFinite.symm μ + (M + 1) • rhoFinsupp n) =
      if h : ∀ r : Fin n, (0 : ℤ) ≤ (μ r : ℤ) +
          (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
          (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0) then
        toK (∏ p : upperPairs n, betaExt u M (κ p).val) *
          g.coeff (Finsupp.equivFunOnFinite.symm fun r =>
            ((μ r : ℤ) +
              (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
              (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0)).toNat)
      else 0 := by
    intro κ
    rw [mapToK, MvPolynomial.map_monomial, MvPolynomial.coeff_mul]
    let eκ := edgeExp n M κ
    let target := Finsupp.equivFunOnFinite.symm μ + (M + 1) • rhoFinsupp n
    let cκ := toK (∏ p : upperPairs n, betaExt u M (κ p).val)
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hnn : ∀ r : Fin n, (0 : ℤ) ≤ (μ r : ℤ) +
        (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
        (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0)
    · rw [dif_pos hnn]
      let γ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun r =>
        ((μ r : ℤ) +
          (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
          (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0)).toNat
      have hγ_add : γ + eκ = target := by
        ext r
        have hedge := edgeExp_apply n M κ r
        have hpos := hnn r
        simp only [γ, eκ, target, Finsupp.add_apply, equivFunOnFinite_symm_apply, Finsupp.smul_apply,
          rhoFinsupp, smul_eq_mul]
        have hs1 : (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) =
            ((∑ p : upperPairs n, if p.1.1 = r then (κ p).val else 0 : ℕ) : ℤ) := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
        have hs2 : (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0) =
            ((∑ p : upperPairs n, if p.1.2 = r then (κ p).val else 0 : ℕ) : ℤ) := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
        rw [hs1, hs2] at hpos ⊢
        omega
      rw [Finset.sum_eq_single (γ, eκ)]
      · rw [if_pos rfl, mul_comm]
      · intro x hx hne
        have hsum : x.1 + x.2 = target := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        split_ifs with heq
        · exfalso
          have hx1 : x.1 = γ := add_right_cancel (by rw [hsum, ← hγ_add, ← heq])
          exact hne (Prod.ext hx1 heq.symm)
        · rw [mul_zero]
      · intro hnot
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hγ_add) hnot
    · rw [dif_neg hnn]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : x.1 + x.2 = target := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      split_ifs with heq
      · exfalso
        apply hnn; intro r
        have hr := Finsupp.ext_iff.mp (by rw [← heq] at hsum; exact hsum : x.1 + eκ = target) r
        have hedge := edgeExp_apply n M κ r
        simp only [eκ, target, Finsupp.add_apply, equivFunOnFinite_symm_apply, Finsupp.smul_apply,
          rhoFinsupp, smul_eq_mul] at hr
        have hs1 : (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) =
            ((∑ p : upperPairs n, if p.1.1 = r then (κ p).val else 0 : ℕ) : ℤ) := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
        have hs2 : (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0) =
            ((∑ p : upperPairs n, if p.1.2 = r then (κ p).val else 0 : ℕ) : ℤ) := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
        rw [hs1, hs2]; omega
      · rw [mul_zero]
  simp_rw [hrhs_term]
  -- Filter RHS to `∀ p, (κ p).val ≤ M` (boundary `κ q = M + 1` kills `g.coeff γ` by homogeneity + cut-sum!).
  let goodK : Finset (upperPairs n → Fin (M + 2)) :=
    Finset.univ.filter fun κ => ∀ p : upperPairs n, (κ p).val ≤ M
  have hrhs_filter :
      (∑ κ ∈ goodK,
        if h : ∀ r : Fin n, (0 : ℤ) ≤ (μ r : ℤ) +
            (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
            (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0) then
          toK (∏ p : upperPairs n, betaExt u M (κ p).val) *
            g.coeff (Finsupp.equivFunOnFinite.symm fun r =>
              ((μ r : ℤ) +
                (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
                (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0)).toNat)
        else 0) =
      ∑ κ : upperPairs n → Fin (M + 2),
        if h : ∀ r : Fin n, (0 : ℤ) ≤ (μ r : ℤ) +
            (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
            (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0) then
          toK (∏ p : upperPairs n, betaExt u M (κ p).val) *
            g.coeff (Finsupp.equivFunOnFinite.symm fun r =>
              ((μ r : ℤ) +
                (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
                (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0)).toNat)
        else 0 := by
    refine Finset.sum_subset (Finset.subset_univ goodK) fun κ _ hnot => ?_
    simp only [goodK, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hnot
    obtain ⟨q, hq⟩ := hnot
    split_ifs with hnn
    · let γ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun r =>
        ((μ r : ℤ) +
          (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
          (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0)).toNat
      have hγ0 : g.coeff γ = 0 := by
        by_contra hnz
        have hdeg : ∑ r : Fin n, γ r = d := by
          have hd := hhom hnz
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
          simpa using hd
        -- Cut-sum over `r ≤ s := q.1.1` gives `(κ q).val ≤ ∑_{r ≤ s} γ r ≤ d ≤ M`, contradicting `M < (κ q).val`!
        let s := q.1.1
        have hcut : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r ≤ s), (γ r : ℤ) =
            (∑ r ∈ Finset.univ.filter (fun r : Fin n => r ≤ s), (μ r : ℤ)) +
            (∑ p : upperPairs n, if p.1.1 ≤ s ∧ s < p.1.2 then ((κ p).val : ℤ) else 0) := by
          have hterm_γ : ∀ r : Fin n, (γ r : ℤ) = (μ r : ℤ) +
              (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
              (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0) := fun r => by
            have hval : γ r = ((μ r : ℤ) +
                (∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) -
                (∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0)).toNat :=
              equivFunOnFinite_symm_apply _ r
            rw [hval]
            exact Int.toNat_of_nonneg (hnn r)
          simp_rw [hterm_γ, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hL : (∑ r ∈ Finset.univ.filter (fun r : Fin n => r ≤ s),
                ∑ p : upperPairs n, if p.1.1 = r then ((κ p).val : ℤ) else 0) =
              (∑ p : upperPairs n, if p.1.1 ≤ s ∧ p.1.2 ≤ s then ((κ p).val : ℤ) else 0) +
              (∑ p : upperPairs n, if p.1.1 ≤ s ∧ s < p.1.2 then ((κ p).val : ℤ) else 0) := by
            rw [Finset.sum_comm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases h1 : p.1.1 ≤ s
            · rw [Finset.sum_eq_single p.1.1]
              · simp only [↓reduceIte, h1, true_and]
                by_cases h2 : p.1.2 ≤ s
                · rw [if_pos h2, if_neg (not_lt.mpr h2), add_zero]
                · rw [if_neg h2, if_pos (not_le.mp h2), zero_add]
              · intro r _ hne; rw [if_neg (Ne.symm hne)]
              · intro hn; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p.1.1, h1⟩) hn
            · rw [Finset.sum_eq_zero]
              · simp [h1]
              · intro r hr
                have hrle : r ≤ s := (Finset.mem_filter.mp hr).2
                rw [if_neg (fun heq : p.1.1 = r => h1 (heq ▸ hrle))]
          have hR : (∑ r ∈ Finset.univ.filter (fun r : Fin n => r ≤ s),
                ∑ p : upperPairs n, if p.1.2 = r then ((κ p).val : ℤ) else 0) =
              ∑ p : upperPairs n, if p.1.1 ≤ s ∧ p.1.2 ≤ s then ((κ p).val : ℤ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hlt : p.1.1 < p.1.2 := (Finset.mem_filter.mp p.2).2
            by_cases h2 : p.1.2 ≤ s
            · have h1 : p.1.1 ≤ s := le_trans (le_of_lt hlt) h2
              rw [if_pos ⟨h1, h2⟩, Finset.sum_eq_single p.1.2]
              · simp
              · intro r _ hne; rw [if_neg (Ne.symm hne)]
              · intro hn; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p.1.2, h2⟩) hn
            · rw [if_neg (fun h => h2 h.2), Finset.sum_eq_zero]
              intro r hr
              have hrle : r ≤ s := (Finset.mem_filter.mp hr).2
              rw [if_neg (fun heq : p.1.2 = r => h2 (heq ▸ hrle))]
          rw [hL, hR]; ring
        have hq_le : ((κ q).val : ℤ) ≤
            ∑ p : upperPairs n, if p.1.1 ≤ s ∧ s < p.1.2 then ((κ p).val : ℤ) else 0 := by
          have hqc : q.1.1 ≤ s ∧ s < q.1.2 := ⟨le_rfl, (Finset.mem_filter.mp q.2).2⟩
          calc ((κ q).val : ℤ) = if q.1.1 ≤ s ∧ s < q.1.2 then ((κ q).val : ℤ) else 0 :=
                (if_pos hqc).symm
            _ ≤ _ := Finset.single_le_sum
                (f := fun p : upperPairs n => if p.1.1 ≤ s ∧ s < p.1.2 then ((κ p).val : ℤ) else 0)
                (fun p _ => by split_ifs <;> positivity) (Finset.mem_univ q)
        have hμ_nn : (0 : ℤ) ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin n => r ≤ s), (μ r : ℤ) :=
          Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
        have hγ_le_d : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r ≤ s), (γ r : ℤ) ≤ (d : ℤ) := by
          rw [← Nat.cast_sum]
          have hle : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r ≤ s), γ r ≤ ∑ r : Fin n, γ r :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          rw [hdeg] at hle; exact_mod_cast hle
        omega
      rw [hγ0, mul_zero]
    · rfl
  rw [← hrhs_filter]
  -- Biject `upperPairs n → Fin (M + 1)` with `goodK`.
  refine Finset.sum_bij (fun κ _ p => ⟨(κ p).val, by have := (κ p).isLt; omega⟩) ?_ ?_ ?_ ?_
  · intro κ _
    simp only [goodK, Finset.mem_filter, Finset.mem_univ, true_and]
    intro p; have := (κ p).isLt; omega
  · intro κ₁ _ κ₂ _ heq
    funext p; apply Fin.ext
    exact congrArg (Fin.val : Fin (M + 2) → ℕ) (congrFun heq p)
  · intro κ hκ
    simp only [goodK, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    refine ⟨fun p => ⟨(κ p).val, by have := hκ p; omega⟩, Finset.mem_univ _, ?_⟩
    funext p; exact Fin.ext rfl
  · intro κ _
    have hbeta : (∏ p : upperPairs n, betaExt u M (κ p).val) =
        ∏ p : upperPairs n, betaPoly u (κ p).val :=
      Finset.prod_congr rfl fun p _ => by
        unfold betaExt; rw [if_pos (by have := (κ p).isLt; omega)]
    split_ifs
    · rw [hbeta]
    · rw [mul_zero]

/-- Hall–Littlewood duality: `pair n (hallP lam u) (Q'_μ(u)) = δ_{lam, μ}`. -/
lemma pair_hallP_Qprime {n d : ℕ} {u : Polynomial ℤ}
    (hu : ∀ m : ℕ, (qFact m).comp u ≠ 0)
    {lam μ : Fin n → ℕ} (hlam : lam ∈ natParts n d) (hμ : μ ∈ natParts n d) :
    pair n (hallP lam u) (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) =
      if lam = μ then 1 else 0 := by
  obtain ⟨hlam_anti, hlam_sum⟩ := mem_natParts.mp hlam
  obtain ⟨hμ_anti, hμ_sum⟩ := mem_natParts.mp hμ
  have hhom : (hallP lam u).IsHomogeneous d := by
    rw [← hlam_sum]; exact hallP_isHomogeneous lam u
  rw [pair_Qprime_eq_coeff_mul_wKernel (M := d) u (hallP_rename lam u) hhom hμ le_rfl]
  have hrew : hallP lam u * mapToK (vandermonde n * wKernel n d u) =
      (toK (vNorm lam u))⁻¹ • mapToK (hallNum lam u * wKernel n d u) := by
    rw [map_mul, ← mul_assoc, mul_comm (hallP lam u), vandermonde_mul_hallP,
      smul_mul_assoc, map_mul]
  rw [hrew, MvPolynomial.coeff_smul, mapToK, MvPolynomial.coeff_map,
    coeff_hallNum_mul_wKernel u hlam_anti hμ_anti (by omega) (by omega)]
  by_cases heq : lam = μ
  · rw [if_pos heq.symm, if_pos heq, smul_eq_mul]
    have hv_ne : toK (vNorm lam u) ≠ 0 := by
      intro h0; exact vNorm_ne_zero lam hu (toK_injective (h0.trans (map_zero toK).symm))
    exact inv_mul_cancel₀ hv_ne
  · rw [if_neg (Ne.symm heq), if_neg heq, map_zero, smul_zero]

/-- Spanning: every symmetric homogeneous `g ∈ PolyXK n` of degree `d` expands in `{hallP μ u}`. -/
lemma hallP_span_sym {n d : ℕ} {u : Polynomial ℤ}
    (hu : ∀ m : ℕ, (qFact m).comp u ≠ 0)
    {g : PolyXK n}
    (hsym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ g = g)
    (hhom : g.IsHomogeneous d) :
    g = ∑ μ ∈ natParts n d,
      pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) • hallP μ u := by
  let D : PolyXK n := mapToK (vandermonde n) *
    (g - ∑ μ ∈ natParts n d,
      pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) • hallP μ u)
  have hD0 : D = 0 := by
    apply eq_zero_of_alt_mul_wKernel_eq_zero (d := d) (M := d) u D
    · intro i j hij
      have hvan_swap : MvPolynomial.rename (Equiv.swap i j) (mapToK (vandermonde n)) =
          -mapToK (vandermonde n) := by
        have hcomm : ((MvPolynomial.rename (Equiv.swap i j) : PolyXK n →ₐ[CoeffK] PolyXK n).toRingHom).comp mapToK =
            mapToK.comp ((MvPolynomial.rename (Equiv.swap i j) : PolyX n →ₐ[Polynomial ℤ] PolyX n).toRingHom) := by
          apply MvPolynomial.ringHom_ext <;> intro x <;> simp [mapToK]
        have h := RingHom.congr_fun hcomm (vandermonde n)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
        rw [h, vandermonde_rename, Equiv.Perm.sign_swap hij, map_mul]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_neg, map_one]
        ring
      dsimp only [D]
      rw [map_mul, hvan_swap, map_sub, hsym, map_sum]
      have hfix : (∑ μ ∈ natParts n d, MvPolynomial.rename (Equiv.swap i j)
          (pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) • hallP μ u)) =
          ∑ μ ∈ natParts n d,
            pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) • hallP μ u :=
        Finset.sum_congr rfl fun μ _ => by rw [map_smul, hallP_rename]
      rw [hfix]; ring
    · have h1 : (mapToK (vandermonde n)).IsHomogeneous (upperPairs n).card :=
        (vandermonde_isHomogeneous n).map toK
      have h2 : (g - ∑ μ ∈ natParts n d,
          pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) • hallP μ u).IsHomogeneous d := by
        apply MvPolynomial.IsHomogeneous.sub hhom
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
        have hμ_sum : ∑ i : Fin n, μ i = d := (mem_natParts.mp hμ).2
        have hp : (hallP μ u).IsHomogeneous d := by rw [← hμ_sum]; exact hallP_isHomogeneous μ u
        intro e he; rw [MvPolynomial.coeff_smul] at he; exact hp (right_ne_zero_of_smul he)
      rw [add_comm]; exact h1.mul h2
    · intro ν hν_anti hν_sum
      have hν : ν ∈ natParts n d := mem_natParts.mpr ⟨hν_anti, hν_sum⟩
      have hD_sym : ∀ σ : Equiv.Perm (Fin n),
          MvPolynomial.rename σ (g - ∑ μ ∈ natParts n d,
            pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) • hallP μ u) =
          g - ∑ μ ∈ natParts n d,
            pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) • hallP μ u := by
        intro σ
        rw [map_sub, hsym, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, hallP_rename]
      have hD_hom : (g - ∑ μ ∈ natParts n d,
          pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) • hallP μ u).IsHomogeneous d := by
        apply MvPolynomial.IsHomogeneous.sub hhom
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
        have hμ_sum : ∑ i : Fin n, μ i = d := (mem_natParts.mp hμ).2
        have hp : (hallP μ u).IsHomogeneous d := by rw [← hμ_sum]; exact hallP_isHomogeneous μ u
        intro e he; rw [MvPolynomial.coeff_smul] at he; exact hp (right_ne_zero_of_smul he)
      have hrew : D * mapToK (wKernel n d u) =
          (g - ∑ μ ∈ natParts n d,
            pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) • hallP μ u) *
          mapToK (vandermonde n * wKernel n d u) := by
        dsimp only [D]; rw [map_mul]; ring
      rw [hrew, ← pair_Qprime_eq_coeff_mul_wKernel u hD_sym hD_hom hν le_rfl,
        pair_sub_left, pair_sum_left]
      have hsum_val : (∑ μ ∈ natParts n d,
          pair n (pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) • hallP μ u)
            (Qprime u (List.ofFn fun i : Fin n => (ν i : ℤ)))) =
          pair n g (Qprime u (List.ofFn fun i : Fin n => (ν i : ℤ))) := by
        have hterm : ∀ μ ∈ natParts n d,
            pair n (pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) • hallP μ u)
              (Qprime u (List.ofFn fun i : Fin n => (ν i : ℤ))) =
            if μ = ν then pair n g (Qprime u (List.ofFn fun i : Fin n => (μ i : ℤ))) else 0 := by
          intro μ hμ
          rw [pair_smul_left, pair_hallP_Qprime hu hμ hν]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single ν]
        · rw [if_pos rfl]
        · intro μ _ hne; rw [if_neg hne]
        · intro hnot; exact absurd hν hnot
      rw [hsum_val, sub_self]
  have hvan_ne : mapToK (vandermonde n) ≠ 0 := by
    intro h0
    exact vandermonde_ne_zero n (mapToK_injective (h0.trans (map_zero mapToK).symm))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hD0).resolve_left hvan_ne)

/-! ### Adjointness of `h_r` and `h_r^⊥` and Nondegeneracy -/

/-- Adjointness: `pair n (h_r * g) f = pair n g (h_r^⊥ f)` for symmetric `g` and `f` of length `≤ n`. -/
lemma pair_compSym_mul_eq_hPerp {n r : ℕ} {g : PolyXK n}
    (hsym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ g = g)
    {f : LambdaT} (hf : ∀ d ∈ f.support, d 0 = 0 ∧ (d.sum fun _ e => e) ≤ n) :
    pair n (mapToK (compSymPoly n r) * g) f = pair n g (hPerp r f) := by
  classical
  -- Reduce by linearity to a single monomial `MvPolynomial.monomial d 1`.
  have hmon : ∀ d : ℕ →₀ ℕ, d 0 = 0 → (d.sum fun _ e => e) ≤ n →
      pair n (mapToK (compSymPoly n r) * g) (MvPolynomial.monomial d 1) =
      pair n g (hPerp r (MvPolynomial.monomial d 1)) := by
    intro d hd0 hle
    let a : Fin n → ℕ := fun i => vecOfMonomial n d i
    -- First show `MvPolynomial.monomial d 1 = ∏ i : Fin n, hGen (a i : ℤ)`.
    have hprod_eq : (∏ i : Fin n, hGen (a i : ℤ)) = MvPolynomial.monomial d 1 := by
      rw [prod_hGen_nat_eq_monomial a]
      refine congrArg (fun e => MvPolynomial.monomial e (1 : Polynomial ℤ)) ?_
      ext k
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases hk : k = 0
      · subst hk
        rw [hd0]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : a i ≠ 0 := (Finset.mem_filter.mp hi).2
        rw [if_neg hne]
      · rw [← vecOfMonomial_count_pos hle hk, Finset.card_filter]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        rw [if_neg (hnot ▸ Ne.symm hk)]
    -- Compute `hPerp r (∏ i, hGen (a i))` directly via `HPerpPoly`.
    have hhPerp : hPerp r (∏ i : Fin n, hGen (a i : ℤ)) =
        ∑ c ∈ Fintype.piFinset (fun i : Fin n => Finset.range (a i + 1)),
          if (∑ i : Fin n, c i) = r then ∏ i : Fin n, hGen ((a i : ℤ) - (c i : ℤ)) else 0 := by
      unfold hPerp
      rw [map_prod]
      have hfac : ∀ i : Fin n,
          HPerpPoly (hGen (a i : ℤ)) =
            ∑ c ∈ Finset.range (a i + 1), Polynomial.monomial c (hGen ((a i : ℤ) - (c : ℤ))) := by
        intro i
        rw [HPerpPoly_hGen_eq_sum (a i : ℤ) (B := a i) le_rfl]
        exact Fin.sum_univ_eq_sum_range
          (fun c => Polynomial.monomial c (hGen ((a i : ℤ) - (c : ℤ)))) (a i + 1)
      rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_univ_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hprod_mon : ∀ S : Finset (Fin n),
          (∏ i ∈ S, Polynomial.monomial (c i) (hGen ((a i : ℤ) - (c i : ℤ)))) =
          Polynomial.monomial (∑ i ∈ S, c i) (∏ i ∈ S, hGen ((a i : ℤ) - (c i : ℤ))) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, ih,
            Polynomial.monomial_mul_monomial]
      rw [hprod_mon Finset.univ, Polynomial.coeff_monomial]
    rw [← hprod_eq, hhPerp, pair_sum_right]
    -- Evaluate RHS using `pair_prod_hGen`.
    have hrhs : (∑ c ∈ Fintype.piFinset (fun i : Fin n => Finset.range (a i + 1)),
        pair n g (if (∑ i : Fin n, c i) = r then ∏ i : Fin n, hGen ((a i : ℤ) - (c i : ℤ)) else 0)) =
        ∑ c ∈ (Fintype.piFinset (fun i : Fin n => Finset.range (a i + 1))).filter
            (fun c => (∑ i : Fin n, c i) = r),
          g.coeff (Finsupp.equivFunOnFinite.symm fun i => a i - c i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcle : ∀ i : Fin n, c i ≤ a i := fun i =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hc) i))
      split_ifs with hsum
      · rw [pair_prod_hGen hsym, if_pos (fun i => by have := hcle i; omega)]
        congr 1; ext i; simp only [equivFunOnFinite_symm_apply]; have := hcle i; omega
      · exact pair_zero_right n g
    rw [hrhs]
    -- Evaluate LHS directly from `MvPolynomial.coeff_mul` + `compSymPoly_coeff`.
    rw [hprod_eq, pair_monomial_right, map_one, one_mul, MvPolynomial.coeff_mul]
    have hcoeff_h : ∀ β : Fin n →₀ ℕ,
        (mapToK (compSymPoly n r)).coeff β = if (∑ i : Fin n, β i) = r then 1 else 0 := by
      intro β
      rw [mapToK, MvPolynomial.coeff_map, compSymPoly_coeff]
      split_ifs <;> simp
    simp_rw [hcoeff_h]
    -- Biject `(β, γ) ∈ antidiagonal (vecOfMonomial n d)` having `∑ β = r` with `c ∈ piFinset` having `∑ c = r`.
    let S_ant := (Finset.HasAntidiagonal.antidiagonal (vecOfMonomial n d)).filter
      fun x => (∑ i : Fin n, x.1 i) = r
    have hlhs_f : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (vecOfMonomial n d),
        (if (∑ i : Fin n, x.1 i) = r then (1 : CoeffK) else 0) * g.coeff x.2) =
        ∑ x ∈ S_ant, g.coeff x.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hlhs_f]
    refine Finset.sum_bij (fun x _ i => x.1 i) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hant, hsum⟩ := Finset.mem_filter.mp hx
      have hadd : x.1 + x.2 = vecOfMonomial n d := Finset.HasAntidiagonal.mem_antidiagonal.mp hant
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hsum⟩
      have hi := Finsupp.ext_iff.mp hadd i
      simp only [Finsupp.add_apply] at hi
      dsimp [a]; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.1 = x₂.1 := by ext i; exact congrFun heq i
      have ha1 : x₁.1 + x₁.2 = vecOfMonomial n d :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx₁).1
      have ha2 : x₂.1 + x₂.2 = vecOfMonomial n d :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx₂).1
      have h2 : x₁.2 = x₂.2 := add_left_cancel (by rw [ha1, ← ha2, h1])
      exact Prod.ext h1 h2
    · intro c hc
      obtain ⟨hpi, hsum⟩ := Finset.mem_filter.mp hc
      have hcle : ∀ i : Fin n, c i ≤ a i := fun i =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hpi) i))
      let x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
        (Finsupp.equivFunOnFinite.symm c, Finsupp.equivFunOnFinite.symm fun i => a i - c i)
      refine ⟨x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
        · ext i
          simp only [x, Finsupp.add_apply, equivFunOnFinite_symm_apply]
          have hci := hcle i
          dsimp only [a] at hci ⊢
          omega
        · simp only [x, equivFunOnFinite_symm_apply]; exact hsum
      · funext i; simp [x]
    · intro x hx
      have hadd : x.1 + x.2 = vecOfMonomial n d :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      congr 1; ext i
      have hi := Finsupp.ext_iff.mp hadd i
      simp only [Finsupp.add_apply, equivFunOnFinite_symm_apply] at hi ⊢
      dsimp [a]; omega
  -- Finish by linearity over `f = ∑ d ∈ f.support, C (f.coeff d) * monomial d 1`.
  have hf_exp : f = ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d 1 := by
    nth_rw 1 [f.as_sum]
    refine Finset.sum_congr rfl fun d _ => by rw [MvPolynomial.C_mul_monomial, mul_one]
  conv_lhs => rw [hf_exp]
  conv_rhs => rw [hf_exp]
  rw [pair_sum_right, hPerp_sum, pair_sum_right]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [pair_C_mul_right, hPerp_C_mul, pair_C_mul_right, hmon d (hf d hd).1 (hf d hd).2]

/-- Nondegeneracy: if `f ∈ LambdaT` is weighted-homogeneous of weight `w ≤ n` and pairs to `0`
with every `hallP lam u` (`lam ∈ natParts n w`), then `f = 0`. -/
lemma eq_zero_of_pair_hallP_eq_zero {n w : ℕ} {u : Polynomial ℤ}
    (hu : ∀ m : ℕ, (qFact m).comp u ≠ 0)
    {f : LambdaT} (hhom : IsWeightedHomog w f) (hw : w ≤ n)
    (hpair : ∀ lam ∈ natParts n w, pair n (hallP lam u) f = 0) :
    f = 0 := by
  classical
  -- First, by spanning, `pair n g f = 0` for EVERY symmetric homogeneous `g` of degree `w`.
  have hall_sym : ∀ g : PolyXK n,
      (∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ g = g) →
      g.IsHomogeneous w → pair n g f = 0 := by
    intro g hsym hg_hom
    rw [hallP_span_sym hu hsym hg_hom, pair_sum_left]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    rw [pair_smul_left, hpair μ hμ, mul_zero]
  -- Now test against the monomial symmetric polynomial `m_{d₀}` for any `d₀ ∈ f.support`.
  by_contra hf0
  obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hf0
  have hd₀_props := hhom d₀ hd₀
  have hsum_le_weight : ∀ d : ℕ →₀ ℕ, d 0 = 0 → (d.sum fun _ e => e) ≤ hWeight d := by
    intro d hd0
    unfold hWeight Finsupp.sum
    refine Finset.sum_le_sum fun k hk => ?_
    have hk0 : k ≠ 0 := fun h => Finsupp.mem_support_iff.mp hk (h ▸ hd0)
    have h1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    calc d k = 1 * d k := (one_mul _).symm
      _ ≤ k * d k := Nat.mul_le_mul_right (d k) h1
  let orbit : Finset (Fin n →₀ ℕ) :=
    Finset.univ.image fun σ : Equiv.Perm (Fin n) => Finsupp.mapDomain σ (vecOfMonomial n d₀)
  let mPoly : PolyXK n := ∑ α ∈ orbit, MvPolynomial.monomial α 1
  have hm_sym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ mPoly = mPoly := by
    intro σ
    dsimp only [mPoly]
    rw [map_sum]
    simp_rw [MvPolynomial.rename_monomial]
    refine Finset.sum_bij (fun α _ => Finsupp.mapDomain σ α) ?_ ?_ ?_ ?_
    · intro α hα
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hα
      rw [← Finsupp.mapDomain_comp]
      exact Finset.mem_image.mpr ⟨σ * τ, Finset.mem_univ _, rfl⟩
    · intro α₁ _ α₂ _ h
      have h1 := congrArg (Finsupp.mapDomain σ.symm) h
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp] at h1
      have hid : (⇑σ.symm ∘ ⇑σ : Fin n → Fin n) = id := by funext x; simp
      simpa [hid] using h1
    · intro β hβ
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hβ
      refine ⟨Finsupp.mapDomain (σ⁻¹ * τ) (vecOfMonomial n d₀),
        Finset.mem_image.mpr ⟨σ⁻¹ * τ, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [← Finsupp.mapDomain_comp]
      have : (⇑σ ∘ ⇑(σ⁻¹ * τ) : Fin n → Fin n) = ⇑τ := by funext x; simp
      rw [this]
    · intro _ _; rfl
  have hm_hom : mPoly.IsHomogeneous w := by
    dsimp only [mPoly]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hα
    intro β hβ
    rw [MvPolynomial.coeff_monomial] at hβ
    split_ifs at hβ with heq
    · subst heq
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      have hsum : (∑ i : Fin n, (Finsupp.mapDomain σ (vecOfMonomial n d₀)) i) =
          ∑ i : Fin n, vecOfMonomial n d₀ i := by
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun i _ => Finsupp.mapDomain_apply σ.injective _ i
      simp only [smul_eq_mul, Pi.one_apply, mul_one, hsum]
      rw [vecOfMonomial_sum (n := n) (le_trans (hsum_le_weight d₀ hd₀_props.1) (by omega)),
        hd₀_props.2]
    · exact absurd rfl hβ
  have hzero := hall_sym mPoly hm_sym hm_hom
  unfold pair at hzero
  have hm_coeff : ∀ d ∈ f.support,
      mPoly.coeff (vecOfMonomial n d) = if d = d₀ then 1 else 0 := by
    intro d hd
    have hd_props := hhom d hd
    dsimp only [mPoly]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases heq : d = d₀
    · subst heq
      rw [if_pos rfl, Finset.sum_eq_single (vecOfMonomial n d)]
      · rw [if_pos rfl]
      · intro α _ hne; rw [if_neg hne]
      · intro hnot
        exfalso; apply hnot
        exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
    · rw [if_neg heq]
      refine Finset.sum_eq_zero fun α hα => ?_
      rw [if_neg]
      intro hα_eq
      apply heq
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hα
      ext k
      by_cases hk : k = 0
      · subst hk; rw [hd_props.1, hd₀_props.1]
      · rw [← vecOfMonomial_count_pos (n := n) (le_trans (hsum_le_weight d hd_props.1) (by omega)) hk,
          ← vecOfMonomial_count_pos (n := n) (le_trans (hsum_le_weight d₀ hd₀_props.1) (by omega)) hk,
          ← hα_eq]
        refine Finset.card_bij (fun i _ => σ⁻¹ i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hmd := Finsupp.mapDomain_apply σ.injective (vecOfMonomial n d₀) (σ⁻¹ i)
          rw [show σ (σ⁻¹ i) = i from Equiv.apply_symm_apply σ i] at hmd
          rw [← hmd]; exact hi
        · intro i₁ _ i₂ _ h; exact σ⁻¹.injective h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨σ j, ?_, Equiv.symm_apply_apply σ j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Finsupp.mapDomain_apply σ.injective]
          exact hj
  have hcollapse : (∑ d ∈ f.support, toK (f.coeff d) * mPoly.coeff (vecOfMonomial n d)) =
      toK (f.coeff d₀) := by
    rw [Finset.sum_eq_single d₀]
    · rw [hm_coeff d₀ hd₀, if_pos rfl, mul_one]
    · intro d hd hne; rw [hm_coeff d hd, if_neg hne, mul_zero]
    · intro hnot; exact absurd hd₀ hnot
  rw [hcollapse] at hzero
  have hc0 : f.coeff d₀ = 0 := toK_injective (hzero.trans (map_zero toK).symm)
  exact MvPolynomial.mem_support_iff.mp hd₀ hc0


-- === Pieri ===

/-!
# Complete-Homogeneous Pieri Rule (Lemma 3.1) and Positivity of `Q'_a(t + 1)` (Theorem 1.2(a))

Proves:
1. `elem_comp_alt_sum`: `∑_{k=0}^r (-1)^k e_k h_{r-k} = 0` for `r ≥ 1`,
2. `psiPrime_cCoeff_alt_sum_eq_zero`: column-wise q-binomial cancellation between `psiPrime` and `cCoeff`,
3. `compSym_mul_hallP`: `h_r * P_μ(u) = ∑_{λ ⊇ μ} c_{λ,μ}(u) P_λ(u)`,
4. `hPerp_Qprime_partition` (Jandhyala Lemma 3.1): `h_r^⊥ Q'_λ(X) = ∑_{μ ⊆ λ} c_{λ,μ}(X) Q'_μ(X)`,
5. `Qprime_shift_inNonnegQSpan` (Jandhyala Theorem 1.2(a)): every `Q'_a(X + 1)` is a
   `ℤ_{≥0}[X]`-linear combination of `{Q'_λ(X) : λ ⊢ |a|}`.
-/



/-! ### Elementary-Complete Alternating Sum Identity -/

/-- `∑_{k=0}^r (-1)^k e_k(x) h_{r - k}(x) = 0` for `r ≥ 1` in `PolyX n`. -/
lemma elem_comp_alt_sum (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.range (r + 1),
      MvPolynomial.C ((-1 : Polynomial ℤ) ^ k) * elemSymPoly n k * compSymPoly n (r - k) = 0 := by
  classical
  apply MvPolynomial.ext
  intro α
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum]
  -- Evaluate the coefficient of `α` in each `k`-term.
  have hterm : ∀ k ∈ Finset.range (r + 1),
      (MvPolynomial.C ((-1 : Polynomial ℤ) ^ k) * elemSymPoly n k * compSymPoly n (r - k)).coeff α =
      if (∑ i : Fin n, α i) = r then
        (-1 : Polynomial ℤ) ^ k *
          (((Finset.univ : Finset (Fin n)).filter fun i => 0 < α i).powersetCard k).card
      else 0 := by
    intro k hk
    have hkle : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, MvPolynomial.coeff_C_mul]
    unfold elemSymPoly
    rw [Finset.sum_mul, MvPolynomial.coeff_sum]
    have hJterm : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ((∏ i ∈ J, (MvPolynomial.X i : PolyX n)) * compSymPoly n (r - k)).coeff α =
        if (∑ i : Fin n, α i) = r ∧ (∀ i ∈ J, 0 < α i) then 1 else 0 := by
      intro J hJ
      have hJcard : J.card = k := (Finset.mem_powersetCard.mp hJ).2
      have hmon_J : (∏ i ∈ J, (MvPolynomial.X i : PolyX n)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a => if a ∈ J then 1 else 0) 1 := by
        have hprod : ∀ S : Finset (Fin n),
            (∏ i ∈ S, (MvPolynomial.X i : PolyX n)) =
            MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
            have hX : (MvPolynomial.X i : PolyX n) = MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
            rw [hX, MvPolynomial.monomial_mul, one_mul]
        rw [hprod J]
        refine congrArg (fun e => MvPolynomial.monomial e (1 : Polynomial ℤ)) ?_
        ext a
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, equivFunOnFinite_symm_apply]
        by_cases ha : a ∈ J
        · rw [if_pos ha, Finset.sum_eq_single a]
          · simp
          · intro i _ hne; simp [hne]
          · intro h; exact absurd ha h
        · rw [if_neg ha, Finset.sum_eq_zero]
          intro i hi; simp [show i ≠ a from fun h => ha (h ▸ hi)]
      let eJ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => if a ∈ J then 1 else 0
      rw [hmon_J, MvPolynomial.coeff_mul]
      simp_rw [MvPolynomial.coeff_monomial, compSymPoly_coeff]
      by_cases hsub : ∀ i ∈ J, 0 < α i
      · let γ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => α a - if a ∈ J then 1 else 0
        have hadd : eJ + γ = α := by
          ext a
          simp only [eJ, γ, Finsupp.add_apply, equivFunOnFinite_symm_apply]
          by_cases ha : a ∈ J
          · have hpos := hsub a ha; rw [if_pos ha]; omega
          · rw [if_neg ha]; omega
        rw [Finset.sum_eq_single (eJ, γ)]
        · dsimp only
          rw [if_pos rfl, one_mul]
          have hγ_sum : (∑ i : Fin n, γ i) + k = ∑ i : Fin n, α i := by
            have heJ_sum : ∑ i : Fin n, eJ i = k := by
              simp only [eJ, equivFunOnFinite_symm_apply]
              rw [← Finset.card_filter]
              have : (Finset.univ.filter fun i : Fin n => i ∈ J) = J := by ext i; simp
              rw [this, hJcard]
            rw [← heJ_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have := Finsupp.ext_iff.mp hadd i
            simp only [Finsupp.add_apply] at this
            omega
          by_cases hαsum : ∑ i : Fin n, α i = r
          · rw [if_pos (by omega), if_pos ⟨hαsum, hsub⟩]
          · rw [if_neg (by omega), if_neg (fun h => hαsum h.1)]
        · intro x hx hne
          have hsum : x.1 + x.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          by_cases heq : eJ = x.1
          · exfalso
            have hx2 : x.2 = γ := add_left_cancel (by rw [hsum, ← hadd, ← heq])
            exact hne (Prod.ext heq.symm hx2)
          · rw [if_neg heq, zero_mul]
        · intro hnot
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hadd) hnot
      · rw [if_neg (fun h => hsub h.2)]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hsum : x.1 + x.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        by_cases heq : eJ = x.1
        · exfalso; apply hsub; intro i hi
          have h1 := Finsupp.ext_iff.mp (by rw [← heq] at hsum; exact hsum : eJ + x.2 = α) i
          simp only [eJ, Finsupp.add_apply, equivFunOnFinite_symm_apply, if_pos hi] at h1
          omega
        · rw [if_neg heq, zero_mul]
    rw [Finset.sum_congr rfl hJterm]
    by_cases hαsum : ∑ i : Fin n, α i = r
    · rw [if_pos hαsum]
      congr 1
      have hfilt : (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            if (∑ i : Fin n, α i) = r ∧ (∀ i ∈ J, 0 < α i) then (1 : Polynomial ℤ) else 0) =
          ((((Finset.univ : Finset (Fin n)).powersetCard k).filter fun J => ∀ i ∈ J, 0 < α i).card : Polynomial ℤ) := by
        simp only [hαsum, true_and, Finset.sum_boole]
      rw [hfilt]
      congr 1
      congr 1
      ext J
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
      constructor
      · rintro ⟨⟨_, hcard⟩, hpos⟩
        exact ⟨fun x hx => ⟨Finset.mem_univ x, hpos x hx⟩, hcard⟩
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨fun x _ => Finset.mem_univ x, hcard⟩, fun i hi => (hsub hi).2⟩
    · rw [if_neg hαsum]
      have h0 : (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          if (∑ i : Fin n, α i) = r ∧ (∀ i ∈ J, 0 < α i) then (1 : Polynomial ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun J _ => by rw [if_neg (fun h => hαsum h.1)]
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hαsum : ∑ i : Fin n, α i = r
  · simp_rw [if_pos hαsum]
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 0 < α i
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∑ i : Fin n, α i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_contra hnz
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hnz⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      omega
    have hSle : S.card ≤ r := by
      calc S.card = ∑ i ∈ S, 1 := by simp
        _ ≤ ∑ i ∈ S, α i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin n, α i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = r := hαsum
    -- `∑_{k=0}^r (-1)^k * C(S.card, k) = ∑_{k=0}^{S.card} (-1)^k * C(S.card, k) = (1 - 1)^S.card = 0`.
    have hcut : (∑ k ∈ Finset.range (r + 1), (-1 : Polynomial ℤ) ^ k * (S.powersetCard k).card) =
        ∑ k ∈ Finset.range (S.card + 1), (-1 : Polynomial ℤ) ^ k * (S.card.choose k : Polynomial ℤ) := by
      symm
      rw [Finset.sum_subset (Finset.range_mono (by omega : S.card + 1 ≤ r + 1))]
      · refine Finset.sum_congr rfl fun k _ => by rw [Finset.card_powersetCard]
      · intro k _ hnot
        have hgt : S.card < k := by rw [Finset.mem_range] at hnot; omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    rw [hcut]
    have hbin : (∑ k ∈ Finset.range (S.card + 1),
        (-1 : Polynomial ℤ) ^ k * (S.card.choose k : Polynomial ℤ)) =
        ((-1 : Polynomial ℤ) + 1) ^ S.card := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hbin, neg_add_cancel, zero_pow (Finset.card_pos.mpr hSne).ne']
  · simp [hαsum]

/-! ### Column-Wise q-Binomial Cancellation (`psiPrime` × `cCoeff`) -/

/-- Reconstruct an antitone `ν : Fin n → ℕ` from its conjugate column lengths `V : Fin M → ℕ`. -/
def partOfCols (n M : ℕ) (V : Fin M → ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun c : Fin M => i.val < V c).card

lemma partOfCols_anti (n M : ℕ) (V : Fin M → ℕ) : Antitone (partOfCols n M V) := by
  intro i j hij
  exact Finset.card_le_card fun c hc => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact lt_of_le_of_lt hij hc

lemma conjPart_partOfCols {n M : ℕ} {V : Fin M → ℕ}
    (hV_anti : Antitone V) (hV_le : ∀ c : Fin M, V c ≤ n) (c : Fin M) :
    conjPart (partOfCols n M V) (c.val + 1) = V c := by
  -- For `i : Fin n`, `c.val + 1 ≤ partOfCols n M V i ↔ i.val < V c`.
  have hiff : ∀ i : Fin n, c.val + 1 ≤ partOfCols n M V i ↔ i.val < V c := by
    intro i
    unfold partOfCols
    constructor
    · intro hge
      by_contra hnot
      have hsub : (Finset.univ.filter fun d : Fin M => i.val < V d) ⊆
          Finset.univ.filter fun d : Fin M => d < c := by
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        by_contra hdge
        have hle := hV_anti (not_lt.mp hdge)
        omega
      have hcard_lt : (Finset.univ.filter fun d : Fin M => d < c).card = c.val := by
        have hbij : (Finset.univ.filter fun d : Fin M => d < c).card = (Finset.range c.val).card := by
          refine Finset.card_bij (fun d _ => d.val) ?_ ?_ ?_
          · intro d hd; exact Finset.mem_range.mpr (Finset.mem_filter.mp hd).2
          · intro d₁ _ d₂ _ h; exact Fin.ext h
          · intro k hk
            have hklt : k < c.val := Finset.mem_range.mp hk
            exact ⟨⟨k, lt_trans hklt c.isLt⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hklt, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hsub
      omega
    · intro hilt
      have hsub : (Finset.univ.filter fun d : Fin M => d ≤ c) ⊆
          Finset.univ.filter fun d : Fin M => i.val < V d := by
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact lt_of_lt_of_le hilt (hV_anti hd)
      have hcard_le : (Finset.univ.filter fun d : Fin M => d ≤ c).card = c.val + 1 := by
        have hbij : (Finset.univ.filter fun d : Fin M => d ≤ c).card = (Finset.range (c.val + 1)).card := by
          refine Finset.card_bij (fun d _ => d.val) ?_ ?_ ?_
          · intro d hd
            have hle : d.val ≤ c.val := (Finset.mem_filter.mp hd).2
            exact Finset.mem_range.mpr (by omega)
          · intro d₁ _ d₂ _ h; exact Fin.ext h
          · intro k hk
            have hkle : k ≤ c.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact ⟨⟨k, lt_of_le_of_lt hkle c.isLt⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hkle, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hsub
      omega
  unfold conjPart
  have heq : (Finset.univ.filter fun i : Fin n => c.val + 1 ≤ partOfCols n M V i) =
      Finset.univ.filter fun i : Fin n => i.val < V c := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
  rw [heq]
  have hbij : (Finset.univ.filter fun i : Fin n => i.val < V c).card = (Finset.range (V c)).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      have hklt : k < V c := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hklt (hV_le c)⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hklt, rfl⟩
  rw [hbij, Finset.card_range]

lemma partOfCols_le_M (n M : ℕ) (V : Fin M → ℕ) (i : Fin n) : partOfCols n M V i ≤ M := by
  unfold partOfCols
  exact le_trans (Finset.card_le_univ _) (by simp)

lemma eq_of_conjPart_eq {n M : ℕ} {ν₁ ν₂ : Fin n → ℕ}
    (h₁ : Antitone ν₁) (h₂ : Antitone ν₂)
    (hM₁ : ∀ i, ν₁ i ≤ M) (hM₂ : ∀ i, ν₂ i ≤ M)
    (hcol : ∀ c : Fin M, conjPart ν₁ (c.val + 1) = conjPart ν₂ (c.val + 1)) :
    ν₁ = ν₂ := by
  funext i
  have hle : ∀ c : ℕ, c ≤ ν₁ i ↔ c ≤ ν₂ i := by
    intro c
    cases c with
    | zero => simp
    | succ c =>
      by_cases hc : c < M
      · rw [antitone_le_iff_lt_conjPart h₁, antitone_le_iff_lt_conjPart h₂, hcol ⟨c, hc⟩]
      · have h1 : ¬ (c + 1 ≤ ν₁ i) := by have := hM₁ i; omega
        have h2 : ¬ (c + 1 ≤ ν₂ i) := by have := hM₂ i; omega
        simp [h1, h2]
  exact le_antisymm ((hle (ν₁ i)).mp le_rfl) ((hle (ν₂ i)).mpr le_rfl)

/-- Key cancellation identity: for antitone `μ ⊂ lam` (`μ ≠ lam`),
`∑_{μ ⊆ ν ⊆ lam, lam/ν vert strip} (-1)^(|lam| - |ν|) ψ'_{lam/ν}(X) c_{ν,μ}(X) = 0`. -/
lemma psiPrime_cCoeff_alt_sum_eq_zero {n M : ℕ} {μ lam : Fin n → ℕ}
    (hμ : Antitone μ) (hlam : Antitone lam)
    (hle : ∀ i : Fin n, μ i ≤ lam i) (hne : μ ≠ lam)
    (hM : ∑ i : Fin n, lam i ≤ M) :
    ∑ k ∈ Finset.range ((∑ i : Fin n, lam i) - (∑ i : Fin n, μ i) + 1),
      (-1 : Polynomial ℤ) ^ k *
        ∑ ν ∈ (natParts n ((∑ i : Fin n, lam i) - k)).filter
            (fun ν => (∀ i : Fin n, μ i ≤ ν i) ∧ IsVertStrip ν lam),
          psiPrime M ν lam * cCoeff M ν μ = 0 := by
  classical
  have hlam_le : ∀ i : Fin n, lam i ≤ M := fun i =>
    le_trans (Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hM
  have hμ_le : ∀ i : Fin n, μ i ≤ M := fun i => le_trans (hle i) (hlam_le i)
  have hsum_le : ∑ i : Fin n, μ i ≤ ∑ i : Fin n, lam i := Finset.sum_le_sum fun i _ => hle i
  let A : ℕ → ℕ := fun c => conjPart lam (c + 1)
  let B : ℕ → ℕ := fun c => conjPart μ (c + 1)
  have hA_le_n : ∀ c, A c ≤ n := fun c => le_trans (Finset.card_le_univ _) (by simp)
  have hBA : ∀ c, B c ≤ A c := fun c => conjPart_mono_part hle (c + 1)
  have hA_anti : Antitone A := fun a b hab => conjPart_anti lam (Nat.add_le_add_right hab 1)
  have hB_anti : Antitone B := fun a b hab => conjPart_anti μ (Nat.add_le_add_right hab 1)
  have hA_M : A M = 0 := conjPart_zero_of_gt lam fun i => by have := hlam_le i; omega
  have hB_M : B M = 0 := conjPart_zero_of_gt μ fun i => by have := hμ_le i; omega
  -- Define independent intervals `I c := Finset.Icc (max (A (c + 1)) (B c)) (A c)` for `c : Fin M`.
  let colBox : Fin M → Finset ℕ := fun c => Finset.Icc (max (A (c.val + 1)) (B c.val)) (A c.val)
  -- Express the double sum over `(k, ν)` as a single sum over `V ∈ Fintype.piFinset colBox`.
  let S_pair : Finset (Σ k : ℕ, Fin n → ℕ) :=
    (Finset.range ((∑ i : Fin n, lam i) - (∑ i : Fin n, μ i) + 1)).sigma fun k =>
      (natParts n ((∑ i : Fin n, lam i) - k)).filter fun ν =>
        (∀ i : Fin n, μ i ≤ ν i) ∧ IsVertStrip ν lam
  have hlhs_sigma :
      (∑ k ∈ Finset.range ((∑ i : Fin n, lam i) - (∑ i : Fin n, μ i) + 1),
        (-1 : Polynomial ℤ) ^ k *
          ∑ ν ∈ (natParts n ((∑ i : Fin n, lam i) - k)).filter
              (fun ν => (∀ i : Fin n, μ i ≤ ν i) ∧ IsVertStrip ν lam),
            psiPrime M ν lam * cCoeff M ν μ) =
      ∑ x ∈ S_pair, (-1 : Polynomial ℤ) ^ x.1 * (psiPrime M x.2 lam * cCoeff M x.2 μ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma]
  rw [hlhs_sigma]
  have hbij_box :
      (∑ x ∈ S_pair, (-1 : Polynomial ℤ) ^ x.1 * (psiPrime M x.2 lam * cCoeff M x.2 μ)) =
      ∑ V ∈ Fintype.piFinset colBox,
        ∏ c : Fin M,
          ((-1 : Polynomial ℤ) ^ (A c.val - V c) *
            Polynomial.X ^ ((V c - B c.val) * (V c - B c.val - 1) / 2) *
            qBinom (A c.val - A (c.val + 1)) (A c.val - V c) *
            qBinom (V c - B (c.val + 1)) (V c - B c.val)) := by
    symm
    refine Finset.sum_bij
      (fun V _ => ⟨(∑ i : Fin n, lam i) - ∑ i : Fin n, partOfCols n M V i, partOfCols n M V⟩)
      ?_ ?_ ?_ ?_
    · intro V hV
      have hVmem : ∀ c : Fin M, max (A (c.val + 1)) (B c.val) ≤ V c ∧ V c ≤ A c.val := fun c =>
        Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hV) c)
      have hV_anti : Antitone V := by
        intro c₁ c₂ hc
        rcases eq_or_lt_of_le hc with rfl | hlt
        · exact le_rfl
        · have hstep : A (c₁.val + 1) ≤ V c₁ := le_trans (le_max_left _ _) (hVmem c₁).1
          have hAstep : A c₂.val ≤ A (c₁.val + 1) := hA_anti (by omega)
          exact le_trans (hVmem c₂).2 (le_trans hAstep hstep)
      have hV_le_n : ∀ c : Fin M, V c ≤ n := fun c => le_trans (hVmem c).2 (hA_le_n c.val)
      let ν := partOfCols n M V
      have hν_anti : Antitone ν := partOfCols_anti n M V
      have hν_le_M : ∀ i : Fin n, ν i ≤ M := partOfCols_le_M n M V
      have hν_col : ∀ c : Fin M, conjPart ν (c.val + 1) = V c := conjPart_partOfCols hV_anti hV_le_n
      have hμ_le_ν : ∀ i : Fin n, μ i ≤ ν i := by
        intro i
        by_cases h0 : μ i = 0
        · omega
        · have hlt : μ i - 1 < M := by have := hμ_le i; omega
          have hi : i.val < B (μ i - 1) := by
            have := (antitone_le_iff_lt_conjPart hμ i (μ i)).mp le_rfl
            simpa [B, show μ i - 1 + 1 = μ i by omega] using this
          have hBV : B (μ i - 1) ≤ V ⟨μ i - 1, hlt⟩ :=
            le_trans (le_max_right _ _) (hVmem ⟨μ i - 1, hlt⟩).1
          have hge := (antitone_le_iff_lt_conjPart hν_anti i (μ i)).mpr (by
            rw [show μ i = (μ i - 1) + 1 by omega, hν_col ⟨μ i - 1, hlt⟩]
            exact lt_of_lt_of_le hi hBV)
          exact hge
      have hvs : IsVertStrip ν lam := by
        rw [isVertStrip_iff_conjPart hν_anti hlam]
        intro c hc
        by_cases hcM : c ≤ M
        · let cm : Fin M := ⟨c - 1, by omega⟩
          have hcm : cm.val + 1 = c := by dsimp [cm]; omega
          rw [← hcm, hν_col cm]
          have h1 : A (cm.val + 1) ≤ V cm := le_trans (le_max_left _ _) (hVmem cm).1
          have h2 : V cm ≤ A cm.val := (hVmem cm).2
          have h1' : conjPart lam (cm.val + 1 + 1) ≤ V cm := h1
          have h2' : V cm ≤ conjPart lam (cm.val + 1) := h2
          exact ⟨h1', h2'⟩
        · have h0_lam : conjPart lam c = 0 := conjPart_zero_of_gt lam fun i => by have := hlam_le i; omega
          have h0_lam1 : conjPart lam (c + 1) = 0 := conjPart_zero_of_gt lam fun i => by have := hlam_le i; omega
          have h0_ν : conjPart ν c = 0 := conjPart_zero_of_gt ν fun i => by have := hν_le_M i; omega
          omega
      have hsum_bounds : ∑ i : Fin n, μ i ≤ ∑ i : Fin n, partOfCols n M V i ∧
          ∑ i : Fin n, partOfCols n M V i ≤ ∑ i : Fin n, lam i :=
        ⟨Finset.sum_le_sum fun i _ => hμ_le_ν i, Finset.sum_le_sum fun i _ => (hvs i).1⟩
      simp only [S_pair, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_natParts]
      refine ⟨by omega, ⟨hν_anti, by omega⟩, hμ_le_ν, hvs⟩
    · intro V₁ hV₁ V₂ hV₂ heq
      have hV₁_mem : ∀ c : Fin M, max (A (c.val + 1)) (B c.val) ≤ V₁ c ∧ V₁ c ≤ A c.val := fun c =>
        Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hV₁) c)
      have hV₂_mem : ∀ c : Fin M, max (A (c.val + 1)) (B c.val) ≤ V₂ c ∧ V₂ c ≤ A c.val := fun c =>
        Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hV₂) c)
      have hanti₁ : Antitone V₁ := fun c₁ c₂ hc => by
        rcases eq_or_lt_of_le hc with rfl | hlt
        · exact le_rfl
        · exact le_trans (hV₁_mem c₂).2 (le_trans (hA_anti (by omega)) (le_trans (le_max_left _ _) (hV₁_mem c₁).1))
      have hanti₂ : Antitone V₂ := fun c₁ c₂ hc => by
        rcases eq_or_lt_of_le hc with rfl | hlt
        · exact le_rfl
        · exact le_trans (hV₂_mem c₂).2 (le_trans (hA_anti (by omega)) (le_trans (le_max_left _ _) (hV₂_mem c₁).1))
      have hν_eq : partOfCols n M V₁ = partOfCols n M V₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      funext c
      rw [← conjPart_partOfCols hanti₁ (fun d => le_trans (hV₁_mem d).2 (hA_le_n d.val)) c,
        ← conjPart_partOfCols hanti₂ (fun d => le_trans (hV₂_mem d).2 (hA_le_n d.val)) c, hν_eq]
    · intro x hx
      simp only [S_pair, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_natParts] at hx
      obtain ⟨hk_lt, ⟨hν_anti, hν_sum⟩, hμ_le_ν, hvs⟩ := hx
      let V : Fin M → ℕ := fun c => conjPart x.2 (c.val + 1)
      have hV_mem : V ∈ Fintype.piFinset colBox := by
        rw [Fintype.mem_piFinset]
        intro c
        rw [Finset.mem_Icc]
        have hvc := (isVertStrip_iff_conjPart hν_anti hlam).mp hvs (c.val + 1) (Nat.succ_pos _)
        have hbc := conjPart_mono_part hμ_le_ν (c.val + 1)
        exact ⟨max_le hvc.1 hbc, hvc.2⟩
      have hV_anti : Antitone V := fun c₁ c₂ hc => conjPart_anti x.2 (Nat.add_le_add_right hc 1)
      have hV_le_n : ∀ c : Fin M, V c ≤ n := fun c => le_trans (Finset.card_le_univ _) (by simp)
      have hν_eq : partOfCols n M V = x.2 := by
        apply eq_of_conjPart_eq (partOfCols_anti n M V) hν_anti (partOfCols_le_M n M V)
          (fun i => le_trans (hvs i).1 (hlam_le i))
        intro c
        exact conjPart_partOfCols hV_anti hV_le_n c
      refine ⟨V, hV_mem, ?_⟩
      apply Sigma.ext
      · dsimp; rw [hν_eq, hν_sum]; omega
      · exact heq_of_eq hν_eq
    · intro V hV
      have hVmem : ∀ c : Fin M, max (A (c.val + 1)) (B c.val) ≤ V c ∧ V c ≤ A c.val := fun c =>
        Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hV) c)
      have hV_anti : Antitone V := fun c₁ c₂ hc => by
        rcases eq_or_lt_of_le hc with rfl | hlt
        · exact le_rfl
        · exact le_trans (hVmem c₂).2 (le_trans (hA_anti (by omega)) (le_trans (le_max_left _ _) (hVmem c₁).1))
      have hV_le_n : ∀ c : Fin M, V c ≤ n := fun c => le_trans (hVmem c).2 (hA_le_n c.val)
      let ν := partOfCols n M V
      have hν_col : ∀ c : Fin M, conjPart ν (c.val + 1) = V c := conjPart_partOfCols hV_anti hV_le_n
      have hν_le_M : ∀ i : Fin n, ν i ≤ M := partOfCols_le_M n M V
      have hsum_diff : (∑ i : Fin n, lam i) - (∑ i : Fin n, ν i) = ∑ c : Fin M, (A c.val - V c) := by
        rw [← sum_conjPart_eq_sum lam M hlam_le, ← sum_conjPart_eq_sum ν M hν_le_M,
          ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        have hadd : (∑ c : Fin M, (A c.val - V c)) + (∑ c : Fin M, conjPart ν (c.val + 1)) =
            ∑ c : Fin M, conjPart lam (c.val + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hν_col c]
          have hvc := (hVmem c).2
          dsimp only [A] at hvc ⊢
          omega
        omega
      have hpsi : psiPrime M ν lam = ∏ c : Fin M, qBinom (A c.val - A (c.val + 1)) (A c.val - V c) := by
        unfold psiPrime
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun c _ => ?_
        rw [hν_col c]
        have hm := conjPart_eq_partMult_add lam (c.val + 1)
        have hpart : partMult lam (c.val + 1) = A c.val - A (c.val + 1) := by
          dsimp [A]; omega
        rw [hpart]
      have hcC : cCoeff M ν μ =
          (∏ c : Fin M, Polynomial.X ^ ((V c - B c.val) * (V c - B c.val - 1) / 2)) *
          (∏ c : Fin M, qBinom (V c - B (c.val + 1)) (V c - B c.val)) := by
        unfold cCoeff
        congr 1
        · rw [Finset.prod_pow_eq_pow_sum, ← Fin.sum_univ_eq_sum_range]
          congr 1
          refine Finset.sum_congr rfl fun c _ => by rw [hν_col c]
        · rw [← Fin.prod_univ_eq_prod_range]
          refine Finset.prod_congr rfl fun c _ => by rw [hν_col c]
      dsimp only
      rw [hsum_diff, hpsi, hcC, ← Finset.prod_pow_eq_pow_sum]
      simp_rw [Finset.prod_mul_distrib]
      ring
  rw [hbij_box, ← Finset.prod_univ_sum colBox fun c v =>
    (-1 : Polynomial ℤ) ^ (A c.val - v) *
      Polynomial.X ^ ((v - B c.val) * (v - B c.val - 1) / 2) *
      qBinom (A c.val - A (c.val + 1)) (A c.val - v) *
      qBinom (v - B (c.val + 1)) (v - B c.val)]
  -- Since `μ ≠ lam`, there is a largest `cStar : Fin M` with `B cStar < A cStar`.
  have hex_lt : (Finset.univ.filter fun c : Fin M => B c.val < A c.val).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    apply eq_of_conjPart_eq hμ hlam hμ_le hlam_le
    intro c
    have hnot : ¬ (B c.val < A c.val) := fun h => by
      have hmem : c ∈ Finset.univ.filter fun c : Fin M => B c.val < A c.val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    have hle_c := hBA c.val
    dsimp [A, B] at hnot hle_c
    omega
  let cStar : Fin M := (Finset.univ.filter fun c : Fin M => B c.val < A c.val).max' hex_lt
  have hcStar_lt : B cStar.val < A cStar.val :=
    (Finset.mem_filter.mp (Finset.max'_mem _ hex_lt)).2
  have hnext_eq : A (cStar.val + 1) = B (cStar.val + 1) := by
    by_cases hlt : cStar.val + 1 < M
    · let cNext : Fin M := ⟨cStar.val + 1, hlt⟩
      have hnot_lt : ¬ (B cNext.val < A cNext.val) := by
        intro h
        have hle := Finset.le_max' (Finset.univ.filter fun c : Fin M => B c.val < A c.val)
          cNext (Finset.mem_filter.mpr ⟨Finset.mem_univ cNext, h⟩)
        have : cNext.val ≤ cStar.val := hle
        dsimp [cNext] at this; omega
      have hle_next := hBA (cStar.val + 1)
      dsimp [cNext] at hnot_lt
      omega
    · have hEqM : cStar.val + 1 = M := by have := cStar.isLt; omega
      rw [hEqM, hA_M, hB_M]
  -- Factor `cStar` vanishes by `qBinom_mul_qBinom` + `qBinom_alt_sum_eq_zero`!
  refine Finset.prod_eq_zero (Finset.mem_univ cStar) ?_
  let d' : ℕ := A cStar.val - B cStar.val
  let m' : ℕ := B cStar.val - B (cStar.val + 1)
  have hd'_pos : 1 ≤ d' := by dsimp [d']; omega
  have hm'_eq : A cStar.val - A (cStar.val + 1) = d' + m' := by
    have h1 : B (cStar.val + 1) ≤ B cStar.val := hB_anti (Nat.le_succ cStar.val)
    rw [hnext_eq]; dsimp [d', m']; omega
  have hmax_eq : max (A (cStar.val + 1)) (B cStar.val) = B cStar.val :=
    max_eq_right (hnext_eq ▸ hB_anti (Nat.le_succ cStar.val))
  have hbox_eq : colBox cStar = Finset.Icc (B cStar.val) (B cStar.val + d') := by
    dsimp [colBox]
    rw [hmax_eq, show A cStar.val = B cStar.val + d' by dsimp [d']; omega]
  rw [hbox_eq]
  calc ∑ v ∈ Finset.Icc (B cStar.val) (B cStar.val + d'),
        ((-1 : Polynomial ℤ) ^ (A cStar.val - v) *
          Polynomial.X ^ ((v - B cStar.val) * (v - B cStar.val - 1) / 2) *
          qBinom (A cStar.val - A (cStar.val + 1)) (A cStar.val - v) *
          qBinom (v - B (cStar.val + 1)) (v - B cStar.val))
      = ∑ k ∈ Finset.range (d' + 1),
          qBinom (d' + m') d' *
          ((-1 : Polynomial ℤ) ^ (d' - k) * Polynomial.X ^ (k * (k - 1) / 2) * qBinom d' k) := by
          symm
          refine Finset.sum_bij (fun k _ => B cStar.val + k) ?_ ?_ ?_ ?_
          · intro k hk
            have hkle : k ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩
          · intro k₁ _ k₂ _ h; omega
          · intro v hv
            obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
            exact ⟨v - B cStar.val, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k hk
            have hkle : k ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have h1 : A cStar.val - (B cStar.val + k) = d' - k := by dsimp [d']; omega
            have h2 : B cStar.val + k - B cStar.val = k := Nat.add_sub_cancel_left _ _
            have h3 : B cStar.val + k - B (cStar.val + 1) = m' + k := by
              have := hB_anti (Nat.le_succ cStar.val); dsimp [m']; omega
            rw [hm'_eq, h1, h2, h3]
            have hq := qBinom_mul_qBinom (m := m') hkle
            calc qBinom (d' + m') d' * ((-1 : Polynomial ℤ) ^ (d' - k) * Polynomial.X ^ (k * (k - 1) / 2) * qBinom d' k)
                = (-1 : Polynomial ℤ) ^ (d' - k) * Polynomial.X ^ (k * (k - 1) / 2) *
                    (qBinom (d' + m') d' * qBinom d' k) := by ring
              _ = (-1 : Polynomial ℤ) ^ (d' - k) * Polynomial.X ^ (k * (k - 1) / 2) *
                    (qBinom (d' + m') (d' - k) * qBinom (m' + k) k) := by rw [← hq]
              _ = (-1 : Polynomial ℤ) ^ (d' - k) * Polynomial.X ^ (k * (k - 1) / 2) *
                    qBinom (d' + m') (d' - k) * qBinom (m' + k) k := by ring
    _ = qBinom (d' + m') d' * ∑ k ∈ Finset.range (d' + 1),
          (-1 : Polynomial ℤ) ^ (d' - k) * Polynomial.X ^ (k * (k - 1) / 2) * qBinom d' k :=
          (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [qBinom_alt_sum_eq_zero hd'_pos, mul_zero]

/-! ### Complete-Homogeneous Pieri Rule `h_r * P_μ(u) = ∑ c_{λ,μ}(u) P_λ(u)` -/

/-- Konvalinka–Lauve complete-homogeneous Pieri rule on `hallP`. -/
lemma compSym_mul_hallP {n : ℕ} {u : Polynomial ℤ}
    (hu : ∀ m : ℕ, (qFact m).comp u ≠ 0) :
    ∀ (r : ℕ) (d M : ℕ) (μ : Fin n → ℕ),
      μ ∈ natParts n d → d + r ≤ M →
      mapToK (compSymPoly n r) * hallP μ u =
        ∑ lam ∈ (natParts n (d + r)).filter (fun lam => ∀ i : Fin n, μ i ≤ lam i),
          toK ((cCoeff M lam μ).comp u) • hallP lam u := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro d M μ hμ hM
    obtain ⟨hμ_anti, hμ_sum⟩ := mem_natParts.mp hμ
    cases r with
    | zero =>
      rw [compSymPoly_zero, map_one, one_mul, add_zero]
      rw [Finset.sum_eq_single μ]
      · have hc1 : cCoeff M μ μ = 1 := by
          unfold cCoeff
          have hpow : (∑ c ∈ Finset.range M,
              (conjPart μ (c + 1) - conjPart μ (c + 1)) *
                (conjPart μ (c + 1) - conjPart μ (c + 1) - 1) / 2) = 0 := by
            refine Finset.sum_eq_zero fun c _ => by simp
          rw [hpow, pow_zero, one_mul]
          refine Finset.prod_eq_one fun c _ => by rw [Nat.sub_self, qBinom_zero_right]
        rw [hc1, Polynomial.one_comp, map_one, one_smul]
      · intro lam hlam hne
        exfalso
        obtain ⟨hlam_mem, hle⟩ := Finset.mem_filter.mp hlam
        have hlam_sum : ∑ i : Fin n, lam i = d := (mem_natParts.mp hlam_mem).2
        apply hne; funext i
        by_contra hi
        have hlt : μ i < lam i := lt_of_le_of_ne (hle i) (Ne.symm hi)
        have := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hμ, fun _ => le_rfl⟩) hnot
    | succ r' =>
      let r := r' + 1
      -- Start from `∑_{k=0}^r (-1)^k e_k h_{r-k} P_μ = 0`.
      have halt0 : (∑ k ∈ Finset.range (r + 1),
          (toK ((-1 : Polynomial ℤ) ^ k)) •
            (mapToK (elemSymPoly n k) * (mapToK (compSymPoly n (r - k)) * hallP μ u))) = 0 := by
        have h := congrArg (fun p : PolyX n => mapToK p * hallP μ u)
          (elem_comp_alt_sum n (r := r) (Nat.succ_pos r'))
        rw [map_zero, zero_mul, map_sum, Finset.sum_mul] at h
        rw [← h]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_mul, mapToK, MvPolynomial.map_C]
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        ring
      -- Split off `k = 0` (`h_r * P_μ`) and expand `k ≥ 1` using IH + `elemSym_mul_hallP`.
      rw [Finset.sum_range_succ'] at halt0
      simp only [pow_zero, map_one, one_smul, elemSymPoly_zero, one_mul, Nat.sub_zero] at halt0
      have htail : (∑ j ∈ Finset.range r,
            (toK ((-1 : Polynomial ℤ) ^ (j + 1))) •
              (mapToK (elemSymPoly n (j + 1)) * (mapToK (compSymPoly n (r - (j + 1))) * hallP μ u))) =
          -(∑ lam ∈ (natParts n (d + r)).filter (fun lam => ∀ i : Fin n, μ i ≤ lam i),
              toK ((cCoeff M lam μ).comp u) • hallP lam u) := by
        -- Expand each `j`-term via IH (`r - (j + 1) < r`) and `elemSym_mul_hallP`.
        have hj_exp : ∀ j ∈ Finset.range r,
            (toK ((-1 : Polynomial ℤ) ^ (j + 1))) •
              (mapToK (elemSymPoly n (j + 1)) * (mapToK (compSymPoly n (r - (j + 1))) * hallP μ u)) =
            ∑ lam ∈ (natParts n (d + r)).filter (fun lam => ∀ i : Fin n, μ i ≤ lam i),
              (toK (((-1 : Polynomial ℤ) ^ (j + 1) *
                ∑ ν ∈ (natParts n (d + r - (j + 1))).filter
                    (fun ν => (∀ i : Fin n, μ i ≤ ν i) ∧ IsVertStrip ν lam),
                  psiPrime M ν lam * cCoeff M ν μ).comp u)) • hallP lam u := by
          intro j hj
          have hjlt : j < r := Finset.mem_range.mp hj
          have hsub_lt : r - (j + 1) < r := by omega
          have hIH := ih (r - (j + 1)) hsub_lt d M μ hμ (by omega)
          rw [hIH, Finset.mul_sum, Finset.smul_sum]
          have hstep : ∀ ν ∈ (natParts n (d + (r - (j + 1)))).filter (fun ν => ∀ i : Fin n, μ i ≤ ν i),
              (toK ((-1 : Polynomial ℤ) ^ (j + 1))) •
                (mapToK (elemSymPoly n (j + 1)) * (toK ((cCoeff M ν μ).comp u) • hallP ν u)) =
              ∑ lam ∈ (natParts n (d + r)).filter (fun lam => ∀ i : Fin n, μ i ≤ lam i),
                if IsVertStrip ν lam then
                  (toK (((-1 : Polynomial ℤ) ^ (j + 1) * (psiPrime M ν lam * cCoeff M ν μ)).comp u)) •
                    hallP lam u
                else 0 := by
            intro ν hν
            obtain ⟨hν_mem, hμ_le_ν⟩ := Finset.mem_filter.mp hν
            rw [mul_smul_comm, elemSym_mul_hallP hu hν_mem (M := M) (by omega),
              Finset.smul_sum, Finset.smul_sum]
            have hdeg_eq : d + (r - (j + 1)) + (j + 1) = d + r := by omega
            rw [hdeg_eq, Finset.sum_filter]
            symm
            rw [← Finset.sum_filter]
            have hset_eq : ((natParts n (d + r)).filter (fun lam => ∀ i : Fin n, μ i ≤ lam i)).filter
                (IsVertStrip ν) = (natParts n (d + r)).filter (IsVertStrip ν) := by
              ext lam
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩
                exact ⟨⟨h1, fun i => le_trans (hμ_le_ν i) (h2 i).1⟩, h2⟩
            rw [hset_eq, Finset.sum_filter]
            refine Finset.sum_congr rfl fun lam _ => ?_
            split_ifs
            · rw [smul_smul, smul_smul, Polynomial.mul_comp, Polynomial.mul_comp,
                Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.one_comp, map_mul, map_mul]
              congr 1; ring
            · simp
          rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
          refine Finset.sum_congr rfl fun lam _ => ?_
          rw [← Finset.sum_filter, show d + (r - (j + 1)) = d + r - (j + 1) by omega]
          have hfilt_eq :
              ((natParts n (d + r - (j + 1))).filter (fun ν => ∀ i : Fin n, μ i ≤ ν i)).filter
                (fun ν => IsVertStrip ν lam) =
              (natParts n (d + r - (j + 1))).filter
                (fun ν => (∀ i : Fin n, μ i ≤ ν i) ∧ IsVertStrip ν lam) := by
            ext ν; simp only [Finset.mem_filter]; tauto
          rw [hfilt_eq, Polynomial.mul_comp, Polynomial.sum_comp, map_mul, map_sum toK,
            Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Polynomial.mul_comp, map_mul]
        rw [Finset.sum_congr rfl hj_exp, Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun lam hlam => ?_
        obtain ⟨hlam_mem, hμ_le_lam⟩ := Finset.mem_filter.mp hlam
        obtain ⟨hlam_anti, hlam_sum⟩ := mem_natParts.mp hlam_mem
        have hne : μ ≠ lam := by
          intro heq; subst heq; omega
        have hcancel := psiPrime_cCoeff_alt_sum_eq_zero (M := M) hμ_anti hlam_anti hμ_le_lam hne (by omega)
        rw [hlam_sum, hμ_sum, show d + r - d = r by omega, Finset.sum_range_succ'] at hcancel
        -- The `k = 0` term of `hcancel` is `cCoeff M lam μ`.
        have hk0 : (-1 : Polynomial ℤ) ^ 0 *
            ∑ ν ∈ (natParts n (d + r - 0)).filter
              (fun ν => (∀ i : Fin n, μ i ≤ ν i) ∧ IsVertStrip ν lam),
              psiPrime M ν lam * cCoeff M ν μ = cCoeff M lam μ := by
          rw [pow_zero, one_mul, Nat.sub_zero, Finset.sum_eq_single lam]
          · have hpsi1 : psiPrime M lam lam = 1 := by
              unfold psiPrime; refine Finset.prod_eq_one fun c _ => by rw [Nat.sub_self, qBinom_zero_right]
            rw [hpsi1, one_mul]
          · intro ν hν hne_ν
            exfalso
            obtain ⟨hν_mem, _, hvs⟩ := Finset.mem_filter.mp hν
            have hν_sum : ∑ i : Fin n, ν i = d + r := (mem_natParts.mp hν_mem).2
            apply hne_ν; funext i
            by_contra hi
            have hlt : ν i < lam i := lt_of_le_of_ne (hvs i).1 hi
            have := Finset.sum_lt_sum (fun j _ => (hvs j).1) ⟨i, Finset.mem_univ i, hlt⟩
            omega
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨hlam_mem, hμ_le_lam, fun i => ⟨le_rfl, Nat.le_succ _⟩⟩) hnot
        rw [hk0] at hcancel
        have hsum_neg : (∑ j ∈ Finset.range r,
            (-1 : Polynomial ℤ) ^ (j + 1) *
              ∑ ν ∈ (natParts n (d + r - (j + 1))).filter
                (fun ν => (∀ i : Fin n, μ i ≤ ν i) ∧ IsVertStrip ν lam),
                psiPrime M ν lam * cCoeff M ν μ) = -(cCoeff M lam μ) :=
          eq_neg_of_add_eq_zero_left hcancel
        rw [← Finset.sum_smul, ← map_sum toK, ← Polynomial.sum_comp, hsum_neg,
          Polynomial.neg_comp, map_neg, neg_smul]
      rw [htail] at halt0
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact halt0)

/-! ### Jandhyala Lemma 3.1: `h_r^⊥ Q'_λ(X) = ∑_{μ ⊆ λ} c_{λ,μ}(X) Q'_μ(X)` -/

/-- Jandhyala Lemma 3.1 on partitions `lam ∈ natParts n d` with `d ≤ n` and `r ≤ d`. -/
lemma hPerp_Qprime_partition {n d r M : ℕ} {lam : Fin n → ℕ}
    (hlam : lam ∈ natParts n d) (hdn : d ≤ n) (hr : r ≤ d) (hM : d ≤ M) :
    hPerp r (Qprime Polynomial.X (List.ofFn fun i : Fin n => (lam i : ℤ))) =
      ∑ μ ∈ (natParts n (d - r)).filter (fun μ => ∀ i : Fin n, μ i ≤ lam i),
        MvPolynomial.C (cCoeff M lam μ) *
          Qprime Polynomial.X (List.ofFn fun i : Fin n => (μ i : ℤ)) := by
  classical
  let qLam := Qprime Polynomial.X (List.ofFn fun i : Fin n => (lam i : ℤ))
  let rhs := ∑ μ ∈ (natParts n (d - r)).filter (fun μ => ∀ i : Fin n, μ i ≤ lam i),
    MvPolynomial.C (cCoeff M lam μ) *
      Qprime Polynomial.X (List.ofFn fun i : Fin n => (μ i : ℤ))
  have hsum_lam_list : (List.ofFn fun i : Fin n => (lam i : ℤ)).sum = (d : ℤ) := by
    rw [list_sum_eq_fin_sum, ← (mem_natParts.mp hlam).2, Nat.cast_sum]
    let e : Fin n ≃ Fin (List.ofFn fun i : Fin n => (lam i : ℤ)).length := finCongr (by simp)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => by simp [e]
  have hpos_lam : posSum (List.ofFn fun i : Fin n => (lam i : ℤ)) = d := by
    rw [posSum_eq_fin_sum, ← (mem_natParts.mp hlam).2]
    let e : Fin n ≃ Fin (List.ofFn fun i : Fin n => (lam i : ℤ)).length := finCongr (by simp)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => by simp [e]
  -- Both `hPerp r qLam` and `rhs` are weighted-homogeneous of weight `d - r ≤ n`.
  have hhom_lhs : IsWeightedHomog (d - r) (hPerp r qLam) := by
    rw [show hPerp r qLam = ∑ s : Fin (List.ofFn fun i : Fin n => (lam i : ℤ)).length → Fin (d + 1),
        if (∑ j, (s j).val) = r then
          Qprime Polynomial.X (listSub (List.ofFn fun i : Fin n => (lam i : ℤ)) fun j => (s j).val)
        else 0 from hPerp_Qprime Polynomial.X _ (by omega) r]
    refine isWeightedHomog_sum (d - r) _ _ fun s _ => ?_
    split_ifs with hs
    · have hsub_sum : (listSub (List.ofFn fun i : Fin n => (lam i : ℤ)) fun j => (s j).val).sum =
          ((d - r : ℕ) : ℤ) := by
        rw [listSub_sum, hsum_lam_list, ← Nat.cast_sum, hs, Nat.cast_sub hr]
      have h := Qprime_isWeightedHomog Polynomial.X
        (a := listSub (List.ofFn fun i : Fin n => (lam i : ℤ)) fun j => (s j).val)
        (by rw [hsub_sum]; exact Int.natCast_nonneg _)
      simpa [hsub_sum] using h
    · exact isWeightedHomog_zero _
  have hhom_rhs : IsWeightedHomog (d - r) rhs := by
    refine isWeightedHomog_sum (d - r) _ _ fun μ hμ => ?_
    have hμ_sum : (List.ofFn fun i : Fin n => (μ i : ℤ)).sum = ((d - r : ℕ) : ℤ) := by
      rw [list_sum_eq_fin_sum, ← (mem_natParts.mp (Finset.mem_filter.mp hμ).1).2, Nat.cast_sum]
      let e : Fin n ≃ Fin (List.ofFn fun i : Fin n => (μ i : ℤ)).length := finCongr (by simp)
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => by simp [e]
    have h1 := isWeightedHomog_C (cCoeff M lam μ)
    have h2 := Qprime_isWeightedHomog Polynomial.X (a := List.ofFn fun i : Fin n => (μ i : ℤ)) (by omega)
    have h12 := isWeightedHomog_mul h1 h2
    simpa [hμ_sum] using h12
  have hhom_diff : IsWeightedHomog (d - r) (hPerp r qLam - rhs) := by
    rw [sub_eq_add_neg]
    refine isWeightedHomog_add hhom_lhs fun e he => ?_
    rw [MvPolynomial.support_neg] at he
    exact hhom_rhs e he
  -- Apply nondegeneracy `eq_zero_of_pair_hallP_eq_zero` to `hPerp r qLam - rhs`.
  apply sub_eq_zero.mp
  apply eq_zero_of_pair_hallP_eq_zero (n := n) (w := d - r) (u := Polynomial.X)
    qFact_comp_X_ne_zero hhom_diff (by omega)
  intro ν hν
  have hpair_sub : pair n (hallP ν Polynomial.X) (hPerp r qLam - rhs) =
      pair n (hallP ν Polynomial.X) (hPerp r qLam) - pair n (hallP ν Polynomial.X) rhs := by
    rw [sub_eq_add_neg, pair_add_right]
    have hneg : pair n (hallP ν Polynomial.X) (-rhs) = -pair n (hallP ν Polynomial.X) rhs := by
      have h0 : pair n (hallP ν Polynomial.X) (rhs + -rhs) = 0 := by rw [add_neg_cancel, pair_zero_right]
      rw [pair_add_right] at h0
      exact eq_neg_of_add_eq_zero_right h0
    rw [hneg, sub_eq_add_neg]
  rw [hpair_sub]
  -- Evaluate `pair n (hallP ν X) (hPerp r qLam)` via adjointness + `compSym_mul_hallP`!
  have hqLam_len : ∀ e ∈ qLam.support, e 0 = 0 ∧ (e.sum fun _ c => c) ≤ n := by
    intro e he
    have hw := Qprime_support_weight Polynomial.X _ _ rfl e he
    refine ⟨hw.1, ?_⟩
    have hle_w : (e.sum fun _ c => c) ≤ hWeight e := by
      unfold hWeight Finsupp.sum
      refine Finset.sum_le_sum fun k hk => ?_
      have hk0 : k ≠ 0 := fun h => Finsupp.mem_support_iff.mp hk (h ▸ hw.1)
      have h1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      calc e k = 1 * e k := (one_mul _).symm
        _ ≤ k * e k := Nat.mul_le_mul_right (e k) h1
    omega
  rw [← pair_compSym_mul_eq_hPerp (hallP_rename ν Polynomial.X) hqLam_len,
    compSym_mul_hallP qFact_comp_X_ne_zero r (d - r) M ν hν (by omega),
    show d - r + r = d by omega, pair_sum_left]
  have hlhs_val : (∑ ξ ∈ (natParts n d).filter (fun ξ => ∀ i : Fin n, ν i ≤ ξ i),
      pair n (toK ((cCoeff M ξ ν).comp Polynomial.X) • hallP ξ Polynomial.X) qLam) =
      if ∀ i : Fin n, ν i ≤ lam i then toK (cCoeff M lam ν) else 0 := by
    have hterm : ∀ ξ ∈ (natParts n d).filter (fun ξ => ∀ i : Fin n, ν i ≤ ξ i),
        pair n (toK ((cCoeff M ξ ν).comp Polynomial.X) • hallP ξ Polynomial.X) qLam =
        if ξ = lam then toK (cCoeff M ξ ν) else 0 := by
      intro ξ hξ
      rw [pair_smul_left, pair_hallP_Qprime qFact_comp_X_ne_zero (Finset.mem_filter.mp hξ).1 hlam,
        Polynomial.comp_X]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hle : ∀ i : Fin n, ν i ≤ lam i
    · rw [if_pos hle, Finset.sum_eq_single lam]
      · rw [if_pos rfl]
      · intro ξ _ hne; rw [if_neg hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hlam, hle⟩) hnot
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun ξ hξ => ?_
      rw [if_neg]; intro heq; exact hle (heq ▸ (Finset.mem_filter.mp hξ).2)
  have hrhs_val : pair n (hallP ν Polynomial.X) rhs =
      if ∀ i : Fin n, ν i ≤ lam i then toK (cCoeff M lam ν) else 0 := by
    dsimp only [rhs]
    rw [pair_sum_right]
    have hterm : ∀ μ ∈ (natParts n (d - r)).filter (fun μ => ∀ i : Fin n, μ i ≤ lam i),
        pair n (hallP ν Polynomial.X)
          (MvPolynomial.C (cCoeff M lam μ) * Qprime Polynomial.X (List.ofFn fun i : Fin n => (μ i : ℤ))) =
        if ν = μ then toK (cCoeff M lam μ) else 0 := by
      intro μ hμ
      rw [pair_C_mul_right, pair_hallP_Qprime qFact_comp_X_ne_zero hν (Finset.mem_filter.mp hμ).1]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hle : ∀ i : Fin n, ν i ≤ lam i
    · rw [if_pos hle, Finset.sum_eq_single ν]
      · rw [if_pos rfl]
      · intro μ _ hne; rw [if_neg (Ne.symm hne)]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hν, hle⟩) hnot
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun μ hμ => ?_
      rw [if_neg]; intro heq; exact hle (heq ▸ (Finset.mem_filter.mp hμ).2)
  rw [hlhs_val, hrhs_val, sub_self]

/-! ### Padding Equivalence & Jandhyala Theorem 1.2(a) Positivity -/

/-- Appending `k` trailing zeros does not change `Qprime u a`. -/
lemma Qprime_append_replicate_zero (u : Polynomial ℤ) (a : List ℤ) :
    ∀ k : ℕ, Qprime u (a ++ List.replicate k 0) = Qprime u a
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ', ← List.append_assoc, Qprime_append_zero',
      Qprime_append_replicate_zero u a k]

/-- Pad or truncate a partition `lam ∈ natParts n₁ w` to length `n₂ ≥ w`. -/
def resizePart (n₁ n₂ : ℕ) (lam : Fin n₁ → ℕ) (i : Fin n₂) : ℕ :=
  if h : i.val < n₁ then lam ⟨i.val, h⟩ else 0

lemma resizePart_mem_natParts {n₁ n₂ w : ℕ} {lam : Fin n₁ → ℕ}
    (hlam : lam ∈ natParts n₁ w) (hw : w ≤ n₂) :
    resizePart n₁ n₂ lam ∈ natParts n₂ w := by
  obtain ⟨hanti, hsum⟩ := mem_natParts.mp hlam
  -- Every index `i ≥ w` has `lam i = 0`.
  have hzero_ge : ∀ i : Fin n₁, w ≤ i.val → lam i = 0 := by
    intro i hi
    by_contra hnz
    have hpos : 1 ≤ lam i := Nat.pos_of_ne_zero hnz
    have hcard : (Finset.univ.filter fun j : Fin n₁ => j ≤ i).card = i.val + 1 := by
      have hbij : (Finset.univ.filter fun j : Fin n₁ => j ≤ i).card = (Finset.range (i.val + 1)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; have hle : j.val ≤ i.val := (Finset.mem_filter.mp hj).2; exact Finset.mem_range.mpr (by omega)
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          have hkle : k ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact ⟨⟨k, lt_of_le_of_lt hkle i.isLt⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hkle, rfl⟩
      rw [hbij, Finset.card_range]
    have hge : i.val + 1 ≤ ∑ j : Fin n₁, lam j := by
      calc i.val + 1 = ∑ _j ∈ Finset.univ.filter (fun j : Fin n₁ => j ≤ i), 1 := by simp [hcard]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n₁ => j ≤ i), lam j :=
            Finset.sum_le_sum fun j hj => le_trans hpos (hanti (Finset.mem_filter.mp hj).2)
        _ ≤ ∑ j : Fin n₁, lam j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  rw [mem_natParts]
  refine ⟨?_, ?_⟩
  · intro i j hij
    unfold resizePart
    split_ifs with h1 h2 h2
    · exact hanti hij
    · exfalso; have : i.val ≤ j.val := hij; omega
    · exact Nat.zero_le _
    · exact le_rfl
  · by_cases hle : n₁ ≤ n₂
    · rw [← hsum]
      let S : Finset (Fin n₂) := Finset.univ.filter fun i : Fin n₂ => i.val < n₁
      have hsub : (∑ i ∈ S, resizePart n₁ n₂ lam i) = ∑ i : Fin n₂, resizePart n₁ n₂ lam i := by
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hnot => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        simp [resizePart, hnot]
      rw [← hsub]
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n₁ → ℕ) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro i hi
        simp [resizePart, (Finset.mem_filter.mp hi).2]
    · have hgt : n₂ < n₁ := not_le.mp hle
      rw [← hsum]
      let S : Finset (Fin n₁) := Finset.univ.filter fun i : Fin n₁ => i.val < n₂
      have hsub : (∑ i ∈ S, lam i) = ∑ i : Fin n₁, lam i := by
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hnot => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact hzero_ge i (le_trans hw hnot)
      rw [← hsub]
      symm
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n₂ → ℕ) h)
      · intro j _
        exact ⟨⟨j.val, lt_trans j.isLt hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro i hi
        simp [resizePart, i.isLt]

lemma Qprime_resizePart {n₁ n₂ w : ℕ} (u : Polynomial ℤ) {lam : Fin n₁ → ℕ}
    (hlam : lam ∈ natParts n₁ w) (hw : w ≤ n₂) :
    Qprime u (List.ofFn fun i : Fin n₂ => (resizePart n₁ n₂ lam i : ℤ)) =
      Qprime u (List.ofFn fun i : Fin n₁ => (lam i : ℤ)) := by
  obtain ⟨hanti, hsum⟩ := mem_natParts.mp hlam
  have hzero_ge : ∀ i : Fin n₁, w ≤ i.val → lam i = 0 := by
    intro i hi
    by_contra hnz
    have hpos : 1 ≤ lam i := Nat.pos_of_ne_zero hnz
    have hcard : (Finset.univ.filter fun j : Fin n₁ => j ≤ i).card = i.val + 1 := by
      have hbij : (Finset.univ.filter fun j : Fin n₁ => j ≤ i).card = (Finset.range (i.val + 1)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; have hle : j.val ≤ i.val := (Finset.mem_filter.mp hj).2; exact Finset.mem_range.mpr (by omega)
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          have hkle : k ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact ⟨⟨k, lt_of_le_of_lt hkle i.isLt⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hkle, rfl⟩
      rw [hbij, Finset.card_range]
    have hge : i.val + 1 ≤ ∑ j : Fin n₁, lam j := by
      calc i.val + 1 = ∑ _j ∈ Finset.univ.filter (fun j : Fin n₁ => j ≤ i), 1 := by simp [hcard]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n₁ => j ≤ i), lam j :=
            Finset.sum_le_sum fun j hj => le_trans hpos (hanti (Finset.mem_filter.mp hj).2)
        _ ≤ ∑ j : Fin n₁, lam j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  by_cases hle : n₁ ≤ n₂
  · have hlist : (List.ofFn fun i : Fin n₂ => (resizePart n₁ n₂ lam i : ℤ)) =
        (List.ofFn fun i : Fin n₁ => (lam i : ℤ)) ++ List.replicate (n₂ - n₁) 0 := by
      apply List.ext_get (by simp; omega)
      intro i h1 h2
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      by_cases hi : i < n₁
      · have hi' : i < (List.ofFn fun i : Fin n₁ => (lam i : ℤ)).length := by simp [hi]
        rw [List.getElem_append_left hi', List.getElem_ofFn]
        simp [resizePart, hi]
      · have hge : (List.ofFn fun i : Fin n₁ => (lam i : ℤ)).length ≤ i := by simp; omega
        rw [List.getElem_append_right hge, List.getElem_replicate]
        simp [resizePart, hi]
    rw [hlist, Qprime_append_replicate_zero]
  · have hgt : n₂ < n₁ := not_le.mp hle
    have hlist : (List.ofFn fun i : Fin n₁ => (lam i : ℤ)) =
        (List.ofFn fun i : Fin n₂ => (resizePart n₁ n₂ lam i : ℤ)) ++ List.replicate (n₁ - n₂) 0 := by
      apply List.ext_get (by simp; omega)
      intro i h1 h2
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      by_cases hi : i < n₂
      · have hi' : i < (List.ofFn fun i : Fin n₂ => (resizePart n₁ n₂ lam i : ℤ)).length := by simp [hi]
        rw [List.getElem_append_left hi', List.getElem_ofFn]
        have hi1 : i < n₁ := lt_trans hi hgt
        simp [resizePart, hi1]
      · have hge : (List.ofFn fun i : Fin n₂ => (resizePart n₁ n₂ lam i : ℤ)).length ≤ i := by simp; omega
        rw [List.getElem_append_right hge, List.getElem_replicate]
        have hi1 : i < n₁ := by simpa using h1
        have h0 := hzero_ge ⟨i, hi1⟩ (by dsimp; omega)
        simp [h0]
    rw [hlist, Qprime_append_replicate_zero]

/-- Predicate: `f ∈ Λ[t]` lies in the `ℤ_{≥0}[X]`-cone generated by `{Q'_λ(X) : λ ∈ natParts n w}`. -/
def InNonnegQSpan (n w : ℕ) (f : LambdaT) : Prop :=
  ∃ c : (Fin n → ℕ) → Polynomial ℤ,
    (∀ lam ∈ natParts n w, NonnegPoly (c lam)) ∧
    f = ∑ lam ∈ natParts n w,
      MvPolynomial.C (c lam) * Qprime Polynomial.X (List.ofFn fun i : Fin n => (lam i : ℤ))

lemma inNonnegQSpan_zero (n w : ℕ) : InNonnegQSpan n w 0 :=
  ⟨fun _ => 0, fun _ _ => nonnegPoly_zero, by simp⟩

lemma inNonnegQSpan_add {n w : ℕ} {f g : LambdaT}
    (hf : InNonnegQSpan n w f) (hg : InNonnegQSpan n w g) :
    InNonnegQSpan n w (f + g) := by
  obtain ⟨c₁, hc₁, rfl⟩ := hf
  obtain ⟨c₂, hc₂, rfl⟩ := hg
  refine ⟨fun lam => c₁ lam + c₂ lam, fun lam hlam => nonnegPoly_add (hc₁ lam hlam) (hc₂ lam hlam), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun lam _ => by rw [map_add, add_mul]

lemma inNonnegQSpan_C_mul {n w : ℕ} {p : Polynomial ℤ} (hp : NonnegPoly p)
    {f : LambdaT} (hf : InNonnegQSpan n w f) :
    InNonnegQSpan n w (MvPolynomial.C p * f) := by
  obtain ⟨c, hc, rfl⟩ := hf
  refine ⟨fun lam => p * c lam, fun lam hlam => nonnegPoly_mul hp (hc lam hlam), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ => by rw [map_mul, mul_assoc]

lemma inNonnegQSpan_sum {ι : Type*} (n w : ℕ) (S : Finset ι) (f : ι → LambdaT)
    (hf : ∀ i ∈ S, InNonnegQSpan n w (f i)) :
    InNonnegQSpan n w (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using inNonnegQSpan_zero n w
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact inNonnegQSpan_add (hf a (Finset.mem_insert_self a S))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma inNonnegQSpan_resize {n₁ n₂ w : ℕ} (hw : w ≤ n₂) {f : LambdaT}
    (hf : InNonnegQSpan n₁ w f) : InNonnegQSpan n₂ w f := by
  classical
  obtain ⟨c, hc, rfl⟩ := hf
  refine inNonnegQSpan_sum n₂ w (natParts n₁ w) _ fun lam hlam => ?_
  have hmem := resizePart_mem_natParts hlam hw
  rw [← Qprime_resizePart Polynomial.X hlam hw]
  refine ⟨fun μ => if μ = resizePart n₁ n₂ lam then c lam else 0, ?_, ?_⟩
  · intro μ _
    dsimp only
    split_ifs
    · exact hc lam hlam
    · exact nonnegPoly_zero
  · rw [Finset.sum_eq_single (resizePart n₁ n₂ lam)]
    · dsimp only; rw [if_pos rfl]
    · intro μ _ hne; dsimp only; rw [if_neg hne, map_zero, zero_mul]
    · intro hnot; exact absurd hmem hnot

/-- `C_op m` maps every partition basis element `Q'_η(X)` into `InNonnegQSpan` (via Lemmas 3.1 & 3.2). -/
lemma C_op_Qprime_inNonnegQSpan {n w : ℕ} {η : Fin n → ℕ}
    (hη : η ∈ natParts n w) (m : ℤ) (hwm : 0 ≤ (w : ℤ) + m) :
    InNonnegQSpan ((w : ℤ) + m).toNat ((w : ℤ) + m).toNat
      (C_op m (Qprime Polynomial.X (List.ofFn fun i : Fin n => (η i : ℤ)))) := by
  obtain ⟨hη_anti, hη_sum⟩ := mem_natParts.mp hη
  let w' : ℕ := ((w : ℤ) + m).toNat
  let N : ℕ := w + w'
  have hpos_η : posSum (List.ofFn fun i : Fin n => (η i : ℤ)) = w := by
    rw [posSum_eq_fin_sum, ← hη_sum]
    let e : Fin n ≃ Fin (List.ofFn fun i : Fin n => (η i : ℤ)).length := finCongr (by simp)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => by simp [e]
  have hN_ge : m + (posSum (List.ofFn fun i : Fin n => (η i : ℤ)) : ℤ) ≤ (N : ℤ) := by
    rw [hpos_η]; dsimp [N, w']; omega
  -- Apply Lemma 3.2: `C_op m (Q'_η(X)) = h^⊥_{N - m}(Q'_{N :: η}(X))`.
  rw [← hPerp_Qprime_cons_eq_C_op (List.ofFn fun i : Fin n => (η i : ℤ)) m (N : ℤ) hN_ge]
  -- Build partition `p : Fin (n + 1) → ℕ` equal to `N :: η`.
  let p : Fin (n + 1) → ℕ := Fin.cases N η
  have hp_mem : p ∈ natParts (n + 1) (N + w) := by
    rw [mem_natParts]
    refine ⟨?_, ?_⟩
    · intro i j hij
      refine Fin.cases ?_ ?_ i hij
      · intro hij
        refine Fin.cases ?_ ?_ j hij
        · intro _; exact le_rfl
        · intro j' _
          simp only [p, Fin.cases_zero, Fin.cases_succ]
          have hle : η j' ≤ w := by
            rw [← hη_sum]
            exact Finset.single_le_sum (f := η) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
          dsimp [N]; omega
      · intro i' hij
        refine Fin.cases ?_ ?_ j hij
        · intro hij; exfalso; exact not_lt_of_ge hij (Fin.succ_pos i')
        · intro j' hij
          simp only [p, Fin.cases_succ]
          exact hη_anti (Fin.succ_le_succ_iff.mp hij)
    · rw [Fin.sum_univ_succ]; simp [p, hη_sum]
  have hp_list : (N : ℤ) :: (List.ofFn fun i : Fin n => (η i : ℤ)) =
      List.ofFn fun i : Fin (n + 1) => (p i : ℤ) := by
    rw [List.ofFn_succ]; rfl
  rw [hp_list]
  -- Resize `p` to length `n₂ := N + w` so Lemma 3.1 applies directly (`N + w ≤ n₂`).
  let n₂ : ℕ := N + w
  let p₂ : Fin n₂ → ℕ := resizePart (n + 1) n₂ p
  have hp₂_mem : p₂ ∈ natParts n₂ (N + w) := resizePart_mem_natParts hp_mem le_rfl
  rw [← Qprime_resizePart Polynomial.X hp_mem (n₂ := n₂) le_rfl]
  have hR_le : ((N : ℤ) - m).toNat ≤ N + w := by dsimp [N, w']; omega
  have hsub_eq : N + w - ((N : ℤ) - m).toNat = w' := by dsimp [N, w']; omega
  -- Apply Lemma 3.1 (`hPerp_Qprime_partition`)!
  rw [hPerp_Qprime_partition (M := N + w) hp₂_mem le_rfl hR_le le_rfl, hsub_eq]
  -- Move from `natParts n₂ w'` to `natParts w' w'` via `inNonnegQSpan_resize`.
  apply inNonnegQSpan_resize (n₁ := n₂) le_rfl
  refine ⟨fun μ => if ∀ i : Fin n₂, μ i ≤ p₂ i then cCoeff (N + w) p₂ μ else 0, ?_, ?_⟩
  · intro μ _
    dsimp only
    split_ifs
    · exact nonnegPoly_cCoeff _ _ _
    · exact nonnegPoly_zero
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases h : ∀ i : Fin n₂, μ i ≤ p₂ i
    · simp only [if_pos h]
    · simp only [if_neg h, map_zero, zero_mul]

/-- Jandhyala Theorem 1.2(a): for every integer list `a : List ℤ` with `0 ≤ a.sum`,
`Q'_a(X + 1)` lies in the `ℤ_{≥0}[X]`-cone generated by `{Q'_λ(X) : λ ⊢ a.sum}`. -/
lemma Qprime_shift_inNonnegQSpan :
    ∀ (l : ℕ) (a : List ℤ), a.length = l → 0 ≤ a.sum →
      InNonnegQSpan a.sum.toNat a.sum.toNat (Qprime (Polynomial.X + 1) a)
  | 0, [], _, _ => by
    rw [Qprime_nil]
    have hpart0 : (fun i : Fin 0 => Fin.elim0 i) ∈ natParts 0 0 := by
      rw [mem_natParts]; exact ⟨fun i => Fin.elim0 i, by simp⟩
    simp only [List.sum_nil, Int.toNat_zero]
    refine ⟨fun _ => 1, fun _ _ => nonnegPoly_one, ?_⟩
    rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
    · simp [Qprime_nil]
    · intro lam _ hne; exfalso; apply hne; funext i; exact Fin.elim0 i
    · intro hnot; exact absurd hpart0 hnot
  | 0, _ :: _, hlen, _ => by simp at hlen
  | l + 1, [], hlen, _ => by simp at hlen
  | l + 1, m :: β, hlen, hnn => by
    rw [Qprime_shift_cons m β]
    let w := (m :: β).sum.toNat
    refine inNonnegQSpan_sum w w Finset.univ _ fun i _ => ?_
    apply inNonnegQSpan_C_mul (nonnegPoly_prod _ _ fun j _ => nonnegPoly_gCoeff (i j).val)
    let β' := listSub β fun j => (i j).val
    by_cases hneg : β'.sum < 0
    · rw [Qprime_eq_zero_of_sum_neg' (Polynomial.X + 1) hneg, C_op_zero]
      exact inNonnegQSpan_zero w w
    · have hβ'_nn : 0 ≤ β'.sum := not_lt.mp hneg
      have hlen' : β'.length = l := by simp [β', listSub]; simpa using hlen
      have hIH := Qprime_shift_inNonnegQSpan l β' hlen' hβ'_nn
      obtain ⟨c, hc, hβ'_eq⟩ := hIH
      rw [hβ'_eq, C_op_sum _ _ _ fun η _ =>
        noZeroVar_mul (noZeroVar_C _) (Qprime_noZeroVar _ _)]
      refine inNonnegQSpan_sum w w (natParts β'.sum.toNat β'.sum.toNat) _ fun η hη => ?_
      rw [C_op_C_mul _ _ (Qprime_noZeroVar _ _)]
      apply inNonnegQSpan_C_mul (hc η hη)
      have hw_eq : (β'.sum.toNat : ℤ) + (m + ∑ j : Fin β.length, ((i j).val : ℤ)) = (m :: β).sum := by
        rw [Int.toNat_of_nonneg hβ'_nn]
        dsimp only [β']
        rw [listSub_sum, List.sum_cons]
        ring
      have hres := C_op_Qprime_inNonnegQSpan hη (m + ∑ j : Fin β.length, ((i j).val : ℤ)) (by omega)
      have htoNat : ((β'.sum.toNat : ℤ) + (m + ∑ j : Fin β.length, ((i j).val : ℤ))).toNat = w := by
        rw [hw_eq]
      rwa [htoNat] at hres


-- === Main ===

/-!
# Final Assembly for arXiv:2610.41155 (Conjecture 1.2)

1. Dualizes Jandhyala Theorem 1.2(a) (`Qprime_shift_inNonnegQSpan`) via
   Hall–Littlewood duality (`pair_hallP_Qprime`, `hallP_span_sym`) to expand
   `hallP lam X` in `{hallP μ (X + 1)}` with `ℤ_{≥0}[X]` coefficients.
2. Evaluates `PolyXK (d + 1)` into `FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)`
   and identifies `evalPolyXK (hallP part u)` with `hallLittlewoodP part uF`.
-/



/-! ### Step 1: Nonnegative Polynomial Expansion of `hallP lam X` in `hallP μ (X + 1)` -/

/-- Transition of polynomial Hall–Littlewood functions from parameter `X` to `X + 1`
has coefficients in `ℤ_{≥0}[X]`. -/
lemma hallP_shift_nonneg {n d : ℕ} (hdn : d ≤ n) {lam : Fin n → ℕ}
    (hlam : lam ∈ natParts n d) :
    ∃ b : (Fin n → ℕ) → Polynomial ℤ,
      (∀ μ ∈ natParts n d, NonnegPoly (b μ)) ∧
      hallP lam Polynomial.X =
        ∑ μ ∈ natParts n d, toK (b μ) • hallP μ (Polynomial.X + 1) := by
  classical
  have hQ : ∀ μ : Fin n → ℕ, μ ∈ natParts n d →
      InNonnegQSpan n d (Qprime (Polynomial.X + 1) (List.ofFn fun i : Fin n => (μ i : ℤ))) := by
    intro μ hμ
    have hμ_sum : ∑ i : Fin n, μ i = d := (mem_natParts.mp hμ).2
    let aμ : List ℤ := List.ofFn fun i : Fin n => (μ i : ℤ)
    have haμ_sum : aμ.sum = (d : ℤ) := by
      dsimp only [aμ]
      rw [List.sum_ofFn, ← Nat.cast_sum, hμ_sum]
    have hspan := Qprime_shift_inNonnegQSpan aμ.length aμ rfl (by omega)
    have htoNat : aμ.sum.toNat = d := by rw [haμ_sum]; simp
    rw [htoNat] at hspan
    exact inNonnegQSpan_resize hdn hspan
  let c : (Fin n → ℕ) → (Fin n → ℕ) → Polynomial ℤ := fun μ =>
    if hμ : μ ∈ natParts n d then Classical.choose (hQ μ hμ) else 0
  let b : (Fin n → ℕ) → Polynomial ℤ := fun μ => c μ lam
  refine ⟨b, ?_, ?_⟩
  · intro μ hμ
    have hspec := Classical.choose_spec (hQ μ hμ)
    dsimp only [b, c]
    rw [dif_pos hμ]
    exact hspec.1 lam hlam
  · have hlam_sum : ∑ i : Fin n, lam i = d := (mem_natParts.mp hlam).2
    have hspan := hallP_span_sym (n := n) (d := d) (u := Polynomial.X + 1)
      qFact_comp_X_add_one_ne_zero (hallP_rename lam Polynomial.X)
      (by rw [← hlam_sum]; exact hallP_isHomogeneous lam Polynomial.X)
    rw [hspan]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    congr 1
    have hspec := Classical.choose_spec (hQ μ hμ)
    have hQeq : Qprime (Polynomial.X + 1) (List.ofFn fun i : Fin n => (μ i : ℤ)) =
        ∑ ξ ∈ natParts n d,
          MvPolynomial.C (c μ ξ) * Qprime Polynomial.X (List.ofFn fun i : Fin n => (ξ i : ℤ)) := by
      dsimp only [c]; rw [dif_pos hμ]; exact hspec.2
    rw [hQeq, pair_sum_right]
    have hterm : ∀ ξ ∈ natParts n d,
        pair n (hallP lam Polynomial.X)
          (MvPolynomial.C (c μ ξ) * Qprime Polynomial.X (List.ofFn fun i : Fin n => (ξ i : ℤ))) =
        if lam = ξ then toK (c μ ξ) else 0 := by
      intro ξ hξ
      rw [pair_C_mul_right, pair_hallP_Qprime qFact_comp_X_ne_zero hlam hξ]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single lam]
    · rw [if_pos rfl]
    · intro ξ _ hne; rw [if_neg (Ne.symm hne)]
    · intro hnot; exact absurd hlam hnot

/-! ### Step 2: Evaluation Homomorphism `PolyXK n →+* FractionRing (MvPolynomial (Option (Fin n)) ℚ)` -/

/-- Field of rational functions in `t` (`none`) and `x_0, ..., x_{n-1}` (`some i`). -/
abbrev TargetFunctions (n : ℕ) := FractionRing (MvPolynomial (Option (Fin n)) ℚ)

/-- Coordinate function in `TargetFunctions n`. -/
noncomputable def targetVar {n : ℕ} (i : Option (Fin n)) : TargetFunctions n :=
  algebraMap (MvPolynomial (Option (Fin n)) ℚ) (TargetFunctions n) (MvPolynomial.X i)

/-- Embedding `ℤ[X] →+* MvPolynomial (Option (Fin n)) ℚ` sending `X ↦ X none`. -/
noncomputable def evalCoeffPoly (n : ℕ) : Polynomial ℤ →+* MvPolynomial (Option (Fin n)) ℚ :=
  Polynomial.eval₂RingHom (MvPolynomial.C.comp (Int.castRingHom ℚ)) (MvPolynomial.X none)

lemma evalCoeffPoly_monomial (n k : ℕ) (a : ℤ) :
    evalCoeffPoly n (Polynomial.monomial k a) =
      MvPolynomial.monomial (Finsupp.single (none : Option (Fin n)) k) (a : ℚ) := by
  unfold evalCoeffPoly
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply,
    Int.coe_castRingHom, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]

lemma evalCoeffPoly_coeff_single (n : ℕ) (p : Polynomial ℤ) (k : ℕ) :
    (evalCoeffPoly n p).coeff (Finsupp.single (none : Option (Fin n)) k) = (p.coeff k : ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, hp, hq, Polynomial.coeff_add, Int.cast_add]
  | monomial m a =>
    rw [evalCoeffPoly_monomial, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : m = k
    · subst h; rw [if_pos rfl, if_pos rfl]
    · have hne : (Finsupp.single (none : Option (Fin n)) m) ≠ Finsupp.single none k := by
        intro heq
        apply h
        have hval := Finsupp.ext_iff.mp heq none
        simp at hval
        exact hval
      rw [if_neg hne, if_neg h, Int.cast_zero]

lemma evalCoeffPoly_injective (n : ℕ) : Function.Injective (evalCoeffPoly n) := by
  intro p q hpq
  ext k
  apply Int.cast_injective (α := ℚ)
  rw [← evalCoeffPoly_coeff_single n p k, ← evalCoeffPoly_coeff_single n q k, hpq]

/-- Coefficient field embedding `CoeffK →+* TargetFunctions n`. -/
noncomputable def evalCoeff (n : ℕ) : CoeffK →+* TargetFunctions n :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial (Option (Fin n)) ℚ) (TargetFunctions n)).comp (evalCoeffPoly n))
    ((IsFractionRing.injective (MvPolynomial (Option (Fin n)) ℚ) (TargetFunctions n)).comp
      (evalCoeffPoly_injective n))

lemma evalCoeff_toK (n : ℕ) (p : Polynomial ℤ) :
    evalCoeff n (toK p) = p.eval₂ (Int.castRingHom (TargetFunctions n)) (targetVar none) := by
  unfold evalCoeff toK
  rw [IsFractionRing.lift_algebraMap]
  change algebraMap (MvPolynomial (Option (Fin n)) ℚ) (TargetFunctions n) (evalCoeffPoly n p) = _
  unfold evalCoeffPoly
  rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
  have hring :
      (algebraMap (MvPolynomial (Option (Fin n)) ℚ) (TargetFunctions n)).comp
          (MvPolynomial.C.comp (Int.castRingHom ℚ)) =
        Int.castRingHom (TargetFunctions n) := by
    apply RingHom.ext_int
  rw [hring]
  rfl

/-- Evaluation homomorphism `PolyXK n →+* TargetFunctions n` sending `X_i ↦ targetVar (some i)`. -/
noncomputable def evalPolyXK (n : ℕ) : PolyXK n →+* TargetFunctions n :=
  MvPolynomial.eval₂Hom (evalCoeff n) (fun i => targetVar (some i))

lemma evalPolyXK_C {n : ℕ} (c : CoeffK) : evalPolyXK n (MvPolynomial.C c) = evalCoeff n c :=
  MvPolynomial.eval₂Hom_C _ _ _

lemma evalPolyXK_X {n : ℕ} (i : Fin n) : evalPolyXK n (MvPolynomial.X i) = targetVar (some i) :=
  MvPolynomial.eval₂Hom_X' _ _ _

lemma evalPolyXK_smul {n : ℕ} (c : CoeffK) (f : PolyXK n) :
    evalPolyXK n (c • f) = evalCoeff n c * evalPolyXK n f := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, evalPolyXK_C]

lemma evalPolyXK_mapToK_C {n : ℕ} (p : Polynomial ℤ) :
    evalPolyXK n (mapToK (MvPolynomial.C p)) = evalCoeff n (toK p) := by
  rw [mapToK, MvPolynomial.map_C, evalPolyXK_C]

lemma evalPolyXK_mapToK_X {n : ℕ} (i : Fin n) :
    evalPolyXK n (mapToK (MvPolynomial.X i)) = targetVar (some i) := by
  rw [mapToK, MvPolynomial.map_X, evalPolyXK_X]

/-! ### Step 3: Identification of `evalPolyXK (hallP part u)` with `hallLittlewoodP` -/

/-- Exact copy of `target partitions`. -/
noncomputable def targetPartitions (d : ℕ) : Finset (Fin (d + 1) → Fin (d + 1)) := by
  classical
  exact Finset.univ.filter fun part =>
    Antitone part ∧ (∑ i, (part i).val) = d

/-- Exact copy of `target hallLittlewoodP`. -/
noncomputable def targetHallLittlewoodP {n : ℕ}
    (part : Fin n → Fin n) (u : TargetFunctions n) : TargetFunctions n :=
  let x : Fin n → TargetFunctions n := fun i => targetVar (some i)
  let normalization := ∏ a : Fin n,
    let multiplicity := (Finset.univ.filter fun i : Fin n => part i = a).card
    ∏ j ∈ Finset.range multiplicity, ∑ k ∈ Finset.range (j + 1), u ^ k
  (∑ sigma : Equiv.Perm (Fin n),
    (∏ i, x (sigma i) ^ (part i).val) *
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      (x (sigma i) - u * x (sigma j)) / (x (sigma i) - x (sigma j))) / normalization

lemma targetVar_sub_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    targetVar (some i) - targetVar (some j) ≠ 0 := by
  unfold targetVar
  rw [← map_sub]
  intro h0
  have hpoly : (MvPolynomial.X (some i) - MvPolynomial.X (some j) :
      MvPolynomial (Option (Fin n)) ℚ) = 0 :=
    IsFractionRing.injective (MvPolynomial (Option (Fin n)) ℚ) (TargetFunctions n)
      (h0.trans (map_zero _).symm)
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single (some i) 1)) hpoly
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
    MvPolynomial.coeff_zero, if_pos rfl] at hc
  have hne : (Finsupp.single (some j) 1 : Option (Fin n) →₀ ℕ) ≠ Finsupp.single (some i) 1 := by
    intro heq
    have hv := Finsupp.ext_iff.mp heq (some i)
    have hsi : some j ≠ some i := fun h => hij (Option.some.inj h).symm
    simp [hsi] at hv
  rw [if_neg hne, sub_zero] at hc
  exact one_ne_zero hc

lemma evalPolyXK_vandermonde (n : ℕ) :
    evalPolyXK n (mapToK (vandermonde n)) =
      ∏ p ∈ upperPairs n, (targetVar (some p.1) - targetVar (some p.2)) := by
  unfold vandermonde
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [map_sub, map_sub, evalPolyXK_mapToK_X, evalPolyXK_mapToK_X]

lemma evalPolyXK_vandermonde_ne_zero (n : ℕ) :
    evalPolyXK n (mapToK (vandermonde n)) ≠ 0 := by
  rw [evalPolyXK_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  exact targetVar_sub_ne_zero (ne_of_lt (Finset.mem_filter.mp hp).2)

lemma evalPolyXK_vandermonde_rename (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∏ p ∈ upperPairs n, (targetVar (some (σ p.1)) - targetVar (some (σ p.2)))) =
      ((Equiv.Perm.sign σ : ℤ) : TargetFunctions n) *
        evalPolyXK n (mapToK (vandermonde n)) := by
  have h := congrArg (fun f => evalPolyXK n (mapToK f)) (vandermonde_rename σ)
  have hlhs : evalPolyXK n (mapToK (MvPolynomial.rename σ (vandermonde n))) =
      ∏ p ∈ upperPairs n, (targetVar (some (σ p.1)) - targetVar (some (σ p.2))) := by
    unfold vandermonde
    rw [map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, map_sub, map_sub,
      evalPolyXK_mapToK_X, evalPolyXK_mapToK_X]
  have hrhs : evalPolyXK n (mapToK (MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ) *
      vandermonde n)) =
      ((Equiv.Perm.sign σ : ℤ) : TargetFunctions n) *
        evalPolyXK n (mapToK (vandermonde n)) := by
    rw [map_mul, map_mul, evalPolyXK_mapToK_C, evalCoeff_toK, ← Polynomial.coe_eval₂RingHom,
      map_intCast]
  rw [← hlhs, ← hrhs]
  exact h

lemma evalCoeff_qFact_comp (n m : ℕ) (u : Polynomial ℤ) :
    evalCoeff n (toK ((qFact m).comp u)) =
      ∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1), (evalCoeff n (toK u)) ^ k := by
  unfold qFact
  rw [Polynomial.prod_comp, map_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold qInt
  rw [Polynomial.sum_comp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.pow_comp, Polynomial.X_comp, map_pow, map_pow]

lemma evalCoeff_vNorm {n : ℕ} (part : Fin n → Fin n) (u : Polynomial ℤ) :
    evalCoeff n (toK (vNorm (fun i => (part i).val) u)) =
      ∏ a : Fin n,
        ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin n => part i = a).card,
          ∑ k ∈ Finset.range (j + 1), (evalCoeff n (toK u)) ^ k := by
  have hsub : Finset.image (fun i : Fin n => (part i).val) Finset.univ ⊆ Finset.range n := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (part i).isLt
  rw [vNorm_eq_prod_of_subset _ _ (Finset.range n) hsub, map_prod, map_prod]
  symm
  refine Finset.prod_bij (fun (a : Fin n) _ => a.val)
    (fun a _ => Finset.mem_range.mpr a.isLt)
    (fun _ _ _ _ h => Fin.ext h)
    (fun b hb => ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩) ?_
  intro a _
  rw [evalCoeff_qFact_comp]
  have hmult : partMult (fun i : Fin n => (part i).val) a.val =
      (Finset.univ.filter fun i : Fin n => part i = a).card := by
    unfold partMult
    congr 1
    ext i
    simp [Fin.ext_iff]
  rw [hmult]

lemma prod_upperPairs_eq_nested {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    (∏ p ∈ upperPairs n, f p.1 p.2) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f i j := by
  unfold upperPairs
  rw [Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_filter]

lemma evalPolyXK_hallP {n : ℕ} (part : Fin n → Fin n) (u : Polynomial ℤ) :
    evalPolyXK n (hallP (fun i => (part i).val) u) =
      targetHallLittlewoodP part (evalCoeff n (toK u)) := by
  let V : TargetFunctions n := evalPolyXK n (mapToK (vandermonde n))
  have hV : V ≠ 0 := evalPolyXK_vandermonde_ne_zero n
  let uF : TargetFunctions n := evalCoeff n (toK u)
  let x : Fin n → TargetFunctions n := fun i => targetVar (some i)
  let normF : TargetFunctions n :=
    ∏ a : Fin n,
      ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin n => part i = a).card,
        ∑ k ∈ Finset.range (j + 1), uF ^ k
  have hnorm : evalCoeff n (toK (vNorm (fun i => (part i).val) u)) = normF :=
    evalCoeff_vNorm part u
  have hnum : evalPolyXK n (mapToK (hallNum (fun i => (part i).val) u)) =
      V * ∑ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, x (σ i) ^ (part i).val) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (x (σ i) - uF * x (σ j)) / (x (σ i) - x (σ j)) := by
    unfold hallNum
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_mul, map_mul, map_mul, evalPolyXK_mapToK_C, evalCoeff_toK,
      ← Polynomial.coe_eval₂RingHom, map_intCast]
    have hpow : evalPolyXK n (mapToK (∏ i : Fin n, MvPolynomial.X (σ i) ^ (part i).val)) =
        ∏ i : Fin n, x (σ i) ^ (part i).val := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, evalPolyXK_mapToK_X]
    have hprod : evalPolyXK n (mapToK (∏ p ∈ upperPairs n,
        (MvPolynomial.X (σ p.1) - MvPolynomial.C u * MvPolynomial.X (σ p.2)))) =
        ∏ p ∈ upperPairs n, (x (σ p.1) - uF * x (σ p.2)) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [map_sub, map_sub, map_mul, map_mul, evalPolyXK_mapToK_X, evalPolyXK_mapToK_X,
        evalPolyXK_mapToK_C]
    rw [hpow, hprod, ← prod_upperPairs_eq_nested, Finset.prod_div_distrib]
    have hvanσ : (∏ p ∈ upperPairs n, (x (σ p.1) - x (σ p.2))) =
        ((Equiv.Perm.sign σ : ℤ) : TargetFunctions n) * V :=
      evalPolyXK_vandermonde_rename n σ
    rw [hvanσ]
    have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : TargetFunctions n) *
        ((Equiv.Perm.sign σ : ℤ) : TargetFunctions n) = 1 := by
      have hz : ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ)) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      exact_mod_cast hz
    have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : TargetFunctions n) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hsign_sq
      exact zero_ne_one hsign_sq
    field_simp [hV, hsign_ne]
    rw [sq, hsign_sq, one_mul]
  have hmul := congrArg (evalPolyXK n) (vandermonde_mul_hallP (fun i => (part i).val) u)
  rw [map_mul, evalPolyXK_smul, map_inv₀, hnorm, hnum] at hmul
  apply mul_left_cancel₀ hV
  change V * evalPolyXK n (hallP (fun i => (part i).val) u) = V * targetHallLittlewoodP part uF
  rw [hmul]
  unfold targetHallLittlewoodP
  dsimp only [normF, uF, x]
  ring

/-! ### Step 4: Main Conjecture in Target Coordinates -/

lemma target_theorem :
    ∀ d : ℕ, ∀ lambda ∈ targetPartitions d,
      ∃ b : (Fin (d + 1) → Fin (d + 1)) → Polynomial ℤ,
        (∀ mu ∈ targetPartitions d, ∀ k : ℕ, 0 ≤ (b mu).coeff k) ∧
        let t : TargetFunctions (d + 1) := targetVar none
        targetHallLittlewoodP lambda t =
          ∑ mu ∈ targetPartitions d,
            (b mu).eval₂ (Int.castRingHom (TargetFunctions (d + 1))) t *
              targetHallLittlewoodP mu (t + 1) := by
  intro d lambda hlambda
  have hlam_nat : (fun i : Fin (d + 1) => (lambda i).val) ∈ natParts (d + 1) d := by
    rw [targetPartitions, Finset.mem_filter] at hlambda
    rw [mem_natParts]
    exact ⟨fun i j hij => hlambda.2.1 hij, hlambda.2.2⟩
  obtain ⟨bPoly, hb_nn, hexp⟩ := hallP_shift_nonneg (Nat.le_succ d) hlam_nat
  refine ⟨fun mu => bPoly (fun i => (mu i).val), ?_, ?_⟩
  · intro mu hmu k
    have hmu_nat : (fun i : Fin (d + 1) => (mu i).val) ∈ natParts (d + 1) d := by
      rw [targetPartitions, Finset.mem_filter] at hmu
      rw [mem_natParts]
      exact ⟨fun i j hij => hmu.2.1 hij, hmu.2.2⟩
    exact hb_nn _ hmu_nat k
  · dsimp only
    have hX : evalCoeff (d + 1) (toK Polynomial.X) = targetVar none := by
      rw [evalCoeff_toK, Polynomial.eval₂_X]
    have hX1 : evalCoeff (d + 1) (toK (Polynomial.X + 1)) = targetVar none + 1 := by
      rw [evalCoeff_toK, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one]
    have hlhs := evalPolyXK_hallP lambda Polynomial.X
    rw [hX] at hlhs
    rw [← hlhs, hexp, map_sum]
    symm
    refine Finset.sum_bij (fun (mu : Fin (d + 1) → Fin (d + 1)) _ => fun i => (mu i).val)
      ?_ ?_ ?_ ?_
    · intro mu hmu
      rw [targetPartitions, Finset.mem_filter] at hmu
      rw [mem_natParts]
      exact ⟨fun i j hij => hmu.2.1 hij, hmu.2.2⟩
    · intro mu₁ _ mu₂ _ h
      funext i
      exact Fin.ext (congrFun h i)
    · intro μ hμ
      obtain ⟨hμ_anti, hμ_sum⟩ := mem_natParts.mp hμ
      have hlt : ∀ i : Fin (d + 1), μ i < d + 1 := by
        intro i
        have hle : μ i ≤ ∑ j : Fin (d + 1), μ j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [hμ_sum] at hle
        omega
      let mu : Fin (d + 1) → Fin (d + 1) := fun i => ⟨μ i, hlt i⟩
      refine ⟨mu, ?_, rfl⟩
      rw [targetPartitions, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun i j hij => hμ_anti hij, hμ_sum⟩
    · intro mu _
      rw [evalPolyXK_smul, evalCoeff_toK, evalPolyXK_hallP mu (Polynomial.X + 1), hX1]

end ARXIV2610_41155

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41155.main :=
  ARXIV2610_41155.target_theorem
