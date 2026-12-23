import OMAStatements.S_mo_245695
import Mathlib

namespace OMA.P_mo_245695

open MvPolynomial OMA.S_mo_245695

section Helpers

variable {k : Type*} [Field k] {n : ℕ}

private noncomputable def y (a : Fin n → k) (i : Fin n) : MvPolynomial (Fin n) k :=
  X i - C (a i)

private lemma y_mem (a : Fin n → k) (i : Fin n) : y a i ∈ maxIdeal n k a := by
  simp [maxIdeal, y]

private lemma mem_maxIdeal_iff (a : Fin n → k) (f : MvPolynomial (Fin n) k) :
    f ∈ maxIdeal n k a ↔ eval a f = 0 := by
  change aeval a f = 0 ↔ eval a f = 0
  simp [aeval_eq_eval]

private lemma pderiv_mul (i : Fin n) (f g : MvPolynomial (Fin n) k) :
    pderiv i (f * g) = f * pderiv i g + g * pderiv i f := by
  rw [(pderiv i).leibniz f g]
  simp [smul_eq_mul]

private lemma pderiv_comm' (i j : Fin n) (f : MvPolynomial (Fin n) k) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p r hp =>
    rw [pderiv_mul, pderiv_mul, map_add, map_add, pderiv_mul, pderiv_mul, pderiv_mul, pderiv_mul, hp]
    rw [pderiv_X, pderiv_X]
    by_cases hri : r = i <;> by_cases hrj : r = j
    · subst hri; subst hrj; simp
    · subst hri; simp [hrj]; ring
    · subst hrj; simp [hri]; ring
    · simp [hri, hrj]

private lemma eval_pderiv_mem_sq (a : Fin n → k) {f : MvPolynomial (Fin n) k}
    (hf : f ∈ (maxIdeal n k a) ^ 2) (i : Fin n) :
    eval a (pderiv i f) = 0 := by
  rw [sq] at hf
  refine Submodule.mul_induction_on hf (fun g hg h hh => ?_) (fun g h hg hh => ?_)
  · rw [pderiv_mul, map_add, map_mul, map_mul,
      (mem_maxIdeal_iff a g).mp hg, (mem_maxIdeal_iff a h).mp hh]
    simp
  · rw [map_add, map_add, hg, hh, add_zero]

private lemma eval_pderiv2_mem_cube (a : Fin n → k) {f : MvPolynomial (Fin n) k}
    (hf : f ∈ (maxIdeal n k a) ^ 3) (i j : Fin n) :
    eval a (pderiv i (pderiv j f)) = 0 := by
  have h3 : (maxIdeal n k a) ^ 3 = (maxIdeal n k a) ^ 2 * maxIdeal n k a := by
    rw [pow_succ]
  rw [h3] at hf
  refine Submodule.mul_induction_on hf (fun g hg h hh => ?_) (fun g h hg hh => ?_)
  · rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul]
    simp only [map_add, map_mul]
    have hg0 : eval a g = 0 :=
      (mem_maxIdeal_iff a g).mp (Ideal.pow_le_self (by norm_num : (2 : ℕ) ≠ 0) hg)
    have hh0 : eval a h = 0 := (mem_maxIdeal_iff a h).mp hh
    have hgi : eval a (pderiv i g) = 0 := eval_pderiv_mem_sq a hg i
    have hgj : eval a (pderiv j g) = 0 := eval_pderiv_mem_sq a hg j
    rw [hg0, hh0, hgi, hgj]
    simp
  · rw [map_add, map_add, map_add, hg, hh, add_zero]

private noncomputable def shiftEquiv (a : Fin n → k) :
    MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k :=
  AlgEquiv.ofAlgHom
    (aeval (fun i => X i + C (a i)))
    (aeval (fun i => X i - C (a i)))
    (by ext i; simp)
    (by ext i; simp)

private lemma aeval_zero_comp_shift (a : Fin n → k) :
    (aeval (0 : Fin n → k)).comp (shiftEquiv a).toAlgHom = aeval a := by
  ext i
  simp [shiftEquiv]

private lemma aeval_comp_shift_symm (a : Fin n → k) :
    (aeval a).comp (shiftEquiv a).symm.toAlgHom = aeval (0 : Fin n → k) := by
  ext i
  simp [shiftEquiv]

private lemma eval_zero_shift (a : Fin n → k) (f : MvPolynomial (Fin n) k) :
    eval 0 (shiftEquiv a f) = eval a f := by
  have h := congrArg (fun ψ : MvPolynomial (Fin n) k →ₐ[k] k => ψ f) (aeval_zero_comp_shift a)
  simpa [aeval_eq_eval] using h

private lemma shift_symm_X (a : Fin n → k) (i : Fin n) :
    (shiftEquiv a).symm (X i) = y a i := by
  simp [shiftEquiv, y]

private lemma shift_symm_C (a : Fin n → k) (c : k) :
    (shiftEquiv a).symm (C c) = C c := by
  simp [shiftEquiv]

private lemma pderiv_shift (a : Fin n → k) (i : Fin n) (f : MvPolynomial (Fin n) k) :
    pderiv i (shiftEquiv a f) = shiftEquiv a (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shiftEquiv]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    have hX : shiftEquiv a (X j) = X j + C (a j) := by simp [shiftEquiv]
    rw [hX, map_add, pderiv_C, add_zero, pderiv_X]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

private lemma eval_zero_pderiv_shift (a : Fin n → k) (i : Fin n) (f : MvPolynomial (Fin n) k) :
    eval 0 (pderiv i (shiftEquiv a f)) = eval a (pderiv i f) := by
  rw [pderiv_shift, eval_zero_shift]

private lemma eval_zero_pderiv2_shift (a : Fin n → k) (i j : Fin n) (f : MvPolynomial (Fin n) k) :
    eval 0 (pderiv i (pderiv j (shiftEquiv a f))) = eval a (pderiv i (pderiv j f)) := by
  rw [pderiv_shift, pderiv_shift, eval_zero_shift]

private lemma eval_zero_monomial (s : Fin n →₀ ℕ) (c : k) :
    eval (0 : Fin n → k) (monomial s c) = if s = 0 then c else 0 := by
  rw [eval_monomial]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [if_neg hs]
    have hex : ∃ i, s i ≠ 0 := by
      by_contra h
      push Not at h
      exact hs (Finsupp.ext h)
    rcases hex with ⟨i, hi⟩
    have hi' : i ∈ s.support := Finsupp.mem_support_iff.mpr hi
    have hprod : s.prod (fun j e => (0 : Fin n → k) j ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero hi' (by simp [hi])
    rw [hprod, mul_zero]

private lemma pderiv_monomial_eval (i : Fin n) (s : Fin n →₀ ℕ) (c : k) :
    pderiv i (monomial s c) = monomial (s - Finsupp.single i 1) (c * s i) := by
  rw [pderiv_monomial]

private lemma monomial_mem_maxIdeal_pow (s : Fin n →₀ ℕ) (c : k) :
    monomial s c ∈ (maxIdeal n k 0) ^ (∑ i : Fin n, s i) := by
  rw [monomial_eq, Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (by simp)]
  have hprod : (∏ i : Fin n, (X i : MvPolynomial (Fin n) k) ^ s i) ∈
      (maxIdeal n k 0) ^ (∑ i : Fin n, s i) := by
    have hrec : ∀ t : Finset (Fin n),
        (∏ i ∈ t, (X i : MvPolynomial (Fin n) k) ^ s i) ∈
          (maxIdeal n k 0) ^ (∑ i ∈ t, s i) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp
      | cons i t hi ih =>
        rw [Finset.prod_cons, Finset.sum_cons, pow_add]
        have hXi : (X i : MvPolynomial (Fin n) k) ∈ maxIdeal n k 0 := by
          simp [maxIdeal]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hXi (s i)) ih
    exact hrec Finset.univ
  exact Ideal.mul_mem_left _ _ hprod

private lemma eq_single_of_sum_eq_one {s : Fin n →₀ ℕ} (h : ∑ i : Fin n, s i = 1) :
    ∃ i : Fin n, s = Finsupp.single i 1 := by
  have hex : ∃ i : Fin n, s i ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h
  rcases hex with ⟨i, hi⟩
  have hle : s i ≤ ∑ j : Fin n, s j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hsi : s i = 1 := by omega
  have hother : ∀ j : Fin n, j ≠ i → s j = 0 := by
    intro j hji
    have h2 : s i + s j ≤ ∑ m : Fin n, s m :=
      Finset.add_le_sum (f := fun m => s m) (s := Finset.univ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)
    omega
  refine ⟨i, Finsupp.ext fun j => ?_⟩
  by_cases hji : j = i
  · subst hji; simp [hsi]
  · simp [Finsupp.single_eq_of_ne hji, hother j hji]

private lemma eq_pair_of_sum_eq_two {s : Fin n →₀ ℕ} (h : ∑ i : Fin n, s i = 2) :
    (∃ i : Fin n, s = Finsupp.single i 2) ∨
    (∃ i j : Fin n, i ≠ j ∧ s = Finsupp.single i 1 + Finsupp.single j 1) := by
  have hex : ∃ i : Fin n, s i ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h
  rcases hex with ⟨i, hi⟩
  have hle : s i ≤ 2 := by
    have := Finset.single_le_sum (f := fun m => s m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  by_cases h2 : s i = 2
  · left
    refine ⟨i, Finsupp.ext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; simp [h2]
    · have := Finset.add_le_sum (f := fun m => s m) (s := Finset.univ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)
      have hj0 : s j = 0 := by omega
      simp [Finsupp.single_eq_of_ne hji, hj0]
  · right
    have hsi : s i = 1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i, s j = 1 := by
      have := Finset.add_sum_erase Finset.univ (fun m => s m) (Finset.mem_univ i)
      omega
    have hexj : ∃ j ∈ Finset.univ.erase i, s j ≠ 0 := by
      by_contra hc
      push Not at hc
      have : ∑ j ∈ Finset.univ.erase i, s j = 0 := Finset.sum_eq_zero hc
      omega
    rcases hexj with ⟨j, hjmem, hjne⟩
    have hji : j ≠ i := (Finset.mem_erase.mp hjmem).1
    have hsj : s j = 1 := by
      have := Finset.single_le_sum (f := fun m => s m) (fun _ _ => Nat.zero_le _) hjmem
      omega
    refine ⟨i, j, Ne.symm hji, Finsupp.ext fun m => ?_⟩
    by_cases hmi : m = i
    · subst hmi; simp [hsi, Finsupp.single_eq_of_ne (Ne.symm hji)]
    · by_cases hmj : m = j
      · subst hmj; simp [hsj, Finsupp.single_eq_of_ne hji]
      · have hm_mem : m ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩
        have := Finset.add_le_sum (f := fun r => s r) (s := Finset.univ.erase i)
          (fun _ _ => Nat.zero_le _) hjmem hm_mem (Ne.symm hmj)
        have hm0 : s m = 0 := by omega
        simp [hm0, Finsupp.single_eq_of_ne hmi, Finsupp.single_eq_of_ne hmj]

private lemma sum_sub_single_ge (t : Fin n →₀ ℕ) (r : Fin n) :
    ∑ p : Fin n, (t - Finsupp.single r 1 : Fin n →₀ ℕ) p ≥ (∑ p : Fin n, t p) - 1 := by
  have hle : ∀ p : Fin n,
      t p ≤ (t - Finsupp.single r 1 : Fin n →₀ ℕ) p + (Finsupp.single r 1 : Fin n →₀ ℕ) p :=
    fun p => by
      change t p ≤ (t p - (Finsupp.single r 1 : Fin n →₀ ℕ) p) + (Finsupp.single r 1 : Fin n →₀ ℕ) p
      omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hle p)
  rw [Finset.sum_add_distrib] at hsum
  have hs1 : ∑ p : Fin n, (Finsupp.single r 1 : Fin n →₀ ℕ) p = 1 := by
    simp [Finsupp.single_apply]
  omega

private lemma taylor1_zero (f : MvPolynomial (Fin n) k) :
    f - C (eval 0 f) - ∑ i : Fin n, C (eval 0 (pderiv i f)) * X i ∈ (maxIdeal n k 0) ^ 2 := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have heq : (p + q) - C (eval 0 (p + q)) - ∑ i : Fin n, C (eval 0 (pderiv i (p + q))) * X i =
        (p - C (eval 0 p) - ∑ i : Fin n, C (eval 0 (pderiv i p)) * X i) +
        (q - C (eval 0 q) - ∑ i : Fin n, C (eval 0 (pderiv i q)) * X i) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [heq]
    exact Ideal.add_mem _ hp hq
  | monomial s c =>
    set d := ∑ i : Fin n, s i with hd
    match d with
    | 0 =>
      have hs : s = 0 := Finsupp.ext fun i => by
        have h0 : (0 : Fin n →₀ ℕ) i = 0 := rfl
        have := Finset.single_le_sum (f := fun m => s m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      subst hs
      simp [monomial_zero']
    | 1 =>
      rcases eq_single_of_sum_eq_one hd.symm with ⟨i, rfl⟩
      have hterm : (∑ j : Fin n, C (eval 0 (pderiv j (monomial (Finsupp.single i 1) c))) * X j) =
          C c * X i := by
        rw [Finset.sum_eq_single i]
        · rw [pderiv_monomial_eval]; simp
        · intro j _ hji
          rw [pderiv_monomial_eval, Finsupp.single_eq_of_ne hji]; simp
        · intro h; exact absurd (Finset.mem_univ i) h
      have h0 : eval (0 : Fin n → k) (monomial (Finsupp.single i 1) c) = 0 := by
        rw [eval_zero_monomial, if_neg (by simp)]
      have hmon : monomial (Finsupp.single i 1) c = C c * X i := by
        rw [monomial_eq]; simp
      rw [h0, hterm, hmon]; simp
    | m + 2 =>
      have hs0 : s ≠ 0 := by intro h; subst h; simp at hd
      have h0 : eval (0 : Fin n → k) (monomial s c) = 0 := by
        rw [eval_zero_monomial, if_neg hs0]
      have h1 : ∀ i : Fin n, eval (0 : Fin n → k) (pderiv i (monomial s c)) = 0 := by
        intro i
        rw [pderiv_monomial_eval, eval_zero_monomial]
        have hpos := sum_sub_single_ge s i
        have hne : s - Finsupp.single i 1 ≠ 0 := by
          intro h; rw [h] at hpos; simp at hpos; omega
        rw [if_neg hne]
      rw [h0]
      simp only [h1, map_zero, zero_mul, Finset.sum_const_zero, sub_zero]
      exact Ideal.pow_le_pow_right (by omega : 2 ≤ m + 2) (hd ▸ monomial_mem_maxIdeal_pow s c)

private lemma taylor2_zero (h2 : (2 : k) ≠ 0) (f : MvPolynomial (Fin n) k) :
    f - C (eval 0 f) - ∑ i : Fin n, C (eval 0 (pderiv i f)) * X i -
      C (2⁻¹ : k) * ∑ i : Fin n, ∑ j : Fin n,
        C (eval 0 (pderiv i (pderiv j f))) * X i * X j ∈ (maxIdeal n k 0) ^ 3 := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have heq :
        (p + q) - C (eval 0 (p + q)) - ∑ i : Fin n, C (eval 0 (pderiv i (p + q))) * X i -
          C (2⁻¹ : k) * ∑ i : Fin n, ∑ j : Fin n,
            C (eval 0 (pderiv i (pderiv j (p + q)))) * X i * X j =
        (p - C (eval 0 p) - ∑ i : Fin n, C (eval 0 (pderiv i p)) * X i -
          C (2⁻¹ : k) * ∑ i : Fin n, ∑ j : Fin n,
            C (eval 0 (pderiv i (pderiv j p))) * X i * X j) +
        (q - C (eval 0 q) - ∑ i : Fin n, C (eval 0 (pderiv i q)) * X i -
          C (2⁻¹ : k) * ∑ i : Fin n, ∑ j : Fin n,
            C (eval 0 (pderiv i (pderiv j q))) * X i * X j) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib, mul_add]
      ring
    rw [heq]
    exact Ideal.add_mem _ hp hq
  | monomial s c =>
    set d := ∑ i : Fin n, s i with hd
    match d with
    | 0 =>
      have hs : s = 0 := Finsupp.ext fun i => by
        have h0 : (0 : Fin n →₀ ℕ) i = 0 := rfl
        have := Finset.single_le_sum (f := fun m => s m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      subst hs
      simp [monomial_zero']
    | 1 =>
      rcases eq_single_of_sum_eq_one hd.symm with ⟨i, rfl⟩
      have h0 : eval (0 : Fin n → k) (monomial (Finsupp.single i 1) c) = 0 := by
        rw [eval_zero_monomial, if_neg (by simp)]
      have h1 : (∑ j : Fin n, C (eval 0 (pderiv j (monomial (Finsupp.single i 1) c))) * X j) =
          C c * X i := by
        rw [Finset.sum_eq_single i]
        · rw [pderiv_monomial_eval]; simp
        · intro j _ hji
          rw [pderiv_monomial_eval, Finsupp.single_eq_of_ne hji]; simp
        · intro h; exact absurd (Finset.mem_univ i) h
      have h2t : ∀ p q : Fin n,
          eval (0 : Fin n → k) (pderiv p (pderiv q (monomial (Finsupp.single i 1) c))) = 0 := by
        intro p q
        rw [pderiv_monomial_eval, pderiv_monomial_eval]
        by_cases hqi : q = i
        · subst hqi; simp
        · simp [Finsupp.single_eq_of_ne hqi]
      have hmon : monomial (Finsupp.single i 1) c = C c * X i := by
        rw [monomial_eq]; simp
      rw [h0, h1, hmon]
      have hsum0 : (∑ p : Fin n, ∑ q : Fin n,
          C (eval (0 : Fin n → k) (pderiv p (pderiv q (C c * X i)))) * X p * X q) = 0 := by
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
        have := h2t p q
        rw [hmon] at this
        rw [this]; simp
      rw [hsum0]; simp
    | 2 =>
      rcases eq_pair_of_sum_eq_two hd.symm with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
      · have h0 : eval (0 : Fin n → k) (monomial (Finsupp.single i 2) c) = 0 := by
          rw [eval_zero_monomial, if_neg (by simp)]
        have h1 : ∀ p : Fin n, eval (0 : Fin n → k) (pderiv p (monomial (Finsupp.single i 2) c)) = 0 := by
          intro p
          rw [pderiv_monomial_eval, eval_zero_monomial]
          by_cases hpi : p = i
          · subst hpi
            have hne : Finsupp.single p 2 - Finsupp.single p 1 ≠ 0 := by
              intro h; have := congrArg (fun t : Fin n →₀ ℕ => t p) h; simp at this
            rw [if_neg hne]
          · simp [Finsupp.single_eq_of_ne hpi]
        have h2t : (∑ p : Fin n, ∑ q : Fin n,
            C (eval 0 (pderiv p (pderiv q (monomial (Finsupp.single i 2) c)))) * X p * X q) =
            C (2 * c) * X i * X i := by
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · rw [pderiv_monomial_eval, pderiv_monomial_eval]
              have hsub1 : Finsupp.single i 2 - Finsupp.single i 1 = Finsupp.single i 1 := by
                ext r; by_cases hr : r = i <;> simp [hr]
              rw [hsub1]; simp; ring
            · intro q _ hqi
              rw [pderiv_monomial_eval, Finsupp.single_eq_of_ne hqi]; simp
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro p _ hpi
            refine Finset.sum_eq_zero fun q _ => ?_
            rw [pderiv_monomial_eval, pderiv_monomial_eval]
            by_cases hqi : q = i
            · subst hqi
              have hsub1 : Finsupp.single q 2 - Finsupp.single q 1 = Finsupp.single q 1 := by
                ext r; by_cases hr : r = q <;> simp [hr]
              rw [hsub1, Finsupp.single_eq_of_ne hpi]; simp
            · simp [Finsupp.single_eq_of_ne hqi]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hmon : monomial (Finsupp.single i 2) c = C c * X i * X i := by
          rw [monomial_eq]; simp [pow_two, mul_assoc]
        rw [h0]; simp only [h1, map_zero, zero_mul, Finset.sum_const_zero, sub_zero]
        rw [h2t, hmon]
        have hcancel : C (2⁻¹ : k) * (C (2 * c) * X i * X i) = C c * X i * X i := by
          have hc : (2⁻¹ : k) * (2 * c) = c := by field_simp [h2]
          calc C (2⁻¹ : k) * (C (2 * c) * X i * X i)
              = (C (2⁻¹ : k) * C (2 * c)) * X i * X i := by ring
            _ = C ((2⁻¹ : k) * (2 * c)) * X i * X i := by rw [← map_mul]
            _ = C c * X i * X i := by rw [hc]
        rw [hcancel, sub_self]; exact Ideal.zero_mem _
      · set s := Finsupp.single i 1 + Finsupp.single j 1 with hs
        have hs0 : s ≠ 0 := by
          intro h; have := congrArg (fun t : Fin n →₀ ℕ => t i) h
          simp [hs] at this
        have h0 : eval (0 : Fin n → k) (monomial s c) = 0 := by
          rw [eval_zero_monomial, if_neg hs0]
        have h1 : ∀ p : Fin n, eval (0 : Fin n → k) (pderiv p (monomial s c)) = 0 := by
          intro p
          rw [pderiv_monomial_eval, eval_zero_monomial]
          by_cases hpi : p = i
          · subst hpi
            have hne : s - Finsupp.single p 1 ≠ 0 := by
              intro h; have := congrArg (fun t : Fin n →₀ ℕ => t j) h
              simp [hs] at this
            rw [if_neg hne]
          · by_cases hpj : p = j
            · subst hpj
              have hne : s - Finsupp.single p 1 ≠ 0 := by
                intro h; have := congrArg (fun t : Fin n →₀ ℕ => t i) h
                simp [hs] at this
              rw [if_neg hne]
            · simp [hs, Finsupp.single_eq_of_ne hpi, Finsupp.single_eq_of_ne hpj]
        have hsub_i : s - Finsupp.single i 1 = Finsupp.single j 1 := by
          ext r; by_cases hri : r = i
          · subst hri; simp [hs]
          · by_cases hrj : r = j
            · subst hrj; simp [hs]
            · simp [hs, Finsupp.single_eq_of_ne hrj]
        have hsub_j : s - Finsupp.single j 1 = Finsupp.single i 1 := by
          ext r; by_cases hrj : r = j
          · subst hrj; simp [hs]
          · by_cases hri : r = i
            · subst hri; simp [hs]
            · simp [hs, Finsupp.single_eq_of_ne hri]
        have h2_pair : ∀ p q : Fin n,
            eval (0 : Fin n → k) (pderiv p (pderiv q (monomial s c))) =
              if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then c else 0 := by
          intro p q
          rw [pderiv_monomial_eval, pderiv_monomial_eval]
          by_cases hqi : q = i
          · subst hqi
            rw [hsub_i]
            have hsi : s q = 1 := by simp [hs, Finsupp.single_eq_of_ne hij]
            by_cases hpj : p = j
            · subst hpj; simp [hsi]
            · simp [Finsupp.single_eq_of_ne hpj, hij, hpj]
          · by_cases hqj : q = j
            · subst hqj
              rw [hsub_j]
              have hsj : s q = 1 := by simp [hs, Finsupp.single_eq_of_ne (Ne.symm hij)]
              by_cases hpi : p = i
              · subst hpi; simp [hsj]
              · simp [Finsupp.single_eq_of_ne hpi, Ne.symm hij, hpi]
            · simp [hs, Finsupp.single_eq_of_ne hqi, Finsupp.single_eq_of_ne hqj, hqi, hqj]
        have h2t : (∑ p : Fin n, ∑ q : Fin n,
            C (eval 0 (pderiv p (pderiv q (monomial s c)))) * X p * X q) =
            C (2 * c) * X i * X j := by
          simp_rw [h2_pair]
          have hsum_eq : (∑ p : Fin n, ∑ q : Fin n,
              C (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then c else 0) * X p * X q) =
              C c * X i * X j + C c * X j * X i := by
            rw [Finset.sum_eq_add i j hij]
            · rw [Finset.sum_eq_single j]
              · rw [Finset.sum_eq_single i]
                · simp
                · intro q _ hqi
                  have hcond : ¬((j = i ∧ q = j) ∨ (j = j ∧ q = i)) := by
                    intro hc; rcases hc with ⟨h, _⟩ | ⟨_, h⟩
                    · exact hij h.symm
                    · exact hqi h
                  rw [if_neg hcond]; simp
                · intro h; exact absurd (Finset.mem_univ i) h
              · intro q _ hqj
                have hcond : ¬((i = i ∧ q = j) ∨ (i = j ∧ q = i)) := by
                  intro hc; rcases hc with ⟨_, h⟩ | ⟨h, _⟩
                  · exact hqj h
                  · exact hij h
                rw [if_neg hcond]; simp
              · intro h; exact absurd (Finset.mem_univ j) h
            · intro p _ hpij
              refine Finset.sum_eq_zero fun q _ => ?_
              have hcond : ¬((p = i ∧ q = j) ∨ (p = j ∧ q = i)) := by
                intro hc; rcases hc with ⟨h, _⟩ | ⟨h, _⟩
                · exact hpij.1 h
                · exact hpij.2 h
              rw [if_neg hcond]; simp
            · intro h; exact absurd (Finset.mem_univ i) h
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hsum_eq, map_mul, map_ofNat]
          ring
        have hmon : monomial s c = C c * X i * X j := by
          rw [monomial_eq, hs]
          rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          simp [mul_assoc]
        rw [h0]; simp only [h1, map_zero, zero_mul, Finset.sum_const_zero, sub_zero]
        rw [h2t, hmon]
        have hcancel : C (2⁻¹ : k) * (C (2 * c) * X i * X j) = C c * X i * X j := by
          have hc : (2⁻¹ : k) * (2 * c) = c := by field_simp [h2]
          calc C (2⁻¹ : k) * (C (2 * c) * X i * X j)
              = (C (2⁻¹ : k) * C (2 * c)) * X i * X j := by ring
            _ = C ((2⁻¹ : k) * (2 * c)) * X i * X j := by rw [← map_mul]
            _ = C c * X i * X j := by rw [hc]
        rw [hcancel, sub_self]; exact Ideal.zero_mem _
    | m + 3 =>
      have hs0 : s ≠ 0 := by intro h; subst h; simp at hd
      have h0 : eval (0 : Fin n → k) (monomial s c) = 0 := by
        rw [eval_zero_monomial, if_neg hs0]
      have h1 : ∀ p : Fin n, eval (0 : Fin n → k) (pderiv p (monomial s c)) = 0 := by
        intro p
        rw [pderiv_monomial_eval, eval_zero_monomial]
        have hpos := sum_sub_single_ge s p
        have hne : s - Finsupp.single p 1 ≠ 0 := by
          intro h; rw [h] at hpos; simp at hpos; omega
        rw [if_neg hne]
      have h2t : ∀ p q : Fin n,
          eval (0 : Fin n → k) (pderiv p (pderiv q (monomial s c))) = 0 := by
        intro p q
        rw [pderiv_monomial_eval, pderiv_monomial_eval, eval_zero_monomial]
        have hp1 : ∑ r : Fin n, (s - Finsupp.single q 1 : Fin n →₀ ℕ) r ≥ m + 2 := by
          have hq := sum_sub_single_ge s q
          have hsum : ∑ r : Fin n, s r = m + 3 := hd.symm
          rw [hsum] at hq
          omega
        have hp2 : ∑ r : Fin n, (s - Finsupp.single q 1 - Finsupp.single p 1 : Fin n →₀ ℕ) r ≥ m + 1 := by
          have hp2' := sum_sub_single_ge (s - Finsupp.single q 1) p
          omega
        have hne : s - Finsupp.single q 1 - Finsupp.single p 1 ≠ 0 := by
          intro h
          have hz : ∑ r : Fin n, (s - Finsupp.single q 1 - Finsupp.single p 1 : Fin n →₀ ℕ) r = 0 := by
            rw [h]; simp
          omega
        rw [if_neg hne]
      rw [h0]
      simp only [h1, h2t, map_zero, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
      exact Ideal.pow_le_pow_right (by omega : 3 ≤ m + 3) (hd ▸ monomial_mem_maxIdeal_pow s c)

private lemma shift_symm_mem_pow (a : Fin n → k) (r : ℕ) {g : MvPolynomial (Fin n) k}
    (hg : g ∈ (maxIdeal n k 0) ^ r) : (shiftEquiv a).symm g ∈ (maxIdeal n k a) ^ r := by
  induction r generalizing g with
  | zero => simp
  | succ r ih =>
    rw [pow_succ] at hg ⊢
    refine Submodule.mul_induction_on hg (fun x hx z hz => ?_) (fun x z hx hz => ?_)
    · rw [map_mul]
      refine Ideal.mul_mem_mul (ih hx) ?_
      rw [mem_maxIdeal_iff] at hz ⊢
      have hc := congrArg (fun ψ : MvPolynomial (Fin n) k →ₐ[k] k => ψ z) (aeval_comp_shift_symm a)
      simpa [aeval_eq_eval] using hc.trans (by simpa [aeval_eq_eval] using hz)
    · rw [map_add]; exact Ideal.add_mem _ hx hz

private lemma taylor1_at (a : Fin n → k) (f : MvPolynomial (Fin n) k) :
    f - C (eval a f) - ∑ i : Fin n, C (eval a (pderiv i f)) * y a i ∈ (maxIdeal n k a) ^ 2 := by
  have hmem := shift_symm_mem_pow a 2 (taylor1_zero (shiftEquiv a f))
  simp only [map_sub, map_sum, map_mul, AlgEquiv.symm_apply_apply,
    shift_symm_C, shift_symm_X, eval_zero_shift, eval_zero_pderiv_shift] at hmem
  exact hmem

private lemma taylor2_at (h2 : (2 : k) ≠ 0) (a : Fin n → k) (f : MvPolynomial (Fin n) k) :
    f - C (eval a f) - ∑ i : Fin n, C (eval a (pderiv i f)) * y a i -
      C (2⁻¹ : k) * ∑ i : Fin n, ∑ j : Fin n,
        C (eval a (pderiv i (pderiv j f))) * y a i * y a j ∈ (maxIdeal n k a) ^ 3 := by
  have hmem := shift_symm_mem_pow a 3 (taylor2_zero h2 (shiftEquiv a f))
  simp only [map_sub, map_sum, map_mul, AlgEquiv.symm_apply_apply,
    shift_symm_C, shift_symm_X, eval_zero_shift, eval_zero_pderiv_shift,
    eval_zero_pderiv2_shift] at hmem
  exact hmem

private lemma cotMk_expand (a : Fin n → k) (g : MvPolynomial (Fin n) k) (hg : g ∈ maxIdeal n k a) :
    cotMk n k a g hg =
      ∑ i : Fin n, eval a (pderiv i g) • cotMk n k a (y a i) (y_mem a i) := by
  have ht := taylor1_at a g
  have hg0 : eval a g = 0 := (mem_maxIdeal_iff a g).mp hg
  rw [hg0, map_zero, sub_zero] at ht
  have hsum_mem : ∑ i : Fin n, C (eval a (pderiv i g)) * y a i ∈ maxIdeal n k a :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (y_mem a i)
  have heq : cotMk n k a g hg = cotMk n k a (∑ i : Fin n, C (eval a (pderiv i g)) * y a i) hsum_mem :=
    (Submodule.Quotient.eq (mSqInM n k a)).mpr ht
  rw [heq]
  unfold cotMk
  change (Submodule.mkQ (mSqInM n k a)) ⟨∑ i : Fin n, C (eval a (pderiv i g)) * y a i, hsum_mem⟩ = _
  have hsub : (⟨∑ i : Fin n, C (eval a (pderiv i g)) * y a i, hsum_mem⟩ :
      (maxIdeal n k a).restrictScalars k) =
      ∑ i : Fin n, eval a (pderiv i g) • ⟨y a i, y_mem a i⟩ := by
    ext
    simp [Algebra.smul_def, algebraMap_eq]
  rw [hsub, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]; rfl

private lemma jetKerMk_expand (h2 : (2 : k) ≠ 0) (a : Fin n → k)
    (f : MvPolynomial (Fin n) k) (hf : f ∈ (maxIdeal n k a) ^ 2) :
    jetKerMk n k a f hf =
      ∑ i : Fin n, ∑ j : Fin n,
        ((2⁻¹ : k) * eval a (pderiv i (pderiv j f))) •
          jetKerMk n k a (y a i * y a j) (by rw [sq]; exact Ideal.mul_mem_mul (y_mem a i) (y_mem a j)) := by
  have ht := taylor2_at h2 a f
  have hf0 : eval a f = 0 :=
    (mem_maxIdeal_iff a f).mp (Ideal.pow_le_self (by norm_num : (2 : ℕ) ≠ 0) hf)
  have hf1 : ∀ i, eval a (pderiv i f) = 0 := eval_pderiv_mem_sq a hf
  simp only [hf0, hf1, map_zero, zero_mul, Finset.sum_const_zero, sub_zero] at ht
  have hmem_term : ∀ i j : Fin n, y a i * y a j ∈ (maxIdeal n k a) ^ 2 := fun i j => by
    rw [sq]; exact Ideal.mul_mem_mul (y_mem a i) (y_mem a j)
  have hsum_mem : C (2⁻¹ : k) * ∑ i : Fin n, ∑ j : Fin n,
      C (eval a (pderiv i (pderiv j f))) * y a i * y a j ∈ (maxIdeal n k a) ^ 2 := by
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_)
    have : C (eval a (pderiv i (pderiv j f))) * y a i * y a j =
        C (eval a (pderiv i (pderiv j f))) * (y a i * y a j) := by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hmem_term i j)
  have heq : jetKerMk n k a f hf =
      jetKerMk n k a (C (2⁻¹ : k) * ∑ i : Fin n, ∑ j : Fin n,
        C (eval a (pderiv i (pderiv j f))) * y a i * y a j) hsum_mem :=
    (Submodule.Quotient.eq (mCubeInMSq n k a)).mpr ht
  rw [heq]
  unfold jetKerMk
  change (Submodule.mkQ (mCubeInMSq n k a)) ⟨_, hsum_mem⟩ = _
  have hsub : (⟨C (2⁻¹ : k) * ∑ i : Fin n, ∑ j : Fin n,
        C (eval a (pderiv i (pderiv j f))) * y a i * y a j, hsum_mem⟩ :
      ((maxIdeal n k a) ^ 2).restrictScalars k) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((2⁻¹ : k) * eval a (pderiv i (pderiv j f))) •
          (⟨y a i * y a j, hmem_term i j⟩ : ((maxIdeal n k a) ^ 2).restrictScalars k) := by
    apply Subtype.ext
    change C (2⁻¹ : k) * ∑ i : Fin n, ∑ j : Fin n,
        C (eval a (pderiv i (pderiv j f))) * y a i * y a j =
      ((∑ i : Fin n, ∑ j : Fin n,
        ((2⁻¹ : k) * eval a (pderiv i (pderiv j f))) •
          (⟨y a i * y a j, hmem_term i j⟩ : ((maxIdeal n k a) ^ 2).restrictScalars k) :
        ((maxIdeal n k a) ^ 2).restrictScalars k) : MvPolynomial (Fin n) k)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.mul_sum,
      Algebra.smul_def, algebraMap_eq, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsub, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]; rfl

private noncomputable def coordTan (a : Fin n → k) (p : Fin n) : Tan n k a :=
  Submodule.liftQ (mSqInM n k a)
    { toFun := fun g => eval a (pderiv p g.1)
      map_add' := fun g h => by simp [map_add]
      map_smul' := fun c g => by
        simp [Algebra.smul_def, algebraMap_eq, mul_comm] }
    (fun g hg => eval_pderiv_mem_sq a hg p)

private lemma coordTan_y (a : Fin n → k) (p i : Fin n) :
    coordTan a p (cotMk n k a (y a i) (y_mem a i)) = if i = p then 1 else 0 := by
  change eval a (pderiv p (y a i)) = if i = p then 1 else 0
  rw [y, map_sub, pderiv_C, sub_zero, pderiv_X]
  by_cases h : i = p
  · subst h; simp
  · simp [h]

private noncomputable def hessianForm (a : Fin n → k) :
    JetKernel n k a →ₗ[k] LinearMap.BilinForm k (Tan n k a) :=
  Submodule.liftQ (mCubeInMSq n k a)
    { toFun := fun f =>
        LinearMap.mk₂ k
          (fun v w => ∑ i : Fin n, ∑ j : Fin n,
            eval a (pderiv i (pderiv j f.1)) *
              v (cotMk n k a (y a i) (y_mem a i)) *
              w (cotMk n k a (y a j) (y_mem a j)))
          (fun v1 v2 w => by
            simp only [LinearMap.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
          (fun c v w => by
            simp only [LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring)
          (fun v w1 w2 => by
            simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
          (fun c v w => by
            simp only [LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring)
      map_add' := fun f g => by
        ext v w
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply, Submodule.coe_add, map_add,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext v w
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.mk₂_apply, SetLike.val_smul,
          Algebra.smul_def, algebraMap_eq, pderiv_mul, pderiv_C, mul_zero, add_zero,
          map_mul, eval_C, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change c * eval a (pderiv i (pderiv j f.1)) * v (cotMk n k a (y a i) (y_mem a i)) * w (cotMk n k a (y a j) (y_mem a j)) =
          c * (eval a (pderiv i (pderiv j f.1)) * v (cotMk n k a (y a i) (y_mem a i)) * w (cotMk n k a (y a j) (y_mem a j)))
        ring }
    (fun f hf => by
      ext v w
      change (∑ i : Fin n, ∑ j : Fin n,
        eval a (pderiv i (pderiv j f.1)) *
          v (cotMk n k a (y a i) (y_mem a i)) *
          w (cotMk n k a (y a j) (y_mem a j))) = 0
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hf' : (f.1 : MvPolynomial (Fin n) k) ∈ (maxIdeal n k a) ^ 3 := hf
      rw [eval_pderiv2_mem_cube a hf' i j]; ring)

private lemma hessianForm_apply (a : Fin n → k)
    (f : MvPolynomial (Fin n) k) (hf : f ∈ (maxIdeal n k a) ^ 2) (v w : Tan n k a) :
    hessianForm a (jetKerMk n k a f hf) v w =
      ∑ i : Fin n, ∑ j : Fin n,
        eval a (pderiv i (pderiv j f)) *
          v (cotMk n k a (y a i) (y_mem a i)) *
          w (cotMk n k a (y a j) (y_mem a j)) := rfl

private lemma hessianForm_isSymm (a : Fin n → k) (x : JetKernel n k a) :
    (hessianForm a x).IsSymm := by
  refine Submodule.Quotient.induction_on (mCubeInMSq n k a) x fun f => ?_
  refine ⟨fun v w => ?_⟩
  change (∑ i : Fin n, ∑ j : Fin n,
      eval a (pderiv i (pderiv j f.1)) *
        v (cotMk n k a (y a i) (y_mem a i)) *
        w (cotMk n k a (y a j) (y_mem a j))) =
    (∑ i : Fin n, ∑ j : Fin n,
      eval a (pderiv i (pderiv j f.1)) *
        w (cotMk n k a (y a i) (y_mem a i)) *
        v (cotMk n k a (y a j) (y_mem a j)))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_comm' j i f.1]; ring

private lemma hessianForm_mul (a : Fin n → k)
    (g h : MvPolynomial (Fin n) k) (hg : g ∈ maxIdeal n k a) (hh : h ∈ maxIdeal n k a)
    (v w : Tan n k a) :
    hessianForm a (jetKerMk n k a (g * h) (by rw [sq]; exact Ideal.mul_mem_mul hg hh)) v w =
      v (cotMk n k a g hg) * w (cotMk n k a h hh) +
      v (cotMk n k a h hh) * w (cotMk n k a g hg) := by
  rw [hessianForm_apply]
  have hg0 : eval a g = 0 := (mem_maxIdeal_iff a g).mp hg
  have hh0 : eval a h = 0 := (mem_maxIdeal_iff a h).mp hh
  have hp2 : ∀ i j : Fin n,
      eval a (pderiv i (pderiv j (g * h))) =
        eval a (pderiv i g) * eval a (pderiv j h) +
        eval a (pderiv i h) * eval a (pderiv j g) := by
    intro i j
    rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul]
    simp [map_add, map_mul, hg0, hh0]
    ring
  simp_rw [hp2, add_mul, Finset.sum_add_distrib]
  rw [cotMk_expand a g hg, cotMk_expand a h hh]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma hessianForm_eq_of_mul (h2 : (2 : k) ≠ 0) (a : Fin n → k)
    (H' : JetKernel n k a →ₗ[k] LinearMap.BilinForm k (Tan n k a))
    (hmul : ∀ (g h : MvPolynomial (Fin n) k) (hg : g ∈ maxIdeal n k a) (hh : h ∈ maxIdeal n k a)
      (v w : Tan n k a),
      H' (jetKerMk n k a (g * h) (by rw [sq]; exact Ideal.mul_mem_mul hg hh)) v w =
        v (cotMk n k a g hg) * w (cotMk n k a h hh) +
        v (cotMk n k a h hh) * w (cotMk n k a g hg)) :
    H' = hessianForm a := by
  ext x v w
  refine Submodule.Quotient.induction_on (mCubeInMSq n k a) x fun f => ?_
  change H' (jetKerMk n k a f.1 f.2) v w = hessianForm a (jetKerMk n k a f.1 f.2) v w
  rw [jetKerMk_expand h2 a f.1 f.2]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hmul (y a i) (y a j) (y_mem a i) (y_mem a j) v w,
    hessianForm_mul a (y a i) (y a j) (y_mem a i) (y_mem a j) v w]

private lemma hessianForm_injective (h2 : (2 : k) ≠ 0) (a : Fin n → k) :
    Function.Injective (hessianForm a) := by
  rw [injective_iff_map_eq_zero]
  intro x
  refine Submodule.Quotient.induction_on (mCubeInMSq n k a) x fun f hf => ?_
  have hvan : ∀ p q : Fin n, eval a (pderiv p (pderiv q f.1)) = 0 := by
    intro p q
    have h0 : (∑ i : Fin n, ∑ j : Fin n,
        eval a (pderiv i (pderiv j f.1)) *
          coordTan a p (cotMk n k a (y a i) (y_mem a i)) *
          coordTan a q (cotMk n k a (y a j) (y_mem a j))) = 0 := by
      have := congrArg (fun B : LinearMap.BilinForm k (Tan n k a) => B (coordTan a p) (coordTan a q)) hf
      exact this
    simp_rw [coordTan_y] at h0
    rw [Finset.sum_eq_single p] at h0
    · rw [Finset.sum_eq_single q] at h0
      · simpa using h0
      · intro j _ hjq; simp [hjq]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro i _ hip
      exact Finset.sum_eq_zero fun j _ => by simp [hip]
    · intro h; exact absurd (Finset.mem_univ p) h
  apply (Submodule.Quotient.mk_eq_zero (mCubeInMSq n k a)).mpr
  have ht := taylor2_at h2 a f.1
  have hf0 : eval a f.1 = 0 :=
    (mem_maxIdeal_iff a f.1).mp (Ideal.pow_le_self (by norm_num : (2 : ℕ) ≠ 0) f.2)
  have hf1 : ∀ i, eval a (pderiv i f.1) = 0 := eval_pderiv_mem_sq a f.2
  simp only [hf0, hf1, hvan, map_zero, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero] at ht
  exact ht

private lemma hessianForm_surjective_symm (h2 : (2 : k) ≠ 0) (a : Fin n → k)
    (B : LinearMap.BilinForm k (Tan n k a)) (hB : B.IsSymm) :
    ∃ x : JetKernel n k a, hessianForm a x = B := by
  have hmem_term : ∀ i j : Fin n, y a i * y a j ∈ (maxIdeal n k a) ^ 2 := fun i j => by
    rw [sq]; exact Ideal.mul_mem_mul (y_mem a i) (y_mem a j)
  let x : JetKernel n k a :=
    ∑ i : Fin n, ∑ j : Fin n,
      ((2⁻¹ : k) * B (coordTan a i) (coordTan a j)) • jetKerMk n k a (y a i * y a j) (hmem_term i j)
  refine ⟨x, ?_⟩
  ext v w
  have hv_exp : v = ∑ p : Fin n, v (cotMk n k a (y a p) (y_mem a p)) • coordTan a p := by
    apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on (mSqInM n k a) q fun g => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    change v (cotMk n k a g.1 g.2) =
      ∑ p : Fin n, v (cotMk n k a (y a p) (y_mem a p)) * coordTan a p (cotMk n k a g.1 g.2)
    conv_lhs => rw [cotMk_expand a g.1 g.2]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    change eval a (pderiv p g.1) * v (cotMk n k a (y a p) (y_mem a p)) =
      v (cotMk n k a (y a p) (y_mem a p)) * eval a (pderiv p g.1)
    ring
  have hw_exp : w = ∑ q : Fin n, w (cotMk n k a (y a q) (y_mem a q)) • coordTan a q := by
    apply LinearMap.ext; intro r
    refine Submodule.Quotient.induction_on (mSqInM n k a) r fun g => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    change w (cotMk n k a g.1 g.2) =
      ∑ q : Fin n, w (cotMk n k a (y a q) (y_mem a q)) * coordTan a q (cotMk n k a g.1 g.2)
    conv_lhs => rw [cotMk_expand a g.1 g.2]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    change eval a (pderiv q g.1) * w (cotMk n k a (y a q) (y_mem a q)) =
      w (cotMk n k a (y a q) (y_mem a q)) * eval a (pderiv q g.1)
    ring
  have hbasis : ∀ p q : Fin n, hessianForm a x (coordTan a p) (coordTan a q) = B (coordTan a p) (coordTan a q) := by
    intro p q
    simp only [x, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hterm : ∀ i j : Fin n,
        hessianForm a (jetKerMk n k a (y a i * y a j) (hmem_term i j)) (coordTan a p) (coordTan a q) =
          (if i = p then (1 : k) else 0) * (if j = q then 1 else 0) +
          (if j = p then 1 else 0) * (if i = q then 1 else 0) := by
      intro i j
      rw [hessianForm_mul a (y a i) (y a j) (y_mem a i) (y_mem a j),
        coordTan_y, coordTan_y, coordTan_y, coordTan_y]
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin n, ∑ j : Fin n,
        (2⁻¹ : k) * B (coordTan a i) (coordTan a j) *
          ((if i = p then (1 : k) else 0) * (if j = q then 1 else 0))) =
        (2⁻¹ : k) * B (coordTan a p) (coordTan a q) := by
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp
        · intro j _ hjq; simp [hjq]
        · intro h; exact absurd (Finset.mem_univ q) h
      · intro i _ hip; exact Finset.sum_eq_zero fun j _ => by simp [hip]
      · intro h; exact absurd (Finset.mem_univ p) h
    have hs2 : (∑ i : Fin n, ∑ j : Fin n,
        (2⁻¹ : k) * B (coordTan a i) (coordTan a j) *
          ((if j = p then (1 : k) else 0) * (if i = q then 1 else 0))) =
        (2⁻¹ : k) * B (coordTan a q) (coordTan a p) := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro j _ hjp; simp [hjp]
        · intro h; exact absurd (Finset.mem_univ p) h
      · intro i _ hiq; exact Finset.sum_eq_zero fun j _ => by simp [hiq]
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [hs1, hs2, hB.eq (coordTan a q) (coordTan a p)]
    field_simp [h2]; ring
  conv_lhs => rw [hv_exp, hw_exp]
  conv_rhs => rw [hv_exp, hw_exp]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbasis]

private lemma hessianForm_coord_inv (h2 : (2 : k) ≠ 0) (a : Fin n → k)
    (φ : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k)
    (hφ : (aeval a).comp φ.toAlgHom = aeval a)
    (f : MvPolynomial (Fin n) k) (hf : f ∈ (maxIdeal n k a) ^ 2) (v w : Tan n k a) :
    hessianForm a (jetKerMk n k a (φ f) (mapMaxIdealPow n k a φ hφ 2 hf)) v w =
      hessianForm a (jetKerMk n k a f hf)
        (v.comp (cotangentMap n k a φ hφ))
        (w.comp (cotangentMap n k a φ hφ)) := by
  let jetMap : JetKernel n k a →ₗ[k] JetKernel n k a :=
    Submodule.mapQ (mCubeInMSq n k a) (mCubeInMSq n k a)
      (LinearMap.codRestrict (((maxIdeal n k a) ^ 2).restrictScalars k)
        (φ.toLinearMap.comp (((maxIdeal n k a) ^ 2).restrictScalars k).subtype)
        (fun x => mapMaxIdealPow n k a φ hφ 2 x.2))
      (fun _ hx => mapMaxIdealPow n k a φ hφ 3 hx)
  let lhs : JetKernel n k a →ₗ[k] LinearMap.BilinForm k (Tan n k a) :=
    (hessianForm a).comp jetMap
  let rhs : JetKernel n k a →ₗ[k] LinearMap.BilinForm k (Tan n k a) :=
    { toFun := fun x =>
        LinearMap.mk₂ k
          (fun v' w' => hessianForm a x (v'.comp (cotangentMap n k a φ hφ)) (w'.comp (cotangentMap n k a φ hφ)))
          (fun v1 v2 w' => by simp [LinearMap.add_comp])
          (fun c v' w' => by simp [LinearMap.smul_comp])
          (fun v' w1 w2 => by simp [LinearMap.add_comp])
          (fun c v' w' => by simp [LinearMap.smul_comp])
      map_add' := fun x y => by ext v' w'; simp
      map_smul' := fun c x => by ext v' w'; simp }
  have hmul_eq : ∀ (g h : MvPolynomial (Fin n) k) (hg : g ∈ maxIdeal n k a) (hh : h ∈ maxIdeal n k a)
      (v' w' : Tan n k a),
      lhs (jetKerMk n k a (g * h) (by rw [sq]; exact Ideal.mul_mem_mul hg hh)) v' w' =
        rhs (jetKerMk n k a (g * h) (by rw [sq]; exact Ideal.mul_mem_mul hg hh)) v' w' := by
    intro g h hg hh v' w'
    have hφg : φ g ∈ maxIdeal n k a := by
      have hg1 : g ∈ (maxIdeal n k a) ^ 1 := by rw [pow_one]; exact hg
      have h := mapMaxIdealPow n k a φ hφ 1 hg1
      rwa [pow_one] at h
    have hφh : φ h ∈ maxIdeal n k a := by
      have hh1 : h ∈ (maxIdeal n k a) ^ 1 := by rw [pow_one]; exact hh
      have h := mapMaxIdealPow n k a φ hφ 1 hh1
      rwa [pow_one] at h
    have hLHS : lhs (jetKerMk n k a (g * h) (by rw [sq]; exact Ideal.mul_mem_mul hg hh)) v' w' =
        hessianForm a (jetKerMk n k a (φ g * φ h) (by rw [sq]; exact Ideal.mul_mem_mul hφg hφh)) v' w' := by
      have heq : jetMap (jetKerMk n k a (g * h) (by rw [sq]; exact Ideal.mul_mem_mul hg hh)) =
          jetKerMk n k a (φ g * φ h) (by rw [sq]; exact Ideal.mul_mem_mul hφg hφh) := by
        change Submodule.Quotient.mk (p := mCubeInMSq n k a) ⟨φ (g * h), _⟩ =
          Submodule.Quotient.mk (p := mCubeInMSq n k a) ⟨φ g * φ h, _⟩
        congr 1; apply Subtype.ext; exact map_mul φ g h
      exact congrArg (fun x => hessianForm a x v' w') heq
    rw [hLHS, hessianForm_mul a (φ g) (φ h) hφg hφh v' w']
    change _ = hessianForm a (jetKerMk n k a (g * h) (by rw [sq]; exact Ideal.mul_mem_mul hg hh))
      (v'.comp (cotangentMap n k a φ hφ)) (w'.comp (cotangentMap n k a φ hφ))
    rw [hessianForm_mul a g h hg hh]
    rfl
  have hlhs_rhs : lhs = rhs := by
    ext x v' w'
    refine Submodule.Quotient.induction_on (mCubeInMSq n k a) x fun p => ?_
    change lhs (jetKerMk n k a p.1 p.2) v' w' = rhs (jetKerMk n k a p.1 p.2) v' w'
    rw [jetKerMk_expand h2 a p.1 p.2]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hmul_eq (y a i) (y a j) (y_mem a i) (y_mem a j) v' w']
  exact congrArg (fun F : JetKernel n k a →ₗ[k] LinearMap.BilinForm k (Tan n k a) =>
    F (jetKerMk n k a f hf) v w) hlhs_rhs

end Helpers

end OMA.P_mo_245695

theorem OMA.solution : type_of% @OMA.S_mo_245695.main := by
  intro k _ h2 n a
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x
      refine Submodule.Quotient.induction_on (OMA.S_mo_245695.mCubeInMSq n k a) x fun f hf => ?_
      apply (Submodule.Quotient.mk_eq_zero (OMA.S_mo_245695.mCubeInMSq n k a)).mpr
      have hf' : (Submodule.Quotient.mk (p := ((OMA.S_mo_245695.maxIdeal n k a) ^ 3).restrictScalars k) f.1) = 0 := hf
      exact (Submodule.Quotient.mk_eq_zero (((OMA.S_mo_245695.maxIdeal n k a) ^ 3).restrictScalars k)).mp hf'
    · intro x
      refine Submodule.Quotient.induction_on (((OMA.S_mo_245695.maxIdeal n k a) ^ 2).restrictScalars k) x fun f => ?_
      exact ⟨Submodule.Quotient.mk f, rfl⟩
    · ext x
      refine Submodule.Quotient.induction_on (((OMA.S_mo_245695.maxIdeal n k a) ^ 3).restrictScalars k) x fun f => ?_
      constructor
      · intro hx
        have hf2 : f ∈ (OMA.S_mo_245695.maxIdeal n k a) ^ 2 :=
          (Submodule.Quotient.mk_eq_zero (((OMA.S_mo_245695.maxIdeal n k a) ^ 2).restrictScalars k)).mp hx
        exact ⟨OMA.S_mo_245695.jetKerMk n k a f hf2, rfl⟩
      · rintro ⟨y, hy⟩
        revert hy
        refine Submodule.Quotient.induction_on (OMA.S_mo_245695.mCubeInMSq n k a) y fun g hg => ?_
        have hfg : f - g.1 ∈ (OMA.S_mo_245695.maxIdeal n k a) ^ 3 :=
          (Submodule.Quotient.eq (((OMA.S_mo_245695.maxIdeal n k a) ^ 3).restrictScalars k)).mp hg.symm
        have hf2 : f ∈ (OMA.S_mo_245695.maxIdeal n k a) ^ 2 := by
          have hsub : f - g.1 ∈ (OMA.S_mo_245695.maxIdeal n k a) ^ 2 :=
            Ideal.pow_le_pow_right (by norm_num : (2 : ℕ) ≤ 3) hfg
          have := Ideal.add_mem _ hsub g.2
          simpa using this
        exact (Submodule.Quotient.mk_eq_zero (((OMA.S_mo_245695.maxIdeal n k a) ^ 2).restrictScalars k)).mpr hf2
  · intro f
    constructor
    · intro hf
      exact ⟨(OMA.P_mo_245695.mem_maxIdeal_iff a f).mp (Ideal.pow_le_self (by norm_num : (2 : ℕ) ≠ 0) hf),
        OMA.P_mo_245695.eval_pderiv_mem_sq a hf⟩
    · rintro ⟨hf0, hf1⟩
      have ht := OMA.P_mo_245695.taylor1_at a f
      simpa [hf0, hf1] using ht
  · refine ⟨OMA.P_mo_245695.hessianForm a, ?_, ?_⟩
    · refine ⟨OMA.P_mo_245695.hessianForm_isSymm a,
        OMA.P_mo_245695.hessianForm_mul a,
        OMA.P_mo_245695.hessianForm_injective h2 a,
        OMA.P_mo_245695.hessianForm_surjective_symm h2 a,
        OMA.P_mo_245695.hessianForm_apply a,
        OMA.P_mo_245695.hessianForm_coord_inv h2 a⟩
    · intro H' hH'
      exact OMA.P_mo_245695.hessianForm_eq_of_mul h2 a H' hH'.2.1
