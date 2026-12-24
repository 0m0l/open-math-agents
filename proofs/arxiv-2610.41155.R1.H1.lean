import OMAReductions.R_arxiv_2610_41155_R1

-- Step arxiv-2610.41155.R1.H1: hypothesis H1 of reduction arxiv-2610.41155.R1
-- Credit: @Apolynoid

section Helpers

open Polynomial Finset

private def ctri (n : ℕ) : ℕ := n * (n - 1) / 2

private lemma ctri_zero : ctri 0 = 0 := rfl

private lemma ctri_one : ctri 1 = 0 := rfl

private lemma two_mul_ctri (n : ℕ) : 2 * ctri n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold ctri at ih ⊢
    have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with
      | zero => simp
      | succ k => simp; ring
    rw [Nat.add_sub_cancel, hmul, ← ih]
    omega

private lemma ctri_succ (n : ℕ) : ctri (n + 1) = ctri n + n := by
  have h1 := two_mul_ctri (n + 1)
  rw [Nat.add_sub_cancel] at h1
  have h0 := two_mul_ctri n
  have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => simp
    | succ k => simp; ring
  omega

private lemma ctri_le_sum {S : Finset ℕ} : ctri S.card ≤ ∑ i ∈ S, i := by
  suffices h : ∀ k : ℕ, ∀ S : Finset ℕ, S.card = k → ctri k ≤ ∑ i ∈ S, i from
    h S.card S rfl
  intro k
  induction k with
  | zero =>
    intro S hS
    simp [Finset.card_eq_zero.mp hS, ctri_zero]
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hcard_erase : (S.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hS]
      omega
    have ih_erase := ih (S.erase m) hcard_erase
    have hsub : S ⊆ Finset.range (m + 1) := by
      intro x hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S x hx))
    have hm_ge : k ≤ m := by
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_range, hS] at hcard_le
      omega
    have hsum := Finset.add_sum_erase S (fun i => i) hm_mem
    rw [ctri_succ, ← hsum]
    omega

private noncomputable def qint (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range n, X ^ k

private lemma qint_zero : qint 0 = 0 := by simp [qint]

private lemma qint_one : qint 1 = 1 := by simp [qint]

private lemma qint_succ (n : ℕ) : qint (n + 1) = qint n + X ^ n := by
  simp [qint, Finset.sum_range_succ]

private lemma qint_add (a m : ℕ) : qint (a + m) = qint a + X ^ a * qint m := by
  induction m with
  | zero => simp [qint_zero]
  | succ m ih =>
    rw [← add_assoc, qint_succ, ih, qint_succ, mul_add, pow_add]
    ring

private lemma qint_sub {a b : ℕ} (h : a ≤ b) : qint b - qint a = X ^ a * qint (b - a) := by
  have hb : b = a + (b - a) := by omega
  conv_lhs => rw [hb, qint_add]
  ring

private lemma qint_eval_one (n : ℕ) : (qint n).eval 1 = (n : ℤ) := by
  simp [qint]

private noncomputable def qfact (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, qint (j + 1)

private lemma qfact_zero : qfact 0 = 1 := by simp [qfact]

private lemma qfact_succ (n : ℕ) : qfact (n + 1) = qfact n * qint (n + 1) := by
  simp [qfact, Finset.prod_range_succ]

private lemma qfact_eval_one (n : ℕ) : (qfact n).eval 1 = (Nat.factorial n : ℤ) := by
  induction n with
  | zero => simp [qfact_zero]
  | succ n ih =>
    rw [qfact_succ, Polynomial.eval_mul, ih, qint_eval_one, Nat.factorial_succ]
    push_cast
    ring

private lemma qfact_ne_zero (n : ℕ) : qfact n ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval (1 : ℤ)) h
  rw [qfact_eval_one, Polynomial.eval_zero] at hev
  have hpos : (0 : ℤ) < (Nat.factorial n : ℤ) := by exact_mod_cast Nat.factorial_pos n
  omega

private noncomputable def qbinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qbinom n (k + 1) + X ^ (n - k) * qbinom n k

private lemma qbinom_zero_right (n : ℕ) : qbinom n 0 = 1 := by
  cases n <;> rfl

private lemma qbinom_zero_left (k : ℕ) : qbinom 0 (k + 1) = 0 := rfl

private lemma qbinom_succ_succ (n k : ℕ) :
    qbinom (n + 1) (k + 1) = qbinom n (k + 1) + X ^ (n - k) * qbinom n k := rfl

private lemma qbinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → qbinom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [qbinom_succ_succ, qbinom_eq_zero_of_lt (by omega), qbinom_eq_zero_of_lt (by omega)]
    simp

private lemma qbinom_self : ∀ n : ℕ, qbinom n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [qbinom_succ_succ, qbinom_eq_zero_of_lt (by omega), qbinom_self n]
    simp

private lemma coeff_nonneg_add {p q : Polynomial ℤ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m) : ∀ m, 0 ≤ (p + q).coeff m := by
  intro m
  rw [Polynomial.coeff_add]
  exact add_nonneg (hp m) (hq m)

private lemma coeff_nonneg_mul {p q : Polynomial ℤ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m) : ∀ m, 0 ≤ (p * q).coeff m := by
  intro m
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private lemma coeff_nonneg_X_pow (d : ℕ) (m : ℕ) : 0 ≤ ((X : Polynomial ℤ) ^ d).coeff m := by
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

private lemma coeff_nonneg_X_pow_mul {p : Polynomial ℤ} (d : ℕ)
    (hp : ∀ m, 0 ≤ p.coeff m) : ∀ m, 0 ≤ (X ^ d * p).coeff m :=
  coeff_nonneg_mul (coeff_nonneg_X_pow d) hp

private lemma coeff_nonneg_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, ∀ m, 0 ≤ (f i).coeff m) : ∀ m, 0 ≤ (∑ i ∈ s, f i).coeff m := by
  intro m
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun i hi => hf i hi m

private lemma qbinom_nonneg : ∀ (n k m : ℕ), 0 ≤ (qbinom n k).coeff m
  | n, 0, m => by
    rw [qbinom_zero_right, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | 0, k + 1, m => by simp [qbinom_zero_left]
  | n + 1, k + 1, m => by
    rw [qbinom_succ_succ]
    exact coeff_nonneg_add (qbinom_nonneg n (k + 1))
      (coeff_nonneg_X_pow_mul (n - k) (qbinom_nonneg n k)) m

private lemma qbinom_mul_qfact :
    ∀ {n k : ℕ}, k ≤ n → qbinom n k * qfact k * qfact (n - k) = qfact n
  | n, 0, _ => by simp [qbinom_zero_right, qfact_zero]
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn
      simp [qbinom_self, qfact_zero]
    · have hk_lt : k + 1 ≤ n := by omega
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      rw [qbinom_succ_succ, add_mul, add_mul]
      have t1 : qbinom n (k + 1) * qfact (k + 1) * qfact (n + 1 - (k + 1)) =
          qfact n * qint (n - k) := by
        rw [show n + 1 - (k + 1) = n - k by omega, hnk, qfact_succ (n - (k + 1)),
          ← mul_assoc, qbinom_mul_qfact hk_lt]
      have t2 : X ^ (n - k) * qbinom n k * qfact (k + 1) * qfact (n + 1 - (k + 1)) =
          qfact n * (X ^ (n - k) * qint (k + 1)) := by
        rw [show n + 1 - (k + 1) = n - k by omega, qfact_succ k]
        calc
          X ^ (n - k) * qbinom n k * (qfact k * qint (k + 1)) * qfact (n - k)
            = (qbinom n k * qfact k * qfact (n - k)) * (X ^ (n - k) * qint (k + 1)) := by ring
          _ = qfact n * (X ^ (n - k) * qint (k + 1)) := by rw [qbinom_mul_qfact (by omega)]
      rw [t1, t2, ← mul_add, ← qint_add (n - k) (k + 1), show n - k + (k + 1) = n + 1 by omega,
        qfact_succ]

private lemma qbinom_symm {n k : ℕ} (hk : k ≤ n) : qbinom n (n - k) = qbinom n k := by
  have hden : qfact k * qfact (n - k) ≠ 0 := mul_ne_zero (qfact_ne_zero k) (qfact_ne_zero (n - k))
  apply mul_right_cancel₀ hden
  calc
    qbinom n (n - k) * (qfact k * qfact (n - k))
      = qbinom n (n - k) * qfact (n - k) * qfact (n - (n - k)) := by
          rw [show n - (n - k) = k by omega]; ring
    _ = qfact n := qbinom_mul_qfact (Nat.sub_le n k)
    _ = qbinom n k * qfact k * qfact (n - k) := (qbinom_mul_qfact hk).symm
    _ = qbinom n k * (qfact k * qfact (n - k)) := by ring

private lemma qbinom_pascal_left (n k : ℕ) :
    qbinom (n + 1) (k + 1) = X ^ (k + 1) * qbinom n (k + 1) + qbinom n k := by
  by_cases hlt : n < k
  · rw [qbinom_eq_zero_of_lt (by omega), qbinom_eq_zero_of_lt (by omega),
      qbinom_eq_zero_of_lt hlt]
    simp
  by_cases heq : k = n
  · subst heq
    rw [qbinom_self, qbinom_eq_zero_of_lt (by omega), qbinom_self]
    simp
  have hkle : k + 1 ≤ n := by omega
  have hden : qfact (k + 1) * qfact (n - k) ≠ 0 :=
    mul_ne_zero (qfact_ne_zero (k + 1)) (qfact_ne_zero (n - k))
  apply mul_right_cancel₀ hden
  have hLHS : qbinom (n + 1) (k + 1) * (qfact (k + 1) * qfact (n - k)) = qfact (n + 1) := by
    rw [← mul_assoc, show n - k = n + 1 - (k + 1) by omega]
    exact qbinom_mul_qfact (by omega)
  have hR1 : X ^ (k + 1) * qbinom n (k + 1) * (qfact (k + 1) * qfact (n - k)) =
      qfact n * (X ^ (k + 1) * qint (n - k)) := by
    rw [show n - k = (n - (k + 1)) + 1 by omega, qfact_succ (n - (k + 1))]
    calc
      X ^ (k + 1) * qbinom n (k + 1) * (qfact (k + 1) * (qfact (n - (k + 1)) * qint (n - (k + 1) + 1)))
        = (qbinom n (k + 1) * qfact (k + 1) * qfact (n - (k + 1))) *
            (X ^ (k + 1) * qint (n - (k + 1) + 1)) := by ring
      _ = qfact n * (X ^ (k + 1) * qint (n - (k + 1) + 1)) := by rw [qbinom_mul_qfact hkle]
  have hR2 : qbinom n k * (qfact (k + 1) * qfact (n - k)) = qfact n * qint (k + 1) := by
    rw [qfact_succ k]
    calc
      qbinom n k * (qfact k * qint (k + 1) * qfact (n - k))
        = (qbinom n k * qfact k * qfact (n - k)) * qint (k + 1) := by ring
      _ = qfact n * qint (k + 1) := by rw [qbinom_mul_qfact (by omega)]
  rw [hLHS, add_mul, hR1, hR2, ← mul_add, add_comm (X ^ (k + 1) * qint (n - k)),
    ← qint_add (k + 1) (n - k), show k + 1 + (n - k) = n + 1 by omega, qfact_succ]

private lemma qbinom_mul_trinomial {n a b : ℕ} (h : a + b ≤ n) :
    qbinom n a * qbinom (n - a) b = qbinom n (a + b) * qbinom (a + b) a := by
  have hden : qfact a * qfact b * qfact (n - (a + b)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (qfact_ne_zero a) (qfact_ne_zero b)) (qfact_ne_zero (n - (a + b)))
  apply mul_right_cancel₀ hden
  have h1 : qbinom (a + b) a * qfact a * qfact b = qfact (a + b) := by
    simpa [show a + b - a = b by omega] using qbinom_mul_qfact (n := a + b) (k := a) (by omega)
  calc
    qbinom n a * qbinom (n - a) b * (qfact a * qfact b * qfact (n - (a + b)))
      = (qbinom n a * qfact a) * (qbinom (n - a) b * qfact b * qfact ((n - a) - b)) := by
          rw [show (n - a) - b = n - (a + b) by omega]; ring
    _ = qbinom n a * qfact a * qfact (n - a) := by rw [qbinom_mul_qfact (by omega)]
    _ = qfact n := qbinom_mul_qfact (by omega)
    _ = qbinom n (a + b) * qfact (a + b) * qfact (n - (a + b)) := (qbinom_mul_qfact h).symm
    _ = qbinom n (a + b) * (qbinom (a + b) a * qfact a * qfact b) * qfact (n - (a + b)) := by rw [h1]
    _ = qbinom n (a + b) * qbinom (a + b) a * (qfact a * qfact b * qfact (n - (a + b))) := by ring

private lemma qbinom_subset_sum : ∀ (n k : ℕ),
    qbinom n k = ∑ S ∈ (Finset.range n).powersetCard k, X ^ ((∑ i ∈ S, i) - ctri k)
  | n, 0 => by
    simp [qbinom_zero_right, ctri_zero]
  | 0, k + 1 => by
    rw [qbinom_zero_left]
    symm
    refine Finset.sum_eq_zero fun S hS => ?_
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    rw [Finset.subset_empty.mp hsub, Finset.card_empty] at hcard
    omega
  | n + 1, k + 1 => by
    rw [qbinom_succ_succ, qbinom_subset_sum n (k + 1), qbinom_subset_sum n k,
      Finset.range_add_one, Finset.powersetCard_succ_insert Finset.notMem_range_self]
    have hdisj : Disjoint ((Finset.range n).powersetCard (k + 1))
        (((Finset.range n).powersetCard k).image (insert n)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powersetCard] at hS1
      rw [Finset.mem_image] at hS2
      obtain ⟨T, _, rfl⟩ := hS2
      exact Finset.notMem_range_self (hS1.1 (Finset.mem_insert_self n T))
    rw [Finset.sum_union hdisj]
    congr 1
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hSsub := (Finset.mem_powersetCard.mp hS).1
      have hnS : n ∉ S := fun h => Finset.notMem_range_self (hSsub h)
      have hkn : k ≤ n := by
        simpa [hScard] using Finset.card_le_card hSsub
      have hge : ctri k ≤ ∑ i ∈ S, i := hScard ▸ ctri_le_sum
      have hexp : (n - k) + (∑ i ∈ S, i - ctri k) = (n + ∑ i ∈ S, i) - (ctri k + k) := by
        zify [hkn, hge, show ctri k + k ≤ n + ∑ i ∈ S, i by omega]
        ring
      rw [Finset.sum_insert hnS, ctri_succ, ← pow_add, hexp]
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : n ∉ S₁ := fun h => Finset.notMem_range_self ((Finset.mem_powersetCard.mp hS₁).1 h)
      have h2 : n ∉ S₂ := fun h => Finset.notMem_range_self ((Finset.mem_powersetCard.mp hS₂).1 h)
      have := congrArg (fun s : Finset ℕ => s.erase n) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this

private lemma coeff_nonneg_comp_X_add_one {p : Polynomial ℤ} (hp : ∀ k, 0 ≤ p.coeff k) :
    ∀ k, 0 ≤ (p.comp (X + 1)).coeff k := by
  rw [Polynomial.comp_eq_sum_left]
  refine coeff_nonneg_sum p.support (fun i => Polynomial.C (p.coeff i) * (X + 1) ^ i) ?_
  intro i _
  have hC : ∀ m, 0 ≤ (Polynomial.C (p.coeff i)).coeff m := by
    intro m
    rw [Polynomial.coeff_C]
    split_ifs
    · exact hp i
    · exact le_rfl
  have hXp1 : ∀ n m, 0 ≤ ((X + 1 : Polynomial ℤ) ^ n).coeff m := by
    intro n
    induction n with
    | zero => intro m; simp [Polynomial.coeff_one]; split_ifs <;> norm_num
    | succ n ihn =>
      intro m
      rw [pow_succ']
      exact coeff_nonneg_mul (fun t => by rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]; split_ifs <;> norm_num) ihn m
  exact coeff_nonneg_mul hC (hXp1 i)

/-! ### Module 5: `W`, subset sums, two-column `hlP` formula, Pieri rule, and `OMA.solution` -/

private noncomputable def W {K : Type*} [Field K] {n : ℕ} (y : Fin n → K) (u : K)
    (U V : Finset (Fin n)) : K :=
  ∏ p ∈ U, ∏ q ∈ V, (y p - u * y q) / (y p - y q)

private lemma W_empty_left {K : Type*} [Field K] {n : ℕ} (y : Fin n → K) (u : K)
    (V : Finset (Fin n)) : W y u ∅ V = 1 := by
  simp [W]

private lemma W_empty_right {K : Type*} [Field K] {n : ℕ} (y : Fin n → K) (u : K)
    (U : Finset (Fin n)) : W y u U ∅ = 1 := by
  simp [W]

private lemma W_singleton_left {K : Type*} [Field K] {n : ℕ} (y : Fin n → K) (u : K)
    (r : Fin n) (V : Finset (Fin n)) :
    W y u {r} V = ∏ q ∈ V, (y r - u * y q) / (y r - y q) := by
  simp [W]

private lemma W_union_left {K : Type*} [Field K] {n : ℕ} (y : Fin n → K) (u : K)
    {U₁ U₂ V : Finset (Fin n)} (hdisj : Disjoint U₁ U₂) :
    W y u (U₁ ∪ U₂) V = W y u U₁ V * W y u U₂ V := by
  unfold W
  exact Finset.prod_union hdisj

private lemma W_union_right {K : Type*} [Field K] {n : ℕ} (y : Fin n → K) (u : K)
    {U V₁ V₂ : Finset (Fin n)} (hdisj : Disjoint V₁ V₂) :
    W y u U (V₁ ∪ V₂) = W y u U V₁ * W y u U V₂ := by
  unfold W
  simp_rw [Finset.prod_union hdisj, Finset.prod_mul_distrib]

private lemma W_eq_one_of_u_one {K : Type*} [Field K] {n : ℕ} {y : Fin n → K}
    (hy : Function.Injective y) {U V : Finset (Fin n)} (hdisj : Disjoint U V) :
    W y 1 U V = 1 := by
  unfold W
  refine Finset.prod_eq_one fun p hp => Finset.prod_eq_one fun q hq => ?_
  have hne : y p - y q ≠ 0 := by
    intro h0
    have hpq : p = q := hy (sub_eq_zero.mp h0)
    subst hpq
    exact Finset.disjoint_left.mp hdisj hp hq
  simp [one_mul, div_self hne]

private lemma W_map_emb {K : Type*} [Field K] {m n : ℕ} (y : Fin n → K) (u : K)
    (e : Fin m ↪ Fin n) (U V : Finset (Fin m)) :
    W (y ∘ e) u U V = W y u (U.map e) (V.map e) := by
  unfold W
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Finset.prod_map]
  rfl

private noncomputable def qfactEval {K : Type*} [Field K] (m : ℕ) (u : K) : K :=
  ∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1), u ^ k

private lemma qfactEval_zero {K : Type*} [Field K] (u : K) : qfactEval 0 u = 1 := by
  simp [qfactEval]

private lemma qfactEval_one {K : Type*} [Field K] (u : K) : qfactEval 1 u = 1 := by
  simp [qfactEval]

private lemma qfactEval_succ {K : Type*} [Field K] (m : ℕ) (u : K) :
    qfactEval (m + 1) u = qfactEval m u * ∑ k ∈ Finset.range (m + 1), u ^ k := by
  simp [qfactEval, Finset.prod_range_succ]

private lemma qfactEval_ne_zero_of_le {K : Type*} [Field K] {m n : ℕ} {u : K}
    (hmn : m ≤ n) (hn : qfactEval n u ≠ 0) : qfactEval m u ≠ 0 := by
  unfold qfactEval at hn ⊢
  intro hm
  apply hn
  refine Finset.prod_eq_zero_iff.mpr ?_
  obtain ⟨j, hj, hzj⟩ := Finset.prod_eq_zero_iff.mp hm
  exact ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hmn), hzj⟩

private lemma qint_eval₂_eq {K : Type*} [Field K] (m : ℕ) (u : K) :
    (qint m).eval₂ (Int.castRingHom K) u = ∑ k ∈ Finset.range m, u ^ k := by
  unfold qint
  simp [Polynomial.eval₂_finsetSum]

private lemma qfact_eval₂_eq {K : Type*} [Field K] (m : ℕ) (u : K) :
    (qfact m).eval₂ (Int.castRingHom K) u = qfactEval m u := by
  induction m with
  | zero => simp [qfact_zero, qfactEval_zero]
  | succ m ih =>
    rw [qfact_succ, Polynomial.eval₂_mul, ih, qint_eval₂_eq, qfactEval_succ]

private noncomputable def sdiffOrderEmb {n a b : ℕ} (hab : a + b = n)
    (I : Finset (Fin n)) : Fin b ↪ Fin n :=
  if h : (Finset.univ \ I).card = b then ((Finset.univ \ I).orderEmbOfFin h).toEmbedding
  else ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩

private lemma sdiffOrderEmb_eq {n a b : ℕ} (hab : a + b = n)
    {I : Finset (Fin n)} (hI : I.card = a) :
    let hc : (Finset.univ \ I).card = b := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI]
      omega
    sdiffOrderEmb hab I = ((Finset.univ \ I).orderEmbOfFin hc).toEmbedding := by
  intro hc
  unfold sdiffOrderEmb
  exact dif_pos hc

private lemma perm_split_sum_block {K : Type*} [Field K] {a b n : ℕ} (hab : a + b = n)
    (y : Fin n → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (u : K) (g₁ : Finset (Fin n) → K) (g₂ : (Fin b → Fin n) → K) :
    (∑ σ : Equiv.Perm (Fin n),
      g₁ (Finset.univ.image fun i : Fin a => σ (finCongr hab (Fin.castAdd b i))) *
        g₂ (fun j : Fin b => σ (finCongr hab (Fin.natAdd a j))) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (σ i) - u * y (σ j)) / (y (σ i) - y (σ j))) =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        g₁ I * W y u I (Finset.univ \ I) * qfactEval a u *
          ∑ σ₂ : Equiv.Perm (Fin b),
            g₂ (fun j : Fin b => sdiffOrderEmb hab I (σ₂ j)) *
              ∏ i : Fin b, ∏ j ∈ Finset.univ.filter (fun j : Fin b => i < j),
                (y (sdiffOrderEmb hab I (σ₂ i)) - u * y (sdiffOrderEmb hab I (σ₂ j))) /
                  (y (sdiffOrderEmb hab I (σ₂ i)) - y (sdiffOrderEmb hab I (σ₂ j))) := by
  classical
  let c : Fin (a + b) ≃ Fin n := finCongr hab
  let leftSet : Equiv.Perm (Fin n) → Finset (Fin n) :=
    fun σ => Finset.univ.image fun i : Fin a => σ (c (Fin.castAdd b i))
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      leftSet σ ∈ (Finset.univ : Finset (Fin n)).powersetCard a := by
    intro σ _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => by
      have hv := congrArg Fin.val (c.injective (σ.injective h))
      exact Fin.ext (by simpa using hv)),
      Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIcard : I.card = a := (Finset.mem_powersetCard.mp hI).2
  have hc : (Finset.univ \ I).card = b := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIcard]
    omega
  let e₁ : Fin a ≃ {x : Fin n // x ∈ I} := (I.orderIsoOfFin hIcard).toEquiv
  let e₂ : Fin b ≃ {x : Fin n // x ∉ I} :=
    ((Finset.univ \ I).orderIsoOfFin hc).toEquiv.trans
      (Equiv.subtypeEquivRight (by intro x; simp))
  let ψ : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) → Equiv.Perm (Fin n) := fun p =>
    c.symm.trans (finSumFinEquiv.symm.trans ((Equiv.sumCongr p.1 p.2).trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ I)))))
  have hψ_cast : ∀ p (i : Fin a), ψ p (c (Fin.castAdd b i)) = (e₁ (p.1 i)).1 := by
    intro p i
    simp [ψ, finSumFinEquiv_symm_apply_castAdd]
  have hψ_nat : ∀ p (j : Fin b), ψ p (c (Fin.natAdd a j)) = (e₂ (p.2 j)).1 := by
    intro p j
    simp [ψ, finSumFinEquiv_symm_apply_natAdd]
  have hψ_inj : Function.Injective ψ := by
    intro p q hpq
    have h1 : p.1 = q.1 := by
      ext i
      have hval := congrArg (fun τ : Equiv.Perm (Fin n) => τ (c (Fin.castAdd b i))) hpq
      rw [hψ_cast, hψ_cast] at hval
      exact congrArg Fin.val (e₁.injective (Subtype.ext hval))
    have h2 : p.2 = q.2 := by
      ext j
      have hval := congrArg (fun τ : Equiv.Perm (Fin n) => τ (c (Fin.natAdd a j))) hpq
      rw [hψ_nat, hψ_nat] at hval
      exact congrArg Fin.val (e₂.injective (Subtype.ext hval))
    exact Prod.ext h1 h2
  have hfib : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => leftSet σ = I),
      g₁ (leftSet σ) * g₂ (fun j : Fin b => σ (c (Fin.natAdd a j))) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (y (σ i) - u * y (σ j)) / (y (σ i) - y (σ j))) =
      ∑ p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b),
        g₁ I * g₂ (fun j : Fin b => (e₂ (p.2 j)).1) *
          (W y u I (Finset.univ \ I) *
            (∏ i : Fin a, ∏ j ∈ Finset.univ.filter (fun j : Fin a => i < j),
              (y (e₁ (p.1 i)).1 - u * y (e₁ (p.1 j)).1) / (y (e₁ (p.1 i)).1 - y (e₁ (p.1 j)).1)) *
            (∏ i : Fin b, ∏ j ∈ Finset.univ.filter (fun j : Fin b => i < j),
              (y (e₂ (p.2 i)).1 - u * y (e₂ (p.2 j)).1) / (y (e₂ (p.2 i)).1 - y (e₂ (p.2 j)).1))) := by
    symm
    refine Finset.sum_bij (fun p _ => ψ p) ?_ (fun p _ q _ h => hψ_inj h) ?_ ?_
    · intro p _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext x
      simp only [leftSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        rw [hψ_cast]
        exact (e₁ (p.1 i)).2
      · intro hx
        refine ⟨p.1.symm (e₁.symm ⟨x, hx⟩), ?_⟩
        rw [hψ_cast]
        simp
    · intro σ hσ
      have hleft : leftSet σ = I := (Finset.mem_filter.mp hσ).2
      have hmemI : ∀ i : Fin a, σ (c (Fin.castAdd b i)) ∈ I := by
        intro i
        rw [← hleft]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hnotmemI : ∀ j : Fin b, σ (c (Fin.natAdd a j)) ∉ I := by
        intro j hmem
        rw [← hleft] at hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        have hinj := c.injective (σ.injective hi)
        have hlt := (Fin.castAdd b i).isLt
        have hval := congrArg Fin.val hinj
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      let f₁ : Fin a → Fin a := fun i => e₁.symm ⟨σ (c (Fin.castAdd b i)), hmemI i⟩
      have hf₁ : Function.Injective f₁ := fun i₁ i₂ h => by
        have hsub := congrArg Subtype.val (e₁.symm.injective h)
        have hv := congrArg Fin.val (c.injective (σ.injective hsub))
        exact Fin.ext (by simpa using hv)
      let p₁ : Equiv.Perm (Fin a) := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁)
      let f₂ : Fin b → Fin b := fun j => e₂.symm ⟨σ (c (Fin.natAdd a j)), hnotmemI j⟩
      have hf₂ : Function.Injective f₂ := fun j₁ j₂ h => by
        have hsub := congrArg Subtype.val (e₂.symm.injective h)
        have hv := congrArg Fin.val (c.injective (σ.injective hsub))
        exact Fin.ext (by simpa using hv)
      let p₂ : Equiv.Perm (Fin b) := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂)
      refine ⟨(p₁, p₂), Finset.mem_univ _, ?_⟩
      ext k
      rcases finSumFinEquiv.surjective (c.symm k) with ⟨s, hs⟩
      have hk : k = c (finSumFinEquiv s) := by
        rw [hs, Equiv.apply_symm_apply]
      rw [hk]
      cases s with
      | inl i =>
        rw [finSumFinEquiv_apply_left, hψ_cast]
        simp [p₁, f₁]
      | inr j =>
        rw [finSumFinEquiv_apply_right, hψ_nat]
        simp [p₂, f₂]
    · intro p _
      have hleft_p : leftSet (ψ p) = I := by
        ext x
        simp only [leftSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          rw [hψ_cast]
          exact (e₁ (p.1 i)).2
        · intro hx
          refine ⟨p.1.symm (e₁.symm ⟨x, hx⟩), ?_⟩
          rw [hψ_cast]
          simp
      have hnat_p : (fun j : Fin b => ψ p (c (Fin.natAdd a j))) = fun j => (e₂ (p.2 j)).1 :=
        funext fun j => hψ_nat p j
      rw [hleft_p, hnat_p]
      congr 1
      let T : Fin n → Fin n → K := fun x z => (y x - u * y z) / (y x - y z)
      change (W y u I (Finset.univ \ I) *
          (∏ i : Fin a, ∏ j ∈ Finset.univ.filter (fun j : Fin a => i < j),
            T (e₁ (p.1 i)).1 (e₁ (p.1 j)).1) *
          (∏ i : Fin b, ∏ j ∈ Finset.univ.filter (fun j : Fin b => i < j),
            T (e₂ (p.2 i)).1 (e₂ (p.2 j)).1)) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), T (ψ p i) (ψ p j)
      have hprod_filt :
          (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), T (ψ p i) (ψ p j)) =
            ∏ i : Fin (a + b), ∏ j : Fin (a + b),
              if i < j then T (ψ p (c i)) (ψ p (c j)) else 1 := by
        rw [← Equiv.prod_comp c]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_filter, ← Equiv.prod_comp c]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hlt : c i < c j ↔ i < j := by
          change (c i).val < (c j).val ↔ i.val < j.val
          simp [c]
        simp only [hlt]
      rw [hprod_filt, ← Equiv.prod_comp (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)),
        Fintype.prod_sum_type]
      simp_rw [← Equiv.prod_comp (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)),
        Fintype.prod_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        hψ_cast, hψ_nat]
      have h11 : (∏ i : Fin a, ∏ j : Fin a,
          if Fin.castAdd b i < Fin.castAdd b j then T (e₁ (p.1 i)).1 (e₁ (p.1 j)).1 else 1) =
          ∏ i : Fin a, ∏ j ∈ Finset.univ.filter (fun j : Fin a => i < j),
            T (e₁ (p.1 i)).1 (e₁ (p.1 j)).1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hlt : Fin.castAdd b i < Fin.castAdd b j ↔ i < j := by
          change (Fin.castAdd b i).val < (Fin.castAdd b j).val ↔ i.val < j.val
          simp
        simp only [hlt]
      have h12 : (∏ i : Fin a, ∏ j : Fin b,
          if Fin.castAdd b i < Fin.natAdd a j then T (e₁ (p.1 i)).1 (e₂ (p.2 j)).1 else 1) =
          W y u I (Finset.univ \ I) := by
        have hif : ∀ (i : Fin a) (j : Fin b), Fin.castAdd b i < Fin.natAdd a j := fun i j => by
          change (Fin.castAdd b i).val < (Fin.natAdd a j).val
          simp only [Fin.val_castAdd, Fin.val_natAdd]
          omega
        simp_rw [if_pos (hif _ _)]
        rw [Equiv.prod_comp p.1 (fun z => ∏ j : Fin b, T (e₁ z).1 (e₂ (p.2 j)).1)]
        have hinner : ∀ i : Fin a,
            (∏ j : Fin b, T (e₁ i).1 (e₂ (p.2 j)).1) =
              ∏ j : Fin b, T (e₁ i).1 (e₂ j).1 :=
          fun i => Equiv.prod_comp p.2 (fun j => T (e₁ i).1 (e₂ j).1)
        simp_rw [hinner]
        have hset₁ : (∏ i : Fin a, ∏ j : Fin b, T (e₁ i).1 (e₂ j).1) =
            ∏ x ∈ I, ∏ j : Fin b, T x (e₂ j).1 := by
          rw [← Finset.prod_coe_sort I, ← Equiv.prod_comp e₁]
        have hset₂ : ∀ x : Fin n, (∏ j : Fin b, T x (e₂ j).1) = ∏ z ∈ Finset.univ \ I, T x z := by
          intro x
          rw [← Finset.prod_coe_sort (Finset.univ \ I)]
          exact Equiv.prod_comp ((Finset.univ \ I).orderIsoOfFin hc).toEquiv (fun z => T x z.1)
        rw [hset₁]
        simp_rw [hset₂]
        rfl
      have h21 : (∏ i : Fin b, ∏ j : Fin a,
          if Fin.natAdd a i < Fin.castAdd b j then T (e₂ (p.2 i)).1 (e₁ (p.1 j)).1 else 1) = 1 := by
        refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
        have hnot : ¬ (Fin.natAdd a i < Fin.castAdd b j) := by
          change ¬ ((Fin.natAdd a i).val < (Fin.castAdd b j).val)
          simp only [Fin.val_natAdd, Fin.val_castAdd]
          omega
        simp [hnot]
      have h22 : (∏ i : Fin b, ∏ j : Fin b,
          if Fin.natAdd a i < Fin.natAdd a j then T (e₂ (p.2 i)).1 (e₂ (p.2 j)).1 else 1) =
          ∏ i : Fin b, ∏ j ∈ Finset.univ.filter (fun j : Fin b => i < j),
            T (e₂ (p.2 i)).1 (e₂ (p.2 j)).1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hlt : Fin.natAdd a i < Fin.natAdd a j ↔ i < j := by
          change (Fin.natAdd a i).val < (Fin.natAdd a j).val ↔ i.val < j.val
          simp
        simp only [hlt]
      simp_rw [Finset.prod_mul_distrib, h11, h12, h21, h22, one_mul]
      ring
  rw [hfib, Fintype.sum_prod_type]
  have he1_inj : Function.Injective (fun i : Fin a => (e₁ i).1) :=
    Subtype.val_injective.comp e₁.injective
  have he1_ne : ∀ i : Fin a, y (e₁ i).1 ≠ 0 := fun i => hy0 _
  have hpoinc1 :
      (∑ σ₁ : Equiv.Perm (Fin a),
        ∏ i : Fin a, ∏ j ∈ Finset.univ.filter (fun j : Fin a => i < j),
          (y (e₁ (σ₁ i)).1 - u * y (e₁ (σ₁ j)).1) / (y (e₁ (σ₁ i)).1 - y (e₁ (σ₁ j)).1)) =
        qfactEval a u := by
    simpa [qfactEval] using
      OMA.R_arxiv_2610_41155_R1.macdonald_poincare_sum a (fun i => y (e₁ i).1)
        (hy.comp he1_inj) he1_ne u
  have he2_eq : ∀ j : Fin b, (e₂ j).1 = sdiffOrderEmb hab I j := by
    intro j
    rw [sdiffOrderEmb_eq hab hIcard]
    rfl
  calc
    (∑ σ₁ : Equiv.Perm (Fin a), ∑ σ₂ : Equiv.Perm (Fin b),
        g₁ I * g₂ (fun j : Fin b => (e₂ (σ₂ j)).1) *
          (W y u I (Finset.univ \ I) *
            (∏ i : Fin a, ∏ j ∈ Finset.univ.filter (fun j : Fin a => i < j),
              (y (e₁ (σ₁ i)).1 - u * y (e₁ (σ₁ j)).1) / (y (e₁ (σ₁ i)).1 - y (e₁ (σ₁ j)).1)) *
            (∏ i : Fin b, ∏ j ∈ Finset.univ.filter (fun j : Fin b => i < j),
              (y (e₂ (σ₂ i)).1 - u * y (e₂ (σ₂ j)).1) / (y (e₂ (σ₂ i)).1 - y (e₂ (σ₂ j)).1))))
      = ∑ σ₁ : Equiv.Perm (Fin a),
          (∏ i : Fin a, ∏ j ∈ Finset.univ.filter (fun j : Fin a => i < j),
            (y (e₁ (σ₁ i)).1 - u * y (e₁ (σ₁ j)).1) / (y (e₁ (σ₁ i)).1 - y (e₁ (σ₁ j)).1)) *
          (g₁ I * W y u I (Finset.univ \ I) *
            ∑ σ₂ : Equiv.Perm (Fin b),
              g₂ (fun j : Fin b => sdiffOrderEmb hab I (σ₂ j)) *
                ∏ i : Fin b, ∏ j ∈ Finset.univ.filter (fun j : Fin b => i < j),
                  (y (sdiffOrderEmb hab I (σ₂ i)) - u * y (sdiffOrderEmb hab I (σ₂ j))) /
                    (y (sdiffOrderEmb hab I (σ₂ i)) - y (sdiffOrderEmb hab I (σ₂ j)))) := by
          refine Finset.sum_congr rfl fun σ₁ _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ₂ _ => ?_
          simp_rw [he2_eq]
          ring
    _ = g₁ I * W y u I (Finset.univ \ I) * qfactEval a u *
          ∑ σ₂ : Equiv.Perm (Fin b),
            g₂ (fun j : Fin b => sdiffOrderEmb hab I (σ₂ j)) *
              ∏ i : Fin b, ∏ j ∈ Finset.univ.filter (fun j : Fin b => i < j),
                (y (sdiffOrderEmb hab I (σ₂ i)) - u * y (sdiffOrderEmb hab I (σ₂ j))) /
                  (y (sdiffOrderEmb hab I (σ₂ i)) - y (sdiffOrderEmb hab I (σ₂ j))) := by
          rw [← Finset.sum_mul, hpoinc1]
          ring

private lemma subset_W_sum_univ {K : Type*} [Field K] {a b : ℕ}
    (y : Fin (a + b) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (u : K) (ha : qfactEval a u ≠ 0) (hb : qfactEval b u ≠ 0) :
    (∑ I ∈ (Finset.univ : Finset (Fin (a + b))).powersetCard a, W y u I (Finset.univ \ I)) =
      (qbinom (a + b) a).eval₂ (Int.castRingHom K) u := by
  have hsplit := perm_split_sum_block (a := a) (b := b) (n := a + b) rfl y hy hy0 u
    (fun _ => 1) (fun _ => 1)
  have hlhs :
      (∑ σ : Equiv.Perm (Fin (a + b)),
        1 * 1 * ∏ i : Fin (a + b), ∏ j ∈ Finset.univ.filter (fun j : Fin (a + b) => i < j),
          (y (σ i) - u * y (σ j)) / (y (σ i) - y (σ j))) = qfactEval (a + b) u := by
    simp_rw [one_mul]
    simpa [qfactEval] using OMA.R_arxiv_2610_41155_R1.macdonald_poincare_sum (a + b) y hy hy0 u
  have hrhs : ∀ I ∈ (Finset.univ : Finset (Fin (a + b))).powersetCard a,
      (1 * W y u I (Finset.univ \ I) * qfactEval a u *
        ∑ σ₂ : Equiv.Perm (Fin b),
          1 * ∏ i : Fin b, ∏ j ∈ Finset.univ.filter (fun j : Fin b => i < j),
            (y (sdiffOrderEmb rfl I (σ₂ i)) - u * y (sdiffOrderEmb rfl I (σ₂ j))) /
              (y (sdiffOrderEmb rfl I (σ₂ i)) - y (sdiffOrderEmb rfl I (σ₂ j)))) =
        W y u I (Finset.univ \ I) * (qfactEval a u * qfactEval b u) := by
    intro I _
    have h2 :
        (∑ σ₂ : Equiv.Perm (Fin b),
          ∏ i : Fin b, ∏ j ∈ Finset.univ.filter (fun j : Fin b => i < j),
            (y (sdiffOrderEmb rfl I (σ₂ i)) - u * y (sdiffOrderEmb rfl I (σ₂ j))) /
              (y (sdiffOrderEmb rfl I (σ₂ i)) - y (sdiffOrderEmb rfl I (σ₂ j)))) = qfactEval b u := by
      simpa [qfactEval] using
        OMA.R_arxiv_2610_41155_R1.macdonald_poincare_sum b (fun j => y (sdiffOrderEmb rfl I j))
          (hy.comp (sdiffOrderEmb rfl I).injective) (fun j => hy0 _) u
    simp_rw [one_mul, h2]
    ring
  rw [hlhs] at hsplit
  rw [Finset.sum_congr rfl hrhs, ← Finset.sum_mul] at hsplit
  have hq : (qbinom (a + b) a).eval₂ (Int.castRingHom K) u * (qfactEval a u * qfactEval b u) =
      qfactEval (a + b) u := by
    have hpoly := qbinom_mul_qfact (n := a + b) (k := a) (Nat.le_add_right a b)
    have hev := congrArg (Polynomial.eval₂ (Int.castRingHom K) u) hpoly
    simp only [Polynomial.eval₂_mul, qfact_eval₂_eq, Nat.add_sub_cancel_left] at hev
    rw [mul_assoc] at hev
    exact hev
  exact mul_right_cancel₀ (mul_ne_zero ha hb) (hsplit.symm.trans hq.symm)

private lemma subset_W_sum {K : Type*} [Field K] {n m : ℕ}
    (S : Finset (Fin n)) (hm : m ≤ S.card)
    (y : Fin n → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (u : K) (hm0 : qfactEval m u ≠ 0) (hnm0 : qfactEval (S.card - m) u ≠ 0) :
    (∑ I ∈ S.powersetCard m, W y u I (S \ I)) =
      (qbinom S.card m).eval₂ (Int.castRingHom K) u := by
  classical
  let b := S.card - m
  have hcard : m + b = S.card := by omega
  let e : Fin (m + b) ↪ Fin n := (S.orderEmbOfFin hcard.symm).toEmbedding
  have he_map : Finset.univ.map e = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact S.orderEmbOfFin_mem hcard.symm i
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hcard]
  have hbij :
      (∑ I ∈ (Finset.univ : Finset (Fin (m + b))).powersetCard m,
          W (y ∘ e) u I (Finset.univ \ I)) =
        ∑ J ∈ S.powersetCard m, W y u J (S \ J) := by
    refine Finset.sum_bij (fun I _ => I.map e) ?_ ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_powersetCard] at hI ⊢
      refine ⟨?_, by rw [Finset.card_map, hI.2]⟩
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rw [← he_map]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
    · intro I₁ _ I₂ _ heq
      ext i
      have hmem : e i ∈ I₁.map e ↔ e i ∈ I₂.map e := by rw [heq]
      simpa [Finset.mem_map, e.injective.eq_iff] using hmem
    · intro J hJ
      rw [Finset.mem_powersetCard] at hJ
      refine ⟨Finset.univ.filter (fun i => e i ∈ J), ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have hmap_sub : (Finset.univ.filter fun i => e i ∈ J).map e = J := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hx
            have hxS : x ∈ Finset.univ.map e := by rw [he_map]; exact hJ.1 hx
            rw [Finset.mem_map] at hxS
            obtain ⟨i, _, rfl⟩ := hxS
            exact ⟨i, hx, rfl⟩
        have hcm := congrArg Finset.card hmap_sub
        rw [Finset.card_map, hJ.2] at hcm
        exact hcm
      · ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          have hxS : x ∈ Finset.univ.map e := by rw [he_map]; exact hJ.1 hx
          rw [Finset.mem_map] at hxS
          obtain ⟨i, _, rfl⟩ := hxS
          exact ⟨i, hx, rfl⟩
    · intro I _
      rw [W_map_emb, ← he_map, Finset.map_sdiff]
  rw [← hbij, subset_W_sum_univ (y ∘ e) (hy.comp e.injective) (fun i => hy0 _) u hm0 hnm0,
    ← hcard]

private lemma prod_X_sub_C_coeff {K : Type*} [Field K] {n : ℕ} (T : Finset (Fin n))
    (a : Fin n → K) :
    ∀ k : ℕ, k ≤ T.card →
      (∏ s ∈ T, (Polynomial.X - Polynomial.C (a s))).coeff (T.card - k) =
        (-1 : K) ^ k * ∑ I ∈ T.powersetCard k, ∏ i ∈ I, a i := by
  classical
  refine Finset.induction_on T ?_ ?_
  · intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  · intro t T ht ih k hk
    rw [Finset.card_insert_of_notMem ht] at hk ⊢
    rw [Finset.prod_insert ht]
    let P : Polynomial K := ∏ s ∈ T, (Polynomial.X - Polynomial.C (a s))
    have hPmon : P.Monic := Polynomial.monic_prod_of_monic T _ fun _ _ => Polynomial.monic_X_sub_C _
    have hPdeg : P.natDegree = T.card := by
      dsimp only [P]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    change ((Polynomial.X - Polynomial.C (a t)) * P).coeff (T.card + 1 - k) = _
    cases k with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.prod_empty, mul_one]
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hPc0 : P.coeff (T.card + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hPctop : P.coeff T.card = 1 := by
        rw [← hPdeg]
        exact hPmon.leadingCoeff
      rw [hPc0, mul_zero, sub_zero, hPctop]
    | succ k' =>
      have hk' : k' ≤ T.card := by omega
      rw [Nat.add_sub_add_right]
      by_cases hkt : k' = T.card
      · subst hkt
        rw [Nat.sub_self, Finset.powersetCard_succ_insert ht]
        have heq_empty : T.powersetCard (T.card + 1) = ∅ := by
          ext I
          simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false]
          rintro ⟨hsub, hcard⟩
          have := Finset.card_le_card hsub
          omega
        have hsing : T.powersetCard T.card = {T} := by
          ext I
          simp only [Finset.mem_powersetCard, Finset.mem_singleton]
          exact ⟨fun ⟨hsub, hc⟩ => Finset.eq_of_subset_of_card_le hsub (by omega),
            fun h => by subst h; exact ⟨Subset.rfl, rfl⟩⟩
        rw [heq_empty, hsing, Finset.empty_union, Finset.image_singleton, Finset.sum_singleton,
          Finset.prod_insert ht, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_C_mul, zero_sub]
        have ih0 := ih T.card le_rfl
        rw [Nat.sub_self, hsing, Finset.sum_singleton] at ih0
        rw [ih0, pow_succ]
        ring
      · have hk1 : k' + 1 ≤ T.card := by omega
        have hidx : T.card - k' = (T.card - (k' + 1)) + 1 := by omega
        rw [hidx, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
          ← hidx]
        have ih1 := ih (k' + 1) hk1
        have ih2 := ih k' hk'
        rw [ih1, ih2, Finset.powersetCard_succ_insert ht]
        have hdisj : Disjoint (T.powersetCard (k' + 1)) ((T.powersetCard k').image (insert t)) := by
          rw [Finset.disjoint_left]
          intro I hI1 hI2
          rw [Finset.mem_image] at hI2
          obtain ⟨J, _, rfl⟩ := hI2
          exact ht ((Finset.mem_powersetCard.mp hI1).1 (Finset.mem_insert_self t J))
        rw [Finset.sum_union hdisj, Finset.sum_image]
        · have himg : (∑ x ∈ T.powersetCard k', ∏ i ∈ insert t x, a i) =
              a t * ∑ x ∈ T.powersetCard k', ∏ i ∈ x, a i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun J hJ => ?_
            have htJ : t ∉ J := fun h => ht ((Finset.mem_powersetCard.mp hJ).1 h)
            exact Finset.prod_insert htJ
          rw [himg, pow_succ]
          ring
        · intro J₁ hJ₁ J₂ hJ₂ heq
          have h1 : t ∉ J₁ := fun h => ht ((Finset.mem_powersetCard.mp hJ₁).1 h)
          have h2 : t ∉ J₂ := fun h => ht ((Finset.mem_powersetCard.mp hJ₂).1 h)
          have := congrArg (fun s : Finset (Fin n) => s.erase t) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this

private lemma lagrange_W_step {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) (m : ℕ) (hm1 : 1 ≤ m) (hmS : m ≤ S.card)
    (y : Fin n → K) (hy : Function.Injective y) (u : K) (hu : u ≠ 1) :
    (∑ j ∈ Finset.range m, u ^ j) * (∑ I ∈ S.powersetCard m, ∏ i ∈ I, y i) =
      ∑ r ∈ S, y r * W y u {r} (S.erase r) *
        ∑ I' ∈ (S.erase r).powersetCard (m - 1), ∏ i ∈ I', y i := by
  classical
  let P1 : Polynomial K := ∏ s ∈ S, (Polynomial.X - Polynomial.C (u * y s))
  let P2 : Polynomial K := ∏ s ∈ S, (Polynomial.X - Polynomial.C (y s))
  let Q : Polynomial K := P1 - P2
  have hP1mon : P1.Monic := Polynomial.monic_prod_of_monic S _ fun _ _ => Polynomial.monic_X_sub_C _
  have hP2mon : P2.Monic := Polynomial.monic_prod_of_monic S _ fun _ _ => Polynomial.monic_X_sub_C _
  have hP1deg : P1.natDegree = S.card := by
    dsimp only [P1]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hP2deg : P2.natDegree = S.card := by
    dsimp only [P2]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hd1 : P1.degree = S.card := by rw [Polynomial.degree_eq_natDegree hP1mon.ne_zero, hP1deg]
  have hd2 : P2.degree = S.card := by rw [Polynomial.degree_eq_natDegree hP2mon.ne_zero, hP2deg]
  have hQdeg : Q.degree < S.card := by
    rw [← hd1]
    exact Polynomial.degree_sub_lt_left (hd1.trans hd2.symm) hP1mon.ne_zero
      (hP1mon.leadingCoeff.trans hP2mon.leadingCoeff.symm)
  have hQeq := Lagrange.eq_interpolate (v := y) (s := S) hy.injOn hQdeg
  have hc_lhs : Q.coeff (S.card - m) =
      (-1 : K) ^ (m - 1) * (1 - u) *
        ((∑ j ∈ Finset.range m, u ^ j) * ∑ I ∈ S.powersetCard m, ∏ i ∈ I, y i) := by
    rw [Polynomial.coeff_sub, prod_X_sub_C_coeff S (fun s => u * y s) m hmS,
      prod_X_sub_C_coeff S y m hmS]
    have hprod_u : (∑ I ∈ S.powersetCard m, ∏ i ∈ I, (u * y i)) =
        u ^ m * ∑ I ∈ S.powersetCard m, ∏ i ∈ I, y i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hI).2]
    rw [hprod_u]
    have hm_eq : m = (m - 1) + 1 := by omega
    have hgeom : (u - 1) * ∑ j ∈ Finset.range m, u ^ j = u ^ m - 1 := by
      simpa [mul_comm] using mul_geom_sum u m
    have hcoeff : (-1 : K) ^ m * (u ^ m - 1) =
        (-1 : K) ^ (m - 1) * (1 - u) * ∑ j ∈ Finset.range m, u ^ j := by
      calc
        (-1 : K) ^ m * (u ^ m - 1)
          = (-1 : K) ^ ((m - 1) + 1) * ((u - 1) * ∑ j ∈ Finset.range m, u ^ j) := by
              rw [← hm_eq, hgeom]
        _ = (-1 : K) ^ (m - 1) * (-1 : K) * (u - 1) * ∑ j ∈ Finset.range m, u ^ j := by
              rw [pow_succ]; ring
        _ = (-1 : K) ^ (m - 1) * (1 - u) * ∑ j ∈ Finset.range m, u ^ j := by ring
    calc
      (-1 : K) ^ m * (u ^ m * ∑ I ∈ S.powersetCard m, ∏ i ∈ I, y i) -
          (-1 : K) ^ m * ∑ I ∈ S.powersetCard m, ∏ i ∈ I, y i
        = ((-1 : K) ^ m * (u ^ m - 1)) * ∑ I ∈ S.powersetCard m, ∏ i ∈ I, y i := by ring
      _ = (-1 : K) ^ (m - 1) * (1 - u) *
            ((∑ j ∈ Finset.range m, u ^ j) * ∑ I ∈ S.powersetCard m, ∏ i ∈ I, y i) := by
            rw [hcoeff]; ring
  have hc_rhs :
      (Lagrange.interpolate S y (fun i => Q.eval (y i))).coeff (S.card - m) =
        (-1 : K) ^ (m - 1) * (1 - u) *
          ∑ r ∈ S, y r * W y u {r} (S.erase r) *
            ∑ I' ∈ (S.erase r).powersetCard (m - 1), ∏ i ∈ I', y i := by
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    have hterm : ∀ r ∈ S,
        (Polynomial.C (Q.eval (y r)) * Lagrange.basis S y r).coeff (S.card - m) =
          (-1 : K) ^ (m - 1) * (1 - u) *
            (y r * W y u {r} (S.erase r) *
              ∑ I' ∈ (S.erase r).powersetCard (m - 1), ∏ i ∈ I', y i) := by
      intro r hr
      have hQeval : Q.eval (y r) =
          (1 - u) * y r * ∏ s ∈ S.erase r, (y r - u * y s) := by
        have hP2r : P2.eval (y r) = 0 := by
          simp only [P2, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact Finset.prod_eq_zero hr (sub_self _)
        have hP1r : P1.eval (y r) = (1 - u) * y r * ∏ s ∈ S.erase r, (y r - u * y s) := by
          simp only [P1, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          rw [← Finset.mul_prod_erase S (fun s => y r - u * y s) hr]
          ring
        simp [Q, hP1r, hP2r]
      have hbasis_eq : Lagrange.basis S y r =
          Polynomial.C ((∏ s ∈ S.erase r, (y r - y s))⁻¹) *
            ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C (y s)) := by
        simp [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib,
          ← map_prod, ← Finset.prod_inv_distrib]
      have hcard_er : (S.erase r).card = S.card - 1 := Finset.card_erase_of_mem hr
      have hsub_er : S.card - m = (S.erase r).card - (m - 1) := by omega
      rw [Polynomial.coeff_C_mul, hbasis_eq, Polynomial.coeff_C_mul, hsub_er,
        prod_X_sub_C_coeff (S.erase r) y (m - 1) (by omega), hQeval, W_singleton_left,
        Finset.prod_div_distrib]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hboth := congrArg (fun p : Polynomial K => p.coeff (S.card - m)) hQeq
  rw [hc_lhs, hc_rhs] at hboth
  have hne : (-1 : K) ^ (m - 1) * (1 - u) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (sub_ne_zero.mpr hu.symm)
  exact mul_left_cancel₀ hne hboth

private lemma sum_W_singleton {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) (hS : 1 ≤ S.card)
    (y : Fin n → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (u : K) (hm0 : qfactEval (S.card - 1) u ≠ 0) :
    (∑ r ∈ S, W y u {r} (S.erase r)) = ∑ j ∈ Finset.range S.card, u ^ j := by
  classical
  have hsub := subset_W_sum S hS y hy hy0 u (by rw [qfactEval_one]; exact one_ne_zero) hm0
  have hbij : (∑ r ∈ S, W y u {r} (S.erase r)) =
      ∑ I ∈ S.powersetCard 1, W y u I (S \ I) := by
    refine Finset.sum_bij (fun r _ => ({r} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hr, Finset.card_singleton r⟩
    · intro r₁ _ r₂ _ heq
      exact Finset.singleton_injective heq
    · intro I hI
      rw [Finset.mem_powersetCard] at hI
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hI.2
      exact ⟨r, Finset.singleton_subset_iff.mp hI.1, rfl⟩
    · intro r _
      rw [Finset.sdiff_singleton_eq_erase]
  have hq : (qbinom S.card 1).eval₂ (Int.castRingHom K) u = ∑ j ∈ Finset.range S.card, u ^ j := by
    rw [qbinom_subset_sum S.card 1, Polynomial.eval₂_finsetSum]
    refine (Finset.sum_bij (fun j _ => ({j} : Finset ℕ)) ?_ ?_ ?_ ?_).symm
    · intro j hj
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.singleton_subset_iff.mpr hj, Finset.card_singleton j⟩
    · intro j₁ _ j₂ _ heq
      exact Finset.singleton_injective heq
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hT.2
      exact ⟨j, Finset.singleton_subset_iff.mp hT.1, rfl⟩
    · intro j _
      simp [ctri_one]
  rw [hbij, hsub, hq]

private lemma subset_elem_W_sum {K : Type*} [Field K] {n : ℕ} :
    ∀ (m : ℕ) (S : Finset (Fin n)), m ≤ S.card →
      ∀ (y : Fin n → K), Function.Injective y → (∀ i, y i ≠ 0) →
      ∀ (u : K), qfactEval m u ≠ 0 →
        (∑ I ∈ S.powersetCard m, (∏ i ∈ I, y i) * W y u I (S \ I)) =
          ∑ I ∈ S.powersetCard m, ∏ i ∈ I, y i
  | 0, S, _, y, _, _, u, _ => by
    simp [W_empty_left]
  | m + 1, S, hmS, y, hy, hy0, u, hqm1 => by
    classical
    by_cases hu : u = 1
    · subst hu
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [W_eq_one_of_u_one hy disjoint_sdiff_self_right, mul_one]
    · have hqm : qfactEval m u ≠ 0 := qfactEval_ne_zero_of_le (Nat.le_succ m) hqm1
      have hgeom_ne : (∑ j ∈ Finset.range (m + 1), u ^ j) ≠ 0 := by
        rw [qfactEval_succ] at hqm1
        exact (mul_ne_zero_iff.mp hqm1).2
      have hlag := lagrange_W_step S (m + 1) (by omega) hmS y hy u hu
      have hih : ∀ r ∈ S,
          (∑ I' ∈ (S.erase r).powersetCard m, ∏ i ∈ I', y i) =
            ∑ I' ∈ (S.erase r).powersetCard m, (∏ i ∈ I', y i) * W y u I' ((S.erase r) \ I') := by
        intro r hr
        have hcr : m ≤ (S.erase r).card := by rw [Finset.card_erase_of_mem hr]; omega
        exact (subset_elem_W_sum m (S.erase r) hcr y hy hy0 u hqm).symm
      have hstep1 :
          (∑ j ∈ Finset.range (m + 1), u ^ j) * ∑ I ∈ S.powersetCard (m + 1), ∏ i ∈ I, y i =
            ∑ r ∈ S, ∑ I' ∈ (S.erase r).powersetCard m,
              y r * W y u {r} (S.erase r) * ((∏ i ∈ I', y i) * W y u I' ((S.erase r) \ I')) := by
        rw [hlag, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [hih r hr, Finset.mul_sum]
      rw [Finset.sum_sigma'] at hstep1
      have hstep2 :
          (∑ p ∈ S.sigma (fun r => (S.erase r).powersetCard m),
            y p.1 * W y u {p.1} (S.erase p.1) *
              ((∏ i ∈ p.2, y i) * W y u p.2 ((S.erase p.1) \ p.2))) =
          ∑ q ∈ (S.powersetCard (m + 1)).sigma (fun I => I),
            ((∏ i ∈ q.1, y i) * W y u q.1 (S \ q.1)) * W y u {q.2} (q.1.erase q.2) := by
        refine Finset.sum_bij (fun p _ => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨r, I'⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
          rcases hp with ⟨hrS, ⟨hI'sub, hI'card⟩⟩
          have hrnI' : r ∉ I' := fun h => Finset.notMem_erase r S (hI'sub h)
          refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hrS, hI'sub.trans (Finset.erase_subset r S)⟩, ?_⟩,
            Finset.mem_insert_self r I'⟩
          rw [Finset.card_insert_of_notMem hrnI', hI'card]
        · rintro ⟨r₁, I₁'⟩ hp₁ ⟨r₂, I₂'⟩ hp₂ heq
          simp only [Sigma.ext_iff, heq_eq_eq] at heq
          rcases heq with ⟨hins, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
          have h1 : r₁ ∉ I₁' := fun h => Finset.notMem_erase r₁ S (hp₁.2.1 h)
          have h2 : r₁ ∉ I₂' := fun h => Finset.notMem_erase r₁ S (hp₂.2.1 h)
          have her := congrArg (fun T : Finset (Fin n) => T.erase r₁) hins
          simp only [Finset.erase_insert h1, Finset.erase_insert h2] at her
          exact Sigma.ext rfl (heq_of_eq her)
        · rintro ⟨I, r⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
          rcases hq with ⟨⟨hIS, hIc⟩, hrI⟩
          refine ⟨⟨r, I.erase r⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
            refine ⟨hIS hrI, ⟨Finset.erase_subset_erase r hIS, ?_⟩⟩
            rw [Finset.card_erase_of_mem hrI, hIc]
            omega
          · simp only [Finset.insert_erase hrI]
        · rintro ⟨r, I'⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
          rcases hp with ⟨hrS, ⟨hI'sub, _⟩⟩
          have hrnI' : r ∉ I' := fun h => Finset.notMem_erase r S (hI'sub h)
          let I := insert r I'
          have hI_er : I.erase r = I' := Finset.erase_insert hrnI'
          have hrI : r ∈ I := Finset.mem_insert_self r I'
          have hIS : I ⊆ S := Finset.insert_subset_iff.mpr ⟨hrS, hI'sub.trans (Finset.erase_subset r S)⟩
          have hSer_eq : S.erase r = I' ∪ (S \ I) := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, I, Finset.mem_insert]
            constructor
            · rintro ⟨hxr, hxS⟩
              by_cases hxI' : x ∈ I'
              · exact Or.inl hxI'
              · exact Or.inr ⟨hxS, fun h => h.elim hxr hxI'⟩
            · rintro (hxI' | ⟨hxS, hnx⟩)
              · exact ⟨fun h => hrnI' (h ▸ hxI'), (Finset.erase_subset r S) (hI'sub hxI')⟩
              · exact ⟨fun h => hnx (Or.inl h), hxS⟩
          have hdisj1 : Disjoint I' (S \ I) := by
            rw [Finset.disjoint_left]
            intro x hxI' hxSI
            exact (Finset.mem_sdiff.mp hxSI).2 (Finset.mem_insert_of_mem hxI')
          have hSer_sdiff : (S.erase r) \ I' = S \ I := by
            rw [hSer_eq, Finset.union_sdiff_cancel_left hdisj1]
          have hI_eq : I = {r} ∪ I' := by
            ext x; simp [I]
          have hdisj2 : Disjoint ({r} : Finset (Fin n)) I' :=
            Finset.disjoint_singleton_left.mpr hrnI'
          have hW1 : W y u {r} (S.erase r) = W y u {r} I' * W y u {r} (S \ I) := by
            rw [hSer_eq, W_union_right y u hdisj1]
          have hW2 : W y u I (S \ I) = W y u {r} (S \ I) * W y u I' (S \ I) := by
            rw [hI_eq, W_union_left y u hdisj2]
          have hprod : y r * ∏ i ∈ I', y i = ∏ i ∈ I, y i :=
            (Finset.prod_insert hrnI').symm
          rw [hSer_sdiff, hW1, hW2, hI_er, ← hprod]
          ring
      have hcomb :
          (∑ j ∈ Finset.range (m + 1), u ^ j) * ∑ I ∈ S.powersetCard (m + 1), ∏ i ∈ I, y i =
          ∑ q ∈ (S.powersetCard (m + 1)).sigma (fun I => I),
            ((∏ i ∈ q.1, y i) * W y u q.1 (S \ q.1)) * W y u {q.2} (q.1.erase q.2) :=
        hstep1.trans hstep2
      rw [Finset.sum_sigma] at hcomb
      dsimp only at hcomb
      have hstep3 :
          (∑ I ∈ S.powersetCard (m + 1), ∑ r ∈ I,
            ((∏ i ∈ I, y i) * W y u I (S \ I)) * W y u {r} (I.erase r)) =
          (∑ j ∈ Finset.range (m + 1), u ^ j) *
            ∑ I ∈ S.powersetCard (m + 1), (∏ i ∈ I, y i) * W y u I (S \ I) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI => ?_
        have hIc : I.card = m + 1 := (Finset.mem_powersetCard.mp hI).2
        rw [← Finset.mul_sum, sum_W_singleton I (by omega) y hy hy0 u (by rw [hIc, Nat.add_sub_cancel]; exact hqm),
          hIc]
        ring
      have hfinal := hcomb.trans hstep3
      exact (mul_left_cancel₀ hgeom_ne hfinal).symm

private noncomputable def hlPF {K : Type*} [Field K] {d : ℕ} (y : Fin (d + 1) → K)
    (p : Fin (d + 1) → Fin (d + 1)) (u : K) : K :=
  let normalization := ∏ a : Fin (d + 1),
    ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => p i = a).card,
      ∑ k ∈ Finset.range (j + 1), u ^ k
  (∑ sigma : Equiv.Perm (Fin (d + 1)),
    (∏ i, y (sigma i) ^ (p i).val) *
      ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
        (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) / normalization

private lemma qfactEval_t_ne_zero (d m : ℕ) :
    let F := FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)
    let t : F := algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none)
    qfactEval m t ≠ 0 := by
  intro F t
  have hpos : 0 < MvPolynomial.eval (fun _ : Option (Fin (d + 1)) => (1 : ℚ))
      (∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1),
        (MvPolynomial.X none : MvPolynomial (Option (Fin (d + 1))) ℚ) ^ k) := by
    rw [map_prod]
    refine Finset.prod_pos fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_pos (fun k _ => by simp) ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩
  have hne : (∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1),
      (MvPolynomial.X none : MvPolynomial (Option (Fin (d + 1))) ℚ) ^ k) ≠ 0 := by
    intro hz; rw [hz, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hmap : qfactEval m t =
      algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F
        (∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1), MvPolynomial.X none ^ k) := by
    simp [qfactEval, t, map_prod, map_sum, map_pow]
  rw [hmap]
  intro hz
  rw [← map_zero (algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F)] at hz
  exact hne (IsFractionRing.injective (MvPolynomial (Option (Fin (d + 1))) ℚ) F hz)

private lemma qfactEval_t_add_one_ne_zero (d m : ℕ) :
    let F := FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)
    let t : F := algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none)
    qfactEval m (t + 1) ≠ 0 := by
  intro F t
  have hpos : 0 < MvPolynomial.eval (fun _ : Option (Fin (d + 1)) => (1 : ℚ))
      (∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1),
        ((MvPolynomial.X none + 1 : MvPolynomial (Option (Fin (d + 1))) ℚ)) ^ k) := by
    rw [map_prod]
    refine Finset.prod_pos fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_pos (fun k _ => by simp only [map_pow, map_add, MvPolynomial.eval_X, map_one]; norm_num)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩
  have hne : (∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1),
      ((MvPolynomial.X none + 1 : MvPolynomial (Option (Fin (d + 1))) ℚ)) ^ k) ≠ 0 := by
    intro hz; rw [hz, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hmap : qfactEval m (t + 1) =
      algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F
        (∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1), (MvPolynomial.X none + 1) ^ k) := by
    simp [qfactEval, t, map_prod, map_sum, map_pow]
  rw [hmap]
  intro hz
  rw [← map_zero (algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F)] at hz
  exact hne (IsFractionRing.injective (MvPolynomial (Option (Fin (d + 1))) ℚ) F hz)


/-! ### Module 2: `singleRowB`, `hookB`, nonnegativity, and partition statistics -/

private lemma coeff_nonneg_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, ∀ k : ℕ, 0 ≤ (f i).coeff k) (k : ℕ) :
    0 ≤ (∏ i ∈ s, f i).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_nonneg_mul (hf a (Finset.mem_insert_self a s))
      (fun j => ih (fun i hi m => hf i (Finset.mem_insert_of_mem hi) m) j) k

private lemma X_add_one_pow_sub_X_nonneg {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    0 ≤ ((X + 1 : Polynomial ℤ) ^ r - X).coeff k := by
  have hbin : ((X + 1 : Polynomial ℤ) ^ r).coeff k = if k ≤ r then (Nat.choose r k : ℤ) else 0 := by
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (r + 1),
        (X ^ i * 1 ^ (r - i) * ↑(r.choose i)).coeff k =
          if i = k then (r.choose i : ℤ) else 0 := by
      intro i _
      rw [one_pow, mul_one, mul_comm, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
      by_cases hik : i = k
      · simp [hik]
      · simp [hik, Ne.symm hik]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  rw [Polynomial.coeff_sub, hbin, Polynomial.coeff_X]
  by_cases hk1 : k = 1
  · subst hk1
    simp only [hr, ↓reduceIte, Nat.choose_one_right]
    omega
  · simp only [Ne.symm hk1, ↓reduceIte, sub_zero]
    split_ifs <;> positivity

private def partN {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) : ℕ :=
  ∑ i : Fin (d + 1), i.val * (μ i).val

private def partLen {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin (d + 1) => 0 < (μ i).val).card

private def partMult {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a).card

private def partL {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) : ℕ :=
  partLen μ - partMult μ 1

private lemma sum_range_id_eq_ctri : ∀ n : ℕ, (∑ i ∈ Finset.range n, i) = ctri n
  | 0 => by simp [ctri_zero]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_id_eq_ctri n, ctri_succ]

private lemma antitone_filter_gt_iff {d : ℕ} {μ : Fin (d + 1) → Fin (d + 1)} (hμ : Antitone μ)
    (c : ℕ) (i : Fin (d + 1)) :
    c < (μ i).val ↔ i.val < (Finset.univ.filter fun j : Fin (d + 1) => c < (μ j).val).card := by
  let S := Finset.univ.filter fun j : Fin (d + 1) => c < (μ j).val
  have hdown : ∀ a b : Fin (d + 1), a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    have hcb : c < (μ b).val := (Finset.mem_filter.mp hb).2
    have hba : (μ b).val ≤ (μ a).val := hμ hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt_of_lt_of_le hcb hba⟩
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin (d + 1) => j ≤ i) ⊆ S :=
      fun j hj => hdown j i (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hc := Finset.card_le_card hsub
    have hfc : (Finset.univ.filter fun j : Fin (d + 1) => j ≤ i).card = i.val + 1 := by
      rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
      have hm : (Finset.univ.filter fun j : Fin (d + 1) => j ≤ i).map Fin.valEmbedding =
          Finset.range (i.val + 1) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_range]
        exact ⟨fun ⟨j, hj, h⟩ => h ▸ Nat.lt_succ_of_le hj,
          fun hx => ⟨⟨x, by omega⟩, Nat.lt_succ_iff.mp hx, rfl⟩⟩
      rw [hm, Finset.card_range]
    dsimp only [S] at hc
    omega
  · intro hi
    by_contra hni
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin (d + 1) => j < i) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hji
      exact hni (Finset.mem_filter.mp (hdown i j (le_of_not_gt hji) hj)).2
    have hc := Finset.card_le_card hsub
    have hfc : (Finset.univ.filter fun j : Fin (d + 1) => j < i).card = i.val := by
      rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
      have hm : (Finset.univ.filter fun j : Fin (d + 1) => j < i).map Fin.valEmbedding =
          Finset.range i.val := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_range]
        exact ⟨fun ⟨j, hj, h⟩ => h ▸ hj, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
      rw [hm, Finset.card_range]
    dsimp only [S] at hc
    omega

private lemma partL_eq_card_gt_one {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) :
    partL μ = (Finset.univ.filter fun i : Fin (d + 1) => 1 < (μ i).val).card := by
  have hunion : (Finset.univ.filter fun i : Fin (d + 1) => 0 < (μ i).val) =
      (Finset.univ.filter fun i : Fin (d + 1) => 1 < (μ i).val) ∪
      (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => 1 < (μ i).val)
      (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = 1) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj] at hc
  change partLen μ = (Finset.univ.filter fun i : Fin (d + 1) => 1 < (μ i).val).card + partMult μ 1 at hc
  unfold partL
  omega

private lemma partN_ge_ctri_len {d : ℕ} {μ : Fin (d + 1) → Fin (d + 1)} (hμ : Antitone μ) :
    ctri (partLen μ) ≤ partN μ := by
  have h1 : ∀ i : Fin (d + 1), 0 < (μ i).val ↔ i.val < partLen μ :=
    antitone_filter_gt_iff hμ 0
  have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val < partLen μ), i.val ≤ partN μ := by
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val < partLen μ), i.val
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val < partLen μ), i.val * (μ i).val := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hpos : 1 ≤ (μ i).val := (h1 i).mpr (Finset.mem_filter.mp hi).2
            exact Nat.le_mul_of_pos_right i.val hpos
      _ ≤ ∑ i : Fin (d + 1), i.val * (μ i).val :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val < partLen μ), i.val) =
      ctri (partLen μ) := by
    have hm : (Finset.univ.filter fun i : Fin (d + 1) => i.val < partLen μ).map Fin.valEmbedding =
        Finset.range (partLen μ) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      have hlen : partLen μ ≤ d + 1 := by
        simpa [partLen] using Finset.card_le_univ (Finset.univ.filter fun i : Fin (d + 1) => 0 < (μ i).val)
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    have hs := Finset.sum_map (Finset.univ.filter fun i : Fin (d + 1) => i.val < partLen μ) Fin.valEmbedding id
    simp only [Fin.valEmbedding_apply, id_eq] at hs
    rw [← hs, hm, sum_range_id_eq_ctri]
  omega

private lemma partN_ge_two_one {d : ℕ} {μ : Fin (d + 1) → Fin (d + 1)} (hμ : Antitone μ) :
    partL μ * (partL μ - 1) + partMult μ 1 * partL μ + ctri (partMult μ 1) ≤ partN μ := by
  let L := partL μ
  let m1 := partMult μ 1
  have h0 : ∀ i : Fin (d + 1), 0 < (μ i).val ↔ i.val < partLen μ := antitone_filter_gt_iff hμ 0
  have h1 : ∀ i : Fin (d + 1), 1 < (μ i).val ↔ i.val < L := by
    simpa [L, partL_eq_card_gt_one μ] using antitone_filter_gt_iff hμ 1
  have hm1_le : m1 ≤ partLen μ := by
    unfold m1 partMult partLen
    exact Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have hLm1 : L + m1 = partLen μ := by unfold L m1 partL; omega
  have hlen_le : partLen μ ≤ d + 1 := by
    simpa [partLen] using Finset.card_le_univ (Finset.univ.filter fun i : Fin (d + 1) => 0 < (μ i).val)
  let S2 := Finset.univ.filter fun i : Fin (d + 1) => i.val < L
  let S1 := Finset.univ.filter fun i : Fin (d + 1) => L ≤ i.val ∧ i.val < L + m1
  have hdisj : Disjoint S2 S1 := by
    rw [Finset.disjoint_left]; intro i hi2 hi1
    simp only [S2, S1, Finset.mem_filter] at hi2 hi1; omega
  have hS2_sum : (∑ i ∈ S2, 2 * i.val) = L * (L - 1) := by
    have hm : S2.map Fin.valEmbedding = Finset.range L := by
      ext x
      simp only [S2, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    have hs := Finset.sum_map S2 Fin.valEmbedding id
    simp only [Fin.valEmbedding_apply, id_eq] at hs
    rw [← Finset.mul_sum, ← hs, hm, sum_range_id_eq_ctri, two_mul_ctri]
  have hS1_sum : (∑ i ∈ S1, i.val) = m1 * L + ctri m1 := by
    have hm : S1.map Fin.valEmbedding = (Finset.range m1).map (addRightEmbedding L) := by
      ext x
      simp only [S1, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, addRightEmbedding_apply, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩; exact ⟨i.val - L, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j + L, by omega⟩, ⟨show L ≤ j + L by omega, show j + L < L + m1 by omega⟩, rfl⟩
    have hs := Finset.sum_map S1 Fin.valEmbedding id
    simp only [Fin.valEmbedding_apply, id_eq] at hs
    rw [← hs, hm, Finset.sum_map]
    simp only [addRightEmbedding_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul, sum_range_id_eq_ctri]
    omega
  have hle2 : ∀ i ∈ S2, 2 * i.val ≤ i.val * (μ i).val := by
    intro i hi
    have hgt : 2 ≤ (μ i).val := (h1 i).mpr (Finset.mem_filter.mp hi).2
    rw [mul_comm 2 i.val]
    exact Nat.mul_le_mul_left i.val hgt
  have hle1 : ∀ i ∈ S1, i.val ≤ i.val * (μ i).val := by
    intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    have hpos : 1 ≤ (μ i).val := (h0 i).mpr (by omega)
    exact Nat.le_mul_of_pos_right i.val hpos
  calc
    L * (L - 1) + m1 * L + ctri m1
      = (∑ i ∈ S2, 2 * i.val) + ∑ i ∈ S1, i.val := by rw [hS2_sum, hS1_sum]; omega
    _ ≤ (∑ i ∈ S2, i.val * (μ i).val) + ∑ i ∈ S1, i.val * (μ i).val :=
          Nat.add_le_add (Finset.sum_le_sum hle2) (Finset.sum_le_sum hle1)
    _ = ∑ i ∈ S2 ∪ S1, i.val * (μ i).val := (Finset.sum_union hdisj).symm
    _ ≤ partN μ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

private noncomputable def singleRowB {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) : Polynomial ℤ :=
  (X + 1) ^ (partN μ - ctri (partLen μ)) *
    ∏ i ∈ Finset.range (partLen μ - 1), ((X + 1) ^ (i + 1) - X)

private noncomputable def hookB_col (d k : ℕ) : Polynomial ℤ :=
  (∏ i ∈ Finset.range (d - k - 1), ((X + 1) ^ (i + 1) - X)) *
    ∑ j ∈ Finset.range (k + 1), (qbinom (d - 1 - j) (d - k - 1)).comp (X + 1) * X ^ j

private noncomputable def hookB_noncol {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) (k : ℕ) : Polynomial ℤ :=
  let L := partL μ
  let m1 := partMult μ 1
  let Δ := partN μ - (L * (L - 1) + m1 * L + ctri m1)
  ∑ α ∈ Finset.range L,
    if α ≤ k ∧ k - α ≤ m1 then
      (X + 1) ^ (Δ + ctri (L - α) + (k - α) * (L - 1 - α)) *
        (∏ i ∈ Finset.range (L - 1), ((X + 1) ^ (i + 1) - X)) *
        (∏ j ∈ Finset.range (m1 - (k - α)), ((X + 1) ^ (L - α + j) - X)) *
        (qbinom (L - 1) α).comp (X + 1) *
        (qbinom m1 (k - α)).comp (X + 1)
    else 0

private noncomputable def hookB (d k : ℕ) (μ : Fin (d + 1) → Fin (d + 1)) : Polynomial ℤ :=
  if partL μ = 0 then hookB_col d k else hookB_noncol μ k

private lemma hookB_nonneg (d k : ℕ) (μ : Fin (d + 1) → Fin (d + 1)) (m : ℕ) :
    0 ≤ (hookB d k μ).coeff m := by
  have hX1 : ∀ e j : ℕ, 0 ≤ ((X + 1 : Polynomial ℤ) ^ e).coeff j := fun e =>
    coeff_nonneg_comp_X_add_one (fun j => coeff_nonneg_X_pow e j) |> fun h => by
      simpa [Polynomial.X_pow_comp] using h
  unfold hookB
  split_ifs
  · refine coeff_nonneg_mul ?_ ?_ m
    · exact coeff_nonneg_prod _ _ fun i _ => X_add_one_pow_sub_X_nonneg (by omega)
    · exact coeff_nonneg_sum _ _ fun j _ =>
        coeff_nonneg_mul (coeff_nonneg_comp_X_add_one (qbinom_nonneg _ _)) (coeff_nonneg_X_pow j)
  · refine coeff_nonneg_sum _ _ (fun α _ m => ?_) m
    split_ifs
    · apply coeff_nonneg_mul _ (coeff_nonneg_comp_X_add_one (qbinom_nonneg _ _))
      apply coeff_nonneg_mul _ (coeff_nonneg_comp_X_add_one (qbinom_nonneg _ _))
      apply coeff_nonneg_mul _ (coeff_nonneg_prod _ _ fun j hj => ?_)
      · apply coeff_nonneg_mul (hX1 _) (coeff_nonneg_prod _ _ fun i _ => X_add_one_pow_sub_X_nonneg (by omega))
      · have hL : 1 ≤ partL μ := by omega
        have hα : α < partL μ := Finset.mem_range.mp ‹_›
        exact X_add_one_pow_sub_X_nonneg (by omega)
    · simp

private lemma hookB_zero_eq_singleRowB {d : ℕ} (_hd : 1 ≤ d) {μ : Fin (d + 1) → Fin (d + 1)}
    (hμ : Antitone μ) (hsum : (∑ i : Fin (d + 1), (μ i).val) = d) :
    hookB d 0 μ = singleRowB μ := by
  unfold hookB
  by_cases hL : partL μ = 0
  · rw [if_pos hL]
    have hgt1 : (Finset.univ.filter fun i : Fin (d + 1) => 1 < (μ i).val) = ∅ := by
      rw [← Finset.card_eq_zero, ← partL_eq_card_gt_one μ]
      exact hL
    have hle1 : ∀ i : Fin (d + 1), (μ i).val ≤ 1 := fun i => by
      by_contra h
      have hmem : i ∈ Finset.univ.filter fun j : Fin (d + 1) => 1 < (μ j).val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
      rw [hgt1] at hmem
      exact Finset.notMem_empty i hmem
    have hlen_eq : partLen μ = d := by
      have h1 : ∀ i : Fin (d + 1), (μ i).val = if 0 < (μ i).val then 1 else 0 := fun i => by
        have := hle1 i; split_ifs <;> omega
      have hs : (∑ i : Fin (d + 1), (μ i).val) = partLen μ := by
        calc
          ∑ i : Fin (d + 1), (μ i).val
            = ∑ i : Fin (d + 1), if 0 < (μ i).val then 1 else 0 :=
                Finset.sum_congr rfl fun i _ => h1 i
          _ = ∑ _ ∈ Finset.univ.filter (fun i : Fin (d + 1) => 0 < (μ i).val), 1 :=
                (Finset.sum_filter _ _).symm
          _ = partLen μ := by simp [partLen]
      omega
    have hm1_eq : partMult μ 1 = d := by
      unfold partL at hL
      rw [hlen_eq] at hL
      have hle : partMult μ 1 ≤ partLen μ := by
        unfold partMult partLen
        exact Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      omega
    have hN_eq : partN μ = ctri d := by
      have h0 : ∀ i : Fin (d + 1), 0 < (μ i).val ↔ i.val < d := by
        intro i
        rw [antitone_filter_gt_iff hμ 0 i]
        change i.val < partLen μ ↔ i.val < d
        rw [hlen_eq]
      have hterm : ∀ i : Fin (d + 1), i.val * (μ i).val = if i.val < d then i.val else 0 := fun i => by
        by_cases hi : i.val < d
        · have hpos : 0 < (μ i).val := (h0 i).mpr hi
          have hle := hle1 i
          have : (μ i).val = 1 := by omega
          simp [hi, this]
        · have hzero : (μ i).val = 0 := by
            by_contra hnz
            exact hi ((h0 i).mp (by omega))
          simp [hi, hzero]
      calc
        partN μ = ∑ i : Fin (d + 1), if i.val < d then i.val else 0 :=
            Finset.sum_congr rfl fun i _ => hterm i
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val < d), i.val :=
            (Finset.sum_filter _ _).symm
        _ = ctri d := by
            have hm : (Finset.univ.filter fun i : Fin (d + 1) => i.val < d).map Fin.valEmbedding =
                Finset.range d := by
              ext x
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.valEmbedding_apply, Finset.mem_range]
              exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
            have hs := Finset.sum_map (Finset.univ.filter fun i : Fin (d + 1) => i.val < d) Fin.valEmbedding id
            simp only [Fin.valEmbedding_apply, id_eq] at hs
            rw [← hs, hm, sum_range_id_eq_ctri]
    unfold hookB_col singleRowB
    rw [hlen_eq, hN_eq, Nat.sub_self, pow_zero, one_mul]
    simp only [Nat.sub_zero, zero_add, Finset.range_one, Finset.sum_singleton, qbinom_self,
      Polynomial.one_comp, pow_zero, mul_one]
  · rw [if_neg hL]
    have hLpos : 1 ≤ partL μ := by omega
    unfold hookB_noncol singleRowB
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hLpos)]
    have hrest : (∑ α ∈ (Finset.range (partL μ)).erase 0,
        if α ≤ 0 ∧ 0 - α ≤ partMult μ 1 then
          (X + 1) ^ (partN μ - (partL μ * (partL μ - 1) + partMult μ 1 * partL μ + ctri (partMult μ 1)) +
              ctri (partL μ - α) + (0 - α) * (partL μ - 1 - α)) *
            (∏ i ∈ Finset.range (partL μ - 1), ((X + 1) ^ (i + 1) - X)) *
            (∏ j ∈ Finset.range (partMult μ 1 - (0 - α)), ((X + 1) ^ (partL μ - α + j) - X)) *
            (qbinom (partL μ - 1) α).comp (X + 1) *
            (qbinom (partMult μ 1) (0 - α)).comp (X + 1)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      have hne0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
      simp [hne0]
    rw [hrest, add_zero]
    simp only [Nat.zero_le, Nat.sub_zero, true_and, zero_mul, add_zero, qbinom_zero_right,
      Polynomial.one_comp, mul_one]
    have hgeo : partN μ - (partL μ * (partL μ - 1) + partMult μ 1 * partL μ + ctri (partMult μ 1)) +
        ctri (partL μ) = partN μ - ctri (partLen μ) := by
      have hge := partN_ge_two_one hμ
      have hLm1 : partL μ + partMult μ 1 = partLen μ := by
        have hm1_le : partMult μ 1 ≤ partLen μ := by
          unfold partMult partLen
          exact Finset.card_le_card fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        unfold partL; omega
      have hctri_sum : ctri (partLen μ) = ctri (partL μ) + partMult μ 1 * partL μ + ctri (partMult μ 1) := by
        rw [← hLm1, ← sum_range_id_eq_ctri, Finset.sum_range_add, sum_range_id_eq_ctri,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          sum_range_id_eq_ctri]
        ring
      have h2 := two_mul_ctri (partL μ)
      omega
    have hprod_eq :
        (∏ i ∈ Finset.range (partL μ - 1), ((X + 1 : Polynomial ℤ) ^ (i + 1) - X)) *
          (∏ j ∈ Finset.range (partMult μ 1), ((X + 1 : Polynomial ℤ) ^ (partL μ + j) - X)) =
        ∏ i ∈ Finset.range (partLen μ - 1), ((X + 1 : Polynomial ℤ) ^ (i + 1) - X) := by
      have hadd : partL μ - 1 + partMult μ 1 = partLen μ - 1 := by
        have hm1_le : partMult μ 1 ≤ partLen μ := by
          unfold partMult partLen
          exact Finset.card_le_card fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        unfold partL at hLpos ⊢; omega
      rw [← hadd, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have : partL μ - 1 + j + 1 = partL μ + j := by omega
      rw [this]
    rw [hgeo, mul_assoc, hprod_eq]
    simp only [↓reduceIte]

/-! ### Module 3: Generating functions (`lemma_6_7`..`prop_6_12`), `lemma_6_8`, and Newton q-identity -/

private noncomputable def qbinomEval {K : Type*} [Field K] (n k : ℕ) (q : K) : K :=
  (qbinom n k).eval₂ (Int.castRingHom K) q

private lemma qbinomEval_zero_right {K : Type*} [Field K] (n : ℕ) (q : K) :
    qbinomEval n 0 q = 1 := by
  simp [qbinomEval, qbinom_zero_right]

private lemma qbinomEval_zero_left {K : Type*} [Field K] (k : ℕ) (q : K) :
    qbinomEval 0 (k + 1) q = 0 := by
  simp [qbinomEval, qbinom_zero_left]

private lemma qbinomEval_succ_succ {K : Type*} [Field K] (n k : ℕ) (q : K) :
    qbinomEval (n + 1) (k + 1) q =
      qbinomEval n (k + 1) q + q ^ ((n - k : ℕ) : ℤ) * qbinomEval n k q := by
  simp [qbinomEval, qbinom_succ_succ, zpow_natCast]

private lemma qbinomEval_pascal_left {K : Type*} [Field K] (n k : ℕ) (q : K) :
    qbinomEval (n + 1) (k + 1) q =
      q ^ ((k + 1 : ℕ) : ℤ) * qbinomEval n (k + 1) q + qbinomEval n k q := by
  unfold qbinomEval
  rw [qbinom_pascal_left, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, zpow_natCast]

private lemma qbinomEval_eq_zero_of_lt {K : Type*} [Field K] {n k : ℕ} (h : n < k) (q : K) :
    qbinomEval n k q = 0 := by
  simp [qbinomEval, qbinom_eq_zero_of_lt h]

private noncomputable def qpochInv {K : Type*} [Field K] (a q : K) (k : ℕ) : K :=
  ∏ j ∈ Finset.range k, (1 - a * q ^ (-(j : ℤ)))

private lemma qpochInv_zero {K : Type*} [Field K] (a q : K) : qpochInv a q 0 = 1 := by
  simp [qpochInv]

private lemma qpochInv_succ {K : Type*} [Field K] (a q : K) (k : ℕ) :
    qpochInv a q (k + 1) = qpochInv a q k * (1 - a * q ^ (-(k : ℤ))) := by
  simp [qpochInv, Finset.prod_range_succ]

private lemma qpochInv_succ_shift {K : Type*} [Field K] (a q : K) (hq : q ≠ 0) (k : ℕ) :
    qpochInv a q (k + 1) = (1 - a) * qpochInv (a * q⁻¹) q k := by
  induction k with
  | zero => simp [qpochInv]
  | succ k ih =>
    rw [qpochInv_succ, ih, qpochInv_succ]
    have hpow : a * q⁻¹ * q ^ (-(k : ℤ)) = a * q ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [mul_assoc, ← zpow_neg_one, ← zpow_add₀ hq]
      congr 2
      omega
    rw [hpow]
    ring

private lemma singleRowB_eval₂_eq {K : Type*} [Field K] {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1))
    (hμ : Antitone μ) (t : K) (hq : t + 1 ≠ 0) :
    (singleRowB μ).eval₂ (Int.castRingHom K) t =
      (t + 1) ^ (partN μ : ℤ) * qpochInv ((t + 1)⁻¹ * t) (t + 1) (partLen μ - 1) := by
  let q : K := t + 1
  have hge := partN_ge_ctri_len hμ
  have hprod :
      (∏ i ∈ Finset.range (partLen μ - 1), (q ^ (i + 1) - t)) =
        q ^ (ctri (partLen μ) : ℤ) * qpochInv (q⁻¹ * t) q (partLen μ - 1) := by
    have hterm : ∀ i ∈ Finset.range (partLen μ - 1),
        q ^ (i + 1) - t = q ^ ((i + 1 : ℕ) : ℤ) * (1 - (q⁻¹ * t) * q ^ (-(i : ℤ))) := by
      intro i _
      have hpow : q ^ ((i + 1 : ℕ) : ℤ) * ((q⁻¹ * t) * q ^ (-(i : ℤ))) = t := by
        calc
          q ^ ((i + 1 : ℕ) : ℤ) * ((q⁻¹ * t) * q ^ (-(i : ℤ)))
            = (q ^ ((i + 1 : ℕ) : ℤ) * q⁻¹ * q ^ (-(i : ℤ))) * t := by ring
          _ = q ^ (((i + 1 : ℕ) : ℤ) + (-1) + (-(i : ℤ))) * t := by
                rw [← zpow_neg_one, ← zpow_add₀ hq, ← zpow_add₀ hq]
          _ = t := by
                rw [show (((i + 1 : ℕ) : ℤ) + (-1) + (-(i : ℤ))) = 0 by omega, zpow_zero, one_mul]
      rw [mul_sub, mul_one, hpow, zpow_natCast]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    congr 1
    simp_rw [zpow_natCast]
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum : (∑ i ∈ Finset.range (partLen μ - 1), (i + 1)) = ctri (partLen μ) := by
      rcases hlen : partLen μ with _ | l
      · simp [ctri_zero]
      · simp only [Nat.add_sub_cancel]
        have : (∑ i ∈ Finset.range l, (i + 1)) = (∑ i ∈ Finset.range l, i) + l := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        rw [this, sum_range_id_eq_ctri, ← ctri_succ]
    simp only [hsum]
  unfold singleRowB
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  have hprod_eval :
      (∏ i ∈ Finset.range (partLen μ - 1), ((X + 1 : Polynomial ℤ) ^ (i + 1) - X)).eval₂
          (Int.castRingHom K) t =
        ∏ i ∈ Finset.range (partLen μ - 1), (q ^ (i + 1) - t) := by
    induction (partLen μ - 1) with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Polynomial.eval₂_mul, ih, Finset.prod_range_succ,
        Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X,
        Polynomial.eval₂_one]
  have hx1 : ((X + 1 : Polynomial ℤ).eval₂ (Int.castRingHom K) t) = q := by simp [q]
  rw [hx1, hprod_eval, hprod, ← zpow_natCast q (partN μ - ctri (partLen μ)), ← mul_assoc, ← zpow_add₀ hq]
  congr 2
  omega

private lemma lemma_6_7 (a m : ℕ) {K : Type*} [Field K] (q : K) (hq : q ≠ 0) :
    (∑ r ∈ Finset.range (m + 1),
      Polynomial.C (q ^ ((ctri (r + 1) : ℤ) - (r * (a + m) : ℤ)) * qbinomEval m r q) * Polynomial.X ^ r) =
      ∏ j ∈ Finset.range m, (1 + Polynomial.C (q ^ (-((a + j : ℕ) : ℤ))) * Polynomial.X) := by
  induction m with
  | zero => simp [ctri_one, qbinomEval_zero_right]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, mul_add, mul_one]
    have hmulX :
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.C (q ^ ((ctri (r + 1) : ℤ) - (r * (a + m) : ℤ)) * qbinomEval m r q) * Polynomial.X ^ r) *
          (Polynomial.C (q ^ (-((a + m : ℕ) : ℤ))) * Polynomial.X) =
        ∑ r ∈ Finset.range (m + 1),
          Polynomial.C (q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (a + (m + 1)) : ℤ)) *
            qbinomEval m r q) * Polynomial.X ^ (r + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hexp : (ctri (r + 1) : ℤ) - (r * (a + m) : ℤ) + (-((a + m : ℕ) : ℤ)) =
          (ctri (r + 2) : ℤ) - ((r + 1) * (a + (m + 1)) : ℤ) := by
        have hc : ctri (r + 2) = ctri (r + 1) + (r + 1) := ctri_succ (r + 1)
        push_cast [hc]
        ring
      calc
        Polynomial.C (q ^ ((ctri (r + 1) : ℤ) - (r * (a + m) : ℤ)) * qbinomEval m r q) * Polynomial.X ^ r *
            (Polynomial.C (q ^ (-((a + m : ℕ) : ℤ))) * Polynomial.X)
          = (Polynomial.C (q ^ ((ctri (r + 1) : ℤ) - (r * (a + m) : ℤ)) * qbinomEval m r q) *
              Polynomial.C (q ^ (-((a + m : ℕ) : ℤ)))) * (Polynomial.X ^ r * Polynomial.X) := by ring
        _ = Polynomial.C ((q ^ ((ctri (r + 1) : ℤ) - (r * (a + m) : ℤ)) * q ^ (-((a + m : ℕ) : ℤ))) *
              qbinomEval m r q) * (Polynomial.X ^ r * Polynomial.X) := by
              rw [← Polynomial.C_mul]; congr 2; ring
        _ = Polynomial.C (q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (a + (m + 1)) : ℤ)) *
              qbinomEval m r q) * Polynomial.X ^ (r + 1) := by
              rw [← pow_succ, ← zpow_add₀ hq, hexp]
    rw [hmulX, Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    have hsplit :
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.C (q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (a + (m + 1)) : ℤ)) *
            qbinomEval (m + 1) (r + 1) q) * Polynomial.X ^ (r + 1)) =
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.C (q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (a + m) : ℤ)) *
            qbinomEval m (r + 1) q) * Polynomial.X ^ (r + 1)) +
        ∑ r ∈ Finset.range (m + 1),
          Polynomial.C (q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (a + (m + 1)) : ℤ)) *
            qbinomEval m r q) * Polynomial.X ^ (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [qbinomEval_pascal_left, mul_add, ← mul_assoc, ← zpow_add₀ hq]
      have hexp2 : ((ctri (r + 2) : ℤ) - ((r + 1) * (a + (m + 1)) : ℤ)) + ((r + 1 : ℕ) : ℤ) =
          (ctri (r + 2) : ℤ) - ((r + 1) * (a + m) : ℤ) := by
        push_cast; ring
      rw [hexp2, Polynomial.C_add, add_mul]
    rw [hsplit]
    have htop0 : qbinomEval m (m + 1) q = 0 := qbinomEval_eq_zero_of_lt (Nat.lt_succ_self m) q
    rw [Finset.sum_range_succ (fun r => Polynomial.C (q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (a + m) : ℤ)) *
        qbinomEval m (r + 1) q) * Polynomial.X ^ (r + 1)) m]
    have hm1_term : Polynomial.C (q ^ ((ctri (m + 2) : ℤ) - ((m + 1) * (a + m) : ℤ)) *
        qbinomEval m (m + 1) q) * Polynomial.X ^ (m + 1) = 0 := by
      rw [htop0, mul_zero, Polynomial.C_0, zero_mul]
    rw [hm1_term, add_zero, Finset.sum_range_succ' (fun r =>
        Polynomial.C (q ^ ((ctri (r + 1) : ℤ) - (r * (a + m) : ℤ)) * qbinomEval m r q) * Polynomial.X ^ r) m]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    have h0 : Polynomial.C (q ^ ((ctri (0 + 1) : ℤ) - (0 * (a + m) : ℤ)) * qbinomEval m 0 q) *
        Polynomial.X ^ 0 =
        Polynomial.C (q ^ ((ctri (0 + 1) : ℤ) - (0 * (a + (m + 1)) : ℤ)) *
          qbinomEval (m + 1) 0 q) * Polynomial.X ^ 0 := by
      simp [qbinomEval_zero_right]
    rw [h0]
    ring

private noncomputable def F_gen {K : Type*} [Field K] (n m : ℕ) (q t : K) : Polynomial K :=
  ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (m + 1),
    Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
      q ^ ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) *
      qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)

private noncomputable def S_gen {K : Type*} [Field K] (n m : ℕ) (q t : K) : Polynomial K :=
  ∑ r ∈ Finset.range (m + 1),
    Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
      q ^ ((ctri (r + 1) : ℤ) - (r * (n + m) : ℤ))) * Polynomial.X ^ r

private lemma comp_C_mul_X {K : Type*} [Field K] (q : K) (_hq : q ≠ 0) (_P : Polynomial K) :
    ∀ s : Finset ℕ, ∀ f : ℕ → K,
      (∑ k ∈ s, Polynomial.C (f k) * Polynomial.X ^ k).comp (Polynomial.C q⁻¹ * Polynomial.X) =
        ∑ k ∈ s, Polynomial.C (f k * q ^ (-(k : ℤ))) * Polynomial.X ^ k := by
  classical
  intro s f
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Polynomial.add_comp, ih, Finset.sum_insert hk]
    congr 1
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul]
    congr 2
    ring

private lemma F_gen_comp {K : Type*} [Field K] (n m : ℕ) (q t : K) (hq : q ≠ 0) :
    (F_gen n m q t).comp (Polynomial.C q⁻¹ * Polynomial.X) =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (m + 1),
        Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
          q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
          qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b) := by
  unfold F_gen
  have h1 : ∀ a ∈ Finset.range n,
      (∑ b ∈ Finset.range (m + 1),
        Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
          q ^ ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) *
          qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)).comp
          (Polynomial.C q⁻¹ * Polynomial.X) =
      ∑ b ∈ Finset.range (m + 1),
        Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
          q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
          qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b) := by
    intro a _
    have hsum : ∀ s : Finset ℕ,
        (∑ b ∈ s, Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
          q ^ ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) *
          qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)).comp
            (Polynomial.C q⁻¹ * Polynomial.X) =
        ∑ b ∈ s, Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
          q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
          qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b s hb ih =>
        rw [Finset.sum_insert hb, Polynomial.add_comp, ih, Finset.sum_insert hb]
        congr 1
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow,
          ← mul_assoc, ← Polynomial.C_mul, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul]
        have hexp : ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) +
            (-1 : ℤ) * ((a + b : ℕ) : ℤ) =
            (ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ) := by
          push_cast; ring
        have hcalc : qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) *
              qbinomEval (n - 1) a q * qbinomEval m b q *
              q ^ ((-1 : ℤ) * ((a + b : ℕ) : ℤ)) =
            qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
              qbinomEval (n - 1) a q * qbinomEval m b q := by
          calc
            qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
                  q ^ ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) *
                  qbinomEval (n - 1) a q * qbinomEval m b q *
                  q ^ ((-1 : ℤ) * ((a + b : ℕ) : ℤ))
              = qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
                  (q ^ ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) *
                    q ^ ((-1 : ℤ) * ((a + b : ℕ) : ℤ))) *
                  qbinomEval (n - 1) a q * qbinomEval m b q := by ring
            _ = qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
                  q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
                  qbinomEval (n - 1) a q * qbinomEval m b q := by
                  rw [← zpow_add₀ hq, hexp]
        rw [hcalc]
    exact hsum (Finset.range (m + 1))
  have houter : ∀ s : Finset ℕ,
      (∑ a ∈ s, ∑ b ∈ Finset.range (m + 1),
        Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
          q ^ ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) *
          qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)).comp
          (Polynomial.C q⁻¹ * Polynomial.X) =
      ∑ a ∈ s,
        (∑ b ∈ Finset.range (m + 1),
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) *
            qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)).comp
          (Polynomial.C q⁻¹ * Polynomial.X) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.add_comp, ih, Finset.sum_insert ha]
  rw [houter, Finset.sum_congr rfl h1]

private lemma lemma_6_9 (n m : ℕ) {K : Type*} [Field K] (q t : K) (hq : q ≠ 0) :
    F_gen n (m + 1) q t =
      (1 + Polynomial.C q⁻¹ * Polynomial.X) * (F_gen n m q t).comp (Polynomial.C q⁻¹ * Polynomial.X) -
        Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) * F_gen n m q t := by
  rw [F_gen_comp n m q t hq]
  unfold F_gen
  have hterm : ∀ a ∈ Finset.range n,
      (∑ b ∈ Finset.range (m + 2),
        Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m + 1 - b) *
          q ^ ((ctri (a + 1) : ℤ) - (a * (n + (m + 1)) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
          qbinomEval (n - 1) a q * qbinomEval (m + 1) b q) * Polynomial.X ^ (a + b)) =
      (1 + Polynomial.C q⁻¹ * Polynomial.X) *
        (∑ b ∈ Finset.range (m + 1),
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
            qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)) -
      Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) *
        (∑ b ∈ Finset.range (m + 1),
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) *
            qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)) := by
    intro a ha
    have han : a < n := Finset.mem_range.mp ha
    have h1_split :
        (∑ b ∈ Finset.range (m + 2),
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m + 1 - b) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + (m + 1)) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
            qbinomEval (n - 1) a q * qbinomEval (m + 1) b q) * Polynomial.X ^ (a + b)) =
        (∑ b ∈ Finset.range (m + 1),
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m + 1 - b) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
            qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)) +
        ∑ b ∈ Finset.range (m + 1),
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ) - 1) *
            qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b + 1) := by
      rw [Finset.sum_range_succ']
      have h0_eq :
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m + 1 - 0) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + (m + 1)) : ℤ) + (ctri 0 : ℤ) - (0 * (m + 1) : ℤ)) *
            qbinomEval (n - 1) a q * qbinomEval (m + 1) 0 q) * Polynomial.X ^ (a + 0) =
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m + 1 - 0) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri 0 : ℤ) - (0 * (m + 1) : ℤ)) *
            qbinomEval (n - 1) a q * qbinomEval m 0 q) * Polynomial.X ^ (a + 0) := by
        simp [qbinomEval_zero_right, add_assoc]
      have hsucc_eq :
          (∑ b ∈ Finset.range (m + 1),
            Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m + 1 - (b + 1)) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + (m + 1)) : ℤ) + (ctri (b + 1) : ℤ) - ((b + 1) * (m + 1) : ℤ)) *
              qbinomEval (n - 1) a q * qbinomEval (m + 1) (b + 1) q) * Polynomial.X ^ (a + (b + 1))) =
          (∑ b ∈ Finset.range (m + 1),
            Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri (b + 1) : ℤ) - ((b + 1) * (m + 1) : ℤ)) *
              qbinomEval (n - 1) a q * qbinomEval m (b + 1) q) * Polynomial.X ^ (a + (b + 1))) +
          ∑ b ∈ Finset.range (m + 1),
            Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ) - 1) *
              qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        rw [Nat.add_sub_add_right, qbinomEval_succ_succ, mul_add, Polynomial.C_add, add_mul]
        congr 1
        rw [← add_assoc a b 1]
        congr 2
        have hc : ctri (b + 1) = ctri b + b := ctri_succ b
        have hexp : ((ctri (a + 1) : ℤ) - (a * (n + (m + 1)) : ℤ) + (ctri (b + 1) : ℤ) -
            ((b + 1) * (m + 1) : ℤ)) + ((m - b : ℕ) : ℤ) =
            (ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ) - 1 := by
          push_cast [hc, Nat.cast_sub hbm]; ring
        rw [show (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + (m + 1)) : ℤ) + (ctri (b + 1) : ℤ) - ((b + 1) * (m + 1) : ℤ)) *
            qbinomEval (n - 1) a q * (q ^ ((m - b : ℕ) : ℤ) * qbinomEval m b q)) =
            qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
            (q ^ ((ctri (a + 1) : ℤ) - (a * (n + (m + 1)) : ℤ) + (ctri (b + 1) : ℤ) - ((b + 1) * (m + 1) : ℤ)) *
              q ^ ((m - b : ℕ) : ℤ)) *
            qbinomEval (n - 1) a q * qbinomEval m b q by ring]
        rw [← zpow_add₀ hq, hexp]
      have hshift_first :
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m + 1 - 0) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri 0 : ℤ) - (0 * (m + 1) : ℤ)) *
            qbinomEval (n - 1) a q * qbinomEval m 0 q) * Polynomial.X ^ (a + 0) +
          ∑ b ∈ Finset.range (m + 1),
            Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri (b + 1) : ℤ) - ((b + 1) * (m + 1) : ℤ)) *
              qbinomEval (n - 1) a q * qbinomEval m (b + 1) q) * Polynomial.X ^ (a + (b + 1)) =
          ∑ b ∈ Finset.range (m + 1),
            Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m + 1 - b) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
              qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b) := by
        have hdrop :
            (∑ b ∈ Finset.range (m + 1),
              Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
                q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri (b + 1) : ℤ) - ((b + 1) * (m + 1) : ℤ)) *
                qbinomEval (n - 1) a q * qbinomEval m (b + 1) q) * Polynomial.X ^ (a + (b + 1))) =
            ∑ b ∈ Finset.range m,
              Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m + 1 - (b + 1)) *
                q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri (b + 1) : ℤ) - ((b + 1) * (m + 1) : ℤ)) *
                qbinomEval (n - 1) a q * qbinomEval m (b + 1) q) * Polynomial.X ^ (a + (b + 1)) := by
          rw [Finset.sum_range_succ (fun b => _) m]
          have hm_zero : qbinomEval m (m + 1) q = 0 := qbinomEval_eq_zero_of_lt (Nat.lt_succ_self m) q
          simp only [hm_zero, mul_zero, Polynomial.C_0, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Nat.add_sub_add_right]
        rw [hdrop, add_comm]
        symm
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      rw [h0_eq, hsucc_eq, add_right_comm, add_comm _ (Polynomial.C _ * Polynomial.X ^ (a + 0)), hshift_first]
    have hF1_split :
        (∑ b ∈ Finset.range (m + 1),
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m + 1 - b) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
            qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)) =
        (∑ b ∈ Finset.range (m + 1),
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
            qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)) -
        Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) *
          (∑ b ∈ Finset.range (m + 1),
            Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) *
              qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hm1b : m + 1 - b = (m - b) + 1 := by omega
      rw [hm1b, qpochInv_succ, mul_sub, mul_one, sub_mul, sub_mul, sub_mul, Polynomial.C_sub, sub_mul]
      congr 1
      conv_rhs => rw [← mul_assoc, ← Polynomial.C_mul]
      congr 2
      have hexp : (-((n - a : ℕ) : ℤ)) + (-((m - b : ℕ) : ℤ)) +
          ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) =
          (-((n + m : ℕ) : ℤ)) + ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ)) := by
        have ha_le : a ≤ n := by omega
        push_cast [Nat.cast_sub ha_le, Nat.cast_sub hbm]
        ring
      calc
        qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              (q ^ (-((n - a : ℕ) : ℤ)) * t * q ^ (-((m - b : ℕ) : ℤ))) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
              qbinomEval (n - 1) a q * qbinomEval m b q
          = qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              (q ^ (-((n - a : ℕ) : ℤ)) * q ^ (-((m - b : ℕ) : ℤ)) *
                q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ))) *
              t * qbinomEval (n - 1) a q * qbinomEval m b q := by ring
        _ = qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              (q ^ (-((n + m : ℕ) : ℤ)) *
                q ^ ((ctri (a + 1) : ℤ) - (a * (n + m) : ℤ) + (ctri b : ℤ) - (b * m : ℤ))) *
              t * qbinomEval (n - 1) a q * qbinomEval m b q := by
              rw [← zpow_add₀ hq, ← zpow_add₀ hq, hexp, ← zpow_add₀ hq]
        _ = _ := by ring
    have hF2_mul :
        (∑ b ∈ Finset.range (m + 1),
          Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
            q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ) - 1) *
            qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b + 1)) =
        (Polynomial.C q⁻¹ * Polynomial.X) *
          ∑ b ∈ Finset.range (m + 1),
            Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
              qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sub_eq_add_neg, zpow_add₀ hq, zpow_neg_one, pow_succ]
      conv_rhs =>
        rw [show Polynomial.C q⁻¹ * Polynomial.X *
            (Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
              qbinomEval (n - 1) a q * qbinomEval m b q) * Polynomial.X ^ (a + b)) =
          (Polynomial.C q⁻¹ * Polynomial.C (qpochInv (q ^ (-((n - a : ℕ) : ℤ)) * t) q (m - b) *
              q ^ ((ctri (a + 1) : ℤ) - (a * (n + m + 1) : ℤ) + (ctri b : ℤ) - (b * (m + 1) : ℤ)) *
              qbinomEval (n - 1) a q * qbinomEval m b q)) * (Polynomial.X ^ (a + b) * Polynomial.X) by ring,
          ← Polynomial.C_mul]
      congr 2
      ring
    rw [h1_split, hF1_split, hF2_mul]
    ring
  conv_lhs => simp only [Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma S_gen_comp {K : Type*} [Field K] (n m : ℕ) (q t : K) (hq : q ≠ 0) :
    (S_gen n m q t).comp (Polynomial.C q⁻¹ * Polynomial.X) =
      ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
          q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ))) * Polynomial.X ^ r := by
  unfold S_gen
  rw [comp_C_mul_X q hq (0 : Polynomial K)]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 2
  have hexp : ((ctri (r + 1) : ℤ) - (r * (n + m) : ℤ)) + (-(r : ℤ)) =
      (ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ) := by
    ring
  calc
    qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
        q ^ ((ctri (r + 1) : ℤ) - (r * (n + m) : ℤ)) * q ^ (-(r : ℤ))
      = qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
          (q ^ ((ctri (r + 1) : ℤ) - (r * (n + m) : ℤ)) * q ^ (-(r : ℤ))) := by ring
    _ = qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
          q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ)) := by
          rw [← zpow_add₀ hq, hexp]

private lemma lemma_6_10 (n m : ℕ) (hn : 1 ≤ n) {K : Type*} [Field K] (q t : K) (hq : q ≠ 0) :
    S_gen n (m + 1) q t =
      (1 + Polynomial.C (q ^ (-(n : ℤ))) * Polynomial.X) * (S_gen n m q t).comp (Polynomial.C q⁻¹ * Polynomial.X) -
        Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) * S_gen n m q t := by
  rw [S_gen_comp n m q t hq]
  unfold S_gen
  have h1_split :
      (∑ r ∈ Finset.range (m + 2),
        Polynomial.C (qbinomEval (m + 1) r q * qpochInv (q⁻¹ * t) q (n + (m + 1) - r - 1) *
          q ^ ((ctri (r + 1) : ℤ) - (r * (n + (m + 1)) : ℤ))) * Polynomial.X ^ r) =
      (∑ r ∈ Finset.range (m + 1),
        Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r) *
          q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ))) * Polynomial.X ^ r) +
      ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
          q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ) - (n : ℤ))) * Polynomial.X ^ (r + 1) := by
    rw [Finset.sum_range_succ']
    have h0_eq :
        Polynomial.C (qbinomEval (m + 1) 0 q * qpochInv (q⁻¹ * t) q (n + (m + 1) - 0 - 1) *
          q ^ ((ctri (0 + 1) : ℤ) - (0 * (n + (m + 1)) : ℤ))) * Polynomial.X ^ 0 =
        Polynomial.C (qbinomEval m 0 q * qpochInv (q⁻¹ * t) q (n + m - 0) *
          q ^ ((ctri (0 + 1) : ℤ) - (0 * (n + m + 1) : ℤ))) * Polynomial.X ^ 0 := by
      simp [qbinomEval_zero_right]
    have hsucc_eq :
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.C (qbinomEval (m + 1) (r + 1) q * qpochInv (q⁻¹ * t) q (n + (m + 1) - (r + 1) - 1) *
            q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (n + (m + 1)) : ℤ))) * Polynomial.X ^ (r + 1)) =
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.C (qbinomEval m (r + 1) q * qpochInv (q⁻¹ * t) q (n + m - (r + 1)) *
            q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (n + m + 1) : ℤ))) * Polynomial.X ^ (r + 1)) +
        ∑ r ∈ Finset.range (m + 1),
          Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
            q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ) - (n : ℤ))) * Polynomial.X ^ (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [qbinomEval_succ_succ, add_mul, add_mul, Polynomial.C_add, add_mul]
      have hsub1 : n + (m + 1) - (r + 1) - 1 = n + m - (r + 1) := by omega
      have hsub2 : n + (m + 1) - (r + 1) - 1 = n + m - r - 1 := by omega
      congr 1
      · rw [hsub1, add_assoc (n : ℤ)]
      · rw [hsub2]
        have hc : ctri (r + 2) = ctri (r + 1) + (r + 1) := ctri_succ (r + 1)
        have hexp : ((ctri (r + 2) : ℤ) - ((r + 1) * (n + (m + 1)) : ℤ)) + ((m - r : ℕ) : ℤ) =
            (ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ) - (n : ℤ) := by
          push_cast [hc, Nat.cast_sub hrm]; ring
        congr 2
        calc
          q ^ ((m - r : ℕ) : ℤ) * qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
              q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (n + (m + 1)) : ℤ))
            = qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
                (q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (n + (m + 1)) : ℤ)) * q ^ ((m - r : ℕ) : ℤ)) := by ring
          _ = qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
                q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ) - (n : ℤ)) := by
                rw [← zpow_add₀ hq, hexp]
    have hdrop :
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.C (qbinomEval m (r + 1) q * qpochInv (q⁻¹ * t) q (n + m - (r + 1)) *
            q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (n + m + 1) : ℤ))) * Polynomial.X ^ (r + 1)) =
        ∑ r ∈ Finset.range m,
          Polynomial.C (qbinomEval m (r + 1) q * qpochInv (q⁻¹ * t) q (n + m - (r + 1)) *
            q ^ ((ctri (r + 2) : ℤ) - ((r + 1) * (n + m + 1) : ℤ))) * Polynomial.X ^ (r + 1) := by
      rw [Finset.sum_range_succ (fun r => _) m]
      have hm_zero : qbinomEval m (m + 1) q = 0 := qbinomEval_eq_zero_of_lt (Nat.lt_succ_self m) q
      simp [hm_zero]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    rw [h0_eq, hsucc_eq, hdrop, add_right_comm]
    congr 1
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  have hS1 :
      (∑ r ∈ Finset.range (m + 1),
        Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r) *
          q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ))) * Polynomial.X ^ r) =
      (∑ r ∈ Finset.range (m + 1),
        Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
          q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ))) * Polynomial.X ^ r) -
      Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) *
        ∑ r ∈ Finset.range (m + 1),
          Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
            q ^ ((ctri (r + 1) : ℤ) - (r * (n + m) : ℤ))) * Polynomial.X ^ r := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpos : 1 ≤ n + m - r := by omega
    rw [show n + m - r = (n + m - r - 1) + 1 by omega, qpochInv_succ, mul_sub, mul_one, mul_sub,
      sub_mul, Polynomial.C_sub, sub_mul]
    congr 1
    conv_rhs => rw [Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hexp : (-1 : ℤ) + (-((n + m - r - 1 : ℕ) : ℤ)) + ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ)) =
        (-((n + m : ℕ) : ℤ)) + ((ctri (r + 1) : ℤ) - (r * (n + m) : ℤ)) := by
      have h1 : n + m - r - 1 ≤ n + m := by omega
      push_cast [show n + m - r - 1 = n + m - (r + 1) by omega, Nat.cast_sub (show r + 1 ≤ n + m by omega)]
      ring
    calc
      qbinomEval m r q * (qpochInv (q⁻¹ * t) q (n + m - r - 1) *
            (q⁻¹ * t * q ^ (-((n + m - r - 1 : ℕ) : ℤ)))) *
            q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ))
        = qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
            (q⁻¹ * q ^ (-((n + m - r - 1 : ℕ) : ℤ)) *
              q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ))) * t := by ring
      _ = qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
            (q ^ (-((n + m : ℕ) : ℤ)) * q ^ ((ctri (r + 1) : ℤ) - (r * (n + m) : ℤ))) * t := by
            rw [← zpow_neg_one, ← zpow_add₀ hq, ← zpow_add₀ hq, hexp, ← zpow_add₀ hq]
      _ = _ := by ring
  have hS2 :
      (∑ r ∈ Finset.range (m + 1),
        Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
          q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ) - (n : ℤ))) * Polynomial.X ^ (r + 1)) =
      (Polynomial.C (q ^ (-(n : ℤ))) * Polynomial.X) *
        ∑ r ∈ Finset.range (m + 1),
          Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
            q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ))) * Polynomial.X ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sub_eq_add_neg, zpow_add₀ hq, pow_succ]
    conv_rhs =>
      rw [show Polynomial.C (q ^ (-(n : ℤ))) * Polynomial.X *
          (Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
            q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ))) * Polynomial.X ^ r) =
        (Polynomial.C (q ^ (-(n : ℤ))) * Polynomial.C (qbinomEval m r q * qpochInv (q⁻¹ * t) q (n + m - r - 1) *
            q ^ ((ctri (r + 1) : ℤ) - (r * (n + m + 1) : ℤ)))) * (Polynomial.X ^ r * Polynomial.X) by ring,
        ← Polynomial.C_mul]
    congr 2
    ring
  conv_lhs => simp only [Nat.cast_add, Nat.cast_one]
  rw [h1_split, hS1, hS2]
  ring

private lemma prop_6_11 (n m : ℕ) (hn : 1 ≤ n) {K : Type*} [Field K] (q t : K) (hq : q ≠ 0) :
    Polynomial.C (qpochInv (q⁻¹ * t) q (n - 1)) * F_gen n m q t =
      S_gen n m q t *
        ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X) := by
  induction m with
  | zero =>
    have hF0 : F_gen n 0 q t =
        ∑ a ∈ Finset.range n,
          Polynomial.C (q ^ ((ctri (a + 1) : ℤ) - (a * n : ℤ)) * qbinomEval (n - 1) a q) * Polynomial.X ^ a := by
      unfold F_gen
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [qpochInv_zero, ctri_zero, qbinomEval_zero_right]
    have hS0 : S_gen n 0 q t = Polynomial.C (qpochInv (q⁻¹ * t) q (n - 1)) := by
      unfold S_gen
      simp [qbinomEval_zero_right, ctri_one]
    have h67 := lemma_6_7 1 (n - 1) q hq
    simp only [Nat.cast_one] at h67
    rw [show n - 1 + 1 = n by omega, show (1 : ℤ) + ((n - 1 : ℕ) : ℤ) = (n : ℤ) by omega] at h67
    have h67' :
        (∑ r ∈ Finset.range n,
          Polynomial.C (q ^ ((ctri (r + 1) : ℤ) - (r * n : ℤ)) * qbinomEval (n - 1) r q) * Polynomial.X ^ r) =
          ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X) := by
      rw [h67]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Nat.add_comm 1 j]
    rw [hF0, hS0, h67']
  | succ m ih =>
    rw [lemma_6_9 n m q t hq, lemma_6_10 n m hn q t hq]
    have ih_comp := congrArg (fun p : Polynomial K => p.comp (Polynomial.C q⁻¹ * Polynomial.X)) ih
    simp only [Polynomial.mul_comp, Polynomial.C_comp] at ih_comp
    have hprod_comp :
        (∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X)).comp
            (Polynomial.C q⁻¹ * Polynomial.X) =
          ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 2 : ℕ) : ℤ))) * Polynomial.X) := by
      induction (n - 1) with
      | zero => simp
      | succ k ihk =>
        rw [Finset.prod_range_succ, Polynomial.mul_comp, ihk, Finset.prod_range_succ]
        congr 1
        rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, ← zpow_neg_one, ← zpow_add₀ hq]
        congr 3
    have htele :
        (1 + Polynomial.C q⁻¹ * Polynomial.X) *
          (∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 2 : ℕ) : ℤ))) * Polynomial.X)) =
        (1 + Polynomial.C (q ^ (-(n : ℤ))) * Polynomial.X) *
          ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X) := by
      have h1 : (1 + Polynomial.C q⁻¹ * Polynomial.X) *
          (∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 2 : ℕ) : ℤ))) * Polynomial.X)) =
          ∏ j ∈ Finset.range n, (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X) := by
        have : n = (n - 1) + 1 := by omega
        conv_rhs => rw [this, Finset.prod_range_succ']
        simp
        ring
      have h2 : ∏ j ∈ Finset.range n, (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X) =
          (1 + Polynomial.C (q ^ (-(n : ℤ))) * Polynomial.X) *
            ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, Finset.prod_range_succ, show n - 1 + 1 = n by omega]
        ring
      exact h1.trans h2
    calc
      Polynomial.C (qpochInv (q⁻¹ * t) q (n - 1)) *
          ((1 + Polynomial.C q⁻¹ * Polynomial.X) * (F_gen n m q t).comp (Polynomial.C q⁻¹ * Polynomial.X) -
            Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) * F_gen n m q t)
        = (1 + Polynomial.C q⁻¹ * Polynomial.X) *
            (Polynomial.C (qpochInv (q⁻¹ * t) q (n - 1)) * (F_gen n m q t).comp (Polynomial.C q⁻¹ * Polynomial.X)) -
          Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) *
            (Polynomial.C (qpochInv (q⁻¹ * t) q (n - 1)) * F_gen n m q t) := by ring
      _ = (1 + Polynomial.C q⁻¹ * Polynomial.X) *
            ((S_gen n m q t).comp (Polynomial.C q⁻¹ * Polynomial.X) *
              ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 2 : ℕ) : ℤ))) * Polynomial.X)) -
          Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) *
            (S_gen n m q t *
              ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X)) := by
            rw [ih_comp, hprod_comp, ih]
      _ = ((1 + Polynomial.C (q ^ (-(n : ℤ))) * Polynomial.X) * (S_gen n m q t).comp (Polynomial.C q⁻¹ * Polynomial.X) -
            Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) * S_gen n m q t) *
            ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X) := by
            calc
              (1 + Polynomial.C q⁻¹ * Polynomial.X) *
                  ((S_gen n m q t).comp (Polynomial.C q⁻¹ * Polynomial.X) *
                    ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 2 : ℕ) : ℤ))) * Polynomial.X)) -
                Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) *
                  (S_gen n m q t *
                    ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X))
                = (S_gen n m q t).comp (Polynomial.C q⁻¹ * Polynomial.X) *
                    ((1 + Polynomial.C q⁻¹ * Polynomial.X) *
                      ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 2 : ℕ) : ℤ))) * Polynomial.X)) -
                  Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) * S_gen n m q t *
                    ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X) := by ring
              _ = (S_gen n m q t).comp (Polynomial.C q⁻¹ * Polynomial.X) *
                    ((1 + Polynomial.C (q ^ (-(n : ℤ))) * Polynomial.X) *
                      ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X)) -
                  Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) * S_gen n m q t *
                    ∏ j ∈ Finset.range (n - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X) := by
                    rw [htele]
              _ = _ := by ring

private lemma prop_6_12 (d k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d - 1) :
    hookB_col d k + hookB_col d (k - 1) =
      (∏ i ∈ Finset.range (d - k - 1), ((X + 1 : Polynomial ℤ) ^ (i + 1) - X)) *
        (qbinom d k).comp (X + 1) := by
  unfold hookB_col
  have hk_prev : d - (k - 1) - 1 = d - k := by omega
  have hprod_split :
      (∏ i ∈ Finset.range (d - (k - 1) - 1), ((X + 1 : Polynomial ℤ) ^ (i + 1) - X)) =
        (∏ i ∈ Finset.range (d - k - 1), ((X + 1 : Polynomial ℤ) ^ (i + 1) - X)) *
          ((X + 1 : Polynomial ℤ) ^ (d - k) - X) := by
    rw [hk_prev, show d - k = (d - k - 1) + 1 by omega, Finset.prod_range_succ,
      show d - k - 1 + 1 = d - k by omega]
  rw [hprod_split, mul_assoc, ← mul_add]
  congr 1
  have hsum2 :
      ((X + 1 : Polynomial ℤ) ^ (d - k) - X) *
        (∑ j ∈ Finset.range (k - 1 + 1), (qbinom (d - 1 - j) (d - (k - 1) - 1)).comp (X + 1) * X ^ j) =
      (∑ j ∈ Finset.range k,
        (X + 1) ^ (d - k) * (qbinom (d - 1 - j) (d - k)).comp (X + 1) * X ^ j) -
      ∑ j ∈ Finset.range k,
        (qbinom (d - 1 - j) (d - k)).comp (X + 1) * X ^ (j + 1) := by
    rw [show k - 1 + 1 = k by omega, hk_prev, sub_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]; ring
  rw [hsum2]
  have h1 :
      (∑ j ∈ Finset.range (k + 1), (qbinom (d - 1 - j) (d - k - 1)).comp (X + 1) * X ^ j) +
        (∑ j ∈ Finset.range k, (X + 1) ^ (d - k) * (qbinom (d - 1 - j) (d - k)).comp (X + 1) * X ^ j) =
      X ^ k + ∑ j ∈ Finset.range k, (qbinom (d - j) (d - k)).comp (X + 1) * X ^ j := by
    rw [Finset.sum_range_succ (fun j => (qbinom (d - 1 - j) (d - k - 1)).comp (X + 1) * X ^ j) k,
      show d - 1 - k = d - k - 1 by omega, qbinom_self, Polynomial.one_comp, one_mul,
      add_comm _ (X ^ k), add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hpas := qbinom_pascal_left (d - 1 - j) (d - k - 1)
    have he1 : d - 1 - j + 1 = d - j := by omega
    have he2 : d - k - 1 + 1 = d - k := by omega
    rw [he1, he2] at hpas
    have hcomp := congrArg (fun p : Polynomial ℤ => p.comp (X + 1)) hpas
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_pow_comp] at hcomp
    rw [hcomp]
    ring
  rw [← add_sub_assoc, h1]
  have hk_eq : k = k - 1 + 1 := by omega
  have hrange_k : Finset.range k = Finset.range (k - 1 + 1) := by rw [← hk_eq]
  rw [hrange_k,
    Finset.sum_range_succ' (fun j => (qbinom (d - j) (d - k)).comp (X + 1) * X ^ j) (k - 1),
    Finset.sum_range_succ (fun j => (qbinom (d - 1 - j) (d - k)).comp (X + 1) * X ^ (j + 1)) (k - 1),
    Nat.sub_zero, show d - 1 - (k - 1) = d - k by omega, qbinom_self, Polynomial.one_comp, one_mul,
    ← hk_eq]
  have hmatch :
      (∑ j ∈ Finset.range (k - 1), (qbinom (d - (j + 1)) (d - k)).comp (X + 1) * X ^ (j + 1)) =
      ∑ j ∈ Finset.range (k - 1), (qbinom (d - 1 - j) (d - k)).comp (X + 1) * X ^ (j + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show d - (j + 1) = d - 1 - j by omega]
  rw [hmatch, qbinom_symm (by omega : k ≤ d)]
  ring

private lemma col_alt_prod (r : ℕ) :
    (∑ m ∈ Finset.range (r + 1),
      (-1 : Polynomial ℤ) ^ (r - m) * (qbinom r m).comp (X + 1) *
        ∏ i ∈ Finset.range m, ((X + 1 : Polynomial ℤ) ^ i - X)) = (-X) ^ r := by
  induction r with
  | zero => simp [qbinom_zero_right]
  | succ r ih =>
    have hsplit :
        (∑ m ∈ Finset.range (r + 2),
          (-1 : Polynomial ℤ) ^ (r + 1 - m) * (qbinom (r + 1) m).comp (X + 1) *
            ∏ i ∈ Finset.range m, ((X + 1 : Polynomial ℤ) ^ i - X)) =
        (∑ m ∈ Finset.range (r + 1),
          (-1 : Polynomial ℤ) ^ (r + 1 - m) * ((X + 1) ^ m * (qbinom r m).comp (X + 1)) *
            ∏ i ∈ Finset.range m, ((X + 1 : Polynomial ℤ) ^ i - X)) +
        ∑ m ∈ Finset.range (r + 1),
          (-1 : Polynomial ℤ) ^ (r - m) * (qbinom r m).comp (X + 1) *
            ∏ i ∈ Finset.range (m + 1), ((X + 1 : Polynomial ℤ) ^ i - X) := by
      rw [Finset.sum_range_succ']
      have h0 :
          (-1 : Polynomial ℤ) ^ (r + 1 - 0) * (qbinom (r + 1) 0).comp (X + 1) *
            ∏ i ∈ Finset.range 0, ((X + 1 : Polynomial ℤ) ^ i - X) =
          (-1 : Polynomial ℤ) ^ (r + 1 - 0) * ((X + 1) ^ 0 * (qbinom r 0).comp (X + 1)) *
            ∏ i ∈ Finset.range 0, ((X + 1 : Polynomial ℤ) ^ i - X) := by
        simp [qbinom_zero_right]
      have hs :
          (∑ m ∈ Finset.range (r + 1),
            (-1 : Polynomial ℤ) ^ (r + 1 - (m + 1)) * (qbinom (r + 1) (m + 1)).comp (X + 1) *
              ∏ i ∈ Finset.range (m + 1), ((X + 1 : Polynomial ℤ) ^ i - X)) =
          (∑ m ∈ Finset.range (r + 1),
            (-1 : Polynomial ℤ) ^ (r + 1 - (m + 1)) * ((X + 1) ^ (m + 1) * (qbinom r (m + 1)).comp (X + 1)) *
              ∏ i ∈ Finset.range (m + 1), ((X + 1 : Polynomial ℤ) ^ i - X)) +
          ∑ m ∈ Finset.range (r + 1),
            (-1 : Polynomial ℤ) ^ (r - m) * (qbinom r m).comp (X + 1) *
              ∏ i ∈ Finset.range (m + 1), ((X + 1 : Polynomial ℤ) ^ i - X) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hpas := congrArg (fun p : Polynomial ℤ => p.comp (X + 1)) (qbinom_pascal_left r m)
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_pow_comp] at hpas
        rw [hpas, Nat.add_sub_add_right]
        ring
      have hdrop :
          (∑ m ∈ Finset.range (r + 1),
            (-1 : Polynomial ℤ) ^ (r + 1 - (m + 1)) * ((X + 1) ^ (m + 1) * (qbinom r (m + 1)).comp (X + 1)) *
              ∏ i ∈ Finset.range (m + 1), ((X + 1 : Polynomial ℤ) ^ i - X)) =
          ∑ m ∈ Finset.range r,
            (-1 : Polynomial ℤ) ^ (r + 1 - (m + 1)) * ((X + 1) ^ (m + 1) * (qbinom r (m + 1)).comp (X + 1)) *
              ∏ i ∈ Finset.range (m + 1), ((X + 1 : Polynomial ℤ) ^ i - X) := by
        rw [Finset.sum_range_succ (fun m => _) r, qbinom_eq_zero_of_lt (Nat.lt_succ_self r)]
        simp
      rw [h0, hs, hdrop, add_right_comm,
        ← Finset.sum_range_succ' (fun m =>
          (-1 : Polynomial ℤ) ^ (r + 1 - m) * ((X + 1) ^ m * (qbinom r m).comp (X + 1)) *
            ∏ i ∈ Finset.range m, ((X + 1 : Polynomial ℤ) ^ i - X)) r]
    rw [hsplit, ← Finset.sum_add_distrib]
    have hcomb :
        (∑ m ∈ Finset.range (r + 1),
          ((-1 : Polynomial ℤ) ^ (r + 1 - m) * ((X + 1) ^ m * (qbinom r m).comp (X + 1)) *
              ∏ i ∈ Finset.range m, ((X + 1 : Polynomial ℤ) ^ i - X) +
            (-1 : Polynomial ℤ) ^ (r - m) * (qbinom r m).comp (X + 1) *
              ∏ i ∈ Finset.range (m + 1), ((X + 1 : Polynomial ℤ) ^ i - X))) =
        (-X) * ∑ m ∈ Finset.range (r + 1),
          (-1 : Polynomial ℤ) ^ (r - m) * (qbinom r m).comp (X + 1) *
            ∏ i ∈ Finset.range m, ((X + 1 : Polynomial ℤ) ^ i - X) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Finset.prod_range_succ, show r + 1 - m = (r - m) + 1 by omega, pow_succ]
      ring
    rw [hcomb, ih, pow_succ]
    ring

private lemma single_col_newton_qbinom {r : ℕ} (hr : 1 ≤ r) :
    (∑ k ∈ Finset.range r,
      (-1 : Polynomial ℤ) ^ k * (qbinom r k).comp (X + 1) *
        ∏ i ∈ Finset.range (r - k - 1), ((X + 1 : Polynomial ℤ) ^ (i + 1) - X)) =
      (-1 : Polynomial ℤ) ^ (r - 1) * qint r := by
  have hcol := col_alt_prod r
  rw [Finset.sum_range_succ'] at hcol
  simp only [Nat.sub_zero, qbinom_zero_right, Polynomial.one_comp, Finset.range_zero,
    Finset.prod_empty, mul_one] at hcol
  have hshift :
      (∑ m ∈ Finset.range r,
        (-1 : Polynomial ℤ) ^ (r - (m + 1)) * (qbinom r (m + 1)).comp (X + 1) *
          ∏ i ∈ Finset.range (m + 1), ((X + 1 : Polynomial ℤ) ^ i - X)) =
      (1 - X) *
        ∑ k ∈ Finset.range r,
          (-1 : Polynomial ℤ) ^ k * (qbinom r k).comp (X + 1) *
            ∏ i ∈ Finset.range (r - k - 1), ((X + 1 : Polynomial ℤ) ^ (i + 1) - X) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => r - 1 - m) ?_ ?_ ?_ ?_
    · intro m hm; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
    · intro m₁ hm₁ m₂ hm₂ heq
      have := Finset.mem_range.mp hm₁
      have := Finset.mem_range.mp hm₂
      omega
    · intro k hk
      have := Finset.mem_range.mp hk
      exact ⟨r - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      have hmr : m < r := Finset.mem_range.mp hm
      have hsub1 : r - (m + 1) = r - 1 - m := by omega
      have hsub2 : r - (r - 1 - m) - 1 = m := by omega
      have hsym : qbinom r (m + 1) = qbinom r (r - 1 - m) := by
        rw [← qbinom_symm (by omega : m + 1 ≤ r), show r - (m + 1) = r - 1 - m by omega]
      rw [hsub1, hsub2, hsym, Finset.prod_range_succ']
      simp only [pow_zero]
      ring
  have hgeom : (-X : Polynomial ℤ) ^ r - (-1 : Polynomial ℤ) ^ r =
      (1 - X) * ((-1 : Polynomial ℤ) ^ (r - 1) * qint r) := by
    have hq : (1 - X : Polynomial ℤ) * qint r = 1 - X ^ r := by
      unfold qint
      have h := mul_geom_sum (X : Polynomial ℤ) r
      calc
        (1 - X : Polynomial ℤ) * ∑ k ∈ Finset.range r, (X : Polynomial ℤ) ^ k
          = - (((X : Polynomial ℤ) - 1) * ∑ k ∈ Finset.range r, (X : Polynomial ℤ) ^ k) := by ring
        _ = - ((X : Polynomial ℤ) ^ r - 1) := by rw [h]
        _ = 1 - (X : Polynomial ℤ) ^ r := by ring
    have hr_eq : r = (r - 1) + 1 := by omega
    calc
      (-X : Polynomial ℤ) ^ r - (-1 : Polynomial ℤ) ^ r
        = (-1 : Polynomial ℤ) ^ r * (X ^ r - 1) := by
            rw [show (-X : Polynomial ℤ) = (-1 : Polynomial ℤ) * X by ring, mul_pow]; ring
      _ = (-1 : Polynomial ℤ) ^ ((r - 1) + 1) * (X ^ r - 1) := by rw [← hr_eq]
      _ = (-1 : Polynomial ℤ) ^ (r - 1) * (1 - X ^ r) := by rw [pow_succ]; ring
      _ = (-1 : Polynomial ℤ) ^ (r - 1) * ((1 - X) * qint r) := by rw [hq]
      _ = (1 - X) * ((-1 : Polynomial ℤ) ^ (r - 1) * qint r) := by ring
  have hmul : (1 - X : Polynomial ℤ) *
      (∑ k ∈ Finset.range r,
        (-1 : Polynomial ℤ) ^ k * (qbinom r k).comp (X + 1) *
          ∏ i ∈ Finset.range (r - k - 1), ((X + 1 : Polynomial ℤ) ^ (i + 1) - X)) =
      (1 - X : Polynomial ℤ) * ((-1 : Polynomial ℤ) ^ (r - 1) * qint r) := by
    rw [← hshift, ← hgeom]
    exact eq_sub_of_add_eq hcol
  have hne : (1 - X : Polynomial ℤ) ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) hz
    simp at hc
  exact mul_left_cancel₀ hne hmul

private abbrev IsVStrip {d : ℕ} (lam ν : Fin (d + 1) → Fin (d + 1)) : Prop :=
  ∀ i : Fin (d + 1), (ν i).val ≤ (lam i).val ∧ (lam i).val ≤ (ν i).val + 1

private noncomputable def psiPrime {d : ℕ} (lam ν : Fin (d + 1) → Fin (d + 1)) : Polynomial ℤ :=
  ∏ a ∈ Finset.Icc 1 d,
    qbinom (partMult lam a) (Finset.univ.filter fun i : Fin (d + 1) => (lam i).val = a ∧ (ν i).val + 1 = a).card

private def muConj {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (μ i).val).card

private lemma muConj_one {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) : muConj μ 1 = partLen μ := by
  unfold muConj partLen
  congr 1

private lemma muConj_two {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) : muConj μ 2 = partL μ := by
  rw [partL_eq_card_gt_one μ]
  unfold muConj
  congr 1

private lemma muConj_succ_add_mult {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) (a : ℕ) :
    muConj μ (a + 1) + partMult μ a = muConj μ a := by
  have hunion : (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (μ i).val) =
      (Finset.univ.filter fun i : Fin (d + 1) => a + 1 ≤ (μ i).val) ∪
      (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => a + 1 ≤ (μ i).val)
      (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj] at hc
  exact hc.symm

private lemma muConj_top {d w : ℕ} {μ : Fin (d + 1) → Fin (d + 1)}
    (hsum : (∑ i : Fin (d + 1), (μ i).val) = w) (_hw : w ≤ d) :
    muConj μ (d + 1) = 0 := by
  unfold muConj
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have hle : (μ i).val ≤ w := by
    rw [← hsum]
    exact Finset.single_le_sum (fun (j : Fin (d + 1)) _ => Nat.zero_le ((μ j).val)) (Finset.mem_univ i)
  omega

private noncomputable def vstripPart {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) (r : ℕ → ℕ)
    (i : Fin (d + 1)) : Fin (d + 1) :=
  if h0 : (μ i).val = 0 then ⟨0, Nat.zero_lt_succ d⟩
  else if muConj μ (μ i).val - r (μ i).val ≤ i.val then ⟨(μ i).val - 1, by have := (μ i).isLt; omega⟩
  else μ i

private lemma vstripPart_val {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) (r : ℕ → ℕ)
    (i : Fin (d + 1)) :
    (vstripPart μ r i).val =
      if (μ i).val = 0 then 0
      else if muConj μ (μ i).val - r (μ i).val ≤ i.val then (μ i).val - 1
      else (μ i).val := by
  unfold vstripPart
  split_ifs <;> simp

private lemma vstripPart_antitone {d : ℕ} {μ : Fin (d + 1) → Fin (d + 1)} (hμ : Antitone μ)
    (r : ℕ → ℕ) : Antitone (vstripPart μ r) := by
  intro i j hij
  show (vstripPart μ r j).val ≤ (vstripPart μ r i).val
  have hle : (μ j).val ≤ (μ i).val := hμ hij
  have hijv : i.val ≤ j.val := hij
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [vstripPart_val, vstripPart_val]
    split_ifs <;> omega
  · rw [vstripPart_val, vstripPart_val, heq]
    split_ifs <;> omega

private lemma vstripPart_isVStrip {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) (r : ℕ → ℕ) :
    IsVStrip μ (vstripPart μ r) := by
  intro i
  rw [vstripPart_val]
  split_ifs <;> omega

private lemma antitone_val_eq_iff_Ico {d : ℕ} {μ : Fin (d + 1) → Fin (d + 1)} (hμ : Antitone μ)
    (a : ℕ) (ha : 1 ≤ a) (i : Fin (d + 1)) :
    (μ i).val = a ↔ muConj μ (a + 1) ≤ i.val ∧ i.val < muConj μ a := by
  have hc1 : (Finset.univ.filter fun j : Fin (d + 1) => a - 1 < (μ j).val).card = muConj μ a := by
    unfold muConj
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hc2 : (Finset.univ.filter fun j : Fin (d + 1) => a < (μ j).val).card = muConj μ (a + 1) := by
    unfold muConj
    congr 1
  have h1 : a - 1 < (μ i).val ↔ i.val < muConj μ a := by
    rw [← hc1]
    exact antitone_filter_gt_iff hμ (a - 1) i
  have h2 : a < (μ i).val ↔ i.val < muConj μ (a + 1) := by
    rw [← hc2]
    exact antitone_filter_gt_iff hμ a i
  omega

private lemma vstripPart_props {d w : ℕ} {μ : Fin (d + 1) → Fin (d + 1)} (hμ : Antitone μ)
    (hsum : (∑ i : Fin (d + 1), (μ i).val) = w) (hw : w ≤ d)
    (r : ℕ → ℕ) (hr : ∀ a ∈ Finset.Icc 1 d, r a ≤ partMult μ a) :
    (∀ a ∈ Finset.Icc 1 d,
      (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (vstripPart μ r i).val + 1 = a).card = r a) ∧
    (w - ∑ i : Fin (d + 1), (vstripPart μ r i).val = ∑ a ∈ Finset.Icc 1 d, r a) ∧
    (partN μ - partN (vstripPart μ r) =
      ∑ a ∈ Finset.Icc 1 d, (r a * muConj μ a - ctri (r a + 1))) ∧
    (partLen (vstripPart μ r) = partLen μ - r 1) := by
  classical
  have hle_d : ∀ i : Fin (d + 1), (μ i).val ≤ d := fun i => by
    have : (μ i).val ≤ w := by
      rw [← hsum]
      exact Finset.single_le_sum (fun (j : Fin (d + 1)) _ => Nat.zero_le ((μ j).val)) (Finset.mem_univ i)
    omega
  have hm_le : ∀ a : ℕ, muConj μ a ≤ d + 1 := fun a => by
    unfold muConj
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (μ i).val)
  have hdrop_eq : ∀ a ∈ Finset.Icc 1 d,
      (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (vstripPart μ r i).val + 1 = a) =
      Finset.univ.filter fun i : Fin (d + 1) =>
        muConj μ a - r a ≤ i.val ∧ i.val < muConj μ a := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hram := hr a ha
    have hadd := muConj_succ_add_mult μ a
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hia, hvis⟩
      have hico := (antitone_val_eq_iff_Ico hμ a ha1 i).mp hia
      rw [vstripPart_val] at hvis
      have hnz : (μ i).val ≠ 0 := by omega
      rw [if_neg hnz, hia] at hvis
      split_ifs at hvis with hge
      · exact ⟨hge, hico.2⟩
      · omega
    · rintro ⟨hge, hlt⟩
      have hico : muConj μ (a + 1) ≤ i.val ∧ i.val < muConj μ a := ⟨by omega, hlt⟩
      have hia := (antitone_val_eq_iff_Ico hμ a ha1 i).mpr hico
      refine ⟨hia, ?_⟩
      rw [vstripPart_val]
      have hnz : (μ i).val ≠ 0 := by omega
      rw [if_neg hnz, hia, if_pos hge]
      omega
  have hdrop_card : ∀ a ∈ Finset.Icc 1 d,
      (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (vstripPart μ r i).val + 1 = a).card = r a := by
    intro a ha
    have hram := hr a ha
    have hadd := muConj_succ_add_mult μ a
    have hmad := hm_le a
    rw [hdrop_eq a ha, ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
    have hm : (Finset.univ.filter fun i : Fin (d + 1) =>
        muConj μ a - r a ≤ i.val ∧ i.val < muConj μ a).map Fin.valEmbedding =
        Finset.Ico (muConj μ a - r a) (muConj μ a) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    rw [hm, Nat.card_Ico]
    omega
  have hdiff_i : ∀ i : Fin (d + 1),
      (μ i).val - (vstripPart μ r i).val =
        if ∃ a ∈ Finset.Icc 1 d, (μ i).val = a ∧ (vstripPart μ r i).val + 1 = a then 1 else 0 := by
    intro i
    have hv := vstripPart_isVStrip μ r i
    have hid := hle_d i
    split_ifs with hex
    · rcases hex with ⟨a, _, _, hva⟩; omega
    · by_contra hne
      have hge1 : 1 ≤ (μ i).val := by omega
      have hva : (vstripPart μ r i).val + 1 = (μ i).val := by omega
      exact hex ⟨(μ i).val, Finset.mem_Icc.mpr ⟨hge1, hid⟩, rfl, hva⟩
  have hw_sub : w - ∑ i : Fin (d + 1), (vstripPart μ r i).val = ∑ a ∈ Finset.Icc 1 d, r a := by
    have hle_sum : ∑ i : Fin (d + 1), (vstripPart μ r i).val ≤ ∑ i : Fin (d + 1), (μ i).val :=
      Finset.sum_le_sum fun i _ => (vstripPart_isVStrip μ r i).1
    have hsub_sum : w - ∑ i : Fin (d + 1), (vstripPart μ r i).val =
        ∑ i : Fin (d + 1), ((μ i).val - (vstripPart μ r i).val) := by
      rw [← hsum]
      exact (Nat.sub_eq_of_eq_add (by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := (vstripPart_isVStrip μ r i).1; omega))
    rw [hsub_sum]
    calc
      ∑ i : Fin (d + 1), ((μ i).val - (vstripPart μ r i).val)
        = ∑ i : Fin (d + 1), ∑ a ∈ Finset.Icc 1 d,
            if (μ i).val = a ∧ (vstripPart μ r i).val + 1 = a then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hdiff_i i]
            by_cases hex : ∃ a ∈ Finset.Icc 1 d, (μ i).val = a ∧ (vstripPart μ r i).val + 1 = a
            · rw [if_pos hex]
              rcases hex with ⟨a0, ha0, ha0_eq⟩
              rw [Finset.sum_eq_single a0]
              · simp [ha0_eq]
              · intro b _ hba; simp [show ¬ ((μ i).val = b ∧ (vstripPart μ r i).val + 1 = b) by omega]
              · intro hnot; exact absurd ha0 hnot
            · rw [if_neg hex]
              symm
              refine Finset.sum_eq_zero fun a ha => ?_
              simp [show ¬ ((μ i).val = a ∧ (vstripPart μ r i).val + 1 = a) from fun h => hex ⟨a, ha, h⟩]
      _ = ∑ a ∈ Finset.Icc 1 d, ∑ i : Fin (d + 1),
            if (μ i).val = a ∧ (vstripPart μ r i).val + 1 = a then 1 else 0 := Finset.sum_comm
      _ = ∑ a ∈ Finset.Icc 1 d, r a := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hdrop_card a ha]
  have hN_sub : partN μ - partN (vstripPart μ r) =
      ∑ a ∈ Finset.Icc 1 d, (r a * muConj μ a - ctri (r a + 1)) := by
    have hleN : partN (vstripPart μ r) ≤ partN μ :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left i.val (vstripPart_isVStrip μ r i).1
    have hsubN : partN μ - partN (vstripPart μ r) =
        ∑ i : Fin (d + 1), i.val * ((μ i).val - (vstripPart μ r i).val) := by
      unfold partN
      exact Nat.sub_eq_of_eq_add (by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := (vstripPart_isVStrip μ r i).1
        rw [← Nat.mul_add, Nat.sub_add_cancel this])
    rw [hsubN]
    calc
      ∑ i : Fin (d + 1), i.val * ((μ i).val - (vstripPart μ r i).val)
        = ∑ i : Fin (d + 1), ∑ a ∈ Finset.Icc 1 d,
            if (μ i).val = a ∧ (vstripPart μ r i).val + 1 = a then i.val else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hdiff_i i]
            by_cases hex : ∃ a ∈ Finset.Icc 1 d, (μ i).val = a ∧ (vstripPart μ r i).val + 1 = a
            · rw [if_pos hex, mul_one]
              rcases hex with ⟨a0, ha0, ha0_eq⟩
              rw [Finset.sum_eq_single a0]
              · simp [ha0_eq]
              · intro b _ hba; simp [show ¬ ((μ i).val = b ∧ (vstripPart μ r i).val + 1 = b) by omega]
              · intro hnot; exact absurd ha0 hnot
            · rw [if_neg hex, mul_zero]
              symm
              refine Finset.sum_eq_zero fun a ha => ?_
              simp [show ¬ ((μ i).val = a ∧ (vstripPart μ r i).val + 1 = a) from fun h => hex ⟨a, ha, h⟩]
      _ = ∑ a ∈ Finset.Icc 1 d, ∑ i : Fin (d + 1),
            if (μ i).val = a ∧ (vstripPart μ r i).val + 1 = a then i.val else 0 := Finset.sum_comm
      _ = ∑ a ∈ Finset.Icc 1 d, (r a * muConj μ a - ctri (r a + 1)) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [← Finset.sum_filter, hdrop_eq a ha]
            have hram := hr a ha
            have hadd := muConj_succ_add_mult μ a
            have hmad := hm_le a
            have hIco : (Finset.univ.filter fun i : Fin (d + 1) =>
                muConj μ a - r a ≤ i.val ∧ i.val < muConj μ a).map Fin.valEmbedding =
                (Finset.range (r a)).map (addLeftEmbedding (muConj μ a - r a)) := by
              ext x
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.valEmbedding_apply, addLeftEmbedding_apply, Finset.mem_range]
              constructor
              · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩; exact ⟨i.val - (muConj μ a - r a), by omega, by omega⟩
              · rintro ⟨j, hj, rfl⟩
                exact ⟨⟨muConj μ a - r a + j, by omega⟩,
                  ⟨show muConj μ a - r a ≤ muConj μ a - r a + j by omega,
                   show muConj μ a - r a + j < muConj μ a by omega⟩, rfl⟩
            have hs := Finset.sum_map (Finset.univ.filter fun i : Fin (d + 1) =>
                muConj μ a - r a ≤ i.val ∧ i.val < muConj μ a) Fin.valEmbedding id
            simp only [Fin.valEmbedding_apply, id_eq] at hs
            rw [← hs, hIco, Finset.sum_map]
            simp only [addLeftEmbedding_apply]
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              sum_range_id_eq_ctri]
            have hra_le : r a ≤ muConj μ a := by omega
            have h2a := two_mul_ctri (r a)
            have h2b := two_mul_ctri (r a + 1)
            have hctri_le : ctri (r a + 1) ≤ r a * muConj μ a := by
              rcases eq_or_ne (r a) 0 with hz | hnz
              · simp [hz, ctri_one]
              · have hr1 : 1 ≤ r a := Nat.pos_of_ne_zero hnz
                rw [show r a + 1 - 1 = r a by omega] at h2b
                nlinarith
            have hctri_eq : r a * (muConj μ a - r a) + ctri (r a) = r a * muConj μ a - ctri (r a + 1) := by
              have hctri_s : ctri (r a + 1) = ctri (r a) + r a := ctri_succ (r a)
              zify [hra_le, hctri_le] at h2a h2b hctri_s ⊢
              rcases eq_or_ne (r a) 0 with hz | hnz
              · simp [hz, ctri_zero, ctri_one]
              · have hr1 : 1 ≤ r a := Nat.pos_of_ne_zero hnz
                have hr_sub : ((r a - 1 : ℕ) : ℤ) = (r a : ℤ) - 1 := Nat.cast_sub hr1
                have hrp_sub : ((r a + 1 - 1 : ℕ) : ℤ) = (r a : ℤ) := by omega
                rw [hr_sub] at h2a
                rw [hrp_sub] at h2b
                linarith
            exact hctri_eq
  have hlen_sub : partLen (vstripPart μ r) = partLen μ - r 1 := by
    have heq : (Finset.univ.filter fun i : Fin (d + 1) => 0 < (vstripPart μ r i).val) =
        (Finset.univ.filter fun i : Fin (d + 1) => 0 < (μ i).val) \
        (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = 1 ∧ (vstripPart μ r i).val + 1 = 1) := by
      ext i
      have hv := vstripPart_isVStrip μ r i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      omega
    have hsub : (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = 1 ∧ (vstripPart μ r i).val + 1 = 1) ⊆
        (Finset.univ.filter fun i : Fin (d + 1) => 0 < (μ i).val) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hcard_eq : partLen (vstripPart μ r) =
        partLen μ - (Finset.univ.filter fun i : Fin (d + 1) =>
          (μ i).val = 1 ∧ (vstripPart μ r i).val + 1 = 1).card := by
      unfold partLen
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    rw [hcard_eq]
    by_cases hd0 : 1 ≤ d
    · rw [hdrop_card 1 (Finset.mem_Icc.mpr ⟨le_rfl, hd0⟩)]
    · have hdz : d = 0 := by omega
      subst hdz
      have hm0 : partLen μ = 0 := by
        unfold partLen
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; exact by have := (μ i).isLt; omega
      have hdrop0 : (Finset.univ.filter fun i : Fin (0 + 1) =>
          (μ i).val = 1 ∧ (vstripPart μ r i).val + 1 = 1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; exact by have := (μ i).isLt; omega
      rw [hm0, hdrop0]
      simp
  exact ⟨hdrop_card, hw_sub, hN_sub, hlen_sub⟩

private lemma eq_vstripPart_of_isVStrip {d w : ℕ} {μ ν : Fin (d + 1) → Fin (d + 1)}
    (hμ : Antitone μ) (hν : Antitone ν) (hvs : IsVStrip μ ν)
    (hsum : (∑ i : Fin (d + 1), (μ i).val) = w) (_hw : w ≤ d) :
    let r : ℕ → ℕ := fun a =>
      (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card
    (∀ a ∈ Finset.Icc 1 d, r a ≤ partMult μ a) ∧ ν = vstripPart μ r := by
  intro r
  have hr : ∀ a ∈ Finset.Icc 1 d, r a ≤ partMult μ a := by
    intro a _
    exact Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
  refine ⟨hr, ?_⟩
  ext i
  by_cases h0 : (μ i).val = 0
  · have hν0 : (ν i).val = 0 := by have := hvs i; omega
    rw [vstripPart_val, if_pos h0, hν0]
  · set a := (μ i).val
    have ha1 : 1 ≤ a := by omega
    have had : a ≤ d := by
      have : (μ i).val ≤ w := by
        rw [← hsum]
        exact Finset.single_le_sum (fun (j : Fin (d + 1)) _ => Nat.zero_le ((μ j).val)) (Finset.mem_univ i)
      omega
    have hdrop_le : r a ≤ partMult μ a := hr a (Finset.mem_Icc.mpr ⟨ha1, had⟩)
    have hadd := muConj_succ_add_mult μ a
    let D := Finset.univ.filter fun j : Fin (d + 1) => (μ j).val = a ∧ (ν j).val + 1 = a
    have hD_up : ∀ j₁ j₂ : Fin (d + 1), j₁ ≤ j₂ → j₁ ∈ D → (μ j₂).val = a → j₂ ∈ D := by
      intro j₁ j₂ hj hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have hν_le : (ν j₂).val ≤ (ν j₁).val := hν hj
      have hvs2 := hvs j₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj2, by omega⟩
    have hD_eq : ∀ j : Fin (d + 1), (μ j).val = a → (j ∈ D ↔ muConj μ a - r a ≤ j.val) := by
      intro j hj
      have hj_ico := (antitone_val_eq_iff_Ico hμ a ha1 j).mp hj
      have hm_le : muConj μ a ≤ d + 1 := by
        unfold muConj
        simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (μ i).val)
      constructor
      · intro hjD
        have hsub_ge : Finset.univ.filter (fun k : Fin (d + 1) => j ≤ k ∧ k.val < muConj μ a) ⊆ D := by
          intro k hk
          have hkm := (Finset.mem_filter.mp hk).2
          have hk_ico : muConj μ (a + 1) ≤ k.val ∧ k.val < muConj μ a := ⟨by omega, hkm.2⟩
          exact hD_up j k hkm.1 hjD ((antitone_val_eq_iff_Ico hμ a ha1 k).mpr hk_ico)
        have hfc : (Finset.univ.filter fun k : Fin (d + 1) => j ≤ k ∧ k.val < muConj μ a).card =
            muConj μ a - j.val := by
          rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
          have hm : (Finset.univ.filter fun k : Fin (d + 1) => j ≤ k ∧ k.val < muConj μ a).map
              Fin.valEmbedding = Finset.Ico j.val (muConj μ a) := by
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.valEmbedding_apply, Finset.mem_Ico]
            exact ⟨fun ⟨k, hk, h⟩ => h ▸ hk, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
          rw [hm, Nat.card_Ico]
        have hcard := Finset.card_le_card hsub_ge
        rw [hfc] at hcard
        change muConj μ a - j.val ≤ r a at hcard
        omega
      · intro hj_ge
        by_contra hnj
        have hsub : D ⊆ Finset.univ.filter (fun k : Fin (d + 1) => j.val < k.val ∧ k.val < muConj μ a) := by
          intro k hk
          have hk_ico := (antitone_val_eq_iff_Ico hμ a ha1 k).mp (Finset.mem_filter.mp hk).2.1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, hk_ico.2⟩
          by_contra hle
          exact hnj (hD_up k j (le_of_not_gt hle) hk hj)
        have hfc : (Finset.univ.filter fun k : Fin (d + 1) => j.val < k.val ∧ k.val < muConj μ a).card =
            muConj μ a - (j.val + 1) := by
          rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
          have hm : (Finset.univ.filter fun k : Fin (d + 1) => j.val < k.val ∧ k.val < muConj μ a).map
              Fin.valEmbedding = Finset.Ico (j.val + 1) (muConj μ a) := by
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.valEmbedding_apply, Finset.mem_Ico]
            exact ⟨fun ⟨k, hk, h⟩ => h ▸ hk, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
          rw [hm, Nat.card_Ico]
        have hcard := Finset.card_le_card hsub
        rw [hfc] at hcard
        change r a ≤ muConj μ a - (j.val + 1) at hcard
        omega
    rw [vstripPart_val, if_neg h0]
    by_cases hge : muConj μ a - r a ≤ i.val
    · rw [if_pos hge]
      have hiD : i ∈ D := (hD_eq i rfl).mpr hge
      have hν_eq : (ν i).val + 1 = a := (Finset.mem_filter.mp hiD).2.2
      change (ν i).val = (μ i).val - 1
      omega
    · rw [if_neg hge]
      have hniD : i ∉ D := fun h => hge ((hD_eq i rfl).mp h)
      have hvs_i := hvs i
      have hne : (ν i).val + 1 ≠ a := fun h => hniD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, h⟩)
      change (ν i).val = (μ i).val
      omega

private lemma lemma_6_8 {d w : ℕ} (hw : w ≤ d) {μ : Fin (d + 1) → Fin (d + 1)}
    (hμ : Antitone μ) (hsum : (∑ i : Fin (d + 1), (μ i).val) = w) (hL : 1 ≤ partL μ)
    {K : Type*} [Field K] (t : K) (hq : t + 1 ≠ 0) :
    let q : K := t + 1
    let L := partL μ
    let m1 := partMult μ 1
    let Rμ : Polynomial K :=
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) => Antitone ν ∧ IsVStrip μ ν),
        Polynomial.C ((singleRowB ν).eval₂ (Int.castRingHom K) t * (psiPrime μ ν).eval₂ (Int.castRingHom K) q) *
          Polynomial.X ^ (w - ∑ i : Fin (d + 1), (ν i).val)
    let Lμ : Polynomial K :=
      ∑ k ∈ Finset.range (L + m1),
        Polynomial.C ((hookB_noncol μ k).eval₂ (Int.castRingHom K) t) * Polynomial.X ^ k
    Rμ = (1 + Polynomial.X) * Lμ := by
  classical
  intro q L m1 Rμ Lμ
  let PiR := (Finset.Icc 1 d).pi fun a => Finset.range (partMult μ a + 1)
  have hR_bij :
      Rμ = ∑ f ∈ PiR,
        Polynomial.C ((singleRowB (vstripPart μ fun a => if h : a ∈ Finset.Icc 1 d then f a h else 0)).eval₂
            (Int.castRingHom K) t *
          (psiPrime μ (vstripPart μ fun a => if h : a ∈ Finset.Icc 1 d then f a h else 0)).eval₂
            (Int.castRingHom K) q) *
          Polynomial.X ^ (w - ∑ i : Fin (d + 1),
            (vstripPart μ (fun a => if h : a ∈ Finset.Icc 1 d then f a h else 0) i).val) := by
    dsimp only [Rμ]
    symm
    refine Finset.sum_bij
      (fun f _ => vstripPart μ fun a => if h : a ∈ Finset.Icc 1 d then f a h else 0) ?_ ?_ ?_ ?_
    · intro f _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        vstripPart_antitone hμ _, vstripPart_isVStrip μ _⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      have hf1_le : ∀ a ∈ Finset.Icc 1 d, (if h : a ∈ Finset.Icc 1 d then f₁ a h else 0) ≤ partMult μ a := by
        intro a ha; simp only [ha, ↓reduceDIte]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_pi.mp hf₁ a ha))
      have hf2_le : ∀ a ∈ Finset.Icc 1 d, (if h : a ∈ Finset.Icc 1 d then f₂ a h else 0) ≤ partMult μ a := by
        intro a ha; simp only [ha, ↓reduceDIte]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_pi.mp hf₂ a ha))
      have hp1 := (vstripPart_props hμ hsum hw _ hf1_le).1
      have hp2 := (vstripPart_props hμ hsum hw _ hf2_le).1
      ext a ha
      have h1 := hp1 a ha
      have h2 := hp2 a ha
      rw [heq] at h1
      rw [h1] at h2
      simp only [ha, ↓reduceDIte] at h2
      exact h2
    · intro ν hν
      have hmem := (Finset.mem_filter.mp hν).2
      obtain ⟨hr, hν_eq⟩ := eq_vstripPart_of_isVStrip hμ hmem.1 hmem.2 hsum hw
      let f : ∀ a ∈ Finset.Icc 1 d, ℕ := fun a _ =>
        (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card
      have hf_mem : f ∈ PiR := by
        rw [Finset.mem_pi]
        intro a ha
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hr a ha))
      refine ⟨f, hf_mem, ?_⟩
      have heq_r : (fun a => if h : a ∈ Finset.Icc 1 d then f a h else 0) =
          fun a => (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card := by
        ext a
        by_cases ha : a ∈ Finset.Icc 1 d
        · simp [f, ha]
        · rw [dif_neg ha]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _
          have hi_le : (μ i).val ≤ w := by
            rw [← hsum]
            exact Finset.single_le_sum (fun (j : Fin (d + 1)) _ => Nat.zero_le ((μ j).val)) (Finset.mem_univ i)
          simp only [Finset.mem_Icc, not_and, not_le] at ha
          intro ⟨hia, _⟩
          have : 1 ≤ a := by omega
          exact absurd (ha this) (not_lt_of_ge (by omega))
      rw [heq_r, ← hν_eq]
    · intro _ _; rfl
  have hd_pos : 1 ≤ d := by
    have hpos : 0 < partL μ := by omega
    rw [partL_eq_card_gt_one μ, Finset.card_pos] at hpos
    obtain ⟨i, hi⟩ := hpos
    have hi_le : (μ i).val ≤ w := by
      rw [← hsum]
      exact Finset.single_le_sum (fun (j : Fin (d + 1)) _ => Nat.zero_le ((μ j).val)) (Finset.mem_univ i)
    have := (Finset.mem_filter.mp hi).2
    omega
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd_pos⟩
  have hR_prod :
      Rμ = Polynomial.C (q ^ (partN μ : ℤ)) * S_gen L m1 q t *
        ∏ j ∈ Finset.range L, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
    let G : ℕ → ℕ → Polynomial K := fun a r =>
      if a = 1 then
        Polynomial.C (qbinomEval m1 r q * qpochInv (q⁻¹ * t) q (L + m1 - r - 1) *
          q ^ ((ctri (r + 1) : ℤ) - (r * (L + m1) : ℤ))) * Polynomial.X ^ r
      else
        Polynomial.C (q ^ ((ctri (r + 1) : ℤ) - (r * muConj μ a : ℤ)) * qbinomEval (partMult μ a) r q) *
          Polynomial.X ^ r
    have hS_factor :
        S_gen L m1 q t = ∑ r ∈ Finset.range (partMult μ 1 + 1), G 1 r := by
      unfold S_gen G m1
      refine Finset.sum_congr rfl fun r _ => by simp
    have hIcc2_factor :
        (∏ a ∈ Finset.Icc 2 d, ∑ r ∈ Finset.range (partMult μ a + 1), G a r) =
          ∏ j ∈ Finset.range L, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
      have hterm2 : ∀ a ∈ Finset.Icc 2 d,
          (∑ r ∈ Finset.range (partMult μ a + 1), G a r) =
            ∏ j ∈ Finset.Ico (muConj μ (a + 1)) (muConj μ a),
              (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
        intro a ha
        have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
        have hG : (∑ r ∈ Finset.range (partMult μ a + 1), G a r) =
            ∑ r ∈ Finset.range (partMult μ a + 1),
              Polynomial.C (q ^ ((ctri (r + 1) : ℤ) - (r * (muConj μ (a + 1) + partMult μ a) : ℤ)) *
                qbinomEval (partMult μ a) r q) * Polynomial.X ^ r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [G, show a ≠ 1 by omega, ↓reduceIte]
          rw [← muConj_succ_add_mult μ a]
          push_cast
          rfl
        rw [hG, lemma_6_7 (muConj μ (a + 1)) (partMult μ a) q hq]
        have hIco : Finset.Ico (muConj μ (a + 1)) (muConj μ a) =
            (Finset.range (partMult μ a)).map (addLeftEmbedding (muConj μ (a + 1))) := by
          ext j
          simp only [Finset.mem_Ico, Finset.mem_map, addLeftEmbedding_apply, Finset.mem_range]
          have hadd := muConj_succ_add_mult μ a
          constructor
          · intro ⟨h1, h2⟩; exact ⟨j - muConj μ (a + 1), by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        rw [hIco, Finset.prod_map]
        rfl
      rw [Finset.prod_congr rfl hterm2]
      have htele_Ico : ∀ n : ℕ, 2 ≤ n →
          (∏ a ∈ Finset.Icc 2 n,
            ∏ j ∈ Finset.Ico (muConj μ (a + 1)) (muConj μ a),
              (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X)) =
          ∏ j ∈ Finset.Ico (muConj μ (n + 1)) L,
            (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp [Finset.Icc_self, muConj_two μ, L]
        | succ k hk ih =>
          rw [show Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) by
            ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
            Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), ih]
          have hdisj : Disjoint (Finset.Ico (muConj μ (k + 2)) (muConj μ (k + 1)))
              (Finset.Ico (muConj μ (k + 1)) L) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_Ico] at h1 h2; omega
          have hle1 : muConj μ (k + 2) ≤ muConj μ (k + 1) := by
            have := muConj_succ_add_mult μ (k + 1)
            rw [show k + 1 + 1 = k + 2 by rfl] at this
            omega
          have hle2 : muConj μ (k + 1) ≤ L := by
            change muConj μ (k + 1) ≤ partL μ
            rw [← muConj_two μ]
            have hanti : Antitone (muConj μ) := fun x y hxy =>
              Finset.card_le_card fun i hi => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
            exact hanti (by omega : 2 ≤ k + 1)
          have hunion : Finset.Ico (muConj μ (k + 2)) (muConj μ (k + 1)) ∪
              Finset.Ico (muConj μ (k + 1)) L = Finset.Ico (muConj μ (k + 2)) L := by
            ext j; simp only [Finset.mem_union, Finset.mem_Ico]; omega
          rw [← Finset.prod_union hdisj, hunion]
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        have hLz : L = 0 := by
          dsimp only [L]
          rw [partL_eq_card_gt_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _
          have hle : (μ i).val ≤ w := by
            rw [← hsum]
            exact Finset.single_le_sum (fun (j : Fin (d + 1)) _ => Nat.zero_le ((μ j).val)) (Finset.mem_univ i)
          omega
        omega
      rw [htele_Ico d hd2, muConj_top hsum hw, Nat.Ico_zero_eq_range]
    have hIcc1 : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hLHS :
        Polynomial.C (q ^ (partN μ : ℤ)) * S_gen L m1 q t *
          ∏ j ∈ Finset.range L, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) =
        Polynomial.C (q ^ (partN μ : ℤ)) *
          ∏ a ∈ Finset.Icc 1 d, ∑ r ∈ Finset.range (partMult μ a + 1), G a r := by
      rw [mul_assoc, hS_factor, ← hIcc2_factor, hIcc1,
        Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [hLHS, Finset.prod_sum, Finset.mul_sum, hR_bij]
    refine Finset.sum_congr rfl fun f hf => ?_
    let r : ℕ → ℕ := fun a => if h : a ∈ Finset.Icc 1 d then f a h else 0
    have hr_le : ∀ a ∈ Finset.Icc 1 d, r a ≤ partMult μ a := by
      intro a ha; simp only [r, ha, ↓reduceDIte]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_pi.mp hf a ha))
    obtain ⟨hdrop, hw_sub, hN_sub, hlen_sub⟩ := vstripPart_props hμ hsum hw r hr_le
    let ν := vstripPart μ r
    have hν_anti : Antitone ν := vstripPart_antitone hμ r
    have hlen1 : partLen μ = L + m1 := by
      have hm1_le : m1 ≤ partLen μ := by
        unfold m1 partMult partLen
        exact Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      have hL_def : L = partL μ := rfl
      unfold partL at hL_def
      omega
    have hsr : (singleRowB ν).eval₂ (Int.castRingHom K) t =
        q ^ (partN ν : ℤ) * qpochInv (q⁻¹ * t) q (L + m1 - r 1 - 1) := by
      rw [singleRowB_eval₂_eq ν hν_anti t hq, hlen_sub, hlen1]
    have hpsi : (psiPrime μ ν).eval₂ (Int.castRingHom K) q =
        ∏ a ∈ Finset.Icc 1 d, qbinomEval (partMult μ a) (r a) q := by
      unfold psiPrime
      have hev : ∀ s : Finset ℕ,
          (∏ a ∈ s, qbinom (partMult μ a) (Finset.univ.filter fun i : Fin (d + 1) =>
            (μ i).val = a ∧ (ν i).val + 1 = a).card).eval₂ (Int.castRingHom K) q =
          ∏ a ∈ s, qbinomEval (partMult μ a) (Finset.univ.filter fun i : Fin (d + 1) =>
            (μ i).val = a ∧ (ν i).val + 1 = a).card q := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.prod_insert ha, Polynomial.eval₂_mul, ih, Finset.prod_insert ha]; rfl
      rw [hev]
      refine Finset.prod_congr rfl fun a ha => ?_
      rw [hdrop a ha]
    have hprod_G :
        (∏ a ∈ (Finset.Icc 1 d).attach, G a.1 (f a.1 a.2)) =
        Polynomial.C (qpochInv (q⁻¹ * t) q (L + m1 - r 1 - 1) *
          (∏ a ∈ Finset.Icc 1 d, qbinomEval (partMult μ a) (r a) q) *
          q ^ (∑ a ∈ Finset.Icc 1 d, ((ctri (r a + 1) : ℤ) - (r a * muConj μ a : ℤ)))) *
        Polynomial.X ^ (∑ a ∈ Finset.Icc 1 d, r a) := by
      have hG_eq : ∀ a : {a // a ∈ Finset.Icc 1 d},
          G a.1 (f a.1 a.2) =
          Polynomial.C ((if a.1 = 1 then qpochInv (q⁻¹ * t) q (L + m1 - r 1 - 1) else 1) *
            qbinomEval (partMult μ a.1) (r a.1) q *
            q ^ ((ctri (r a.1 + 1) : ℤ) - (r a.1 * muConj μ a.1 : ℤ))) *
          Polynomial.X ^ (r a.1) := by
        rintro ⟨a, ha⟩
        have hra : f a ha = r a := by dsimp only [r]; rw [dif_pos ha]
        rw [hra]
        by_cases ha1 : a = 1
        · subst ha1
          simp only [G, ↓reduceIte, muConj_one, hlen1]
          congr 2
          push_cast
          ring
        · simp only [G, ha1, ↓reduceIte, one_mul]
          congr 1; ring
      rw [Finset.prod_congr rfl fun a _ => hG_eq a, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hX_sum : (∑ a ∈ (Finset.Icc 1 d).attach, r a.1) = ∑ a ∈ Finset.Icc 1 d, r a :=
        Finset.sum_attach (Finset.Icc 1 d) r
      rw [hX_sum]
      congr 1
      have hC_prod : ∀ s : Finset {a // a ∈ Finset.Icc 1 d}, ∀ g : {a // a ∈ Finset.Icc 1 d} → K,
          (∏ a ∈ s, Polynomial.C (g a)) = Polynomial.C (∏ a ∈ s, g a) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.prod_insert ha, ih, ← Polynomial.C_mul, Finset.prod_insert ha]
      rw [hC_prod]
      congr 1
      simp_rw [Finset.prod_mul_distrib]
      have hite1 : (∏ a ∈ (Finset.Icc 1 d).attach,
          if a.1 = 1 then qpochInv (q⁻¹ * t) q (L + m1 - r 1 - 1) else 1) =
          qpochInv (q⁻¹ * t) q (L + m1 - r 1 - 1) := by
        rw [Finset.prod_attach (Finset.Icc 1 d) (fun a =>
          if a = 1 then qpochInv (q⁻¹ * t) q (L + m1 - r 1 - 1) else 1)]
        rw [← Finset.mul_prod_erase (Finset.Icc 1 d) _ h1_mem]
        simp only [↓reduceIte]
        have hrest1 : (∏ x ∈ (Finset.Icc 1 d).erase 1,
            if x = 1 then qpochInv (q⁻¹ * t) q (L + m1 - r 1 - 1) else 1) = 1 :=
          Finset.prod_eq_one fun x hx => if_neg (Finset.mem_erase.mp hx).1
        rw [hrest1, mul_one]
      have hqb_prod : (∏ a ∈ (Finset.Icc 1 d).attach, qbinomEval (partMult μ a.1) (r a.1) q) =
          ∏ a ∈ Finset.Icc 1 d, qbinomEval (partMult μ a) (r a) q :=
        Finset.prod_attach (Finset.Icc 1 d) (fun a => qbinomEval (partMult μ a) (r a) q)
      have hq_prod : (∏ a ∈ (Finset.Icc 1 d).attach,
          q ^ ((ctri (r a.1 + 1) : ℤ) - (r a.1 * muConj μ a.1 : ℤ))) =
          q ^ (∑ a ∈ Finset.Icc 1 d, ((ctri (r a + 1) : ℤ) - (r a * muConj μ a : ℤ))) := by
        rw [Finset.prod_attach (Finset.Icc 1 d)
          (fun a => q ^ ((ctri (r a + 1) : ℤ) - (r a * muConj μ a : ℤ)))]
        clear hLHS hS_factor hIcc2_factor hR_bij
        induction (Finset.Icc 1 d) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, zpow_add₀ hq]
      rw [hite1, hqb_prod, hq_prod]
    rw [hprod_G, ← mul_assoc, ← Polynomial.C_mul, hsr, hpsi, hw_sub]
    congr 2
    have hle_N : partN ν ≤ partN μ :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left i.val (vstripPart_isVStrip μ r i).1
    have hpow_diff : q ^ (partN μ : ℤ) *
        q ^ (∑ a ∈ Finset.Icc 1 d, ((ctri (r a + 1) : ℤ) - (r a * muConj μ a : ℤ))) =
        q ^ (partN ν : ℤ) := by
      rw [← zpow_add₀ hq]
      congr 1
      have hsum_neg :
          (∑ a ∈ Finset.Icc 1 d, ((ctri (r a + 1) : ℤ) - (r a * muConj μ a : ℤ))) =
          - ((partN μ - partN ν : ℕ) : ℤ) := by
        rw [hN_sub, Nat.cast_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hram := hr_le a ha
        have hadd := muConj_succ_add_mult μ a
        have h2a := two_mul_ctri (r a + 1)
        have h2b := two_mul_ctri (r a)
        have hle_ra : ctri (r a + 1) ≤ r a * muConj μ a := by
          have hle_rm : r a ≤ muConj μ a := by omega
          rcases eq_or_ne (r a) 0 with hz | hnz
          · simp [hz, ctri_one]
          · have hr1 : 1 ≤ r a := Nat.pos_of_ne_zero hnz
            rw [show r a + 1 - 1 = r a by omega] at h2a
            nlinarith
        rw [Nat.cast_sub hle_ra, Nat.cast_mul]
        ring
      rw [hsum_neg, Nat.cast_sub hle_N]
      ring
    rw [← hpow_diff]
    ring
  have hL_eq : Lμ = Polynomial.C (q ^ (partN μ : ℤ) * qpochInv (q⁻¹ * t) q (L - 1)) * F_gen L m1 q t := by
    dsimp only [Lμ]
    have hk_term : ∀ k ∈ Finset.range (L + m1),
        Polynomial.C ((hookB_noncol μ k).eval₂ (Int.castRingHom K) t) * Polynomial.X ^ k =
        ∑ α ∈ Finset.range L,
          if α ≤ k ∧ k - α ≤ m1 then
            Polynomial.C (q ^ (partN μ : ℤ) * qpochInv (q⁻¹ * t) q (L - 1) *
              (qpochInv (q ^ (-((L - α : ℕ) : ℤ)) * t) q (m1 - (k - α)) *
                q ^ ((ctri (α + 1) : ℤ) - (α * (L + m1) : ℤ) + (ctri (k - α) : ℤ) - ((k - α) * m1 : ℤ)) *
                qbinomEval (L - 1) α q * qbinomEval m1 (k - α) q)) * Polynomial.X ^ k
          else 0 := by
      intro k _
      unfold hookB_noncol
      rw [Polynomial.eval₂_finsetSum, map_sum Polynomial.C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hαL : α < L := Finset.mem_range.mp hα
      split_ifs with hcond
      · set b := k - α
        have hb : b ≤ m1 := hcond.2
        have hge21 := partN_ge_two_one hμ
        have hprod1 :
            (∏ i ∈ Finset.range (L - 1), (q ^ (i + 1) - t)) =
              q ^ (ctri L : ℤ) * qpochInv (q⁻¹ * t) q (L - 1) := by
          have ht1 : ∀ i ∈ Finset.range (L - 1),
              q ^ (i + 1) - t = q ^ ((i + 1 : ℕ) : ℤ) * (1 - (q⁻¹ * t) * q ^ (-(i : ℤ))) := by
            intro i _
            have hpow : q ^ ((i + 1 : ℕ) : ℤ) * ((q⁻¹ * t) * q ^ (-(i : ℤ))) = t := by
              rw [show q ^ ((i + 1 : ℕ) : ℤ) * ((q⁻¹ * t) * q ^ (-(i : ℤ))) =
                  (q ^ ((i + 1 : ℕ) : ℤ) * q⁻¹ * q ^ (-(i : ℤ))) * t by ring,
                ← zpow_neg_one, ← zpow_add₀ hq, ← zpow_add₀ hq,
                show (((i + 1 : ℕ) : ℤ) + (-1) + (-(i : ℤ))) = 0 by omega, zpow_zero, one_mul]
            rw [mul_sub, mul_one, hpow, zpow_natCast]
          rw [Finset.prod_congr rfl ht1, Finset.prod_mul_distrib]
          congr 1
          simp_rw [zpow_natCast]
          rw [Finset.prod_pow_eq_pow_sum]
          have hsum : (∑ i ∈ Finset.range (L - 1), (i + 1)) = ctri L := by
            rw [show L = (L - 1) + 1 by omega, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, smul_eq_mul, mul_one, sum_range_id_eq_ctri, ← ctri_succ]
            simp
          rw [hsum]
        have hprod2 :
            (∏ j ∈ Finset.range (m1 - b), (q ^ (L - α + j) - t)) =
              q ^ (((m1 - b) * (L - α) + ctri (m1 - b) : ℕ) : ℤ) *
                qpochInv (q ^ (-((L - α : ℕ) : ℤ)) * t) q (m1 - b) := by
          have ht2 : ∀ j ∈ Finset.range (m1 - b),
              q ^ (L - α + j) - t =
                q ^ ((L - α + j : ℕ) : ℤ) * (1 - (q ^ (-((L - α : ℕ) : ℤ)) * t) * q ^ (-(j : ℤ))) := by
            intro j _
            have hpow : q ^ ((L - α + j : ℕ) : ℤ) * ((q ^ (-((L - α : ℕ) : ℤ)) * t) * q ^ (-(j : ℤ))) = t := by
              rw [show q ^ ((L - α + j : ℕ) : ℤ) * ((q ^ (-((L - α : ℕ) : ℤ)) * t) * q ^ (-(j : ℤ))) =
                  (q ^ ((L - α + j : ℕ) : ℤ) * q ^ (-((L - α : ℕ) : ℤ)) * q ^ (-(j : ℤ))) * t by ring,
                ← zpow_add₀ hq, ← zpow_add₀ hq,
                show (((L - α + j : ℕ) : ℤ) + (-((L - α : ℕ) : ℤ)) + (-(j : ℤ))) = 0 by push_cast; ring,
                zpow_zero, one_mul]
            rw [mul_sub, mul_one, hpow, zpow_natCast]
          rw [Finset.prod_congr rfl ht2, Finset.prod_mul_distrib]
          congr 1
          simp_rw [zpow_natCast]
          rw [Finset.prod_pow_eq_pow_sum]
          have hsum : (∑ j ∈ Finset.range (m1 - b), (L - α + j)) = (m1 - b) * (L - α) + ctri (m1 - b) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              sum_range_id_eq_ctri]
          rw [hsum]
        have hev_p1 : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℤ,
            (∏ i ∈ s, f i).eval₂ (Int.castRingHom K) t = ∏ i ∈ s, (f i).eval₂ (Int.castRingHom K) t := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih => rw [Finset.prod_insert hi, Polynomial.eval₂_mul, ih, Finset.prod_insert hi]
        have hev_comp : ∀ n k : ℕ, ((qbinom n k).comp (X + 1)).eval₂ (Int.castRingHom K) t =
            qbinomEval n k q := by
          intro n k; rw [Polynomial.eval₂_comp]; simp [qbinomEval, q]
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, hev_p1, hev_comp]
        have hx1 : ((X + 1 : Polynomial ℤ).eval₂ (Int.castRingHom K) t) = q := by simp [q]
        have hev_sub : ∀ e : ℕ, ((X + 1 : Polynomial ℤ) ^ e - X).eval₂ (Int.castRingHom K) t =
            q ^ e - t := fun e => by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X,
            Polynomial.eval₂_one]
        simp_rw [hx1, hev_sub]
        rw [hprod1, hprod2]
        congr 2
        have hctri_z : ∀ n : ℕ, 2 * (ctri n : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
          intro n
          rcases n with _ | n
          · simp [ctri_zero]
          · have h2 := two_mul_ctri (n + 1)
            rw [Nat.add_sub_cancel] at h2
            have h2z : (2 * ctri (n + 1) : ℤ) = ((n + 1) * n : ℤ) := by exact_mod_cast h2
            push_cast at h2z ⊢
            linarith
        have hexp :
            ((partN μ - (L * (L - 1) + m1 * L + ctri m1) + ctri (L - α) + b * (L - 1 - α) : ℕ) : ℤ) +
              (ctri L : ℤ) + (((m1 - b) * (L - α) + ctri (m1 - b) : ℕ) : ℤ) =
            (partN μ : ℤ) + ((ctri (α + 1) : ℤ) - (α * (L + m1) : ℤ) + (ctri b : ℤ) - (b * m1 : ℤ)) := by
          have h2a := hctri_z (L - α)
          have h2L := hctri_z L
          have h2m := hctri_z m1
          have h2mb := hctri_z (m1 - b)
          have h2ap := hctri_z (α + 1)
          have h2b := hctri_z b
          have hle_L : α ≤ L := by omega
          have hle_L1 : α ≤ L - 1 := by omega
          have hL1 : 1 ≤ L := hL
          have hN_sub_z : ((partN μ - (L * (L - 1) + m1 * L + ctri m1) : ℕ) : ℤ) =
              (partN μ : ℤ) - ((L : ℤ) * ((L : ℤ) - 1) + (m1 : ℤ) * (L : ℤ) + (ctri m1 : ℤ)) := by
            dsimp only [L, m1]
            rw [Nat.cast_sub hge21]
            push_cast [Nat.cast_sub hL]
            ring
          have hLa_z : ((L - α : ℕ) : ℤ) = (L : ℤ) - (α : ℤ) := by rw [Nat.cast_sub hle_L]
          have hL1a_z : ((L - 1 - α : ℕ) : ℤ) = (L : ℤ) - 1 - (α : ℤ) := by
            rw [Nat.cast_sub hle_L1, Nat.cast_sub hL1]; push_cast; ring
          have hmb_z : ((m1 - b : ℕ) : ℤ) = (m1 : ℤ) - (b : ℤ) := by rw [Nat.cast_sub hb]
          rw [hLa_z] at h2a
          rw [hmb_z] at h2mb
          push_cast at h2ap ⊢
          rw [hN_sub_z, hL1a_z, hmb_z, hLa_z]
          linarith
        have hpow_m :
            q ^ (partN μ - (L * (L - 1) + m1 * L + ctri m1) + ctri (L - α) + b * (L - 1 - α)) *
              q ^ (ctri L : ℤ) * q ^ (((m1 - b) * (L - α) + ctri (m1 - b) : ℕ) : ℤ) =
            q ^ (partN μ : ℤ) * q ^ ((ctri (α + 1) : ℤ) - (α * (L + m1) : ℤ) + (ctri b : ℤ) - (b * m1 : ℤ)) := by
          rw [← zpow_natCast q, ← zpow_add₀ hq, ← zpow_add₀ hq, hexp, zpow_add₀ hq]
        have hb_z : ((k : ℤ) - (α : ℤ)) = (b : ℤ) := by
          dsimp only [b]; rw [Nat.cast_sub hcond.1]
        rw [hb_z]
        calc
          q ^ (partN μ - (L * (L - 1) + m1 * L + ctri m1) + ctri (L - α) + b * (L - 1 - α)) *
                (q ^ (ctri L : ℤ) * qpochInv (q⁻¹ * t) q (L - 1)) *
                (q ^ (((m1 - b) * (L - α) + ctri (m1 - b) : ℕ) : ℤ) *
                  qpochInv (q ^ (-((L - α : ℕ) : ℤ)) * t) q (m1 - b)) *
                qbinomEval (L - 1) α q * qbinomEval m1 b q
            = (q ^ (partN μ - (L * (L - 1) + m1 * L + ctri m1) + ctri (L - α) + b * (L - 1 - α)) *
                  q ^ (ctri L : ℤ) * q ^ (((m1 - b) * (L - α) + ctri (m1 - b) : ℕ) : ℤ)) *
                qpochInv (q⁻¹ * t) q (L - 1) * qpochInv (q ^ (-((L - α : ℕ) : ℤ)) * t) q (m1 - b) *
                qbinomEval (L - 1) α q * qbinomEval m1 b q := by ring
          _ = _ := by rw [hpow_m]; ring
      · simp [Polynomial.eval₂_zero]
    rw [Finset.sum_congr rfl hk_term, Finset.sum_comm]
    unfold F_gen
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hαL : α < L := Finset.mem_range.mp hα
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (L + m1)).filter (fun k => α ≤ k ∧ k - α ≤ m1) =
        (Finset.range (m1 + 1)).image (α + ·) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨k - α, by omega, by omega⟩
      · rintro ⟨b, hb, rfl⟩; omega
    rw [hfilt, Finset.sum_image (fun b₁ _ b₂ _ h => by omega)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.add_sub_cancel_left]
    conv_rhs => rw [← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hexp_b : ((α + b : ℕ) : ℤ) - (α : ℤ) = (b : ℤ) := by push_cast; ring
    rw [hexp_b]
  have h611 := prop_6_11 L m1 hL q t hq
  rw [hR_prod, hL_eq]
  have hprod_L :
      (∏ j ∈ Finset.range L, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X)) =
        (1 + Polynomial.X) *
          ∏ j ∈ Finset.range (L - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X) := by
    have : L = (L - 1) + 1 := by omega
    conv_lhs => rw [this, Finset.prod_range_succ']
    simp only [Nat.cast_zero, neg_zero, zpow_zero, Polynomial.C_1, one_mul, mul_comm _ (1 + Polynomial.X)]
  rw [hprod_L]
  calc
    Polynomial.C (q ^ (partN μ : ℤ)) * S_gen L m1 q t *
        ((1 + Polynomial.X) *
          ∏ j ∈ Finset.range (L - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X))
      = (1 + Polynomial.X) * Polynomial.C (q ^ (partN μ : ℤ)) *
          (S_gen L m1 q t *
            ∏ j ∈ Finset.range (L - 1), (1 + Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X)) := by ring
    _ = (1 + Polynomial.X) * Polynomial.C (q ^ (partN μ : ℤ)) *
          (Polynomial.C (qpochInv (q⁻¹ * t) q (L - 1)) * F_gen L m1 q t) := by rw [h611]
    _ = (1 + Polynomial.X) *
          (Polynomial.C (q ^ (partN μ : ℤ) * qpochInv (q⁻¹ * t) q (L - 1)) * F_gen L m1 q t) := by
          rw [Polynomial.C_mul]; ring

private lemma single_row_noncol_rec {d w : ℕ} (hw : w ≤ d) {μ : Fin (d + 1) → Fin (d + 1)}
    (hμ : Antitone μ) (hsum : (∑ i : Fin (d + 1), (μ i).val) = w) (hL : 1 ≤ partL μ)
    {K : Type*} [Field K] (t : K) (hq : t + 1 ≠ 0) :
    (∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) => Antitone ν ∧ IsVStrip μ ν),
      (-1 : K) ^ (w - ∑ i : Fin (d + 1), (ν i).val) *
        (singleRowB ν).eval₂ (Int.castRingHom K) t * (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) = 0 := by
  have h68 := lemma_6_8 hw hμ hsum hL t hq
  have hev := congrArg (Polynomial.eval (-1 : K)) h68
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    add_neg_cancel, zero_mul, Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_pow] at hev
  rw [← hev]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

private lemma hookB_noncol_rec {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 1)
    {μ : Fin (d + 1) → Fin (d + 1)} (hμ : Antitone μ)
    (hsum : (∑ i : Fin (d + 1), (μ i).val) = d) (hL : 1 ≤ partL μ)
    {K : Type*} [Field K] (t : K) (hq : t + 1 ≠ 0) :
    (hookB_noncol μ k + hookB_noncol μ (k - 1)).eval₂ (Int.castRingHom K) t =
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
          Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = d - k ∧ IsVStrip μ ν),
        (singleRowB ν).eval₂ (Int.castRingHom K) t * (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1) := by
  have h68 := lemma_6_8 le_rfl hμ hsum hL t hq
  have hc := congrArg (fun p : Polynomial K => p.coeff k) h68
  have hlen_le : partL μ + partMult μ 1 ≤ d := by
    have hm1_le : partMult μ 1 ≤ partLen μ := by
      unfold partMult partLen
      exact Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hLlen : partL μ + partMult μ 1 = partLen μ := by unfold partL; omega
    have hsum1 : partLen μ ≤ ∑ i : Fin (d + 1), (μ i).val := by
      unfold partLen
      rw [Finset.card_eq_sum_ones]
      calc
        (∑ _i ∈ Finset.univ.filter (fun i : Fin (d + 1) => 0 < (μ i).val), 1)
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => 0 < (μ i).val), (μ i).val :=
              Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin (d + 1), (μ i).val :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
    rw [hLlen]
    exact hsum1.trans_eq hsum
  have hzero_hi : ∀ j : ℕ, partL μ + partMult μ 1 ≤ j →
      (hookB_noncol μ j).eval₂ (Int.castRingHom K) t = 0 := by
    intro j hj
    unfold hookB_noncol
    rw [Polynomial.eval₂_finsetSum]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hαL : α < partL μ := Finset.mem_range.mp hα
    rw [if_neg (by omega), Polynomial.eval₂_zero]
  have hc_rhs :
      (((1 + Polynomial.X : Polynomial K) *
        ∑ j ∈ Finset.range (partL μ + partMult μ 1),
          Polynomial.C ((hookB_noncol μ j).eval₂ (Int.castRingHom K) t) * Polynomial.X ^ j).coeff k) =
      (hookB_noncol μ k + hookB_noncol μ (k - 1)).eval₂ (Int.castRingHom K) t := by
    rw [one_add_mul, Polynomial.coeff_add]
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rhs; rw [hk_eq, Polynomial.coeff_X_mul]
    rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    have hc_at : ∀ m : ℕ,
        (∑ j ∈ Finset.range (partL μ + partMult μ 1),
          (Polynomial.C ((hookB_noncol μ j).eval₂ (Int.castRingHom K) t) * Polynomial.X ^ j).coeff m) =
        (hookB_noncol μ m).eval₂ (Int.castRingHom K) t := by
      intro m
      have ht : ∀ j ∈ Finset.range (partL μ + partMult μ 1),
          (Polynomial.C ((hookB_noncol μ j).eval₂ (Int.castRingHom K) t) * Polynomial.X ^ j).coeff m =
            if j = m then (hookB_noncol μ j).eval₂ (Int.castRingHom K) t else 0 := by
        intro j _
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hjm : j = m
        · subst hjm; simp
        · rw [if_neg (Ne.symm hjm), if_neg hjm]
      rw [Finset.sum_congr rfl ht]
      simp only [Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with hm
      · rfl
      · exact (hzero_hi m (Nat.not_lt.mp hm)).symm
    rw [hc_at k, hc_at (k - 1), Polynomial.eval₂_add]
  have hc_lhs :
      (∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) => Antitone ν ∧ IsVStrip μ ν),
        Polynomial.C ((singleRowB ν).eval₂ (Int.castRingHom K) t * (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) *
          Polynomial.X ^ (d - ∑ i : Fin (d + 1), (ν i).val)).coeff k =
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
          Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = d - k ∧ IsVStrip μ ν),
        (singleRowB ν).eval₂ (Int.castRingHom K) t * (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1) := by
    rw [Polynomial.finsetSum_coeff]
    have ht : ∀ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) => Antitone ν ∧ IsVStrip μ ν),
        (Polynomial.C ((singleRowB ν).eval₂ (Int.castRingHom K) t *
            (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) *
          Polynomial.X ^ (d - ∑ i : Fin (d + 1), (ν i).val)).coeff k =
        if (∑ i : Fin (d + 1), (ν i).val) = d - k then
          (singleRowB ν).eval₂ (Int.castRingHom K) t * (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)
        else 0 := by
      intro ν hν
      have hvs := (Finset.mem_filter.mp hν).2.2
      have hle_d : ∑ i : Fin (d + 1), (ν i).val ≤ d :=
        (Finset.sum_le_sum fun i _ => (hvs i).1).trans_eq hsum
      rw [Polynomial.coeff_C_mul_X_pow]
      have hiff : k = d - ∑ i : Fin (d + 1), (ν i).val ↔ ∑ i : Fin (d + 1), (ν i).val = d - k := by omega
      exact if_congr hiff rfl rfl
    rw [Finset.sum_congr rfl ht, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hc_lhs, hc_rhs] at hc
  exact hc.symm

/-! ### Module 4: Orbit sum, Pieri vertical-strip rule, and single-row Newton identity -/

private noncomputable def W_comp {K : Type*} [Field K] {n M : ℕ} (y : Fin n → K) (u : K)
    (w : Fin n → Fin M) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => (w j).val < (w i).val),
    (y i - u * y j) / (y i - y j)

private noncomputable def elemSym {K : Type*} [Field K] {n : ℕ} (y : Fin n → K) (r : ℕ) : K :=
  ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ T, y i

private def orbitFinset {d : ℕ} (p : Fin (d + 1) → Fin (d + 1)) :
    Finset (Fin (d + 1) → Fin (d + 1)) :=
  Finset.univ.filter fun w =>
    ∀ c : Fin (d + 1),
      (Finset.univ.filter fun i : Fin (d + 1) => w i = c).card =
      (Finset.univ.filter fun i : Fin (d + 1) => p i = c).card

private lemma sdiffOrderEmb_notMem {a b n : ℕ} (hab : a + b = n) {I : Finset (Fin n)}
    (hI : I.card = a) (j : Fin b) : sdiffOrderEmb hab I j ∉ I := by
  have hc : (Finset.univ \ I).card = b := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI]; omega
  rw [sdiffOrderEmb_eq hab hI]
  exact (Finset.mem_sdiff.mp ((Finset.univ \ I).orderEmbOfFin_mem hc j)).2

private lemma sdiffOrderEmb_map_univ {a b n : ℕ} (hab : a + b = n) {I : Finset (Fin n)}
    (hI : I.card = a) : Finset.univ.map (sdiffOrderEmb hab I) = Finset.univ \ I := by
  have hc : (Finset.univ \ I).card = b := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI]; omega
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, sdiffOrderEmb_notMem hab hI j⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hc]

private lemma antitone_eq_top_iff {n M : ℕ} {p : Fin n → ℕ} (hp : Antitone p) (hb : ∀ i, p i ≤ M)
    (i : Fin n) :
    p i = M ↔ i.val < (Finset.univ.filter fun j : Fin n => p j = M).card := by
  let S := Finset.univ.filter fun j : Fin n => p j = M
  have hdown : ∀ x y : Fin n, x ≤ y → y ∈ S → x ∈ S := by
    intro x y hxy hy
    have hpy : p y = M := (Finset.mem_filter.mp hy).2
    have hge : p y ≤ p x := hp hxy
    have hle : p x ≤ M := hb x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin n => j ≤ i) ⊆ S :=
      fun j hj => hdown j i (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hc := Finset.card_le_card hsub
    have hfc : (Finset.univ.filter fun j : Fin n => j ≤ i).card = i.val + 1 := by
      rw [← Finset.card_map (Fin.valEmbedding : Fin n ↪ ℕ)]
      have hm : (Finset.univ.filter fun j : Fin n => j ≤ i).map Fin.valEmbedding =
          Finset.range (i.val + 1) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_range]
        exact ⟨fun ⟨j, hj, h⟩ => h ▸ Nat.lt_succ_of_le hj,
          fun hx => ⟨⟨x, by omega⟩, Nat.lt_succ_iff.mp hx, rfl⟩⟩
      rw [hm, Finset.card_range]
    dsimp only [S] at hc
    omega
  · intro hi
    by_contra hni
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin n => j < i) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hji
      exact hni (Finset.mem_filter.mp (hdown i j (le_of_not_gt hji) hj)).2
    have hc := Finset.card_le_card hsub
    have hfc : (Finset.univ.filter fun j : Fin n => j < i).card = i.val := by
      rw [← Finset.card_map (Fin.valEmbedding : Fin n ↪ ℕ)]
      have hm : (Finset.univ.filter fun j : Fin n => j < i).map Fin.valEmbedding =
          Finset.range i.val := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_range]
        exact ⟨fun ⟨j, hj, h⟩ => h ▸ hj, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
      rw [hm, Finset.card_range]
    dsimp only [S] at hc
    omega

private lemma hlP_orbit_aux {K : Type*} [Field K] :
    ∀ (M n : ℕ) (p : Fin n → ℕ), Antitone p → (∀ i, p i < M) →
      ∀ (y : Fin n → K), Function.Injective y → (∀ i, y i ≠ 0) →
      ∀ (u : K),
        (∑ σ : Equiv.Perm (Fin n),
          (∏ i : Fin n, y (σ i) ^ (p i)) *
            ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              (y (σ i) - u * y (σ j)) / (y (σ i) - y (σ j))) =
        (∏ c ∈ Finset.range M, qfactEval (Finset.univ.filter fun i : Fin n => p i = c).card u) *
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin M =>
            ∀ c : Fin M, (Finset.univ.filter fun i : Fin n => (w i).val = c.val).card =
              (Finset.univ.filter fun i : Fin n => p i = c.val).card),
          (∏ i : Fin n, y i ^ (w i).val) * W_comp y u w := by
  classical
  intro M
  induction M with
  | zero =>
    intro n p _ hbound y _ _ u
    rcases n with _ | n'
    · simp [W_comp]
    · exact absurd (hbound ⟨0, Nat.zero_lt_succ n'⟩) (Nat.not_lt_zero _)
  | succ M ih =>
    intro n p hp hbound y hy hy0 u
    let a := (Finset.univ.filter fun i : Fin n => p i = M).card
    have ha_le : a ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => p i = M)
    let b := n - a
    have hab : a + b = n := by omega
    let cEquiv : Fin (a + b) ≃ Fin n := finCongr hab
    have htop_iff : ∀ i : Fin n, p i = M ↔ i.val < a :=
      antitone_eq_top_iff hp (fun i => Nat.lt_succ_iff.mp (hbound i))
    let p' : Fin b → ℕ := fun j => p (cEquiv (Fin.natAdd a j))
    have hp'_anti : Antitone p' := fun j₁ j₂ hj => by
      refine hp ?_
      change (cEquiv (Fin.natAdd a j₁)).val ≤ (cEquiv (Fin.natAdd a j₂)).val
      simp only [cEquiv, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      exact Nat.add_le_add_left hj a
    have hp'_bound : ∀ j : Fin b, p' j < M := by
      intro j
      have hle : p' j ≤ M := Nat.lt_succ_iff.mp (hbound _)
      have hne : p' j ≠ M := by
        intro heq
        have hlt := (htop_iff (cEquiv (Fin.natAdd a j))).mp heq
        simp only [cEquiv, finCongr_apply, Fin.val_cast, Fin.val_natAdd] at hlt
        omega
      omega
    have hmult_eq : ∀ c : ℕ, c < M →
        (Finset.univ.filter fun j : Fin b => p' j = c).card =
        (Finset.univ.filter fun i : Fin n => p i = c).card := by
      intro c hcM
      let emb : Fin b ↪ Fin n := ⟨fun j => cEquiv (Fin.natAdd a j),
        fun j₁ j₂ h => Fin.ext (by
          have hv := congrArg Fin.val (cEquiv.injective h)
          simp only [Fin.val_natAdd] at hv
          omega)⟩
      rw [← Finset.card_map emb]
      congr 1
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hi
        have hge : a ≤ i.val := by
          by_contra hlt
          have := (htop_iff i).mpr (Nat.lt_of_not_ge hlt)
          omega
        have heq : cEquiv (Fin.natAdd a ⟨i.val - a, by omega⟩) = i := by
          apply Fin.ext; simp only [cEquiv, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
        refine ⟨⟨i.val - a, by omega⟩, ?_, ?_⟩
        · simp only [p', heq, hi]
        · exact heq
    have hmon_split : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, y (σ i) ^ (p i)) =
        (∏ x ∈ Finset.univ.image (fun i : Fin a => σ (cEquiv (Fin.castAdd b i))), y x ^ M) *
          ∏ j : Fin b, y (σ (cEquiv (Fin.natAdd a j))) ^ (p' j) := by
      intro σ
      rw [← Equiv.prod_comp cEquiv, ← Equiv.prod_comp (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)),
        Fintype.prod_sum_type]
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      congr 1
      rw [Finset.prod_image (fun i₁ _ i₂ _ h => by
        have h1 := cEquiv.injective (σ.injective h)
        exact Fin.castAdd_inj.mp h1)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hpi : p (cEquiv (Fin.castAdd b i)) = M := by
        rw [htop_iff]
        simp only [cEquiv, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        exact i.isLt
      rw [hpi]
    have hsplit := perm_split_sum_block hab y hy hy0 u
      (fun I => ∏ x ∈ I, y x ^ M) (fun f => ∏ j : Fin b, y (f j) ^ (p' j))
    have hlhs_eq :
        (∑ σ : Equiv.Perm (Fin n),
          (∏ i : Fin n, y (σ i) ^ (p i)) *
            ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              (y (σ i) - u * y (σ j)) / (y (σ i) - y (σ j))) =
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (∏ x ∈ I, y x ^ M) * W y u I (Finset.univ \ I) * qfactEval a u *
            ∑ σ₂ : Equiv.Perm (Fin b),
              (∏ j : Fin b, y (sdiffOrderEmb hab I (σ₂ j)) ^ (p' j)) *
                ∏ i : Fin b, ∏ j ∈ Finset.univ.filter (fun j : Fin b => i < j),
                  (y (sdiffOrderEmb hab I (σ₂ i)) - u * y (sdiffOrderEmb hab I (σ₂ j))) /
                    (y (sdiffOrderEmb hab I (σ₂ i)) - y (sdiffOrderEmb hab I (σ₂ j))) := by
      rw [← hsplit]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hmon_split σ]
    rw [hlhs_eq]
    have hinner : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        (∏ x ∈ I, y x ^ M) * W y u I (Finset.univ \ I) * qfactEval a u *
          (∑ σ₂ : Equiv.Perm (Fin b),
            (∏ j : Fin b, y (sdiffOrderEmb hab I (σ₂ j)) ^ (p' j)) *
              ∏ i : Fin b, ∏ j ∈ Finset.univ.filter (fun j : Fin b => i < j),
                (y (sdiffOrderEmb hab I (σ₂ i)) - u * y (sdiffOrderEmb hab I (σ₂ j))) /
                  (y (sdiffOrderEmb hab I (σ₂ i)) - y (sdiffOrderEmb hab I (σ₂ j)))) =
        (∏ c ∈ Finset.range (M + 1), qfactEval (Finset.univ.filter fun i : Fin n => p i = c).card u) *
          ∑ w' ∈ Finset.univ.filter (fun w' : Fin b → Fin M =>
              ∀ c : Fin M, (Finset.univ.filter fun j : Fin b => (w' j).val = c.val).card =
                (Finset.univ.filter fun j : Fin b => p' j = c.val).card),
            ((∏ x ∈ I, y x ^ M) * ∏ j : Fin b, y (sdiffOrderEmb hab I j) ^ (w' j).val) *
              (W y u I (Finset.univ \ I) * W_comp (fun j => y (sdiffOrderEmb hab I j)) u w') := by
      intro I _
      have hih := ih b p' hp'_anti hp'_bound (fun j => y (sdiffOrderEmb hab I j))
        (hy.comp (sdiffOrderEmb hab I).injective) (fun j => hy0 _) u
      rw [hih]
      have hnorm_prod :
          qfactEval a u * (∏ c ∈ Finset.range M, qfactEval (Finset.univ.filter fun j : Fin b => p' j = c).card u) =
          ∏ c ∈ Finset.range (M + 1), qfactEval (Finset.univ.filter fun i : Fin n => p i = c).card u := by
        rw [Finset.prod_range_succ, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun c hc => ?_
        rw [hmult_eq c (Finset.mem_range.mp hc)]
      rw [show (∏ x ∈ I, y x ^ M) * W y u I (Finset.univ \ I) * qfactEval a u *
          ((∏ c ∈ Finset.range M, qfactEval (Finset.univ.filter fun j : Fin b => p' j = c).card u) *
            ∑ w' ∈ Finset.univ.filter (fun w' : Fin b → Fin M =>
              ∀ c : Fin M, (Finset.univ.filter fun j : Fin b => (w' j).val = c.val).card =
                (Finset.univ.filter fun j : Fin b => p' j = c.val).card),
              (∏ j : Fin b, y (sdiffOrderEmb hab I j) ^ (w' j).val) *
                W_comp (fun j => y (sdiffOrderEmb hab I j)) u w') =
          (qfactEval a u * ∏ c ∈ Finset.range M, qfactEval (Finset.univ.filter fun j : Fin b => p' j = c).card u) *
          (((∏ x ∈ I, y x ^ M) * W y u I (Finset.univ \ I)) *
            ∑ w' ∈ Finset.univ.filter (fun w' : Fin b → Fin M =>
              ∀ c : Fin M, (Finset.univ.filter fun j : Fin b => (w' j).val = c.val).card =
                (Finset.univ.filter fun j : Fin b => p' j = c.val).card),
              (∏ j : Fin b, y (sdiffOrderEmb hab I j) ^ (w' j).val) *
                W_comp (fun j => y (sdiffOrderEmb hab I j)) u w') by ring]
      rw [hnorm_prod, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w' _ => by ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_sigma']
    let mkW : ∀ (I : Finset (Fin n)), (Fin b → Fin M) → (Fin n → Fin (M + 1)) := fun I w' x =>
      if h : ∃ j : Fin b, sdiffOrderEmb hab I j = x then
        ⟨(w' (Classical.choose h)).val, Nat.lt_succ_of_lt (w' _).isLt⟩
      else ⟨M, Nat.lt_succ_self M⟩
    have hmkW_emb : ∀ (I : Finset (Fin n)) (w' : Fin b → Fin M) (j : Fin b),
        (mkW I w' (sdiffOrderEmb hab I j)).val = (w' j).val := by
      intro I w' j
      have hex : ∃ k : Fin b, sdiffOrderEmb hab I k = sdiffOrderEmb hab I j := ⟨j, rfl⟩
      simp only [mkW, dif_pos hex]
      have hch := (sdiffOrderEmb hab I).injective (Classical.choose_spec hex)
      rw [hch]
    have hmkW_mem : ∀ (I : Finset (Fin n)) (hI : I.card = a) (w' : Fin b → Fin M) (x : Fin n),
        x ∈ I → (mkW I w' x).val = M := by
      intro I hI w' x hx
      have hnex : ¬ ∃ j : Fin b, sdiffOrderEmb hab I j = x := by
        rintro ⟨j, rfl⟩
        exact sdiffOrderEmb_notMem hab hI j hx
      simp only [mkW, dif_neg hnex]
    refine Finset.sum_bij (fun q _ => mkW q.1 q.2) ?_ ?_ ?_ ?_
    · rintro ⟨I, w'⟩ hq
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hq
      have hIcard : I.card = a := hq.1.2
      have hw' : ∀ c : Fin M, (Finset.univ.filter fun j : Fin b => (w' j).val = c.val).card =
          (Finset.univ.filter fun j : Fin b => p' j = c.val).card := hq.2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
      by_cases hcM : c.val = M
      · rw [hcM]
        have heqI : (Finset.univ.filter fun i : Fin n => (mkW I w' i).val = M) = I := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx
            by_contra hnx
            have hmem : x ∈ Finset.univ.map (sdiffOrderEmb hab I) := by
              rw [sdiffOrderEmb_map_univ hab hIcard]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnx⟩
            rw [Finset.mem_map] at hmem
            obtain ⟨j, _, rfl⟩ := hmem
            rw [hmkW_emb] at hx
            exact absurd hx (ne_of_lt (w' j).isLt)
          · exact hmkW_mem I hIcard w' x
        rw [heqI, hIcard]
      · have hclt : c.val < M := by omega
        have heq_map : (Finset.univ.filter fun i : Fin n => (mkW I w' i).val = c.val) =
            (Finset.univ.filter fun j : Fin b => (w' j).val = c.val).map (sdiffOrderEmb hab I) := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx
            have hnx : x ∉ I := by
              intro hmem; rw [hmkW_mem I hIcard w' x hmem] at hx; omega
            have hmem : x ∈ Finset.univ.map (sdiffOrderEmb hab I) := by
              rw [sdiffOrderEmb_map_univ hab hIcard]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnx⟩
            rw [Finset.mem_map] at hmem
            obtain ⟨j, _, rfl⟩ := hmem
            rw [hmkW_emb] at hx
            exact ⟨j, hx, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            rw [hmkW_emb]; exact hj
        rw [heq_map, Finset.card_map, hw' ⟨c.val, hclt⟩, hmult_eq c.val hclt]
    · rintro ⟨I₁, w₁⟩ hq₁ ⟨I₂, w₂⟩ hq₂ heq
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at hq₁ hq₂
      have hI₁ : I₁.card = a := hq₁.1.2
      have hI₂ : I₂.card = a := hq₂.1.2
      have hIeq : I₁ = I₂ := by
        ext x
        have hx := congrArg (fun f : Fin n → Fin (M + 1) => (f x).val) heq
        constructor
        · intro h1
          rw [hmkW_mem I₁ hI₁ w₁ x h1] at hx
          by_contra h2
          have hmem : x ∈ Finset.univ.map (sdiffOrderEmb hab I₂) := by
            rw [sdiffOrderEmb_map_univ hab hI₂]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h2⟩
          rw [Finset.mem_map] at hmem; obtain ⟨j, _, rfl⟩ := hmem
          rw [hmkW_emb] at hx; exact absurd hx.symm (ne_of_lt (w₂ j).isLt)
        · intro h2
          rw [hmkW_mem I₂ hI₂ w₂ x h2] at hx
          by_contra h1
          have hmem : x ∈ Finset.univ.map (sdiffOrderEmb hab I₁) := by
            rw [sdiffOrderEmb_map_univ hab hI₁]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h1⟩
          rw [Finset.mem_map] at hmem; obtain ⟨j, _, rfl⟩ := hmem
          rw [hmkW_emb] at hx; exact absurd hx (ne_of_lt (w₁ j).isLt)
      subst hIeq
      congr 1
      ext j
      have hx := congrArg (fun f : Fin n → Fin (M + 1) => (f (sdiffOrderEmb hab I₁ j)).val) heq
      rw [hmkW_emb, hmkW_emb] at hx
      exact hx
    · intro w hw
      have hwm := (Finset.mem_filter.mp hw).2
      let I := Finset.univ.filter fun i : Fin n => (w i).val = M
      have hIcard : I.card = a := hwm ⟨M, Nat.lt_succ_self M⟩
      let w' : Fin b → Fin M := fun j =>
        ⟨(w (sdiffOrderEmb hab I j)).val, by
          have hlt := (w (sdiffOrderEmb hab I j)).isLt
          have hne : (w (sdiffOrderEmb hab I j)).val ≠ M := by
            intro heq
            exact sdiffOrderEmb_notMem hab hIcard j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          omega⟩
      have hw'_mem : w' ∈ Finset.univ.filter (fun w' : Fin b → Fin M =>
          ∀ c : Fin M, (Finset.univ.filter fun j : Fin b => (w' j).val = c.val).card =
            (Finset.univ.filter fun j : Fin b => p' j = c.val).card) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
        rw [hmult_eq c.val c.isLt, ← hwm ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩,
          ← Finset.card_map (sdiffOrderEmb hab I)]
        congr 1
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, w']
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          have hnx : x ∉ I := by
            intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
          have hmem : x ∈ Finset.univ.map (sdiffOrderEmb hab I) := by
            rw [sdiffOrderEmb_map_univ hab hIcard]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnx⟩
          rw [Finset.mem_map] at hmem; obtain ⟨j, _, rfl⟩ := hmem
          exact ⟨j, hx, rfl⟩
      refine ⟨⟨I, w'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩, hw'_mem⟩, ?_⟩
      ext x
      by_cases hxI : x ∈ I
      · rw [hmkW_mem I hIcard w' x hxI]
        exact ((Finset.mem_filter.mp hxI).2).symm
      · have hmem : x ∈ Finset.univ.map (sdiffOrderEmb hab I) := by
          rw [sdiffOrderEmb_map_univ hab hIcard]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxI⟩
        rw [Finset.mem_map] at hmem; obtain ⟨j, _, rfl⟩ := hmem
        rw [hmkW_emb]
    · rintro ⟨I, w'⟩ hq
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at hq
      have hIcard : I.card = a := hq.1.2
      have hsplit_univ : (Finset.univ : Finset (Fin n)) = I ∪ (Finset.univ \ I) := by
        ext x; simp [or_comm]
      have hdisj : Disjoint I (Finset.univ \ I) := disjoint_sdiff_self_right
      have hmon : (∏ i : Fin n, y i ^ (mkW I w' i).val) =
          (∏ x ∈ I, y x ^ M) * ∏ j : Fin b, y (sdiffOrderEmb hab I j) ^ (w' j).val := by
        conv_lhs => rw [hsplit_univ, Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_congr rfl fun x hx => by rw [hmkW_mem I hIcard w' x hx]
        · rw [← sdiffOrderEmb_map_univ hab hIcard, Finset.prod_map]
          refine Finset.prod_congr rfl fun j _ => by rw [hmkW_emb]
      have hW : W_comp y u (mkW I w') =
          W y u I (Finset.univ \ I) * W_comp (fun j => y (sdiffOrderEmb hab I j)) u w' := by
        unfold W_comp W
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
        have hf1 : (Finset.univ.filter fun x : Fin n => x ∈ I) = I := by ext x; simp
        have hf2 : (Finset.univ.filter fun x : Fin n => x ∉ I) = Finset.univ \ I := by ext x; simp
        rw [hf1, hf2]
        congr 1
        · refine Finset.prod_congr rfl fun x hx => ?_
          refine Finset.prod_congr ?_ fun _ _ => rfl
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hmkW_mem I hIcard w' x hx]
          constructor
          · intro hlt hmem; rw [hmkW_mem I hIcard w' z hmem] at hlt; exact lt_irrefl M hlt
          · intro hnz
            have hmem : z ∈ Finset.univ.map (sdiffOrderEmb hab I) := by
              rw [sdiffOrderEmb_map_univ hab hIcard]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnz⟩
            rw [Finset.mem_map] at hmem; obtain ⟨j, _, rfl⟩ := hmem
            rw [hmkW_emb]; exact (w' j).isLt
        · rw [← sdiffOrderEmb_map_univ hab hIcard, Finset.prod_map]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hfilt : (Finset.univ.filter fun z : Fin n => (mkW I w' z).val < (mkW I w' (sdiffOrderEmb hab I j)).val) =
              (Finset.univ.filter fun k : Fin b => (w' k).val < (w' j).val).map (sdiffOrderEmb hab I) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hmkW_emb]
            constructor
            · intro hlt
              have hnz : z ∉ I := by
                intro hmem; rw [hmkW_mem I hIcard w' z hmem] at hlt; exact absurd hlt (not_lt_of_ge (le_of_lt (w' j).isLt))
              have hmem : z ∈ Finset.univ.map (sdiffOrderEmb hab I) := by
                rw [sdiffOrderEmb_map_univ hab hIcard]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnz⟩
              rw [Finset.mem_map] at hmem; obtain ⟨k, _, rfl⟩ := hmem
              rw [hmkW_emb] at hlt
              exact ⟨k, hlt, rfl⟩
            · rintro ⟨k, hk, rfl⟩
              rw [hmkW_emb]; exact hk
          rw [hfilt, Finset.prod_map]
      rw [hmon, hW]

private lemma hlPF_eq_orbit_sum {K : Type*} [Field K] {d : ℕ}
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (p : Fin (d + 1) → Fin (d + 1)) (hp : Antitone p)
    (u : K) (hu : ∀ m : ℕ, m ≤ d + 1 → qfactEval m u ≠ 0) :
    hlPF y p u =
      ∑ w ∈ orbitFinset p, (∏ i : Fin (d + 1), y i ^ (w i).val) * W_comp y u w := by
  have haux := hlP_orbit_aux (d + 1) (d + 1) (fun i => (p i).val) (fun _ _ h => hp h)
    (fun i => (p i).isLt) y hy hy0 u
  have hnorm_eq :
      (∏ a : Fin (d + 1),
        ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => p i = a).card,
          ∑ k ∈ Finset.range (j + 1), u ^ k) =
      ∏ c ∈ Finset.range (d + 1), qfactEval (Finset.univ.filter fun i : Fin (d + 1) => (p i).val = c).card u := by
    have hmap : (Finset.univ : Finset (Fin (d + 1))).map Fin.valEmbedding = Finset.range (d + 1) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
      exact ⟨fun ⟨a, h⟩ => h ▸ a.isLt, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [← hmap, Finset.prod_map]
    refine Finset.prod_congr rfl fun a _ => ?_
    unfold qfactEval
    refine Finset.prod_congr ?_ fun _ _ => rfl
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Fin.ext_iff]
  have hnorm_ne :
      (∏ c ∈ Finset.range (d + 1),
        qfactEval (Finset.univ.filter fun i : Fin (d + 1) => (p i).val = c).card u) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun c _ => hu _ ?_
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun i : Fin (d + 1) => (p i).val = c)
  have horb_eq :
      (Finset.univ.filter fun w : Fin (d + 1) → Fin (d + 1) =>
        ∀ c : Fin (d + 1), (Finset.univ.filter fun i : Fin (d + 1) => (w i).val = c.val).card =
          (Finset.univ.filter fun i : Fin (d + 1) => (p i).val = c.val).card) = orbitFinset p := by
    ext w
    simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun c => ?_
    have h1 : (Finset.univ.filter fun i : Fin (d + 1) => (w i).val = c.val) =
        Finset.univ.filter fun i : Fin (d + 1) => w i = c := by
      ext i; simp [Fin.ext_iff]
    have h2 : (Finset.univ.filter fun i : Fin (d + 1) => (p i).val = c.val) =
        Finset.univ.filter fun i : Fin (d + 1) => p i = c := by
      ext i; simp [Fin.ext_iff]
    rw [h1, h2]
  unfold hlPF
  rw [hnorm_eq, haux, horb_eq, mul_div_cancel_left₀ _ hnorm_ne]

private def sortPart {d : ℕ} (v : Fin (d + 1) → Fin (d + 1)) (i : Fin (d + 1)) : Fin (d + 1) :=
  ⟨((Finset.Icc 1 d).filter fun a => i.val < (Finset.univ.filter fun j : Fin (d + 1) => a ≤ (v j).val).card).card,
    by
      have hle : ((Finset.Icc 1 d).filter fun a =>
          i.val < (Finset.univ.filter fun j : Fin (d + 1) => a ≤ (v j).val).card).card ≤ (Finset.Icc 1 d).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at hle
      omega⟩

private lemma sortPart_antitone {d : ℕ} (v : Fin (d + 1) → Fin (d + 1)) : Antitone (sortPart v) := by
  intro i₁ i₂ h
  show (sortPart v i₂).val ≤ (sortPart v i₁).val
  unfold sortPart
  dsimp only [Fin.val_mk]
  refine Finset.card_le_card fun a ha => ?_
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, lt_of_le_of_lt h ha.2⟩

private lemma sortPart_ge_iff {d : ℕ} (v : Fin (d + 1) → Fin (d + 1)) (a : ℕ) (ha1 : 1 ≤ a) (had : a ≤ d)
    (i : Fin (d + 1)) :
    a ≤ (sortPart v i).val ↔ i.val < (Finset.univ.filter fun j : Fin (d + 1) => a ≤ (v j).val).card := by
  let S := (Finset.Icc 1 d).filter fun b => i.val < (Finset.univ.filter fun j : Fin (d + 1) => b ≤ (v j).val).card
  have hdown : ∀ x y : ℕ, 1 ≤ x → x ≤ y → y ∈ S → x ∈ S := by
    intro x y hx hxy hy
    have hym := Finset.mem_filter.mp hy
    have hyI := Finset.mem_Icc.mp hym.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx, by omega⟩, ?_⟩
    exact lt_of_lt_of_le hym.2 (Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
  constructor
  · intro hle
    by_contra hnot
    have hsub : S ⊆ Finset.Ico 1 a := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      refine Finset.mem_Ico.mpr ⟨hxI.1, ?_⟩
      by_contra hge
      have haS : a ∈ S := hdown a x ha1 (le_of_not_gt hge) hx
      exact hnot (Finset.mem_filter.mp haS).2
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc
    change S.card ≤ a - 1 at hc
    change a ≤ S.card at hle
    omega
  · intro hlt
    have hsub : Finset.Icc 1 a ⊆ S := by
      intro x hx
      have hxI := Finset.mem_Icc.mp hx
      exact hdown x a hxI.1 hxI.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, had⟩, hlt⟩)
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    change a + 1 - 1 ≤ S.card at hc
    change a ≤ S.card
    omega

private lemma mem_orbitFinset_sortPart {d : ℕ} (v : Fin (d + 1) → Fin (d + 1)) :
    v ∈ orbitFinset (sortPart v) := by
  have hconj : ∀ a : ℕ, 1 ≤ a →
      (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (sortPart v i).val).card =
      (Finset.univ.filter fun j : Fin (d + 1) => a ≤ (v j).val).card := by
    intro a ha1
    by_cases had : a ≤ d
    · have heq : (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (sortPart v i).val) =
          Finset.univ.filter fun i : Fin (d + 1) =>
            i.val < (Finset.univ.filter fun j : Fin (d + 1) => a ≤ (v j).val).card := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sortPart_ge_iff v a ha1 had i]
      rw [heq, ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
      have hm : (Finset.univ.filter fun i : Fin (d + 1) =>
          i.val < (Finset.univ.filter fun j : Fin (d + 1) => a ≤ (v j).val).card).map Fin.valEmbedding =
          Finset.range (Finset.univ.filter fun j : Fin (d + 1) => a ≤ (v j).val).card := by
        ext x
        have hcle : (Finset.univ.filter fun j : Fin (d + 1) => a ≤ (v j).val).card ≤ d + 1 := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun j : Fin (d + 1) => a ≤ (v j).val)
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_range]
        exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
      rw [hm, Finset.card_range]
    · have h1 : (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (sortPart v i).val) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _; have := (sortPart v i).isLt; omega
      have h2 : (Finset.univ.filter fun j : Fin (d + 1) => a ≤ (v j).val) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j _; have := (v j).isLt; omega
      rw [h1, h2]
  have hmult : ∀ a : ℕ,
      (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a).card =
      (Finset.univ.filter fun i : Fin (d + 1) => (sortPart v i).val = a).card := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      have hu1 : (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = 0).card +
          (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (v i).val).card = d + 1 := by
        have hu : (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = 0) ∪
            (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (v i).val) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        have hd : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = 0)
            (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (v i).val) := by
          rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      have hu2 : (Finset.univ.filter fun i : Fin (d + 1) => (sortPart v i).val = 0).card +
          (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (sortPart v i).val).card = d + 1 := by
        have hu : (Finset.univ.filter fun i : Fin (d + 1) => (sortPart v i).val = 0) ∪
            (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (sortPart v i).val) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        have hd : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => (sortPart v i).val = 0)
            (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (sortPart v i).val) := by
          rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      have h1 := hconj 1 le_rfl
      omega
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have hm1 := muConj_succ_add_mult v a
      have hm2 := muConj_succ_add_mult (sortPart v) a
      have hc1 := hconj a ha1
      have hc2 := hconj (a + 1) (by omega)
      unfold muConj partMult at hm1 hm2
      omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
  have h1 : (Finset.univ.filter fun i : Fin (d + 1) => v i = c) =
      Finset.univ.filter fun i : Fin (d + 1) => (v i).val = c.val := by ext i; simp [Fin.ext_iff]
  have h2 : (Finset.univ.filter fun i : Fin (d + 1) => sortPart v i = c) =
      Finset.univ.filter fun i : Fin (d + 1) => (sortPart v i).val = c.val := by ext i; simp [Fin.ext_iff]
  rw [h1, h2, hmult c.val]

private lemma orbitFinset_sum_eq {d : ℕ} {p w : Fin (d + 1) → Fin (d + 1)} (hw : w ∈ orbitFinset p) :
    (∑ i : Fin (d + 1), (w i).val) = ∑ i : Fin (d + 1), (p i).val := by
  have hm := (Finset.mem_filter.mp hw).2
  have hsum_by_val : ∀ f : Fin (d + 1) → Fin (d + 1),
      (∑ i : Fin (d + 1), (f i).val) =
      ∑ c : Fin (d + 1), (Finset.univ.filter fun i : Fin (d + 1) => f i = c).card * c.val := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => f i = c), (f i).val) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (d + 1) => f i = c), c.val :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  rw [hsum_by_val w, hsum_by_val p]
  refine Finset.sum_congr rfl fun c _ => by rw [hm c]

private lemma orbitFinset_antitone_unique {d : ℕ} {p q : Fin (d + 1) → Fin (d + 1)}
    (hp : Antitone p) (hq : Antitone q) (hmem : q ∈ orbitFinset p) : q = p := by
  have hm := (Finset.mem_filter.mp hmem).2
  have hconj : ∀ a : ℕ, (Finset.univ.filter fun i : Fin (d + 1) => a < (q i).val).card =
      (Finset.univ.filter fun i : Fin (d + 1) => a < (p i).val).card := by
    intro a
    have hsplit : ∀ f : Fin (d + 1) → Fin (d + 1),
        (Finset.univ.filter fun i : Fin (d + 1) => a < (f i).val).card =
        ∑ c ∈ Finset.univ.filter (fun c : Fin (d + 1) => a < c.val),
          (Finset.univ.filter fun i : Fin (d + 1) => f i = c).card := by
      intro f
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun hi => ⟨f i, hi, rfl⟩, fun ⟨c, hc, heq⟩ => heq ▸ hc⟩
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hsplit q, hsplit p]
    refine Finset.sum_congr rfl fun c _ => hm c
  ext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := (antitone_filter_gt_iff hp (q i).val i).mp hlt
    rw [← hconj (q i).val, ← antitone_filter_gt_iff hq (q i).val i] at h1
    exact lt_irrefl _ h1
  · have h1 := (antitone_filter_gt_iff hq (p i).val i).mp hgt
    rw [hconj (p i).val, ← antitone_filter_gt_iff hp (p i).val i] at h1
    exact lt_irrefl _ h1

private lemma pieri_vertical_strip {K : Type*} [Field K] {d w_wt r : ℕ} (hw : w_wt + r ≤ d)
    (ν : Fin (d + 1) → Fin (d + 1)) (hν : Antitone ν) (hsumν : (∑ i : Fin (d + 1), (ν i).val) = w_wt)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (u : K) (hu : ∀ m : ℕ, m ≤ d + 1 → qfactEval m u ≠ 0) :
    elemSym y r * hlPF y ν u =
      ∑ μ ∈ Finset.univ.filter (fun μ : Fin (d + 1) → Fin (d + 1) =>
          Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = w_wt + r ∧ IsVStrip μ ν),
        (psiPrime μ ν).eval₂ (Int.castRingHom K) u * hlPF y μ u := by
  classical
  rw [hlPF_eq_orbit_sum y hy hy0 ν hν u hu, Finset.mul_sum]
  -- Step A: for each w ∈ orbitFinset ν, insert intra-block W factors via subset_elem_W_sum
  have hstepA : ∀ w ∈ orbitFinset ν,
      elemSym y r * ((∏ i : Fin (d + 1), y i ^ (w i).val) * W_comp y u w) =
      ∑ T ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard r,
        (∏ i : Fin (d + 1), y i ^ ((w i).val + if i ∈ T then 1 else 0)) *
          (W_comp y u w *
            ∏ a : Fin (d + 1),
              W y u (T ∩ Finset.univ.filter (fun i : Fin (d + 1) => w i = a))
                ((Finset.univ.filter (fun i : Fin (d + 1) => w i = a)) \ T)) := by
    intro w _
    let B : Fin (d + 1) → Finset (Fin (d + 1)) := fun a => Finset.univ.filter fun i => w i = a
    let counts : Finset (Fin (d + 1) → Fin (d + 2)) :=
      Finset.univ.filter fun k => (∑ a : Fin (d + 1), (k a).val) = r ∧ ∀ a, (k a).val ≤ (B a).card
    have hT_fiber : ∀ g : Finset (Fin (d + 1)) → K,
        (∑ T ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard r, g T) =
        ∑ k ∈ counts,
          ∑ T ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard r).filter
              (fun T => ∀ a : Fin (d + 1), (T ∩ B a).card = (k a).val), g T := by
      intro g
      let toK : Finset (Fin (d + 1)) → (Fin (d + 1) → Fin (d + 2)) := fun T a =>
        ⟨(T ∩ B a).card, by
          have hle : (T ∩ B a).card ≤ d + 1 := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (T ∩ B a)
          omega⟩
      have hmaps : ∀ T ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard r, toK T ∈ counts := by
        intro T hT
        have hTr : T.card = r := (Finset.mem_powersetCard.mp hT).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun a => Finset.card_le_card Finset.inter_subset_right⟩
        have hbi : T = Finset.univ.biUnion fun a : Fin (d + 1) => T ∩ B a := by
          ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, B,
            Finset.mem_filter]
          exact ⟨fun hi => ⟨w i, hi, rfl⟩, fun ⟨_, hi, _⟩ => hi⟩
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (d + 1))) (fun a => T ∩ B a) := by
          intro a₁ _ a₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro i h1 h2
          have e1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
          have e2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
          exact hne (e1.symm.trans e2)
        have hc := congrArg Finset.card hbi
        rw [Finset.card_biUnion hdisj, hTr] at hc
        exact hc.symm
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h a; exact congrArg (fun f : Fin (d + 1) → Fin (d + 2) => (f a).val) h
      · intro h; ext a; exact h a
    have helem_eq : elemSym y r =
        ∑ T ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard r,
          (∏ i ∈ T, y i) * ∏ a : Fin (d + 1), W y u (T ∩ B a) (B a \ T) := by
      unfold elemSym
      rw [hT_fiber (fun T => ∏ i ∈ T, y i),
        hT_fiber (fun T => (∏ i ∈ T, y i) * ∏ a : Fin (d + 1), W y u (T ∩ B a) (B a \ T))]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm := (Finset.mem_filter.mp hk).2
      let PiK := (Finset.univ : Finset (Fin (d + 1))).pi fun a => (B a).powersetCard (k a).val
      have hbij : ∀ (F : Fin (d + 1) → Finset (Fin (d + 1)) → K),
          (∑ T ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard r).filter
              (fun T => ∀ a : Fin (d + 1), (T ∩ B a).card = (k a).val),
            ∏ a : Fin (d + 1), F a (T ∩ B a)) =
          ∏ a : Fin (d + 1), ∑ I ∈ (B a).powersetCard (k a).val, F a I := by
        intro F
        rw [Finset.prod_sum]
        symm
        refine Finset.sum_bij (fun f _ => Finset.univ.biUnion fun a : Fin (d + 1) => f a (Finset.mem_univ a))
          ?_ ?_ ?_ ?_
        · intro f hf
          have hf_mem : ∀ a : Fin (d + 1), f a (Finset.mem_univ a) ⊆ B a ∧ (f a (Finset.mem_univ a)).card = (k a).val :=
            fun a => Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf a (Finset.mem_univ a))
          have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (d + 1)))
              (fun a => f a (Finset.mem_univ a)) := by
            intro a₁ _ a₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]; intro i h1 h2
            have e1 := (Finset.mem_filter.mp ((hf_mem a₁).1 h1)).2
            have e2 := (Finset.mem_filter.mp ((hf_mem a₂).1 h2)).2
            exact hne (e1.symm.trans e2)
          have hinter : ∀ a : Fin (d + 1),
              (Finset.univ.biUnion fun b : Fin (d + 1) => f b (Finset.mem_univ b)) ∩ B a =
              f a (Finset.mem_univ a) := by
            intro a; ext i
            simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨b, hib⟩, hiB⟩
              have hb : w i = b := (Finset.mem_filter.mp ((hf_mem b).1 hib)).2
              have ha : w i = a := (Finset.mem_filter.mp hiB).2
              have : b = a := hb.symm.trans ha
              subst this; exact hib
            · intro hia; exact ⟨⟨a, hia⟩, (hf_mem a).1 hia⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, fun a => ?_⟩
          · rw [Finset.card_biUnion hdisj]
            simpa only [(hf_mem _).2] using hkm.1
          · rw [hinter a, (hf_mem a).2]
        · intro f₁ hf₁ f₂ hf₂ heq
          have hf1_sub : ∀ a, f₁ a (Finset.mem_univ a) ⊆ B a :=
            fun a => (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf₁ a (Finset.mem_univ a))).1
          have hf2_sub : ∀ a, f₂ a (Finset.mem_univ a) ⊆ B a :=
            fun a => (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf₂ a (Finset.mem_univ a))).1
          ext a ha i
          have h1 : (Finset.univ.biUnion fun b : Fin (d + 1) => f₁ b (Finset.mem_univ b)) ∩ B a =
              f₁ a ha := by
            ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨b, hxb⟩, hxB⟩
              have : b = a := (Finset.mem_filter.mp (hf1_sub b hxb)).2.symm.trans (Finset.mem_filter.mp hxB).2
              subst this; exact hxb
            · intro hxa; exact ⟨⟨a, hxa⟩, hf1_sub a hxa⟩
          have h2 : (Finset.univ.biUnion fun b : Fin (d + 1) => f₂ b (Finset.mem_univ b)) ∩ B a =
              f₂ a ha := by
            ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨b, hxb⟩, hxB⟩
              have : b = a := (Finset.mem_filter.mp (hf2_sub b hxb)).2.symm.trans (Finset.mem_filter.mp hxB).2
              subst this; exact hxb
            · intro hxa; exact ⟨⟨a, hxa⟩, hf2_sub a hxa⟩
          have heqa : f₁ a ha = f₂ a ha := by rw [← h1, heq, h2]
          rw [heqa]
        · intro T hT
          have hTm := (Finset.mem_filter.mp hT).2
          refine ⟨fun a _ => T ∩ B a, Finset.mem_pi.mpr fun a _ =>
            Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hTm a⟩, ?_⟩
          ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, B, Finset.mem_filter]
          exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => ⟨w i, hi, rfl⟩⟩
        · intro f hf
          have hf_sub : ∀ a, f a (Finset.mem_univ a) ⊆ B a :=
            fun a => (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf a (Finset.mem_univ a))).1
          rw [Finset.prod_attach (Finset.univ : Finset (Fin (d + 1))) (fun a => F a (f a (Finset.mem_univ a)))]
          refine Finset.prod_congr rfl fun a _ => ?_
          congr 1
          ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · intro hxa; exact ⟨⟨a, hxa⟩, hf_sub a hxa⟩
          · rintro ⟨⟨b, hxb⟩, hxB⟩
            have : b = a := (Finset.mem_filter.mp (hf_sub b hxb)).2.symm.trans (Finset.mem_filter.mp hxB).2
            subst this; exact hxb
      have hprod_y : ∀ T : Finset (Fin (d + 1)),
          (∏ i ∈ T, y i) = ∏ a : Fin (d + 1), ∏ i ∈ T ∩ B a, y i := by
        intro T
        have hbi : T = Finset.univ.biUnion fun a : Fin (d + 1) => T ∩ B a := by
          ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, B, Finset.mem_filter]
          exact ⟨fun hi => ⟨w i, hi, rfl⟩, fun ⟨_, hi, _⟩ => hi⟩
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (d + 1))) (fun a => T ∩ B a) := by
          intro a₁ _ a₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro i h1 h2
          exact hne ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
            (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
        conv_lhs => rw [hbi, Finset.prod_biUnion hdisj]
      have h1 : (∑ T ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard r).filter
            (fun T => ∀ a : Fin (d + 1), (T ∩ B a).card = (k a).val), ∏ i ∈ T, y i) =
          ∏ a : Fin (d + 1), ∑ I ∈ (B a).powersetCard (k a).val, ∏ i ∈ I, y i := by
        rw [← hbij (fun _ I => ∏ i ∈ I, y i)]
        exact Finset.sum_congr rfl fun T _ => hprod_y T
      have h2 : (∑ T ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard r).filter
            (fun T => ∀ a : Fin (d + 1), (T ∩ B a).card = (k a).val),
            (∏ i ∈ T, y i) * ∏ a : Fin (d + 1), W y u (T ∩ B a) (B a \ T)) =
          ∏ a : Fin (d + 1), ∑ I ∈ (B a).powersetCard (k a).val, (∏ i ∈ I, y i) * W y u I (B a \ I) := by
        rw [← hbij (fun a I => (∏ i ∈ I, y i) * W y u I (B a \ I))]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [hprod_y T, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        have hsdiff : B a \ (T ∩ B a) = B a \ T := by ext i; simp
        rw [hsdiff]
      rw [h1, h2]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hkle : (k a).val ≤ d + 1 := by
        have hBle : (B a).card ≤ d + 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ (B a)
        exact (hkm.2 a).trans hBle
      exact (subset_elem_W_sum (k a).val (B a) (hkm.2 a) y hy hy0 u (hu _ hkle)).symm
    rw [helem_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hmon : (∏ i ∈ T, y i) * (∏ i : Fin (d + 1), y i ^ (w i).val) =
        ∏ i : Fin (d + 1), y i ^ ((w i).val + if i ∈ T then 1 else 0) := by
      have hT_eq : (∏ i ∈ T, y i) = ∏ i : Fin (d + 1), y i ^ (if i ∈ T then 1 else 0) := by
        have hpow : ∀ i : Fin (d + 1), y i ^ (if i ∈ T then 1 else 0) = if i ∈ T then y i else 1 := fun i => by
          split_ifs <;> simp
        simp_rw [hpow]
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext i; simp
      rw [hT_eq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by rw [pow_add]; ring
    calc
      (∏ i ∈ T, y i) * (∏ a : Fin (d + 1), W y u (T ∩ B a) (B a \ T)) *
          ((∏ i : Fin (d + 1), y i ^ (w i).val) * W_comp y u w)
        = ((∏ i ∈ T, y i) * ∏ i : Fin (d + 1), y i ^ (w i).val) *
            (W_comp y u w * ∏ a : Fin (d + 1), W y u (T ∩ B a) (B a \ T)) := by ring
      _ = _ := by rw [hmon]
  rw [Finset.sum_congr rfl hstepA, Finset.sum_sigma']
  -- Step B + C: map (w, T) ↦ (μ, v) where v = w + 1_T and μ = sortPart v
  let addInd : (Fin (d + 1) → Fin (d + 1)) → Finset (Fin (d + 1)) → (Fin (d + 1) → Fin (d + 1)) :=
    fun w T i =>
      if h : (w i).val + (if i ∈ T then 1 else 0) < d + 1 then
        ⟨(w i).val + (if i ∈ T then 1 else 0), h⟩
      else ⟨0, Nat.zero_lt_succ d⟩
  have haddInd_val : ∀ w ∈ orbitFinset ν, ∀ T ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard r,
      ∀ i : Fin (d + 1), (addInd w T i).val = (w i).val + (if i ∈ T then 1 else 0) := by
    intro w hw_mem T hT i
    have hsumw : (∑ j : Fin (d + 1), (w j).val) = w_wt := (orbitFinset_sum_eq hw_mem).trans hsumν
    have hwi_le : (w i).val ≤ w_wt := by
      rw [← hsumw]; exact Finset.single_le_sum (fun (j : Fin (d + 1)) _ => Nat.zero_le ((w j).val)) (Finset.mem_univ i)
    have hlt : (w i).val + (if i ∈ T then 1 else 0) < d + 1 := by
      by_cases hiT : i ∈ T
      · have hr_pos : 1 ≤ r := by
          rw [← (Finset.mem_powersetCard.mp hT).2]
          exact Finset.card_pos.mpr ⟨i, hiT⟩
        simp only [hiT, ↓reduceIte]; omega
      · simp only [hiT, ↓reduceIte]; omega
    simp only [addInd, dif_pos hlt]
  -- Pair-product identity (Step B)
  have hpair_W : ∀ w ∈ orbitFinset ν, ∀ T ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard r,
      W_comp y u w *
        (∏ a : Fin (d + 1),
          W y u (T ∩ Finset.univ.filter (fun i : Fin (d + 1) => w i = a))
            ((Finset.univ.filter (fun i : Fin (d + 1) => w i = a)) \ T)) =
      W_comp y u (addInd w T) *
        ∏ a ∈ Finset.Icc 1 d,
          W y u ((Finset.univ.filter (fun i : Fin (d + 1) => (addInd w T i).val = a)) \ T)
            ((Finset.univ.filter (fun i : Fin (d + 1) => (addInd w T i).val = a)) ∩ T) := by
    intro w hw_mem T hT
    let v := addInd w T
    let F : Fin (d + 1) × Fin (d + 1) → K := fun p => (y p.1 - u * y p.2) / (y p.1 - y p.2)
    have hW_as_prod : ∀ (S₁ S₂ : Finset (Fin (d + 1))),
        W y u S₁ S₂ = ∏ p ∈ S₁ ×ˢ S₂, F p := fun S₁ S₂ => by
      unfold W; rw [Finset.prod_product]
    have hL1 : W_comp y u w =
        ∏ p ∈ (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p => (w p.2).val < (w p.1).val), F p := by
      unfold W_comp
      rw [← Finset.univ_product_univ, Finset.prod_filter, Finset.prod_product]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_filter _ _
    have hL2 : (∏ a : Fin (d + 1),
          W y u (T ∩ Finset.univ.filter (fun i : Fin (d + 1) => w i = a))
            ((Finset.univ.filter (fun i : Fin (d + 1) => w i = a)) \ T)) =
        ∏ p ∈ (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter
            (fun p => (w p.2).val = (w p.1).val ∧ p.1 ∈ T ∧ p.2 ∉ T), F p := by
      simp_rw [hW_as_prod]
      rw [← Finset.prod_biUnion]
      · congr 1; ext ⟨i, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, ⟨hiT, hia⟩, ⟨hja, hjT⟩⟩
          exact ⟨by rw [hia, hja], hiT, hjT⟩
        · rintro ⟨heq, hiT, hjT⟩
          exact ⟨w i, ⟨hiT, rfl⟩, ⟨Fin.ext heq, hjT⟩⟩
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; rintro ⟨i, j⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.2.symm.trans h2.1.2.2)
    have hR1 : W_comp y u v =
        ∏ p ∈ (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p => (v p.2).val < (v p.1).val), F p := by
      unfold W_comp
      rw [← Finset.univ_product_univ, Finset.prod_filter, Finset.prod_product]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_filter _ _
    have hR2 : (∏ a ∈ Finset.Icc 1 d,
          W y u ((Finset.univ.filter (fun i : Fin (d + 1) => (v i).val = a)) \ T)
            ((Finset.univ.filter (fun i : Fin (d + 1) => (v i).val = a)) ∩ T)) =
        ∏ p ∈ (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter
            (fun p => 1 ≤ (v p.1).val ∧ (v p.2).val = (v p.1).val ∧ p.1 ∉ T ∧ p.2 ∈ T), F p := by
      simp_rw [hW_as_prod]
      rw [← Finset.prod_biUnion]
      · congr 1; ext ⟨i, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_product,
          Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ⟨ha1, _⟩, ⟨hia, hiT⟩, ⟨hja, hjT⟩⟩
          exact ⟨by omega, by omega, hiT, hjT⟩
        · rintro ⟨h1, heq, hiT, hjT⟩
          have hid : (v i).val ≤ d := Nat.lt_succ_iff.mp (v i).isLt
          exact ⟨(v i).val, ⟨h1, hid⟩, ⟨rfl, hiT⟩, ⟨heq, hjT⟩⟩
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; rintro ⟨i, j⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_filter] at h1 h2
        exact hne (h1.1.1.2.symm.trans h2.1.1.2)
    have hdisjL : Disjoint
        ((Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter fun p => (w p.2).val < (w p.1).val)
        ((Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter fun p =>
          (w p.2).val = (w p.1).val ∧ p.1 ∈ T ∧ p.2 ∉ T) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hdisjR : Disjoint
        ((Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter fun p => (v p.2).val < (v p.1).val)
        ((Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter fun p =>
          1 ≤ (v p.1).val ∧ (v p.2).val = (v p.1).val ∧ p.1 ∉ T ∧ p.2 ∈ T) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    rw [hL1, hL2, ← Finset.prod_union hdisjL, hR1, hR2, ← Finset.prod_union hdisjR]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hvi : (v i).val = (w i).val + if i ∈ T then 1 else 0 := haddInd_val w hw_mem T hT i
    have hvj : (v j).val = (w j).val + if j ∈ T then 1 else 0 := haddInd_val w hw_mem T hT j
    rw [hvi, hvj]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp only [hi, hj, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false, or_false] <;> omega
  -- Step C + D: rewrite RHS as sum over (μ, v, U) and match by bijection
  let partsRHS := Finset.univ.filter fun μ : Fin (d + 1) → Fin (d + 1) =>
    Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = w_wt + r ∧ IsVStrip μ ν
  have hrhs_expand :
      (∑ μ ∈ partsRHS, (psiPrime μ ν).eval₂ (Int.castRingHom K) u * hlPF y μ u) =
      ∑ q ∈ partsRHS.sigma (fun μ => (orbitFinset μ).sigma fun v =>
          (Finset.Icc 1 d).pi fun a =>
            (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a).powersetCard
              (partMult μ a - (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card)),
        (∏ i : Fin (d + 1), y i ^ (q.2.1 i).val) *
          (W_comp y u q.2.1 *
            ∏ a ∈ (Finset.Icc 1 d).attach,
              W y u (q.2.2 a.1 a.2) ((Finset.univ.filter fun i : Fin (d + 1) => (q.2.1 i).val = a.1) \ q.2.2 a.1 a.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμm := (Finset.mem_filter.mp hμ).2
    rw [hlPF_eq_orbit_sum y hy hy0 μ hμm.1 u hu, Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_mult : ∀ a ∈ Finset.Icc 1 d,
        (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a).card = partMult μ a := by
      intro a ha
      have had : a < d + 1 := by have := (Finset.mem_Icc.mp ha).2; omega
      have hmc := (Finset.mem_filter.mp hv).2 ⟨a, had⟩
      have h1 : (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) =
          Finset.univ.filter fun i : Fin (d + 1) => v i = ⟨a, had⟩ := by ext i; simp [Fin.ext_iff]
      have h2 : (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a) =
          Finset.univ.filter fun i : Fin (d + 1) => μ i = ⟨a, had⟩ := by ext i; simp [Fin.ext_iff]
      unfold partMult; rw [h1, h2, hmc]
    have hpsi_ev : (psiPrime μ ν).eval₂ (Int.castRingHom K) u =
        ∏ a ∈ Finset.Icc 1 d,
          ∑ U ∈ (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a).powersetCard
              (partMult μ a - (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card),
            W y u U ((Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) \ U) := by
      unfold psiPrime
      have hev_prod : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℤ,
          (∏ a ∈ s, f a).eval₂ (Int.castRingHom K) u = ∏ a ∈ s, (f a).eval₂ (Int.castRingHom K) u := by
        intro s f; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.prod_insert ha, Polynomial.eval₂_mul, ih, Finset.prod_insert ha]
      rw [hev_prod]
      refine Finset.prod_congr rfl fun a ha => ?_
      let ra := (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card
      have hra_le : ra ≤ partMult μ a :=
        Finset.card_le_card fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
      have hma_le : partMult μ a ≤ d + 1 := by
        unfold partMult; simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a)
      have hsub := subset_W_sum (m := partMult μ a - ra) (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a)
        (by rw [hv_mult a ha]; omega) y hy hy0 u (hu _ (by omega)) (hu _ (by rw [hv_mult a ha]; omega))
      rw [hv_mult a ha] at hsub
      rw [← qbinom_symm hra_le]
      exact hsub.symm
    rw [hpsi_ev, Finset.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ => by ring
  rw [hrhs_expand]
  -- Bijection between (w, T) and (μ, (v, U))
  let toRHS : (Σ _ : Fin (d + 1) → Fin (d + 1), Finset (Fin (d + 1))) →
      (Σ _ : Fin (d + 1) → Fin (d + 1),
        Σ _ : Fin (d + 1) → Fin (d + 1), ∀ a ∈ Finset.Icc 1 d, Finset (Fin (d + 1))) :=
    fun p => ⟨sortPart (addInd p.1 p.2), ⟨addInd p.1 p.2,
      fun a _ => (Finset.univ.filter fun i : Fin (d + 1) => (addInd p.1 p.2 i).val = a) \ p.2⟩⟩
  refine Finset.sum_bij (fun p _ => toRHS p) ?_ ?_ ?_ ?_
  · rintro ⟨w, T⟩ hp
    rw [Finset.mem_sigma] at hp
    have hw_mem := hp.1
    have hT_mem := hp.2
    let v := addInd w T
    let μ := sortPart v
    have hv_val : ∀ i, (v i).val = (w i).val + if i ∈ T then 1 else 0 := haddInd_val w hw_mem T hT_mem
    have hv_orb : v ∈ orbitFinset μ := mem_orbitFinset_sortPart v
    have hμ_anti : Antitone μ := sortPart_antitone v
    have hsumv : (∑ i : Fin (d + 1), (v i).val) = w_wt + r := by
      have h1 : (∑ i : Fin (d + 1), (v i).val) =
          (∑ i : Fin (d + 1), (w i).val) + ∑ i : Fin (d + 1), if i ∈ T then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hv_val i
      have h2 : (∑ i : Fin (d + 1), if i ∈ T then 1 else 0) = r := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have heq : (Finset.univ.filter fun i : Fin (d + 1) => i ∈ T) = T := by ext i; simp
        rw [heq, (Finset.mem_powersetCard.mp hT_mem).2]
      rw [h1, h2, orbitFinset_sum_eq hw_mem, hsumν]
    have hsumμ : (∑ i : Fin (d + 1), (μ i).val) = w_wt + r := (orbitFinset_sum_eq hv_orb).symm.trans hsumv
    have hconj_w : ∀ a : ℕ, (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (w i).val).card =
        muConj ν a := by
      intro a
      have hsplit : ∀ f : Fin (d + 1) → Fin (d + 1),
          (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (f i).val).card =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (d + 1) => a ≤ c.val),
            (Finset.univ.filter fun i : Fin (d + 1) => f i = c).card := by
        intro f
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun hi => ⟨f i, hi, rfl⟩, fun ⟨c, hc, heq⟩ => heq ▸ hc⟩
        · intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      unfold muConj; rw [hsplit w, hsplit ν]
      exact Finset.sum_congr rfl fun c _ => (Finset.mem_filter.mp hw_mem).2 c
    have hconj_v : ∀ a : ℕ, (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (v i).val).card =
        muConj μ a := by
      intro a
      have hsplit : ∀ f : Fin (d + 1) → Fin (d + 1),
          (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (f i).val).card =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (d + 1) => a ≤ c.val),
            (Finset.univ.filter fun i : Fin (d + 1) => f i = c).card := by
        intro f
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun hi => ⟨f i, hi, rfl⟩, fun ⟨c, hc, heq⟩ => heq ▸ hc⟩
        · intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      unfold muConj; rw [hsplit v, hsplit μ]
      exact Finset.sum_congr rfl fun c _ => (Finset.mem_filter.mp hv_orb).2 c
    have hvs : IsVStrip μ ν := by
      intro i
      constructor
      · by_cases h0 : (ν i).val = 0
        · omega
        · have ha1 : 1 ≤ (ν i).val := Nat.pos_of_ne_zero h0
          have had : (ν i).val ≤ d := Nat.lt_succ_iff.mp (ν i).isLt
          have hlt : i.val < muConj ν (ν i).val := by
            have := (antitone_val_eq_iff_Ico hν (ν i).val ha1 i).mp rfl
            exact this.2
          have hle_c : muConj ν (ν i).val ≤ (Finset.univ.filter fun j : Fin (d + 1) => (ν i).val ≤ (v j).val).card := by
            rw [← hconj_w]
            exact Finset.card_le_card fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              rw [hv_val j]; omega
          exact (sortPart_ge_iff v (ν i).val ha1 had i).mpr (lt_of_lt_of_le hlt hle_c)
      · by_contra hgt
        have ha1 : 1 ≤ (ν i).val + 2 := by omega
        have hle_mu : (ν i).val + 2 ≤ (μ i).val := by omega
        have had : (ν i).val + 2 ≤ d := le_trans hle_mu (Nat.lt_succ_iff.mp (μ i).isLt)
        have hlt_v := (sortPart_ge_iff v ((ν i).val + 2) ha1 had i).mp hle_mu
        have hle_w : (Finset.univ.filter fun j : Fin (d + 1) => (ν i).val + 2 ≤ (v j).val).card ≤
            muConj ν ((ν i).val + 1) := by
          rw [← hconj_w]
          exact Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rw [hv_val j] at hj; split_ifs at hj <;> omega
        have hlt_ν : i.val < muConj ν ((ν i).val + 1) := lt_of_lt_of_le hlt_v hle_w
        have hgt_ν : (ν i).val < (ν i).val := by
          have hc : (Finset.univ.filter fun j : Fin (d + 1) => (ν i).val < (ν j).val).card =
              muConj ν ((ν i).val + 1) := by unfold muConj; congr 1
          rw [← hc] at hlt_ν
          exact (antitone_filter_gt_iff hν (ν i).val i).mpr hlt_ν
        exact lt_irrefl _ hgt_ν
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ_anti, hsumμ, hvs⟩,
      Finset.mem_sigma.mpr ⟨hv_orb, Finset.mem_pi.mpr fun a ha => ?_⟩⟩
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
    have ha1 := (Finset.mem_Icc.mp ha).1
    have had := (Finset.mem_Icc.mp ha).2
    have hcard_Ca : (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a).card = partMult μ a := by
      have h1 : (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) =
          Finset.univ.filter fun i : Fin (d + 1) => v i = ⟨a, by omega⟩ := by ext i; simp [Fin.ext_iff]
      have h2 : (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a) =
          Finset.univ.filter fun i : Fin (d + 1) => μ i = ⟨a, by omega⟩ := by ext i; simp [Fin.ext_iff]
      unfold partMult; rw [h1, h2, (Finset.mem_filter.mp hv_orb).2 ⟨a, by omega⟩]
    have hdrop_eq_conj :
        (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card =
        muConj μ a - muConj ν a := by
      have hu : (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (μ i).val) =
          (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (ν i).val) ∪
          (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a) := by
        ext i; have := hvs i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      have hd : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (ν i).val)
          (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd] at hc
      unfold muConj; omega
    have hT_inter_card :
        ((Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) ∩ T).card = muConj μ a - muConj ν a := by
      have hu : (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (v i).val) =
          (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (w i).val) ∪
          ((Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) ∩ T) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_inter]
        rw [hv_val i]; (by_cases hi : i ∈ T <;> simp [hi]); omega
      have hd : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (w i).val)
          ((Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) ∩ T) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_inter] at h1 h2
        rw [hv_val i, if_pos h2.2] at h2; omega
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, hconj_v a, hconj_w a] at hc
      omega
    have hsdiff_c :
        ((Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) \ T).card +
        ((Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) ∩ T).card =
        (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a).card := by
      have hu := Finset.sdiff_union_inter (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) T
      have hd := Finset.disjoint_sdiff_inter (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) T
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd] at hc; exact hc
    dsimp only [toRHS]
    change ((Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) \ T).card =
      partMult μ a - (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card
    rw [hdrop_eq_conj]; omega
  · rintro ⟨w₁, T₁⟩ hp₁ ⟨w₂, T₂⟩ hp₂ heq
    rw [Finset.mem_sigma] at hp₁ hp₂
    have hv_eq : addInd w₁ T₁ = addInd w₂ T₂ := by
      have h := congrArg (fun x => x.2.1) heq; exact h
    have hU_eq : ∀ a ∈ Finset.Icc 1 d,
        (Finset.univ.filter fun i : Fin (d + 1) => (addInd w₁ T₁ i).val = a) \ T₁ =
        (Finset.univ.filter fun i : Fin (d + 1) => (addInd w₂ T₂ i).val = a) \ T₂ := by
      intro a ha
      have h := congrArg (fun x => x.2.2 a ha) heq; exact h
    have hTeq : T₁ = T₂ := by
      ext i
      have hv1 := haddInd_val w₁ hp₁.1 T₁ hp₁.2 i
      have hv2 := haddInd_val w₂ hp₂.1 T₂ hp₂.2 i
      have hv12 : (addInd w₁ T₁ i).val = (addInd w₂ T₂ i).val := congrArg (fun f => (f i).val) hv_eq
      by_cases hv0 : (addInd w₁ T₁ i).val = 0
      · have h1 : i ∉ T₁ := by intro h; rw [if_pos h] at hv1; omega
        have h2 : i ∉ T₂ := by intro h; rw [if_pos h] at hv2; omega
        simp [h1, h2]
      · have ha : (addInd w₁ T₁ i).val ∈ Finset.Icc 1 d :=
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hv0, Nat.lt_succ_iff.mp (addInd w₁ T₁ i).isLt⟩
        have hmem_iff := congrArg (fun S => i ∈ S) (hU_eq _ ha)
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hv12] at hmem_iff
        tauto
    subst hTeq
    have hweq : w₁ = w₂ := by
      ext i
      have hv1 := haddInd_val w₁ hp₁.1 T₁ hp₁.2 i
      have hv2 := haddInd_val w₂ hp₂.1 T₁ hp₂.2 i
      have hv12 : (addInd w₁ T₁ i).val = (addInd w₂ T₁ i).val := congrArg (fun f => (f i).val) hv_eq
      omega
    subst hweq; rfl
  · rintro ⟨μ, ⟨v, U⟩⟩ hq
    rw [Finset.mem_sigma] at hq
    dsimp only at hq
    have hμm := (Finset.mem_filter.mp hq.1).2
    have hq2 := Finset.mem_sigma.mp hq.2
    dsimp only at hq2
    have hv_orb := hq2.1
    have hU_mem := Finset.mem_pi.mp hq2.2
    let T : Finset (Fin (d + 1)) :=
      (Finset.Icc 1 d).attach.biUnion fun a =>
        (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a.1) \ U a.1 a.2
    have hT_iff : ∀ i : Fin (d + 1),
        i ∈ T ↔ ∃ ha : (v i).val ∈ Finset.Icc 1 d, i ∉ U (v i).val ha := by
      intro i
      simp only [T, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, Subtype.exists]
      constructor
      · rintro ⟨a, ha, heq, hni⟩; subst heq; exact ⟨ha, hni⟩
      · rintro ⟨ha, hni⟩; exact ⟨(v i).val, ha, rfl, hni⟩
    let w : Fin (d + 1) → Fin (d + 1) := fun i =>
      if i ∈ T then ⟨(v i).val - 1, by have := (v i).isLt; omega⟩ else v i
    have hv_conj : ∀ a : ℕ, (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (v i).val).card = muConj μ a := by
      intro a
      have hsplit : ∀ f : Fin (d + 1) → Fin (d + 1),
          (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (f i).val).card =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (d + 1) => a ≤ c.val),
            (Finset.univ.filter fun i : Fin (d + 1) => f i = c).card := by
        intro f
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun hi => ⟨f i, hi, rfl⟩, fun ⟨c, hc, heq⟩ => heq ▸ hc⟩
        · intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      unfold muConj; rw [hsplit v, hsplit μ]
      exact Finset.sum_congr rfl fun c _ => (Finset.mem_filter.mp hv_orb).2 c
    have hT_card_a : ∀ a (ha : a ∈ Finset.Icc 1 d),
        ((Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) \ U a ha).card =
        (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card := by
      intro a ha
      have hUa := Finset.mem_powersetCard.mp (hU_mem a ha)
      have had : a < d + 1 := by have := (Finset.mem_Icc.mp ha).2; omega
      have hCa : (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a).card = partMult μ a := by
        have h1 : (Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) =
            Finset.univ.filter fun i : Fin (d + 1) => v i = ⟨a, had⟩ := by ext i; simp [Fin.ext_iff]
        have h2 : (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a) =
            Finset.univ.filter fun i : Fin (d + 1) => μ i = ⟨a, had⟩ := by ext i; simp [Fin.ext_iff]
        unfold partMult; rw [h1, h2, (Finset.mem_filter.mp hv_orb).2 ⟨a, had⟩]
      have hra_le : (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card ≤ partMult μ a :=
        Finset.card_le_card fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUa.1, hCa, hUa.2]
      omega
    have hT_card : T.card = r := by
      rw [Finset.card_biUnion]
      · have hsum_drop : (∑ a ∈ (Finset.Icc 1 d).attach,
            ((Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a.1) \ U a.1 a.2).card) =
            ∑ a ∈ Finset.Icc 1 d, (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card := by
          rw [Finset.sum_congr rfl fun a _ => hT_card_a a.1 a.2]
          exact Finset.sum_attach (Finset.Icc 1 d)
            (fun a => (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card)
        rw [hsum_drop]
        have hdiff : ∀ i : Fin (d + 1), (μ i).val - (ν i).val =
            ∑ a ∈ Finset.Icc 1 d, if (μ i).val = a ∧ (ν i).val + 1 = a then 1 else 0 := by
          intro i
          have hvi := hμm.2.2 i
          have hid : (μ i).val ≤ d := Nat.lt_succ_iff.mp (μ i).isLt
          by_cases heq : (μ i).val = (ν i).val
          · rw [heq, Nat.sub_self]; symm; refine Finset.sum_eq_zero fun a _ => by simp; omega
          · have ha_mem : (μ i).val ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, hid⟩
            rw [Finset.sum_eq_single (μ i).val]
            · simp [show (ν i).val + 1 = (μ i).val by omega]; omega
            · intro b _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd ha_mem hnot
        have htot : (∑ i : Fin (d + 1), ((μ i).val - (ν i).val)) = r := by
          have hle : (∑ i : Fin (d + 1), (ν i).val) ≤ ∑ i : Fin (d + 1), (μ i).val :=
            Finset.sum_le_sum fun i _ => (hμm.2.2 i).1
          have hadd : (∑ i : Fin (d + 1), ((μ i).val - (ν i).val)) + (∑ i : Fin (d + 1), (ν i).val) =
              ∑ i : Fin (d + 1), (μ i).val := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hμm.2.2 i).1
          rw [hμm.2.1, hsumν] at hadd; omega
        rw [← htot]
        calc
          ∑ a ∈ Finset.Icc 1 d, (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card
            = ∑ a ∈ Finset.Icc 1 d, ∑ i : Fin (d + 1), if (μ i).val = a ∧ (ν i).val + 1 = a then 1 else 0 := by
                refine Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ i : Fin (d + 1), ∑ a ∈ Finset.Icc 1 d, if (μ i).val = a ∧ (ν i).val + 1 = a then 1 else 0 := Finset.sum_comm
          _ = ∑ i : Fin (d + 1), ((μ i).val - (ν i).val) := Finset.sum_congr rfl fun i _ => (hdiff i).symm
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_sdiff, Finset.mem_filter] at h1 h2
        exact hne (Subtype.ext (h1.1.2.symm.trans h2.1.2))
    have hw_orb : w ∈ orbitFinset ν := by
      have hw_conj : ∀ a : ℕ, 1 ≤ a →
          (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (w i).val).card = muConj ν a := by
        intro a ha1
        by_cases had : a ≤ d
        · have haI : a ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨ha1, had⟩
          have hu : (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (v i).val) =
              (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (w i).val) ∪
              ((Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) \ U a haI) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff, w]
            by_cases hiT : i ∈ T
            · rw [if_pos hiT]; dsimp only
              have ⟨ha', hni⟩ := (hT_iff i).mp hiT
              constructor
              · intro hav
                by_cases heq : (v i).val = a
                · right; refine ⟨heq, ?_⟩; subst heq; exact hni
                · left; omega
              · rintro (h | ⟨heq, _⟩) <;> omega
            · rw [if_neg hiT]
              constructor
              · intro hav; exact Or.inl hav
              · rintro (h | ⟨heq, hni⟩)
                · exact h
                · exact absurd ((hT_iff i).mpr ⟨by rw [heq]; exact haI, by subst heq; exact hni⟩) hiT
          have hd : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (w i).val)
              ((Finset.univ.filter fun i : Fin (d + 1) => (v i).val = a) \ U a haI) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_sdiff, w] at h1 h2
            have hiT : i ∈ T := (hT_iff i).mpr ⟨by rw [h2.1.2]; exact haI, by
              have heq := h2.1.2; subst heq; exact h2.2⟩
            rw [if_pos hiT] at h1; dsimp only at h1; omega
          have hc := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hd, hv_conj a, hT_card_a a haI] at hc
          have hdrop_conj :
              (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a).card +
              muConj ν a = muConj μ a := by
            have hu2 : (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (μ i).val) =
                (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a) ∪
                (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (ν i).val) := by
              ext i; have := hμm.2.2 i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
            have hd2 : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (ν i).val + 1 = a)
                (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (ν i).val) := by
              rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
            have hc2 := congrArg Finset.card hu2
            rw [Finset.card_union_of_disjoint hd2] at hc2
            unfold muConj; exact hc2.symm
          omega
        · have h1 : (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (w i).val) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro i _; have := (w i).isLt; omega
          have h2 : (Finset.univ.filter fun i : Fin (d + 1) => a ≤ (ν i).val) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro i _; have := (ν i).isLt; omega
          unfold muConj; rw [h1, h2]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
      have h1 : (Finset.univ.filter fun i : Fin (d + 1) => w i = c) =
          Finset.univ.filter fun i : Fin (d + 1) => (w i).val = c.val := by ext i; simp [Fin.ext_iff]
      have h2 : (Finset.univ.filter fun i : Fin (d + 1) => ν i = c) =
          Finset.univ.filter fun i : Fin (d + 1) => (ν i).val = c.val := by ext i; simp [Fin.ext_iff]
      rw [h1, h2]
      by_cases hc0 : c.val = 0
      · rw [hc0]
        have hu1 : (Finset.univ.filter fun i : Fin (d + 1) => (w i).val = 0).card +
            (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (w i).val).card = d + 1 := by
          have hu : (Finset.univ.filter fun i : Fin (d + 1) => (w i).val = 0) ∪
              (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (w i).val) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
          have hd : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => (w i).val = 0)
              (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (w i).val) := by
            rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
          have hc := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at hc; exact hc
        have hu2 : (Finset.univ.filter fun i : Fin (d + 1) => (ν i).val = 0).card +
            (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (ν i).val).card = d + 1 := by
          have hu : (Finset.univ.filter fun i : Fin (d + 1) => (ν i).val = 0) ∪
              (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (ν i).val) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
          have hd : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => (ν i).val = 0)
              (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (ν i).val) := by
            rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
          have hc := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at hc; exact hc
        have hconj1 := hw_conj 1 le_rfl
        unfold muConj at hconj1; omega
      · have hc1 : 1 ≤ c.val := Nat.pos_of_ne_zero hc0
        have hm1 := muConj_succ_add_mult w c.val
        have hm2 := muConj_succ_add_mult ν c.val
        have hca := hw_conj c.val hc1
        have hca1 := hw_conj (c.val + 1) (by omega)
        unfold muConj partMult at hm1 hm2
        unfold muConj at hca hca1
        omega
    have hT_pow : T ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard r :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT_card⟩
    refine ⟨⟨w, T⟩, Finset.mem_sigma.mpr ⟨hw_orb, hT_pow⟩, ?_⟩
    have hadd_eq : addInd w T = v := by
      ext i
      rw [haddInd_val w hw_orb T hT_pow i]
      by_cases hiT : i ∈ T
      · have ⟨ha', _⟩ := (hT_iff i).mp hiT
        have hpos : 1 ≤ (v i).val := (Finset.mem_Icc.mp ha').1
        simp only [w, hiT, ↓reduceIte, Fin.val_mk]; omega
      · simp only [w, hiT, ↓reduceIte, add_zero]
    have hsort_eq : sortPart (addInd w T) = μ := by
      rw [hadd_eq]
      have hmem1 : v ∈ orbitFinset (sortPart v) := mem_orbitFinset_sortPart v
      have hsymm : sortPart v ∈ orbitFinset μ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
        rw [← (Finset.mem_filter.mp hmem1).2 c, (Finset.mem_filter.mp hv_orb).2 c]
      exact orbitFinset_antitone_unique hμm.1 (sortPart_antitone v) hsymm
    have hU_eq : ∀ a (ha : a ∈ Finset.Icc 1 d),
        (Finset.univ.filter fun i : Fin (d + 1) => (addInd w T i).val = a) \ T = U a ha := by
      intro a ha
      rw [hadd_eq]
      have hUsub := (Finset.mem_powersetCard.mp (hU_mem a ha)).1
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hT_iff]
      constructor
      · rintro ⟨hia, hnot⟩
        by_contra hni
        exact hnot ⟨by rw [hia]; exact ha, by subst hia; exact hni⟩
      · intro hiU
        have hia : (v i).val = a := (Finset.mem_filter.mp (hUsub hiU)).2
        refine ⟨hia, ?_⟩
        rintro ⟨_, hni⟩
        subst hia; exact hni hiU
    dsimp only [toRHS]
    refine Sigma.ext hsort_eq (heq_of_eq (Sigma.ext hadd_eq (heq_of_eq ?_)))
    funext a ha
    exact hU_eq a ha
  · rintro ⟨w, T⟩ hp
    rw [Finset.mem_sigma] at hp
    dsimp only [toRHS]
    have hmon : (∏ i : Fin (d + 1), y i ^ ((w i).val + if i ∈ T then 1 else 0)) =
        ∏ i : Fin (d + 1), y i ^ (addInd w T i).val :=
      Finset.prod_congr rfl fun i _ => by rw [haddInd_val w hp.1 T hp.2 i]
    rw [hmon, hpair_W w hp.1 T hp.2]
    congr 2
    rw [Finset.prod_attach (Finset.Icc 1 d) (fun a =>
      W y u ((Finset.univ.filter fun i : Fin (d + 1) => (addInd w T i).val = a) \ T)
        ((Finset.univ.filter fun i : Fin (d + 1) => (addInd w T i).val = a) \
          ((Finset.univ.filter fun i : Fin (d + 1) => (addInd w T i).val = a) \ T)))]
    refine Finset.prod_congr rfl fun a _ => ?_
    congr 1
    ext i; simp

private def singleRowPart (d w : ℕ) (hw : w ≤ d) : Fin (d + 1) → Fin (d + 1) :=
  fun i => if i.val = 0 then ⟨w, by omega⟩ else ⟨0, Nat.zero_lt_succ d⟩

private def singleColPart (d r : ℕ) (hr : r ≤ d) : Fin (d + 1) → Fin (d + 1) :=
  fun i => if h : i.val < r then ⟨1, by omega⟩ else ⟨0, Nat.zero_lt_succ d⟩

private def hookPart (d k : ℕ) (_hk : k ≤ d - 1) : Fin (d + 1) → Fin (d + 1) :=
  fun i =>
    if h0 : i.val = 0 then ⟨d - k, by omega⟩
    else if h : i.val ≤ k then ⟨1, by omega⟩
    else ⟨0, Nat.zero_lt_succ d⟩

private lemma singleRowPart_antitone (d w : ℕ) (hw : w ≤ d) : Antitone (singleRowPart d w hw) := by
  intro i j hij
  show (singleRowPart d w hw j).val ≤ (singleRowPart d w hw i).val
  unfold singleRowPart; split_ifs <;> dsimp only <;> omega

private lemma singleRowPart_sum (d w : ℕ) (hw : w ≤ d) :
    (∑ i : Fin (d + 1), (singleRowPart d w hw i).val) = w := by
  rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))]
  · simp [singleRowPart]
  · intro i _ hi
    have hnz : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [singleRowPart, hnz]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma singleColPart_antitone (d r : ℕ) (hr : r ≤ d) : Antitone (singleColPart d r hr) := by
  intro i j hij
  show (singleColPart d r hr j).val ≤ (singleColPart d r hr i).val
  unfold singleColPart; split_ifs <;> dsimp only <;> omega

private lemma singleColPart_sum (d r : ℕ) (hr : r ≤ d) :
    (∑ i : Fin (d + 1), (singleColPart d r hr i).val) = r := by
  have h1 : ∀ i : Fin (d + 1), (singleColPart d r hr i).val = if i.val < r then 1 else 0 := fun i => by
    unfold singleColPart; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
  have hm : (Finset.univ.filter fun i : Fin (d + 1) => i.val < r).map Fin.valEmbedding = Finset.range r := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  rw [hm, Finset.card_range]

private lemma singleColPart_partL (d r : ℕ) (hr : r ≤ d) : partL (singleColPart d r hr) = 0 := by
  rw [partL_eq_card_gt_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; unfold singleColPart; split_ifs <;> simp

private lemma singleColPart_partLen (d r : ℕ) (hr : r ≤ d) : partLen (singleColPart d r hr) = r := by
  unfold partLen
  have heq : (Finset.univ.filter fun i : Fin (d + 1) => 0 < (singleColPart d r hr i).val) =
      Finset.univ.filter fun i : Fin (d + 1) => i.val < r := by
    ext i; unfold singleColPart; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]
  rw [heq, ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
  have hm : (Finset.univ.filter fun i : Fin (d + 1) => i.val < r).map Fin.valEmbedding = Finset.range r := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  rw [hm, Finset.card_range]

private lemma singleColPart_partN (d r : ℕ) (hr : r ≤ d) : partN (singleColPart d r hr) = ctri r := by
  unfold partN
  have h1 : ∀ i : Fin (d + 1), i.val * (singleColPart d r hr i).val = if i.val < r then i.val else 0 := fun i => by
    unfold singleColPart; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_filter]
  have hm : (Finset.univ.filter fun i : Fin (d + 1) => i.val < r).map Fin.valEmbedding = Finset.range r := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  have hs := Finset.sum_map (Finset.univ.filter fun i : Fin (d + 1) => i.val < r) Fin.valEmbedding id
  simp only [Fin.valEmbedding_apply, id_eq] at hs
  rw [← hs, hm, sum_range_id_eq_ctri]

private lemma singleRowB_singleCol (d r : ℕ) (hr : r ≤ d) :
    singleRowB (singleColPart d r hr) =
      ∏ i ∈ Finset.range (r - 1), ((X + 1 : Polynomial ℤ) ^ (i + 1) - X) := by
  unfold singleRowB
  rw [singleColPart_partLen, singleColPart_partN, Nat.sub_self, pow_zero, one_mul]

private lemma eq_singleColPart_of_partL_zero {d w : ℕ} (hw : w ≤ d) {μ : Fin (d + 1) → Fin (d + 1)}
    (hμ : Antitone μ) (hsum : (∑ i : Fin (d + 1), (μ i).val) = w) (hL : partL μ = 0) :
    μ = singleColPart d w hw := by
  have hle1 : ∀ i : Fin (d + 1), (μ i).val ≤ 1 := fun i => by
    by_contra h
    have hpos : 0 < partL μ := by
      rw [partL_eq_card_gt_one, Finset.card_pos]
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
    omega
  have hlen : partLen μ = w := by
    have h1 : ∀ i : Fin (d + 1), (μ i).val = if 0 < (μ i).val then 1 else 0 := fun i => by
      have := hle1 i; split_ifs <;> omega
    have hs : (∑ i : Fin (d + 1), (μ i).val) = partLen μ := by
      calc
        ∑ i : Fin (d + 1), (μ i).val = ∑ i : Fin (d + 1), if 0 < (μ i).val then 1 else 0 :=
          Finset.sum_congr rfl fun i _ => h1 i
        _ = ∑ _ ∈ Finset.univ.filter (fun i : Fin (d + 1) => 0 < (μ i).val), 1 := (Finset.sum_filter _ _).symm
        _ = partLen μ := by simp [partLen]
    omega
  ext i
  unfold singleColPart
  have h0 : 0 < (μ i).val ↔ i.val < w := by
    rw [antitone_filter_gt_iff hμ 0 i]
    change i.val < partLen μ ↔ i.val < w
    rw [hlen]
  have hle := hle1 i
  split_ifs with hi <;> dsimp only <;> omega

private lemma hookPart_antitone (d k : ℕ) (hk : k ≤ d - 1) : Antitone (hookPart d k hk) := by
  intro i j hij
  show (hookPart d k hk j).val ≤ (hookPart d k hk i).val
  unfold hookPart; split_ifs <;> dsimp only <;> omega

private lemma hookPart_sum (d k : ℕ) (hk : k ≤ d - 1) :
    (∑ i : Fin (d + 1), (hookPart d k hk i).val) = d := by
  have h1 : ∀ i : Fin (d + 1), (hookPart d k hk i).val =
      (if i.val = 0 then d - k else 0) + (if 1 ≤ i.val ∧ i.val ≤ k then 1 else 0) := fun i => by
    unfold hookPart; split_ifs <;> (try simp only) <;> omega
  simp_rw [h1]
  rw [Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin (d + 1), if i.val = 0 then d - k else 0) = d - k := by
    rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))]
    · simp
    · intro i _ hi; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs2 : (∑ i : Fin (d + 1), if 1 ≤ i.val ∧ i.val ≤ k then 1 else 0) = k := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
    have hm : (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ i.val ≤ k).map Fin.valEmbedding =
        Finset.Icc 1 k := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Icc]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    rw [hm, Nat.card_Icc]; omega
  rw [hs1, hs2]; omega

private lemma hlPF_singleCol {K : Type*} [Field K] {d r : ℕ} (hr : r ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (u : K) (hu : ∀ m : ℕ, m ≤ d + 1 → qfactEval m u ≠ 0) :
    hlPF y (singleColPart d r hr) u = elemSym y r := by
  classical
  rw [hlPF_eq_orbit_sum y hy hy0 _ (singleColPart_antitone d r hr) u hu]
  unfold elemSym
  rw [← subset_elem_W_sum r (Finset.univ : Finset (Fin (d + 1)))
    (by rw [Finset.card_univ, Fintype.card_fin]; omega) y hy hy0 u (hu r (by omega))]
  refine Finset.sum_bij (fun w _ => Finset.univ.filter fun i : Fin (d + 1) => (w i).val = 1) ?_ ?_ ?_ ?_
  · intro w hw
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    by_cases hd0 : d = 0
    · subst hd0
      have hr0 : r = 0 := by omega
      subst hr0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; have := (w i).isLt; omega
    · have h1 : (Finset.univ.filter fun i : Fin (d + 1) => (w i).val = 1) =
          Finset.univ.filter fun i : Fin (d + 1) => w i = ⟨1, by omega⟩ := by ext i; simp [Fin.ext_iff]
      have h2 : (Finset.univ.filter fun i : Fin (d + 1) => singleColPart d r hr i = ⟨1, by omega⟩) =
          Finset.univ.filter fun i : Fin (d + 1) => i.val < r := by
        ext i; unfold singleColPart; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        split_ifs with h <;> simp [h]
      rw [h1, (Finset.mem_filter.mp hw).2 ⟨1, by omega⟩, h2,
        ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
      have hm : (Finset.univ.filter fun i : Fin (d + 1) => i.val < r).map Fin.valEmbedding = Finset.range r := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
        exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
      rw [hm, Finset.card_range]
  · intro w₁ hw₁ w₂ hw₂ heq
    have hle1 : ∀ w ∈ orbitFinset (singleColPart d r hr), ∀ i : Fin (d + 1), (w i).val ≤ 1 := by
      intro w hw i
      by_contra hgt
      have hpos : 0 < (Finset.univ.filter fun j : Fin (d + 1) => w j = w i).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      rw [(Finset.mem_filter.mp hw).2 (w i), Finset.card_pos] at hpos
      obtain ⟨j, hj⟩ := hpos
      have hj_eq := (Finset.mem_filter.mp hj).2
      have hlt1 : (singleColPart d r hr j).val ≤ 1 := by unfold singleColPart; split_ifs <;> simp
      rw [hj_eq] at hlt1; omega
    ext i
    have h1 := hle1 w₁ hw₁ i
    have h2 := hle1 w₂ hw₂ i
    have hmem := congrArg (fun S => i ∈ S) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases h11 : (w₁ i).val = 1
    · have := hmem.mp h11; omega
    · have h21 : (w₂ i).val ≠ 1 := fun h => h11 (hmem.mpr h); omega
  · intro T hT
    have hTr : T.card = r := (Finset.mem_powersetCard.mp hT).2
    let w : Fin (d + 1) → Fin (d + 1) := fun i =>
      if hiT : i ∈ T then ⟨1, by
        by_cases hd0 : d = 0
        · subst hd0; exfalso; have hr0 : r = 0 := by omega
          rw [hr0, Finset.card_eq_zero] at hTr; subst hTr; exact Finset.notMem_empty i hiT
        · omega⟩
      else ⟨0, Nat.zero_lt_succ d⟩
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩, ?_⟩
    · by_cases hc0 : c.val = 0
      · have h1 : (Finset.univ.filter fun i : Fin (d + 1) => w i = c) = Finset.univ \ T := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Fin.ext_iff, hc0, w]
          split_ifs with hi <;> simp [hi]
        have h2 : (Finset.univ.filter fun i : Fin (d + 1) => singleColPart d r hr i = c) =
            Finset.univ.filter fun i : Fin (d + 1) => r ≤ i.val := by
          ext i; unfold singleColPart; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, hc0]
          split_ifs <;> simp <;> omega
        rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTr, h2]
        have hu : (Finset.univ.filter fun i : Fin (d + 1) => i.val < r).card +
            (Finset.univ.filter fun i : Fin (d + 1) => r ≤ i.val).card = d + 1 := by
          have hun : (Finset.univ.filter fun i : Fin (d + 1) => i.val < r) ∪
              (Finset.univ.filter fun i : Fin (d + 1) => r ≤ i.val) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
          have hd : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => i.val < r)
              (Finset.univ.filter fun i : Fin (d + 1) => r ≤ i.val) := by
            rw [Finset.disjoint_left]; intro i ha hb; simp only [Finset.mem_filter] at ha hb; omega
          have hc := congrArg Finset.card hun
          rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at hc; exact hc
        have hlt_c : (Finset.univ.filter fun i : Fin (d + 1) => i.val < r).card = r := by
          rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
          have hm : (Finset.univ.filter fun i : Fin (d + 1) => i.val < r).map Fin.valEmbedding = Finset.range r := by
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
            exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
          rw [hm, Finset.card_range]
        omega
      · by_cases hc1 : c.val = 1
        · have h1 : (Finset.univ.filter fun i : Fin (d + 1) => w i = c) = T := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, hc1, w]
            split_ifs with hi <;> simp [hi]
          have h2 : (Finset.univ.filter fun i : Fin (d + 1) => singleColPart d r hr i = c) =
              Finset.univ.filter fun i : Fin (d + 1) => i.val < r := by
            ext i; unfold singleColPart; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, hc1]
            split_ifs with h <;> simp [h]
          rw [h1, hTr, h2, ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
          have hm : (Finset.univ.filter fun i : Fin (d + 1) => i.val < r).map Fin.valEmbedding = Finset.range r := by
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
            exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
          rw [hm, Finset.card_range]
        · have h1 : (Finset.univ.filter fun i : Fin (d + 1) => w i = c) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro i _; simp only [Fin.ext_iff, w]; split_ifs <;> simp <;> omega
          have h2 : (Finset.univ.filter fun i : Fin (d + 1) => singleColPart d r hr i = c) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro i _; unfold singleColPart; simp only [Fin.ext_iff]; split_ifs <;> simp <;> omega
          rw [h1, h2]
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]; split_ifs with hi <;> simp [hi]
  · intro w hw
    have hle1 : ∀ i : Fin (d + 1), (w i).val ≤ 1 := by
      intro i; by_contra hgt
      have hpos : 0 < (Finset.univ.filter fun j : Fin (d + 1) => w j = w i).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      rw [(Finset.mem_filter.mp hw).2 (w i), Finset.card_pos] at hpos
      obtain ⟨j, hj⟩ := hpos
      have hlt1 : (singleColPart d r hr j).val ≤ 1 := by unfold singleColPart; split_ifs <;> simp
      rw [(Finset.mem_filter.mp hj).2] at hlt1; omega
    let T := Finset.univ.filter fun i : Fin (d + 1) => (w i).val = 1
    have hmon : (∏ i : Fin (d + 1), y i ^ (w i).val) = ∏ i ∈ T, y i := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (d + 1) => (w i).val = 1)]
      have h1 : (∏ i ∈ T, y i ^ (w i).val) = ∏ i ∈ T, y i :=
        Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, pow_one]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => ¬ (w i).val = 1), y i ^ (w i).val) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have := hle1 i; have hne := (Finset.mem_filter.mp hi).2
          rw [show (w i).val = 0 by omega, pow_zero]
      change (∏ i ∈ T, y i ^ (w i).val) * _ = _
      rw [h1, h2, mul_one]
    have hW : W_comp y u w = W y u T (Finset.univ \ T) := by
      unfold W_comp W
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (d + 1) => (w i).val = 1)]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => ¬ (w i).val = 1),
          ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => (w j).val < (w i).val),
            (y i - u * y j) / (y i - y j)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have := hle1 i; have hne := (Finset.mem_filter.mp hi).2
          have hz : (w i).val = 0 := by omega
          have hemp : (Finset.univ.filter fun j : Fin (d + 1) => (w j).val < (w i).val) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro j _; omega
          rw [hemp, Finset.prod_empty]
      rw [h2, mul_one]
      refine Finset.prod_congr rfl fun i hi => ?_
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext j
      have hi1 := (Finset.mem_filter.mp hi).2
      have hj1 := hle1 j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, T, hi1]
      omega
    rw [hmon, hW]

private lemma hlPF_singleRow {K : Type*} [Field K] {d w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (u : K) (hu : ∀ m : ℕ, m ≤ d + 1 → qfactEval m u ≠ 0) :
    hlPF y (singleRowPart d w hw) u =
      ∑ r : Fin (d + 1), y r ^ w * W y u {r} (Finset.univ.erase r) := by
  classical
  rw [hlPF_eq_orbit_sum y hy hy0 _ (singleRowPart_antitone d w hw) u hu]
  let mkR : Fin (d + 1) → (Fin (d + 1) → Fin (d + 1)) := fun r i =>
    if i = r then ⟨w, by omega⟩ else ⟨0, Nat.zero_lt_succ d⟩
  symm
  refine Finset.sum_bij (fun r _ => mkR r) ?_ ?_ ?_ ?_
  · intro r _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
    by_cases hcw : c.val = w
    · have h1 : (Finset.univ.filter fun i : Fin (d + 1) => mkR r i = c) = {r} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, mkR, hcw]
        (split_ifs with h <;> simp [h]); omega
      have h2 : (Finset.univ.filter fun i : Fin (d + 1) => singleRowPart d w hw i = c) = {⟨0, Nat.zero_lt_succ d⟩} := by
        ext i; unfold singleRowPart
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, hcw]
        (split_ifs with h <;> simp [h]); omega
      rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
    · by_cases hc0 : c.val = 0
      · have h1 : (Finset.univ.filter fun i : Fin (d + 1) => mkR r i = c) = Finset.univ.erase r := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Fin.ext_iff, mkR, hc0]
          by_cases h : i = r
          · simp [h]; omega
          · have hval : i.val ≠ r.val := fun hv => h (Fin.ext hv)
            simp [h, hval]
        have h2 : (Finset.univ.filter fun i : Fin (d + 1) => singleRowPart d w hw i = c) =
            Finset.univ.erase ⟨0, Nat.zero_lt_succ d⟩ := by
          ext i; unfold singleRowPart
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff, hc0]
          by_cases h : i.val = 0
          · simp [h]; omega
          · simp [h]
        rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _)]
      · have h1 : (Finset.univ.filter fun i : Fin (d + 1) => mkR r i = c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro i _; simp only [Fin.ext_iff, mkR]; split_ifs <;> simp <;> omega
        have h2 : (Finset.univ.filter fun i : Fin (d + 1) => singleRowPart d w hw i = c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro i _; unfold singleRowPart; simp only [Fin.ext_iff]; split_ifs <;> simp <;> omega
        rw [h1, h2]
  · intro r₁ _ r₂ _ heq
    have h := congrArg (fun f : Fin (d + 1) → Fin (d + 1) => (f r₁).val) heq
    simp only [mkR, ↓reduceIte] at h
    by_contra hne
    rw [if_neg hne] at h; simp at h; omega
  · intro f hf
    have hcw : (Finset.univ.filter fun i : Fin (d + 1) => f i = ⟨w, by omega⟩).card = 1 := by
      rw [(Finset.mem_filter.mp hf).2 ⟨w, by omega⟩]
      have h2 : (Finset.univ.filter fun i : Fin (d + 1) => singleRowPart d w hw i = ⟨w, by omega⟩) =
          {⟨0, Nat.zero_lt_succ d⟩} := by
        ext i; unfold singleRowPart
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        (split_ifs with h <;> simp [h]); omega
      rw [h2, Finset.card_singleton]
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcw
    have hr_mem : r ∈ Finset.univ.filter (fun i : Fin (d + 1) => f i = ⟨w, by omega⟩) := by
      rw [hr]; exact Finset.mem_singleton_self r
    have hr_val : f r = ⟨w, by omega⟩ := (Finset.mem_filter.mp hr_mem).2
    have h0_card : (Finset.univ.filter fun i : Fin (d + 1) => f i = ⟨0, Nat.zero_lt_succ d⟩).card = d := by
      rw [(Finset.mem_filter.mp hf).2 ⟨0, Nat.zero_lt_succ d⟩]
      have h2 : (Finset.univ.filter fun i : Fin (d + 1) => singleRowPart d w hw i = ⟨0, Nat.zero_lt_succ d⟩) =
          Finset.univ.erase ⟨0, Nat.zero_lt_succ d⟩ := by
        ext i; unfold singleRowPart
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff]
        by_cases h : i.val = 0
        · simp [h]; omega
        · simp [h]
      rw [h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hsub0 : (Finset.univ.filter fun i : Fin (d + 1) => f i = ⟨0, Nat.zero_lt_succ d⟩) ⊆ Finset.univ.erase r := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
      intro heq; subst heq
      have hfi := (Finset.mem_filter.mp hi).2
      rw [hr_val] at hfi; have := congrArg Fin.val hfi; simp at this; omega
    have heq0 : (Finset.univ.filter fun i : Fin (d + 1) => f i = ⟨0, Nat.zero_lt_succ d⟩) = Finset.univ.erase r :=
      Finset.eq_of_subset_of_card_le hsub0 (by rw [h0_card, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
    refine ⟨r, Finset.mem_univ r, ?_⟩
    ext i
    by_cases hir : i = r
    · subst hir; simp [mkR, hr_val]
    · have hi_mem : i ∈ Finset.univ.filter (fun i : Fin (d + 1) => f i = ⟨0, Nat.zero_lt_succ d⟩) := by
        rw [heq0]; exact Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩
      have hi0 : f i = ⟨0, Nat.zero_lt_succ d⟩ := (Finset.mem_filter.mp hi_mem).2
      simp [mkR, hir, hi0]
  · intro r _
    have hmon : (∏ i : Fin (d + 1), y i ^ (mkR r i).val) = y r ^ w := by
      rw [Finset.prod_eq_single r]
      · simp [mkR]
      · intro i _ hir; simp [mkR, hir]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hW : W_comp y u (mkR r) = W y u {r} (Finset.univ.erase r) := by
      unfold W_comp W
      rw [Finset.prod_singleton, Finset.prod_eq_single r]
      · refine Finset.prod_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, mkR, ↓reduceIte]
        by_cases hjr : j = r
        · simp [hjr]
        · simp [hjr]; omega
      · intro i _ hir
        have hemp : (Finset.univ.filter fun j : Fin (d + 1) => (mkR r j).val < (mkR r i).val) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro j _; simp [mkR, hir]
        rw [hemp, Finset.prod_empty]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hmon, hW]

private lemma elemSym_erase_rec {K : Type*} [Field K] {n : ℕ} (y : Fin n → K) (r : Fin n) :
    ∀ m : ℕ,
      (∑ I' ∈ (Finset.univ.erase r).powersetCard m, ∏ i ∈ I', y i) =
      ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k * y r ^ k * elemSym y (m - k) := by
  classical
  intro m
  induction m with
  | zero => simp [elemSym]
  | succ m ih =>
    have hsplit : elemSym y (m + 1) =
        (∑ I' ∈ (Finset.univ.erase r).powersetCard (m + 1), ∏ i ∈ I', y i) +
        y r * ∑ I' ∈ (Finset.univ.erase r).powersetCard m, ∏ i ∈ I', y i := by
      unfold elemSym
      have hu : (Finset.univ : Finset (Fin n)) = insert r (Finset.univ.erase r) :=
        (Finset.insert_erase (Finset.mem_univ r)).symm
      conv_lhs => rw [hu, Finset.powersetCard_succ_insert (Finset.notMem_erase r Finset.univ)]
      have hdisj : Disjoint ((Finset.univ.erase r).powersetCard (m + 1))
          (((Finset.univ.erase r).powersetCard m).image (insert r)) := by
        rw [Finset.disjoint_left]; intro I h1 h2
        rw [Finset.mem_image] at h2; obtain ⟨J, _, rfl⟩ := h2
        exact Finset.notMem_erase r Finset.univ ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self r J))
      rw [Finset.sum_union hdisj, Finset.sum_image]
      · congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hrJ : r ∉ J := fun h => Finset.notMem_erase r Finset.univ ((Finset.mem_powersetCard.mp hJ).1 h)
        exact Finset.prod_insert hrJ
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have h1 : r ∉ J₁ := fun h => Finset.notMem_erase r Finset.univ ((Finset.mem_powersetCard.mp hJ₁).1 h)
        have h2 : r ∉ J₂ := fun h => Finset.notMem_erase r Finset.univ ((Finset.mem_powersetCard.mp hJ₂).1 h)
        have her := congrArg (fun S => S.erase r) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using her
    have hsub : (∑ I' ∈ (Finset.univ.erase r).powersetCard (m + 1), ∏ i ∈ I', y i) =
        elemSym y (m + 1) - y r * ∑ I' ∈ (Finset.univ.erase r).powersetCard m, ∏ i ∈ I', y i :=
      eq_sub_of_add_eq hsplit.symm
    rw [hsub, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [Finset.mul_sum]
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.add_sub_add_right]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ, pow_succ]
    ring

private lemma single_row_newton {K : Type*} [Field K] {d w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (u : K) (hu1 : u ≠ 1) (hu : ∀ m : ℕ, m ≤ d + 1 → qfactEval m u ≠ 0) :
    (∑ k ∈ Finset.range w,
        (-1 : K) ^ k * elemSym y k * hlPF y (singleRowPart d (w - k) (by omega)) u) +
      (-1 : K) ^ w * (qint w).eval₂ (Int.castRingHom K) u * elemSym y w = 0 := by
  have hlag := lagrange_W_step (Finset.univ : Finset (Fin (d + 1))) w hw1
    (by rw [Finset.card_univ, Fintype.card_fin]; omega) y hy u hu1
  have hqint : (qint w).eval₂ (Int.castRingHom K) u = ∑ j ∈ Finset.range w, u ^ j := by
    unfold qint
    rw [Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hrhs :
      (∑ r : Fin (d + 1), y r * W y u {r} (Finset.univ.erase r) *
        ∑ I' ∈ (Finset.univ.erase r).powersetCard (w - 1), ∏ i ∈ I', y i) =
      ∑ k ∈ Finset.range w,
        (-1 : K) ^ (w - 1 - k) * elemSym y k * hlPF y (singleRowPart d (w - k) (by omega)) u := by
    have hstep1 :
        (∑ r : Fin (d + 1), y r * W y u {r} (Finset.univ.erase r) *
          ∑ I' ∈ (Finset.univ.erase r).powersetCard (w - 1), ∏ i ∈ I', y i) =
        ∑ r : Fin (d + 1), ∑ j ∈ Finset.range w,
          (-1 : K) ^ j * elemSym y (w - 1 - j) * (y r ^ (j + 1) * W y u {r} (Finset.univ.erase r)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [elemSym_erase_rec y r (w - 1), show w - 1 + 1 = w by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_bij (fun j _ => w - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
    · intro k hk; have := Finset.mem_range.mp hk; exact ⟨w - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjw : j < w := Finset.mem_range.mp hj
      have hsr : singleRowPart d (w - (w - 1 - j)) (by omega) = singleRowPart d (j + 1) (by omega) := by
        ext i; unfold singleRowPart; (split_ifs <;> try simp only); omega
      rw [← Finset.mul_sum, show w - 1 - (w - 1 - j) = j by omega, hsr,
        hlPF_singleRow (by omega) (by omega) y hy hy0 u hu]
  rw [← hqint, hrhs] at hlag
  change (qint w).eval₂ (Int.castRingHom K) u * elemSym y w = _ at hlag
  have hmul := congrArg (fun z : K => (-1 : K) ^ (w - 1) * z) hlag
  rw [Finset.mul_sum] at hmul
  have hsum_sign :
      (∑ k ∈ Finset.range w, (-1 : K) ^ (w - 1) *
        ((-1 : K) ^ (w - 1 - k) * elemSym y k * hlPF y (singleRowPart d (w - k) (by omega)) u)) =
      ∑ k ∈ Finset.range w, (-1 : K) ^ k * elemSym y k * hlPF y (singleRowPart d (w - k) (by omega)) u := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkw : k ≤ w - 1 := by have := Finset.mem_range.mp hk; omega
    have hsign : (-1 : K) ^ (w - 1) * (-1 : K) ^ (w - 1 - k) = (-1 : K) ^ k := by
      rw [← pow_add, show (w - 1) + (w - 1 - k) = 2 * (w - 1 - k) + k by omega, pow_add, pow_mul]
      norm_num
    calc
      (-1 : K) ^ (w - 1) * ((-1 : K) ^ (w - 1 - k) * elemSym y k * hlPF y (singleRowPart d (w - k) (by omega)) u)
        = ((-1 : K) ^ (w - 1) * (-1 : K) ^ (w - 1 - k)) * elemSym y k * hlPF y (singleRowPart d (w - k) (by omega)) u := by ring
      _ = _ := by rw [hsign]
  rw [hsum_sign] at hmul
  have hpow_w : (-1 : K) ^ w = -((-1 : K) ^ (w - 1)) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [← hmul, hpow_w]
  ring

/-! ### Module 5: Single-row transition, hook transition, and `OMA.solution` -/

private lemma psiPrime_self {d : ℕ} (μ : Fin (d + 1) → Fin (d + 1)) : psiPrime μ μ = 1 := by
  unfold psiPrime
  refine Finset.prod_eq_one fun a _ => ?_
  have hemp : (Finset.univ.filter fun i : Fin (d + 1) => (μ i).val = a ∧ (μ i).val + 1 = a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro i _; omega
  rw [hemp, Finset.card_empty, qbinom_zero_right]

private lemma psiPrime_singleCol {d w k : ℕ} (hw : w ≤ d) (hk : k ≤ w) :
    psiPrime (singleColPart d w hw) (singleColPart d (w - k) (by omega)) = qbinom w k := by
  unfold psiPrime
  by_cases hd0 : d = 0
  · subst hd0
    have hw0 : w = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hw0; subst hk0
    simp [qbinom_zero_right]
  · have h1mem : (1 : ℕ) ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [Finset.prod_eq_single 1]
    · have hm1 : partMult (singleColPart d w hw) 1 = w := by
        unfold partMult
        have heq : (Finset.univ.filter fun i : Fin (d + 1) => (singleColPart d w hw i).val = 1) =
            Finset.univ.filter fun i : Fin (d + 1) => i.val < w := by
          ext i; unfold singleColPart; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> simp [h]
        rw [heq, ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
        have hm : (Finset.univ.filter fun i : Fin (d + 1) => i.val < w).map Fin.valEmbedding = Finset.range w := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
          exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
        rw [hm, Finset.card_range]
      have hdrop : (Finset.univ.filter fun i : Fin (d + 1) =>
          (singleColPart d w hw i).val = 1 ∧ (singleColPart d (w - k) (by omega) i).val + 1 = 1).card = k := by
        have heq : (Finset.univ.filter fun i : Fin (d + 1) =>
            (singleColPart d w hw i).val = 1 ∧ (singleColPart d (w - k) (by omega) i).val + 1 = 1) =
            Finset.univ.filter fun i : Fin (d + 1) => w - k ≤ i.val ∧ i.val < w := by
          ext i; unfold singleColPart; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp <;> omega
        rw [heq, ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
        have hm : (Finset.univ.filter fun i : Fin (d + 1) => w - k ≤ i.val ∧ i.val < w).map Fin.valEmbedding =
            Finset.Ico (w - k) w := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico]
          exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
        rw [hm, Nat.card_Ico]; omega
      rw [hm1, hdrop]
    · intro a ha ha1
      have ha2 : 2 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
      have hemp : (Finset.univ.filter fun i : Fin (d + 1) =>
          (singleColPart d w hw i).val = a ∧ (singleColPart d (w - k) (by omega) i).val + 1 = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _; unfold singleColPart; split_ifs <;> simp <;> omega
      rw [hemp, Finset.card_empty, qbinom_zero_right]
    · intro hnot; exact absurd h1mem hnot

private lemma single_row_transition {K : Type*} [Field K] {d : ℕ}
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (t : K) (ht1 : t ≠ 1) (hq : t + 1 ≠ 0)
    (hqt : ∀ m : ℕ, m ≤ d + 1 → qfactEval m t ≠ 0)
    (hqq : ∀ m : ℕ, m ≤ d + 1 → qfactEval m (t + 1) ≠ 0) :
    ∀ (w : ℕ) (hw : w ≤ d),
      hlPF y (singleRowPart d w hw) t =
        ∑ μ ∈ Finset.univ.filter (fun μ : Fin (d + 1) → Fin (d + 1) =>
            Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = w),
          (singleRowB μ).eval₂ (Int.castRingHom K) t * hlPF y μ (t + 1) := by
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw
    by_cases hw0 : w = 0
    · subst hw0
      have hparts0 : (Finset.univ.filter fun μ : Fin (d + 1) → Fin (d + 1) =>
          Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = 0) = {singleColPart d 0 (Nat.zero_le d)} := by
        ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsum⟩
          ext i
          have h0 : (μ i).val = 0 := by
            have := Finset.single_le_sum (fun (j : Fin (d + 1)) _ => Nat.zero_le ((μ j).val)) (Finset.mem_univ i)
            omega
          simp [singleColPart, h0]
        · rintro rfl
          exact ⟨singleColPart_antitone d 0 _, singleColPart_sum d 0 _⟩
      have hsr0 : singleRowPart d 0 hw = singleColPart d 0 (Nat.zero_le d) := by
        ext i; unfold singleRowPart singleColPart; split_ifs <;> (try simp only) <;> omega
      rw [hparts0, Finset.sum_singleton, hsr0, singleRowB_singleCol,
        hlPF_singleCol _ y hy hy0 t hqt, hlPF_singleCol _ y hy hy0 (t + 1) hqq]
      simp [elemSym]
    · have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw0
      have hnewt := single_row_newton hw1 hw y hy hy0 t ht1 hqt
      have hrange : Finset.range w = Finset.range ((w - 1) + 1) := by rw [show w - 1 + 1 = w by omega]
      rw [hrange, Finset.sum_range_succ'] at hnewt
      simp only [pow_zero, one_mul] at hnewt
      have hsrw : singleRowPart d (w - 0) (by omega) = singleRowPart d w hw := by
        ext i; unfold singleRowPart; split_ifs <;> dsimp only <;> omega
      have he0 : elemSym y 0 = 1 := by simp [elemSym]
      rw [hsrw, he0, one_mul] at hnewt
      have hsol : hlPF y (singleRowPart d w hw) t =
          -(∑ k ∈ Finset.range (w - 1),
              (-1 : K) ^ (k + 1) * elemSym y (k + 1) * hlPF y (singleRowPart d (w - (k + 1)) (by omega)) t) -
            (-1 : K) ^ w * (qint w).eval₂ (Int.castRingHom K) t * elemSym y w := by
        linear_combination hnewt
      -- Expand each k ∈ range (w - 1) using IH + Pieri at t + 1
      have hstep_k : ∀ k ∈ Finset.range (w - 1),
          (-1 : K) ^ (k + 1) * elemSym y (k + 1) * hlPF y (singleRowPart d (w - (k + 1)) (by omega)) t =
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
              Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = w - (k + 1)),
            ∑ μ ∈ Finset.univ.filter (fun μ : Fin (d + 1) → Fin (d + 1) =>
                Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = w ∧ IsVStrip μ ν),
              ((-1 : K) ^ (k + 1) * (singleRowB ν).eval₂ (Int.castRingHom K) t *
                (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) * hlPF y μ (t + 1) := by
        intro k hk
        have hkw : k < w - 1 := Finset.mem_range.mp hk
        rw [ih (w - (k + 1)) (by omega) (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν hν => ?_
        have hνm := (Finset.mem_filter.mp hν).2
        have hpieri := pieri_vertical_strip (w_wt := w - (k + 1)) (r := k + 1) (by omega)
          ν hνm.1 hνm.2 y hy hy0 (t + 1) hqq
        rw [show w - (k + 1) + (k + 1) = w by omega] at hpieri
        calc
          (-1 : K) ^ (k + 1) * elemSym y (k + 1) *
              ((singleRowB ν).eval₂ (Int.castRingHom K) t * hlPF y ν (t + 1))
            = (-1 : K) ^ (k + 1) * (singleRowB ν).eval₂ (Int.castRingHom K) t *
                (elemSym y (k + 1) * hlPF y ν (t + 1)) := by ring
          _ = (-1 : K) ^ (k + 1) * (singleRowB ν).eval₂ (Int.castRingHom K) t *
                ∑ μ ∈ Finset.univ.filter (fun μ : Fin (d + 1) → Fin (d + 1) =>
                    Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = w ∧ IsVStrip μ ν),
                  (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1) * hlPF y μ (t + 1) := by rw [hpieri]
          _ = _ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun μ _ => by ring
      -- Swap sums to collect over μ ∈ parts_w
      let parts_w := Finset.univ.filter fun μ : Fin (d + 1) → Fin (d + 1) =>
        Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = w
      have hdouble :
          (∑ k ∈ Finset.range (w - 1),
            (-1 : K) ^ (k + 1) * elemSym y (k + 1) * hlPF y (singleRowPart d (w - (k + 1)) (by omega)) t) =
          ∑ μ ∈ parts_w,
            (∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
                Antitone ν ∧ IsVStrip μ ν ∧ 1 ≤ ∑ i : Fin (d + 1), (ν i).val ∧ ∑ i : Fin (d + 1), (ν i).val < w),
              (-1 : K) ^ (w - ∑ i : Fin (d + 1), (ν i).val) *
                (singleRowB ν).eval₂ (Int.castRingHom K) t *
                (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) * hlPF y μ (t + 1) := by
        rw [Finset.sum_congr rfl hstep_k]
        have hstep1 :
            (∑ k ∈ Finset.range (w - 1),
              ∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
                  Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = w - (k + 1)),
                ∑ μ ∈ Finset.univ.filter (fun μ : Fin (d + 1) → Fin (d + 1) =>
                    Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = w ∧ IsVStrip μ ν),
                  ((-1 : K) ^ (k + 1) * (singleRowB ν).eval₂ (Int.castRingHom K) t *
                    (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) * hlPF y μ (t + 1)) =
            ∑ μ ∈ parts_w,
              ∑ k ∈ Finset.range (w - 1),
                ∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
                    Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = w - (k + 1) ∧ IsVStrip μ ν),
                  ((-1 : K) ^ (k + 1) * (singleRowB ν).eval₂ (Int.castRingHom K) t *
                    (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) * hlPF y μ (t + 1) := by
          have hs_inner : ∀ k ∈ Finset.range (w - 1),
              (∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
                  Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = w - (k + 1)),
                ∑ μ ∈ Finset.univ.filter (fun μ : Fin (d + 1) → Fin (d + 1) =>
                    Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = w ∧ IsVStrip μ ν),
                  ((-1 : K) ^ (k + 1) * (singleRowB ν).eval₂ (Int.castRingHom K) t *
                    (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) * hlPF y μ (t + 1)) =
              ∑ μ ∈ parts_w,
                ∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
                    Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = w - (k + 1) ∧ IsVStrip μ ν),
                  ((-1 : K) ^ (k + 1) * (singleRowB ν).eval₂ (Int.castRingHom K) t *
                    (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) * hlPF y μ (t + 1) := by
            intro k _
            calc
              _ = ∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
                    Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = w - (k + 1)),
                  ∑ μ ∈ parts_w,
                    if IsVStrip μ ν then
                      ((-1 : K) ^ (k + 1) * (singleRowB ν).eval₂ (Int.castRingHom K) t *
                        (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) * hlPF y μ (t + 1)
                    else 0 := by
                  refine Finset.sum_congr rfl fun ν _ => ?_
                  rw [← Finset.sum_filter]
                  refine Finset.sum_congr ?_ fun _ _ => rfl
                  ext μ; simp only [parts_w, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
              _ = ∑ μ ∈ parts_w,
                  ∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
                    Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = w - (k + 1)),
                    if IsVStrip μ ν then
                      ((-1 : K) ^ (k + 1) * (singleRowB ν).eval₂ (Int.castRingHom K) t *
                        (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) * hlPF y μ (t + 1)
                    else 0 := Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun μ _ => ?_
                  rw [← Finset.sum_filter]
                  refine Finset.sum_congr ?_ fun _ _ => rfl
                  ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [Finset.sum_congr rfl hs_inner, Finset.sum_comm]
        rw [hstep1]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul, Finset.sum_sigma']
        refine Finset.sum_bij (fun q _ => q.2) ?_ ?_ ?_ ?_
        · rintro ⟨k, ν⟩ hq
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hq
          dsimp only at hq ⊢
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.2.1, hq.2.2.2.2, by omega, by omega⟩
        · rintro ⟨k₁, ν₁⟩ hq₁ ⟨k₂, ν₂⟩ hq₂ heq
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hq₁ hq₂
          dsimp only at hq₁ hq₂ heq; subst heq
          have hk : k₁ = k₂ := by omega
          subst hk; rfl
        · intro ν hν
          have hνm := (Finset.mem_filter.mp hν).2
          let k := w - ∑ i : Fin (d + 1), (ν i).val - 1
          have hk_lt : k < w - 1 := by omega
          refine ⟨⟨k, ν⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk_lt, ?_⟩, rfl⟩
          dsimp only
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hνm.1, by omega, hνm.2.1⟩
        · rintro ⟨k, ν⟩ hq
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hq
          dsimp only at hq
          have hk : w - ∑ i : Fin (d + 1), (ν i).val = k + 1 := by omega
          rw [hk]
      -- Combine with the single-column (-1)^w * qint w * elemSym y w term
      have hcol_mem : singleColPart d w hw ∈ parts_w :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, singleColPart_antitone d w hw, singleColPart_sum d w hw⟩
      have hsol2 : hlPF y (singleRowPart d w hw) t =
          ∑ μ ∈ parts_w,
            (-(∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
                Antitone ν ∧ IsVStrip μ ν ∧ 1 ≤ ∑ i : Fin (d + 1), (ν i).val ∧ ∑ i : Fin (d + 1), (ν i).val < w),
              (-1 : K) ^ (w - ∑ i : Fin (d + 1), (ν i).val) *
                (singleRowB ν).eval₂ (Int.castRingHom K) t *
                (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) -
              if μ = singleColPart d w hw then (-1 : K) ^ w * (qint w).eval₂ (Int.castRingHom K) t else 0) *
            hlPF y μ (t + 1) := by
        rw [hsol, hdouble]
        have hcol_term :
            (-1 : K) ^ w * (qint w).eval₂ (Int.castRingHom K) t * elemSym y w =
            ∑ μ ∈ parts_w,
              (if μ = singleColPart d w hw then (-1 : K) ^ w * (qint w).eval₂ (Int.castRingHom K) t else 0) *
                hlPF y μ (t + 1) := by
          rw [Finset.sum_eq_single (singleColPart d w hw)]
          · simp only [↓reduceIte, hlPF_singleCol hw y hy hy0 (t + 1) hqq]
          · intro μ _ hne; simp [hne]
          · intro hnot; exact absurd hcol_mem hnot
        rw [hcol_term, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => by ring
      rw [hsol2]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      congr 1
      have hμm := (Finset.mem_filter.mp hμ).2
      by_cases hL : partL μ = 0
      · have hμ_eq : μ = singleColPart d w hw := eq_singleColPart_of_partL_zero hw hμm.1 hμm.2 hL
        subst hμ_eq
        simp only [↓reduceIte]
        have hev_prod : ∀ m : ℕ,
            (∏ i ∈ Finset.range m, ((X + 1 : Polynomial ℤ) ^ (i + 1) - X)).eval₂ (Int.castRingHom K) t =
            ∏ i ∈ Finset.range m, ((t + 1) ^ (i + 1) - t) := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.prod_range_succ, Polynomial.eval₂_mul, ihm, Finset.prod_range_succ,
              Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X,
              Polynomial.eval₂_one]
        have hfilt_col :
            (∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
                Antitone ν ∧ IsVStrip (singleColPart d w hw) ν ∧
                  1 ≤ ∑ i : Fin (d + 1), (ν i).val ∧ ∑ i : Fin (d + 1), (ν i).val < w),
              (-1 : K) ^ (w - ∑ i : Fin (d + 1), (ν i).val) *
                (singleRowB ν).eval₂ (Int.castRingHom K) t *
                (psiPrime (singleColPart d w hw) ν).eval₂ (Int.castRingHom K) (t + 1)) =
            ∑ k ∈ Finset.range (w - 1),
              (-1 : K) ^ (k + 1) *
                (∏ i ∈ Finset.range (w - (k + 1) - 1), ((t + 1) ^ (i + 1) - t)) *
                (qbinom w (k + 1)).eval₂ (Int.castRingHom K) (t + 1) := by
          symm
          refine Finset.sum_bij (fun k hk => singleColPart d (w - (k + 1)) (by have := Finset.mem_range.mp hk; omega))
            ?_ ?_ ?_ ?_
          · intro k hk
            have hkw : k < w - 1 := Finset.mem_range.mp hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, singleColPart_antitone d _ _, ?_,
              by rw [singleColPart_sum]; omega, by rw [singleColPart_sum]; omega⟩
            intro i; unfold singleColPart; split_ifs <;> simp <;> omega
          · intro k₁ hk₁ k₂ hk₂ heq
            have h1 := Finset.mem_range.mp hk₁
            have h2 := Finset.mem_range.mp hk₂
            have hs1 := singleColPart_sum d (w - (k₁ + 1)) (by omega)
            have hs2 := singleColPart_sum d (w - (k₂ + 1)) (by omega)
            rw [heq] at hs1; omega
          · intro ν hν
            have hνm := (Finset.mem_filter.mp hν).2
            have hνL : partL ν = 0 := by
              rw [partL_eq_card_gt_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _
              have h1 := (hνm.2.1 i).1
              have h2 : (singleColPart d w hw i).val ≤ 1 := by unfold singleColPart; split_ifs <;> simp
              omega
            let s := ∑ i : Fin (d + 1), (ν i).val
            have hs1 : 1 ≤ s := hνm.2.2.1
            have hsw : s < w := hνm.2.2.2
            refine ⟨w - s - 1, Finset.mem_range.mpr (by omega), ?_⟩
            have hνeq := eq_singleColPart_of_partL_zero (by omega : s ≤ d) hνm.1 rfl hνL
            refine Eq.trans ?_ hνeq.symm
            ext i; unfold singleColPart; split_ifs <;> (try simp only) <;> omega
          · intro k hk
            have hkw : k < w - 1 := Finset.mem_range.mp hk
            rw [singleColPart_sum, show w - (w - (k + 1)) = k + 1 by omega,
              singleRowB_singleCol, psiPrime_singleCol hw (by omega)]
            congr 1; congr 1
            exact (hev_prod _).symm
        rw [hfilt_col]
        have hscn := congrArg (Polynomial.eval₂ (Int.castRingHom K) t) (single_col_newton_qbinom hw1)
        rw [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_pow] at hscn
        simp only [Polynomial.eval₂_neg, Polynomial.eval₂_one] at hscn
        have hscn_terms :
            (∑ k ∈ Finset.range w,
              ((-1 : Polynomial ℤ) ^ k * (qbinom w k).comp (X + 1) *
                ∏ i ∈ Finset.range (w - k - 1), ((X + 1 : Polynomial ℤ) ^ (i + 1) - X)).eval₂
                (Int.castRingHom K) t) =
            (∏ i ∈ Finset.range (w - 1), ((t + 1) ^ (i + 1) - t)) +
            ∑ k ∈ Finset.range (w - 1),
              (-1 : K) ^ (k + 1) * (∏ i ∈ Finset.range (w - (k + 1) - 1), ((t + 1) ^ (i + 1) - t)) *
                (qbinom w (k + 1)).eval₂ (Int.castRingHom K) (t + 1) := by
          have hrw : Finset.range w = Finset.range ((w - 1) + 1) := by rw [show w - 1 + 1 = w by omega]
          rw [hrw, Finset.sum_range_succ', add_comm]
          congr 1
          · simp only [Nat.sub_zero, pow_zero, one_mul, qbinom_zero_right, Polynomial.one_comp, hev_prod]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_neg,
              Polynomial.eval₂_one, Polynomial.eval₂_comp, hev_prod]
            simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one]
            ring
        rw [hscn_terms] at hscn
        rw [singleRowB_singleCol, hev_prod]
        have hpow_w : (-1 : K) ^ w = -((-1 : K) ^ (w - 1)) := by
          conv_lhs => rw [show w = (w - 1) + 1 by omega]
          rw [pow_succ]; ring
        rw [hpow_w]
        linear_combination -hscn
      · have hLpos : 1 ≤ partL μ := Nat.pos_of_ne_zero hL
        have hne_col : μ ≠ singleColPart d w hw := fun h => hL (h ▸ singleColPart_partL d w hw)
        rw [if_neg hne_col, sub_zero]
        have hrec := single_row_noncol_rec hw hμm.1 hμm.2 hLpos t hq
        have hμ_mem : μ ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) => Antitone ν ∧ IsVStrip μ ν) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμm.1, fun i => ⟨le_rfl, Nat.le_succ _⟩⟩
        rw [← Finset.add_sum_erase _ _ hμ_mem] at hrec
        have herase_eq :
            (Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) => Antitone ν ∧ IsVStrip μ ν)).erase μ =
            Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
              Antitone ν ∧ IsVStrip μ ν ∧ 1 ≤ ∑ i : Fin (d + 1), (ν i).val ∧ ∑ i : Fin (d + 1), (ν i).val < w) := by
          ext ν
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, hνa, hvs⟩
            refine ⟨hνa, hvs, ?_, ?_⟩
            · by_contra h0
              have hsum0 : (∑ i : Fin (d + 1), (ν i).val) = 0 := by omega
              have hpos : 0 < partL μ := hLpos
              rw [partL_eq_card_gt_one, Finset.card_pos] at hpos
              obtain ⟨i, hi⟩ := hpos
              have hμ2 : 2 ≤ (μ i).val := (Finset.mem_filter.mp hi).2
              have hν0 : (ν i).val = 0 := by
                have := Finset.single_le_sum (fun (j : Fin (d + 1)) _ => Nat.zero_le ((ν j).val)) (Finset.mem_univ i)
                omega
              have := (hvs i).2; omega
            · have hle : (∑ i : Fin (d + 1), (ν i).val) ≤ w :=
                (Finset.sum_le_sum fun i _ => (hvs i).1).trans_eq hμm.2
              by_contra hge
              have heq_sum : (∑ i : Fin (d + 1), (ν i).val) = ∑ i : Fin (d + 1), (μ i).val := by omega
              have hνμ : ν = μ := by
                ext i
                by_contra hnei
                have hlti : (ν i).val < (μ i).val := lt_of_le_of_ne (hvs i).1 (fun h => hnei h)
                have hstrict : (∑ j : Fin (d + 1), (ν j).val) < ∑ j : Fin (d + 1), (μ j).val :=
                  Finset.sum_lt_sum (fun j _ => (hvs j).1) ⟨i, Finset.mem_univ i, hlti⟩
                omega
              exact hne hνμ
          · rintro ⟨hνa, hvs, _, hlt⟩
            refine ⟨?_, hνa, hvs⟩
            intro heq; subst heq; omega
        rw [herase_eq, hμm.2, Nat.sub_self, pow_zero, one_mul, psiPrime_self,
          Polynomial.eval₂_one, mul_one] at hrec
        linear_combination -hrec

private lemma hook_pieri_identity {K : Type*} [Field K] {d k : ℕ} (hd : 3 ≤ d)
    (hk1 : 1 ≤ k) (hk2 : k ≤ d - 2)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (u : K) (hu : ∀ m : ℕ, m ≤ d + 1 → qfactEval m u ≠ 0) :
    elemSym y k * hlPF y (singleRowPart d (d - k) (by omega)) u =
      hlPF y (hookPart d k (by omega)) u + hlPF y (hookPart d (k - 1) (by omega)) u := by
  have hpieri := pieri_vertical_strip (w_wt := d - k) (r := k) (by omega)
    (singleRowPart d (d - k) (by omega)) (singleRowPart_antitone d (d - k) (by omega))
    (singleRowPart_sum d (d - k) (by omega)) y hy hy0 u hu
  rw [show d - k + k = d by omega] at hpieri
  rw [hpieri]
  have hset : (Finset.univ.filter fun μ : Fin (d + 1) → Fin (d + 1) =>
      Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = d ∧ IsVStrip μ (singleRowPart d (d - k) (by omega))) =
      {hookPart d k (by omega), hookPart d (k - 1) (by omega)} := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hμ, hsum, hvs⟩
      have h0 := hvs ⟨0, Nat.zero_lt_succ d⟩
      simp only [singleRowPart, ↓reduceIte, Fin.val_mk] at h0
      have hrest : ∀ i : Fin (d + 1), 1 ≤ i.val → (μ i).val ≤ 1 := by
        intro i hi
        have hv := (hvs i).2
        have hnz : i.val ≠ 0 := by omega
        simp only [singleRowPart, hnz, ↓reduceIte, Fin.val_mk] at hv
        omega
      have hcount : ∀ m : ℕ, (μ ⟨0, Nat.zero_lt_succ d⟩).val = d - m → ∀ hmle : m ≤ d - 1,
          μ = hookPart d m hmle := by
        intro m hm hmle
        have hsum_rest : (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ i.val), (μ i).val) = m := by
          have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin (d + 1) => (μ i).val)
            (Finset.mem_univ (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)))
          have her : Finset.univ.erase (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) =
              Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val := by
            ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
            constructor <;> intro h
            · have : i.val ≠ 0 := fun hz => h (Fin.ext hz); omega
            · intro heq; subst heq; simp at h
          rw [her, hm, hsum] at hsplit; omega
        have hlen_eq : partLen μ = m + 1 := by
          have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ i.val),
              (μ i).val = if 0 < (μ i).val then 1 else 0 := fun i hi => by
            have := hrest i (Finset.mem_filter.mp hi).2; split_ifs <;> omega
          have hcard_rest : (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ 0 < (μ i).val).card = m := by
            rw [← hsum_rest, Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h0pos : 0 < (μ ⟨0, Nat.zero_lt_succ d⟩).val := by omega
          have hu : (Finset.univ.filter fun i : Fin (d + 1) => 0 < (μ i).val) =
              insert ⟨0, Nat.zero_lt_succ d⟩ (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ 0 < (μ i).val) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            constructor
            · intro hi; by_cases hiz : i.val = 0
              · left; exact hiz
              · right; exact ⟨by omega, hi⟩
            · rintro (hiz | ⟨_, hi⟩)
              · have : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hiz; rw [this]; exact h0pos
              · exact hi
          have hni : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) ∉
              Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ i.val ∧ 0 < (μ i).val) := by
            simp
          unfold partLen; rw [hu, Finset.card_insert_of_notMem hni, hcard_rest]
        ext i
        by_cases hiz : i.val = 0
        · have : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hiz
          rw [this]; unfold hookPart; simp only [↓reduceDIte, Fin.val_mk]; exact hm
        · have hi1 : 1 ≤ i.val := by omega
          have hiff : 0 < (μ i).val ↔ i.val ≤ m := by
            rw [antitone_filter_gt_iff hμ 0 i]
            change i.val < partLen μ ↔ i.val ≤ m
            rw [hlen_eq]; omega
          have hle1 := hrest i hi1
          unfold hookPart
          rw [dif_neg hiz]
          split_ifs with him <;> dsimp only <;> omega
      rcases eq_or_lt_of_le h0.1 with h0eq | h0gt
      · left; exact hcount k h0eq.symm (by omega)
      · right; exact hcount (k - 1) (by omega) (by omega)
    · rintro (rfl | rfl)
      · refine ⟨hookPart_antitone d k (by omega), hookPart_sum d k (by omega), fun i => ?_⟩
        unfold hookPart singleRowPart; split_ifs <;> simp
      · refine ⟨hookPart_antitone d (k - 1) (by omega), hookPart_sum d (k - 1) (by omega), fun i => ?_⟩
        unfold hookPart singleRowPart; (split_ifs <;> simp); omega
  have hne : hookPart d k (by omega) ≠ hookPart d (k - 1) (by omega) := by
    intro h
    have h0 := congrArg (fun f : Fin (d + 1) → Fin (d + 1) => (f ⟨0, Nat.zero_lt_succ d⟩).val) h
    simp [hookPart] at h0; omega
  have hpsi1 : psiPrime (hookPart d k (by omega)) (singleRowPart d (d - k) (by omega)) = 1 := by
    unfold psiPrime
    refine Finset.prod_eq_one fun a _ => ?_
    by_cases ha1 : a = 1
    · subst ha1
      have hm1 : partMult (hookPart d k (by omega)) 1 = k := by
        unfold partMult
        have heq : (Finset.univ.filter fun i : Fin (d + 1) => (hookPart d k (by omega) i).val = 1) =
            Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ i.val ≤ k := by
          ext i; unfold hookPart; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp <;> omega
        rw [heq, ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
        have hm : (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ i.val ≤ k).map Fin.valEmbedding =
            Finset.Icc 1 k := by
          ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Icc]
          exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
        rw [hm, Nat.card_Icc]; omega
      have hdrop : (Finset.univ.filter fun i : Fin (d + 1) =>
          (hookPart d k (by omega) i).val = 1 ∧ (singleRowPart d (d - k) (by omega) i).val + 1 = 1).card = k := by
        have heq : (Finset.univ.filter fun i : Fin (d + 1) =>
            (hookPart d k (by omega) i).val = 1 ∧ (singleRowPart d (d - k) (by omega) i).val + 1 = 1) =
            Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ i.val ≤ k := by
          ext i; unfold hookPart singleRowPart; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp <;> omega
        rw [heq, ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
        have hm : (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ i.val ≤ k).map Fin.valEmbedding =
            Finset.Icc 1 k := by
          ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Icc]
          exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
        rw [hm, Nat.card_Icc]; omega
      rw [hm1, hdrop, qbinom_self]
    · have hemp : (Finset.univ.filter fun i : Fin (d + 1) =>
          (hookPart d k (by omega) i).val = a ∧ (singleRowPart d (d - k) (by omega) i).val + 1 = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _; unfold hookPart singleRowPart; split_ifs <;> simp <;> omega
      rw [hemp, Finset.card_empty, qbinom_zero_right]
  have hpsi2 : psiPrime (hookPart d (k - 1) (by omega)) (singleRowPart d (d - k) (by omega)) = 1 := by
    unfold psiPrime
    refine Finset.prod_eq_one fun a _ => ?_
    by_cases ha1 : a = 1
    · subst ha1
      have hm1 : partMult (hookPart d (k - 1) (by omega)) 1 = k - 1 := by
        unfold partMult
        have heq : (Finset.univ.filter fun i : Fin (d + 1) => (hookPart d (k - 1) (by omega) i).val = 1) =
            Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ i.val ≤ k - 1 := by
          ext i; unfold hookPart; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp <;> omega
        rw [heq, ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
        have hm : (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ i.val ≤ k - 1).map Fin.valEmbedding =
            Finset.Icc 1 (k - 1) := by
          ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Icc]
          exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
        rw [hm, Nat.card_Icc]; omega
      have hdrop : (Finset.univ.filter fun i : Fin (d + 1) =>
          (hookPart d (k - 1) (by omega) i).val = 1 ∧ (singleRowPart d (d - k) (by omega) i).val + 1 = 1).card = k - 1 := by
        have heq : (Finset.univ.filter fun i : Fin (d + 1) =>
            (hookPart d (k - 1) (by omega) i).val = 1 ∧ (singleRowPart d (d - k) (by omega) i).val + 1 = 1) =
            Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ i.val ≤ k - 1 := by
          ext i; unfold hookPart singleRowPart; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp <;> omega
        rw [heq, ← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
        have hm : (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ i.val ≤ k - 1).map Fin.valEmbedding =
            Finset.Icc 1 (k - 1) := by
          ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Icc]
          exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
        rw [hm, Nat.card_Icc]; omega
      rw [hm1, hdrop, qbinom_self]
    · by_cases ha_top : a = d - (k - 1)
      · subst ha_top
        have hmtop : partMult (hookPart d (k - 1) (by omega)) (d - (k - 1)) = 1 := by
          unfold partMult
          have heq : (Finset.univ.filter fun i : Fin (d + 1) =>
              (hookPart d (k - 1) (by omega) i).val = d - (k - 1)) = {⟨0, Nat.zero_lt_succ d⟩} := by
            ext i; unfold hookPart; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            split_ifs with h1 h2 <;> simp [h1] <;> omega
          rw [heq, Finset.card_singleton]
        have hdrop : (Finset.univ.filter fun i : Fin (d + 1) =>
            (hookPart d (k - 1) (by omega) i).val = d - (k - 1) ∧
              (singleRowPart d (d - k) (by omega) i).val + 1 = d - (k - 1)).card = 1 := by
          have heq : (Finset.univ.filter fun i : Fin (d + 1) =>
              (hookPart d (k - 1) (by omega) i).val = d - (k - 1) ∧
                (singleRowPart d (d - k) (by omega) i).val + 1 = d - (k - 1)) = {⟨0, Nat.zero_lt_succ d⟩} := by
            ext i; unfold hookPart singleRowPart
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            split_ifs with h1 h2 <;> simp [h1] <;> omega
          rw [heq, Finset.card_singleton]
        rw [hmtop, hdrop, qbinom_self]
      · have hemp : (Finset.univ.filter fun i : Fin (d + 1) =>
            (hookPart d (k - 1) (by omega) i).val = a ∧ (singleRowPart d (d - k) (by omega) i).val + 1 = a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro i _; unfold hookPart singleRowPart; split_ifs <;> simp <;> omega
        rw [hemp, Finset.card_empty, qbinom_zero_right]
  rw [hset, Finset.sum_pair hne, hpsi1, hpsi2, Polynomial.eval₂_one, one_mul, one_mul]

private lemma hook_transition {K : Type*} [Field K] {d : ℕ} (hd : 3 ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (t : K) (ht1 : t ≠ 1) (hq : t + 1 ≠ 0)
    (hqt : ∀ m : ℕ, m ≤ d + 1 → qfactEval m t ≠ 0)
    (hqq : ∀ m : ℕ, m ≤ d + 1 → qfactEval m (t + 1) ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ d - 2),
      hlPF y (hookPart d k (by omega)) t =
        ∑ μ ∈ Finset.univ.filter (fun μ : Fin (d + 1) → Fin (d + 1) =>
            Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = d),
          (hookB d k μ).eval₂ (Int.castRingHom K) t * hlPF y μ (t + 1) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : hookPart d 0 (by omega) = singleRowPart d d le_rfl := by
      ext i; unfold hookPart singleRowPart; split_ifs <;> (try simp only) <;> omega
    rw [h0, single_row_transition y hy hy0 t ht1 hq hqt hqq d le_rfl]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμm := (Finset.mem_filter.mp hμ).2
    rw [hookB_zero_eq_singleRowB (by omega) hμm.1 hμm.2]
  | succ k ih =>
    intro hk
    let parts_d := Finset.univ.filter fun μ : Fin (d + 1) → Fin (d + 1) =>
      Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = d
    have hpieri_t := hook_pieri_identity hd (Nat.succ_pos k) hk y hy hy0 t hqt
    have hrhs_pieri :
        elemSym y (k + 1) * hlPF y (singleRowPart d (d - (k + 1)) (by omega)) t =
        ∑ μ ∈ parts_d,
          ((hookB d (k + 1) μ).eval₂ (Int.castRingHom K) t + (hookB d k μ).eval₂ (Int.castRingHom K) t) *
            hlPF y μ (t + 1) := by
      rw [single_row_transition y hy hy0 t ht1 hq hqt hqq (d - (k + 1)) (by omega), Finset.mul_sum]
      have hstep :
          (∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
              Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = d - (k + 1)),
            elemSym y (k + 1) * ((singleRowB ν).eval₂ (Int.castRingHom K) t * hlPF y ν (t + 1))) =
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
              Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = d - (k + 1)),
            ∑ μ ∈ parts_d,
              if IsVStrip μ ν then
                ((singleRowB ν).eval₂ (Int.castRingHom K) t *
                  (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) * hlPF y μ (t + 1)
              else 0 := by
        refine Finset.sum_congr rfl fun ν hν => ?_
        have hνm := (Finset.mem_filter.mp hν).2
        have hp := pieri_vertical_strip (w_wt := d - (k + 1)) (r := k + 1) (by omega)
          ν hνm.1 hνm.2 y hy hy0 (t + 1) hqq
        rw [show d - (k + 1) + (k + 1) = d by omega] at hp
        calc
          elemSym y (k + 1) * ((singleRowB ν).eval₂ (Int.castRingHom K) t * hlPF y ν (t + 1))
            = (singleRowB ν).eval₂ (Int.castRingHom K) t * (elemSym y (k + 1) * hlPF y ν (t + 1)) := by ring
          _ = (singleRowB ν).eval₂ (Int.castRingHom K) t *
                ∑ μ ∈ Finset.univ.filter (fun μ : Fin (d + 1) → Fin (d + 1) =>
                    Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = d ∧ IsVStrip μ ν),
                  (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1) * hlPF y μ (t + 1) := by rw [hp]
          _ = ∑ μ ∈ Finset.univ.filter (fun μ : Fin (d + 1) → Fin (d + 1) =>
                  Antitone μ ∧ (∑ i : Fin (d + 1), (μ i).val) = d ∧ IsVStrip μ ν),
                ((singleRowB ν).eval₂ (Int.castRingHom K) t *
                  (psiPrime μ ν).eval₂ (Int.castRingHom K) (t + 1)) * hlPF y μ (t + 1) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by ring
          _ = _ := by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext μ; simp only [parts_d, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμm := (Finset.mem_filter.mp hμ).2
      rw [← Finset.sum_filter]
      have hfilt_eq :
          (Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
            Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = d - (k + 1))).filter (fun ν => IsVStrip μ ν) =
          Finset.univ.filter (fun ν : Fin (d + 1) → Fin (d + 1) =>
            Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = d - (k + 1) ∧ IsVStrip μ ν) := by
        ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hfilt_eq, ← Finset.sum_mul]
      congr 1
      by_cases hL : partL μ = 0
      · have hμ_eq : μ = singleColPart d d le_rfl := eq_singleColPart_of_partL_zero le_rfl hμm.1 hμm.2 hL
        subst hμ_eq
        have hsing :
            (Finset.univ.filter fun ν : Fin (d + 1) → Fin (d + 1) =>
              Antitone ν ∧ (∑ i : Fin (d + 1), (ν i).val) = d - (k + 1) ∧
                IsVStrip (singleColPart d d le_rfl) ν) =
            {singleColPart d (d - (k + 1)) (by omega)} := by
          ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hνa, hνs, hvs⟩
            have hνL : partL ν = 0 := by
              rw [partL_eq_card_gt_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _; have h1 := (hvs i).1
              have h2 : (singleColPart d d le_rfl i).val ≤ 1 := by unfold singleColPart; split_ifs <;> simp
              omega
            exact eq_singleColPart_of_partL_zero (by omega) hνa hνs hνL
          · rintro rfl
            refine ⟨singleColPart_antitone d _ _, singleColPart_sum d _ _, fun i => ?_⟩
            unfold singleColPart; split_ifs <;> simp <;> omega
        rw [hsing, Finset.sum_singleton, singleRowB_singleCol, psiPrime_singleCol le_rfl (by omega)]
        have h612 := congrArg (Polynomial.eval₂ (Int.castRingHom K) t) (prop_6_12 d (k + 1) (Nat.succ_pos k) (by omega))
        rw [Nat.add_sub_cancel, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_comp] at h612
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one] at h612
        unfold hookB
        rw [if_pos (singleColPart_partL d d le_rfl), if_pos (singleColPart_partL d d le_rfl)]
        exact h612.symm
      · have hLpos : 1 ≤ partL μ := Nat.pos_of_ne_zero hL
        have hrec := hookB_noncol_rec (Nat.succ_pos k) (by omega : k + 1 ≤ d - 1) hμm.1 hμm.2 hLpos t hq
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Polynomial.eval₂_add] at hrec
        unfold hookB
        rw [if_neg hL, if_neg hL]
        exact hrec.symm
    have heq_sum :
        hlPF y (hookPart d (k + 1) (by omega)) t + hlPF y (hookPart d k (by omega)) t =
        (∑ μ ∈ parts_d, (hookB d (k + 1) μ).eval₂ (Int.castRingHom K) t * hlPF y μ (t + 1)) +
        ∑ μ ∈ parts_d, (hookB d k μ).eval₂ (Int.castRingHom K) t * hlPF y μ (t + 1) := by
      have h1 := hpieri_t.symm.trans hrhs_pieri
      have hhk : hookPart d (k.succ - 1) (by omega) = hookPart d k (by omega) := by
        ext i; unfold hookPart; split_ifs <;> (try simp only) <;> omega
      rw [hhk] at h1
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => by ring
    have hih := ih (by omega)
    exact add_right_cancel (heq_sum.trans (congrArg _ hih.symm))

end Helpers

theorem OMA.solution : OMA.R_arxiv_2610_41155_R1.H1 := by
  intro d hd parts lambda hlambda hlam0 hlam1
  have hlam_m := (Finset.mem_filter.mp hlambda).2
  have hlam0_le : (lambda 0).val ≤ d := by
    have hle := Finset.single_le_sum (fun (j : Fin (d + 1)) _ => Nat.zero_le ((lambda j).val))
      (Finset.mem_univ (0 : Fin (d + 1)))
    omega
  let k := d - (lambda 0).val
  have hk_le : k ≤ d - 2 := by omega
  have hlam_eq : lambda = hookPart d k (by omega) := by
    have hrest : ∀ i : Fin (d + 1), 1 ≤ i.val → (lambda i).val ≤ 1 := by
      intro i hi
      have hle : (lambda i).val ≤ (lambda 1).val := hlam_m.1 (show (1 : Fin (d + 1)) ≤ i by
        change (1 : Fin (d + 1)).val ≤ i.val
        have h1 : (1 : Fin (d + 1)).val = 1 := by
          change (1 : ℕ) % (d + 1) = 1
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1]; omega)
      omega
    have h0_eq : (lambda ⟨0, Nat.zero_lt_succ d⟩).val = d - k := by
      change (lambda 0).val = d - (d - (lambda 0).val); omega
    have hsum_rest : (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ i.val), (lambda i).val) = k := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin (d + 1) => (lambda i).val)
        (Finset.mem_univ (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)))
      have her : Finset.univ.erase (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) =
          Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val := by
        ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
        constructor <;> intro h
        · have : i.val ≠ 0 := fun hz => h (Fin.ext hz); omega
        · intro heq; subst heq; simp at h
      rw [her, h0_eq, hlam_m.2] at hsplit; omega
    have hlen_eq : partLen lambda = k + 1 := by
      have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ i.val),
          (lambda i).val = if 0 < (lambda i).val then 1 else 0 := fun i hi => by
        have := hrest i (Finset.mem_filter.mp hi).2; split_ifs <;> omega
      have hcard_rest : (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ 0 < (lambda i).val).card = k := by
        rw [← hsum_rest, Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hu : (Finset.univ.filter fun i : Fin (d + 1) => 0 < (lambda i).val) =
          insert ⟨0, Nat.zero_lt_succ d⟩ (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ i.val ∧ 0 < (lambda i).val) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · intro hi; by_cases hiz : i.val = 0
          · left; exact hiz
          · right; exact ⟨by omega, hi⟩
        · rintro (hiz | ⟨_, hi⟩)
          · have : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hiz; rw [this]; omega
          · exact hi
      have hni : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) ∉
          Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ i.val ∧ 0 < (lambda i).val) := by simp
      unfold partLen; rw [hu, Finset.card_insert_of_notMem hni, hcard_rest]
    ext i
    by_cases hiz : i.val = 0
    · have : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hiz
      rw [this]; unfold hookPart; simp only [↓reduceDIte, Fin.val_mk]; exact h0_eq
    · have hi1 : 1 ≤ i.val := by omega
      have hiff : 0 < (lambda i).val ↔ i.val ≤ k := by
        rw [antitone_filter_gt_iff hlam_m.1 0 i]
        change i.val < partLen lambda ↔ i.val ≤ k
        rw [hlen_eq]; omega
      have hle1 := hrest i hi1
      unfold hookPart
      rw [dif_neg hiz]
      split_ifs with hik <;> dsimp only <;> omega
  refine ⟨hookB d k, fun mu _ m => hookB_nonneg d k mu m, ?_⟩
  refine (OMA.R_arxiv_2610_41155_R1.expansion_iff_int_mvPolynomial d lambda (hookB d k)).mp ?_
  let F := FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)
  let t : F := algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none)
  let y : Fin (d + 1) → F := fun i =>
    algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X (some i))
  have ht1 : t ≠ 1 := by
    intro h
    have hmap : (1 : F) = algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F 1 := (map_one _).symm
    rw [hmap] at h
    have hp := IsFractionRing.injective (MvPolynomial (Option (Fin (d + 1))) ℚ) F h
    have hev := congrArg (MvPolynomial.eval (fun _ : Option (Fin (d + 1)) => (0 : ℚ))) hp
    simp at hev
  have hq : t + 1 ≠ 0 := by
    intro h
    have hmap : t + 1 = algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none + 1) := by
      simp [t]
    rw [hmap, ← map_zero (algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F)] at h
    have hp := IsFractionRing.injective (MvPolynomial (Option (Fin (d + 1))) ℚ) F h
    have hev := congrArg (MvPolynomial.eval (fun _ : Option (Fin (d + 1)) => (1 : ℚ))) hp
    norm_num at hev
  have htrans := hook_transition hd y (OMA.R_arxiv_2610_41155_R1.varAt_some_injective (d + 1))
    (fun i => OMA.R_arxiv_2610_41155_R1.varAt_some_ne_zero i) t ht1 hq
    (fun m _ => qfactEval_t_ne_zero d m)
    (fun m _ => qfactEval_t_add_one_ne_zero d m) k hk_le
  rw [hlam_eq]
  exact htrans
