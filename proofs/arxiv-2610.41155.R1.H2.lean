import OMAReductions.R_arxiv_2610_41155_R1

-- Step arxiv-2610.41155.R1.H2: hypothesis H2 of reduction arxiv-2610.41155.R1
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

/-! ### Module 2: Positivity of `C_{N, j}(q)` via `q`-Chu-Vandermonde & `B₀, B₁` induction -/

private lemma q_chu_vandermonde_gen : ∀ (M j c : ℕ),
    qbinom (M + j + c) j =
      ∑ d ∈ Finset.range (j + 1), X ^ (d * (d + c)) * qbinom M d * qbinom (j + c) (d + c)
  | 0, j, c => by
    rw [zero_add, Finset.sum_range_succ']
    have hzero : (∑ d ∈ Finset.range j,
        X ^ ((d + 1) * (d + 1 + c)) * qbinom 0 (d + 1) * qbinom (j + c) (d + 1 + c)) = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [qbinom_zero_left]
    rw [hzero, zero_add, qbinom_zero_right]
    simp only [zero_mul, pow_zero, one_mul, zero_add]
    have hsym := qbinom_symm (by omega : c ≤ j + c)
    rw [show j + c - c = j by omega] at hsym
    exact hsym
  | M + 1, 0, c => by
    rw [zero_add, Finset.sum_range_one]
    simp only [zero_mul, pow_zero, one_mul, qbinom_zero_right, zero_add]
    exact (qbinom_self c).symm
  | M + 1, j + 1, c => by
    have ih1 := q_chu_vandermonde_gen M (j + 1) c
    have ih2 := q_chu_vandermonde_gen M j (c + 1)
    rw [show M + 1 + (j + 1) + c = (M + (j + 1) + c) + 1 by omega, qbinom_succ_succ,
      show M + (j + 1) + c - j = M + c + 1 by omega, ih1,
      show M + (j + 1) + c = M + j + (c + 1) by omega, ih2]
    have hsplit : ∀ d ∈ Finset.range (j + 1),
        X ^ ((d + 1) * (d + 1 + c)) * qbinom (M + 1) (d + 1) * qbinom (j + 1 + c) (d + 1 + c) =
          X ^ ((d + 1) * (d + 1 + c)) * qbinom M (d + 1) * qbinom (j + 1 + c) (d + 1 + c) +
          X ^ (M + c + 1) * (X ^ (d * (d + (c + 1))) * qbinom M d * qbinom (j + (c + 1)) (d + (c + 1))) := by
      intro d _
      rw [qbinom_succ_succ M d, mul_add, add_mul, show j + 1 + c = j + (c + 1) by omega,
        show d + 1 + c = d + (c + 1) by omega]
      congr 1
      by_cases hd : d ≤ M
      · have he : (d + 1) * (d + (c + 1)) + (M - d) = (M + c + 1) + d * (d + (c + 1)) := by
          zify [hd]
          ring
        calc
          X ^ ((d + 1) * (d + (c + 1))) * (X ^ (M - d) * qbinom M d) * qbinom (j + (c + 1)) (d + (c + 1))
            = X ^ ((d + 1) * (d + (c + 1)) + (M - d)) * qbinom M d * qbinom (j + (c + 1)) (d + (c + 1)) := by
                rw [pow_add]; ring
          _ = X ^ ((M + c + 1) + d * (d + (c + 1))) * qbinom M d * qbinom (j + (c + 1)) (d + (c + 1)) := by
                rw [he]
          _ = _ := by rw [pow_add]; ring
      · have hz : qbinom M d = 0 := qbinom_eq_zero_of_lt (by omega)
        simp [hz]
    symm
    rw [Finset.sum_range_succ']
    simp_rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlhs0 :
        (∑ d ∈ Finset.range (j + 1 + 1),
          X ^ (d * (d + c)) * qbinom M d * qbinom (j + 1 + c) (d + c)) =
        (∑ d ∈ Finset.range (j + 1),
          X ^ ((d + 1) * (d + 1 + c)) * qbinom M (d + 1) * qbinom (j + 1 + c) (d + 1 + c)) +
          X ^ (0 * (0 + c)) * qbinom M 0 * qbinom (j + 1 + c) (0 + c) :=
      Finset.sum_range_succ' _ (j + 1)
    rw [hlhs0]
    simp only [qbinom_zero_right]
    ring

private lemma q_chu_vandermonde (M j : ℕ) :
    qbinom (M + j) j = ∑ d ∈ Finset.range (j + 1), X ^ (d * d) * qbinom M d * qbinom j d := by
  simpa using q_chu_vandermonde_gen M j 0

private lemma qbinom_diff_eq_shift {M j : ℕ} (hj : 1 ≤ j) (hMj : j ≤ M) :
    qbinom (M + j) j - qbinom (M + j) (j - 1) =
      X ^ j * (qbinom (M + j) j - X ^ (M - j + 1) * qbinom (M + j) (j - 1)) := by
  have hden : qfact j * qfact (M + 1) ≠ 0 := mul_ne_zero (qfact_ne_zero j) (qfact_ne_zero (M + 1))
  apply mul_right_cancel₀ hden
  have h1a : qbinom (M + j) j * qfact j * qfact M = qfact (M + j) := by
    simpa [show M + j - j = M by omega] using qbinom_mul_qfact (n := M + j) (k := j) (by omega)
  have h1 : qbinom (M + j) j * (qfact j * qfact (M + 1)) = qfact (M + j) * qint (M + 1) := by
    rw [qfact_succ M]
    calc
      qbinom (M + j) j * (qfact j * (qfact M * qint (M + 1)))
        = (qbinom (M + j) j * qfact j * qfact M) * qint (M + 1) := by ring
      _ = qfact (M + j) * qint (M + 1) := by rw [h1a]
  have h2a : qbinom (M + j) (j - 1) * qfact (j - 1) * qfact (M + 1) = qfact (M + j) := by
    simpa [show M + j - (j - 1) = M + 1 by omega] using
      qbinom_mul_qfact (n := M + j) (k := j - 1) (by omega)
  have h2 : qbinom (M + j) (j - 1) * (qfact j * qfact (M + 1)) = qfact (M + j) * qint j := by
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj_eq, qfact_succ (j - 1), ← hj_eq]
    calc
      qbinom (M + j) (j - 1) * (qfact (j - 1) * qint j * qfact (M + 1))
        = (qbinom (M + j) (j - 1) * qfact (j - 1) * qfact (M + 1)) * qint j := by ring
      _ = qfact (M + j) * qint j := by rw [h2a]
  have hqadd : qint (M + 1) = qint (M - j + 1) + X ^ (M - j + 1) * qint j := by
    rw [← qint_add (M - j + 1) j, show M - j + 1 + j = M + 1 by omega]
  have hqsub : qint (M + 1 - j) = qint (M + 1) - X ^ (M - j + 1) * qint j := by
    rw [show M + 1 - j = M - j + 1 by omega, hqadd]
    ring
  rw [sub_mul, h1, h2, ← mul_sub, qint_sub (by omega : j ≤ M + 1), hqsub]
  calc
    qfact (M + j) * (X ^ j * (qint (M + 1) - X ^ (M - j + 1) * qint j))
      = X ^ j * (qfact (M + j) * qint (M + 1) - X ^ (M - j + 1) * (qfact (M + j) * qint j)) := by ring
    _ = X ^ j * (qbinom (M + j) j * (qfact j * qfact (M + 1)) -
          X ^ (M - j + 1) * (qbinom (M + j) (j - 1) * (qfact j * qfact (M + 1)))) := by rw [h1, h2]
    _ = _ := by ring

private noncomputable def A0 (M j d : ℕ) : Polynomial ℤ :=
  if M = 0 then 0 else X ^ (d * d) * qbinom (M - 1) d * qbinom j d

private noncomputable def A1 (M j d : ℕ) : Polynomial ℤ :=
  if M = 0 then (if 1 ≤ j ∧ d = 0 then 1 else 0)
  else if d = 0 then 0
  else X ^ (M + d * (d - 1)) * qbinom (M - 1) (d - 1) * qbinom j d

private lemma A0_add_A1 {M j d : ℕ} (hM : 1 ≤ M) :
    A0 (M + 1) j d = A0 M j d + A1 M j d := by
  have hMnz : M ≠ 0 := by omega
  rcases d with _ | d
  · simp [A0, A1, hMnz, qbinom_zero_right]
  · simp only [A0, A1, Nat.succ_ne_zero, ↓reduceIte, hMnz, Nat.add_sub_cancel]
    have hMs : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hMs, qbinom_succ_succ (M - 1) d]
    rw [mul_add, add_mul]
    congr 1
    by_cases hdM : d ≤ M - 1
    · have hexp : (d + 1) * (d + 1) + (M - 1 - d) = M + (d + 1) * d := by
        zify [hdM, hM]
        ring
      rw [show X ^ ((d + 1) * (d + 1)) * (X ^ (M - 1 - d) * qbinom (M - 1) d) * qbinom j (d + 1) =
          X ^ ((d + 1) * (d + 1) + (M - 1 - d)) * qbinom (M - 1) d * qbinom j (d + 1) by
            rw [pow_add]; ring, hexp]
    · rw [qbinom_eq_zero_of_lt (by omega : M - 1 < d)]
      simp

private lemma A1_succ_right {M j d : ℕ} (hM : 1 ≤ M) :
    A1 M (j + 1) d = A1 M j d + if d = 0 then 0 else X ^ (M + j) * A0 M j (d - 1) := by
  have hMnz : M ≠ 0 := by omega
  rcases d with _ | d
  · simp [A1, hMnz]
  · simp only [A1, A0, hMnz, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
    rw [qbinom_succ_succ j d, mul_add]
    congr 1
    by_cases hdj : d ≤ j
    · have hexp : M + (d + 1) * d + (j - d) = (M + j) + d * d := by
        zify [hdj]
        ring
      calc
        X ^ (M + (d + 1) * d) * qbinom (M - 1) d * (X ^ (j - d) * qbinom j d)
          = X ^ (M + (d + 1) * d + (j - d)) * qbinom (M - 1) d * qbinom j d := by
              rw [pow_add]; ring
        _ = X ^ ((M + j) + d * d) * qbinom (M - 1) d * qbinom j d := by rw [hexp]
        _ = X ^ (M + j) * (X ^ (d * d) * qbinom (M - 1) d * qbinom j d) := by
              rw [pow_add]; ring
    · rw [qbinom_eq_zero_of_lt (by omega : j < d)]
      simp

private lemma A0_diag_eq {j d : ℕ} (hj : 1 ≤ j) :
    A0 j j d = A0 (j + 1) (j - 1) d := by
  have hjnz : j ≠ 0 := by omega
  simp only [A0, hjnz, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  ring

private lemma A1_zero_right {M d : ℕ} (hM : 1 ≤ M) : A1 M 0 d = 0 := by
  have hMnz : M ≠ 0 := by omega
  rcases d with _ | d
  · simp [A1, hMnz]
  · simp [A1, hMnz, qbinom_zero_left]

private noncomputable def B01 (M j d : ℕ) : Polynomial ℤ × Polynomial ℤ :=
  if h : M < j ∨ M = 0 then (0, 0)
  else if hj0 : j = 0 then (if d = 0 then 1 else 0, 0)
  else
    let b0 := if M = j then 0 else (B01 (M - 1) j d).1 + (B01 (M - 1) j d).2
    let b1 := (B01 M (j - 1) d).2 + if d = 0 then 0 else X ^ (M + j - 1) * (B01 M (j - 1) (d - 1)).1
    (b0, b1)
termination_by M + j

private noncomputable def B0 (M j d : ℕ) : Polynomial ℤ := (B01 M j d).1

private noncomputable def B1 (M j d : ℕ) : Polynomial ℤ := (B01 M j d).2

private lemma B0_of_lt_or_zero {M j d : ℕ} (h : M < j ∨ M = 0) : B0 M j d = 0 := by
  unfold B0
  rw [B01, dif_pos h]

private lemma B1_of_lt_or_zero {M j d : ℕ} (h : M < j ∨ M = 0) : B1 M j d = 0 := by
  unfold B1
  rw [B01, dif_pos h]

private lemma B0_zero {M d : ℕ} (hM : 1 ≤ M) : B0 M 0 d = if d = 0 then 1 else 0 := by
  have h : ¬ (M < 0 ∨ M = 0) := by omega
  unfold B0
  rw [B01, dif_neg h, dif_pos rfl]

private lemma B1_zero {M d : ℕ} (hM : 1 ≤ M) : B1 M 0 d = 0 := by
  have h : ¬ (M < 0 ∨ M = 0) := by omega
  unfold B1
  rw [B01, dif_neg h, dif_pos rfl]

private lemma B0_rec {M j d : ℕ} (hj : 1 ≤ j) (hMj : j ≤ M) :
    B0 M j d = if M = j then 0 else B0 (M - 1) j d + B1 (M - 1) j d := by
  have h1 : ¬ (M < j ∨ M = 0) := by omega
  have h2 : j ≠ 0 := by omega
  unfold B0 B1
  conv_lhs => rw [B01, dif_neg h1, dif_neg h2]

private lemma B1_rec {M j d : ℕ} (hj : 1 ≤ j) (hMj : j ≤ M) :
    B1 M j d = B1 M (j - 1) d + if d = 0 then 0 else X ^ (M + j - 1) * B0 M (j - 1) (d - 1) := by
  have h1 : ¬ (M < j ∨ M = 0) := by omega
  have h2 : j ≠ 0 := by omega
  unfold B0 B1
  conv_lhs => rw [B01, dif_neg h1, dif_neg h2]

private lemma B0_B1_nonneg (s : ℕ) :
    ∀ M j d m, M + j ≤ s → 0 ≤ (B0 M j d).coeff m ∧ 0 ≤ (B1 M j d).coeff m := by
  induction s with
  | zero =>
    intro M j d m hs
    have hM0 : M = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hM0 hj0
    simp [B0_of_lt_or_zero, B1_of_lt_or_zero]
  | succ s ih =>
    intro M j d m hs
    by_cases h1 : M < j ∨ M = 0
    · simp [B0_of_lt_or_zero h1, B1_of_lt_or_zero h1]
    · by_cases h2 : j = 0
      · subst h2
        rw [B0_zero (by omega), B1_zero (by omega)]
        constructor
        · by_cases hd : d = 0
          · simp [hd, Polynomial.coeff_one]; split_ifs <;> norm_num
          · simp [hd]
        · simp
      · have hB0_rec := B0_rec (M := M) (j := j) (d := d) (by omega) (by omega)
        have hB1_rec := B1_rec (M := M) (j := j) (d := d) (by omega) (by omega)
        have hB0 : 0 ≤ (B0 M j d).coeff m := by
          rw [hB0_rec]
          split_ifs
          · simp
          · exact coeff_nonneg_add (fun k => (ih (M - 1) j d k (by omega)).1)
              (fun k => (ih (M - 1) j d k (by omega)).2) m
        have hB1 : 0 ≤ (B1 M j d).coeff m := by
          rw [hB1_rec]
          split_ifs
          · simpa using (ih M (j - 1) d m (by omega)).2
          · exact coeff_nonneg_add (fun k => (ih M (j - 1) d k (by omega)).2)
              (coeff_nonneg_X_pow_mul (M + j - 1) (fun k => (ih M (j - 1) (d - 1) k (by omega)).1)) m
        exact ⟨hB0, hB1⟩

private lemma B0_B1_eq_A_diff (s : ℕ) :
    ∀ M j d, M + j ≤ s → 1 ≤ j → j ≤ M →
      B0 M j d = A0 M j d - A0 (M + 1) (j - 1) d ∧
      B1 M j d = A1 M j d - A1 (M + 1) (j - 1) d := by
  induction s with
  | zero =>
    intro M j d hs hj _
    omega
  | succ s ih =>
    intro M j d hs hj hMj
    have hB1_rec := B1_rec (M := M) (j := j) (d := d) hj hMj
    have hB0_rec := B0_rec (M := M) (j := j) (d := d) hj hMj
    have hB1 : B1 M j d = A1 M j d - A1 (M + 1) (j - 1) d := by
      rw [hB1_rec]
      by_cases hj1 : j = 1
      · subst hj1
        rw [Nat.sub_self, B1_zero (by omega), zero_add, B0_zero (by omega), A1_zero_right (by omega), sub_zero]
        rcases d with _ | _ | d
        · simp [A1, show M ≠ 0 by omega]
        · simp [A1, show M ≠ 0 by omega, qbinom_zero_right, qbinom_self]
        · simp [A1, show M ≠ 0 by omega, qbinom_eq_zero_of_lt (by omega : 1 < d + 2)]
      · have hj2 : 1 ≤ j - 1 := by omega
        have ih_prev2 := (ih M (j - 1) d (by omega) hj2 (by omega)).2
        have ih_prev1 := (ih M (j - 1) (d - 1) (by omega) hj2 (by omega)).1
        rw [ih_prev2, ih_prev1]
        have hj_eq : j = (j - 1) + 1 := by omega
        have hA1_M : A1 M j d = A1 M (j - 1) d +
            if d = 0 then 0 else X ^ (M + (j - 1)) * A0 M (j - 1) (d - 1) := by
          conv_lhs => rw [hj_eq]
          exact A1_succ_right (by omega)
        have hA1_M1_prev : A1 (M + 1) (j - 1) d = A1 (M + 1) (j - 2) d +
            if d = 0 then 0 else X ^ (M + 1 + (j - 2)) * A0 (M + 1) (j - 2) (d - 1) := by
          conv_lhs => rw [show j - 1 = (j - 2) + 1 by omega]
          exact A1_succ_right (by omega)
        rw [hA1_M, hA1_M1_prev]
        rcases d with _ | d
        · simp [show j - 1 - 1 = j - 2 by omega]
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [show M + j - 1 = M + (j - 1) by omega,
            show M + 1 + (j - 2) = M + (j - 1) by omega,
            show j - 1 - 1 = j - 2 by omega]
          ring
    have hB0 : B0 M j d = A0 M j d - A0 (M + 1) (j - 1) d := by
      rw [hB0_rec]
      split_ifs with hMj_eq
      · subst hMj_eq
        rw [A0_diag_eq hj, sub_self]
      · have ih_prev := ih (M - 1) j d (by omega) hj (by omega)
        rw [ih_prev.1, ih_prev.2]
        have hM_eq : M = (M - 1) + 1 := by omega
        have h1 : A0 M j d = A0 (M - 1) j d + A1 (M - 1) j d := by
          conv_lhs => rw [hM_eq]
          exact A0_add_A1 (by omega)
        have h2 : A0 (M + 1) (j - 1) d = A0 M (j - 1) d + A1 M (j - 1) d :=
          A0_add_A1 (by omega)
        rw [h1, h2, show (M - 1) + 1 = M by omega]
        ring
    exact ⟨hB0, hB1⟩

private lemma C_nonneg {N j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ N) (k : ℕ) :
    0 ≤ (qbinom N j - X ^ (N - 2 * j + 1) * qbinom N (j - 1)).coeff k := by
  let M := N - j
  have hMj : j ≤ M := by omega
  have hNMj : N = M + j := by omega
  have hsub : M + j - 2 * j + 1 = M - j + 1 := by omega
  rw [hNMj, hsub]
  have hsum : (∑ d ∈ Finset.range (j + 1), (B0 M j d + B1 M j d)) =
      qbinom (M + j) j - qbinom (M + j) (j - 1) := by
    have hterm : ∀ d ∈ Finset.range (j + 1),
        B0 M j d + B1 M j d = A0 (M + 1) j d - A0 (M + 2) (j - 1) d := by
      intro d _
      have heq := B0_B1_eq_A_diff (M + j) M j d le_rfl hj hMj
      rw [heq.1, heq.2, ← add_sub_add_comm, ← A0_add_A1 (by omega : 1 ≤ M),
        ← A0_add_A1 (by omega : 1 ≤ M + 1)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hS1 : (∑ d ∈ Finset.range (j + 1), A0 (M + 1) j d) = qbinom (M + j) j := by
      have ha : ∀ d ∈ Finset.range (j + 1), A0 (M + 1) j d = X ^ (d * d) * qbinom M d * qbinom j d := by
        intro d _
        simp [A0]
      rw [Finset.sum_congr rfl ha, ← q_chu_vandermonde]
    have hS2 : (∑ d ∈ Finset.range (j + 1), A0 (M + 2) (j - 1) d) = qbinom (M + j) (j - 1) := by
      have ha : ∀ d ∈ Finset.range (j + 1),
          A0 (M + 2) (j - 1) d = X ^ (d * d) * qbinom (M + 1) d * qbinom (j - 1) d := by
        intro d _
        simp [A0]
      rw [Finset.sum_congr rfl ha, show j + 1 = (j - 1 + 1) + 1 by omega, Finset.sum_range_succ,
        qbinom_eq_zero_of_lt (by omega : j - 1 < j - 1 + 1), mul_zero, add_zero,
        ← q_chu_vandermonde (M + 1) (j - 1), show M + 1 + (j - 1) = M + j by omega]
    rw [hS1, hS2]
  rw [qbinom_diff_eq_shift hj hMj] at hsum
  have hnonneg := coeff_nonneg_sum (Finset.range (j + 1)) (fun d => B0 M j d + B1 M j d)
    (fun d _ m => coeff_nonneg_add (fun t => (B0_B1_nonneg (M + j) M j d t le_rfl).1)
      (fun t => (B0_B1_nonneg (M + j) M j d t le_rfl).2) m) (k + j)
  rw [hsum, Polynomial.coeff_X_pow_mul] at hnonneg
  exact hnonneg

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

/-! ### Module 3: `bPoly` positivity (Lemma 7.2 and Theorem 7.3) -/

private noncomputable def D_q (N j : ℕ) : Polynomial ℤ :=
  (qbinom N j - if j = 0 then 0 else qbinom N (j - 1)).comp (X + 1)

private noncomputable def bPoly (N r : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (r + 1),
    (-1 : Polynomial ℤ) ^ (r - j) * X ^ ctri (r - j + 1) * D_q N j * qbinom (N - r - j) (r - j)

private lemma pow_X_add_one_sub_nonneg {M : ℕ} {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 M) (k : ℕ) :
    0 ≤ ((X + 1 : Polynomial ℤ) ^ M - (1 + ∑ e ∈ E, X ^ e)).coeff k := by
  have hbin : ((X + 1 : Polynomial ℤ) ^ M).coeff k = if k ≤ M then (Nat.choose M k : ℤ) else 0 := by
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (M + 1),
        (X ^ i * 1 ^ (M - i) * ↑(M.choose i)).coeff k =
          if i = k then (M.choose i : ℤ) else 0 := by
      intro i _
      rw [one_pow, mul_one, mul_comm, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
      by_cases hik : i = k
      · simp [hik]
      · simp [hik, Ne.symm hik]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  have hEcoeff : (1 + ∑ e ∈ E, X ^ e : Polynomial ℤ).coeff k =
      if k = 0 then 1 else if k ∈ E then 1 else 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow]
    have hsum : (∑ e ∈ E, if k = e then (1 : ℤ) else 0) = if k ∈ E then 1 else 0 := by
      simp
    rw [hsum]
    by_cases hk0 : k = 0
    · have h0nE : 0 ∉ E := fun h => by have := (Finset.mem_Icc.mp (hE h)).1; omega
      simp [hk0, h0nE]
    · simp [hk0]
  rw [Polynomial.coeff_sub, hbin, hEcoeff]
  by_cases hk0 : k = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte]
    by_cases hkM : k ≤ M <;> by_cases hkE : k ∈ E <;> simp [hkM, hkE]
    · have hkpos : 1 ≤ Nat.choose M k := Nat.choose_pos hkM
      omega
    · exact absurd (Finset.mem_Icc.mp (hE hkE)).2 hkM

private lemma T_pos {N j L : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ N) (hL : L ≤ N - 2 * j + 1)
    (E : Finset ℕ) (hE : E ⊆ Finset.Icc 1 L) :
    ∀ k, 0 ≤ ((qbinom N j).comp (X + 1) -
      (qbinom N (j - 1)).comp (X + 1) * (1 + ∑ e ∈ E, X ^ e)).coeff k := by
  let M := N - 2 * j + 1
  have hsplit : (qbinom N j).comp (X + 1) - (qbinom N (j - 1)).comp (X + 1) * (1 + ∑ e ∈ E, X ^ e) =
      (qbinom N j - X ^ M * qbinom N (j - 1)).comp (X + 1) +
        (qbinom N (j - 1)).comp (X + 1) * ((X + 1) ^ M - (1 + ∑ e ∈ E, X ^ e)) := by
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_pow_comp]
    ring
  have hEM : E ⊆ Finset.Icc 1 M := fun e he => by
    have := Finset.mem_Icc.mp (hE he)
    exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  rw [hsplit]
  exact coeff_nonneg_add
    (coeff_nonneg_comp_X_add_one (C_nonneg hj h2j))
    (coeff_nonneg_mul (coeff_nonneg_comp_X_add_one (qbinom_nonneg N (j - 1)))
      (pow_X_add_one_sub_nonneg hEM))

private lemma B_j_pos {N r j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) (h2r : 2 * r ≤ N) :
    let s := N - 2 * r
    let m := r - j + 1
    ∀ k, 0 ≤ (D_q N j * qbinom (s + m - 1) (m - 1) -
      X ^ m * D_q N (j - 1) * qbinom (s + m) m).coeff k := by
  intro s m
  let prevTerm : Polynomial ℤ :=
    X ^ m * qbinom (s + m) m * if j = 1 then 0 else (qbinom N (j - 2)).comp (X + 1)
  let Ej : Polynomial ℤ :=
    (qbinom N j).comp (X + 1) * qbinom (s + m - 1) (m - 1) -
      (qbinom (s + m - 1) (m - 1) + X ^ m * qbinom (s + m) m) * (qbinom N (j - 1)).comp (X + 1)
  have hsplit : D_q N j * qbinom (s + m - 1) (m - 1) - X ^ m * D_q N (j - 1) * qbinom (s + m) m =
      prevTerm + Ej := by
    dsimp only [prevTerm, Ej, D_q]
    have hj0 : j ≠ 0 := by omega
    by_cases hj1 : j = 1
    · simp [hj1]; ring
    · have hj1' : j - 1 ≠ 0 := by omega
      simp [hj0, hj1, hj1', show j - 1 - 1 = j - 2 by omega]
      ring
  rw [hsplit]
  refine coeff_nonneg_add ?_ ?_
  · apply coeff_nonneg_mul (coeff_nonneg_X_pow_mul m (qbinom_nonneg (s + m) m))
    split_ifs
    · intro k; simp
    · exact coeff_nonneg_comp_X_add_one (qbinom_nonneg N (j - 2))
  · let Base := (Finset.range (s + m - 1)).powersetCard (m - 1)
    let Top := (Finset.range (s + m)).powersetCard m
    let Eset (S : Finset ℕ) : Finset ℕ :=
      ((Finset.range (s + m)).filter fun e => ∀ x ∈ S, x < e).image (· + 1)
    have hEsub : ∀ S ∈ Base, Eset S ⊆ Finset.Icc 1 (s + m) := by
      intro S _ e he
      rw [Finset.mem_image] at he
      obtain ⟨e0, he0, rfl⟩ := he
      have hr := Finset.mem_range.mp (Finset.mem_filter.mp he0).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hXtop : X ^ m * qbinom (s + m) m =
        ∑ S ∈ Base, X ^ ((∑ i ∈ S, i) - ctri (m - 1)) * ∑ e ∈ Eset S, X ^ e := by
      rw [qbinom_subset_sum (s + m) m, Finset.mul_sum]
      symm
      calc
        ∑ S ∈ Base, X ^ ((∑ i ∈ S, i) - ctri (m - 1)) * ∑ e ∈ Eset S, X ^ e
          = ∑ S ∈ Base, ∑ e ∈ (Finset.range (s + m)).filter (fun e => ∀ x ∈ S, x < e),
              X ^ (m + (∑ i ∈ insert e S, i) - ctri m) := by
                refine Finset.sum_congr rfl fun S hS => ?_
                have hScard : S.card = m - 1 := (Finset.mem_powersetCard.mp hS).2
                have hge : ctri (m - 1) ≤ ∑ i ∈ S, i := hScard ▸ ctri_le_sum
                rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
                refine Finset.sum_congr rfl fun e he => ?_
                have hex : ∀ x ∈ S, x < e := (Finset.mem_filter.mp he).2
                have heS : e ∉ S := fun h => lt_irrefl e (hex e h)
                have hm_eq : m = (m - 1) + 1 := by omega
                have hcm : ctri m = ctri (m - 1) + (m - 1) := by
                  conv_lhs => rw [hm_eq]
                  exact ctri_succ (m - 1)
                have hsum_ins : ∑ i ∈ insert e S, i = e + ∑ i ∈ S, i := Finset.sum_insert heS
                rw [← pow_add, hsum_ins, hcm]
                congr 1
                omega
        _ = ∑ p ∈ Base.sigma (fun S => (Finset.range (s + m)).filter fun e => ∀ x ∈ S, x < e),
              X ^ (m + (∑ i ∈ insert p.2 p.1, i) - ctri m) := by
                rw [Finset.sum_sigma']
        _ = ∑ T ∈ Top, X ^ (m + (∑ i ∈ T, i) - ctri m) := by
              refine Finset.sum_bij (fun p _ => insert p.2 p.1) ?_ ?_ ?_ (fun p _ => rfl)
              · rintro ⟨S, e⟩ hp
                dsimp only [Base] at hp
                simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
                  Finset.mem_range] at hp ⊢
                rcases hp with ⟨⟨hSsub, hScard⟩, ⟨he_lt, hmax⟩⟩
                have heS : e ∉ S := fun h => lt_irrefl e (hmax e h)
                dsimp only [Top]
                rw [Finset.mem_powersetCard]
                refine ⟨fun x hx => ?_, ?_⟩
                · rcases Finset.mem_insert.mp hx with rfl | hxS
                  · exact Finset.mem_range.mpr he_lt
                  · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hSsub hxS); omega)
                · rw [Finset.card_insert_of_notMem heS, hScard]; omega
              · rintro ⟨S₁, e₁⟩ h1 ⟨S₂, e₂⟩ h2 heq
                dsimp only [Base] at h1 h2
                simp only [Finset.mem_sigma, Finset.mem_filter] at h1 h2
                have hne1 : (insert e₁ S₁).Nonempty := Finset.insert_nonempty _ _
                have hne2 : (insert e₂ S₂).Nonempty := Finset.insert_nonempty _ _
                have hmax1 : (insert e₁ S₁).max' hne1 = e₁ := by
                  apply le_antisymm
                  · rw [Finset.max'_le_iff]
                    rintro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hxS
                    · exact le_rfl
                    · exact (h1.2.2 x hxS).le
                  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
                have hmax2 : (insert e₂ S₂).max' hne2 = e₂ := by
                  apply le_antisymm
                  · rw [Finset.max'_le_iff]
                    rintro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hxS
                    · exact le_rfl
                    · exact (h2.2.2 x hxS).le
                  · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
                have he_eq : e₁ = e₂ := by
                  calc e₁ = (insert e₁ S₁).max' hne1 := hmax1.symm
                    _ = (insert e₂ S₂).max' (heq ▸ hne1) := by simp [heq]
                    _ = e₂ := hmax2
                subst he_eq
                have hS_eq : S₁ = S₂ := by
                  have h1' : e₁ ∉ S₁ := fun h => lt_irrefl e₁ (h1.2.2 e₁ h)
                  have h2' : e₁ ∉ S₂ := fun h => lt_irrefl e₁ (h2.2.2 e₁ h)
                  have := congrArg (fun u : Finset ℕ => u.erase e₁) heq
                  simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
                exact Sigma.ext hS_eq (heq_of_eq rfl)
              · intro T hT
                dsimp only [Top] at hT
                have hTpc := Finset.mem_powersetCard.mp hT
                have hne : T.Nonempty := Finset.card_pos.mp (by omega)
                let e := T.max' hne
                have he_mem : e ∈ T := Finset.max'_mem T hne
                have he_lt : e < s + m := Finset.mem_range.mp (hTpc.1 he_mem)
                refine ⟨⟨T.erase e, e⟩, ?_, Finset.insert_erase he_mem⟩
                dsimp only [Base]
                simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
                  Finset.mem_range]
                refine ⟨⟨fun x hx => ?_, ?_⟩, he_lt, ?_⟩
                · have hxe : x < e := Finset.lt_max'_of_mem_erase_max' T hne hx
                  exact Finset.mem_range.mpr (lt_of_lt_of_le hxe (Nat.le_pred_of_lt he_lt))
                · rw [Finset.card_erase_of_mem he_mem, hTpc.2]
                · intro x hx
                  exact Finset.lt_max'_of_mem_erase_max' T hne hx
        _ = ∑ T ∈ Top, X ^ m * X ^ ((∑ i ∈ T, i) - ctri m) := by
              refine Finset.sum_congr rfl fun T hT => ?_
              have hge : ctri m ≤ ∑ i ∈ T, i := (Finset.mem_powersetCard.mp hT).2 ▸ ctri_le_sum
              rw [← pow_add]
              congr 1
              omega
    have hEj_eq : Ej = ∑ S ∈ Base, X ^ ((∑ i ∈ S, i) - ctri (m - 1)) *
        ((qbinom N j).comp (X + 1) - (qbinom N (j - 1)).comp (X + 1) * (1 + ∑ e ∈ Eset S, X ^ e)) := by
      dsimp only [Ej]
      rw [qbinom_subset_sum (s + m - 1) (m - 1)]
      change (qbinom N j).comp (X + 1) * ∑ S ∈ Base, X ^ ((∑ i ∈ S, i) - ctri (m - 1)) -
          ((∑ S ∈ Base, X ^ ((∑ i ∈ S, i) - ctri (m - 1))) + X ^ m * qbinom (s + m) m) *
            (qbinom N (j - 1)).comp (X + 1) = _
      rw [hXtop, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      ring
    rw [hEj_eq]
    refine coeff_nonneg_sum Base _ fun S hS => coeff_nonneg_X_pow_mul _ ?_
    exact T_pos hj (by omega : 2 * j ≤ N) (by omega : s + m ≤ N - 2 * j + 1) (Eset S) (hEsub S hS)

private lemma bPoly_nonneg {N r : ℕ} (hr : 2 * r ≤ N) (k : ℕ) :
    0 ≤ (bPoly N r).coeff k := by
  let term : ℕ → Polynomial ℤ := fun j =>
    (-1 : Polynomial ℤ) ^ (r - j) * X ^ ctri (r - j + 1) * D_q N j * qbinom (N - r - j) (r - j)
  have hpair : ∀ j, 1 ≤ j → j ≤ r →
      (term j + term (j - 1)) * (-1 : Polynomial ℤ) ^ (r - j) =
        X ^ ctri (r - j + 1) * (D_q N j * qbinom (N - 2 * r + (r - j + 1) - 1) ((r - j + 1) - 1) -
          X ^ (r - j + 1) * D_q N (j - 1) * qbinom (N - 2 * r + (r - j + 1)) (r - j + 1)) := by
    intro j hj hjr
    dsimp only [term]
    have hctri : ctri (r - (j - 1) + 1) = ctri (r - j + 1) + (r - j + 1) := by
      rw [show r - (j - 1) + 1 = (r - j + 1) + 1 by omega, ctri_succ]
    have hq1 : qbinom (N - r - j) (r - j) =
        qbinom (N - 2 * r + (r - j + 1) - 1) (r - j + 1 - 1) :=
      congrArg₂ qbinom (by omega) (by omega)
    have hq2 : qbinom (N - r - (j - 1)) (r - (j - 1)) =
        qbinom (N - 2 * r + (r - j + 1)) (r - j + 1) :=
      congrArg₂ qbinom (by omega) (by omega)
    have hpow_m1 : (-1 : Polynomial ℤ) ^ (r - (j - 1)) = -(-1 : Polynomial ℤ) ^ (r - j) := by
      rw [show r - (j - 1) = (r - j) + 1 by omega, pow_succ]
      ring
    have hsq : ((-1 : Polynomial ℤ) ^ (r - j)) * ((-1 : Polynomial ℤ) ^ (r - j)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hctri, hq1, hq2, hpow_m1, pow_add]
    calc
      ((-1 : Polynomial ℤ) ^ (r - j) * X ^ ctri (r - j + 1) * D_q N j *
            qbinom (N - 2 * r + (r - j + 1) - 1) (r - j + 1 - 1) +
          -(-1 : Polynomial ℤ) ^ (r - j) * (X ^ ctri (r - j + 1) * X ^ (r - j + 1)) *
            D_q N (j - 1) * qbinom (N - 2 * r + (r - j + 1)) (r - j + 1)) *
          (-1 : Polynomial ℤ) ^ (r - j)
        = ((-1 : Polynomial ℤ) ^ (r - j) * (-1 : Polynomial ℤ) ^ (r - j)) * X ^ ctri (r - j + 1) *
            (D_q N j * qbinom (N - 2 * r + (r - j + 1) - 1) (r - j + 1 - 1) -
              X ^ (r - j + 1) * D_q N (j - 1) * qbinom (N - 2 * r + (r - j + 1)) (r - j + 1)) := by ring
      _ = _ := by rw [hsq, one_mul]
  have hpair_pos : ∀ j, 1 ≤ j → j ≤ r → Even (r - j) →
      ∀ m, 0 ≤ (term j + term (j - 1)).coeff m := by
    intro j hj hjr hev
    have hp1 : (-1 : Polynomial ℤ) ^ (r - j) = 1 := by
      rcases hev with ⟨t, ht⟩
      rw [ht, ← two_mul, pow_mul]
      norm_num
    have hrel := hpair j hj hjr
    rw [hp1, mul_one] at hrel
    rw [hrel]
    exact coeff_nonneg_X_pow_mul _ (B_j_pos hj hjr hr)
  have hsum_gen : ∀ t ≤ r + 1, Even (r + 1 - t) →
      ∀ m, 0 ≤ (∑ j ∈ Finset.range t, term j).coeff m := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht hev
      rcases t with _ | _ | t
      · intro m; simp
      · have hev0 : Even r := by simpa using hev
        have h0 : term 0 = (-1 : Polynomial ℤ) ^ r * X ^ ctri (r + 1) * D_q N 0 * qbinom (N - r) r := by
          simp [term]
        have hp1 : (-1 : Polynomial ℤ) ^ r = 1 := by
          rcases hev0 with ⟨q, hq⟩
          rw [hq, ← two_mul, pow_mul]
          norm_num
        have hD0 : D_q N 0 = 1 := by simp [D_q, qbinom_zero_right]
        rw [Finset.sum_range_one, h0, hp1, hD0, one_mul, mul_one]
        exact coeff_nonneg_X_pow_mul _ (qbinom_nonneg (N - r) r)
      · rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hprev := ih t (by omega) (by omega) (by
          rcases hev with ⟨q, hq⟩
          exact ⟨q + 1, by omega⟩)
        have hev_j : Even (r - (t + 1)) := by
          rcases hev with ⟨q, hq⟩
          exact ⟨q, by omega⟩
        have hcur := hpair_pos (t + 1) (by omega) (by omega) hev_j
        rw [add_assoc, add_comm (term t) (term (t + 1))]
        exact coeff_nonneg_add hprev hcur
  exact hsum_gen (r + 1) le_rfl (by simp) k

/-! ### Module 4: Matrix inversion identity -/

private lemma q_alt_sum_zero {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), (-1 : Polynomial ℤ) ^ i * X ^ ctri i * qbinom k i) = 0 := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hsplit : ∀ i ∈ Finset.range (k + 1),
      (-1 : Polynomial ℤ) ^ i * X ^ ctri i * qbinom k i =
        (if i = 0 then 0 else (-1 : Polynomial ℤ) ^ i * X ^ ctri i * qbinom (k - 1) (i - 1)) +
        (-1 : Polynomial ℤ) ^ i * X ^ (ctri i + i) * qbinom (k - 1) i := by
    intro i _
    rcases i with _ | i
    · simp [qbinom_zero_right, ctri_zero]
    · conv_lhs => rw [hk_eq, qbinom_pascal_left (k - 1) i]
      rw [Nat.add_sub_cancel]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      calc
        (-1 : Polynomial ℤ) ^ (i + 1) * X ^ ctri (i + 1) *
            (X ^ (i + 1) * qbinom (k - 1) (i + 1) + qbinom (k - 1) i)
          = (-1 : Polynomial ℤ) ^ (i + 1) * X ^ ctri (i + 1) * qbinom (k - 1) i +
            (-1 : Polynomial ℤ) ^ (i + 1) * (X ^ ctri (i + 1) * X ^ (i + 1)) * qbinom (k - 1) (i + 1) := by ring
        _ = _ := by rw [← pow_add]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hA : (∑ i ∈ Finset.range (k + 1),
      if i = 0 then 0 else (-1 : Polynomial ℤ) ^ i * X ^ ctri i * qbinom (k - 1) (i - 1)) =
      ∑ i ∈ Finset.range k, (-1 : Polynomial ℤ) ^ (i + 1) * X ^ ctri (i + 1) * qbinom (k - 1) i := by
    rw [Finset.sum_range_succ']
    simp
  have hB : (∑ i ∈ Finset.range (k + 1), (-1 : Polynomial ℤ) ^ i * X ^ (ctri i + i) * qbinom (k - 1) i) =
      ∑ i ∈ Finset.range k, (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (k - 1) i := by
    rw [Finset.sum_range_succ, qbinom_eq_zero_of_lt (by omega : k - 1 < k), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ctri_succ]
  rw [hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pow_succ]
  ring

private noncomputable def U_poly (n k m : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (k + 1), (-1 : Polynomial ℤ) ^ i * X ^ ctri i * qbinom k i * qbinom (n - i) m

private lemma U_eq_zero : ∀ {m n k : ℕ}, k ≤ n → m < k → U_poly n k m = 0
  | 0, n, k, hkn, hk => by
    unfold U_poly
    simp only [qbinom_zero_right, mul_one]
    exact q_alt_sum_zero (by omega)
  | m + 1, n, k, hkn, hk => by
    have hk1 : 1 ≤ k := by omega
    have hn1 : 1 ≤ n := by omega
    have ih := U_eq_zero (m := m) (n := n - 1) (k := k - 1) (by omega) (by omega)
    suffices hrel : U_poly n k (m + 1) = X ^ (n - (m + 1)) * U_poly (n - 1) (k - 1) m by
      rw [hrel, ih, mul_zero]
    unfold U_poly
    have hsplit : ∀ i ∈ Finset.range (k + 1),
        (-1 : Polynomial ℤ) ^ i * X ^ ctri i * qbinom k i * qbinom (n - i) (m + 1) =
          (if i = 0 then 0 else (-1 : Polynomial ℤ) ^ i * X ^ ctri i * qbinom (k - 1) (i - 1) * qbinom (n - i) (m + 1)) +
          (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (k - 1) i * qbinom (n - i) (m + 1) := by
      intro i _
      rcases i with _ | i
      · simp [qbinom_zero_right, ctri_zero, ctri_one]
      · conv_lhs => rw [show k = (k - 1) + 1 by omega, qbinom_pascal_left (k - 1) i]
        rw [Nat.add_sub_cancel, ctri_succ (i + 1)]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        calc
          (-1 : Polynomial ℤ) ^ (i + 1) * X ^ ctri (i + 1) *
              (X ^ (i + 1) * qbinom (k - 1) (i + 1) + qbinom (k - 1) i) * qbinom (n - (i + 1)) (m + 1)
            = (-1 : Polynomial ℤ) ^ (i + 1) * X ^ ctri (i + 1) * qbinom (k - 1) i *
                qbinom (n - (i + 1)) (m + 1) +
              (-1 : Polynomial ℤ) ^ (i + 1) * (X ^ ctri (i + 1) * X ^ (i + 1)) *
                qbinom (k - 1) (i + 1) * qbinom (n - (i + 1)) (m + 1) := by ring
          _ = _ := by rw [← pow_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hA : (∑ i ∈ Finset.range (k + 1),
        if i = 0 then 0 else (-1 : Polynomial ℤ) ^ i * X ^ ctri i * qbinom (k - 1) (i - 1) *
          qbinom (n - i) (m + 1)) =
        ∑ i ∈ Finset.range k,
          (-1 : Polynomial ℤ) ^ (i + 1) * X ^ ctri (i + 1) * qbinom (k - 1) i *
            qbinom (n - 1 - i) (m + 1) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show n - (i + 1) = n - 1 - i by omega]
    have hB : (∑ i ∈ Finset.range (k + 1),
        (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (k - 1) i * qbinom (n - i) (m + 1)) =
        ∑ i ∈ Finset.range k,
          (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (k - 1) i * qbinom (n - i) (m + 1) := by
      rw [Finset.sum_range_succ, qbinom_eq_zero_of_lt (by omega : k - 1 < k)]
      simp
    rw [hA, hB, ← Finset.sum_add_distrib, show (k - 1) + 1 = k by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    by_cases hnim : m + 1 ≤ n - i
    · have hrec : qbinom (n - i) (m + 1) - qbinom (n - 1 - i) (m + 1) =
          X ^ (n - 1 - i - m) * qbinom (n - 1 - i) m := by
        conv_lhs => rw [show n - i = (n - 1 - i) + 1 by omega, qbinom_succ_succ (n - 1 - i) m]
        ring
      have hexp : ctri (i + 1) + (n - 1 - i - m) = (n - (m + 1)) + ctri i := by
        rw [ctri_succ]
        omega
      calc
        (-1 : Polynomial ℤ) ^ (i + 1) * X ^ ctri (i + 1) * qbinom (k - 1) i * qbinom (n - 1 - i) (m + 1) +
            (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (k - 1) i * qbinom (n - i) (m + 1)
          = (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (k - 1) i *
              (qbinom (n - i) (m + 1) - qbinom (n - 1 - i) (m + 1)) := by rw [pow_succ]; ring
        _ = (-1 : Polynomial ℤ) ^ i * (X ^ ctri (i + 1) * X ^ (n - 1 - i - m)) *
              qbinom (k - 1) i * qbinom (n - 1 - i) m := by rw [hrec]; ring
        _ = (-1 : Polynomial ℤ) ^ i * X ^ ((n - (m + 1)) + ctri i) *
              qbinom (k - 1) i * qbinom (n - 1 - i) m := by rw [← pow_add, hexp]
        _ = _ := by rw [pow_add]; ring
    · rw [qbinom_eq_zero_of_lt (by omega : n - i < m + 1),
        qbinom_eq_zero_of_lt (by omega : n - 1 - i < m + 1),
        qbinom_eq_zero_of_lt (by omega : n - 1 - i < m)]
      simp

private noncomputable def S1_poly (n k : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (k + 1), (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom k i * qbinom (n - i) k

private lemma S1_eq_one : ∀ (n k : ℕ), k ≤ n → S1_poly n k = 1
  | n, 0, _ => by simp [S1_poly, qbinom_zero_right, ctri_one]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    by_cases hkn : n = k
    · subst hkn
      unfold S1_poly
      rw [Finset.sum_range_succ']
      have hzero : (∑ i ∈ Finset.range (n + 1),
          (-1 : Polynomial ℤ) ^ (i + 1) * X ^ ctri (i + 1 + 1) * qbinom (n + 1) (i + 1) *
            qbinom (n + 1 - (i + 1)) (n + 1)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [qbinom_eq_zero_of_lt (by omega : n + 1 - (i + 1) < n + 1)]
        simp
      rw [hzero, zero_add]
      simp [qbinom_zero_right, qbinom_self, ctri_one]
    · have ih := S1_eq_one n (k + 1) (by omega)
      suffices hdiff : S1_poly (n + 1) (k + 1) - S1_poly n (k + 1) =
          X ^ (n - k) * U_poly n (k + 1) k by
        rw [U_eq_zero (by omega : k + 1 ≤ n) (by omega : k < k + 1), mul_zero, sub_eq_zero] at hdiff
        exact hdiff.trans ih
      unfold S1_poly U_poly
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hni : n + 1 - i = (n - i) + 1 := by omega
      by_cases hnik : k + 1 ≤ n - i
      · have hrec : qbinom (n + 1 - i) (k + 1) - qbinom (n - i) (k + 1) =
            X ^ (n - i - k) * qbinom (n - i) k := by
          rw [hni, qbinom_succ_succ (n - i) k]
          ring
        have hexp : ctri (i + 1) + (n - i - k) = (n - k) + ctri i := by
          rw [ctri_succ]
          omega
        calc
          (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (k + 1) i * qbinom (n + 1 - i) (k + 1) -
              (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (k + 1) i * qbinom (n - i) (k + 1)
            = (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (k + 1) i *
                (qbinom (n + 1 - i) (k + 1) - qbinom (n - i) (k + 1)) := by ring
          _ = (-1 : Polynomial ℤ) ^ i * (X ^ ctri (i + 1) * X ^ (n - i - k)) *
                qbinom (k + 1) i * qbinom (n - i) k := by rw [hrec]; ring
          _ = (-1 : Polynomial ℤ) ^ i * X ^ ((n - k) + ctri i) * qbinom (k + 1) i * qbinom (n - i) k := by
                rw [← pow_add, hexp]
          _ = _ := by rw [pow_add]; ring
      · have h_eq_or_lt : n - i = k ∨ n - i < k := by omega
        rcases h_eq_or_lt with h1 | h1
        · have hq1 : qbinom (n + 1 - i) (k + 1) = 1 := by rw [hni, h1, qbinom_self]
          have hq2 : qbinom (n - i) (k + 1) = 0 := qbinom_eq_zero_of_lt (by omega)
          have hq3 : qbinom (n - i) k = 1 := by rw [h1, qbinom_self]
          have hexp : ctri (i + 1) = (n - k) + ctri i := by rw [ctri_succ]; omega
          rw [hq1, hq2, hq3, mul_one, mul_zero, sub_zero, hexp, pow_add]
          ring
        · rw [qbinom_eq_zero_of_lt (by omega : n + 1 - i < k + 1),
            qbinom_eq_zero_of_lt (by omega : n - i < k + 1),
            qbinom_eq_zero_of_lt h1]
          simp

private lemma bPoly_inversion {N r : ℕ} (hr : 2 * r ≤ N) :
    (∑ m ∈ Finset.range (r + 1), qbinom (N - 2 * m) (r - m) * bPoly N m) =
      (qbinom N r).comp (X + 1) := by
  have hreidx :
      (∑ m ∈ Finset.range (r + 1), qbinom (N - 2 * m) (r - m) * bPoly N m) =
      ∑ m ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
        if j ≤ m then
          D_q N j * ((-1 : Polynomial ℤ) ^ (m - j) * X ^ ctri (m - j + 1) *
            qbinom (N - m - j) (m - j) * qbinom (N - 2 * m) (r - m))
        else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    unfold bPoly
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : Finset.filter (fun j => j ≤ m) (Finset.range (r + 1)) = Finset.range (m + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hreidx, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (r + 1),
      (∑ m ∈ Finset.range (r + 1),
        if j ≤ m then
          D_q N j * ((-1 : Polynomial ℤ) ^ (m - j) * X ^ ctri (m - j + 1) *
            qbinom (N - m - j) (m - j) * qbinom (N - 2 * m) (r - m))
        else 0) = D_q N j := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsplit : (∑ m ∈ Finset.range (r + 1),
        if j ≤ m then
          D_q N j * ((-1 : Polynomial ℤ) ^ (m - j) * X ^ ctri (m - j + 1) *
            qbinom (N - m - j) (m - j) * qbinom (N - 2 * m) (r - m))
        else 0) =
        D_q N j * ∑ i ∈ Finset.range ((r - j) + 1),
          (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (r - j) i * qbinom (N - 2 * j - i) (r - j) := by
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (r + 1)).filter (fun m => j ≤ m) =
          (Finset.range (r - j + 1)).image (· + j) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hmr, hjm⟩; exact ⟨m - j, by omega, by omega⟩
        · rintro ⟨i, hir, rfl⟩; omega
      rw [hfilt, Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i ≤ r - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have htr : qbinom (N - 2 * j - i) i * qbinom (N - 2 * j - 2 * i) (r - j - i) =
          qbinom (N - 2 * j - i) (r - j) * qbinom (r - j) i := by
        have htr0 := qbinom_mul_trinomial (n := N - 2 * j - i) (a := i) (b := r - j - i) (by omega)
        simpa [show N - 2 * j - i - i = N - 2 * j - 2 * i by omega,
          show i + (r - j - i) = r - j by omega] using htr0
      have hs1 : i + j - j = i := by omega
      have hs2 : N - (i + j) - j = N - 2 * j - i := by omega
      have hs3 : N - 2 * (i + j) = N - 2 * j - 2 * i := by omega
      have hs4 : r - (i + j) = r - j - i := by omega
      rw [hs1, hs2, hs3, hs4]
      congr 1
      calc
        (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (r - j) i * qbinom (N - 2 * j - i) (r - j)
          = (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) *
              (qbinom (N - 2 * j - i) (r - j) * qbinom (r - j) i) := by ring
        _ = (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) *
              (qbinom (N - 2 * j - i) i * qbinom (N - 2 * j - 2 * i) (r - j - i)) := by rw [← htr]
        _ = (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (N - 2 * j - i) i *
              qbinom (N - 2 * j - 2 * i) (r - j - i) := by ring
    rw [hsplit]
    have hS1 : (∑ i ∈ Finset.range ((r - j) + 1),
        (-1 : Polynomial ℤ) ^ i * X ^ ctri (i + 1) * qbinom (r - j) i * qbinom (N - 2 * j - i) (r - j)) = 1 :=
      S1_eq_one (N - 2 * j) (r - j) (by omega)
    rw [hS1, mul_one]
  rw [Finset.sum_congr rfl hinner]
  have htel : ∀ t : ℕ, (∑ j ∈ Finset.range (t + 1), D_q N j) = (qbinom N t).comp (X + 1) := by
    intro t
    induction t with
    | zero => simp [D_q, qbinom_zero_right]
    | succ t iht =>
      rw [Finset.sum_range_succ, iht, D_q]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.sub_comp]
      ring
  exact htel r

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

private def twoCol (d k : ℕ) (hd : 2 ≤ d) (i : Fin (d + 1)) : Fin (d + 1) :=
  if i.val < k then ⟨2, by omega⟩
  else if i.val < d - k then ⟨1, by omega⟩
  else ⟨0, by omega⟩

private lemma twoCol_val_of_lt {d k : ℕ} (hd : 2 ≤ d) {i : Fin (d + 1)} (hi : i.val < k) :
    (twoCol d k hd i).val = 2 := by
  simp [twoCol, hi]

private lemma twoCol_val_of_mid {d k : ℕ} (hd : 2 ≤ d) {i : Fin (d + 1)}
    (hi1 : k ≤ i.val) (hi2 : i.val < d - k) : (twoCol d k hd i).val = 1 := by
  simp [twoCol, Nat.not_lt.mpr hi1, hi2]

private lemma twoCol_val_of_ge {d k : ℕ} (hd : 2 ≤ d) {i : Fin (d + 1)} (hi : d - k ≤ i.val)
    (hk : 2 * k ≤ d) : (twoCol d k hd i).val = 0 := by
  simp [twoCol, show ¬ (i.val < k) by omega, Nat.not_lt.mpr hi]

private lemma twoCol_mem_parts {d k : ℕ} (hd : 2 ≤ d) (hk : 2 * k ≤ d) :
    Antitone (twoCol d k hd) ∧ (∑ i : Fin (d + 1), (twoCol d k hd i).val) = d := by
  constructor
  · intro i j hij
    show (twoCol d k hd j).val ≤ (twoCol d k hd i).val
    have hle : i.val ≤ j.val := hij
    unfold twoCol
    split_ifs <;> simp <;> omega
  · have hsplit :
        (∑ i : Fin (d + 1), (twoCol d k hd i).val) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val < k), 2) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => k ≤ i.val ∧ i.val < d - k), 1) := by
      have hsub1 : (Finset.univ : Finset (Fin (d + 1))) =
          (Finset.univ.filter fun i : Fin (d + 1) => i.val < k) ∪
          (Finset.univ.filter fun i : Fin (d + 1) => k ≤ i.val ∧ i.val < d - k) ∪
          (Finset.univ.filter fun i : Fin (d + 1) => d - k ≤ i.val) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have hd12 : Disjoint (Finset.univ.filter fun i : Fin (d + 1) => i.val < k)
          (Finset.univ.filter fun i : Fin (d + 1) => k ≤ i.val ∧ i.val < d - k) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      have hd123 : Disjoint
          ((Finset.univ.filter fun i : Fin (d + 1) => i.val < k) ∪
            (Finset.univ.filter fun i : Fin (d + 1) => k ≤ i.val ∧ i.val < d - k))
          (Finset.univ.filter fun i : Fin (d + 1) => d - k ≤ i.val) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h1 | h1 <;> omega
      conv_lhs => rw [hsub1, Finset.sum_union hd123, Finset.sum_union hd12]
      have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val < k), (twoCol d k hd i).val) =
          ∑ _ ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val < k), 2 :=
        Finset.sum_congr rfl fun i hi => twoCol_val_of_lt hd (Finset.mem_filter.mp hi).2
      have hs2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => k ≤ i.val ∧ i.val < d - k),
            (twoCol d k hd i).val) =
          ∑ _ ∈ Finset.univ.filter (fun i : Fin (d + 1) => k ≤ i.val ∧ i.val < d - k), 1 :=
        Finset.sum_congr rfl fun i hi => by
          have h := (Finset.mem_filter.mp hi).2
          exact twoCol_val_of_mid hd h.1 h.2
      have hs3 : (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => d - k ≤ i.val),
            (twoCol d k hd i).val) = 0 :=
        Finset.sum_eq_zero fun i hi => twoCol_val_of_ge hd (Finset.mem_filter.mp hi).2 hk
      rw [hs1, hs2, hs3, add_zero]
    have hc1 : (Finset.univ.filter fun i : Fin (d + 1) => i.val < k).card = k := by
      rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
      have hm : (Finset.univ.filter fun i : Fin (d + 1) => i.val < k).map Fin.valEmbedding =
          Finset.range k := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
      rw [hm, Finset.card_range]
    have hc2 : (Finset.univ.filter fun i : Fin (d + 1) => k ≤ i.val ∧ i.val < d - k).card = d - 2 * k := by
      rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
      have hm : (Finset.univ.filter fun i : Fin (d + 1) => k ≤ i.val ∧ i.val < d - k).map
          Fin.valEmbedding = Finset.Ico k (d - k) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_Ico]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
      rw [hm, Nat.card_Ico]
      omega
    rw [hsplit, Finset.sum_const, smul_eq_mul, hc1, Finset.sum_const, smul_eq_mul, hc2]
    omega

private lemma twoCol_norm_eq {K : Type*} [Field K] {d k : ℕ} (hd : 2 ≤ d) (hk : 2 * k ≤ d)
    (u : K) :
    (∏ a : Fin (d + 1),
      ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => twoCol d k hd i = a).card,
        ∑ l ∈ Finset.range (j + 1), u ^ l) =
      qfactEval k u * qfactEval (d - 2 * k) u * qfactEval (k + 1) u := by
  have hf : ∀ a : Fin (d + 1),
      (∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => twoCol d k hd i = a).card,
        ∑ l ∈ Finset.range (j + 1), u ^ l) =
      qfactEval (Finset.univ.filter fun i : Fin (d + 1) => twoCol d k hd i = a).card u := fun _ => rfl
  simp_rw [hf]
  let a0 : Fin (d + 1) := ⟨0, by omega⟩
  let a1 : Fin (d + 1) := ⟨1, by omega⟩
  let a2 : Fin (d + 1) := ⟨2, by omega⟩
  have hne01 : a1 ≠ a0 := by intro h; have := congrArg Fin.val h; simp [a0, a1] at this
  have hne20 : a2 ≠ a0 := by intro h; have := congrArg Fin.val h; simp [a0, a2] at this
  have hne21 : a2 ≠ a1 := by intro h; have := congrArg Fin.val h; simp [a1, a2] at this
  have hrest : ∀ a ∈ ((Finset.univ.erase a0).erase a1).erase a2,
      qfactEval (Finset.univ.filter fun i : Fin (d + 1) => twoCol d k hd i = a).card u = 1 := by
    intro a ha
    have ha2 := (Finset.mem_erase.mp ha).1
    have ha1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    have ha0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1
    have hfilt : (Finset.univ.filter fun i : Fin (d + 1) => twoCol d k hd i = a) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hia
      subst hia
      unfold twoCol at ha0 ha1 ha2
      split_ifs at ha0 ha1 ha2
      · exact ha2 rfl
      · exact ha1 rfl
      · exact ha0 rfl
    rw [hfilt, Finset.card_empty, qfactEval_zero]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ a1⟩),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne21, Finset.mem_erase.mpr ⟨hne20, Finset.mem_univ a2⟩⟩),
    Finset.prod_eq_one hrest, mul_one]
  have hc0 : (Finset.univ.filter fun i : Fin (d + 1) => twoCol d k hd i = a0).card = k + 1 := by
    rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
    have hm : (Finset.univ.filter fun i : Fin (d + 1) => twoCol d k hd i = a0).map Fin.valEmbedding =
        Finset.Ico (d - k) (d + 1) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hval := congrArg Fin.val hi
        dsimp only [twoCol, a0] at hval
        simp only [apply_ite Fin.val] at hval
        split_ifs at hval
        exact ⟨by omega, i.isLt⟩
      · intro ⟨hx1, hx2⟩
        refine ⟨⟨x, hx2⟩, ?_, rfl⟩
        apply Fin.ext
        exact twoCol_val_of_ge hd hx1 hk
    rw [hm, Nat.card_Ico]
    omega
  have hc1 : (Finset.univ.filter fun i : Fin (d + 1) => twoCol d k hd i = a1).card = d - 2 * k := by
    rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
    have hm : (Finset.univ.filter fun i : Fin (d + 1) => twoCol d k hd i = a1).map Fin.valEmbedding =
        Finset.Ico k (d - k) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hval := congrArg Fin.val hi
        dsimp only [twoCol, a1] at hval
        simp only [apply_ite Fin.val] at hval
        split_ifs at hval <;> exact ⟨by omega, by omega⟩
      · intro ⟨hx1, hx2⟩
        refine ⟨⟨x, by omega⟩, ?_, rfl⟩
        apply Fin.ext
        exact twoCol_val_of_mid hd hx1 hx2
    rw [hm, Nat.card_Ico]
    omega
  have hc2 : (Finset.univ.filter fun i : Fin (d + 1) => twoCol d k hd i = a2).card = k := by
    rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
    have hm : (Finset.univ.filter fun i : Fin (d + 1) => twoCol d k hd i = a2).map Fin.valEmbedding =
        Finset.range k := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hval := congrArg Fin.val hi
        dsimp only [twoCol, a2] at hval
        simp only [apply_ite Fin.val] at hval
        split_ifs at hval <;> omega
      · intro hx
        refine ⟨⟨x, by omega⟩, ?_, rfl⟩
        apply Fin.ext
        exact twoCol_val_of_lt hd hx
    rw [hm, Finset.card_range]
  rw [hc0, hc1, hc2]
  ring

private def kOf {d : ℕ} (p : Fin (d + 1) → Fin (d + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin (d + 1) => (p i).val = 2).card

private lemma eq_twoCol_of_first_eq_two {d : ℕ} (hd : 2 ≤ d)
    {p : Fin (d + 1) → Fin (d + 1)} (hp_anti : Antitone p)
    (hp_sum : (∑ i : Fin (d + 1), (p i).val) = d) (hp0 : (p 0).val = 2) :
    2 * kOf p ≤ d ∧ p = twoCol d (kOf p) hd := by
  let S₂ := Finset.univ.filter fun i : Fin (d + 1) => (p i).val = 2
  let S₁ := Finset.univ.filter fun i : Fin (d + 1) => (p i).val = 1
  have hle2 : ∀ i : Fin (d + 1), (p i).val ≤ 2 := fun i => by
    have hle : (p i).val ≤ (p 0).val := hp_anti (Fin.zero_le i)
    omega
  have hS2_down : ∀ i j : Fin (d + 1), i ≤ j → j ∈ S₂ → i ∈ S₂ := by
    intro i j hij hj
    have hj2 : (p j).val = 2 := (Finset.mem_filter.mp hj).2
    have h1 : (p j).val ≤ (p i).val := hp_anti hij
    have h2 : (p i).val ≤ 2 := hle2 i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
  have hS2_eq : ∀ i : Fin (d + 1), i ∈ S₂ ↔ i.val < kOf p := by
    intro i
    have hk_eq : kOf p = S₂.card := rfl
    rw [hk_eq]
    constructor
    · intro hi
      have hsub : Finset.univ.filter (fun j : Fin (d + 1) => j ≤ i) ⊆ S₂ :=
        fun j hj => hS2_down j i (Finset.mem_filter.mp hj).2 hi
      have hc := Finset.card_le_card hsub
      have hfc : (Finset.univ.filter fun j : Fin (d + 1) => j ≤ i).card = i.val + 1 := by
        rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
        have hm : (Finset.univ.filter fun j : Fin (d + 1) => j ≤ i).map Fin.valEmbedding =
            Finset.range (i.val + 1) := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.valEmbedding_apply, Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact Nat.lt_succ_of_le hj
          · intro hx; exact ⟨⟨x, by omega⟩, Nat.lt_succ_iff.mp hx, rfl⟩
        rw [hm, Finset.card_range]
      omega
    · intro hi
      by_contra hni
      have hsub : S₂ ⊆ Finset.univ.filter (fun j : Fin (d + 1) => j < i) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        by_contra hji
        exact hni (hS2_down i j (le_of_not_gt hji) hj)
      have hc := Finset.card_le_card hsub
      have hfc : (Finset.univ.filter fun j : Fin (d + 1) => j < i).card = i.val := by
        rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
        have hm : (Finset.univ.filter fun j : Fin (d + 1) => j < i).map Fin.valEmbedding =
            Finset.range i.val := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.valEmbedding_apply, Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
        rw [hm, Finset.card_range]
      omega
  have hS12_down : ∀ i j : Fin (d + 1), i ≤ j → j ∈ S₂ ∪ S₁ → i ∈ S₂ ∪ S₁ := by
    intro i j hij hj
    have hjpos : 1 ≤ (p j).val := by
      rcases Finset.mem_union.mp hj with hj2 | hj1
      · have := (Finset.mem_filter.mp hj2).2; omega
      · have := (Finset.mem_filter.mp hj1).2; omega
    have h1 : (p j).val ≤ (p i).val := hp_anti hij
    have h2 : (p i).val ≤ 2 := hle2 i
    have hcases : (p i).val = 2 ∨ (p i).val = 1 := by omega
    rcases hcases with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  have hdisj12 : Disjoint S₂ S₁ := by
    rw [Finset.disjoint_left]; intro i h2 h1
    have := (Finset.mem_filter.mp h2).2
    have := (Finset.mem_filter.mp h1).2
    omega
  have hsum_val : 2 * kOf p + S₁.card = d := by
    have hpart : (Finset.univ : Finset (Fin (d + 1))) =
        S₂ ∪ S₁ ∪ (Finset.univ.filter fun i : Fin (d + 1) => (p i).val = 0) := by
      ext i
      simp only [S₂, S₁, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      have := hle2 i
      omega
    have hdisj0 : Disjoint (S₂ ∪ S₁) (Finset.univ.filter fun i : Fin (d + 1) => (p i).val = 0) := by
      rw [Finset.disjoint_left]; intro i h12 h0
      simp only [S₂, S₁, Finset.mem_union, Finset.mem_filter] at h12 h0
      rcases h12 with h2 | h1 <;> omega
    have hsum0 := hp_sum
    conv_lhs at hsum0 => rw [hpart, Finset.sum_union hdisj0, Finset.sum_union hdisj12]
    have hs2 : ∑ i ∈ S₂, (p i).val = 2 * kOf p := by
      have : ∑ i ∈ S₂, (p i).val = ∑ _ ∈ S₂, 2 :=
        Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    have hs1 : ∑ i ∈ S₁, (p i).val = S₁.card := by
      have : ∑ i ∈ S₁, (p i).val = ∑ _ ∈ S₁, 1 :=
        Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      rw [this, Finset.sum_const, smul_eq_mul, mul_one]
    have hs0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => (p i).val = 0), (p i).val = 0 :=
      Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
    rw [hs2, hs1, hs0, add_zero] at hsum0
    exact hsum0
  have h2k : 2 * kOf p ≤ d := by omega
  have hS12_card : (S₂ ∪ S₁).card = d - kOf p := by
    rw [Finset.card_union_of_disjoint hdisj12]
    have : S₂.card = kOf p := rfl
    omega
  have hS12_eq : ∀ i : Fin (d + 1), i ∈ S₂ ∪ S₁ ↔ i.val < d - kOf p := by
    intro i
    constructor
    · intro hi
      have hsub : Finset.univ.filter (fun j : Fin (d + 1) => j ≤ i) ⊆ S₂ ∪ S₁ :=
        fun j hj => hS12_down j i (Finset.mem_filter.mp hj).2 hi
      have hc := Finset.card_le_card hsub
      have hfc : (Finset.univ.filter fun j : Fin (d + 1) => j ≤ i).card = i.val + 1 := by
        rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
        have hm : (Finset.univ.filter fun j : Fin (d + 1) => j ≤ i).map Fin.valEmbedding =
            Finset.range (i.val + 1) := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.valEmbedding_apply, Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact Nat.lt_succ_of_le hj
          · intro hx; exact ⟨⟨x, by omega⟩, Nat.lt_succ_iff.mp hx, rfl⟩
        rw [hm, Finset.card_range]
      omega
    · intro hi
      by_contra hni
      have hsub : S₂ ∪ S₁ ⊆ Finset.univ.filter (fun j : Fin (d + 1) => j < i) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        by_contra hji
        exact hni (hS12_down i j (le_of_not_gt hji) hj)
      have hc := Finset.card_le_card hsub
      have hfc : (Finset.univ.filter fun j : Fin (d + 1) => j < i).card = i.val := by
        rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
        have hm : (Finset.univ.filter fun j : Fin (d + 1) => j < i).map Fin.valEmbedding =
            Finset.range i.val := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.valEmbedding_apply, Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
        rw [hm, Finset.card_range]
      omega
  refine ⟨h2k, ?_⟩
  ext i
  have hval2 : (p i).val = 2 ↔ i.val < kOf p := by
    simpa [S₂] using hS2_eq i
  have hval12 : (p i).val = 2 ∨ (p i).val = 1 ↔ i.val < d - kOf p := by
    simpa [S₂, S₁, Finset.mem_union, Finset.mem_filter] using hS12_eq i
  have hi2 := hle2 i
  by_cases h1 : i.val < kOf p
  · rw [twoCol_val_of_lt hd h1]
    exact hval2.mpr h1
  · by_cases h2 : i.val < d - kOf p
    · rw [twoCol_val_of_mid hd (Nat.not_lt.mp h1) h2]
      rcases hval12.mpr h2 with hv2 | hv1
      · exact absurd (hval2.mp hv2) h1
      · exact hv1
    · rw [twoCol_val_of_ge hd (Nat.not_lt.mp h2) h2k]
      by_contra hnz
      have h12 : (p i).val = 2 ∨ (p i).val = 1 := by omega
      exact h2 (hval12.mp h12)

private noncomputable def hlPF {K : Type*} [Field K] {d : ℕ} (y : Fin (d + 1) → K)
    (p : Fin (d + 1) → Fin (d + 1)) (u : K) : K :=
  let normalization := ∏ a : Fin (d + 1),
    ∏ j ∈ Finset.range (Finset.univ.filter fun i : Fin (d + 1) => p i = a).card,
      ∑ k ∈ Finset.range (j + 1), u ^ k
  (∑ sigma : Equiv.Perm (Fin (d + 1)),
    (∏ i, y (sigma i) ^ (p i).val) *
      ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
        (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) / normalization

private lemma two_col_hlP_eq {K : Type*} [Field K] {d k : ℕ} (hd : 2 ≤ d) (hk : 2 * k ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (u : K) (hu : qfactEval (d + 1) u ≠ 0) :
    hlPF y (twoCol d k hd) u =
      ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        ∑ J ∈ ((Finset.univ : Finset (Fin (d + 1))) \ I).powersetCard (d - 2 * k),
          (∏ i ∈ I, y i ^ 2) * (∏ j ∈ J, y j) *
            W y u I J * W y u I ((Finset.univ \ I) \ J) * W y u J ((Finset.univ \ I) \ J) := by
  classical
  have hk_ne : qfactEval k u ≠ 0 := qfactEval_ne_zero_of_le (by omega) hu
  have hmid_ne : qfactEval (d - 2 * k) u ≠ 0 := qfactEval_ne_zero_of_le (by omega) hu
  have htail_ne : qfactEval (k + 1) u ≠ 0 := qfactEval_ne_zero_of_le (by omega) hu
  have hnorm_ne : qfactEval k u * qfactEval (d - 2 * k) u * qfactEval (k + 1) u ≠ 0 :=
    mul_ne_zero (mul_ne_zero hk_ne hmid_ne) htail_ne
  unfold hlPF
  rw [twoCol_norm_eq hd hk u]
  have hab1 : k + (d - k + 1) = d + 1 := by omega
  have hmon1 : ∀ σ : Equiv.Perm (Fin (d + 1)),
      (∏ i : Fin (d + 1), y (σ i) ^ (twoCol d k hd i).val) =
        (∏ i ∈ Finset.univ.image (fun i : Fin k => σ (finCongr hab1 (Fin.castAdd (d - k + 1) i))),
          y i ^ 2) *
        (∏ j : Fin (d - k + 1),
          y (σ (finCongr hab1 (Fin.natAdd k j))) ^
            (twoCol d k hd (finCongr hab1 (Fin.natAdd k j))).val) := by
    intro σ
    rw [← Equiv.prod_comp (finCongr hab1),
      ← Equiv.prod_comp (finSumFinEquiv : Fin k ⊕ Fin (d - k + 1) ≃ Fin (k + (d - k + 1))),
      Fintype.prod_sum_type]
    simp_rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    congr 1
    rw [Finset.prod_image (fun i₁ _ i₂ _ h => Fin.ext (by
      have hv := congrArg Fin.val ((finCongr hab1).injective (σ.injective h))
      simpa using hv))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi_val : (finCongr hab1 (Fin.castAdd (d - k + 1) i)).val < k := by
      simp [finCongr]
    rw [twoCol_val_of_lt hd hi_val]
  have hsum1 :
      (∑ σ : Equiv.Perm (Fin (d + 1)),
        (∏ i : Fin (d + 1), y (σ i) ^ (twoCol d k hd i).val) *
          ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
            (y (σ i) - u * y (σ j)) / (y (σ i) - y (σ j))) =
      ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        (∏ i ∈ I, y i ^ 2) * W y u I (Finset.univ \ I) * qfactEval k u *
          ∑ σ₂ : Equiv.Perm (Fin (d - k + 1)),
            (∏ j : Fin (d - k + 1),
              y (sdiffOrderEmb hab1 I (σ₂ j)) ^
                (twoCol d k hd (finCongr hab1 (Fin.natAdd k j))).val) *
              ∏ i : Fin (d - k + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d - k + 1) => i < j),
                (y (sdiffOrderEmb hab1 I (σ₂ i)) - u * y (sdiffOrderEmb hab1 I (σ₂ j))) /
                  (y (sdiffOrderEmb hab1 I (σ₂ i)) - y (sdiffOrderEmb hab1 I (σ₂ j))) := by
    have hcong :
        (∑ σ : Equiv.Perm (Fin (d + 1)),
          (∏ i : Fin (d + 1), y (σ i) ^ (twoCol d k hd i).val) *
            ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
              (y (σ i) - u * y (σ j)) / (y (σ i) - y (σ j))) =
        ∑ σ : Equiv.Perm (Fin (d + 1)),
          (∏ i ∈ Finset.univ.image (fun i : Fin k => σ (finCongr hab1 (Fin.castAdd (d - k + 1) i))),
            y i ^ 2) *
          (∏ j : Fin (d - k + 1),
            y (σ (finCongr hab1 (Fin.natAdd k j))) ^
              (twoCol d k hd (finCongr hab1 (Fin.natAdd k j))).val) *
          ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
            (y (σ i) - u * y (σ j)) / (y (σ i) - y (σ j)) :=
      Finset.sum_congr rfl fun σ _ => by rw [hmon1 σ]
    rw [hcong]
    exact perm_split_sum_block hab1 y hy hy0 u
      (fun I => ∏ i ∈ I, y i ^ 2)
      (fun τ => ∏ j : Fin (d - k + 1), y (τ j) ^ (twoCol d k hd (finCongr hab1 (Fin.natAdd k j))).val)
  have hinner : ∀ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
      (∑ σ₂ : Equiv.Perm (Fin (d - k + 1)),
        (∏ j : Fin (d - k + 1),
          y (sdiffOrderEmb hab1 I (σ₂ j)) ^
            (twoCol d k hd (finCongr hab1 (Fin.natAdd k j))).val) *
          ∏ i : Fin (d - k + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d - k + 1) => i < j),
            (y (sdiffOrderEmb hab1 I (σ₂ i)) - u * y (sdiffOrderEmb hab1 I (σ₂ j))) /
              (y (sdiffOrderEmb hab1 I (σ₂ i)) - y (sdiffOrderEmb hab1 I (σ₂ j)))) =
      (qfactEval (d - 2 * k) u * qfactEval (k + 1) u) *
        ∑ J ∈ ((Finset.univ : Finset (Fin (d + 1))) \ I).powersetCard (d - 2 * k),
          (∏ j ∈ J, y j) * W y u J ((Finset.univ \ I) \ J) := by
    intro I hI
    have hIcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have hc : (Finset.univ \ I).card = d - k + 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIcard]
      omega
    let eI : Fin (d - k + 1) ↪ Fin (d + 1) := sdiffOrderEmb hab1 I
    have heI_map : Finset.univ.map eI = Finset.univ \ I := by
      change Finset.univ.map (sdiffOrderEmb hab1 I) = _
      rw [sdiffOrderEmb_eq hab1 hIcard]
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rw [Finset.mem_map] at hx
        obtain ⟨j, _, rfl⟩ := hx
        exact (Finset.univ \ I).orderEmbOfFin_mem hc j
      · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hc]
    let y' : Fin (d - k + 1) → K := fun j => y (eI j)
    have hy' : Function.Injective y' := hy.comp eI.injective
    have hy'0 : ∀ j, y' j ≠ 0 := fun j => hy0 _
    have hab2 : (d - 2 * k) + (k + 1) = d - k + 1 := by omega
    have hmon2 : ∀ σ₂ : Equiv.Perm (Fin (d - k + 1)),
        (∏ j : Fin (d - k + 1),
          y' (σ₂ j) ^ (twoCol d k hd (finCongr hab1 (Fin.natAdd k j))).val) =
        (∏ j ∈ Finset.univ.image (fun i : Fin (d - 2 * k) => σ₂ (finCongr hab2 (Fin.castAdd (k + 1) i))),
          y' j) * 1 := by
      intro σ₂
      rw [mul_one, ← Equiv.prod_comp (finCongr hab2),
        ← Equiv.prod_comp (finSumFinEquiv : Fin (d - 2 * k) ⊕ Fin (k + 1) ≃ Fin ((d - 2 * k) + (k + 1))),
        Fintype.prod_sum_type]
      simp_rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      have htail1 : (∏ j : Fin (k + 1),
          y' (σ₂ (finCongr hab2 (Fin.natAdd (d - 2 * k) j))) ^
            (twoCol d k hd (finCongr hab1 (Fin.natAdd k (finCongr hab2 (Fin.natAdd (d - 2 * k) j))))).val) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        have hge : d - k ≤ (finCongr hab1 (Fin.natAdd k (finCongr hab2 (Fin.natAdd (d - 2 * k) j)))).val := by
          simp [finCongr]; omega
        rw [twoCol_val_of_ge hd hge hk, pow_zero]
      rw [htail1, mul_one, Finset.prod_image (fun i₁ _ i₂ _ h => Fin.ext (by
        have hv := congrArg Fin.val ((finCongr hab2).injective (σ₂.injective h))
        simpa using hv))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi1 : k ≤ (finCongr hab1 (Fin.natAdd k (finCongr hab2 (Fin.castAdd (k + 1) i)))).val := by
        simp [finCongr]
      have hi2 : (finCongr hab1 (Fin.natAdd k (finCongr hab2 (Fin.castAdd (k + 1) i)))).val < d - k := by
        simp [finCongr]; omega
      rw [twoCol_val_of_mid hd hi1 hi2, pow_one]
    have hcong2 :
        (∑ σ₂ : Equiv.Perm (Fin (d - k + 1)),
          (∏ j : Fin (d - k + 1),
            y (sdiffOrderEmb hab1 I (σ₂ j)) ^
              (twoCol d k hd (finCongr hab1 (Fin.natAdd k j))).val) *
            ∏ i : Fin (d - k + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d - k + 1) => i < j),
              (y (sdiffOrderEmb hab1 I (σ₂ i)) - u * y (sdiffOrderEmb hab1 I (σ₂ j))) /
                (y (sdiffOrderEmb hab1 I (σ₂ i)) - y (sdiffOrderEmb hab1 I (σ₂ j)))) =
        ∑ σ₂ : Equiv.Perm (Fin (d - k + 1)),
          (∏ j ∈ Finset.univ.image (fun i : Fin (d - 2 * k) => σ₂ (finCongr hab2 (Fin.castAdd (k + 1) i))),
            y' j) * 1 *
          ∏ i : Fin (d - k + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d - k + 1) => i < j),
            (y' (σ₂ i) - u * y' (σ₂ j)) / (y' (σ₂ i) - y' (σ₂ j)) :=
      Finset.sum_congr rfl fun σ₂ _ => by rw [hmon2 σ₂]
    rw [hcong2, perm_split_sum_block hab2 y' hy' hy'0 u (fun J' => ∏ j ∈ J', y' j) (fun _ => 1)]
    have hpoinc3 : ∀ J' ∈ (Finset.univ : Finset (Fin (d - k + 1))).powersetCard (d - 2 * k),
        (∑ σ₃ : Equiv.Perm (Fin (k + 1)),
          1 * ∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i < j),
            (y' (sdiffOrderEmb hab2 J' (σ₃ i)) - u * y' (sdiffOrderEmb hab2 J' (σ₃ j))) /
              (y' (sdiffOrderEmb hab2 J' (σ₃ i)) - y' (sdiffOrderEmb hab2 J' (σ₃ j)))) =
          qfactEval (k + 1) u := by
      intro J' _
      simp_rw [one_mul]
      simpa [qfactEval] using
        OMA.R_arxiv_2610_41155_R1.macdonald_poincare_sum (k + 1) (fun l => y' (sdiffOrderEmb hab2 J' l))
          (hy'.comp (sdiffOrderEmb hab2 J').injective) (fun l => hy'0 _) u
    have hbijJ :
        (∑ J' ∈ (Finset.univ : Finset (Fin (d - k + 1))).powersetCard (d - 2 * k),
          (∏ j ∈ J', y' j) * W y' u J' (Finset.univ \ J') * qfactEval (d - 2 * k) u *
            qfactEval (k + 1) u) =
        (qfactEval (d - 2 * k) u * qfactEval (k + 1) u) *
          ∑ J ∈ ((Finset.univ : Finset (Fin (d + 1))) \ I).powersetCard (d - 2 * k),
            (∏ j ∈ J, y j) * W y u J ((Finset.univ \ I) \ J) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun J' _ => J'.map eI) ?_ ?_ ?_ ?_
      · intro J' hJ'
        rw [Finset.mem_powersetCard] at hJ' ⊢
        refine ⟨?_, by rw [Finset.card_map, hJ'.2]⟩
        intro x hx
        rw [Finset.mem_map] at hx
        obtain ⟨j, _, rfl⟩ := hx
        rw [← heI_map]
        exact Finset.mem_map_of_mem _ (Finset.mem_univ j)
      · intro J₁ _ J₂ _ heq
        ext j
        have hmem : eI j ∈ J₁.map eI ↔ eI j ∈ J₂.map eI := by rw [heq]
        simpa [Finset.mem_map, eI.injective.eq_iff] using hmem
      · intro J hJ
        rw [Finset.mem_powersetCard] at hJ
        refine ⟨Finset.univ.filter (fun j => eI j ∈ J), ?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hm : (Finset.univ.filter fun j => eI j ∈ J).map eI = J := by
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hx
              have hxm : x ∈ Finset.univ.map eI := by rw [heI_map]; exact hJ.1 hx
              rw [Finset.mem_map] at hxm
              obtain ⟨j, _, rfl⟩ := hxm
              exact ⟨j, hx, rfl⟩
          have hcJ := congrArg Finset.card hm
          rw [Finset.card_map, hJ.2] at hcJ
          exact hcJ
        · ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx
            have hxm : x ∈ Finset.univ.map eI := by rw [heI_map]; exact hJ.1 hx
            rw [Finset.mem_map] at hxm
            obtain ⟨j, _, rfl⟩ := hxm
            exact ⟨j, hx, rfl⟩
      · intro J' _
        rw [Finset.prod_map]
        change (∏ j ∈ J', y (eI j)) * W (y ∘ eI) u J' (Finset.univ \ J') *
            qfactEval (d - 2 * k) u * qfactEval (k + 1) u = _
        rw [W_map_emb, ← heI_map, Finset.map_sdiff]
        ring
    calc
      (∑ J' ∈ (Finset.univ : Finset (Fin (d - k + 1))).powersetCard (d - 2 * k),
          (∏ j ∈ J', y' j) * W y' u J' (Finset.univ \ J') * qfactEval (d - 2 * k) u *
            ∑ σ₃ : Equiv.Perm (Fin (k + 1)),
              1 * ∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i < j),
                (y' (sdiffOrderEmb hab2 J' (σ₃ i)) - u * y' (sdiffOrderEmb hab2 J' (σ₃ j))) /
                  (y' (sdiffOrderEmb hab2 J' (σ₃ i)) - y' (sdiffOrderEmb hab2 J' (σ₃ j))))
        = ∑ J' ∈ (Finset.univ : Finset (Fin (d - k + 1))).powersetCard (d - 2 * k),
            (∏ j ∈ J', y' j) * W y' u J' (Finset.univ \ J') * qfactEval (d - 2 * k) u *
              qfactEval (k + 1) u := by
            refine Finset.sum_congr rfl fun J' hJ' => ?_
            rw [hpoinc3 J' hJ']
      _ = _ := hbijJ
  rw [hsum1]
  have hclean :
      (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        (∏ i ∈ I, y i ^ 2) * W y u I (Finset.univ \ I) * qfactEval k u *
          ((qfactEval (d - 2 * k) u * qfactEval (k + 1) u) *
            ∑ J ∈ ((Finset.univ : Finset (Fin (d + 1))) \ I).powersetCard (d - 2 * k),
              (∏ j ∈ J, y j) * W y u J ((Finset.univ \ I) \ J))) =
      (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        ∑ J ∈ ((Finset.univ : Finset (Fin (d + 1))) \ I).powersetCard (d - 2 * k),
          (∏ i ∈ I, y i ^ 2) * (∏ j ∈ J, y j) *
            W y u I J * W y u I ((Finset.univ \ I) \ J) * W y u J ((Finset.univ \ I) \ J)) *
        (qfactEval k u * qfactEval (d - 2 * k) u * qfactEval (k + 1) u) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJsub : J ⊆ Finset.univ \ I := (Finset.mem_powersetCard.mp hJ).1
    have hUI : Finset.univ \ I = J ∪ ((Finset.univ \ I) \ J) := (Finset.union_sdiff_of_subset hJsub).symm
    have hWsplit : W y u I (Finset.univ \ I) = W y u I J * W y u I ((Finset.univ \ I) \ J) := by
      conv_lhs => rw [hUI, W_union_right y u disjoint_sdiff_self_right]
    rw [hWsplit]
    ring
  rw [Finset.sum_congr rfl (fun I hI => by rw [hinner I hI]), hclean,
    mul_div_cancel_right₀ _ hnorm_ne]

private lemma pieri_two_col {K : Type*} [Field K] {d a : ℕ} (hd : 2 ≤ d) (ha : 2 * a ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (u : K) (hu : qfactEval (d + 1) u ≠ 0) :
    (∑ k ∈ Finset.range (a + 1),
      (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom K) u * hlPF y (twoCol d k hd) u) =
    (∑ A ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard a, ∏ p ∈ A, y p) *
      (∑ B ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (d - a), ∏ q ∈ B, y q) := by
  classical
  have hqa : qfactEval a u ≠ 0 := qfactEval_ne_zero_of_le (by omega) hu
  have hE1 :
      (∑ A ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard a, ∏ p ∈ A, y p) *
        (∑ B ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (d - a), ∏ q ∈ B, y q) =
      ∑ A ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard a,
        (∏ p ∈ A, y p) * W y u A (Finset.univ \ A) *
          ∑ B ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (d - a), ∏ q ∈ B, y q := by
    rw [← subset_elem_W_sum a Finset.univ (by simp; omega) y hy hy0 u hqa, Finset.sum_mul]
  have hBsplit : ∀ A ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard a,
      (∑ B ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (d - a), ∏ q ∈ B, y q) =
      ∑ k ∈ Finset.range (a + 1),
        (∑ I ∈ A.powersetCard k, (∏ i ∈ I, y i) * W y u I (A \ I)) *
        (∑ C ∈ (Finset.univ \ A).powersetCard (d - a - k), (∏ c ∈ C, y c) * W y u C ((Finset.univ \ A) \ C)) := by
    intro A hA
    have hAcard : A.card = a := (Finset.mem_powersetCard.mp hA).2
    have hAcomp : (Finset.univ \ A).card = d + 1 - a := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAcard]
    have hmaps : ∀ B ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (d - a),
        (B ∩ A).card ∈ Finset.range (a + 1) := by
      intro B hB
      rw [Finset.mem_range]
      have hle : (B ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hqk : qfactEval k u ≠ 0 := qfactEval_ne_zero_of_le (by omega) hu
    have hqc : qfactEval (d - a - k) u ≠ 0 := qfactEval_ne_zero_of_le (by omega) hu
    rw [subset_elem_W_sum k A (by omega) y hy hy0 u hqk,
      subset_elem_W_sum (d - a - k) (Finset.univ \ A) (by omega) y hy hy0 u hqc,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨I, C⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨hIA, hIc⟩, ⟨hCA, hCc⟩⟩
      have hdisj : Disjoint I C := by
        rw [Finset.disjoint_left]; intro x hxI hxC
        exact (Finset.mem_sdiff.mp (hCA hxC)).2 (hIA hxI)
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hIc, hCc]; omega
      · have hinter : (I ∪ C) ∩ A = I := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxI | hxC, hxA⟩
            · exact hxI
            · exact absurd hxA (Finset.mem_sdiff.mp (hCA hxC)).2
          · intro hxI; exact ⟨Or.inl hxI, hIA hxI⟩
        rw [hinter, hIc]
    · rintro ⟨I₁, C₁⟩ hp₁ ⟨I₂, C₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
      have hIeq : I₁ = I₂ := by
        have h1 : (I₁ ∪ C₁) ∩ A = I₁ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx, hxA⟩ => hx.elim id (fun h => absurd hxA (Finset.mem_sdiff.mp (hp₁.2.1 h)).2),
            fun h => ⟨Or.inl h, hp₁.1.1 h⟩⟩
        have h2 : (I₂ ∪ C₂) ∩ A = I₂ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx, hxA⟩ => hx.elim id (fun h => absurd hxA (Finset.mem_sdiff.mp (hp₂.2.1 h)).2),
            fun h => ⟨Or.inl h, hp₂.1.1 h⟩⟩
        rw [← h1, ← h2, heq]
      have hCeq : C₁ = C₂ := by
        have h1 : (I₁ ∪ C₁) \ A = C₁ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hx, hnxA⟩ => hx.elim (fun h => absurd (hp₁.1.1 h) hnxA) id,
            fun h => ⟨Or.inr h, (Finset.mem_sdiff.mp (hp₁.2.1 h)).2⟩⟩
        have h2 : (I₂ ∪ C₂) \ A = C₂ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hx, hnxA⟩ => hx.elim (fun h => absurd (hp₂.1.1 h) hnxA) id,
            fun h => ⟨Or.inr h, (Finset.mem_sdiff.mp (hp₂.2.1 h)).2⟩⟩
        rw [← h1, ← h2, heq]
      subst hIeq hCeq; rfl
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB
      rcases hB with ⟨⟨_, hBc⟩, hkB⟩
      have hB_eq : (B ∩ A) ∪ (B \ A) = B := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      refine ⟨⟨B ∩ A, B \ A⟩, ?_, hB_eq⟩
      simp only [Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hkB⟩, ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ B) Subset.rfl, ?_⟩⟩
      have hdisj : Disjoint (B ∩ A) (B \ A) := disjoint_inf_sdiff
      have hc := congrArg Finset.card hB_eq
      rw [Finset.card_union_of_disjoint hdisj, hBc, hkB] at hc
      omega
    · rintro ⟨I, C⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨hIA, _⟩, ⟨hCA, _⟩⟩
      have hdisj : Disjoint I C := by
        rw [Finset.disjoint_left]; intro x hxI hxC
        exact (Finset.mem_sdiff.mp (hCA hxC)).2 (hIA hxI)
      exact (Finset.prod_union hdisj).symm
  have hreidx :
      (∑ A ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard a,
        (∏ p ∈ A, y p) * W y u A (Finset.univ \ A) *
          ∑ k ∈ Finset.range (a + 1),
            (∑ I ∈ A.powersetCard k, (∏ i ∈ I, y i) * W y u I (A \ I)) *
            (∑ C ∈ (Finset.univ \ A).powersetCard (d - a - k),
              (∏ c ∈ C, y c) * W y u C ((Finset.univ \ A) \ C))) =
      ∑ k ∈ Finset.range (a + 1),
        (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom K) u * hlPF y (twoCol d k hd) u := by
    have hswap1 :
        (∑ A ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard a,
          (∏ p ∈ A, y p) * W y u A (Finset.univ \ A) *
            ∑ k ∈ Finset.range (a + 1),
              (∑ I ∈ A.powersetCard k, (∏ i ∈ I, y i) * W y u I (A \ I)) *
              (∑ C ∈ (Finset.univ \ A).powersetCard (d - a - k),
                (∏ c ∈ C, y c) * W y u C ((Finset.univ \ A) \ C))) =
        ∑ k ∈ Finset.range (a + 1),
          ∑ A ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard a,
            ∑ I ∈ A.powersetCard k,
              ∑ C ∈ (Finset.univ \ A).powersetCard (d - a - k),
                (∏ p ∈ A, y p) * W y u A (Finset.univ \ A) *
                  ((∏ i ∈ I, y i) * W y u I (A \ I)) *
                  ((∏ c ∈ C, y c) * W y u C ((Finset.univ \ A) \ C)) := by
      have h1 : ∀ A ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard a,
          (∏ p ∈ A, y p) * W y u A (Finset.univ \ A) *
            ∑ k ∈ Finset.range (a + 1),
              (∑ I ∈ A.powersetCard k, (∏ i ∈ I, y i) * W y u I (A \ I)) *
              (∑ C ∈ (Finset.univ \ A).powersetCard (d - a - k),
                (∏ c ∈ C, y c) * W y u C ((Finset.univ \ A) \ C)) =
          ∑ k ∈ Finset.range (a + 1),
            ∑ I ∈ A.powersetCard k,
              ∑ C ∈ (Finset.univ \ A).powersetCard (d - a - k),
                (∏ p ∈ A, y p) * W y u A (Finset.univ \ A) *
                  ((∏ i ∈ I, y i) * W y u I (A \ I)) *
                  ((∏ c ∈ C, y c) * W y u C ((Finset.univ \ A) \ C)) := by
        intro A _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hswap1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk2 : 2 * k ≤ d := by omega
    let S1 := ((Finset.univ : Finset (Fin (d + 1))).powersetCard a).sigma fun A =>
      (A.powersetCard k).sigma fun _ => (Finset.univ \ A).powersetCard (d - a - k)
    let S2 := ((Finset.univ : Finset (Fin (d + 1))).powersetCard k).sigma fun I =>
      ((Finset.univ \ I).powersetCard (d - 2 * k)).sigma fun J => J.powersetCard (a - k)
    have hbij :
        (∑ p ∈ S1,
          (∏ q ∈ p.1, y q) * W y u p.1 (Finset.univ \ p.1) *
            ((∏ i ∈ p.2.1, y i) * W y u p.2.1 (p.1 \ p.2.1)) *
            ((∏ c ∈ p.2.2, y c) * W y u p.2.2 ((Finset.univ \ p.1) \ p.2.2))) =
        ∑ q ∈ S2,
          (∏ i ∈ q.1, y i ^ 2) * (∏ j ∈ q.2.1, y j) *
            W y u q.1 q.2.1 * W y u q.1 ((Finset.univ \ q.1) \ q.2.1) *
            W y u q.2.1 ((Finset.univ \ q.1) \ q.2.1) *
            W y u q.2.2 (q.2.1 \ q.2.2) := by
      refine Finset.sum_bij
        (fun p _ => ⟨p.2.1, ⟨(p.1 \ p.2.1) ∪ p.2.2, p.1 \ p.2.1⟩⟩) ?_ ?_ ?_ ?_
      · rintro ⟨A, ⟨I, C⟩⟩ hp
        simp only [S1, Finset.mem_sigma, Finset.mem_powersetCard] at hp
        rcases hp with ⟨⟨_, hAc⟩, ⟨hIA, hIc⟩, ⟨hCA, hCc⟩⟩
        have hdisj : Disjoint (A \ I) C := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (hCA hx2)).2 (Finset.mem_sdiff.mp hx1).1
        have hDsub : A \ I ⊆ (A \ I) ∪ C := Finset.subset_union_left
        have hDc : (A \ I).card = a - k := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIA, hAc, hIc]
        have hJsub : (A \ I) ∪ C ⊆ Finset.univ \ I := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx1).2⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxI =>
              (Finset.mem_sdiff.mp (hCA hx2)).2 (hIA hxI)⟩
        have hJc : ((A \ I) ∪ C).card = d - 2 * k := by
          rw [Finset.card_union_of_disjoint hdisj, hDc, hCc]; omega
        simp only [S2, Finset.mem_sigma, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, hIc⟩, ⟨hJsub, hJc⟩, ⟨hDsub, hDc⟩⟩
      · rintro ⟨A₁, ⟨I₁, C₁⟩⟩ hp₁ ⟨A₂, ⟨I₂, C₂⟩⟩ hp₂ heq
        simp only [Sigma.ext_iff, heq_eq_eq] at heq
        rcases heq with ⟨rfl, hJeq, hDeq⟩
        simp only [S1, Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
        rcases hp₁ with ⟨_, ⟨hIA₁, _⟩, ⟨hCA₁, _⟩⟩
        rcases hp₂ with ⟨_, ⟨hIA₂, _⟩, ⟨hCA₂, _⟩⟩
        have hAeq : A₁ = A₂ := by
          rw [← Finset.union_sdiff_of_subset hIA₁, ← Finset.union_sdiff_of_subset hIA₂, hDeq]
        subst hAeq
        have hdisj₁ : Disjoint (A₁ \ I₁) C₁ := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (hCA₁ hx2)).2 (Finset.mem_sdiff.mp hx1).1
        have hdisj₂ : Disjoint (A₁ \ I₁) C₂ := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (hCA₂ hx2)).2 (Finset.mem_sdiff.mp hx1).1
        have hCeq : C₁ = C₂ := by
          have hs₁ : ((A₁ \ I₁) ∪ C₁) \ (A₁ \ I₁) = C₁ := Finset.union_sdiff_cancel_left hdisj₁
          have hs₂ : ((A₁ \ I₁) ∪ C₂) \ (A₁ \ I₁) = C₂ := Finset.union_sdiff_cancel_left hdisj₂
          rw [← hs₁, ← hs₂, hJeq]
        subst hCeq; rfl
      · rintro ⟨I, ⟨J, D⟩⟩ hq
        simp only [S2, Finset.mem_sigma, Finset.mem_powersetCard] at hq
        rcases hq with ⟨⟨_, hIc⟩, ⟨hJI, hJc⟩, ⟨hDJ, hDc⟩⟩
        have hdisjID : Disjoint I D := by
          rw [Finset.disjoint_left]; intro x hxI hxD
          exact (Finset.mem_sdiff.mp (hJI (hDJ hxD))).2 hxI
        refine ⟨⟨I ∪ D, ⟨I, J \ D⟩⟩, ?_, ?_⟩
        · simp only [S1, Finset.mem_sigma, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ⟨Finset.subset_union_left, hIc⟩, ⟨?_, ?_⟩⟩
          · rw [Finset.card_union_of_disjoint hdisjID, hIc, hDc]; omega
          · intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxJ, hnxD⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxID =>
              (Finset.mem_union.mp hxID).elim (Finset.mem_sdiff.mp (hJI hxJ)).2 hnxD⟩
          · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hDJ, hJc, hDc]; omega
        · have hs1 : (I ∪ D) \ I = D := Finset.union_sdiff_cancel_left hdisjID
          have hs2 : D ∪ (J \ D) = J := Finset.union_sdiff_of_subset hDJ
          simp only [hs1, hs2]
      · rintro ⟨A, ⟨I, C⟩⟩ hp
        simp only [S1, Finset.mem_sigma, Finset.mem_powersetCard] at hp
        rcases hp with ⟨⟨_, _⟩, ⟨hIA, _⟩, ⟨hCA, _⟩⟩
        let D := A \ I
        let J := D ∪ C
        let R := (Finset.univ \ I) \ J
        have hdisjID : Disjoint I D := disjoint_sdiff_self_right
        have hdisjDC : Disjoint D C := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (hCA hx2)).2 (Finset.mem_sdiff.mp hx1).1
        have hA_eq : A = I ∪ D := (Finset.union_sdiff_of_subset hIA).symm
        have hJD : J \ D = C := Finset.union_sdiff_cancel_left hdisjDC
        have hJ_eq : J = D ∪ C := rfl
        have hdisjCR : Disjoint C R := by
          rw [Finset.disjoint_left]; intro x hxC hxR
          exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right D hxC)
        have hAcomp : Finset.univ \ A = C ∪ R := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            R, J, D, Finset.mem_sdiff, Finset.mem_univ, true_and]
          by_cases hxA : x ∈ A
          · simp only [hxA, not_true_eq_false, false_iff, not_or]
            refine ⟨fun hxC => (Finset.mem_sdiff.mp (hCA hxC)).2 hxA, ?_⟩
            by_cases hxI : x ∈ I
            · simp [hxI]
            · simp [hxI]
          · simp only [hxA, not_false_eq_true, true_iff]
            by_cases hxC : x ∈ C
            · exact Or.inl hxC
            · refine Or.inr ⟨fun hxI => hxA (hIA hxI), ?_⟩
              simp [hxC]
        have hACcomp : (Finset.univ \ A) \ C = R := by
          rw [hAcomp, Finset.union_sdiff_cancel_left hdisjCR]
        have hprodA : (∏ q ∈ A, y q) * (∏ i ∈ I, y i) * (∏ c ∈ C, y c) =
            (∏ i ∈ I, y i ^ 2) * (∏ j ∈ J, y j) := by
          conv_lhs => rw [hA_eq, Finset.prod_union hdisjID]
          rw [hJ_eq, Finset.prod_union hdisjDC]
          have hI2 : (∏ i ∈ I, y i) * (∏ i ∈ I, y i) = ∏ i ∈ I, y i ^ 2 := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => (sq (y i)).symm
          calc
            (∏ i ∈ I, y i) * (∏ d ∈ D, y d) * (∏ i ∈ I, y i) * (∏ c ∈ C, y c)
              = ((∏ i ∈ I, y i) * (∏ i ∈ I, y i)) * ((∏ d ∈ D, y d) * (∏ c ∈ C, y c)) := by ring
            _ = (∏ i ∈ I, y i ^ 2) * ((∏ d ∈ D, y d) * (∏ c ∈ C, y c)) := by rw [hI2]
        have hWsplit :
            W y u A (Finset.univ \ A) * W y u I D * W y u C R =
              W y u I J * W y u I R * W y u J R * W y u D C := by
          conv_lhs => rw [hAcomp, hA_eq, W_union_left y u hdisjID, W_union_right y u hdisjCR,
            W_union_right y u hdisjCR]
          have hIJ : W y u I J = W y u I D * W y u I C := W_union_right y u hdisjDC
          have hJR : W y u J R = W y u D R * W y u C R := W_union_left y u hdisjDC
          rw [hIJ, hJR]
          ring
        rw [hACcomp, hJD]
        calc
          (∏ q ∈ A, y q) * W y u A (Finset.univ \ A) *
              ((∏ i ∈ I, y i) * W y u I (A \ I)) *
              ((∏ c ∈ C, y c) * W y u C R)
            = ((∏ q ∈ A, y q) * (∏ i ∈ I, y i) * (∏ c ∈ C, y c)) *
                (W y u A (Finset.univ \ A) * W y u I D * W y u C R) := by ring
          _ = ((∏ i ∈ I, y i ^ 2) * (∏ j ∈ J, y j)) *
                (W y u I J * W y u I R * W y u J R * W y u D C) := by rw [hprodA, hWsplit]
          _ = _ := by ring
    have hfold :
        (∑ A ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard a,
          ∑ I ∈ A.powersetCard k,
            ∑ C ∈ (Finset.univ \ A).powersetCard (d - a - k),
              (∏ p ∈ A, y p) * W y u A (Finset.univ \ A) *
                ((∏ i ∈ I, y i) * W y u I (A \ I)) *
                ((∏ c ∈ C, y c) * W y u C ((Finset.univ \ A) \ C))) =
        ∑ p ∈ S1,
          (∏ q ∈ p.1, y q) * W y u p.1 (Finset.univ \ p.1) *
            ((∏ i ∈ p.2.1, y i) * W y u p.2.1 (p.1 \ p.2.1)) *
            ((∏ c ∈ p.2.2, y c) * W y u p.2.2 ((Finset.univ \ p.1) \ p.2.2)) := by
      have hfold1 : ∀ A ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard a,
          (∑ I ∈ A.powersetCard k,
            ∑ C ∈ (Finset.univ \ A).powersetCard (d - a - k),
              (∏ p ∈ A, y p) * W y u A (Finset.univ \ A) *
                ((∏ i ∈ I, y i) * W y u I (A \ I)) *
                ((∏ c ∈ C, y c) * W y u C ((Finset.univ \ A) \ C))) =
          ∑ q ∈ (A.powersetCard k).sigma (fun _ => (Finset.univ \ A).powersetCard (d - a - k)),
            (∏ p ∈ A, y p) * W y u A (Finset.univ \ A) *
              ((∏ i ∈ q.1, y i) * W y u q.1 (A \ q.1)) *
              ((∏ c ∈ q.2, y c) * W y u q.2 ((Finset.univ \ A) \ q.2)) := by
        intro A _
        rw [Finset.sum_sigma']
      rw [Finset.sum_congr rfl hfold1, Finset.sum_sigma']
    rw [hfold, hbij]
    dsimp only [S2]
    rw [Finset.sum_sigma]
    have hinner_unfold :
        (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
          ∑ q ∈ ((Finset.univ \ I).powersetCard (d - 2 * k)).sigma (fun J => J.powersetCard (a - k)),
            (∏ i ∈ I, y i ^ 2) * (∏ j ∈ q.1, y j) *
              W y u I q.1 * W y u I ((Finset.univ \ I) \ q.1) * W y u q.1 ((Finset.univ \ I) \ q.1) *
              W y u q.2 (q.1 \ q.2)) =
        ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
          ∑ J ∈ (Finset.univ \ I).powersetCard (d - 2 * k),
            ∑ D ∈ J.powersetCard (a - k),
              (∏ i ∈ I, y i ^ 2) * (∏ j ∈ J, y j) *
                W y u I J * W y u I ((Finset.univ \ I) \ J) * W y u J ((Finset.univ \ I) \ J) *
                W y u D (J \ D) := by
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_sigma]
    rw [hinner_unfold]
    have hfactor :
        (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
          ∑ J ∈ (Finset.univ \ I).powersetCard (d - 2 * k),
            ∑ D ∈ J.powersetCard (a - k),
              (∏ i ∈ I, y i ^ 2) * (∏ j ∈ J, y j) *
                W y u I J * W y u I ((Finset.univ \ I) \ J) * W y u J ((Finset.univ \ I) \ J) *
                W y u D (J \ D)) =
        (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom K) u * hlPF y (twoCol d k hd) u := by
      have hinnerW : ∀ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
          ∀ J ∈ (Finset.univ \ I).powersetCard (d - 2 * k),
            (∑ D ∈ J.powersetCard (a - k), W y u D (J \ D)) =
              (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom K) u := by
        intro I _ J hJ
        have hJc : J.card = d - 2 * k := (Finset.mem_powersetCard.mp hJ).2
        have hq1 : qfactEval (a - k) u ≠ 0 := qfactEval_ne_zero_of_le (by omega) hu
        have hq2 : qfactEval (J.card - (a - k)) u ≠ 0 := qfactEval_ne_zero_of_le (by omega) hu
        rw [← hJc]
        exact subset_W_sum J (by omega) y hy hy0 u hq1 hq2
      calc
        ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
          ∑ J ∈ (Finset.univ \ I).powersetCard (d - 2 * k),
            ∑ D ∈ J.powersetCard (a - k),
              (∏ i ∈ I, y i ^ 2) * (∏ j ∈ J, y j) *
                W y u I J * W y u I ((Finset.univ \ I) \ J) * W y u J ((Finset.univ \ I) \ J) *
                W y u D (J \ D)
          = ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
              ∑ J ∈ (Finset.univ \ I).powersetCard (d - 2 * k),
                ((∏ i ∈ I, y i ^ 2) * (∏ j ∈ J, y j) *
                  W y u I J * W y u I ((Finset.univ \ I) \ J) * W y u J ((Finset.univ \ I) \ J)) *
                  (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom K) u := by
              refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun J hJ => ?_
              rw [← Finset.mul_sum, hinnerW I hI J hJ]
        _ = (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom K) u *
              ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
                ∑ J ∈ (Finset.univ \ I).powersetCard (d - 2 * k),
                  (∏ i ∈ I, y i ^ 2) * (∏ j ∈ J, y j) *
                    W y u I J * W y u I ((Finset.univ \ I) \ J) * W y u J ((Finset.univ \ I) \ J) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun I _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun J _ => by ring
        _ = (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom K) u * hlPF y (twoCol d k hd) u := by
              rw [two_col_hlP_eq hd hk2 y hy hy0 u hu]
    exact hfactor
  symm
  rw [hE1]
  rw [Finset.sum_congr rfl fun A hA => by rw [hBsplit A hA]]
  exact hreidx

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

private lemma two_col_transition {d : ℕ} (hd : 2 ≤ d) :
    ∀ (a : ℕ), 2 * a ≤ d →
      let F := FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)
      let t : F := algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none)
      let x : Fin (d + 1) → F := fun i =>
        algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X (some i))
      hlPF x (twoCol d a hd) t =
        ∑ k ∈ Finset.range (a + 1),
          (bPoly (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d k hd) (t + 1) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha F t x
    have hx_inj : Function.Injective x := OMA.R_arxiv_2610_41155_R1.varAt_some_injective (d + 1)
    have hx_ne : ∀ i, x i ≠ 0 := OMA.R_arxiv_2610_41155_R1.varAt_some_ne_zero
    have hqt : qfactEval (d + 1) t ≠ 0 := qfactEval_t_ne_zero d (d + 1)
    have hqt1 : qfactEval (d + 1) (t + 1) ≠ 0 := qfactEval_t_add_one_ne_zero d (d + 1)
    have hp_t := pieri_two_col hd ha x hx_inj hx_ne t hqt
    have hp_t1 := pieri_two_col hd ha x hx_inj hx_ne (t + 1) hqt1
    have hpeq :
        (∑ k ∈ Finset.range (a + 1),
          (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d k hd) t) =
        ∑ m ∈ Finset.range (a + 1),
          (qbinom (d - 2 * m) (a - m)).eval₂ (Int.castRingHom F) (t + 1) * hlPF x (twoCol d m hd) (t + 1) :=
      hp_t.trans hp_t1.symm
    have hlhs_split :
        (∑ k ∈ Finset.range (a + 1),
          (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d k hd) t) =
        hlPF x (twoCol d a hd) t +
          ∑ k ∈ Finset.range a,
            (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d k hd) t := by
      rw [Finset.sum_range_succ, Nat.sub_self, qbinom_zero_right, Polynomial.eval₂_one, one_mul, add_comm]
    have hsubst_ih :
        (∑ k ∈ Finset.range a,
          (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d k hd) t) =
        ∑ m ∈ Finset.range a,
          (∑ k ∈ Finset.range (a + 1),
            if m ≤ k ∧ k < a then
              (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t *
                (bPoly (d - 2 * m) (k - m)).eval₂ (Int.castRingHom F) t *
                hlPF x (twoCol d m hd) (t + 1)
            else 0) := by
      have h1 : ∀ k ∈ Finset.range a,
          (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d k hd) t =
          ∑ m ∈ Finset.range a,
            if m ≤ k then
              (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t *
                (bPoly (d - 2 * m) (k - m)).eval₂ (Int.castRingHom F) t *
                hlPF x (twoCol d m hd) (t + 1)
            else 0 := by
        intro k hk
        have hka : k < a := Finset.mem_range.mp hk
        rw [ih k hka (by omega), Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (Finset.range a).filter (fun m => m ≤ k) = Finset.range (k + 1) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_filter]
      symm
      rw [← Finset.sum_filter]
      have hf1 : (Finset.range a).filter (fun k => m ≤ k) =
          (Finset.range (a + 1)).filter (fun k => m ≤ k ∧ k < a) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf1]
    have hcoeff_sum : ∀ m ∈ Finset.range a,
        (qbinom (d - 2 * m) (a - m)).eval₂ (Int.castRingHom F) (t + 1) -
          (∑ k ∈ Finset.range (a + 1),
            if m ≤ k ∧ k < a then
              (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t *
                (bPoly (d - 2 * m) (k - m)).eval₂ (Int.castRingHom F) t
            else 0) =
        (bPoly (d - 2 * m) (a - m)).eval₂ (Int.castRingHom F) t := by
      intro m hm
      have hma : m < a := Finset.mem_range.mp hm
      have hinv := bPoly_inversion (N := d - 2 * m) (r := a - m) (by omega)
      have hev := congrArg (Polynomial.eval₂ (Int.castRingHom F) t) hinv
      have hcomp : ((qbinom (d - 2 * m) (a - m)).comp (X + 1)).eval₂ (Int.castRingHom F) t =
          (qbinom (d - 2 * m) (a - m)).eval₂ (Int.castRingHom F) (t + 1) := by
        rw [Polynomial.eval₂_comp]
        simp
      rw [hcomp, Polynomial.eval₂_finsetSum] at hev
      have hreidx :
          (∑ j ∈ Finset.range (a - m + 1),
            (qbinom (d - 2 * m - 2 * j) (a - m - j) * bPoly (d - 2 * m) j).eval₂ (Int.castRingHom F) t) =
          (bPoly (d - 2 * m) (a - m)).eval₂ (Int.castRingHom F) t +
            ∑ k ∈ Finset.range (a + 1),
              if m ≤ k ∧ k < a then
                (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t *
                  (bPoly (d - 2 * m) (k - m)).eval₂ (Int.castRingHom F) t
              else 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self, qbinom_zero_right, one_mul, add_comm]
        congr 1
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (a + 1)).filter (fun k => m ≤ k ∧ k < a) =
            (Finset.range (a - m)).image (· + m) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨k - m, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hfilt, Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hja : j < a - m := Finset.mem_range.mp hj
        rw [Polynomial.eval₂_mul, show d - 2 * m - 2 * j = d - 2 * (j + m) by omega,
          show a - m - j = a - (j + m) by omega, show j + m - m = j by omega]
      rw [← hev, hreidx]
      ring
    have hrhs_split :
        (∑ m ∈ Finset.range (a + 1),
          (qbinom (d - 2 * m) (a - m)).eval₂ (Int.castRingHom F) (t + 1) * hlPF x (twoCol d m hd) (t + 1)) =
        (bPoly (d - 2 * a) (a - a)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d a hd) (t + 1) +
          ∑ m ∈ Finset.range a,
            (qbinom (d - 2 * m) (a - m)).eval₂ (Int.castRingHom F) (t + 1) * hlPF x (twoCol d m hd) (t + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, qbinom_zero_right, Polynomial.eval₂_one, one_mul]
      have hb0 : bPoly (d - 2 * a) 0 = 1 := by
        simp [bPoly, D_q, ctri_one, qbinom_zero_right]
      rw [hb0, Polynomial.eval₂_one, one_mul, add_comm]
    have hdiff :
        hlPF x (twoCol d a hd) t =
          (bPoly (d - 2 * a) (a - a)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d a hd) (t + 1) +
          ∑ m ∈ Finset.range a,
            ((qbinom (d - 2 * m) (a - m)).eval₂ (Int.castRingHom F) (t + 1) -
              ∑ k ∈ Finset.range (a + 1),
                if m ≤ k ∧ k < a then
                  (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t *
                    (bPoly (d - 2 * m) (k - m)).eval₂ (Int.castRingHom F) t
                else 0) * hlPF x (twoCol d m hd) (t + 1) := by
      have heq0 := hpeq
      rw [hlhs_split, hsubst_ih, hrhs_split] at heq0
      have heq1 : hlPF x (twoCol d a hd) t =
          (bPoly (d - 2 * a) (a - a)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d a hd) (t + 1) +
          ((∑ m ∈ Finset.range a,
            (qbinom (d - 2 * m) (a - m)).eval₂ (Int.castRingHom F) (t + 1) * hlPF x (twoCol d m hd) (t + 1)) -
            ∑ m ∈ Finset.range a,
              ∑ k ∈ Finset.range (a + 1),
                if m ≤ k ∧ k < a then
                  (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t *
                    (bPoly (d - 2 * m) (k - m)).eval₂ (Int.castRingHom F) t *
                    hlPF x (twoCol d m hd) (t + 1)
                else 0) :=
        eq_sub_of_add_eq heq0 |> fun h => by rw [h]; ring
      rw [heq1]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hpull :
          (∑ k ∈ Finset.range (a + 1),
            if m ≤ k ∧ k < a then
              (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t *
                (bPoly (d - 2 * m) (k - m)).eval₂ (Int.castRingHom F) t *
                hlPF x (twoCol d m hd) (t + 1)
            else 0) =
          (∑ k ∈ Finset.range (a + 1),
            if m ≤ k ∧ k < a then
              (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t *
                (bPoly (d - 2 * m) (k - m)).eval₂ (Int.castRingHom F) t
            else 0) * hlPF x (twoCol d m hd) (t + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      rw [hpull, ← sub_mul]
    have hfin_rhs :
        (∑ k ∈ Finset.range (a + 1),
          (bPoly (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d k hd) (t + 1)) =
        (bPoly (d - 2 * a) (a - a)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d a hd) (t + 1) +
          ∑ m ∈ Finset.range a,
            ((qbinom (d - 2 * m) (a - m)).eval₂ (Int.castRingHom F) (t + 1) -
              ∑ k ∈ Finset.range (a + 1),
                if m ≤ k ∧ k < a then
                  (qbinom (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t *
                    (bPoly (d - 2 * m) (k - m)).eval₂ (Int.castRingHom F) t
                else 0) * hlPF x (twoCol d m hd) (t + 1) := by
      rw [Finset.sum_range_succ, add_comm]
      refine congrArg
        ((bPoly (d - 2 * a) (a - a)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d a hd) (t + 1) + ·) ?_
      symm
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hcoeff_sum m hm]
    exact hdiff.trans hfin_rhs.symm

end Helpers

theorem OMA.solution : OMA.R_arxiv_2610_41155_R1.H2 := by
  intro d hd parts lambda hlambda hlam0 _
  have hd2 : 2 ≤ d := by omega
  have hlam_mem := (Finset.mem_filter.mp hlambda).2
  obtain ⟨ha2, hlam_eq⟩ := eq_twoCol_of_first_eq_two hd2 hlam_mem.1 hlam_mem.2 hlam0
  let a := kOf lambda
  let b : (Fin (d + 1) → Fin (d + 1)) → Polynomial ℤ := fun mu =>
    if kOf mu ≤ a ∧ mu = twoCol d (kOf mu) hd2 then bPoly (d - 2 * kOf mu) (a - kOf mu) else 0
  refine ⟨b, ?_, ?_⟩
  · intro mu _ k
    dsimp only [b]
    split_ifs with h
    · exact bPoly_nonneg (by omega) k
    · simp
  · refine (OMA.R_arxiv_2610_41155_R1.expansion_iff_int_mvPolynomial d lambda b).mp ?_
    let F := FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)
    let t : F := algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none)
    let x : Fin (d + 1) → F := fun i =>
      algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X (some i))
    have htrans := two_col_transition hd2 a ha2
    change hlPF x lambda t = ∑ mu ∈ parts, (b mu).eval₂ (Int.castRingHom F) t * hlPF x mu (t + 1)
    rw [hlam_eq]
    change hlPF x (twoCol d a hd2) t = _
    dsimp only at htrans
    rw [htrans]
    symm
    have hfilt_eq :
        (∑ mu ∈ parts, (b mu).eval₂ (Int.castRingHom F) t * hlPF x mu (t + 1)) =
        ∑ mu ∈ parts.filter (fun mu => kOf mu ≤ a ∧ mu = twoCol d (kOf mu) hd2),
          (b mu).eval₂ (Int.castRingHom F) t * hlPF x mu (t + 1) := by
      have hite :
          (∑ mu ∈ parts, (b mu).eval₂ (Int.castRingHom F) t * hlPF x mu (t + 1)) =
          ∑ mu ∈ parts,
            if kOf mu ≤ a ∧ mu = twoCol d (kOf mu) hd2 then
              (b mu).eval₂ (Int.castRingHom F) t * hlPF x mu (t + 1)
            else 0 := by
        refine Finset.sum_congr rfl fun mu _ => ?_
        by_cases hcond : kOf mu ≤ a ∧ mu = twoCol d (kOf mu) hd2
        · rw [if_pos hcond]
        · rw [if_neg hcond]
          dsimp only [b]
          rw [if_neg hcond, Polynomial.eval₂_zero, zero_mul]
      rw [hite]
      exact (Finset.sum_filter (s := parts)
        (p := fun mu => kOf mu ≤ a ∧ mu = twoCol d (kOf mu) hd2)
        (f := fun mu => (b mu).eval₂ (Int.castRingHom F) t * hlPF x mu (t + 1))).symm
    have hbij :
        (∑ mu ∈ parts.filter (fun mu => kOf mu ≤ a ∧ mu = twoCol d (kOf mu) hd2),
          (b mu).eval₂ (Int.castRingHom F) t * hlPF x mu (t + 1)) =
        ∑ k ∈ Finset.range (a + 1),
          (bPoly (d - 2 * k) (a - k)).eval₂ (Int.castRingHom F) t * hlPF x (twoCol d k hd2) (t + 1) := by
      refine Finset.sum_bij (fun mu _ => kOf mu) ?_ ?_ ?_ ?_
      · intro mu hmu
        have hkmu := ((Finset.mem_filter.mp hmu).2).1
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hkmu)
      · intro mu₁ hmu₁ mu₂ hmu₂ heq
        have h1 := ((Finset.mem_filter.mp hmu₁).2).2
        have h2 := ((Finset.mem_filter.mp hmu₂).2).2
        rw [h1, h2, heq]
      · intro k hk
        have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hmem_p : twoCol d k hd2 ∈ parts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, twoCol_mem_parts hd2 (by omega)⟩
        have hkof_eq : kOf (twoCol d k hd2) = k := by
          unfold kOf
          rw [← Finset.card_map (Fin.valEmbedding : Fin (d + 1) ↪ ℕ)]
          have hm : (Finset.univ.filter fun i : Fin (d + 1) => (twoCol d k hd2 i).val = 2).map
              Fin.valEmbedding = Finset.range k := by
            ext m
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.valEmbedding_apply, Finset.mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩
              unfold twoCol at hi
              simp only [apply_ite Fin.val] at hi
              split_ifs at hi <;> omega
            · intro hm_lt
              exact ⟨⟨m, by omega⟩, twoCol_val_of_lt hd2 hm_lt, rfl⟩
          rw [hm, Finset.card_range]
        refine ⟨twoCol d k hd2, Finset.mem_filter.mpr ⟨hmem_p, ?_⟩, hkof_eq⟩
        rw [hkof_eq]
        exact ⟨hka, rfl⟩
      · intro mu hmu
        have hcond := (Finset.mem_filter.mp hmu).2
        dsimp only [b]
        rw [if_pos hcond, ← hcond.2]
    exact hfilt_eq.trans hbij
