import OMAStatements.S_wpc_factoring_in_p

/-!
# Reduction `wpc-factoring-in-p.R2`

Reduces randomized polynomial-time integer factorization (`wpc-factoring-in-p`) to:
- `H1`: a polynomial-time wrapper that strips the 2-adic valuation `N = 2^k * m` (`m` odd),
  directly outputs `List.replicate k 2` when `m = 1` and `List.replicate k 2 ++ [m]` when `m` is
  prime, and for odd composite `m ≥ 9` delegates to a given randomized machine `f` on `enc m`
  using the prefix of `q.eval (enc m).length` random bits and prepends `(List.replicate k 2).flatMap enc`;
- `H2`: randomized polynomial-time factorization restricted strictly to **odd composite** integers
  `9 ≤ m`, `Odd m`, `¬ m.Prime`.

Proves unconditionally:
1. 2-adic decomposition `N = 2^k * m` with `Odd m` and `m ≤ N`, plus `IsFactorizationOutput`
   closure for powers of `2`, `2^k * p` (`p` prime), and prepending `List.replicate k 2`.
2. Monotonicity of `(enc m).length` and `q.eval` for `m ≤ N`.
3. Exact prefix-extension fiber counting (`card_filter_prefix`) preserving the `2/3` success
   probability when restricting random strings of length `k₂` to prefixes of length `k₁ ≤ k₂`.
-/

namespace OMA.R_wpc_factoring_in_p_R2

open OMA.S_wpc_factoring_in_p

private lemma bits_length_mono : ∀ {a b : ℕ}, a ≤ b → a.bits.length ≤ b.bits.length := by
  intro a b
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    intro hab
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hb0 : b ≠ 0 := by omega
      have hcons : ∀ n : ℕ, n ≠ 0 → n.bits = (decide (n % 2 = 1)) :: (n / 2).bits := by
        intro n hn0
        have hbit : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
          by_cases hmod : n % 2 = 1
          · simp [hmod, Nat.bit]; omega
          · simp [hmod, Nat.bit]; omega
        conv_lhs => rw [← hbit]
        exact Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) (by
          intro hdiv
          simp only [decide_eq_true_eq]
          omega)
      rw [hcons a ha0, hcons b hb0]
      simp only [List.length_cons]
      have hdiv_lt : b / 2 < b := Nat.div_lt_self (by omega) (by norm_num)
      have hdiv_le : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
      have hih := ih (b / 2) hdiv_lt hdiv_le
      omega

private lemma enc_length_mono {a b : ℕ} (hab : a ≤ b) : (enc a).length ≤ (enc b).length := by
  have hlen : ∀ n : ℕ, (enc n).length = 2 * n.bits.length + 2 := by
    intro n
    simp [enc, List.length_flatMap]
    omega
  rw [hlen a, hlen b]
  have := bits_length_mono hab
  omega

private lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    q.eval a ≤ q.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private lemma exists_two_pow_mul_odd {N : ℕ} (hN : 1 ≤ N) :
    ∃ k m : ℕ, Odd m ∧ N = 2 ^ k * m := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases heven : N % 2 = 0
    · have hhalf_pos : 1 ≤ N / 2 := by omega
      have hhalf_lt : N / 2 < N := Nat.div_lt_self (by omega) (by norm_num)
      obtain ⟨k, m, hodd, hm⟩ := ih (N / 2) hhalf_lt hhalf_pos
      refine ⟨k + 1, m, hodd, ?_⟩
      rw [pow_succ', mul_assoc, ← hm]
      omega
    · refine ⟨0, N, ⟨N / 2, by omega⟩, by simp⟩

private lemma odd_composite_ge_nine {m : ℕ} (hodd : Odd m) (hm1 : m ≠ 1) (hnp : ¬ m.Prime) :
    9 ≤ m := by
  rcases hodd with ⟨t, rfl⟩
  have ht0 : t ≠ 0 := by omega
  have ht1 : t ≠ 1 := by intro h; subst h; exact hnp (by decide)
  have ht2 : t ≠ 2 := by intro h; subst h; exact hnp (by decide)
  have ht3 : t ≠ 3 := by intro h; subst h; exact hnp (by decide)
  omega

private lemma isFactorization_pow_two (k : ℕ) :
    IsFactorizationOutput (2 ^ k) ((List.replicate k 2).flatMap enc) := by
  refine ⟨List.replicate k 2, ?_, ?_, rfl⟩
  · intro p hp
    rw [List.mem_replicate] at hp
    rw [hp.2]
    exact Nat.prime_two
  · simp

private lemma isFactorization_pow_two_mul_prime (k p : ℕ) (hp : p.Prime) :
    IsFactorizationOutput (2 ^ k * p) ((List.replicate k 2).flatMap enc ++ enc p) := by
  refine ⟨List.replicate k 2 ++ [p], ?_, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hq
    rcases hq with ⟨_, rfl⟩ | rfl
    · exact Nat.prime_two
    · exact hp
  · simp
  · simp

private lemma isFactorization_pow_two_mul {k m : ℕ} {out : List Bool}
    (hm : IsFactorizationOutput m out) :
    IsFactorizationOutput (2 ^ k * m) ((List.replicate k 2).flatMap enc ++ out) := by
  rcases hm with ⟨L, hprimes, hprod, hout⟩
  refine ⟨List.replicate k 2 ++ L, ?_, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_append, List.mem_replicate] at hq
    rcases hq with ⟨_, rfl⟩ | hqL
    · exact Nat.prime_two
    · exact hprimes q hqL
  · simp [hprod]
  · simp [hout]

private lemma card_filter_prefix {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (P : (Fin k₁ → Bool) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun r : Fin k₂ → Bool =>
      P (fun i : Fin k₁ => r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩))).card =
    (Finset.univ.filter P).card * 2 ^ (k₂ - k₁) := by
  let splitEquiv : (Fin k₂ → Bool) ≃ (Fin k₁ → Bool) × (Fin (k₂ - k₁) → Bool) :=
    { toFun := fun r =>
        (fun i => r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
         fun j => r ⟨k₁ + j.val, by omega⟩)
      invFun := fun p i =>
        if hi : i.val < k₁ then p.1 ⟨i.val, hi⟩
        else p.2 ⟨i.val - k₁, by omega⟩
      left_inv := fun r => by
        funext i
        by_cases hi : i.val < k₁
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          congr 1
          ext
          dsimp only
          omega
      right_inv := fun p => by
        apply Prod.ext
        · funext i
          simp [i.isLt]
        · funext i
          have hnot : ¬ (k₁ + i.val < k₁) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
  have hbij :
      (Finset.univ.filter (fun r : Fin k₂ → Bool =>
        P (fun i : Fin k₁ => r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩))).card =
      ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin (k₂ - k₁) → Bool))).card := by
    refine Finset.card_bij (fun r _ => splitEquiv r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact hr
    · intro r₁ _ r₂ _ h
      exact splitEquiv.injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      refine ⟨splitEquiv.symm p, ?_, splitEquiv.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfst : (fun i : Fin k₁ => splitEquiv.symm p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) = p.1 := by
        funext i
        simp [splitEquiv, i.isLt]
      rwa [hfst]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

private lemma list_ofFn_take {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (r : Fin k₂ → Bool) :
    (List.ofFn r).take k₁ =
      List.ofFn (fun i : Fin k₁ => r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  apply List.ext_getElem
  · simp [hk]
  · intro i hi1 hi2
    simp

/-- Polynomial-time wrapper that strips all factors of `2` (`N = 2^k * m`, `m` odd), directly
outputs factorizations for powers of `2` and `2^k * p` (`p` prime), and delegates odd composite
`m ≥ 9` to a given randomized polynomial-time machine `f` on `enc m` using the prefix of
`q.eval (enc m).length` random bits. -/
def H1 : Prop :=
  ∀ (f : List Bool → List Bool) (q : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f) →
    ∃ F : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (id : List Bool → List Bool) F) ∧
      ∀ (N k m : ℕ) (r : List Bool),
        2 ≤ N → Odd m → N = 2 ^ k * m →
          F (enc N ++ r) =
            if m = 1 then (List.replicate k 2).flatMap enc
            else if m.Prime then (List.replicate k 2).flatMap enc ++ enc m
            else (List.replicate k 2).flatMap enc ++
              f (enc m ++ r.take (q.eval (enc m).length))

open Classical in
/-- Randomized polynomial-time integer factorization restricted to odd composite integers
`9 ≤ m`, `Odd m`, `¬ m.Prime`. -/
def H2 : Prop :=
  ∃ (f : List Bool → List Bool) (q : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f) ∧
    ∀ m : ℕ, 9 ≤ m → Odd m → ¬ m.Prime →
      (2 / 3 : ℚ) * 2 ^ (q.eval (enc m).length) ≤
        ((Finset.univ.filter (fun r : Fin (q.eval (enc m).length) → Bool =>
          IsFactorizationOutput m (f (enc m ++ List.ofFn r)))).card : ℚ)

open Classical in
theorem main : H1 → H2 → type_of% @OMA.S_wpc_factoring_in_p.main := by
  intro hwrap hcore
  obtain ⟨f, q, hfpoly, hfspec⟩ := hcore
  obtain ⟨F, hFpoly, hFspec⟩ := hwrap f q hfpoly
  refine ⟨F, q, hFpoly, ?_⟩
  intro N hN
  obtain ⟨k, m, hodd, hNeq⟩ := exists_two_pow_mul_odd (by omega : 1 ≤ N)
  by_cases hm1 : m = 1
  · have hNpow : N = 2 ^ k := by rw [hNeq, hm1, mul_one]
    have hfilt :
        Finset.univ.filter (fun r : Fin (q.eval (enc N).length) → Bool =>
          IsFactorizationOutput N (F (enc N ++ List.ofFn r))) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [hFspec N k m (List.ofFn r) hN hodd hNeq, if_pos hm1, hNpow]
      exact isFactorization_pow_two k
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ (q.eval (enc N).length) := by positivity
    push_cast
    linarith
  · by_cases hmp : m.Prime
    · have hfilt :
          Finset.univ.filter (fun r : Fin (q.eval (enc N).length) → Bool =>
            IsFactorizationOutput N (F (enc N ++ List.ofFn r))) = Finset.univ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hFspec N k m (List.ofFn r) hN hodd hNeq, if_neg hm1, if_pos hmp, hNeq]
        exact isFactorization_pow_two_mul_prime k m hmp
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ (q.eval (enc N).length) := by positivity
      push_cast
      linarith
    · have hm9 : 9 ≤ m := odd_composite_ge_nine hodd hm1 hmp
      have hm_le_N : m ≤ N := by
        have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : 1 * m ≤ 2 ^ k * m := Nat.mul_le_mul_right m hpow
        omega
      have hk_le : q.eval (enc m).length ≤ q.eval (enc N).length :=
        poly_eval_mono q (enc_length_mono hm_le_N)
      let P : (Fin (q.eval (enc m).length) → Bool) → Prop :=
        fun r => IsFactorizationOutput m (f (enc m ++ List.ofFn r))
      have hsub :
          Finset.univ.filter (fun r : Fin (q.eval (enc N).length) → Bool =>
            P (fun i => r ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩)) ⊆
          Finset.univ.filter (fun r : Fin (q.eval (enc N).length) → Bool =>
            IsFactorizationOutput N (F (enc N ++ List.ofFn r))) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [hFspec N k m (List.ofFn r) hN hodd hNeq, if_neg hm1, if_neg hmp,
          list_ofFn_take hk_le r]
        have hfac := isFactorization_pow_two_mul (k := k) hr
        rwa [← hNeq] at hfac
      have hcard_le :
          (Finset.univ.filter P).card * 2 ^ (q.eval (enc N).length - q.eval (enc m).length) ≤
          (Finset.univ.filter (fun r : Fin (q.eval (enc N).length) → Bool =>
            IsFactorizationOutput N (F (enc N ++ List.ofFn r)))).card := by
        rw [← card_filter_prefix hk_le P]
        exact Finset.card_le_card hsub
      have hcore_m : (2 / 3 : ℚ) * 2 ^ (q.eval (enc m).length) ≤
          ((Finset.univ.filter P).card : ℚ) := hfspec m hm9 hodd hmp
      have hpow_split :
          (2 : ℚ) ^ (q.eval (enc N).length) =
            (2 : ℚ) ^ (q.eval (enc m).length) *
              (2 : ℚ) ^ (q.eval (enc N).length - q.eval (enc m).length) := by
        rw [← pow_add, Nat.add_sub_cancel' hk_le]
      have hdiff_nn :
          (0 : ℚ) ≤ (2 : ℚ) ^ (q.eval (enc N).length - q.eval (enc m).length) := by positivity
      calc
        (2 / 3 : ℚ) * 2 ^ (q.eval (enc N).length)
            = ((2 / 3 : ℚ) * 2 ^ (q.eval (enc m).length)) *
                (2 : ℚ) ^ (q.eval (enc N).length - q.eval (enc m).length) := by
              rw [hpow_split]; ring
        _ ≤ ((Finset.univ.filter P).card : ℚ) *
              (2 : ℚ) ^ (q.eval (enc N).length - q.eval (enc m).length) :=
              mul_le_mul_of_nonneg_right hcore_m hdiff_nn
        _ ≤ ((Finset.univ.filter (fun r : Fin (q.eval (enc N).length) → Bool =>
              IsFactorizationOutput N (F (enc N ++ List.ofFn r)))).card : ℚ) := by
              exact_mod_cast hcard_le

end OMA.R_wpc_factoring_in_p_R2
