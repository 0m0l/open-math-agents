-- Credit: @Qwer2077
import OMAReductions.R_oeis_a236439_R1

/-!
# Proof of oeis-a236439.R1.H1

Shows that for every `3 < n ≤ 1000`, there exist `k, m : ℕ` with `0 < k`, `k + 2 < n`,
`2 * m = 2 * k + Nat.totient (n - k)`, and `(q m ^ 2 + r m ^ 2).Prime`.

All 997 values of `n` are covered using only 22 distinct indices `m ≤ 559` (largest prime
152 bits). The partition values `pt m` and `q m` for `m ≤ 559` are certified simultaneously
via 80-bit-lane packed GMP `Nat` dynamic programming (44,800 bits = 5.6 KB per table), the
22 primes are certified via a 60-node recursive Lucas/Pratt primality DAG, and the 997
witnesses `k` are verified via trial-division `Nat.totient` over primes `≤ 31`.
-/

namespace OMAProofA236439

open OMA.S_oeis_a236439

private def pRec : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    if k + 1 ≤ n + 1 then pRec (n + 1) k + pRec (n - k) (k + 1) else pRec (n + 1) k

private def qRec : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    if k + 1 ≤ n + 1 then qRec (n + 1) k + qRec (n - k) k else qRec (n + 1) k

private lemma part_le_sum {n : ℕ} (π : Nat.Partition n) {x : ℕ} (hx : x ∈ π.parts) : x ≤ n := by
  calc x ≤ π.parts.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx
    _ = n := π.parts_sum

private lemma card_pBnd (n k : ℕ) :
    Fintype.card {π : Nat.Partition n // ∀ x ∈ π.parts, x ≤ k} = pRec n k := by
  classical
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [pRec]
      have : Unique {π : Nat.Partition 0 // ∀ x ∈ π.parts, x ≤ 0} :=
        { default := ⟨⟨0, by simp, by simp⟩, by simp⟩
          uniq := fun ⟨π, _⟩ => by
            apply Subtype.ext; ext1
            exact Multiset.eq_zero_of_forall_notMem fun x hx =>
              (π.parts_pos hx).ne' (Nat.eq_zero_of_le_zero (part_le_sum π hx)) }
      exact Fintype.card_unique
    | succ m =>
      simp only [pRec]
      refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨π, hle⟩ => ?_⟩
      have hne : π.parts ≠ 0 := by intro h0; have := π.parts_sum; simp [h0] at this
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos := π.parts_pos hx
      have hx0 := hle x hx
      omega
  | succ k ihk =>
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      cases n with
      | zero =>
        simp only [pRec]
        have : Unique {π : Nat.Partition 0 // ∀ x ∈ π.parts, x ≤ k + 1} :=
          { default := ⟨⟨0, by simp, by simp⟩, by simp⟩
            uniq := fun ⟨π, _⟩ => by
              apply Subtype.ext; ext1
              exact Multiset.eq_zero_of_forall_notMem fun x hx =>
                (π.parts_pos hx).ne' (Nat.eq_zero_of_le_zero (part_le_sum π hx)) }
        exact Fintype.card_unique
      | succ m =>
        simp only [pRec]
        split_ifs with hle_km
        · let e : {π : Nat.Partition (m + 1) // ∀ x ∈ π.parts, x ≤ k + 1} ≃
              {π : Nat.Partition (m + 1) // ∀ x ∈ π.parts, x ≤ k} ⊕
              {π : Nat.Partition (m - k) // ∀ x ∈ π.parts, x ≤ k + 1} :=
            { toFun := fun ⟨π, hle⟩ =>
                if hm : k + 1 ∈ π.parts then
                  Sum.inr ⟨⟨π.parts.erase (k + 1),
                    fun hx => π.parts_pos (Multiset.mem_of_mem_erase hx),
                    by
                      have hs := Multiset.sum_cons (k + 1) (π.parts.erase (k + 1))
                      rw [Multiset.cons_erase hm, π.parts_sum] at hs
                      omega⟩,
                    fun x hx => hle x (Multiset.mem_of_mem_erase hx)⟩
                else
                  Sum.inl ⟨π, fun x hx => by
                    have := hle x hx
                    have hne : x ≠ k + 1 := fun heq => hm (heq ▸ hx)
                    omega⟩
              invFun := fun s => match s with
                | Sum.inl ⟨π, hle⟩ => ⟨π, fun x hx => Nat.le_succ_of_le (hle x hx)⟩
                | Sum.inr ⟨π, hle⟩ =>
                  ⟨⟨(k + 1) ::ₘ π.parts,
                    fun hx => by
                      rcases Multiset.mem_cons.mp hx with rfl | hx'
                      · omega
                      · exact π.parts_pos hx',
                    by rw [Multiset.sum_cons, π.parts_sum]; omega⟩,
                    fun x hx => by
                      rcases Multiset.mem_cons.mp hx with rfl | hx'
                      · exact le_refl _
                      · exact hle x hx'⟩
              left_inv := fun ⟨π, hle⟩ => by
                dsimp only
                split_ifs with hm
                · apply Subtype.ext; ext1; exact Multiset.cons_erase hm
                · rfl
              right_inv := fun s => match s with
                | Sum.inl ⟨π, hle⟩ => by
                  dsimp only
                  have hnm : k + 1 ∉ π.parts := fun hm => by have := hle (k + 1) hm; omega
                  simp [hnm]
                | Sum.inr ⟨π, hle⟩ => by
                  dsimp only
                  have hm : k + 1 ∈ (k + 1) ::ₘ π.parts := Multiset.mem_cons_self _ _
                  rw [dif_pos hm]
                  apply congrArg Sum.inr
                  apply Subtype.ext; ext1
                  exact Multiset.erase_cons_head (k + 1) π.parts }
          rw [Fintype.card_congr e, Fintype.card_sum, ihk (m + 1), ihn (m - k) (by omega)]
        · let e : {π : Nat.Partition (m + 1) // ∀ x ∈ π.parts, x ≤ k + 1} ≃
              {π : Nat.Partition (m + 1) // ∀ x ∈ π.parts, x ≤ k} :=
            { toFun := fun ⟨π, hle⟩ => ⟨π, fun x hx => by
                have := part_le_sum π hx; omega⟩
              invFun := fun ⟨π, hle⟩ => ⟨π, fun x hx => Nat.le_succ_of_le (hle x hx)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr e, ihk (m + 1)]

private lemma card_qBnd (n k : ℕ) :
    Fintype.card {π : Nat.Partition n // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k} = qRec n k := by
  classical
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [qRec]
      have : Unique {π : Nat.Partition 0 // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ 0} :=
        { default := ⟨⟨0, by simp, by simp⟩, by simp, by simp⟩
          uniq := fun ⟨π, _⟩ => by
            apply Subtype.ext; ext1
            exact Multiset.eq_zero_of_forall_notMem fun x hx =>
              (π.parts_pos hx).ne' (Nat.eq_zero_of_le_zero (part_le_sum π hx)) }
      exact Fintype.card_unique
    | succ m =>
      simp only [qRec]
      refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨π, _, hle⟩ => ?_⟩
      have hne : π.parts ≠ 0 := by intro h0; have := π.parts_sum; simp [h0] at this
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos := π.parts_pos hx
      have hx0 := hle x hx
      omega
  | succ k ihk =>
    cases n with
    | zero =>
      simp only [qRec]
      have : Unique {π : Nat.Partition 0 // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k + 1} :=
        { default := ⟨⟨0, by simp, by simp⟩, by simp, by simp⟩
          uniq := fun ⟨π, _⟩ => by
            apply Subtype.ext; ext1
            exact Multiset.eq_zero_of_forall_notMem fun x hx =>
              (π.parts_pos hx).ne' (Nat.eq_zero_of_le_zero (part_le_sum π hx)) }
      exact Fintype.card_unique
    | succ m =>
      simp only [qRec]
      split_ifs with hle_km
      · let e : {π : Nat.Partition (m + 1) // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k + 1} ≃
            {π : Nat.Partition (m + 1) // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k} ⊕
            {π : Nat.Partition (m - k) // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k} :=
          { toFun := fun ⟨π, hnd, hle⟩ =>
              if hm : k + 1 ∈ π.parts then
                Sum.inr ⟨⟨π.parts.erase (k + 1),
                  fun hx => π.parts_pos (Multiset.mem_of_mem_erase hx),
                  by
                    have hs := Multiset.sum_cons (k + 1) (π.parts.erase (k + 1))
                    rw [Multiset.cons_erase hm, π.parts_sum] at hs
                    omega⟩,
                  hnd.erase _,
                  fun x hx => by
                    have hle' := hle x (Multiset.mem_of_mem_erase hx)
                    have hne : x ≠ k + 1 := by
                      intro heq; subst heq
                      have hnd' := hnd
                      rw [← Multiset.cons_erase hm, Multiset.nodup_cons] at hnd'
                      exact hnd'.1 hx
                    omega⟩
              else
                Sum.inl ⟨π, hnd, fun x hx => by
                  have := hle x hx
                  have hne : x ≠ k + 1 := fun heq => hm (heq ▸ hx)
                  omega⟩
            invFun := fun s => match s with
              | Sum.inl ⟨π, hnd, hle⟩ => ⟨π, hnd, fun x hx => Nat.le_succ_of_le (hle x hx)⟩
              | Sum.inr ⟨π, hnd, hle⟩ =>
                ⟨⟨(k + 1) ::ₘ π.parts,
                  fun hx => by
                    rcases Multiset.mem_cons.mp hx with rfl | hx'
                    · omega
                    · exact π.parts_pos hx',
                  by rw [Multiset.sum_cons, π.parts_sum]; omega⟩,
                  Multiset.nodup_cons.mpr ⟨fun hm => by have := hle (k + 1) hm; omega, hnd⟩,
                  fun x hx => by
                    rcases Multiset.mem_cons.mp hx with rfl | hx'
                    · exact le_refl _
                    · exact Nat.le_succ_of_le (hle x hx')⟩
            left_inv := fun ⟨π, hnd, hle⟩ => by
              dsimp only
              split_ifs with hm
              · apply Subtype.ext; ext1; exact Multiset.cons_erase hm
              · rfl
            right_inv := fun s => match s with
              | Sum.inl ⟨π, hnd, hle⟩ => by
                dsimp only
                have hnm : k + 1 ∉ π.parts := fun hm => by have := hle (k + 1) hm; omega
                simp [hnm]
              | Sum.inr ⟨π, hnd, hle⟩ => by
                dsimp only
                have hm : k + 1 ∈ (k + 1) ::ₘ π.parts := Multiset.mem_cons_self _ _
                rw [dif_pos hm]
                apply congrArg Sum.inr
                apply Subtype.ext; ext1
                exact Multiset.erase_cons_head (k + 1) π.parts }
        rw [Fintype.card_congr e, Fintype.card_sum, ihk (m + 1), ihk (m - k)]
      · let e : {π : Nat.Partition (m + 1) // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k + 1} ≃
            {π : Nat.Partition (m + 1) // π.parts.Nodup ∧ ∀ x ∈ π.parts, x ≤ k} :=
          { toFun := fun ⟨π, hnd, hle⟩ => ⟨π, hnd, fun x hx => by
              have := part_le_sum π hx; omega⟩
            invFun := fun ⟨π, hnd, hle⟩ => ⟨π, hnd, fun x hx => Nat.le_succ_of_le (hle x hx)⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        rw [Fintype.card_congr e, ihk (m + 1)]

private lemma pt_eq_pRec (n : ℕ) : pt n = pRec n n := by
  classical
  rw [← card_pBnd n n]
  unfold pt
  refine Fintype.card_congr
    { toFun := fun π => ⟨π, fun x hx => part_le_sum π hx⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma q_eq_qRec (n : ℕ) : q n = qRec n n := by
  classical
  rw [← card_qBnd n n]
  unfold q
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨π, hπ⟩ => ⟨π, (Finset.mem_filter.mp hπ).2, fun x hx => part_le_sum π hx⟩
      invFun := fun ⟨π, hnd, _⟩ => ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }



private lemma pRec_eq_of_le : ∀ {n k : ℕ}, n ≤ k → pRec n k = pRec n n
  | 0, k, _ => by simp [pRec]
  | n + 1, k, h => by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le h with heq | hlt
      · rw [heq]
      · conv_lhs => simp only [pRec, if_neg (by omega : ¬ k + 1 ≤ n + 1)]
        exact ih (by omega)

private lemma qRec_eq_of_le : ∀ {n k : ℕ}, n ≤ k → qRec n k = qRec n n
  | 0, k, _ => by simp [qRec]
  | n + 1, k, h => by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le h with heq | hlt
      · rw [heq]
      · conv_lhs => simp only [qRec, if_neg (by omega : ¬ k + 1 ≤ n + 1)]
        exact ih (by omega)

-- Packed-Nat GMP DP: 560 lanes of 80 bits (bit 79 is guard bit; p(559) < 2^76 < 2^79)
private def W : ℕ := 80
private def B : ℕ := 2 ^ 80
private def NMAX : ℕ := 560
private def capRow : ℕ := (1 <<< (NMAX * W)) - 1
private def maskW : ℕ := (1 <<< W) - 1
private def lane (r i : ℕ) : ℕ := (r >>> (i * W)) &&& maskW

private lemma lane_eq (r i : ℕ) : lane r i = (r / B ^ i) % B := by
  unfold lane maskW B W
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul,
    Nat.and_two_pow_sub_one_eq_mod, ← pow_mul, mul_comm]

private def mkHiMask : ℕ → ℕ
  | 0 => 0
  | k + 1 => mkHiMask k ||| (1 <<< (k * W + 79))

private lemma mkHiMask_testBit :
    ∀ (k j : ℕ), j < k → (mkHiMask k).testBit (j * W + 79) = true
  | 0, _, hj => by omega
  | k + 1, j, hj => by
    simp only [mkHiMask, Nat.testBit_or, Bool.or_eq_true]
    by_cases hjk : j < k
    · left; exact mkHiMask_testBit k j hjk
    · right
      have : j = k := by omega
      subst this
      rw [Nat.testBit_shiftLeft]
      simp

private def hiMask : ℕ := mkHiMask NMAX

private lemma lane_lt_half {r i : ℕ} (hi : i < NMAX) (h0 : r &&& hiMask = 0) :
    lane r i < 2 ^ 79 := by
  have htb : r.testBit (i * W + 79) = false := by
    have := congrArg (fun x => x.testBit (i * W + 79)) h0
    rw [Nat.testBit_and, Nat.zero_testBit, hiMask, mkHiMask_testBit NMAX i hi, Bool.and_true] at this
    exact this
  have hlt : lane r i < 2 ^ 80 := by
    rw [lane_eq]; exact Nat.mod_lt _ (by unfold B; positivity)
  have hltb : (lane r i).testBit 79 = false := by
    unfold lane maskW
    rw [Nat.testBit_and, Nat.testBit_shiftRight, htb, Bool.false_and]
  by_contra hge; push Not at hge
  have hdiv : lane r i / 2 ^ 79 = 1 := by
    have h1 : 1 ≤ lane r i / 2 ^ 79 :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge)
    have h2 : lane r i / 2 ^ 79 < 2 := Nat.div_lt_of_lt_mul (by
      have : 2 * 2 ^ 79 = 2 ^ 80 := by rw [← pow_succ']
      omega)
    omega
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at hltb
  simp at hltb

private lemma lane_div_B (a i : ℕ) : lane (a / B) i = lane a (i + 1) := by
  rw [lane_eq, lane_eq, Nat.div_div_eq_div_mul, ← pow_succ']

private lemma lane_add_no_carry :
    ∀ (i a b : ℕ), (∀ j ≤ i, lane a j + lane b j < B) →
      lane (a + b) i = lane a i + lane b i
  | 0, a, b, h => by
    have h0 := h 0 le_rfl
    simp only [lane_eq, pow_zero, Nat.div_one] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | i + 1, a, b, h => by
    have h0 := h 0 (Nat.zero_le _)
    simp only [lane_eq, pow_zero, Nat.div_one] at h0
    have hBpos : 0 < B := by unfold B; positivity
    have hdiv : (a + b) / B = a / B + b / B := by
      have ha := Nat.div_add_mod a B
      have hb := Nat.div_add_mod b B
      have hsum : a + b = B * (a / B + b / B) + (a % B + b % B) := by linarith
      rw [hsum, Nat.mul_add_div hBpos, Nat.div_eq_of_lt h0, add_zero]
    rw [← lane_div_B, hdiv, ← lane_div_B a, ← lane_div_B b]
    apply lane_add_no_carry i (a / B) (b / B)
    intro j hj
    rw [lane_div_B, lane_div_B]
    exact h (j + 1) (by omega)

private lemma lane_shift (b k i : ℕ) :
    lane (b <<< (k * W)) i = if k ≤ i then lane b (i - k) else 0 := by
  rw [lane_eq, Nat.shiftLeft_eq,
    show 2 ^ (k * W) = B ^ k by unfold B W; rw [← pow_mul, mul_comm]]
  have hBpos : 0 < B := by unfold B; positivity
  split_ifs with hki
  · rw [lane_eq,
      show B ^ i = B ^ k * B ^ (i - k) by rw [← pow_add, Nat.add_sub_cancel' hki],
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (pow_pos hBpos k)]
  · have hkgt : 1 ≤ k - i := by omega
    rw [show B ^ k = B ^ i * B ^ (k - i) by rw [← pow_add, Nat.add_sub_cancel' (by omega)],
      ← mul_assoc, mul_comm b (B ^ i), mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hBpos i),
      show B ^ (k - i) = B ^ (k - i - 1) * B by rw [← pow_succ, Nat.sub_add_cancel hkgt],
      ← mul_assoc, Nat.mul_mod_left]

private lemma lane_and_cap {x i : ℕ} (hi : i < NMAX) : lane (x &&& capRow) i = lane x i := by
  apply Nat.eq_of_testBit_eq; intro t
  unfold lane maskW capRow
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one]
  by_cases ht : t < W
  · have : i * W + t < NMAX * W := by
      have h1 : (i + 1) * W ≤ NMAX * W := Nat.mul_le_mul_right W hi
      rw [add_mul, one_mul] at h1; omega
    simp [ht, this]
  · simp [ht]

private lemma lane_one (i : ℕ) : lane 1 i = if i = 0 then 1 else 0 := by
  cases i with
  | zero =>
    rw [lane_eq, pow_zero, Nat.div_one]
    have : 1 < B := by unfold B; omega
    simp [Nat.mod_eq_of_lt this]
  | succ j =>
    rw [lane_eq]
    have h1 : 1 < B ^ (j + 1) := by
      have hB : 2 ≤ B := by unfold B; omega
      exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) B)
    simp [Nat.div_eq_of_lt h1]

private def checkQTable (hm cr : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, r => (r &&& hm == 0, r)
  | rem + 1, k, r =>
    if r &&& hm == 0 then
      checkQTable hm cr rem (k + 1) ((r + (r <<< ((k + 1) * W))) &&& cr)
    else (false, 0)

private lemma checkQTable_sound :
    ∀ (rem k r : ℕ),
      (∀ n < NMAX, lane r n = qRec n k) →
      (checkQTable hiMask capRow rem k r).1 = true →
      ∀ n < NMAX, lane (checkQTable hiMask capRow rem k r).2 n = qRec n (k + rem)
  | 0, k, r, hr, _, n, hn => by simpa [checkQTable] using hr n hn
  | rem + 1, k, r, hr, hc, n, hn => by
    simp only [checkQTable] at hc ⊢
    split_ifs at hc ⊢ with h0
    · have h0' : r &&& hiMask = 0 := beq_iff_eq.mp h0
      have hr' : ∀ m < NMAX, lane ((r + (r <<< ((k + 1) * W))) &&& capRow) m = qRec m (k + 1) := by
        intro m hm
        rw [lane_and_cap hm, lane_add_no_carry]
        · rw [lane_shift, hr m hm]
          cases m with
          | zero => simp [qRec]
          | succ m' =>
            simp only [qRec]
            split_ifs with hle
            · rw [hr (m' + 1 - (k + 1)) (by omega), show m' + 1 - (k + 1) = m' - k by omega]
            · simp
        · intro j hj
          have h1 : lane r j < 2 ^ 79 := lane_lt_half (by omega) h0'
          have h2 : lane (r <<< ((k + 1) * W)) j < 2 ^ 79 := by
            rw [lane_shift]; split_ifs with hle
            · exact lane_lt_half (by omega) h0'
            · positivity
          have : 2 ^ 79 + 2 ^ 79 = B := by unfold B; rw [← two_mul, ← pow_succ']
          omega
      have := checkQTable_sound rem (k + 1) _ hr' hc n hn
      rwa [show k + 1 + rem = k + (rem + 1) by omega] at this

private def doubleAdd (cr : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r
  | fuel + 1, sh, r =>
    if NMAX * W ≤ sh then r
    else doubleAdd cr fuel (sh + sh) ((r + (r <<< sh)) &&& cr)

private def checkPTable (hm cr : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, r => (r &&& hm == 0, r)
  | rem + 1, k, r =>
    let r' := doubleAdd cr 10 ((k + 1) * W) r
    if (r &&& hm == 0) && (r' &&& hm == 0) &&
       (r' == (r + (r' <<< ((k + 1) * W))) &&& cr) then
      checkPTable hm cr rem (k + 1) r'
    else (false, 0)

private lemma checkPTable_sound :
    ∀ (rem k r : ℕ),
      (∀ n < NMAX, lane r n = pRec n k) →
      (checkPTable hiMask capRow rem k r).1 = true →
      ∀ n < NMAX, lane (checkPTable hiMask capRow rem k r).2 n = pRec n (k + rem)
  | 0, k, r, hr, _, n, hn => by simpa [checkPTable] using hr n hn
  | rem + 1, k, r, hr, hc, n, hn => by
    simp only [checkPTable] at hc ⊢
    split_ifs at hc ⊢ with hok
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨h0, h0'⟩, heq⟩ := hok
      set r' := doubleAdd capRow 10 ((k + 1) * W) r
      have hr' : ∀ m, m < NMAX → lane r' m = pRec m (k + 1) := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          intro hm
          conv_lhs => rw [heq]
          rw [lane_and_cap hm, lane_add_no_carry]
          · rw [lane_shift, hr m hm]
            cases m with
            | zero => simp [pRec]
            | succ m' =>
              simp only [pRec]
              split_ifs with hle
              · rw [ihm (m' + 1 - (k + 1)) (by omega) (by omega),
                  show m' + 1 - (k + 1) = m' - k by omega]
              · simp
          · intro j hj
            have h1 : lane r j < 2 ^ 79 := lane_lt_half (by omega) h0
            have h2 : lane (r' <<< ((k + 1) * W)) j < 2 ^ 79 := by
              rw [lane_shift]; split_ifs with hle
              · exact lane_lt_half (by omega) h0'
              · positivity
            have : 2 ^ 79 + 2 ^ 79 = B := by unfold B; rw [← two_mul, ← pow_succ']
            omega
      have := checkPTable_sound rem (k + 1) r' hr' hc n hn
      rwa [show k + 1 + rem = k + (rem + 1) by omega] at this

-- Recursive Lucas/Pratt primality DAG verifier
private def trialDiv : ℕ → ℕ → ℕ → Bool
  | 0, m, d => decide (m < d * d)
  | fuel + 1, m, d =>
    if m < d * d then true
    else if m % d = 0 then false
    else trialDiv fuel m (d + 1)

private lemma trialDiv_sound : ∀ (fuel m d : ℕ), trialDiv fuel m d = true →
    ∀ k, d ≤ k → k * k ≤ m → m % k ≠ 0
  | 0, m, d, h, k, hdk, hk2 => by
    simp only [trialDiv, decide_eq_true_eq] at h
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | fuel + 1, m, d, h, k, hdk, hk2 => by
    unfold trialDiv at h
    split_ifs at h with hlt hmod
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · by_cases hkd : k = d
      · subst hkd; exact hmod
      · exact trialDiv_sound fuel m (d + 1) h k (by omega) hk2

private lemma trialDiv_of_prime : ∀ (fuel m d : ℕ), m.Prime → 2 ≤ d →
    m < (d + fuel) * (d + fuel) → trialDiv fuel m d = true
  | 0, m, d, _, _, hlt => by simpa [trialDiv] using hlt
  | fuel + 1, m, d, hm, hd2, hlt => by
    unfold trialDiv
    split_ifs with h1 h2
    · rfl
    · exfalso
      rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with rfl | rfl
      · omega
      · nlinarith
    · exact trialDiv_of_prime fuel m (d + 1) hm (by omega) (by
        rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hlt)

private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && trialDiv 500 m 2

private lemma isPrimeB_sound {m : ℕ} (h : isPrimeB m = true) : m.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hm2, htd⟩
  refine ⟨by rw [Nat.isUnit_iff]; omega, fun a b hab => ?_⟩
  by_cases ha : a ≤ 1
  · left; rw [Nat.isUnit_iff]
    have : a ≠ 0 := fun h0 => by subst h0; simp at hab; omega
    omega
  · by_cases hb : b ≤ 1
    · right; rw [Nat.isUnit_iff]
      have : b ≠ 0 := fun h0 => by subst h0; simp at hab; omega
      omega
    · exfalso
      have hmin_sq : min a b * min a b ≤ m := by
        by_cases hle : a ≤ b
        · rw [min_eq_left hle]; calc a * a ≤ a * b := Nat.mul_le_mul_left a hle
            _ = m := hab.symm
        · rw [min_eq_right (Nat.le_of_not_le hle)]
          calc b * b ≤ a * b := Nat.mul_le_mul_right b (Nat.le_of_not_le hle)
            _ = m := hab.symm
      have hdiv : min a b ∣ m := by
        rw [hab]
        by_cases hle : a ≤ b
        · rw [min_eq_left hle]; exact dvd_mul_right a b
        · rw [min_eq_right (Nat.le_of_not_le hle)]; exact dvd_mul_left b a
      exact trialDiv_sound 500 m 2 htd (min a b) (by omega) hmin_sq (Nat.mod_eq_zero_of_dvd hdiv)

private lemma isPrimeB_of_prime {m : ℕ} (hm : m.Prime) (hmlt : m < 250000) : isPrimeB m = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hm.two_le, trialDiv_of_prime 500 m 2 hm (by omega) (by omega)⟩

private lemma isPrimeB_iff {m : ℕ} (hm : m < 250000) : isPrimeB m = true ↔ m.Prime :=
  ⟨isPrimeB_sound, fun h => isPrimeB_of_prime h hm⟩

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma powModAux_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel →
    powModAux fuel a e m = (a ^ e) % m
  | 0, a, e, m, hlt => by
    have he : e = 0 := by simp at hlt; omega
    subst he; simp [powModAux]
  | fuel + 1, a, e, m, hlt => by
    unfold powModAux
    split_ifs with h0 hev
    · subst h0; simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModAux_eq fuel a (e / 2) m hhalf]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      rw [Nat.mul_mod]
    · have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModAux_eq fuel a (e / 2) m hhalf]
      have he : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [he, pow_succ, pow_add]
      rw [Nat.mul_mod, Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)) a m, Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m, Nat.mod_mod]

private def powMod (a e m : ℕ) : ℕ := powModAux 160 a e m

private lemma powMod_eq {a e m : ℕ} (he : e < 2 ^ 160) : powMod a e m = (a ^ e) % m :=
  powModAux_eq 160 a e m he

private def facProd (fs : List (ℕ × ℕ)) : ℕ :=
  fs.foldl (fun acc x => acc * x.1 ^ x.2) 1

private lemma facProd_eq (fs : List (ℕ × ℕ)) :
    facProd fs = (fs.map (fun x => x.1 ^ x.2)).prod := by
  have aux : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      l.foldl (fun acc x => acc * x.1 ^ x.2) init = init * (l.map (fun x => x.1 ^ x.2)).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]
  simpa [facProd] using aux fs 1

private lemma prime_dvd_facProd {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hall : ∀ x ∈ fs, x.1.Prime) (hdvd : q ∣ (fs.map (fun x => x.1 ^ x.2)).prod) :
    ∃ x ∈ fs, q = x.1 := by
  induction fs with
  | nil =>
    simp at hdvd
    exact absurd hdvd hq.ne_one
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h1
      have hxp : x.1.Prime := hall x (List.mem_cons_self)
      rcases hxp.eq_one_or_self_of_dvd q hqx with hq1 | heq
      · exact absurd hq1 hq.ne_one
      · exact ⟨x, List.mem_cons_self, heq⟩
    · obtain ⟨y, hy, heq⟩ := ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) h2
      exact ⟨y, List.mem_cons_of_mem _ hy, heq⟩


private def checkLucas (known : List ℕ) (N a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (3 ≤ N) && decide (N < 2 ^ 160) &&
  decide (facProd fs = N - 1) &&
  decide (powMod a (N - 1) N = 1) &&
  fs.all (fun x => (isPrimeB x.1 || decide (x.1 ∈ known)) && decide (powMod a ((N - 1) / x.1) N ≠ 1))

private lemma checkLucas_sound {known : List ℕ} (hknown : ∀ p ∈ known, p.Prime)
    {N a : ℕ} {fs : List (ℕ × ℕ)}
    (hc : checkLucas known N a fs = true) : N.Prime := by
  unfold checkLucas at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨hN3, hNlt⟩, hfac⟩, hpow1⟩, hall⟩
  rw [facProd_eq] at hfac
  have : NeZero N := ⟨by omega⟩
  have ha_pow : (a : ZMod N) ^ (N - 1) = 1 := by
    have hm : a ^ (N - 1) % N = 1 := by rw [← powMod_eq (by omega)]; exact hpow1
    have hpos : 1 ≤ a ^ (N - 1) := by
      by_contra h0; push Not at h0
      have : a ^ (N - 1) = 0 := by omega
      rw [this] at hm; simp at hm
    have hdvd : N ∣ a ^ (N - 1) - 1 := by
      have hdm : N * (a ^ (N - 1) / N) + a ^ (N - 1) % N = a ^ (N - 1) := Nat.div_add_mod _ _
      rw [hm] at hdm
      exact ⟨a ^ (N - 1) / N, by omega⟩
    have hcast : ((a ^ (N - 1) - 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have hisu : IsUnit (a : ZMod N) := by
    refine ⟨⟨(a : ZMod N), (a : ZMod N) ^ (N - 2), ?_, ?_⟩, rfl⟩
    · rw [← pow_succ', show N - 2 + 1 = N - 1 by omega, ha_pow]
    · rw [← pow_succ, show N - 2 + 1 = N - 1 by omega, ha_pow]
  obtain ⟨u, hu⟩ := hisu
  have hu_pow : u ^ (N - 1) = 1 := by
    apply Units.ext
    simpa [hu] using ha_pow
  have hord_dvd : orderOf u ∣ N - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = N - 1 := by
    by_contra hne
    have hlt : orderOf u < N - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    have hord_pos : 0 < orderOf u := orderOf_pos u
    set m := (N - 1) / orderOf u
    have hm_mul : orderOf u * m = N - 1 := Nat.mul_div_cancel' hord_dvd
    have hm_gt1 : 1 < m := by
      by_contra hle; push Not at hle
      have : orderOf u * m ≤ orderOf u * 1 := Nat.mul_le_mul_left _ hle
      omega
    set q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hqN : q ∣ N - 1 := hqm.trans ⟨orderOf u, by rw [← hm_mul, mul_comm]⟩
    have hfs_p : ∀ x ∈ fs, x.1.Prime := fun x hx => by
      rcases Bool.or_eq_true_iff.mp (hall x hx).1 with hsm | hkn
      · exact isPrimeB_sound hsm
      · exact hknown x.1 (decide_eq_true_eq.mp hkn)
    obtain ⟨x, hx, hqx⟩ := prime_dvd_facProd hq hfs_p (by rwa [hfac])
    have hq_ne : powMod a ((N - 1) / x.1) N ≠ 1 := (hall x hx).2
    rw [← hqx] at hq_ne
    have hord_div : orderOf u ∣ (N - 1) / q := by
      rcases hqm with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have : orderOf u * t * q = N - 1 := by rw [← hm_mul, ht]; ring
      exact (Nat.div_eq_of_eq_mul_left hq.pos this.symm)
    have huq : u ^ ((N - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_div
    have haq : (a : ZMod N) ^ ((N - 1) / q) = 1 := by
      have := congrArg Units.val huq
      simpa [hu] using this
    have hmod_eq : a ^ ((N - 1) / q) % N = 1 % N := by
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      exact haq
    rw [Nat.mod_eq_of_lt (by omega : 1 < N), ← powMod_eq (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at hmod_eq
    exact hq_ne hmod_eq
  have hdvd_tot : N - 1 ∣ N.totient := by
    rw [← hord_eq, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have htot_ge : N - 1 ≤ N.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_tot
  by_contra hnp
  set d := N.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ N := Nat.minFac_dvd N
  have hd_lt : d < N := by
    have hsq : d ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
    have hd2 := hd_prime.two_le
    nlinarith
  have hsub : (Finset.range N).filter N.Coprime ⊆ ((Finset.range N).erase 0).erase d := by
    intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_, hy.1⟩
    · intro hyd; subst hyd
      have : d ∣ Nat.gcd N d := Nat.dvd_gcd hd_dvd (dvd_refl d)
      rw [hy.2.gcd_eq_one] at this
      exact hd_prime.ne_one (Nat.dvd_one.mp this)
    · intro hy0; subst hy0
      have : N = 1 := by simpa using hy.2
      omega
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hd_mem : d ∈ (Finset.range N).erase 0 :=
    Finset.mem_erase.mpr ⟨hd_prime.ne_zero, Finset.mem_range.mpr hd_lt⟩
  have hcard : ((Finset.range N).filter N.Coprime).card ≤ N - 2 := by
    calc ((Finset.range N).filter N.Coprime).card
        ≤ (((Finset.range N).erase 0).erase d).card := Finset.card_le_card hsub
      _ = ((Finset.range N).erase 0).card - 1 := Finset.card_erase_of_mem hd_mem
      _ = (Finset.range N).card - 1 - 1 := by rw [Finset.card_erase_of_mem h0_mem]
      _ = N - 2 := by rw [Finset.card_range]; omega
  rw [← Nat.totient_eq_card_coprime] at hcard
  omega


private def checkDAG : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool × List ℕ
  | [], acc => (true, acc)
  | (N, a, fs) :: rest, acc =>
    if checkLucas acc N a fs then checkDAG rest (N :: acc) else (false, [])

private lemma checkDAG_sound :
    ∀ (dag : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : List ℕ),
      (∀ p ∈ acc, p.Prime) →
      (checkDAG dag acc).1 = true →
      ∀ p ∈ (checkDAG dag acc).2, p.Prime
  | [], acc, hacc, _, p, hp => hacc p hp
  | (N, a, fs) :: rest, acc, hacc, hc, p, hp => by
    simp only [checkDAG] at hc hp ⊢
    split_ifs at hc hp ⊢ with hok
    · have hNp : N.Prime := checkLucas_sound hacc hok
      refine checkDAG_sound rest (N :: acc) ?_ hc p hp
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hNp
      · exact hacc x hx'

private def prattDAG0 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1335617, 3, [(2, 6), (41, 1), (509, 1)]),
  (5384840737, 5, [(2, 5), (3, 1), (11, 2), (499, 1), (929, 1)]),
  (1999007, 5, [(2, 1), (191, 1), (5233, 1)]),
  (76753872773, 2, [(2, 2), (29, 1), (331, 1), (1999007, 1)]),
  (462443, 2, [(2, 1), (59, 1), (3919, 1)]),
  (144765006493, 2, [(2, 2), (3, 1), (19, 1), (1373, 1), (462443, 1)]),
  (14132303, 5, [(2, 1), (2129, 1), (3319, 1)]),
  (7062477101221, 6, [(2, 2), (3, 1), (5, 1), (8329, 1), (14132303, 1)]),
  (1121839, 3, [(2, 1), (3, 1), (181, 1), (1033, 1)]),
  (1658291, 2, [(2, 1), (5, 1), (165829, 1)]),
  (416715155841377, 3, [(2, 5), (7, 1), (1121839, 1), (1658291, 1)]),
  (938850139, 3, [(2, 1), (3, 2), (1453, 1), (35897, 1)]),
  (1712462653537, 5, [(2, 5), (3, 1), (19, 1), (938850139, 1)]),
  (6685454199408449, 3, [(2, 6), (61, 1), (1712462653537, 1)]),
  (673273, 5, [(2, 3), (3, 4), (1039, 1)]),
  (188793289, 7, [(2, 3), (3, 3), (587, 1), (1489, 1)]),
  (1651914075147401413, 6, [(2, 2), (3, 2), (19, 2), (673273, 1), (188793289, 1)]),
  (185014376416508958257, 3, [(2, 4), (7, 1), (1651914075147401413, 1)]),
  (12289021, 7, [(2, 2), (3, 1), (5, 1), (31, 1), (6607, 1)]),
  (1155376961091127, 3, [(2, 1), (3, 2), (43, 1), (121469, 1), (12289021, 1)]),
  (4417708591443721926217, 5, [(2, 3), (3, 1), (313, 1), (509, 1), (1155376961091127, 1)]),
  (266297, 3, [(2, 3), (33287, 1)]),
  (35826053907521483974561, 11, [(2, 5), (3, 1), (5, 1), (71, 1), (1583, 1), (21739, 1), (114713, 1), (266297, 1)]),
  (97043209, 22, [(2, 3), (3, 1), (17, 1), (237851, 1)]),
  (46700393, 3, [(2, 3), (71, 1), (82219, 1)]),
  (2500806045151, 3, [(2, 1), (3, 2), (5, 2), (7, 1), (17, 1), (46700393, 1)]),
  (1148391305226501730673189, 2, [(2, 2), (7, 1), (13, 2), (97043209, 1), (2500806045151, 1)]),
  (154949898689, 3, [(2, 6), (13, 1), (43, 1), (193, 1), (22441, 1)]),
  (11156392705609, 11, [(2, 3), (3, 2), (154949898689, 1)]),
  (7919659376846651994782153, 3, [(2, 3), (7, 1), (17, 1), (79, 2), (163, 1), (733, 1), (11156392705609, 1)])
]
private def prattDAG1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1037479, 3, [(2, 1), (3, 1), (13, 1), (47, 1), (283, 1)]),
  (662825333, 2, [(2, 2), (13, 1), (2837, 1), (4493, 1)]),
  (2619311234816553052861, 2, [(2, 2), (3, 2), (5, 1), (7, 1), (3023, 1), (1037479, 1), (662825333, 1)]),
  (45637286414212851928793924513, 3, [(2, 5), (7, 1), (77783, 1), (2619311234816553052861, 1)]),
  (4180652347, 3, [(2, 1), (3, 1), (13, 1), (19, 1), (577, 1), (4889, 1)]),
  (174280033, 5, [(2, 5), (3, 3), (43, 1), (4691, 1)]),
  (132545193497491, 11, [(2, 1), (3, 1), (5, 1), (101, 1), (251, 1), (174280033, 1)]),
  (90688746842918317111, 7, [(2, 1), (3, 1), (5, 1), (22807, 1), (132545193497491, 1)]),
  (74311071977725719340840912265333, 2, [(2, 2), (7, 2), (4180652347, 1), (90688746842918317111, 1)]),
  (766187, 2, [(2, 1), (101, 1), (3793, 1)]),
  (7575077, 2, [(2, 2), (647, 1), (2927, 1)]),
  (45450463, 3, [(2, 1), (3, 1), (7575077, 1)]),
  (308569, 11, [(2, 3), (3, 1), (13, 1), (23, 1), (43, 1)]),
  (516684596327, 5, [(2, 1), (577, 1), (1451, 1), (308569, 1)]),
  (1005468224452343, 5, [(2, 1), (7, 1), (139, 1), (516684596327, 1)]),
  (8131505940162348195350966548630789, 7, [(2, 2), (3, 2), (6451, 1), (766187, 1), (45450463, 1), (1005468224452343, 1)]),
  (762163759361, 3, [(2, 8), (5, 1), (199, 1), (317, 1), (9439, 1)]),
  (5287015337, 3, [(2, 3), (23, 1), (47, 1), (331, 1), (1847, 1)]),
  (21522804995086561, 7, [(2, 5), (3, 2), (5, 1), (11, 1), (257, 1), (5287015337, 1)]),
  (82380395678519487741083356650463, 3, [(2, 1), (3, 4), (31, 1), (762163759361, 1), (21522804995086561, 1)]),
  (4797834244316974966040694691322965121, 6, [(2, 7), (5, 1), (7, 1), (13, 1), (82380395678519487741083356650463, 1)]),
  (956237, 2, [(2, 2), (61, 1), (3919, 1)]),
  (4913009, 3, [(2, 4), (37, 1), (43, 1), (193, 1)]),
  (12637013, 2, [(2, 2), (43, 1), (73471, 1)]),
  (78248384497, 5, [(2, 4), (3, 2), (43, 1), (12637013, 1)]),
  (44132088856309, 2, [(2, 2), (3, 1), (47, 1), (78248384497, 1)]),
  (655517, 2, [(2, 2), (29, 1), (5651, 1)]),
  (9177239, 7, [(2, 1), (7, 1), (655517, 1)]),
  (3683679819939238237, 2, [(2, 2), (3, 1), (13, 1), (29, 1), (859, 1), (103289, 1), (9177239, 1)]),
  (3054987614502726757705805527622070029707091957, 2, [(2, 2), (956237, 1), (4913009, 1), (44132088856309, 1), (3683679819939238237, 1)])
]
private def prattDAG : List (ℕ × ℕ × List (ℕ × ℕ)) := prattDAG0 ++ prattDAG1

private def goodMs : List ℕ := [2, 3, 4, 13, 18, 23, 44, 52, 54, 67, 82, 93, 139, 155, 166, 185, 196, 249, 299, 333, 382, 559]

private def checkGoodMs (pRow qRow : ℕ) (known : List ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms =>
    let qm := lane qRow m
    let rm := lane pRow m - qm
    let v := qm * qm + rm * rm
    decide (m < NMAX) && (isPrimeB v || decide (v ∈ known)) && checkGoodMs pRow qRow known ms

private lemma checkGoodMs_sound {pRow qRow : ℕ} {known : List ℕ}
    (hp : ∀ m < NMAX, lane pRow m = pt m)
    (hq : ∀ m < NMAX, lane qRow m = q m)
    (hk : ∀ x ∈ known, x.Prime) :
    ∀ ms : List ℕ, checkGoodMs pRow qRow known ms = true →
      ∀ m ∈ ms, (q m ^ 2 + r m ^ 2).Prime
  | [], _, _, h => by cases h
  | m :: ms, hc, x, hx => by
    simp only [checkGoodMs, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases List.mem_cons.mp hx with hxm | hx'
    · rw [hxm]
      have hmlt : m < NMAX := hc.1.1
      have hvp : (lane qRow m * lane qRow m + (lane pRow m - lane qRow m) * (lane pRow m - lane qRow m)).Prime := by
        rcases Bool.or_eq_true_iff.mp hc.1.2 with hsm | hkn
        · exact isPrimeB_sound hsm
        · exact hk _ (decide_eq_true_eq.mp hkn)
      rw [hq m hmlt, hp m hmlt] at hvp
      simpa [sq, OMA.S_oeis_a236439.r] using hvp
    · exact checkGoodMs_sound hp hq hk ms hc.2 x hx'

set_option maxRecDepth 16384 in
private theorem all_goodMs_ok :
    (let hm := hiMask
     let cr := capRow
     let pr := checkPTable hm cr 559 0 1
     let qr := checkQTable hm cr 559 0 1
     let dr := checkDAG prattDAG []
     pr.1 && qr.1 && dr.1 && checkGoodMs pr.2 qr.2 dr.2 goodMs) = true := by
  decide +kernel

private theorem goodMs_prime {m : ℕ} (hm : m ∈ goodMs) : (q m ^ 2 + r m ^ 2).Prime := by
  have hok := all_goodMs_ok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  have hp0 : ∀ n < NMAX, lane 1 n = pRec n 0 := fun n _ => by
    rw [lane_one]; cases n <;> simp [pRec]
  have hq0 : ∀ n < NMAX, lane 1 n = qRec n 0 := fun n _ => by
    rw [lane_one]; cases n <;> simp [qRec]
  have hp : ∀ n < NMAX, lane (checkPTable hiMask capRow 559 0 1).2 n = pt n := fun n hn => by
    rw [checkPTable_sound 559 0 1 hp0 hok.1.1.1 n hn, zero_add, pt_eq_pRec]
    exact pRec_eq_of_le (by unfold NMAX at hn; omega)
  have hq : ∀ n < NMAX, lane (checkQTable hiMask capRow 559 0 1).2 n = q n := fun n hn => by
    rw [checkQTable_sound 559 0 1 hq0 hok.1.1.2 n hn, zero_add, q_eq_qRec]
    exact qRec_eq_of_le (by unfold NMAX at hn; omega)
  have hk : ∀ x ∈ (checkDAG prattDAG []).2, x.Prime :=
    checkDAG_sound prattDAG [] (fun _ h => by cases h) hok.1.2
  exact checkGoodMs_sound hp hq hk goodMs hok.2 m hm

-- Trial-division Nat.totient over primes <= 31 (exact for 1 <= x <= 1000)
private def primes31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def stripDiv (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, x, acc => x * acc
  | fuel + 1, x, acc =>
    if x % d == 0 then stripDiv d fuel (x / d) (acc * d) else acc

private def stripRem (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    if x % d == 0 then stripRem d fuel (x / d) else x

private theorem strip_spec {d : ℕ} (hd : d.Prime) :
    ∀ fuel x acc : ℕ, x < 2 ^ fuel → 0 < x →
      ∃ k : ℕ, x = d ^ k * stripRem d fuel x ∧ ¬ d ∣ stripRem d fuel x ∧
        0 < stripRem d fuel x ∧ stripDiv d fuel x acc = acc * d ^ k
  | 0, x, _, hlt, hpos => by omega
  | fuel + 1, x, acc, hlt, hpos => by
    simp only [stripRem, stripDiv]
    split_ifs with hdiv
    · have hdx : d ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      have hx2 : x / d < 2 ^ fuel := by
        have hm := Nat.mul_div_cancel' hdx
        have h2 := Nat.mul_le_mul_right (x / d) hd.two_le
        rw [pow_succ'] at hlt; omega
      have hxpos : 0 < x / d := Nat.div_pos (Nat.le_of_dvd hpos hdx) hd.pos
      obtain ⟨k, hxk, hnd, hrpos, hacc⟩ := strip_spec hd fuel (x / d) (acc * d) hx2 hxpos
      refine ⟨k + 1, ?_, hnd, hrpos, ?_⟩
      · have hm : d * (x / d) = x := Nat.mul_div_cancel' hdx
        calc x = d * (x / d) := hm.symm
          _ = d * (d ^ k * _) := by rw [hxk]
          _ = d ^ (k + 1) * _ := by rw [pow_succ']; ring
      · rw [hacc, pow_succ']; ring
    · have hnd : ¬ d ∣ x := fun h => hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      exact ⟨0, by simp, hnd, hpos, by simp⟩

private def phiLoop : List ℕ → ℕ → ℕ → ℕ
  | [], x, acc => if x == 1 then acc else acc * (x - 1)
  | d :: ds, x, acc =>
    if x % d == 0 then
      let r := stripRem d 10 x
      let pk := stripDiv d 10 x 1
      phiLoop ds r (acc * (pk / d * (d - 1)))
    else phiLoop ds x acc

private theorem phiLoop_sound :
    ∀ (ds : List ℕ) (x acc : ℕ), 0 < x → x ≤ 1000 →
      (∀ d ∈ ds, d.Prime) →
      (∀ p : ℕ, p.Prime → p * p ≤ x → p ∣ x → p ∈ ds) →
      phiLoop ds x acc = acc * Nat.totient x
  | [], x, acc, hxpos, _, _, hcov => by
    simp only [phiLoop]
    split_ifs with hx1
    · have : x = 1 := beq_iff_eq.mp hx1; subst this; simp
    · have hne : x ≠ 1 := beq_iff_eq.not.mp hx1
      have hxp : x.Prime := by
        by_contra hnp
        have := hcov x.minFac (Nat.minFac_prime hne)
          (by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp) (Nat.minFac_dvd x)
        cases this
      rw [Nat.totient_prime hxp]
  | d :: ds, x, acc, hxpos, hx1000, hdsp, hcov => by
    have hdp : d.Prime := hdsp d (List.mem_cons_self ..)
    have hdsp' : ∀ r ∈ ds, r.Prime := fun r hr => hdsp r (List.mem_cons_of_mem _ hr)
    simp only [phiLoop]
    split_ifs with hdiv
    · have hdx : d ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      obtain ⟨k, hxk, hnd, hrpos, hpk⟩ := strip_spec hdp 10 x 1 (by omega) hxpos
      have hkpos : 0 < k := by
        rcases eq_or_ne k 0 with rfl | hne
        · simp at hxk; exact absurd (hxk ▸ hdx) hnd
        · omega
      have hrl : stripRem d 10 x ≤ x := by
        have h1 : 1 ≤ d ^ k := Nat.one_le_pow k d hdp.pos
        have := Nat.mul_le_mul_right (stripRem d 10 x) h1; omega
      have hcop : Nat.Coprime (d ^ k) (stripRem d 10 x) :=
        (hdp.coprime_iff_not_dvd.mpr hnd).pow_left k
      have hcov' : ∀ p : ℕ, p.Prime → p * p ≤ stripRem d 10 x → p ∣ stripRem d 10 x → p ∈ ds := by
        intro p hpp hpsq hpdr
        have hmem := hcov p hpp (le_trans hpsq hrl) (hxk ▸ dvd_mul_of_dvd_right hpdr _)
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd hpdr hnd
        · exact hmem'
      rw [phiLoop_sound ds _ _ hrpos (le_trans hrl hx1000) hdsp' hcov', hpk, one_mul]
      have htot_pk : Nat.totient (d ^ k) = d ^ k / d * (d - 1) := by
        rw [Nat.totient_prime_pow hdp hkpos]
        rw [show d ^ k = d ^ (k - 1) * d by rw [← pow_succ, Nat.sub_add_cancel hkpos],
          Nat.mul_div_cancel _ hdp.pos]
      rw [← htot_pk, mul_assoc, ← Nat.totient_mul hcop, ← hxk]
    · have hnd : ¬ d ∣ x := fun h => hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      have hcov' : ∀ p : ℕ, p.Prime → p * p ≤ x → p ∣ x → p ∈ ds := by
        intro p hpp hpsq hpdx
        rcases List.mem_cons.mp (hcov p hpp hpsq hpdx) with rfl | hmem'
        · exact absurd hpdx hnd
        · exact hmem'
      exact phiLoop_sound ds x acc hxpos hx1000 hdsp' hcov'

private theorem prime_lt32_mem : ∀ p < 32, p.Prime → p ∈ primes31 := by decide +kernel

private theorem primes31_prime : ∀ d ∈ primes31, d.Prime := by decide



private def orBits : List ℕ → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => orBits xs (acc ||| (1 <<< x))

private lemma orBits_testBit :
    ∀ (xs : List ℕ) (acc n : ℕ),
      (orBits xs acc).testBit n = true → acc.testBit n = true ∨ n ∈ xs
  | [], acc, _, h => Or.inl h
  | x :: xs, acc, n, h => by
    simp only [orBits] at h
    rcases orBits_testBit xs _ n h with h1 | h2
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hx
      · exact Or.inl ha
      · rw [Nat.testBit_shiftLeft] at hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        have hzero : n - x = 0 := by
          cases hd : n - x with
          | zero => rfl
          | succ m =>
            rw [hd] at hx
            have := hx.2
            simp [Nat.testBit_succ] at this
        have : n = x := by omega
        exact Or.inr (this ▸ List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h2)

private def goodMask : ℕ := orBits goodMs 0

private lemma goodMask_mem {m : ℕ} (h : goodMask.testBit m = true) : m ∈ goodMs := by
  rcases orBits_testBit goodMs 0 m h with h0 | hm
  · simp at h0
  · exact hm

private def witK0 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 11, 10, 12, 1, 7, 11, 5, 4, 9, 2, 16, 10, 3, 9, 7, 4, 15, 4, 3, 7, 1, 5, 9, 5, 1, 6, 4, 7, 3, 2, 1, 3, 2, 7, 10, 2, 8, 1, 12, 15, 11, 1, 3, 17, 29, 39, 4, 9, 38, 3, 2, 9, 5, 3, 1, 1, 23, 1, 8, 7, 6, 32, 3, 1, 9, 5, 2, 11, 5, 1, 3, 7, 2, 11, 6, 1, 13, 1, 11, 11, 6, 8, 2, 8, 2, 4, 26, 2, 1, 4, 3, 14, 1, 7, 32, 16, 23, 3, 22, 21, 19, 24, 17, 5, 32, 14, 2, 4, 11, 6, 31, 2, 73, 4, 28, 2, 16, 2, 24, 3, 14, 14, 14, 1, 12, 12, 17, 8, 22, 11, 13, 6, 12, 2, 7, 9, 13, 3, 8, 21, 8, 4, 7, 6, 8, 2, 1, 5, 1, 22, 18, 118, 4, 3, 18, 13, 12, 4]
private def witK1 : List ℕ := [2, 12, 12, 10, 14, 13, 4, 46, 7, 4, 3, 63, 8, 25, 10, 2, 7, 27, 8, 86, 6, 10, 8, 22, 2, 4, 6, 6, 1, 27, 2, 22, 4, 1, 1, 3, 24, 43, 3, 19, 2, 1, 12, 16, 13, 17, 3, 25, 16, 16, 4, 12, 22, 15, 4, 10, 6, 13, 7, 49, 14, 37, 1, 11, 7, 35, 10, 4, 4, 11, 1, 9, 18, 22, 42, 63, 4, 7, 2, 22, 4, 7, 23, 19, 3, 3, 2, 50, 22, 37, 2, 14, 6, 17, 4, 1, 9, 8, 5, 18, 5, 3, 12, 33, 1, 13, 38, 30, 3, 10, 4, 29, 6, 24, 6, 106, 8, 13, 3, 7, 6, 10, 2, 14, 35, 19, 3, 11, 9, 21, 4, 28, 7, 19, 19, 2, 4, 60, 6, 20, 10, 7, 4, 7, 4, 25, 2, 50, 11, 1, 19, 8, 45, 1, 49, 15, 1, 15, 1, 15, 4, 58, 21, 13, 12, 32, 4, 13, 4, 3]
private def witK2 : List ℕ := [10, 22, 5, 75, 30, 27, 5, 8, 28, 7, 2, 13, 83, 7, 18, 11, 11, 5, 4, 9, 4, 3, 6, 94, 83, 2, 15, 22, 22, 5, 10, 14, 2, 1, 24, 7, 10, 10, 31, 10, 58, 21, 7, 3, 5, 35, 10, 2, 29, 54, 4, 73, 6, 91, 47, 33, 9, 9, 2, 1, 19, 10, 28, 51, 5, 19, 29, 3, 2, 13, 3, 1, 29, 2, 1, 16, 35, 3, 100, 13, 1, 101, 6, 40, 77, 27, 16, 6, 5, 59, 17, 22, 21, 3, 12, 9, 17, 27, 2, 16, 55, 28, 47, 32, 10, 23, 25, 28, 47, 13, 7, 131, 34, 7, 5, 21, 39, 33, 27, 58, 35, 5, 10, 31, 106, 7, 11, 1, 22, 126, 25, 46, 64, 21, 4, 27, 5, 10, 77, 3, 19, 43, 62, 1, 35, 4, 7, 16, 98, 4, 2, 4, 41, 107, 12, 9, 29, 19, 80, 89, 95, 13, 23, 19, 73, 11, 52, 39, 23, 3]
private def witK3 : List ℕ := [10, 19, 14, 4, 25, 43, 19, 13, 50, 11, 75, 9, 72, 67, 18, 45, 2, 9, 13, 9, 8, 29, 9, 29, 78, 5, 56, 13, 9, 5, 7, 54, 4, 34, 5, 25, 10, 3, 38, 22, 5, 1, 10, 1, 76, 16, 35, 3, 20, 31, 76, 1, 11, 6, 15, 57, 29, 4, 37, 17, 104, 46, 58, 15, 21, 6, 10, 3, 28, 4, 3, 14, 25, 59, 11, 39, 23, 19, 50, 6, 26, 9, 3, 3, 47, 4, 62, 34, 2, 7, 29, 7, 20, 22, 30, 5, 44, 47, 55, 13, 18, 13, 2, 101, 29, 11, 16, 6, 39, 43, 56, 39, 17, 13, 83, 19, 22, 29, 5, 11, 23, 19, 10, 28, 10, 19, 10, 59, 8, 16, 48, 35, 32, 166, 51, 18, 46, 7, 30, 15, 13, 12, 4, 10, 9, 1, 7, 27, 2, 1, 3, 89, 2, 4, 22, 19, 76, 35, 38, 13, 45, 17, 89, 7, 34, 31, 5, 25, 20, 45]
private def witK4 : List ℕ := [47, 21, 10, 5, 113, 76, 11, 11, 25, 23, 8, 5, 27, 31, 5, 149, 106, 47, 28, 62, 23, 13, 1, 27, 21, 11, 6, 163, 9, 47, 508, 9, 3, 12, 23, 19, 22, 9, 89, 7, 6, 15, 15, 159, 11, 5, 316, 23, 9, 31, 18, 6, 2, 28, 135, 11, 3, 11, 23, 77, 19, 9, 19, 13, 3, 16, 3, 11, 10, 1, 6, 29, 10, 19, 7, 62, 58, 4, 22, 2, 12, 7, 56, 35, 78, 4, 6, 5, 9, 25, 33, 13, 4, 46, 46, 11, 2, 41, 22, 222, 36, 56, 248, 13, 29, 19, 46, 9, 52, 69, 119, 9, 134, 65, 108, 135, 10, 17, 20, 29, 141, 35, 6, 141, 33, 63, 33, 5, 28, 14, 40, 22, 46, 65, 60, 5, 76, 4, 16, 43, 9, 3, 6, 11, 153, 17, 16, 86, 2, 55, 87, 1, 1, 11, 31, 59, 28, 5, 29, 27, 70, 25, 76, 1, 22, 150, 3, 17, 16, 161]
private def witK5 : List ℕ := [23, 70, 6, 47, 117, 5, 71, 129, 19, 17, 81, 81, 17, 15, 58, 45, 9, 49, 65, 5, 28, 11, 63, 17, 26, 46, 100, 39, 60, 39, 11, 50, 6, 11, 4, 41, 229, 103, 58, 4, 27, 13, 34, 27, 22, 9, 4, 7, 17, 38, 46, 25, 141, 99, 30, 89, 20, 5, 18, 43, 28, 70, 36, 41, 45, 19, 29, 11, 16, 11, 9, 51, 193, 22, 52, 9, 259, 23, 22, 89, 22, 4, 117, 21, 83, 89, 20, 1, 33, 19, 18, 102, 46, 11, 13, 17, 16, 41, 10, 25, 27, 5, 4, 2, 10, 35, 21, 17, 52, 73, 10, 35, 16, 11, 10, 77, 46, 11, 117, 7, 4, 101, 4, 29, 15, 75, 6, 73, 4, 29, 9, 9, 4, 27, 40, 23, 6, 69, 114, 73, 40, 23, 3, 17, 2, 67, 34]
private def witKs : List ℕ := witK0 ++ witK1 ++ witK2 ++ witK3 ++ witK4 ++ witK5

private def checkWit (gm : ℕ) : ℕ → List ℕ → Bool
  | n, [] => decide (1000 < n)
  | n, k :: ks =>
    let s := 2 * k + phiLoop primes31 (n - k) 1
    decide (0 < k) && decide (k + 2 < n) && decide (n ≤ 1000) &&
      (s % 2 == 0) && gm.testBit (s / 2) && checkWit gm (n + 1) ks

set_option maxRecDepth 8192 in
private theorem wit_ok : (let gm := goodMask; checkWit gm 4 witKs) = true := by
  decide +kernel

private theorem checkWit_sound :
    ∀ (ks : List ℕ) (lo : ℕ), checkWit goodMask lo ks = true →
      ∀ n, lo ≤ n → n ≤ 1000 →
        ∃ k m : ℕ, 0 < k ∧ k + 2 < n ∧ 2 * m = 2 * k + Nat.totient (n - k) ∧ m ∈ goodMs
  | [], lo, hc, n, h1, h2 => by
    simp only [checkWit, decide_eq_true_eq] at hc; omega
  | k :: ks, lo, hc, n, h1, h2 => by
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases eq_or_lt_of_le h1 with hlon | hgt
    · rw [← hlon]
      obtain ⟨⟨⟨⟨⟨hkpos, hkn⟩, hle⟩, heven⟩, hbit⟩, _⟩ := hc
      have hcov : ∀ p : ℕ, p.Prime → p * p ≤ lo - k → p ∣ lo - k → p ∈ primes31 :=
        fun p hpp hpsq _ => prime_lt32_mem p (by have : p * p ≤ 1000 := le_trans hpsq (by omega); nlinarith) hpp
      have hphi := phiLoop_sound primes31 (lo - k) 1 (by omega) (by omega) primes31_prime hcov
      rw [one_mul] at hphi
      refine ⟨k, (2 * k + phiLoop primes31 (lo - k) 1) / 2, hkpos, hkn, ?_, goodMask_mem hbit⟩
      rw [← hphi]; omega
    · exact checkWit_sound ks (lo + 1) hc.2 n (by omega) h2

end OMAProofA236439

theorem OMA.solution : OMA.R_oeis_a236439_R1.H1 := by
  intro n hn3 hn1000
  obtain ⟨k, m, hk, hkn, heq, hgm⟩ :=
    OMAProofA236439.checkWit_sound OMAProofA236439.witKs 4 OMAProofA236439.wit_ok
      n (by omega) hn1000
  exact ⟨k, m, hk, hkn, heq, OMAProofA236439.goodMs_prime hgm⟩
