import OMAStatements.S_oeis_a309393

/-!
# Proof of OEIS A309393

Decomposing `n = 100 * q + t` (`t < 100`) reduces preimage counting for all `n < 10^25`
to the residue `t`, the digit sum `A = digitSum q`, and the trailing-zero count `z` of
`q - (q % 10)` when `q % 10 ≤ 2`. For `q ≥ 10` with `q % 10 ≥ 3`, subtracting any
`tr s ≤ 234` never borrows past the units digit of `q`, yielding `preimages n ≤ 5`.

To keep kernel verification ultra-fast and low-memory purely in the Lean kernel,
all 256 frequency counts for a fixed `(c, t)` are packed into a single base-`256`
natural number (`N` for `b ≤ c`, `Y` for `b > c`). Shifting `Y` right by `9 * z` bytes
(`Y / 256 ^ (9 * z)`) and adding to `N` aligns `count_no(A) + count_yes(A + 9 * z)` in
every byte simultaneously; a single SWAR addition and bitwise AND checks all 256 buckets
at once in GMP arithmetic.
-/

namespace OMA_oeis_a309393

open OMA.S_oeis_a309393

/-! ## Basic list helpers -/

private lemma length_filter_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · simp [hp, h x (by simp) hp]; exact hxs
    · by_cases hq : q x = true <;> simp [hp, hq] <;> omega

private lemma length_filter_split {α : Type} (l : List α) (r p q : α → Bool)
    (h : ∀ x ∈ l, r x = true → (p x = true ∨ q x = true)) :
    (l.filter r).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons]
    by_cases hr : r x = true
    · have hpq := h x (by simp) hr
      simp only [hr, ↓reduceIte, List.length_cons]
      rcases hpq with hp | hq
      · by_cases hq' : q x = true <;> simp [hp, hq'] <;> omega
      · by_cases hp' : p x = true <;> simp [hp', hq] <;> omega
    · simp only [hr]
      by_cases hp : p x = true <;> by_cases hq : q x = true <;> simp [hp, hq] <;> omega

/-! ## Digit sum and iterated transformation -/

private lemma digitSum_zero : digitSum 0 = 0 := by simp [digitSum]

private lemma digitSum_of_lt_ten {n : ℕ} (h : n < 10) : digitSum n = n := by
  cases n with
  | zero => simp [digitSum]
  | succ k =>
    unfold digitSum
    rw [Nat.digits_of_lt 10 (k + 1) (by omega) h]
    simp

private lemma digitSum_step {n : ℕ} (hn : 0 < n) :
    digitSum n = n % 10 + digitSum (n / 10) := by
  unfold digitSum
  rw [Nat.digits_def' (by omega) hn]
  simp

private lemma digitSum_le_self (n : ℕ) : digitSum n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 10
    · rw [digitSum_of_lt_ten hm]
    · rw [digitSum_step (by omega)]
      have := ih (m / 10) (by omega); omega

private lemma digitSum_lt_self {n : ℕ} (h : 10 ≤ n) : digitSum n < n := by
  rw [digitSum_step (by omega)]
  have := digitSum_le_self (n / 10); omega

private lemma digitSum_mul_pow_add {q r k : ℕ} (hr : r < 10 ^ k) :
    digitSum (q * 10 ^ k + r) = digitSum q + digitSum r := by
  induction k generalizing q r with
  | zero => simp at hr; subst hr; simp [digitSum_zero]
  | succ k ih =>
    by_cases hqr : q * 10 ^ (k + 1) + r = 0
    · have hq : q = 0 := by
        by_contra hq
        have : 0 < q * 10 ^ (k + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hq) (by positivity)
        omega
      have hr0 : r = 0 := by omega
      subst hq hr0; simp [digitSum_zero]
    · rw [digitSum_step (Nat.pos_of_ne_zero hqr)]
      have hmod : (q * 10 ^ (k + 1) + r) % 10 = r % 10 := by
        have : q * 10 ^ (k + 1) + r = r + 10 * (q * 10 ^ k) := by ring
        rw [this, Nat.add_mul_mod_self_left]
      have hdiv : (q * 10 ^ (k + 1) + r) / 10 = q * 10 ^ k + r / 10 := by
        have : q * 10 ^ (k + 1) + r = r + 10 * (q * 10 ^ k) := by ring
        rw [this, Nat.add_mul_div_left _ _ (by omega)]; omega
      rw [hmod, hdiv, ih (by rw [Nat.pow_succ] at hr; omega)]
      by_cases hr0 : r = 0
      · subst hr0; simp [digitSum_zero]
      · rw [digitSum_step (Nat.pos_of_ne_zero hr0)]; omega

private lemma digitSum_mul_10_add {q r : ℕ} (hr : r < 10) :
    digitSum (q * 10 + r) = digitSum q + r := by
  have := digitSum_mul_pow_add (q := q) (r := r) (k := 1) (by simpa using hr)
  simpa [digitSum_of_lt_ten hr] using this

private lemma digitSum_mul_100_add {q r : ℕ} (hr : r < 100) :
    digitSum (q * 100 + r) = digitSum q + digitSum r := by
  have := digitSum_mul_pow_add (q := q) (r := r) (k := 2) (by norm_num; exact hr)
  simpa using this

private lemma digitSum_of_lt_100 {u : ℕ} (hu : u < 100) :
    digitSum u = u / 10 + u % 10 := by
  have h1 : u = (u / 10) * 10 + u % 10 := by omega
  conv_lhs => rw [h1]
  rw [digitSum_mul_10_add (by omega), digitSum_of_lt_ten (by omega)]

private lemma digitSum_le_nine_mul {m k : ℕ} (h : m < 10 ^ k) :
    digitSum m ≤ 9 * k := by
  induction k generalizing m with
  | zero => simp at h; subst h; simp [digitSum_zero]
  | succ k ih =>
    by_cases hm : m = 0
    · subst hm; simp [digitSum_zero]
    · rw [digitSum_step (Nat.pos_of_ne_zero hm)]
      have hdiv : m / 10 < 10 ^ k := by rw [Nat.pow_succ] at h; omega
      have := ih hdiv; omega

private lemma digitSum_lt_nine_mul_of_lt_sub_one {m k : ℕ} (h : m < 10 ^ k - 1) :
    digitSum m < 9 * k := by
  induction k generalizing m with
  | zero => simp at h
  | succ k ih =>
    have hp : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
    by_cases hm : m = 0
    · subst hm; simp [digitSum_zero]
    · rw [digitSum_step (Nat.pos_of_ne_zero hm)]
      rw [Nat.pow_succ] at h
      by_cases hd : m / 10 < 10 ^ k - 1
      · have := ih hd; omega
      · have heq : m / 10 = 10 ^ k - 1 := by omega
        have hmod : m % 10 < 9 := by omega
        have hle := digitSum_le_nine_mul (m := m / 10) (k := k) (by omega)
        omega

private lemma digitSum_pos {n : ℕ} (hn : 0 < n) : 0 < digitSum n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 10
    · rw [digitSum_of_lt_ten hm]; exact hn
    · rw [digitSum_step (by omega)]
      have := ih (m / 10) (by omega) (by omega); omega

private lemma digitSum_pow_ten_sub_one (z : ℕ) :
    digitSum (10 ^ z - 1) = 9 * z := by
  induction z with
  | zero => simp [digitSum_zero]
  | succ z ih =>
    have hp : 1 ≤ 10 ^ z := Nat.one_le_pow z 10 (by omega)
    have h1 : 10 ^ (z + 1) - 1 = (10 ^ z - 1) * 10 + 9 := by
      rw [Nat.pow_succ]; omega
    rw [h1, digitSum_mul_10_add (by omega), ih]; omega

private lemma digitSum_pow_ten_sub {z k : ℕ} (hz : 1 ≤ z) (hk : 1 ≤ k) (hk9 : k ≤ 9) :
    digitSum (10 ^ z - k) = 9 * z + 1 - k := by
  have hp : 1 ≤ 10 ^ (z - 1) := Nat.one_le_pow (z - 1) 10 (by omega)
  have h1 : 10 ^ z = 10 ^ (z - 1) * 10 := by
    conv_lhs => rw [show z = (z - 1) + 1 by omega, Nat.pow_succ]
  have h2 : 10 ^ z - k = (10 ^ (z - 1) - 1) * 10 + (10 - k) := by omega
  rw [h2, digitSum_mul_10_add (by omega), digitSum_pow_ten_sub_one]; omega

private lemma digitSum_sub_of_le_mod {q b : ℕ} (hb : b ≤ q % 10) :
    digitSum (q - b) = digitSum q - b := by
  have h1 : q = (q / 10) * 10 + q % 10 := by omega
  have h2 : q - b = (q / 10) * 10 + (q % 10 - b) := by omega
  rw [h2, digitSum_mul_10_add (by omega)]
  conv_rhs => rw [h1, digitSum_mul_10_add (by omega)]
  omega

private lemma digitSum_sub_of_borrow {q c b z q0 : ℕ}
    (hq : q = q0 * 10 ^ z + c) (hz : 1 ≤ z) (hq0 : 0 < q0) (hnd : q0 % 10 ≠ 0)
    (hc : c < b) (hbc : b - c ≤ 9) (hc10 : c < 10) :
    digitSum (q - b) + b = digitSum q + 9 * z := by
  have h10z : 10 ≤ 10 ^ z := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ z := Nat.pow_le_pow_right (by omega) hz
  have hdq : digitSum q = digitSum q0 + c := by
    rw [hq, digitSum_mul_pow_add (by omega : c < 10 ^ z), digitSum_of_lt_ten hc10]
  have hsub : q - b = (q0 - 1) * 10 ^ z + (10 ^ z - (b - c)) := by
    rw [hq]
    have : q0 * 10 ^ z = (q0 - 1) * 10 ^ z + 10 ^ z := by
      rw [← Nat.add_one_mul]; congr 1; omega
    omega
  rw [hsub, digitSum_mul_pow_add (by omega : 10 ^ z - (b - c) < 10 ^ z)]
  have hq0sub : digitSum (q0 - 1) = digitSum q0 - 1 :=
    digitSum_sub_of_le_mod (by omega)
  have hpowsub : digitSum (10 ^ z - (b - c)) = 9 * z + 1 - (b - c) :=
    digitSum_pow_ten_sub hz (by omega) hbc
  have hpos : 0 < digitSum q0 := digitSum_pos hq0
  omega

private def minQ (A0 z : ℕ) : ℕ :=
  ((A0 % 9 + 1) * 10 ^ (A0 / 9) - 1) * 10 ^ z

private lemma minQ_base_le {q0 : ℕ} (hq0 : 0 < q0) :
    (digitSum q0 % 9 + 1) * 10 ^ (digitSum q0 / 9) - 1 ≤ q0 := by
  set A := digitSum q0
  have hApos : 0 < A := digitSum_pos hq0
  set k := A / 9
  set r := A % 9
  have hA : A = 9 * k + r := by omega
  by_cases hr : r = 0
  · simp [hr]
    by_contra hlt; push Not at hlt
    have := digitSum_lt_nine_mul_of_lt_sub_one (by omega : q0 < 10 ^ k - 1); omega
  · have hpk : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
    set a := q0 / 10 ^ k
    set b := q0 % 10 ^ k
    have hq0eq : q0 = a * 10 ^ k + b := by
      calc q0 = 10 ^ k * a + b := (Nat.div_add_mod q0 (10 ^ k)).symm
        _ = a * 10 ^ k + b := by ring
    have hds : digitSum a + digitSum b = 9 * k + r := by
      have := digitSum_mul_pow_add (q := a) (r := b) (k := k) (Nat.mod_lt q0 (by positivity))
      rw [← hq0eq] at this; omega
    have hb_le : digitSum b ≤ 9 * k := digitSum_le_nine_mul (Nat.mod_lt q0 (by positivity))
    have ha_ge : r ≤ a := by have := digitSum_le_self a; omega
    by_cases hage : r + 1 ≤ a
    · have : (r + 1) * 10 ^ k ≤ a * 10 ^ k := Nat.mul_le_mul_right _ hage; omega
    · have ha_eq : a = r := by omega
      have hda_eq : digitSum a = r := by rw [ha_eq, digitSum_of_lt_ten (by omega)]
      have hdb_eq : digitSum b = 9 * k := by omega
      have hb_ge : 10 ^ k - 1 ≤ b := by
        by_contra hlt; push Not at hlt
        have := digitSum_lt_nine_mul_of_lt_sub_one hlt; omega
      have : (r + 1) * 10 ^ k = r * 10 ^ k + 10 ^ k := by ring
      rw [ha_eq] at hq0eq; omega

private lemma minQ_le {q0 z : ℕ} (hq0 : 0 < q0) :
    minQ (digitSum q0) z ≤ q0 * 10 ^ z :=
  Nat.mul_le_mul_right _ (minQ_base_le hq0)

private lemma minQ_mono {A1 A2 z : ℕ} (h : A1 ≤ A2) :
    minQ A1 z ≤ minQ A2 z := by
  refine Nat.mul_le_mul_right _ ?_
  have hk : A1 / 9 ≤ A2 / 9 := Nat.div_le_div_right h
  by_cases heq : A1 / 9 = A2 / 9
  · rw [heq]
    have hr : A1 % 9 ≤ A2 % 9 := by omega
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
  · have hlt : A1 / 9 + 1 ≤ A2 / 9 := by omega
    have h1 : (A1 % 9 + 1) * 10 ^ (A1 / 9) ≤ 10 * 10 ^ (A1 / 9) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 10 * 10 ^ (A1 / 9) = 10 ^ (A1 / 9 + 1) := by rw [Nat.pow_succ]; ring
    have h3 : 10 ^ (A1 / 9 + 1) ≤ 10 ^ (A2 / 9) := Nat.pow_le_pow_right (by omega) hlt
    have h4 : 10 ^ (A2 / 9) ≤ (A2 % 9 + 1) * 10 ^ (A2 / 9) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma exists_factor_pow_ten {n : ℕ} (hn : 0 < n) :
    ∃ z q0 : ℕ, n = q0 * 10 ^ z ∧ 0 < q0 ∧ q0 % 10 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m % 10 = 0
    · have hm' : 0 < m / 10 := by omega
      obtain ⟨z, q0, heq, hpos, hnd⟩ := ih (m / 10) (by omega) hm'
      refine ⟨z + 1, q0, ?_, hpos, hnd⟩
      have : m = (m / 10) * 10 := by omega
      rw [this, heq, Nat.pow_succ]; ring
    · exact ⟨0, m, by simp, hn, h⟩

private def tr : ℕ → ℕ
  | n => if n < 10 then n else n + tr (digitSum n)
termination_by n => n
decreasing_by exact digitSum_lt_self (by omega)

private lemma tr_of_lt_ten {n : ℕ} (h : n < 10) : tr n = n := by rw [tr]; simp [h]
private lemma tr_of_ge_ten {n : ℕ} (h : 10 ≤ n) : tr n = n + tr (digitSum n) := by
  rw [tr]; simp [show ¬ n < 10 by omega]

private lemma transformed_eq_tr (n : ℕ) : transformed n = tr n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 10
    · rw [tr_of_lt_ten hm]
      unfold transformed
      have h0 : 0 ∈ {j : ℕ | (digitSum^[j]) m < 10} := by simpa using hm
      have hs : sInf {j : ℕ | (digitSum^[j]) m < 10} = 0 :=
        Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
      simp [hs]
    · rw [tr_of_ge_ten (by omega), ← ih (digitSum m) (digitSum_lt_self (by omega))]
      unfold transformed
      set S := {j : ℕ | (digitSum^[j]) m < 10}
      set T := {j : ℕ | (digitSum^[j]) (digitSum m) < 10}
      have hTne : T.Nonempty := by
        have hex : ∀ x, ∃ j, (digitSum^[j]) x < 10 := by
          intro x
          induction x using Nat.strongRecOn with
          | ind y ihy =>
            by_cases hy : y < 10
            · exact ⟨0, by simpa using hy⟩
            · obtain ⟨j, hj⟩ := ihy (digitSum y) (digitSum_lt_self (by omega))
              exact ⟨j + 1, by simpa [Function.iterate_succ_apply] using hj⟩
        exact hex (digitSum m)
      have hST : ∀ j, j ∈ S ↔ ∃ k ∈ T, j = k + 1 := by
        intro j; cases j with
        | zero => simp [S, hm]
        | succ k => simp [S, T, Function.iterate_succ_apply]
      have hSne : S.Nonempty := by
        obtain ⟨k, hk⟩ := hTne; exact ⟨k + 1, (hST (k + 1)).2 ⟨k, hk, rfl⟩⟩
      have hsInf : sInf S = sInf T + 1 := by
        apply le_antisymm
        · exact Nat.sInf_le ((hST (sInf T + 1)).2 ⟨sInf T, Nat.sInf_mem hTne, rfl⟩)
        · obtain ⟨k, hk, heq⟩ := (hST (sInf S)).1 (Nat.sInf_mem hSne)
          rw [heq]; exact Nat.add_le_add_right (Nat.sInf_le hk) 1
      dsimp only
      rw [hsInf, Finset.sum_range_succ']
      simp [Function.iterate_succ_apply, add_comm]

private lemma transformed_of_lt_ten {m : ℕ} (h : m < 10) : transformed m = m := by
  rw [transformed_eq_tr, tr_of_lt_ten h]

private lemma transformed_of_ge_ten {m : ℕ} (h : 10 ≤ m) :
    transformed m = m + tr (digitSum m) := by
  rw [transformed_eq_tr, tr_of_ge_ten h]

private lemma preimages_of_lt_ten {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 10) :
    preimages n = 1 := by
  classical
  unfold preimages
  have heq : (Finset.Icc 1 n).filter (fun m => transformed m = n) = {n} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hmn⟩, htr⟩
      rw [transformed_of_lt_ten (by omega)] at htr; exact htr
    · rintro rfl; exact ⟨⟨h1, le_rfl⟩, transformed_of_lt_ten h2⟩
  rw [heq, Finset.card_singleton]

private lemma preimages_eq_card_s {n S : ℕ} (hn : 10 ≤ n)
    (hS : ∀ m ≤ n, digitSum m ≤ S) :
    preimages n =
      ((Finset.Icc 1 S).filter (fun s => tr s + 10 ≤ n ∧ digitSum (n - tr s) = s)).card := by
  classical
  unfold preimages
  refine Finset.card_bij (fun m _ => digitSum m) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨hm1, hmn⟩, htr⟩ := hm
    have hm10 : 10 ≤ m := by
      by_contra hlt; rw [transformed_of_lt_ten (by omega)] at htr; omega
    rw [transformed_of_ge_ten hm10] at htr
    refine ⟨⟨digitSum_pos (by omega), hS m hmn⟩, by omega, ?_⟩
    have : n - tr (digitSum m) = m := by omega
    rw [this]
  · intro m₁ hm₁ m₂ hm₂ hds
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    have h1 : 10 ≤ m₁ := by
      by_contra hlt; have := hm₁.2; rw [transformed_of_lt_ten (by omega)] at this; omega
    have h2 : 10 ≤ m₂ := by
      by_contra hlt; have := hm₂.2; rw [transformed_of_lt_ten (by omega)] at this; omega
    have e1 := hm₁.2; rw [transformed_of_ge_ten h1] at e1
    have e2 := hm₂.2; rw [transformed_of_ge_ten h2] at e2
    rw [hds] at e1; omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨_, hle, hds⟩ := hs
    refine ⟨n - tr s, ?_, hds⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [transformed_of_ge_ten (by omega), hds]; omega

/-! ## Fuel evaluators and `tr` table -/

private def dsFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n < 10 then n else n % 10 + dsFuel k (n / 10)

private lemma digitSum_eq_dsFuel {k n : ℕ} (hn : n < 10 ^ k) :
    digitSum n = dsFuel k n := by
  induction k generalizing n with
  | zero => simp at hn; subst hn; simp [digitSum_zero, dsFuel]
  | succ k ih =>
    simp only [dsFuel]; split_ifs with h10
    · exact digitSum_of_lt_ten h10
    · rw [digitSum_step (by omega), ih]; rw [Nat.pow_succ] at hn; omega

private def trFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n < 10 then n else n + trFuel k (dsFuel 4 n)

private lemma tr_eq_trFuel5 {n : ℕ} (hn : n < 1000) : tr n = trFuel 5 n := by
  have hds : ∀ x < 10000, digitSum x = dsFuel 4 x := fun x hx =>
    digitSum_eq_dsFuel (by norm_num; exact hx)
  by_cases h0 : n < 10
  · simp [tr_of_lt_ten h0, trFuel, h0]
  · rw [tr_of_ge_ten (by omega)]
    have h1_eq := hds n (by omega)
    have h1_le := digitSum_le_nine_mul (m := n) (k := 3) (by norm_num; exact hn)
    simp only [trFuel, show ¬ n < 10 by omega, ↓reduceIte]; rw [← h1_eq]; congr 1
    by_cases h1 : digitSum n < 10
    · simp [tr_of_lt_ten h1, h1]
    · rw [tr_of_ge_ten (by omega)]
      have h2_eq := hds (digitSum n) (by omega)
      have h2_le := digitSum_le_nine_mul (m := digitSum n) (k := 2) (by norm_num; omega)
      simp only [h1, ↓reduceIte]; rw [← h2_eq]; congr 1
      by_cases h2 : digitSum (digitSum n) < 10
      · simp [tr_of_lt_ten h2, h2]
      · rw [tr_of_ge_ten (by omega)]
        have h3_eq := hds (digitSum (digitSum n)) (by omega)
        have h3_lt : digitSum (digitSum (digitSum n)) < 10 := by
          have := digitSum_step (n := digitSum (digitSum n)) (by omega)
          have := digitSum_of_lt_ten (n := digitSum (digitSum n) / 10) (by omega)
          omega
        simp only [h2, ↓reduceIte]
        rw [← h3_eq, tr_of_lt_ten h3_lt]; simp [h3_lt]

private def trPairs : List (ℕ × ℕ) :=
  (List.range' 1 225).map (fun s => (s, trFuel 5 s))

private lemma trPairs_keys : trPairs.map Prod.fst = List.range' 1 225 := by
  simp [trPairs, List.map_map, Function.comp_def]

private lemma trPairs_length : trPairs.length = 225 := by
  simp [trPairs]

private lemma trFuel_le_234 : ∀ s ∈ List.range' 1 225, trFuel 5 s ≤ 234 := by
  have hcheck : ∀ lo k, (List.range' lo k).all (fun s => decide (trFuel 5 s ≤ 234)) = true →
      ∀ s ∈ List.range' lo k, trFuel 5 s ≤ 234 := by
    intro lo k hk s hs
    exact of_decide_eq_true (List.all_eq_true.1 hk s hs)
  have c0 : (List.range' 1 75).all (fun s => decide (trFuel 5 s ≤ 234)) = true := by rfl
  have c1 : (List.range' 76 75).all (fun s => decide (trFuel 5 s ≤ 234)) = true := by rfl
  have c2 : (List.range' 151 75).all (fun s => decide (trFuel 5 s ≤ 234)) = true := by rfl
  intro s hs
  rw [List.mem_range'] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  by_cases h0 : i < 75
  · exact hcheck 1 75 c0 _ (List.mem_range'.2 ⟨i, h0, by omega⟩)
  · by_cases h1 : i < 150
    · exact hcheck 76 75 c1 _ (List.mem_range'.2 ⟨i - 75, by omega, by omega⟩)
    · exact hcheck 151 75 c2 _ (List.mem_range'.2 ⟨i - 150, by omega, by omega⟩)

private lemma mem_trPairs_props {p : ℕ × ℕ} (hp : p ∈ trPairs) :
    1 ≤ p.1 ∧ p.1 ≤ 225 ∧ p.2 = tr p.1 ∧ p.2 ≤ 234 := by
  simp only [trPairs, List.mem_map, List.mem_range'] at hp
  obtain ⟨s, ⟨i, hi, rfl⟩, rfl⟩ := hp
  have hs_mem : 1 + 1 * i ∈ List.range' 1 225 := List.mem_range'.2 ⟨i, hi, rfl⟩
  exact ⟨by omega, by omega, (tr_eq_trFuel5 (by omega)).symm, trFuel_le_234 _ hs_mem⟩

private lemma mem_trPairs_iff {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 225) :
    (s, tr s) ∈ trPairs := by
  simp only [trPairs, List.mem_map, List.mem_range']
  exact ⟨s, ⟨s - 1, by omega, by omega⟩, by simp [tr_eq_trFuel5 (by omega : s < 1000)]⟩

private lemma preimages_eq_length_trPairs {n : ℕ} (hn : 10 ≤ n) (hn2 : n < 10 ^ 25) :
    preimages n =
      (trPairs.filter (fun p => decide (p.2 + 10 ≤ n ∧ digitSum (n - p.2) = p.1))).length := by
  have hS : ∀ m ≤ n, digitSum m ≤ 225 := fun m hm => by
    have := digitSum_le_nine_mul (m := m) (k := 25) (by omega); omega
  rw [preimages_eq_card_s hn hS]
  have hfn : (trPairs.filter (fun p => decide (p.2 + 10 ≤ n ∧ digitSum (n - p.2) = p.1))).Nodup :=
    List.Nodup.filter _ (List.Nodup.of_map Prod.fst (by rw [trPairs_keys]; exact List.nodup_range'))
  rw [← List.toFinset_card_of_nodup hfn]
  refine Finset.card_bij (fun s _ => (s, tr s)) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨mem_trPairs_iff hs.1.1 hs.1.2, hs.2⟩
  · intro s₁ _ s₂ _ h; exact congrArg Prod.fst h
  · intro p hp
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨h1, h2, htr, _⟩ := mem_trPairs_props hp.1
    refine ⟨p.1, ?_, by ext <;> [rfl; exact htr.symm]⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, by rw [← htr]; exact hp.2⟩

/-! ## Base-256 GMP frequency packing and SWAR bounds -/

private def maskOf : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 256 * maskOf k

private lemma mul_255_maskOf (k : ℕ) : 255 * maskOf k = 256 ^ k - 1 := by
  induction k with
  | zero => simp [maskOf]
  | succ k ih =>
    have hp : 1 ≤ 256 ^ k := Nat.one_le_pow k 256 (by omega)
    simp only [maskOf, Nat.pow_succ]; omega

private lemma maskOf_eq (k : ℕ) : maskOf k = (256 ^ k - 1) / 255 := by
  have := mul_255_maskOf k; omega

private def MASK : ℕ := (256 ^ 256 - 1) / 255
private def HMASK : ℕ := 128 * MASK

private lemma MASK_eq : MASK = maskOf 256 := (maskOf_eq 256).symm

private lemma byte_add_mul_maskOf {x c k j : ℕ} (hj : j < k) (hc : c < 128)
    (hx : ∀ i < k, (x / 256 ^ i) % 256 < 128) :
    ((x + c * maskOf k) / 256 ^ j) % 256 = (x / 256 ^ j) % 256 + c := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    have hsplit : x + c * maskOf (k + 1) = (x % 256 + c) + 256 * (x / 256 + c * maskOf k) := by
      simp only [maskOf]
      have hx_eq : 256 * (x / 256) + x % 256 = x := Nat.div_add_mod x 256
      linarith
    have hx0 : x % 256 < 128 := by simpa using hx 0 (by omega)
    have hcarry : x % 256 + c < 256 := by omega
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcarry]
    | succ j =>
      have hdiv : (x + c * maskOf (k + 1)) / 256 = x / 256 + c * maskOf k := by
        rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hcarry, zero_add]
      have hpow : ∀ y, y / 256 ^ (j + 1) = (y / 256) / 256 ^ j := by
        intro y; rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [hpow, hdiv, hpow]
      exact ih (by omega) (fun i hi => by
        have := hx (i + 1) (by omega)
        rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at this)

private lemma testBit_128_mul_maskOf {k j : ℕ} (hj : j < k) :
    (128 * maskOf k).testBit (8 * j + 7) = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    have heq : 128 * maskOf (k + 1) = 128 + 256 * (128 * maskOf k) := by
      simp only [maskOf]; ring
    rw [heq]
    cases j with
    | zero =>
      rw [show 8 * 0 + 7 = 7 by omega, Nat.testBit_eq_decide_div_mod_eq]
      have h1 : (128 + 256 * (128 * maskOf k)) / 2 ^ 7 = 1 + 2 * (128 * maskOf k) := by
        norm_num; omega
      rw [h1]; exact decide_eq_true (by omega)
    | succ j =>
      rw [show 8 * (j + 1) + 7 = (8 * j + 7) + 8 by omega]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h1 : (128 + 256 * (128 * maskOf k)) / 2 ^ ((8 * j + 7) + 8) =
          (128 * maskOf k) / 2 ^ (8 * j + 7) := by
        have hpow : 2 ^ ((8 * j + 7) + 8) = 256 * 2 ^ (8 * j + 7) := by
          rw [Nat.pow_add]; norm_num; ring
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have : (128 + 256 * (128 * maskOf k)) / 256 = 128 * maskOf k := by omega
        rw [this]
      rw [h1, ← Nat.testBit_eq_decide_div_mod_eq]
      exact ih (by omega)

private lemma byte_lt_128_of_land_eq_zero {y k j : ℕ} (hj : j < k)
    (h : y &&& (128 * maskOf k) = 0) :
    (y / 256 ^ j) % 256 < 128 := by
  have ht := congrArg (fun n => n.testBit (8 * j + 7)) h
  simp only [Nat.testBit_and, Nat.zero_testBit, testBit_128_mul_maskOf hj, Bool.and_true] at ht
  rw [Nat.testBit_eq_decide_div_mod_eq] at ht
  simp only [decide_eq_false_iff_not] at ht
  have hpow : 2 ^ (8 * j + 7) = 256 ^ j * 128 := by
    rw [Nat.pow_add, Nat.pow_mul]
  rw [hpow, ← Nat.div_div_eq_div_mul] at ht
  set b := (y / 256 ^ j) % 256
  have hb_eq : (y / 256 ^ j) / 128 % 2 = b / 128 := by
    have : y / 256 ^ j = b + 256 * ((y / 256 ^ j) / 256) := by omega
    rw [this]; omega
  rw [hb_eq] at ht
  omega

private def allBytesLt (thr k x : ℕ) : Bool :=
  let m := (256 ^ k - 1) / 255
  (x + (128 - thr) * m) &&& (128 * m) == 0

private lemma allBytesLt_sound {thr k x : ℕ} (ht1 : 1 ≤ thr) (ht2 : thr ≤ 128)
    (hx : ∀ i < k, (x / 256 ^ i) % 256 < 128)
    (h : allBytesLt thr k x = true) :
    ∀ j < k, (x / 256 ^ j) % 256 < thr := by
  intro j hj
  simp only [allBytesLt, ← maskOf_eq k, beq_iff_eq] at h
  have hlt := byte_lt_128_of_land_eq_zero hj h
  rw [byte_add_mul_maskOf hj (by omega) hx] at hlt
  omega

private def pack256 (pred : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => pack256 pred f xs (if pred x then acc + 256 ^ f x else acc)

private lemma byte_add_pow256 {acc k j : ℕ} (hcarry : (acc / 256 ^ k) % 256 < 255) :
    ((acc + 256 ^ k) / 256 ^ j) % 256 = (acc / 256 ^ j) % 256 + if j = k then 1 else 0 := by
  by_cases hj : j = k
  · subst hj
    simp only [↓reduceIte]
    have hp : 0 < 256 ^ j := by positivity
    have : acc + 256 ^ j = acc % 256 ^ j + 256 ^ j * (acc / 256 ^ j + 1) := by
      have := Nat.div_add_mod acc (256 ^ j); ring_nf at *; omega
    rw [this, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt acc hp), zero_add]
    omega
  · simp only [hj, ↓reduceIte, add_zero]
    by_cases hlt : j < k
    · have hp : 0 < 256 ^ j := by positivity
      have hdiv_pow : 256 ^ k = 256 ^ j * 256 ^ (k - j) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      have h256 : 256 ∣ 256 ^ (k - j) := by
        exact dvd_pow_self 256 (by omega)
      obtain ⟨m, hm⟩ := h256
      have : acc + 256 ^ k = acc + (256 * m) * 256 ^ j := by rw [hdiv_pow, hm]; ring
      rw [this, Nat.add_mul_div_right _ _ hp, show 256 * m = m * 256 by ring, Nat.add_mul_mod_self_right]
    · have hgt : k < j := by omega
      have hpk : 0 < 256 ^ k := by positivity
      have hsplit : acc + 256 ^ k = acc % 256 ^ k + 256 ^ k * (acc / 256 ^ k + 1) := by
        have := Nat.div_add_mod acc (256 ^ k); ring_nf at *; omega
      have hdk : (acc + 256 ^ k) / 256 ^ k = acc / 256 ^ k + 1 := by
        rw [hsplit, Nat.add_mul_div_left _ _ hpk, Nat.div_eq_of_lt (Nat.mod_lt acc hpk), zero_add]
      have hdiv_pow : 256 ^ j = 256 ^ k * 256 ^ (j - k) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
      rw [hdiv_pow, ← Nat.div_div_eq_div_mul, hdk, ← Nat.div_div_eq_div_mul]
      have h256 : 256 ∣ 256 ^ (j - k) := dvd_pow_self 256 (by omega)
      obtain ⟨m, hm⟩ := h256
      have : 256 ^ (j - k) = 256 * m := hm
      rw [this, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have : (acc / 256 ^ k + 1) / 256 = (acc / 256 ^ k) / 256 := by omega
      rw [this]

private lemma pack256_byte_aux (pred : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℕ)
    (l : List (ℕ × ℕ)) (acc : ℕ)
    (hacc : ∀ i, (acc / 256 ^ i) % 256 + l.length ≤ 255) (j : ℕ) :
    ((pack256 pred f l acc) / 256 ^ j) % 256 =
      (acc / 256 ^ j) % 256 + (l.filter (fun x => pred x && decide (f x = j))).length := by
  induction l generalizing acc with
  | nil => simp [pack256]
  | cons x xs ih =>
    simp only [pack256, List.filter_cons]
    by_cases hp : pred x = true
    · simp only [hp, ↓reduceIte, Bool.true_and]
      have hcarry : (acc / 256 ^ f x) % 256 < 255 := by
        have := hacc (f x); simp at this; omega
      have hacc' : ∀ i, ((acc + 256 ^ f x) / 256 ^ i) % 256 + xs.length ≤ 255 := by
        intro i
        rw [byte_add_pow256 (by have := hacc (f x); simp at this; omega)]
        have := hacc i; simp at this
        split_ifs <;> omega
      rw [ih (acc + 256 ^ f x) hacc', byte_add_pow256 hcarry]
      by_cases hfj : f x = j
      · simp [hfj]; omega
      · simp [hfj, Ne.symm hfj]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      have hacc' : ∀ i, (acc / 256 ^ i) % 256 + xs.length ≤ 255 := by
        intro i; have := hacc i; simp at this; omega
      rw [ih acc hacc']

private lemma pack256_byte (pred : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℕ)
    (l : List (ℕ × ℕ)) (hl : l.length ≤ 255) (j : ℕ) :
    ((pack256 pred f l 0) / 256 ^ j) % 256 =
      (l.filter (fun x => pred x && decide (f x = j))).length := by
  have := pack256_byte_aux pred f l 0 (by intro i; simp; exact hl) j
  simpa using this

private lemma pack256_byte_le_length (pred : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℕ)
    (l : List (ℕ × ℕ)) (hl : l.length ≤ 255) (j : ℕ) :
    ((pack256 pred f l 0) / 256 ^ j) % 256 ≤ l.length := by
  rw [pack256_byte pred f l hl j]
  exact List.length_filter_le _ _

private lemma mod_add_no_carry (a b j : ℕ)
    (hlow : ∀ i < j, (a / 256 ^ i) % 256 + (b / 256 ^ i) % 256 < 256) :
    a % 256 ^ j + b % 256 ^ j < 256 ^ j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have hi := ih (fun i hi => hlow i (by omega))
    have hj := hlow j (by omega)
    have hsplit : ∀ x, x % 256 ^ (j + 1) = x % 256 ^ j + 256 ^ j * ((x / 256 ^ j) % 256) := by
      intro x
      have hp : 0 < 256 ^ j := by positivity
      have h1 : x = x % 256 ^ j + 256 ^ j * (x / 256 ^ j) := by
        rw [add_comm]; exact (Nat.div_add_mod x (256 ^ j)).symm
      have h2 : x / 256 ^ j = (x / 256 ^ j) % 256 + 256 * (x / 256 ^ j / 256) := by
        rw [add_comm]; exact (Nat.div_add_mod (x / 256 ^ j) 256).symm
      have h3 : x = (x % 256 ^ j + 256 ^ j * ((x / 256 ^ j) % 256)) +
          256 ^ (j + 1) * (x / 256 ^ j / 256) := by
        conv_lhs => rw [h1, h2]
        rw [Nat.pow_succ]; ring
      have hlt : x % 256 ^ j + 256 ^ j * ((x / 256 ^ j) % 256) < 256 ^ (j + 1) := by
        rw [Nat.pow_succ]
        have : x % 256 ^ j < 256 ^ j := Nat.mod_lt x hp
        have : (x / 256 ^ j) % 256 ≤ 255 := by omega
        nlinarith
      conv_lhs => rw [h3]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hsplit a, hsplit b, Nat.pow_succ]
    have h1 : a / 256 ^ j % 256 + b / 256 ^ j % 256 ≤ 255 := by omega
    have h2 : 256 ^ j * (a / 256 ^ j % 256 + b / 256 ^ j % 256) ≤ 256 ^ j * 255 :=
      Nat.mul_le_mul_left _ h1
    linarith

private lemma byte_add_no_carry {a b j : ℕ}
    (ha : (a / 256 ^ j) % 256 + (b / 256 ^ j) % 256 < 256)
    (hlow : ∀ i < j, (a / 256 ^ i) % 256 + (b / 256 ^ i) % 256 < 256) :
    ((a + b) / 256 ^ j) % 256 = (a / 256 ^ j) % 256 + (b / 256 ^ j) % 256 := by
  have hmod : a % 256 ^ j + b % 256 ^ j < 256 ^ j := mod_add_no_carry a b j hlow
  have hp : 0 < 256 ^ j := by positivity
  have hsum : a + b = (a % 256 ^ j + b % 256 ^ j) + 256 ^ j * (a / 256 ^ j + b / 256 ^ j) := by
    have := Nat.div_add_mod a (256 ^ j)
    have := Nat.div_add_mod b (256 ^ j)
    ring_nf at *; omega
  rw [hsum, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hmod, zero_add]
  rw [Nat.add_mod, Nat.mod_eq_of_lt ha]

private lemma byte_div_pow256 (y s j : ℕ) :
    ((y / 256 ^ s) / 256 ^ j) % 256 = (y / 256 ^ (s + j)) % 256 := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-! ## The 100-way `(q, t)` decomposition -/

private def bOf (d t : ℕ) : ℕ :=
  if d ≤ t then 0 else if d ≤ t + 100 then 1 else if d ≤ t + 200 then 2 else 3

private lemma bOf_spec {d t : ℕ} (hd : d ≤ 234) (ht : t < 100) :
    bOf d t ≤ 3 ∧ d ≤ 100 * bOf d t + t ∧ 100 * bOf d t + t - d < 100 := by
  unfold bOf; split_ifs <;> omega

private def valOf (t : ℕ) (p : ℕ × ℕ) : ℕ :=
  let b := bOf p.2 t
  let u := 100 * b + t - p.2
  p.1 + b + 20 - (u / 10 + u % 10)

private lemma valOf_lt_256 {t : ℕ} (ht : t < 100) {p : ℕ × ℕ} (hp : p ∈ trPairs) :
    valOf t p < 256 := by
  obtain ⟨_, hs2, _, hd⟩ := mem_trPairs_props hp
  obtain ⟨hb, _, hu⟩ := bOf_spec hd ht
  dsimp only [valOf]; omega

private lemma valOf_eq_iff {q t : ℕ} (ht : t < 100) {p : ℕ × ℕ} (hp : p ∈ trPairs)
    (hle : p.2 + 10 ≤ 100 * q + t) :
    digitSum (100 * q + t - p.2) = p.1 ↔
      digitSum (q - bOf p.2 t) + bOf p.2 t + 20 = valOf t p := by
  obtain ⟨_, _, _, hd⟩ := mem_trPairs_props hp
  obtain ⟨_, hdu, hu⟩ := bOf_spec hd ht
  have hbq : bOf p.2 t ≤ q := by omega
  have hsub : 100 * q + t - p.2 = (q - bOf p.2 t) * 100 + (100 * bOf p.2 t + t - p.2) := by
    omega
  rw [hsub, digitSum_mul_100_add hu, digitSum_of_lt_100 hu]
  dsimp only [valOf]; omega

/-! ## Case 1: `q ≥ 10` and `q % 10 ≥ 3` (SWAR bound `≤ 5`) -/

private def checkT (t : ℕ) : Bool :=
  let P := pack256 (fun _ => true) (valOf t) trPairs 0
  let m := (256 ^ 256 - 1) / 255
  (P &&& (128 * m) == 0) && allBytesLt 6 256 P

private def checkT10 (lo : ℕ) : Bool :=
  checkT lo && checkT (lo + 1) && checkT (lo + 2) && checkT (lo + 3) && checkT (lo + 4) &&
  checkT (lo + 5) && checkT (lo + 6) && checkT (lo + 7) && checkT (lo + 8) && checkT (lo + 9)

set_option maxRecDepth 8000 in
private lemma checkT_0 : checkT10 0 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkT_10 : checkT10 10 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkT_20 : checkT10 20 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkT_30 : checkT10 30 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkT_40 : checkT10 40 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkT_50 : checkT10 50 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkT_60 : checkT10 60 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkT_70 : checkT10 70 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkT_80 : checkT10 80 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkT_90 : checkT10 90 = true := by rfl

private lemma checkT10_sound {lo t : ℕ} (h : checkT10 lo = true)
    (h1 : lo ≤ t) (h2 : t < lo + 10) : checkT t = true := by
  simp only [checkT10, Bool.and_eq_true] at h
  have : t = lo ∨ t = lo + 1 ∨ t = lo + 2 ∨ t = lo + 3 ∨ t = lo + 4 ∨
         t = lo + 5 ∨ t = lo + 6 ∨ t = lo + 7 ∨ t = lo + 8 ∨ t = lo + 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private lemma checkT_all {t : ℕ} (ht : t < 100) : checkT t = true := by
  by_cases h : t < 10; · exact checkT10_sound checkT_0 (by omega) (by omega)
  by_cases h : t < 20; · exact checkT10_sound checkT_10 (by omega) (by omega)
  by_cases h : t < 30; · exact checkT10_sound checkT_20 (by omega) (by omega)
  by_cases h : t < 40; · exact checkT10_sound checkT_30 (by omega) (by omega)
  by_cases h : t < 50; · exact checkT10_sound checkT_40 (by omega) (by omega)
  by_cases h : t < 60; · exact checkT10_sound checkT_50 (by omega) (by omega)
  by_cases h : t < 70; · exact checkT10_sound checkT_60 (by omega) (by omega)
  by_cases h : t < 80; · exact checkT10_sound checkT_70 (by omega) (by omega)
  by_cases h : t < 90; · exact checkT10_sound checkT_80 (by omega) (by omega)
  exact checkT10_sound checkT_90 (by omega) (by omega)

private lemma filter_valOf_le_five {t v : ℕ} (ht : t < 100) :
    (trPairs.filter (fun p => decide (valOf t p = v))).length ≤ 5 := by
  by_cases hv : v < 256
  · have hchk := checkT_all ht
    unfold checkT at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    have h128 : ∀ i < 256, ((pack256 (fun _ => true) (valOf t) trPairs 0) / 256 ^ i) % 256 < 128 := by
      intro i hi
      have hland : (pack256 (fun _ => true) (valOf t) trPairs 0) &&& (128 * maskOf 256) = 0 := by
        rw [maskOf_eq 256]; exact hchk.1
      exact byte_lt_128_of_land_eq_zero hi hland
    have hall := allBytesLt_sound (by omega) (by omega) h128 hchk.2 v hv
    rw [pack256_byte (fun _ => true) (valOf t) trPairs (by rw [trPairs_length]; omega) v] at hall
    simpa using Nat.lt_succ_iff.1 hall
  · have : trPairs.filter (fun p => decide (valOf t p = v)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp; have := valOf_lt_256 ht hp; simp; omega
    simp [this]

private lemma preimages_le_five_of_mod_ge_three {n : ℕ} (hn : 1000 ≤ n) (hn2 : n < 10 ^ 25)
    (hmod : 3 ≤ (n / 100) % 10) : preimages n ≤ 5 := by
  set q := n / 100
  set t := n % 100
  have ht : t < 100 := by omega
  have hneq : n = 100 * q + t := by omega
  rw [preimages_eq_length_trPairs (by omega) hn2]
  have hsub := length_filter_le_of_imp trPairs
    (fun p => decide (p.2 + 10 ≤ n ∧ digitSum (n - p.2) = p.1))
    (fun p => decide (valOf t p = digitSum q + 20))
    (by
      intro p hp h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨_, _, _, hd⟩ := mem_trPairs_props hp
      obtain ⟨hb, _, _⟩ := bOf_spec hd ht
      have h1 : digitSum (n - p.2) = p.1 := h.2
      rw [hneq] at h1 h
      have hv := (valOf_eq_iff ht hp h.1).1 h1
      have hdsb := digitSum_sub_of_le_mod (q := q) (b := bOf p.2 t) (by omega)
      have hqpos : bOf p.2 t ≤ digitSum q := by
        have := digitSum_step (n := q) (by omega); omega
      omega)
  exact le_trans hsub (filter_valOf_le_five ht)

/-! ## Case 2: `q ≥ 10` and `q % 10 = c ∈ {0, 1, 2}` (SWAR over all `z = 1..25`) -/

private def fpowFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, k => 9 * k
  | fuel + 1, x, k => if x < 10 then 9 * k + x else fpowFuel fuel (x / 10) (k + 1)

private def tighten (lim c t z : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if lim ≤ (minQ (m + 1) z + c) * 100 + t then tighten lim c t z m else m + 1

private lemma tighten_eq_zero_imp {lim c t z m : ℕ} (h : tighten lim c t z m = 0)
    (hm : 1 ≤ m) : lim ≤ (minQ 1 z + c) * 100 + t := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [tighten] at h
    split_ifs at h with hle
    · cases k with
      | zero => exact hle
      | succ k' => exact ih h (by omega)

private def fastM (lim c t z : ℕ) : ℕ :=
  if lim ≤ (minQ 1 z + c) * 100 + t then 0
  else
    let q := (lim - t - 1) / 100
    let d := (q - c) / 10 ^ z
    tighten lim c t z (min 220 (fpowFuel 26 d 0 + 1))

private lemma fastM_eq_zero_imp {lim c t z : ℕ} (h : fastM lim c t z = 0) :
    lim ≤ (minQ 1 z + c) * 100 + t := by
  unfold fastM at h
  split_ifs at h with h1
  · exact h1
  · exact tighten_eq_zero_imp h (by omega)

private def checkZAll (N Y c t z : ℕ) : Bool :=
  let m5 := if z ≤ 2 then fastM 70032 c t z else 0
  let m6 := if z ≤ 10 then fastM 3000000000096 c t z else 0
  let m7 := if z ≤ 14 then fastM 20000000000000046 c t z else 0
  let m8 := if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0
  if m5 == 0 && m6 == 0 && m7 == 0 && m8 == 0 then true
  else
    let S := N + Y / 256 ^ (9 * z)
    let lo := 21 + c
    (m5 == 0 || (decide (70032 ≤ (minQ (m5 + 1) z + c) * 100 + t) && allBytesLt 6 m5 ((S / 256 ^ lo) % 256 ^ m5))) &&
    (m6 == 0 || (decide (3000000000096 ≤ (minQ (m6 + 1) z + c) * 100 + t) && allBytesLt 7 m6 ((S / 256 ^ lo) % 256 ^ m6))) &&
    (m7 == 0 || (decide (20000000000000046 ≤ (minQ (m7 + 1) z + c) * 100 + t) && allBytesLt 8 m7 ((S / 256 ^ lo) % 256 ^ m7))) &&
    (m8 == 0 || (decide (8900000000000000000000127 ≤ (minQ (m8 + 1) z + c) * 100 + t) && allBytesLt 9 m8 ((S / 256 ^ lo) % 256 ^ m8)))

private def checkZLoop (N Y c t : ℕ) : ℕ → Bool
  | 0 => true
  | z + 1 => checkZAll N Y c t (z + 1) && checkZLoop N Y c t z

private def checkCT (c t : ℕ) : Bool :=
  let N := pack256 (fun p => decide (bOf p.2 t ≤ c)) (valOf t) trPairs 0
  let Y := pack256 (fun p => decide (c < bOf p.2 t)) (valOf t) trPairs 0
  checkZLoop N Y c t 22

private def checkCT10 (c lo : ℕ) : Bool :=
  checkCT c lo && checkCT c (lo + 1) && checkCT c (lo + 2) && checkCT c (lo + 3) &&
  checkCT c (lo + 4) && checkCT c (lo + 5) && checkCT c (lo + 6) && checkCT c (lo + 7) &&
  checkCT c (lo + 8) && checkCT c (lo + 9)

set_option maxRecDepth 8000 in
private lemma checkCT_0_0 : checkCT10 0 0 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_0_1 : checkCT10 0 10 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_0_2 : checkCT10 0 20 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_0_3 : checkCT10 0 30 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_0_4 : checkCT10 0 40 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_0_5 : checkCT10 0 50 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_0_6 : checkCT10 0 60 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_0_7 : checkCT10 0 70 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_0_8 : checkCT10 0 80 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_0_9 : checkCT10 0 90 = true := by rfl

set_option maxRecDepth 8000 in
private lemma checkCT_1_0 : checkCT10 1 0 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_1_1 : checkCT10 1 10 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_1_2 : checkCT10 1 20 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_1_3 : checkCT10 1 30 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_1_4 : checkCT10 1 40 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_1_5 : checkCT10 1 50 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_1_6 : checkCT10 1 60 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_1_7 : checkCT10 1 70 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_1_8 : checkCT10 1 80 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_1_9 : checkCT10 1 90 = true := by rfl

set_option maxRecDepth 8000 in
private lemma checkCT_2_0 : checkCT10 2 0 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_2_1 : checkCT10 2 10 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_2_2 : checkCT10 2 20 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_2_3 : checkCT10 2 30 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_2_4 : checkCT10 2 40 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_2_5 : checkCT10 2 50 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_2_6 : checkCT10 2 60 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_2_7 : checkCT10 2 70 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_2_8 : checkCT10 2 80 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkCT_2_9 : checkCT10 2 90 = true := by rfl

private lemma checkCT10_sound {c lo t : ℕ} (h : checkCT10 c lo = true)
    (h1 : lo ≤ t) (h2 : t < lo + 10) : checkCT c t = true := by
  simp only [checkCT10, Bool.and_eq_true] at h
  have : t = lo ∨ t = lo + 1 ∨ t = lo + 2 ∨ t = lo + 3 ∨ t = lo + 4 ∨
         t = lo + 5 ∨ t = lo + 6 ∨ t = lo + 7 ∨ t = lo + 8 ∨ t = lo + 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private lemma checkCT_all {c t : ℕ} (hc : c ≤ 2) (ht : t < 100) : checkCT c t = true := by
  interval_cases c
  · by_cases h : t < 10; · exact checkCT10_sound checkCT_0_0 (by omega) (by omega)
    by_cases h : t < 20; · exact checkCT10_sound checkCT_0_1 (by omega) (by omega)
    by_cases h : t < 30; · exact checkCT10_sound checkCT_0_2 (by omega) (by omega)
    by_cases h : t < 40; · exact checkCT10_sound checkCT_0_3 (by omega) (by omega)
    by_cases h : t < 50; · exact checkCT10_sound checkCT_0_4 (by omega) (by omega)
    by_cases h : t < 60; · exact checkCT10_sound checkCT_0_5 (by omega) (by omega)
    by_cases h : t < 70; · exact checkCT10_sound checkCT_0_6 (by omega) (by omega)
    by_cases h : t < 80; · exact checkCT10_sound checkCT_0_7 (by omega) (by omega)
    by_cases h : t < 90; · exact checkCT10_sound checkCT_0_8 (by omega) (by omega)
    exact checkCT10_sound checkCT_0_9 (by omega) (by omega)
  · by_cases h : t < 10; · exact checkCT10_sound checkCT_1_0 (by omega) (by omega)
    by_cases h : t < 20; · exact checkCT10_sound checkCT_1_1 (by omega) (by omega)
    by_cases h : t < 30; · exact checkCT10_sound checkCT_1_2 (by omega) (by omega)
    by_cases h : t < 40; · exact checkCT10_sound checkCT_1_3 (by omega) (by omega)
    by_cases h : t < 50; · exact checkCT10_sound checkCT_1_4 (by omega) (by omega)
    by_cases h : t < 60; · exact checkCT10_sound checkCT_1_5 (by omega) (by omega)
    by_cases h : t < 70; · exact checkCT10_sound checkCT_1_6 (by omega) (by omega)
    by_cases h : t < 80; · exact checkCT10_sound checkCT_1_7 (by omega) (by omega)
    by_cases h : t < 90; · exact checkCT10_sound checkCT_1_8 (by omega) (by omega)
    exact checkCT10_sound checkCT_1_9 (by omega) (by omega)
  · by_cases h : t < 10; · exact checkCT10_sound checkCT_2_0 (by omega) (by omega)
    by_cases h : t < 20; · exact checkCT10_sound checkCT_2_1 (by omega) (by omega)
    by_cases h : t < 30; · exact checkCT10_sound checkCT_2_2 (by omega) (by omega)
    by_cases h : t < 40; · exact checkCT10_sound checkCT_2_3 (by omega) (by omega)
    by_cases h : t < 50; · exact checkCT10_sound checkCT_2_4 (by omega) (by omega)
    by_cases h : t < 60; · exact checkCT10_sound checkCT_2_5 (by omega) (by omega)
    by_cases h : t < 70; · exact checkCT10_sound checkCT_2_6 (by omega) (by omega)
    by_cases h : t < 80; · exact checkCT10_sound checkCT_2_7 (by omega) (by omega)
    by_cases h : t < 90; · exact checkCT10_sound checkCT_2_8 (by omega) (by omega)
    exact checkCT10_sound checkCT_2_9 (by omega) (by omega)

private lemma checkZLoop_sound {N Y c t K z : ℕ} (h : checkZLoop N Y c t K = true)
    (hz1 : 1 ≤ z) (hz2 : z ≤ K) : checkZAll N Y c t z = true := by
  induction K with
  | zero => omega
  | succ K ih =>
    simp only [checkZLoop, Bool.and_eq_true] at h
    by_cases hz : z = K + 1
    · subst hz; exact h.1
    · exact ih h.2 (by omega)

private lemma check_branch_sound {N Y c t z lim thr m n A0 : ℕ}
    (_ht : t < 100) (hA0 : 1 ≤ A0)
    (hn_ge : (minQ A0 z + c) * 100 + t ≤ n)
    (_hna : ((N / 256 ^ (21 + c + (A0 - 1))) % 256) = (trPairs.filter (fun p => decide (bOf p.2 t ≤ c) && decide (valOf t p = A0 + c + 20))).length)
    (_hnb : ((Y / 256 ^ (21 + c + (A0 - 1) + 9 * z)) % 256) = (trPairs.filter (fun p => decide (c < bOf p.2 t) && decide (valOf t p = A0 + c + 20 + 9 * z))).length)
    (hN_le : ∀ i, (N / 256 ^ i) % 256 ≤ 5)
    (hY_le : ∀ i, (Y / 256 ^ i) % 256 ≤ 5)
    (hthr1 : 1 ≤ thr) (hthr2 : thr ≤ 128)
    (hcond : (m == 0 || (decide (lim ≤ (minQ (m + 1) z + c) * 100 + t) &&
      allBytesLt thr m (((N + Y / 256 ^ (9 * z)) / 256 ^ (21 + c)) % 256 ^ m))) = true)
    (hlim : n < lim)
    (hm_zero : m = 0 → lim ≤ (minQ 1 z + c) * 100 + t) :
    ((N / 256 ^ (21 + c + (A0 - 1))) % 256) +
    ((Y / 256 ^ (21 + c + (A0 - 1) + 9 * z)) % 256) < thr := by
  by_cases hm0 : m = 0
  · have h1 := hm_zero hm0
    have h2 : minQ 1 z ≤ minQ A0 z := minQ_mono hA0
    have h3 : (minQ 1 z + c) * 100 + t ≤ n := le_trans (Nat.mul_le_mul_right 100 (by omega) |> fun x => by omega) hn_ge
    omega
  · simp only [Bool.or_eq_true, beq_iff_eq, hm0, false_or, Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hA0_le : A0 ≤ m := by
      by_contra hgt; push Not at hgt
      have h1 : minQ (m + 1) z ≤ minQ A0 z := minQ_mono (by omega)
      have h2 : (minQ (m + 1) z + c) * 100 + t ≤ n := by
        have := Nat.mul_le_mul_right 100 (Nat.add_le_add_right h1 c); omega
      omega
    set S := N + Y / 256 ^ (9 * z)
    set S' := (S / 256 ^ (21 + c)) % 256 ^ m
    have hS_byte : ∀ i, (S / 256 ^ i) % 256 = (N / 256 ^ i) % 256 + (Y / 256 ^ (i + 9 * z)) % 256 := by
      intro i
      rw [byte_add_no_carry]
      · rw [byte_div_pow256, add_comm (9 * z) i]
      · rw [byte_div_pow256]; have := hN_le i; have := hY_le (9 * z + i); omega
      · intro k _; rw [byte_div_pow256]; have := hN_le k; have := hY_le (9 * z + k); omega
    have hS'_byte : ∀ i < m, (S' / 256 ^ i) % 256 = (N / 256 ^ (21 + c + i)) % 256 + (Y / 256 ^ (21 + c + i + 9 * z)) % 256 := by
      intro i hi
      have hmod_div : ((S / 256 ^ (21 + c)) % 256 ^ m) / 256 ^ i % 256 =
          (S / 256 ^ (21 + c)) / 256 ^ i % 256 := by
        have hpow : 256 ^ m = 256 ^ i * 256 ^ (m - i) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
        obtain ⟨k, hk⟩ := dvd_pow_self 256 (show m - i ≠ 0 by omega)
        set X := S / 256 ^ (21 + c)
        have hX : X = X % 256 ^ m + 256 ^ m * (X / 256 ^ m) := by
          rw [add_comm]; exact (Nat.div_add_mod X (256 ^ m)).symm
        have hpm : 256 ^ m = 256 ^ i * (256 * k) := by rw [hpow, hk]
        have hX' : X = X % 256 ^ m + (256 * k * (X / 256 ^ m)) * 256 ^ i := by
          conv_lhs => rw [hX]
          rw [hpm]; ring
        conv_rhs => rw [hX']
        rw [Nat.add_mul_div_right _ _ (by positivity)]
        have hre2 : (X % 256 ^ m) / 256 ^ i + 256 * k * (X / 256 ^ m) =
            (X % 256 ^ m) / 256 ^ i + 256 * (k * (X / 256 ^ m)) := by ring
        rw [hre2, Nat.add_mul_mod_self_left]
      rw [hmod_div, byte_div_pow256, hS_byte]
    have hlt := allBytesLt_sound hthr1 hthr2
      (by intro i hi; rw [hS'_byte i hi]; have := hN_le (21 + c + i); have := hY_le (21 + c + i + 9 * z); omega)
      hcond.2 (A0 - 1) (by omega)
    rw [hS'_byte (A0 - 1) (by omega)] at hlt
    exact hlt

private lemma preimages_bound_of_mod_le_two {n : ℕ} (hn : 1000 ≤ n) (hn2 : n < 10 ^ 25)
    (hmod : (n / 100) % 10 ≤ 2) :
    (preimages n < 6 ∨ 70032 ≤ n) ∧
    (preimages n < 7 ∨ 3000000000096 ≤ n) ∧
    (preimages n < 8 ∨ 20000000000000046 ≤ n) ∧
    (preimages n < 9 ∨ 8900000000000000000000127 ≤ n) := by
  set q := n / 100
  set t := n % 100
  set c := q % 10
  have ht : t < 100 := by omega
  have hneq : n = 100 * q + t := by omega
  have hqp_pos : 0 < q - c := by omega
  obtain ⟨z, q0, hqp_eq, hq0_pos, hq0_nd⟩ := exists_factor_pow_ten hqp_pos
  have hz_pos : 1 ≤ z := by
    by_contra hz0; have hz_eq : z = 0 := by omega
    rw [hz_eq] at hqp_eq; simp at hqp_eq; omega
  have hq_eq : q = q0 * 10 ^ z + c := by omega
  have h10z : 10 ≤ 10 ^ z := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ z := Nat.pow_le_pow_right (by omega) hz_pos
  have hz_le22 : z ≤ 22 := by
    by_contra hgt
    have : 10 ^ 23 ≤ 10 ^ z := Nat.pow_le_pow_right (by omega) (by omega)
    have : 10 ^ 23 ≤ q0 * 10 ^ z := le_trans this (Nat.le_mul_of_pos_left _ hq0_pos)
    have : 10 ^ 25 = 100 * 10 ^ 23 := by norm_num
    omega
  set A0 := digitSum q0
  have hA0_pos : 1 ≤ A0 := digitSum_pos hq0_pos
  have hA_eq : digitSum q = A0 + c := by
    rw [hq_eq, digitSum_mul_pow_add (by omega : c < 10 ^ z)]
    congr 1; exact digitSum_of_lt_ten (by omega)
  set pNo : ℕ × ℕ → Bool := fun p => decide (bOf p.2 t ≤ c)
  set pYes : ℕ × ℕ → Bool := fun p => decide (c < bOf p.2 t)
  set N := pack256 pNo (valOf t) trPairs 0
  set Y := pack256 pYes (valOf t) trPairs 0
  have hna : (N / 256 ^ (21 + c + (A0 - 1))) % 256 =
      (trPairs.filter (fun p => pNo p && decide (valOf t p = A0 + c + 20))).length := by
    have he : 21 + c + (A0 - 1) = A0 + c + 20 := by omega
    rw [he]; exact pack256_byte pNo (valOf t) trPairs (by rw [trPairs_length]; omega) _
  have hnb : (Y / 256 ^ (21 + c + (A0 - 1) + 9 * z)) % 256 =
      (trPairs.filter (fun p => pYes p && decide (valOf t p = A0 + c + 20 + 9 * z))).length := by
    have he : 21 + c + (A0 - 1) + 9 * z = A0 + c + 20 + 9 * z := by omega
    rw [he]; exact pack256_byte pYes (valOf t) trPairs (by rw [trPairs_length]; omega) _
  have hpre_le : preimages n ≤
      (N / 256 ^ (21 + c + (A0 - 1))) % 256 + (Y / 256 ^ (21 + c + (A0 - 1) + 9 * z)) % 256 := by
    rw [hna, hnb, preimages_eq_length_trPairs (by omega) hn2]
    refine length_filter_split trPairs
      (fun p => decide (p.2 + 10 ≤ n ∧ digitSum (n - p.2) = p.1))
      (fun p => pNo p && decide (valOf t p = A0 + c + 20))
      (fun p => pYes p && decide (valOf t p = A0 + c + 20 + 9 * z))
      (by
        intro p hp h
        simp only [decide_eq_true_eq, Bool.and_eq_true, pNo, pYes] at h ⊢
        obtain ⟨_, _, _, hd⟩ := mem_trPairs_props hp
        obtain ⟨hb3, _, _⟩ := bOf_spec hd ht
        have h1 : digitSum (n - p.2) = p.1 := h.2
        rw [hneq] at h1 h
        have hv := (valOf_eq_iff ht hp h.1).1 h1
        by_cases hbc : bOf p.2 t ≤ c
        · left
          refine ⟨hbc, ?_⟩
          have hdsb := digitSum_sub_of_le_mod (q := q) (b := bOf p.2 t) (by omega)
          rw [hdsb, hA_eq] at hv; omega
        · right
          refine ⟨by omega, ?_⟩
          have hdsb := digitSum_sub_of_borrow (b := bOf p.2 t) hq_eq hz_pos hq0_pos hq0_nd (by omega) (by omega) (by omega)
          rw [hA_eq] at hdsb
          omega)
  have hN_le5 : ∀ i, (N / 256 ^ i) % 256 ≤ 5 := by
    intro i
    rw [pack256_byte pNo (valOf t) trPairs (by rw [trPairs_length]; omega) i]
    exact le_trans (length_filter_le_of_imp trPairs _ (fun p => decide (valOf t p = i))
      (by intro p _ h; simp only [Bool.and_eq_true] at h; exact h.2)) (filter_valOf_le_five ht)
  have hY_le5 : ∀ i, (Y / 256 ^ i) % 256 ≤ 5 := by
    intro i
    rw [pack256_byte pYes (valOf t) trPairs (by rw [trPairs_length]; omega) i]
    exact le_trans (length_filter_le_of_imp trPairs _ (fun p => decide (valOf t p = i))
      (by intro p _ h; simp only [Bool.and_eq_true] at h; exact h.2)) (filter_valOf_le_five ht)
  have hn_ge : (minQ A0 z + c) * 100 + t ≤ n := by
    have hmq : minQ A0 z ≤ q0 * 10 ^ z := minQ_le (q0 := q0) (z := z) hq0_pos
    have : minQ A0 z + c ≤ q := by omega
    have : (minQ A0 z + c) * 100 ≤ q * 100 := Nat.mul_le_mul_right 100 this
    omega
  have hchk := checkZLoop_sound (checkCT_all hmod ht) hz_pos hz_le22
  unfold checkZAll at hchk
  have hne : ¬ (
      (if z ≤ 2 then fastM 70032 c t z else 0) == 0 &&
      (if z ≤ 10 then fastM 3000000000096 c t z else 0) == 0 &&
      (if z ≤ 14 then fastM 20000000000000046 c t z else 0) == 0 &&
      (if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0) == 0) = true →
      ((if z ≤ 2 then fastM 70032 c t z else 0) == 0 || (decide (70032 ≤ (minQ ((if z ≤ 2 then fastM 70032 c t z else 0) + 1) z + c) * 100 + t) && allBytesLt 6 (if z ≤ 2 then fastM 70032 c t z else 0) (((N + Y / 256 ^ (9 * z)) / 256 ^ (21 + c)) % 256 ^ (if z ≤ 2 then fastM 70032 c t z else 0)))) = true ∧
      ((if z ≤ 10 then fastM 3000000000096 c t z else 0) == 0 || (decide (3000000000096 ≤ (minQ ((if z ≤ 10 then fastM 3000000000096 c t z else 0) + 1) z + c) * 100 + t) && allBytesLt 7 (if z ≤ 10 then fastM 3000000000096 c t z else 0) (((N + Y / 256 ^ (9 * z)) / 256 ^ (21 + c)) % 256 ^ (if z ≤ 10 then fastM 3000000000096 c t z else 0)))) = true ∧
      ((if z ≤ 14 then fastM 20000000000000046 c t z else 0) == 0 || (decide (20000000000000046 ≤ (minQ ((if z ≤ 14 then fastM 20000000000000046 c t z else 0) + 1) z + c) * 100 + t) && allBytesLt 8 (if z ≤ 14 then fastM 20000000000000046 c t z else 0) (((N + Y / 256 ^ (9 * z)) / 256 ^ (21 + c)) % 256 ^ (if z ≤ 14 then fastM 20000000000000046 c t z else 0)))) = true ∧
      ((if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0) == 0 || (decide (8900000000000000000000127 ≤ (minQ ((if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0) + 1) z + c) * 100 + t) && allBytesLt 9 (if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0) (((N + Y / 256 ^ (9 * z)) / 256 ^ (21 + c)) % 256 ^ (if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0)))) = true := by
    intro hfalse
    dsimp only at hchk
    rw [if_neg hfalse] at hchk
    simp only [Bool.and_eq_true] at hchk
    exact ⟨hchk.1.1.1, hchk.1.1.2, hchk.1.2, hchk.2⟩
  have hbranch :
      ((if z ≤ 2 then fastM 70032 c t z else 0) == 0 || (decide (70032 ≤ (minQ ((if z ≤ 2 then fastM 70032 c t z else 0) + 1) z + c) * 100 + t) && allBytesLt 6 (if z ≤ 2 then fastM 70032 c t z else 0) (((N + Y / 256 ^ (9 * z)) / 256 ^ (21 + c)) % 256 ^ (if z ≤ 2 then fastM 70032 c t z else 0)))) = true ∧
      ((if z ≤ 10 then fastM 3000000000096 c t z else 0) == 0 || (decide (3000000000096 ≤ (minQ ((if z ≤ 10 then fastM 3000000000096 c t z else 0) + 1) z + c) * 100 + t) && allBytesLt 7 (if z ≤ 10 then fastM 3000000000096 c t z else 0) (((N + Y / 256 ^ (9 * z)) / 256 ^ (21 + c)) % 256 ^ (if z ≤ 10 then fastM 3000000000096 c t z else 0)))) = true ∧
      ((if z ≤ 14 then fastM 20000000000000046 c t z else 0) == 0 || (decide (20000000000000046 ≤ (minQ ((if z ≤ 14 then fastM 20000000000000046 c t z else 0) + 1) z + c) * 100 + t) && allBytesLt 8 (if z ≤ 14 then fastM 20000000000000046 c t z else 0) (((N + Y / 256 ^ (9 * z)) / 256 ^ (21 + c)) % 256 ^ (if z ≤ 14 then fastM 20000000000000046 c t z else 0)))) = true ∧
      ((if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0) == 0 || (decide (8900000000000000000000127 ≤ (minQ ((if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0) + 1) z + c) * 100 + t) && allBytesLt 9 (if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0) (((N + Y / 256 ^ (9 * z)) / 256 ^ (21 + c)) % 256 ^ (if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0)))) = true := by
    by_cases h0 : (
      (if z ≤ 2 then fastM 70032 c t z else 0) == 0 &&
      (if z ≤ 10 then fastM 3000000000096 c t z else 0) == 0 &&
      (if z ≤ 14 then fastM 20000000000000046 c t z else 0) == 0 &&
      (if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0) == 0) = true
    · simp only [Bool.and_eq_true] at h0
      exact ⟨by simp [h0.1.1.1], by simp [h0.1.1.2], by simp [h0.1.2], by simp [h0.2]⟩
    · exact hne h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hlt : n < 70032
    · left
      have hm0 : (if z ≤ 2 then fastM 70032 c t z else 0) = 0 → 70032 ≤ (minQ 1 z + c) * 100 + t := by
        intro hz0
        by_cases h2 : z ≤ 2
        · simp only [h2, ↓reduceIte] at hz0; exact fastM_eq_zero_imp hz0
        · have : 10 ^ 3 ≤ 10 ^ z := Nat.pow_le_pow_right (by omega) (by omega)
          have : 1000 ≤ minQ 1 z := by simp [minQ]; omega
          omega
      exact lt_of_le_of_lt hpre_le
        (check_branch_sound ht hA0_pos hn_ge hna hnb hN_le5 hY_le5 (by omega) (by omega)
          hbranch.1 hlt hm0)
    · right; omega
  · by_cases hlt : n < 3000000000096
    · left
      have hm0 : (if z ≤ 10 then fastM 3000000000096 c t z else 0) = 0 → 3000000000096 ≤ (minQ 1 z + c) * 100 + t := by
        intro hz0
        by_cases h2 : z ≤ 10
        · simp only [h2, ↓reduceIte] at hz0; exact fastM_eq_zero_imp hz0
        · have : 10 ^ 11 ≤ 10 ^ z := Nat.pow_le_pow_right (by omega) (by omega)
          have : 10 ^ 11 ≤ minQ 1 z := by simp [minQ]; omega
          omega
      exact lt_of_le_of_lt hpre_le
        (check_branch_sound ht hA0_pos hn_ge hna hnb hN_le5 hY_le5 (by omega) (by omega)
          hbranch.2.1 hlt hm0)
    · right; omega
  · by_cases hlt : n < 20000000000000046
    · left
      have hm0 : (if z ≤ 14 then fastM 20000000000000046 c t z else 0) = 0 → 20000000000000046 ≤ (minQ 1 z + c) * 100 + t := by
        intro hz0
        by_cases h2 : z ≤ 14
        · simp only [h2, ↓reduceIte] at hz0; exact fastM_eq_zero_imp hz0
        · have : 10 ^ 15 ≤ 10 ^ z := Nat.pow_le_pow_right (by omega) (by omega)
          have : 10 ^ 15 ≤ minQ 1 z := by simp [minQ]; omega
          omega
      exact lt_of_le_of_lt hpre_le
        (check_branch_sound ht hA0_pos hn_ge hna hnb hN_le5 hY_le5 (by omega) (by omega)
          hbranch.2.2.1 hlt hm0)
    · right; omega
  · by_cases hlt : n < 8900000000000000000000127
    · left
      have hm0 : (if z ≤ 22 then fastM 8900000000000000000000127 c t z else 0) = 0 → 8900000000000000000000127 ≤ (minQ 1 z + c) * 100 + t := by
        intro hz0
        by_cases h2 : z ≤ 22
        · simp only [h2, ↓reduceIte] at hz0; exact fastM_eq_zero_imp hz0
        · omega
      exact lt_of_le_of_lt hpre_le
        (check_branch_sound ht hA0_pos hn_ge hna hnb hN_le5 hY_le5 (by omega) (by omega)
          hbranch.2.2.2 hlt hm0)
    · right; omega

/-! ## Small range `10 ≤ n < 1000` -/

private def trSmall : List (ℕ × ℕ) :=
  (List.range' 1 27).map (fun s => (s, trFuel 5 s))

private def preSmall (n : ℕ) : ℕ :=
  (trSmall.filter (fun p => decide (p.2 + 10 ≤ n && dsFuel 3 (n - p.2) == p.1))).length

private lemma preimages_eq_preSmall {n : ℕ} (hn : 10 ≤ n) (hn2 : n < 1000) :
    preimages n = preSmall n := by
  have hS : ∀ m ≤ n, digitSum m ≤ 27 := fun m hm =>
    digitSum_le_nine_mul (m := m) (k := 3) (by norm_num; omega)
  rw [preimages_eq_card_s hn hS]
  unfold preSmall
  have hkeys : trSmall.map Prod.fst = List.range' 1 27 := by
    simp [trSmall, List.map_map, Function.comp_def]
  have hfn : (trSmall.filter
      (fun p => decide (p.2 + 10 ≤ n && dsFuel 3 (n - p.2) == p.1))).Nodup :=
    List.Nodup.filter _ (List.Nodup.of_map Prod.fst (by rw [hkeys]; exact List.nodup_range'))
  rw [← List.toFinset_card_of_nodup hfn]
  refine Finset.card_bij (fun s _ => (s, tr s)) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    have hmem : (s, tr s) ∈ trSmall := by
      simp only [trSmall, List.mem_map, List.mem_range']
      exact ⟨s, ⟨s - 1, by omega, by omega⟩, by simp [tr_eq_trFuel5 (by omega : s < 1000)]⟩
    refine ⟨hmem, hs.2.1, ?_⟩
    have hds : digitSum (n - tr s) = dsFuel 3 (n - tr s) := digitSum_eq_dsFuel (by norm_num; omega)
    rw [← hds]; exact hs.2.2
  · intro s₁ _ s₂ _ h; exact congrArg Prod.fst h
  · intro p hp
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hp
    simp only [trSmall, List.mem_map, List.mem_range'] at hp
    obtain ⟨⟨s, ⟨i, hi, rfl⟩, rfl⟩, hle, hds_eq⟩ := hp
    dsimp only at hle hds_eq
    simp only [one_mul] at hle hds_eq
    have htr : tr (1 + i) = trFuel 5 (1 + i) := tr_eq_trFuel5 (by omega)
    refine ⟨1 + i, ?_, by simp [htr]⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hds : digitSum (n - trFuel 5 (1 + i)) = dsFuel 3 (n - trFuel 5 (1 + i)) :=
      digitSum_eq_dsFuel (by norm_num; omega)
    exact ⟨⟨by omega, by omega⟩, by rw [htr]; exact ⟨hle, by rw [hds]; exact hds_eq⟩⟩

private def checkSmallN (n : ℕ) : Bool :=
  let p := preSmall n
  decide (p < 2 ∨ 30 ≤ n) &&
  decide (p < 3 ∨ 66 ≤ n) &&
  decide (p < 4 ∨ 204 ≤ n) &&
  decide (p < 5 ∨ 819 ≤ n) &&
  decide (p < 6)

private def checkSmallRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkSmallN lo && checkSmallRange (lo + 1) k

set_option maxRecDepth 8000 in
private lemma checkSmall_0 : checkSmallRange 10 90 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkSmall_1 : checkSmallRange 100 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkSmall_2 : checkSmallRange 200 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkSmall_3 : checkSmallRange 300 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkSmall_4 : checkSmallRange 400 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkSmall_5 : checkSmallRange 500 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkSmall_6 : checkSmallRange 600 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkSmall_7 : checkSmallRange 700 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkSmall_8 : checkSmallRange 800 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma checkSmall_9 : checkSmallRange 900 100 = true := by rfl

private lemma checkSmallRange_sound {lo k n : ℕ} (h : checkSmallRange lo k = true)
    (h1 : lo ≤ n) (h2 : n < lo + k) : checkSmallN n = true := by
  induction k generalizing lo with
  | zero => omega
  | succ k ih =>
    simp only [checkSmallRange, Bool.and_eq_true] at h
    by_cases hn : n = lo
    · subst hn; exact h.1
    · exact ih h.2 (by omega) (by omega)

private lemma checkSmall_all {n : ℕ} (h1 : 10 ≤ n) (h2 : n < 1000) : checkSmallN n = true := by
  by_cases h : n < 100; · exact checkSmallRange_sound checkSmall_0 (by omega) (by omega)
  by_cases h : n < 200; · exact checkSmallRange_sound checkSmall_1 (by omega) (by omega)
  by_cases h : n < 300; · exact checkSmallRange_sound checkSmall_2 (by omega) (by omega)
  by_cases h : n < 400; · exact checkSmallRange_sound checkSmall_3 (by omega) (by omega)
  by_cases h : n < 500; · exact checkSmallRange_sound checkSmall_4 (by omega) (by omega)
  by_cases h : n < 600; · exact checkSmallRange_sound checkSmall_5 (by omega) (by omega)
  by_cases h : n < 700; · exact checkSmallRange_sound checkSmall_6 (by omega) (by omega)
  by_cases h : n < 800; · exact checkSmallRange_sound checkSmall_7 (by omega) (by omega)
  by_cases h : n < 900; · exact checkSmallRange_sound checkSmall_8 (by omega) (by omega)
  exact checkSmallRange_sound checkSmall_9 (by omega) (by omega)

/-! ## Exact preimage counts for the 9 records -/

private lemma preimages_eq_dsFuel25 {n : ℕ} (hn : 10 ≤ n) (hn2 : n < 10 ^ 25) :
    preimages n =
      (trPairs.filter (fun p => decide (p.2 + 10 ≤ n && dsFuel 25 (n - p.2) == p.1))).length := by
  rw [preimages_eq_length_trPairs hn hn2]
  congr 2; ext p
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  have hds : digitSum (n - p.2) = dsFuel 25 (n - p.2) := digitSum_eq_dsFuel (by omega)
  rw [hds]

private lemma pre_r0 : preimages 1 = 1 := preimages_of_lt_ten (by omega) (by omega)
private lemma pre_r1 : preimages 30 = 2 := by rw [preimages_eq_preSmall (by omega) (by omega)]; rfl
private lemma pre_r2 : preimages 66 = 3 := by rw [preimages_eq_preSmall (by omega) (by omega)]; rfl
private lemma pre_r3 : preimages 204 = 4 := by rw [preimages_eq_preSmall (by omega) (by omega)]; rfl
private lemma pre_r4 : preimages 819 = 5 := by rw [preimages_eq_preSmall (by omega) (by omega)]; rfl
set_option maxRecDepth 8000 in
private lemma pre_r5 : preimages 70032 = 6 := by
  rw [preimages_eq_dsFuel25 (by omega) (by norm_num)]; rfl
set_option maxRecDepth 8000 in
private lemma pre_r6 : preimages 3000000000096 = 7 := by
  rw [preimages_eq_dsFuel25 (by omega) (by norm_num)]; rfl
set_option maxRecDepth 8000 in
private lemma pre_r7 : preimages 20000000000000046 = 8 := by
  rw [preimages_eq_dsFuel25 (by omega) (by norm_num)]; rfl
set_option maxRecDepth 8000 in
private lemma pre_r8 : preimages 8900000000000000000000127 = 9 := by
  rw [preimages_eq_dsFuel25 (by omega) (by norm_num)]; rfl

/-! ## Global bound below each record -/

private lemma pre_lt_of_lt_rec {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 10 ^ 25) :
    (n < 30 → preimages n < 2) ∧
    (n < 66 → preimages n < 3) ∧
    (n < 204 → preimages n < 4) ∧
    (n < 819 → preimages n < 5) ∧
    (n < 70032 → preimages n < 6) ∧
    (n < 3000000000096 → preimages n < 7) ∧
    (n < 20000000000000046 → preimages n < 8) ∧
    (n < 8900000000000000000000127 → preimages n < 9) := by
  by_cases h10 : n < 10
  · have hp := preimages_of_lt_ten hn1 h10
    exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
           fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
  · by_cases h1000 : n < 1000
    · have hc := checkSmall_all (by omega) h1000
      unfold checkSmallN at hc
      rw [← preimages_eq_preSmall (by omega) h1000] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨fun h => by rcases hc.1.1.1.1 with p | g <;> omega,
              fun h => by rcases hc.1.1.1.2 with p | g <;> omega,
              fun h => by rcases hc.1.1.2 with p | g <;> omega,
              fun h => by rcases hc.1.2 with p | g <;> omega,
              fun _ => hc.2,
              fun _ => by have := hc.2; omega,
              fun _ => by have := hc.2; omega,
              fun _ => by have := hc.2; omega⟩
    · by_cases hm : 3 ≤ (n / 100) % 10
      · have hp := preimages_le_five_of_mod_ge_three (by omega) hn2 hm
        exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
               fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
      · have hbd := preimages_bound_of_mod_le_two (by omega) hn2 (by omega)
        exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
               fun h => by rcases hbd.1 with p | g <;> omega,
               fun h => by rcases hbd.2.1 with p | g <;> omega,
               fun h => by rcases hbd.2.2.1 with p | g <;> omega,
               fun h => by rcases hbd.2.2.2 with p | g <;> omega⟩

private def recSet : Finset ℕ :=
  {1, 30, 66, 204, 819, 70032, 3000000000096, 20000000000000046, 8900000000000000000000127}

private lemma isRecord_iff_mem {n : ℕ} (hn : n ≤ 8900000000000000000000127) :
    IsRecord n ↔ n ∈ recSet := by
  have h10 : n < 10 ^ 25 := by omega
  constructor
  · rintro ⟨hpos, hmax⟩
    by_contra hnot
    have hlt : n < 8900000000000000000000127 := by
      have : n ≠ 8900000000000000000000127 := fun he => hnot (by simp [recSet, he])
      omega
    have hb := pre_lt_of_lt_rec hpos h10
    by_cases c1 : n < 30
    · have : n ≠ 1 := fun he => hnot (by simp [recSet, he])
      have := hmax 1 (by omega) (by omega); have := pre_r0; have := hb.1 c1; omega
    by_cases c2 : n < 66
    · have : n ≠ 30 := fun he => hnot (by simp [recSet, he])
      have := hmax 30 (by omega) (by omega); have := pre_r1; have := hb.2.1 c2; omega
    by_cases c3 : n < 204
    · have : n ≠ 66 := fun he => hnot (by simp [recSet, he])
      have := hmax 66 (by omega) (by omega); have := pre_r2; have := hb.2.2.1 c3; omega
    by_cases c4 : n < 819
    · have : n ≠ 204 := fun he => hnot (by simp [recSet, he])
      have := hmax 204 (by omega) (by omega); have := pre_r3; have := hb.2.2.2.1 c4; omega
    by_cases c5 : n < 70032
    · have : n ≠ 819 := fun he => hnot (by simp [recSet, he])
      have := hmax 819 (by omega) (by omega); have := pre_r4; have := hb.2.2.2.2.1 c5; omega
    by_cases c6 : n < 3000000000096
    · have : n ≠ 70032 := fun he => hnot (by simp [recSet, he])
      have := hmax 70032 (by omega) (by omega); have := pre_r5; have := hb.2.2.2.2.2.1 c6; omega
    by_cases c7 : n < 20000000000000046
    · have : n ≠ 3000000000096 := fun he => hnot (by simp [recSet, he])
      have := hmax 3000000000096 (by omega) (by omega); have := pre_r6; have := hb.2.2.2.2.2.2.1 c7; omega
    · have : n ≠ 20000000000000046 := fun he => hnot (by simp [recSet, he])
      have := hmax 20000000000000046 (by omega) (by omega); have := pre_r7; have := hb.2.2.2.2.2.2.2 hlt; omega
  · intro hmem
    simp only [recSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, fun m hm1 hm2 => by omega⟩
    · exact ⟨by omega, fun m hm1 hm2 => by
        rw [pre_r1]; exact (pre_lt_of_lt_rec hm1 (by omega)).1 hm2⟩
    · exact ⟨by omega, fun m hm1 hm2 => by
        rw [pre_r2]; exact (pre_lt_of_lt_rec hm1 (by omega)).2.1 hm2⟩
    · exact ⟨by omega, fun m hm1 hm2 => by
        rw [pre_r3]; exact (pre_lt_of_lt_rec hm1 (by omega)).2.2.1 hm2⟩
    · exact ⟨by omega, fun m hm1 hm2 => by
        rw [pre_r4]; exact (pre_lt_of_lt_rec hm1 (by omega)).2.2.2.1 hm2⟩
    · exact ⟨by omega, fun m hm1 hm2 => by
        rw [pre_r5]; exact (pre_lt_of_lt_rec hm1 (by omega)).2.2.2.2.1 hm2⟩
    · exact ⟨by omega, fun m hm1 hm2 => by
        rw [pre_r6]; exact (pre_lt_of_lt_rec hm1 (by omega)).2.2.2.2.2.1 hm2⟩
    · exact ⟨by omega, fun m hm1 hm2 => by
        rw [pre_r7]; exact (pre_lt_of_lt_rec hm1 (by omega)).2.2.2.2.2.2.1 hm2⟩
    · exact ⟨by omega, fun m hm1 hm2 => by
        rw [pre_r8]; exact (pre_lt_of_lt_rec hm1 (by omega)).2.2.2.2.2.2.2 hm2⟩

private lemma count_isRecord_7 :
    @Nat.count IsRecord (Classical.decPred IsRecord) 20000000000000046 = 7 := by
  classical
  rw [Nat.count_eq_card_filter_range]
  have heq : (Finset.range 20000000000000046).filter IsRecord =
      {1, 30, 66, 204, 819, 70032, 3000000000096} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hr⟩
      have := (isRecord_iff_mem (by omega)).1 hr
      simp only [recSet, Finset.mem_insert, Finset.mem_singleton] at this; omega
    · intro h
      refine ⟨by omega, (isRecord_iff_mem (by omega)).2 ?_⟩
      simp only [recSet, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [heq]; norm_num

private lemma count_isRecord_8 :
    @Nat.count IsRecord (Classical.decPred IsRecord) 8900000000000000000000127 = 8 := by
  classical
  rw [Nat.count_eq_card_filter_range]
  have heq : (Finset.range 8900000000000000000000127).filter IsRecord =
      {1, 30, 66, 204, 819, 70032, 3000000000096, 20000000000000046} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hr⟩
      have := (isRecord_iff_mem (by omega)).1 hr
      simp only [recSet, Finset.mem_insert, Finset.mem_singleton] at this; omega
    · intro h
      refine ⟨by omega, (isRecord_iff_mem (by omega)).2 ?_⟩
      simp only [recSet, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [heq]; norm_num

end OMA_oeis_a309393

theorem OMA.solution : type_of% @OMA.S_oeis_a309393.main := by
  have h7 : OMA.S_oeis_a309393.IsRecord 20000000000000046 :=
    (OMA_oeis_a309393.isRecord_iff_mem (by omega)).2 (by simp [OMA_oeis_a309393.recSet])
  have h8 : OMA.S_oeis_a309393.IsRecord 8900000000000000000000127 :=
    (OMA_oeis_a309393.isRecord_iff_mem (by omega)).2 (by simp [OMA_oeis_a309393.recSet])
  refine ⟨?_, ?_⟩
  · have := @Nat.nth_count OMA.S_oeis_a309393.IsRecord (Classical.decPred _) 20000000000000046 h7
    convert this using 2
    exact OMA_oeis_a309393.count_isRecord_7.symm
  · have := @Nat.nth_count OMA.S_oeis_a309393.IsRecord (Classical.decPred _) 8900000000000000000000127 h8
    convert this using 2
    exact OMA_oeis_a309393.count_isRecord_8.symm
