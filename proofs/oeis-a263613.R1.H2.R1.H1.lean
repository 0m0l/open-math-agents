import OMAReductions.R_oeis_a263613_R1_H2_R1

/-!
# Proof of oeis-a263613.R1.H2.R1.H1

For any base-4 palindrome `r ≥ 4` whose cube `r ^ 3` is also a base-4 palindrome of length
`3 * L - 2` (where `L = (Nat.digits 4 r).length = k + 1`), both the uncarried triple-convolution
coefficients `c m` and the actual base-4 digits `e m` of `r ^ 3` are palindromic of length
`3 * k + 1` and evaluate at `4` to `r ^ 3`. Weighting the carry recurrence
`c m + q m = e m + 4 * q (m + 1)` by `4 ^ (3 * k - m)` and summing over `m ≤ 3 * k` cancels
`r ^ 3` on both sides and forces `Q = 16 * Q`, so every carry `q m` vanishes and `c m < 4` for
all `m ≤ 3 * k`. Then `c 0 = d 0 ^ 3 < 4` forces `d 0 = d k = 1`, and any interior nonzero digit
`d j` (`1 ≤ j < k`) would force `c k ≥ 4`, contradiction. Thus `r = 4 ^ k + 1`.
-/

namespace A263613H1Proof

open Finset OMA.S_oeis_a263613

private lemma sum_getD_mul_pow_eq_ofDigits (l : List ℕ) :
    ∑ i ∈ range l.length, l.getD i 0 * 4 ^ i = Nat.ofDigits 4 l := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a t ih =>
    simp only [List.length_cons]
    rw [sum_range_succ']
    have hstep : ∑ i ∈ range t.length, (a :: t).getD (i + 1) 0 * 4 ^ (i + 1) =
        4 * ∑ i ∈ range t.length, t.getD i 0 * 4 ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [pow_succ]
      ring
    rw [hstep, ih]
    simp [Nat.ofDigits]
    ring

private lemma sum_digits_getD_mul_pow (n : ℕ) :
    ∑ i ∈ range (Nat.digits 4 n).length, (Nat.digits 4 n).getD i 0 * 4 ^ i = n := by
  rw [sum_getD_mul_pow_eq_ofDigits, Nat.ofDigits_digits]

private lemma digits_getD_eq_div_mod (n m : ℕ) :
    (Nat.digits 4 n).getD m 0 = (n / 4 ^ m) % 4 := by
  induction m generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.digits_def' (by decide : 1 < 4) (Nat.pos_of_ne_zero hn)]
      simp
  | succ m ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.digits_def' (by decide : 1 < 4) (Nat.pos_of_ne_zero hn)]
      simp only [List.getD_cons_succ, ih (n / 4), Nat.div_div_eq_div_mul]
      rw [pow_succ']

private lemma getD_pal {l : List ℕ} (hpal : l.reverse = l) {i : ℕ} (hi : i < l.length) :
    l.getD (l.length - 1 - i) 0 = l.getD i 0 := by
  have hi' : l.length - 1 - i < l.length := by omega
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
  have hrev : l.reverse[i]'(by simpa using hi) = l[l.length - 1 - i]'hi' := by
    rw [List.getElem_reverse]
  rw [← hrev]
  simp [hpal]

private def conv3 (d : ℕ → ℕ) (k m : ℕ) : ℕ :=
  ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), ∑ c ∈ range (k + 1),
    if a + b + c = m then d a * d b * d c else 0

private lemma conv3_eval (d : ℕ → ℕ) (k : ℕ) :
    ∑ m ∈ range (3 * k + 1), conv3 d k m * 4 ^ m =
      (∑ i ∈ range (k + 1), d i * 4 ^ i) ^ 3 := by
  have hswap :
      ∑ m ∈ range (3 * k + 1), conv3 d k m * 4 ^ m =
      ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), ∑ c ∈ range (k + 1),
        ∑ m ∈ range (3 * k + 1),
          (if a + b + c = m then d a * d b * d c else 0) * 4 ^ m := by
    simp only [conv3, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
  rw [hswap]
  have hinner :
      ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), ∑ c ∈ range (k + 1),
        ∑ m ∈ range (3 * k + 1),
          (if a + b + c = m then d a * d b * d c else 0) * 4 ^ m =
      ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), ∑ c ∈ range (k + 1),
        (d a * 4 ^ a) * (d b * 4 ^ b) * (d c * 4 ^ c) := by
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc => ?_
    have ha' : a ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hb' : b ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hb)
    have hc' : c ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hc)
    have hmem : a + b + c ∈ range (3 * k + 1) := mem_range.mpr (by omega)
    have hite :
        (∑ m ∈ range (3 * k + 1),
          (if a + b + c = m then d a * d b * d c else 0) * 4 ^ m) =
        ∑ m ∈ range (3 * k + 1),
          if a + b + c = m then d a * d b * d c * 4 ^ m else 0 := by
      refine sum_congr rfl fun m _ => by split_ifs <;> simp
    rw [hite, sum_ite_eq, if_pos hmem, pow_add, pow_add]
    ring
  rw [hinner]
  have hcube : ∀ f : ℕ → ℕ,
      ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), ∑ c ∈ range (k + 1), f a * f b * f c =
        (∑ i ∈ range (k + 1), f i) ^ 3 := by
    intro f
    rw [pow_three]
    calc ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), ∑ c ∈ range (k + 1), f a * f b * f c
        = ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), (f a * f b) * ∑ c ∈ range (k + 1), f c := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => (mul_sum ..).symm
      _ = ∑ a ∈ range (k + 1), f a * (∑ b ∈ range (k + 1), f b) * ∑ c ∈ range (k + 1), f c := by
            refine sum_congr rfl fun a _ => ?_
            rw [← sum_mul, ← mul_sum]
      _ = (∑ a ∈ range (k + 1), f a) * ((∑ b ∈ range (k + 1), f b) * ∑ c ∈ range (k + 1), f c) := by
            rw [← sum_mul, ← sum_mul, mul_assoc]
  exact hcube (fun i => d i * 4 ^ i)

private lemma conv3_symm {d : ℕ → ℕ} {k : ℕ} (hsym : ∀ i ≤ k, d (k - i) = d i)
    {m : ℕ} (hm : m ≤ 3 * k) :
    conv3 d k (3 * k - m) = conv3 d k m := by
  unfold conv3
  rw [← sum_range_reflect (fun a => ∑ b ∈ range (k + 1), ∑ c ∈ range (k + 1),
      if a + b + c = 3 * k - m then d a * d b * d c else 0) (k + 1)]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_range_reflect (fun b => ∑ c ∈ range (k + 1),
      if (k + 1 - 1 - a) + b + c = 3 * k - m then
        d (k + 1 - 1 - a) * d b * d c else 0) (k + 1)]
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_range_reflect (fun c =>
      if (k + 1 - 1 - a) + (k + 1 - 1 - b) + c = 3 * k - m then
        d (k + 1 - 1 - a) * d (k + 1 - 1 - b) * d c else 0) (k + 1)]
  refine sum_congr rfl fun c hc => ?_
  have ha' : a ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hb' : b ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hb)
  have hc' : c ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hc)
  have h1 : k + 1 - 1 - a = k - a := by omega
  have h2 : k + 1 - 1 - b = k - b := by omega
  have h3 : k + 1 - 1 - c = k - c := by omega
  rw [h1, h2, h3, hsym a ha', hsym b hb', hsym c hc']
  have hiff : (k - a) + (k - b) + (k - c) = 3 * k - m ↔ a + b + c = m := by omega
  simp only [hiff]

private lemma conv3_zero (d : ℕ → ℕ) (k : ℕ) : conv3 d k 0 = d 0 ^ 3 := by
  unfold conv3
  have h0 : (0 : ℕ) ∈ range (k + 1) := mem_range.mpr (Nat.succ_pos k)
  rw [sum_eq_single 0]
  · rw [sum_eq_single 0]
    · rw [sum_eq_single 0]
      · simp [pow_three, mul_assoc]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd h0 h
    · intro b _ hb
      refine sum_eq_zero fun c _ => ?_
      exact if_neg (by omega)
    · intro h; exact absurd h0 h
  · intro a _ ha
    refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
    exact if_neg (by omega)
  · intro h; exact absurd h0 h

private lemma conv3_k_ge {d : ℕ → ℕ} {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    3 * (d k * d 0 * d 0) + d j * d (k - j) * d 0 ≤ conv3 d k k := by
  unfold conv3
  let F (a : ℕ) := ∑ b ∈ range (k + 1), ∑ c ∈ range (k + 1),
    if a + b + c = k then d a * d b * d c else 0
  change 3 * (d k * d 0 * d 0) + d j * d (k - j) * d 0 ≤ ∑ a ∈ range (k + 1), F a
  have hsub : ({0, j, k} : Finset ℕ) ⊆ range (k + 1) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_range.mpr (by omega)
  have hle1 : ∑ a ∈ ({0, j, k} : Finset ℕ), F a ≤ ∑ a ∈ range (k + 1), F a :=
    sum_le_sum_of_subset hsub
  have hne0j : (0 : ℕ) ∉ ({j, k} : Finset ℕ) := by simp; omega
  have hnejk : j ∉ ({k} : Finset ℕ) := by simp; omega
  rw [sum_insert hne0j, sum_insert hnejk, sum_singleton] at hle1
  have hFk : d k * d 0 * d 0 ≤ F k := by
    have h0mem : (0 : ℕ) ∈ range (k + 1) := mem_range.mpr (by omega)
    dsimp only [F]
    calc d k * d 0 * d 0
        = if k + 0 + 0 = k then d k * d 0 * d 0 else 0 := by simp
      _ ≤ ∑ c ∈ range (k + 1), if k + 0 + c = k then d k * d 0 * d c else 0 :=
          single_le_sum (f := fun c => if k + 0 + c = k then d k * d 0 * d c else 0)
            (fun _ _ => Nat.zero_le _) h0mem
      _ ≤ ∑ b ∈ range (k + 1), ∑ c ∈ range (k + 1),
            if k + b + c = k then d k * d b * d c else 0 :=
          single_le_sum (f := fun b => ∑ c ∈ range (k + 1),
            if k + b + c = k then d k * d b * d c else 0) (fun _ _ => Nat.zero_le _) h0mem
  have hFj : d j * d (k - j) * d 0 ≤ F j := by
    have h0mem : (0 : ℕ) ∈ range (k + 1) := mem_range.mpr (by omega)
    have hkjmem : k - j ∈ range (k + 1) := mem_range.mpr (by omega)
    have hsumk : j + (k - j) + 0 = k := by omega
    dsimp only [F]
    calc d j * d (k - j) * d 0
        = if j + (k - j) + 0 = k then d j * d (k - j) * d 0 else 0 := by rw [if_pos hsumk]
      _ ≤ ∑ c ∈ range (k + 1), if j + (k - j) + c = k then d j * d (k - j) * d c else 0 :=
          single_le_sum (f := fun c => if j + (k - j) + c = k then d j * d (k - j) * d c else 0)
            (fun _ _ => Nat.zero_le _) h0mem
      _ ≤ ∑ b ∈ range (k + 1), ∑ c ∈ range (k + 1),
            if j + b + c = k then d j * d b * d c else 0 :=
          single_le_sum (f := fun b => ∑ c ∈ range (k + 1),
            if j + b + c = k then d j * d b * d c else 0) (fun _ _ => Nat.zero_le _) hkjmem
  have hF0 : 2 * (d k * d 0 * d 0) ≤ F 0 := by
    let G (b : ℕ) := ∑ c ∈ range (k + 1), if 0 + b + c = k then d 0 * d b * d c else 0
    have hsub0 : ({0, k} : Finset ℕ) ⊆ range (k + 1) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
    have hle0 : ∑ b ∈ ({0, k} : Finset ℕ), G b ≤ F 0 := sum_le_sum_of_subset hsub0
    have hne0k : (0 : ℕ) ∉ ({k} : Finset ℕ) := by simp; omega
    rw [sum_insert hne0k, sum_singleton] at hle0
    have hG0 : d k * d 0 * d 0 ≤ G 0 := by
      have hkmem : k ∈ range (k + 1) := mem_range.mpr (by omega)
      have heq : d k * d 0 * d 0 = if 0 + 0 + k = k then d 0 * d 0 * d k else 0 := by
        rw [if_pos (by omega)]; ring
      dsimp only [G]
      rw [heq]
      exact single_le_sum (f := fun c => if 0 + 0 + c = k then d 0 * d 0 * d c else 0)
        (fun _ _ => Nat.zero_le _) hkmem
    have hGk : d k * d 0 * d 0 ≤ G k := by
      have h0mem : (0 : ℕ) ∈ range (k + 1) := mem_range.mpr (by omega)
      have heq : d k * d 0 * d 0 = if 0 + k + 0 = k then d 0 * d k * d 0 else 0 := by
        rw [if_pos (by omega)]; ring
      dsimp only [G]
      rw [heq]
      exact single_le_sum (f := fun c => if 0 + k + c = k then d 0 * d k * d c else 0)
        (fun _ _ => Nat.zero_le _) h0mem
    omega
  omega

private def carry (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (c m + carry c m) / 4

private lemma div_pow_eq_carry_add_sum (c : ℕ → ℕ) (N n : ℕ)
    (hsum : ∑ j ∈ range N, c j * 4 ^ j = n) :
    ∀ m ≤ N, n / 4 ^ m = carry c m + ∑ j ∈ range (N - m), c (m + j) * 4 ^ j := by
  intro m hm
  induction m with
  | zero =>
    simp [carry, hsum]
  | succ m ih =>
    have hmN : m < N := by omega
    have hprev := ih (by omega)
    have hdiv : n / 4 ^ (m + 1) = (n / 4 ^ m) / 4 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv, hprev]
    have hsub : N - m = (N - (m + 1)) + 1 := by omega
    rw [hsub, sum_range_succ']
    have hshift :
        ∑ j ∈ range (N - (m + 1)), c (m + (j + 1)) * 4 ^ (j + 1) =
        4 * ∑ j ∈ range (N - (m + 1)), c (m + 1 + j) * 4 ^ j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show m + (j + 1) = m + 1 + j by omega, pow_succ]
      ring
    rw [hshift]
    have hassoc :
        carry c m + (4 * ∑ j ∈ range (N - (m + 1)), c (m + 1 + j) * 4 ^ j + c (m + 0) * 4 ^ 0) =
        (c m + carry c m) + 4 * ∑ j ∈ range (N - (m + 1)), c (m + 1 + j) * 4 ^ j := by
      simp only [Nat.add_zero, pow_zero, mul_one]
      omega
    rw [hassoc, Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
    rfl

private lemma carry_step_eq (c : ℕ → ℕ) (N n : ℕ)
    (hsum : ∑ j ∈ range N, c j * 4 ^ j = n) {m : ℕ} (hm : m < N) :
    c m + carry c m = (Nat.digits 4 n).getD m 0 + 4 * carry c (m + 1) := by
  rw [digits_getD_eq_div_mod, div_pow_eq_carry_add_sum c N n hsum m (by omega)]
  have hsub : N - m = (N - (m + 1)) + 1 := by omega
  rw [hsub, sum_range_succ']
  have hshift :
      ∑ j ∈ range (N - (m + 1)), c (m + (j + 1)) * 4 ^ (j + 1) =
      4 * ∑ j ∈ range (N - (m + 1)), c (m + 1 + j) * 4 ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show m + (j + 1) = m + 1 + j by omega, pow_succ]
    ring
  rw [hshift]
  have hassoc :
      carry c m + (4 * ∑ j ∈ range (N - (m + 1)), c (m + 1 + j) * 4 ^ j + c (m + 0) * 4 ^ 0) =
      (c m + carry c m) + 4 * ∑ j ∈ range (N - (m + 1)), c (m + 1 + j) * 4 ^ j := by
    simp only [Nat.add_zero, pow_zero, mul_one]
    omega
  rw [hassoc, Nat.add_mul_mod_self_left]
  change c m + carry c m = (c m + carry c m) % 4 + 4 * ((c m + carry c m) / 4)
  exact (Nat.mod_add_div (c m + carry c m) 4).symm

theorem main_proof : OMA.R_oeis_a263613_R1_H2_R1.H1 := by
  intro r hr hpal_r hpal_c hlen
  let dr := Nat.digits 4 r
  let dc := Nat.digits 4 (r ^ 3)
  have hL_ge : 2 ≤ dr.length := by
    have h1 : 1 < dr.length :=
      (Nat.lt_digits_length_iff (by decide : 1 < 4) r).mpr (by simpa using hr)
    omega
  set k := dr.length - 1 with hk_def
  have hk_pos : 1 ≤ k := by omega
  have hL_eq : dr.length = k + 1 := by omega
  have hC_eq : dc.length = 3 * k + 1 := by
    change dc.length + 2 = 3 * dr.length at hlen
    omega
  let d : ℕ → ℕ := fun i => dr.getD i 0
  let e : ℕ → ℕ := fun m => dc.getD m 0
  let c : ℕ → ℕ := conv3 d k
  have hr_sum : ∑ i ∈ range (k + 1), d i * 4 ^ i = r := by
    simpa [d, dr, hL_eq] using sum_digits_getD_mul_pow r
  have hc_sum : ∑ m ∈ range (3 * k + 1), c m * 4 ^ m = r ^ 3 := by
    rw [conv3_eval, hr_sum]
  have he_sum : ∑ m ∈ range (3 * k + 1), e m * 4 ^ m = r ^ 3 := by
    rw [← hC_eq]
    exact sum_digits_getD_mul_pow (r ^ 3)
  have hd_sym : ∀ i ≤ k, d (k - i) = d i := by
    intro i hi
    have h1 := getD_pal hpal_r (show i < dr.length by omega)
    simpa [d, dr, hL_eq] using h1
  have hc_sym : ∀ m ≤ 3 * k, c (3 * k - m) = c m := fun m hm => conv3_symm hd_sym hm
  have he_sym : ∀ m ≤ 3 * k, e (3 * k - m) = e m := by
    intro m hm
    have h1 := getD_pal hpal_c (show m < dc.length by omega)
    simpa [e, dc, hC_eq] using h1
  have hq_top : carry c (3 * k + 1) = 0 := by
    have hdiv := div_pow_eq_carry_add_sum c (3 * k + 1) (r ^ 3) hc_sum (3 * k + 1) le_rfl
    have hlt : r ^ 3 < 4 ^ (3 * k + 1) := by
      rw [← hC_eq]
      exact Nat.lt_base_pow_length_digits (by decide : 1 < 4)
    have hzero : r ^ 3 / 4 ^ (3 * k + 1) = 0 := Nat.div_eq_of_lt hlt
    simp only [hzero, Nat.sub_self, range_zero, sum_empty, Nat.add_zero] at hdiv
    exact hdiv.symm
  have hstep : ∀ m ∈ range (3 * k + 1),
      (c m + carry c m) * 4 ^ (3 * k - m) =
        (e m + 4 * carry c (m + 1)) * 4 ^ (3 * k - m) := by
    intro m hm
    have hm' : m < 3 * k + 1 := mem_range.mp hm
    rw [carry_step_eq c (3 * k + 1) (r ^ 3) hc_sum hm']
  have hsum_eq :
      ∑ m ∈ range (3 * k + 1), (c m + carry c m) * 4 ^ (3 * k - m) =
      ∑ m ∈ range (3 * k + 1), (e m + 4 * carry c (m + 1)) * 4 ^ (3 * k - m) :=
    sum_congr rfl hstep
  simp only [add_mul, sum_add_distrib] at hsum_eq
  have hc_rev : ∑ m ∈ range (3 * k + 1), c m * 4 ^ (3 * k - m) = r ^ 3 := by
    have h1 : ∑ m ∈ range (3 * k + 1), c m * 4 ^ (3 * k - m) =
        ∑ m ∈ range (3 * k + 1), c (3 * k + 1 - 1 - m) * 4 ^ (3 * k + 1 - 1 - m) := by
      refine sum_congr rfl fun m hm => ?_
      have hm' : m ≤ 3 * k := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hsub : 3 * k + 1 - 1 - m = 3 * k - m := by omega
      rw [hsub, hc_sym m hm']
    rw [h1, sum_range_reflect (fun m => c m * 4 ^ m) (3 * k + 1), hc_sum]
  have he_rev : ∑ m ∈ range (3 * k + 1), e m * 4 ^ (3 * k - m) = r ^ 3 := by
    have h1 : ∑ m ∈ range (3 * k + 1), e m * 4 ^ (3 * k - m) =
        ∑ m ∈ range (3 * k + 1), e (3 * k + 1 - 1 - m) * 4 ^ (3 * k + 1 - 1 - m) := by
      refine sum_congr rfl fun m hm => ?_
      have hm' : m ≤ 3 * k := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hsub : 3 * k + 1 - 1 - m = 3 * k - m := by omega
      rw [hsub, he_sym m hm']
    rw [h1, sum_range_reflect (fun m => e m * 4 ^ m) (3 * k + 1), he_sum]
  set Q := ∑ m ∈ range (3 * k + 1), carry c m * 4 ^ (3 * k - m) with hQ_def
  have hQ_rhs : ∑ m ∈ range (3 * k + 1), 4 * carry c (m + 1) * 4 ^ (3 * k - m) = 16 * Q := by
    rw [sum_range_succ, hq_top]
    simp only [mul_zero, zero_mul, Nat.add_zero]
    have hQ_shift : Q = ∑ m ∈ range (3 * k), carry c (m + 1) * 4 ^ (3 * k - (m + 1)) := by
      rw [hQ_def, sum_range_succ']
      simp [carry]
    rw [hQ_shift, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm' : m < 3 * k := mem_range.mp hm
    have hexp : 3 * k - m = (3 * k - (m + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [hc_rev, he_rev, hQ_rhs] at hsum_eq
  have hQ_zero : Q = 0 := by omega
  have hcarry_zero : ∀ m ≤ 3 * k + 1, carry c m = 0 := by
    intro m hm
    by_cases htop : m = 3 * k + 1
    · subst htop; exact hq_top
    · have hm' : m ∈ range (3 * k + 1) := mem_range.mpr (by omega)
      have hterm := (sum_eq_zero_iff.mp hQ_zero) m hm'
      exact (mul_eq_zero.mp hterm).resolve_right (by positivity)
  have hc_lt4 : ∀ m ≤ 3 * k, c m < 4 := by
    intro m hm
    have heq : c m + carry c m = e m + 4 * carry c (m + 1) :=
      carry_step_eq c (3 * k + 1) (r ^ 3) hc_sum (by omega)
    rw [hcarry_zero m (by omega), hcarry_zero (m + 1) (by omega)] at heq
    have hlt : e m < 4 := by
      have hmem : e m ∈ dc := by
        have hm' : m < dc.length := by omega
        rw [show e m = dc[m]'hm' from List.getD_eq_getElem _ _ hm']
        exact List.getElem_mem hm'
      exact Nat.digits_lt_base (by decide : 1 < 4) hmem
    omega
  have hdk_pos : 1 ≤ d k := by
    have hne : dr ≠ [] := by
      intro h; simp [h] at hL_eq
    have hlast : dr.getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 4 (by omega)
    have hget : d k = dr.getLast hne := by
      rw [List.getLast_eq_getElem]
      have hklt : k < dr.length := by omega
      rw [show d k = dr[k]'hklt from List.getD_eq_getElem _ _ hklt]
    omega
  have hd0_eq_dk : d 0 = d k := by
    have h := hd_sym 0 (Nat.zero_le k)
    simpa using h.symm
  have hd0_eq1 : d 0 = 1 := by
    have hc0 : d 0 ^ 3 < 4 := by
      have h := hc_lt4 0 (Nat.zero_le _)
      rwa [show c 0 = d 0 ^ 3 from conv3_zero d k] at h
    have hd0_pos : 1 ≤ d 0 := by omega
    by_contra hne
    have hd0_ge2 : 2 ≤ d 0 := by omega
    have h8 : 8 ≤ d 0 ^ 3 := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ d 0 ^ 3 := Nat.pow_le_pow_left hd0_ge2 3
    omega
  have hdk_eq1 : d k = 1 := by omega
  have hd_mid_zero : ∀ j, 1 ≤ j → j < k → d j = 0 := by
    intro j hj1 hjk
    by_contra hne
    have hdj_pos : 1 ≤ d j := by omega
    have hdkj_pos : 1 ≤ d (k - j) := by rw [hd_sym j (by omega)]; exact hdj_pos
    have hck_ge := conv3_k_ge (d := d) hj1 hjk
    have hck_lt : c k < 4 := hc_lt4 k (by omega)
    have hprod : 1 ≤ d j * d (k - j) * d 0 := by
      rw [hd0_eq1, mul_one]
      exact Nat.mul_pos hdj_pos hdkj_pos
    rw [hdk_eq1] at hck_ge
    rw [hd0_eq1] at hck_ge hprod
    change c k < 4 at hck_lt
    unfold c at hck_lt
    omega
  have hr_eq : r = 4 ^ k + 1 := by
    rw [← hr_sum, sum_range_succ]
    have hmid : ∑ i ∈ range (k - 1), d (i + 1) * 4 ^ (i + 1) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi' : i < k - 1 := mem_range.mp hi
      rw [hd_mid_zero (i + 1) (by omega) (by omega), zero_mul]
    have hksub : k = (k - 1) + 1 := by omega
    rw [show ∑ i ∈ range k, d i * 4 ^ i =
        (∑ i ∈ range (k - 1), d (i + 1) * 4 ^ (i + 1)) + d 0 * 4 ^ 0 by
      conv_lhs => rw [hksub, sum_range_succ']]
    rw [hmid, hd0_eq1, hdk_eq1]
    ring
  refine ⟨k - 1, ?_⟩
  rw [show k - 1 + 1 = k by omega]
  exact hr_eq

end A263613H1Proof

theorem OMA.solution : OMA.R_oeis_a263613_R1_H2_R1.H1 :=
  A263613H1Proof.main_proof
