import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2

/-!
# Reduction of `oeis-a002450.R1.H2.R1.H4.R2.H2` modulo `2^21 = 2097152`

Lifting the 4 residue classes `[743, 239, 495, 751]` modulo `2^10 = 1024` in `oeis-a002450.R1.H2.R1.H4.R2.H2`
by 11 more 2-adic bits (`2048` lifts each, `8192` classes modulo `2,097,152`):
* `4079` classes (`49.79%`) have a uniform affine accelerated Collatz chain of at most `21` steps
  whose multiplier satisfies `a ≤ 2^j` and whose constant term drops strictly below `b = n % 2^21`,
  certified by `checkDropAux_sound`.
* The remaining `4113` classes are packed into four `Nat.testBit` hypotheses `H1..H4`,
  one for each mod-1024 residue class.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1

open OMA.S_oeis_a002450

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma T_step (a x cur : ℕ) :
    T (2 * (a * x) + cur) = (if cur % 2 == 0 then a else 3 * a) * x + T cur := by
  unfold T
  by_cases h : cur % 2 = 0
  · have h2 : (2 * (a * x) + cur) % 2 = 0 := by omega
    simp [h, h2]
    omega
  · have h2 : (2 * (a * x) + cur) % 2 ≠ 0 := by omega
    have hbeq : (cur % 2 == 0) = false := beq_false_of_ne h
    simp only [h, h2, hbeq, ite_false, Bool.false_eq_true]
    rw [show 3 * (2 * (a * x) + cur) + 1 = (3 * cur + 1) + 2 * (3 * a * x) by ring,
      Nat.add_mul_div_left _ _ (by decide), add_comm]

private def checkDropAux (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, j, a, cur =>
    if 0 < j && cur < b && a ≤ 2 ^ j then true
    else
      let a' := if cur % 2 == 0 then a else 3 * a
      let cur' := T cur
      checkDropAux b fuel (j + 1) a' cur'

private lemma checkDropAux_sound (e b : ℕ) : ∀ fuel j a cur : ℕ,
    j + fuel = e + 1 →
    cur = T^[j] b →
    (∀ x : ℕ, T^[j] (2 ^ j * x + b) = a * x + cur) →
    checkDropAux b fuel j a cur = true →
    ∃ j' ≤ e, T^[j'] b < b ∧ ∀ x : ℕ, T^[j'] (2 ^ j' * x + b) ≤ 2 ^ j' * x + T^[j'] b
  | 0, _, _, _, _, _, _, h => by simp [checkDropAux] at h
  | fuel + 1, j, a, cur, hsum, hcur, haff, h => by
    unfold checkDropAux at h
    by_cases hc : (0 < j && cur < b && a ≤ 2 ^ j) = true
    · rw [if_pos hc] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨j, by omega, hcur ▸ hc.1.2, fun x => ?_⟩
      rw [haff x, hcur]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right x hc.2) _
    · rw [if_neg hc] at h
      refine checkDropAux_sound e b fuel (j + 1) (if cur % 2 == 0 then a else 3 * a) (T cur)
        (by omega) ?_ (fun x => ?_) h
      · rw [Function.iterate_succ_apply', hcur]
      · rw [Function.iterate_succ_apply', pow_succ',
          show 2 * 2 ^ j * x + b = 2 ^ j * (2 * x) + b by ring,
          haff (2 * x), show a * (2 * x) + cur = 2 * (a * x) + cur by ring]
        exact T_step a x cur

private lemma forward_descent_21 {n : ℕ}
    (hc : checkDropAux (n % 2 ^ 21) 22 0 1 (n % 2 ^ 21) = true) :
    ∃ k : ℕ, collatz^[k] n < n := by
  let b := n % 2 ^ 21
  let q := n / 2 ^ 21
  have hn : 2 ^ 21 * q + b = n := Nat.div_add_mod n (2 ^ 21)
  obtain ⟨j', hj', hdrop, hbound⟩ := checkDropAux_sound 21 b 22 0 1 b rfl rfl (by simp) hc
  let x := 2 ^ (21 - j') * q
  have hx : 2 ^ j' * x + b = n := by
    dsimp [x]
    rw [← Nat.mul_assoc, ← pow_add, show j' + (21 - j') = 21 by omega]
    exact hn
  have hle := hbound x
  rw [hx] at hle
  have hlt : T^[j'] n < n := by
    calc T^[j'] n ≤ 2 ^ j' * x + T^[j'] b := hle
      _ < 2 ^ j' * x + b := Nat.add_lt_add_left hdrop _
      _ = n := hx
  obtain ⟨k, hk⟩ := OMA.R_oeis_a002450_R1_H2_R1.accelerated_iterate T (fun _ => rfl) n j'
  exact ⟨k, hk ▸ hlt⟩

private theorem chk_0 :
    ∀ q ∈ List.range 2048,
      (0x3f676d65754275436e222000754265527d644965754051416e26682d7d6665436c21054555426551774765486c2665527d64400d5d6675416c254d686c2265416e26696575405541660325485d6275537d644960600455416c24400d7d66655279644965754275537f676540754445426c24414859627141660765486c2665436e276d657542655075454540754275537d644965754051416c254d6d7d66655177466960714265436e2325487d6665527d644968796635416e266005754665416c254d657542700166032540714675537d64414d5d6261416c2448286c2665535d644965754265537f6765487d6271517d644140514455416e2325486c266551 : ℕ).testBit q = true ∨
        checkDropAux (743 + 1024 * q) 22 0 1 (743 + 1024 * q) = true := by
  decide +kernel

private theorem chk_1 :
    ∀ q ∈ List.range 2048,
      (0xff2ffeee3caf3eebfebe68eeaaff7ce6fe3e685e7e7f7ea7aabe68b0feaf3ee7ffbffeee3eff7caebebe68ee28ae6aeeff3ffeee3e7f7ea6ffbffefefeaf7eafbf3f7c4e3eaf3ee7769e68bafeae68eeff3b7c5ef6ff7ea7fe36eaaaaaaf7ea6ffaffeee3e777ea736be684eaaff7eeefe3eeaba7e7f7ea6ff377cf4feae6aeeff2ffeee2aff7eedfebe68fe7c2e6aaefe3e684ebeff7ea774be68b0feaf76afffbffeee3eae2ae7763668ee28ff7ceeff2fbeee3e7f7ea7ff37fefefeaf7ee676aeeaee3eaf3eafbebe68f4feae68eefe34eafefeff7ea6ffaf7cf47caf7ea7ff3ffeee3eff7ea736be68fe7cff5eeeff3f7c44beaf3ea6fe36eabafeaf7c4e : ℕ).testBit q = true ∨
        checkDropAux (239 + 1024 * q) 22 0 1 (239 + 1024 * q) = true := by
  decide +kernel

private theorem chk_2 :
    ∀ q ∈ List.range 2048,
      (0x54df591053575898505b09120a1b099954d75912595d509954dfd9d9521f589c545f591050145115505b88c9521b0999544fd9db595d509d50db8888001d5099549f5912595d5014505b899a0b5f599950db084151555099545dd1d9521b0999549f59100357599d505b09535a1b0899505b899a595d5015505980c95217589d54df591258180115505b0910035f5999549e5912595d509d54dfd9d9501d5111509b09105216589c505981d9521b099950db89db595d5099541d5151501d509d54df5912595d5014505b09535b5f5999545dd19a581c509950db88c9521f5999549f59125a1e598d505b8998015d5199505b0953595d509c005980c9501c519d : ℕ).testBit q = true ∨
        checkDropAux (495 + 1024 * q) 22 0 1 (495 + 1024 * q) = true := by
  decide +kernel

private theorem chk_3 :
    ∀ q ∈ List.range 2048,
      (0x4151555099545dd1d9521b0999549f59100357599d505b09535a1b0899505b899a595d5015505980c95217589d54df591258180115505b0910035f5999549e5912595d509d54dfd9d9501d5111509b09105216589c505981d9521b099950db89db595d5099541d5151501d509d54df5912595d5014505b09535b5f5999545dd19a581c509950db88c9521f5999549f59125a1e598d505b8998015d5199505b0953595d509c005980c9501c519d54df591053575898505b09120a1b099954d75912595d509954dfd9d9521f589c545f591050145115505b88c9521b0999544fd9db595d509d50db8888001d5099549f5912595d5014505b899a0b5f599950db08 : ℕ).testBit q = true ∨
        checkDropAux (751 + 1024 * q) 22 0 1 (751 + 1024 * q) = true := by
  decide +kernel

/-- Surviving lifts mod `2^21 = 2097152` for residue `743 mod 1024`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 1024 = 743 →
    (0x3f676d65754275436e222000754265527d644965754051416e26682d7d6665436c21054555426551774765486c2665527d64400d5d6675416c254d686c2265416e26696575405541660325485d6275537d644960600455416c24400d7d66655279644965754275537f676540754445426c24414859627141660765486c2665436e276d657542655075454540754275537d644965754051416c254d6d7d66655177466960714265436e2325487d6665527d644968796635416e266005754665416c254d657542700166032540714675537d64414d5d6261416c2448286c2665535d644965754265537f6765487d6271517d644140514455416e2325486c266551 : ℕ).testBit (n / 1024 % 2048) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^21 = 2097152` for residue `239 mod 1024`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 1024 = 239 →
    (0xff2ffeee3caf3eebfebe68eeaaff7ce6fe3e685e7e7f7ea7aabe68b0feaf3ee7ffbffeee3eff7caebebe68ee28ae6aeeff3ffeee3e7f7ea6ffbffefefeaf7eafbf3f7c4e3eaf3ee7769e68bafeae68eeff3b7c5ef6ff7ea7fe36eaaaaaaf7ea6ffaffeee3e777ea736be684eaaff7eeefe3eeaba7e7f7ea6ff377cf4feae6aeeff2ffeee2aff7eedfebe68fe7c2e6aaefe3e684ebeff7ea774be68b0feaf76afffbffeee3eae2ae7763668ee28ff7ceeff2fbeee3e7f7ea7ff37fefefeaf7ee676aeeaee3eaf3eafbebe68f4feae68eefe34eafefeff7ea6ffaf7cf47caf7ea7ff3ffeee3eff7ea736be68fe7cff5eeeff3f7c44beaf3ea6fe36eabafeaf7c4e : ℕ).testBit (n / 1024 % 2048) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^21 = 2097152` for residue `495 mod 1024`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 1024 = 495 →
    (0x54df591053575898505b09120a1b099954d75912595d509954dfd9d9521f589c545f591050145115505b88c9521b0999544fd9db595d509d50db8888001d5099549f5912595d5014505b899a0b5f599950db084151555099545dd1d9521b0999549f59100357599d505b09535a1b0899505b899a595d5015505980c95217589d54df591258180115505b0910035f5999549e5912595d509d54dfd9d9501d5111509b09105216589c505981d9521b099950db89db595d5099541d5151501d509d54df5912595d5014505b09535b5f5999545dd19a581c509950db88c9521f5999549f59125a1e598d505b8998015d5199505b0953595d509c005980c9501c519d : ℕ).testBit (n / 1024 % 2048) = true →
    ∃ t : ℕ, collatz^[t] n < n

/-- Surviving lifts mod `2^21 = 2097152` for residue `751 mod 1024`. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 →
    n % 1024 = 751 →
    (0x4151555099545dd1d9521b0999549f59100357599d505b09535a1b0899505b899a595d5015505980c95217589d54df591258180115505b0910035f5999549e5912595d509d54dfd9d9501d5111509b09105216589c505981d9521b099950db89db595d5099541d5151501d509d54df5912595d5014505b09535b5f5999545dd19a581c509950db88c9521f5999549f59125a1e598d505b8998015d5199505b0953595d509c005980c9501c519d54df591053575898505b09120a1b099954d75912595d509954dfd9d9521f589c545f591050145115505b88c9521b0999544fd9db595d509d50db8888001d5099549f5912595d5014505b899a0b5f599950db08 : ℕ).testBit (n / 1024 % 2048) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R2.H2 := by
  intro h1 h2 h3 h4 n hn hodd hr
  have hq : n / 1024 % 2048 ∈ List.range 2048 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hs | hs | hs | hs
  · rcases chk_0 (n / 1024 % 2048) hq with hm | hc
    · exact h1 n hn hodd hs hm
    · rw [show 743 + 1024 * (n / 1024 % 2048) = n % 2 ^ 21 by omega] at hc
      exact forward_descent_21 hc
  · rcases chk_1 (n / 1024 % 2048) hq with hm | hc
    · exact h2 n hn hodd hs hm
    · rw [show 239 + 1024 * (n / 1024 % 2048) = n % 2 ^ 21 by omega] at hc
      exact forward_descent_21 hc
  · rcases chk_2 (n / 1024 % 2048) hq with hm | hc
    · exact h3 n hn hodd hs hm
    · rw [show 495 + 1024 * (n / 1024 % 2048) = n % 2 ^ 21 by omega] at hc
      exact forward_descent_21 hc
  · rcases chk_3 (n / 1024 % 2048) hq with hm | hc
    · exact h4 n hn hodd hs hm
    · rw [show 751 + 1024 * (n / 1024 % 2048) = n % 2 ^ 21 by omega] at hc
      exact forward_descent_21 hc

end OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1
