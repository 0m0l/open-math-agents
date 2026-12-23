import OMAReductions.R_oeis_a083125_R2

open OMA.S_oeis_a083125

private lemma coprime_ten_of_not_dvd {u : ℕ} (h2 : ¬ 2 ∣ u) (h5 : ¬ 5 ∣ u) :
    Nat.Coprime u 10 := by
  have hc2 : Nat.Coprime u 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
  have hc5 : Nat.Coprime u 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm
  exact hc2.mul_right hc5

private lemma factor_2_5 : ∀ k : ℕ, 0 < k → ¬ 10 ∣ k →
    ∃ a b u : ℕ, 0 < u ∧ k = 2 ^ a * 5 ^ b * u ∧ Nat.Coprime u 10 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk h10
    by_cases h2 : 2 ∣ k
    · obtain ⟨m, hm⟩ := h2
      have hmpos : 0 < m := by omega
      have hmlt : m < k := by omega
      have hm10 : ¬ 10 ∣ m := fun h => h10 (dvd_trans h ⟨2, by omega⟩)
      obtain ⟨a, b, u, hu, hmeq, hcop⟩ := ih m hmlt hmpos hm10
      refine ⟨a + 1, b, u, hu, ?_, hcop⟩
      rw [hm, hmeq, pow_succ]
      ring
    · by_cases h5 : 5 ∣ k
      · obtain ⟨m, hm⟩ := h5
        have hmpos : 0 < m := by omega
        have hmlt : m < k := by omega
        have hm10 : ¬ 10 ∣ m := fun h => h10 (dvd_trans h ⟨5, by omega⟩)
        obtain ⟨a, b, u, hu, hmeq, hcop⟩ := ih m hmlt hmpos hm10
        refine ⟨a, b + 1, u, hu, ?_, hcop⟩
        rw [hm, hmeq, pow_succ]
        ring
      · exact ⟨0, 0, k, hk, by simp, coprime_ten_of_not_dvd h2 h5⟩

private lemma ofDigits_replicate_zero (n : ℕ) :
    Nat.ofDigits 10 (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Nat.ofDigits_cons, ih]

private lemma ofDigits_append_zeros (l : List ℕ) (n : ℕ) :
    Nat.ofDigits 10 (l ++ List.replicate n 0) = Nat.ofDigits 10 l := by
  rw [Nat.ofDigits_append, ofDigits_replicate_zero, mul_zero, add_zero]

private lemma ofDigits_zeros_append (n : ℕ) (l : List ℕ) :
    Nat.ofDigits 10 (List.replicate n 0 ++ l) = 10 ^ n * Nat.ofDigits 10 l := by
  rw [Nat.ofDigits_append, ofDigits_replicate_zero, zero_add, List.length_replicate]

private def block (phi : ℕ) : List ℕ :=
  1 :: List.replicate (phi - 1) 0

private def repBlocks (phi : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 => block phi ++ repBlocks phi r

private lemma block_length {phi : ℕ} (hphi : 1 ≤ phi) : (block phi).length = phi := by
  simp [block]
  omega

private lemma repBlocks_length {phi : ℕ} (hphi : 1 ≤ phi) (r : ℕ) :
    (repBlocks phi r).length = r * phi := by
  induction r with
  | zero => simp [repBlocks]
  | succ r ih =>
    simp [repBlocks, block_length hphi, ih]
    ring

private lemma block_lt_ten {phi d : ℕ} (hd : d ∈ block phi) : d < 10 := by
  simp only [block, List.mem_cons, List.mem_replicate] at hd
  rcases hd with rfl | ⟨_, rfl⟩ <;> omega

private lemma repBlocks_lt_ten {phi r d : ℕ} (hd : d ∈ repBlocks phi r) : d < 10 := by
  induction r with
  | zero => simp [repBlocks] at hd
  | succ r ih =>
    simp only [repBlocks, List.mem_append] at hd
    rcases hd with h | h
    · exact block_lt_ten h
    · exact ih h

private lemma ofDigits_block (phi : ℕ) : Nat.ofDigits 10 (block phi) = 1 := by
  simp [block, Nat.ofDigits_cons]

private lemma ofDigits_block_reverse (phi : ℕ) :
    Nat.ofDigits 10 (block phi).reverse = 10 ^ (phi - 1) := by
  have hrev : (block phi).reverse = List.replicate (phi - 1) 0 ++ [1] := by
    simp [block]
  rw [hrev, ofDigits_zeros_append, Nat.ofDigits_singleton, mul_one]

private lemma pow_mul_modEq_one {u phi : ℕ} (h10 : 10 ^ phi ≡ 1 [MOD u]) (m : ℕ) :
    10 ^ (m * phi) ≡ 1 [MOD u] := by
  rw [mul_comm, pow_mul]
  simpa using h10.pow m

private lemma ofDigits_repBlocks_modEq {u phi : ℕ} (hphi : 1 ≤ phi)
    (h10 : 10 ^ phi ≡ 1 [MOD u]) (r : ℕ) :
    Nat.ofDigits 10 (repBlocks phi r) ≡ r [MOD u] := by
  induction r with
  | zero => simp [repBlocks, Nat.ModEq]
  | succ r ih =>
    simp only [repBlocks, Nat.ofDigits_append, ofDigits_block, block_length hphi]
    have h1 := h10.mul ih
    have h2 := Nat.ModEq.add_left 1 h1
    simpa [Nat.add_comm] using h2

private lemma ofDigits_repBlocks_rev_modEq {u phi : ℕ} (hphi : 1 ≤ phi)
    (h10 : 10 ^ phi ≡ 1 [MOD u]) (r : ℕ) :
    10 * Nat.ofDigits 10 (repBlocks phi r).reverse ≡ r [MOD u] := by
  induction r with
  | zero => simp [repBlocks, Nat.ModEq]
  | succ r ih =>
    simp only [repBlocks, List.reverse_append, Nat.ofDigits_append, List.length_reverse,
      repBlocks_length hphi, ofDigits_block_reverse, mul_add]
    have hpow : 10 * (10 ^ (r * phi) * 10 ^ (phi - 1)) = 10 ^ (r * phi) * 10 ^ phi := by
      have : 10 * 10 ^ (phi - 1) = 10 ^ phi := by
        conv_rhs => rw [show phi = (phi - 1) + 1 by omega, pow_succ']
      calc 10 * (10 ^ (r * phi) * 10 ^ (phi - 1))
          = 10 ^ (r * phi) * (10 * 10 ^ (phi - 1)) := by ring
        _ = 10 ^ (r * phi) * 10 ^ phi := by rw [this]
    rw [hpow]
    have hmul : 10 ^ (r * phi) * 10 ^ phi ≡ 1 * 1 [MOD u] :=
      (pow_mul_modEq_one h10 r).mul h10
    simpa using ih.add hmul

private lemma digits_len_le_of_lt_pow : ∀ (D k : ℕ), k < 10 ^ D → (Nat.digits 10 k).length ≤ D
  | 0, k, h => by
    have hk : k = 0 := by omega
    subst hk; simp
  | D + 1, k, h => by
    by_cases hk : k = 0
    · subst hk; simp
    · rw [Nat.digits_eq_cons_digits_div (by decide) hk, List.length_cons]
      have hdiv : k / 10 < 10 ^ D := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
        simpa [pow_succ] using h
      exact Nat.succ_le_succ (digits_len_le_of_lt_pow D (k / 10) hdiv)

private lemma lt_ten_pow (n : ℕ) : n < 10 ^ n := by
  calc n < 2 ^ n := Nat.lt_two_pow_self
    _ ≤ 10 ^ n := Nat.pow_le_pow_left (by decide) n

private lemma extract_multiplier {k a b u d D B P Q : ℕ}
    (hk : 0 < k) (hd : 0 < d)
    (hkeq : k = 2 ^ a * 5 ^ b * u) (h10u : Nat.Coprime 10 u)
    (hD_ge : d + a + b ≤ D) (hBk_lt : (B + 1) * k < 10 ^ D)
    (hP_split : P = k + 10 ^ D * Q) (hP_ge : 10 ^ D ≤ P)
    (hu_dvd_P : u ∣ P) (hP_pal : IsPalindrome P) :
    ∃ x > B, x % 10 ^ d = 1 ∧ IsPalindrome (x * k) := by
  have hab_dvd_10ab : 2 ^ a * 5 ^ b ∣ 10 ^ (a + b) := by
    have h1 : 2 ^ a ∣ 2 ^ (a + b) := pow_dvd_pow 2 (Nat.le_add_right a b)
    have h2 : 5 ^ b ∣ 5 ^ (a + b) := pow_dvd_pow 5 (Nat.le_add_left b a)
    have h10ab : 10 ^ (a + b) = 2 ^ (a + b) * 5 ^ (a + b) := by
      rw [show (10 : ℕ) = 2 * 5 from rfl, mul_pow]
    rw [h10ab]
    exact mul_dvd_mul h1 h2
  have hab_dvd_10D : 2 ^ a * 5 ^ b ∣ 10 ^ D :=
    dvd_trans hab_dvd_10ab (pow_dvd_pow 10 (by omega))
  have hab_dvd_P : 2 ^ a * 5 ^ b ∣ P := by
    rw [hP_split]
    exact dvd_add (by rw [hkeq]; exact dvd_mul_right _ _) (dvd_mul_of_dvd_left hab_dvd_10D _)
  have hcop_ab_u : Nat.Coprime (2 ^ a * 5 ^ b) u := by
    have h2u : Nat.Coprime 2 u := h10u.coprime_dvd_left (by decide : 2 ∣ 10)
    have h5u : Nat.Coprime 5 u := h10u.coprime_dvd_left (by decide : 5 ∣ 10)
    exact (h2u.pow_left a).mul_left (h5u.pow_left b)
  have hk_dvd_P : k ∣ P := by
    rw [hkeq]
    exact hcop_ab_u.mul_dvd_of_dvd_of_dvd hab_dvd_P hu_dvd_P
  obtain ⟨x, hxP⟩ := hk_dvd_P
  have hxk : x * k = P := by rw [mul_comm, hxP]
  have hx_gt_B : x > B := by
    by_contra hle
    have h1 : x ≤ B := Nat.le_of_not_lt hle
    have h2 : P ≤ B * k := by rw [← hxk]; exact Nat.mul_le_mul_right k h1
    have h3 : B * k < (B + 1) * k := by nlinarith
    omega
  have hx_pos : 1 ≤ x := by omega
  have h10d_dvd : 10 ^ d ∣ x - 1 := by
    have hsub : (x - 1) * k = 10 ^ D * Q := by
      have : (x - 1) * k + k = x * k := by
        cases x with
        | zero => omega
        | succ x' => simp [Nat.succ_mul]
      omega
    have h10D_fac : 10 ^ d * (2 ^ a * 5 ^ b) ∣ 10 ^ D := by
      have hsplit : 10 ^ D = 10 ^ d * 10 ^ (a + b) * 10 ^ (D - d - a - b) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [hsplit]
      exact dvd_mul_of_dvd_left (mul_dvd_mul_left (10 ^ d) hab_dvd_10ab) _
    have hdvd1 : 10 ^ d * (2 ^ a * 5 ^ b) ∣ (x - 1) * (2 ^ a * 5 ^ b * u) := by
      rw [← hkeq, hsub]
      exact dvd_mul_of_dvd_left h10D_fac _
    have hpos_ab : 0 < 2 ^ a * 5 ^ b := by positivity
    have hdvd2 : 10 ^ d ∣ (x - 1) * u := by
      have hdvd1' : (2 ^ a * 5 ^ b) * 10 ^ d ∣ (2 ^ a * 5 ^ b) * ((x - 1) * u) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hdvd1
      exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hpos_ab)).mp hdvd1'
    exact (h10u.pow_left d).dvd_of_dvd_mul_right hdvd2
  have hx_mod : x % 10 ^ d = 1 := by
    obtain ⟨q, hq⟩ := h10d_dvd
    have hx_eq : x = 1 + 10 ^ d * q := by omega
    have h1lt : 1 < 10 ^ d := one_lt_pow₀ (by decide) (by omega)
    rw [hx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt]
  exact ⟨x, hx_gt_B, hx_mod, by rw [hxk]; exact hP_pal⟩

theorem OMA.solution : OMA.R_oeis_a083125_R2.H2 := by
  intro k hk h10 d hd B
  obtain ⟨a, b, u, hu, hkeq, hcop⟩ := factor_2_5 k hk h10
  have h10u : Nat.Coprime 10 u := hcop.symm
  let phi : ℕ := Nat.totient u
  have hphi : 1 ≤ phi := Nat.totient_pos.mpr hu
  have h10phi : 10 ^ phi ≡ 1 [MOD u] := Nat.ModEq.pow_totient h10u
  let D : ℕ := d + a + b + (B + 1) * k + 2
  have hk_lt_pow : k < 10 ^ D := by
    have h1 : k ≤ D := by
      have : k ≤ (B + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos B)
      omega
    exact lt_of_le_of_lt h1 (lt_ten_pow D)
  have hBk_lt_pow : (B + 1) * k < 10 ^ D := by
    have h1 : (B + 1) * k ≤ D := by omega
    exact lt_of_le_of_lt h1 (lt_ten_pow D)
  let kd : List ℕ := Nat.digits 10 k
  have hkd_len : kd.length ≤ D := digits_len_le_of_lt_pow D k hk_lt_pow
  let low : List ℕ := kd ++ List.replicate (D - kd.length) 0
  have hlow_len : low.length = D := by simp [low]; omega
  have hlow_val : Nat.ofDigits 10 low = k := by
    dsimp [low, kd]
    rw [ofDigits_append_zeros, Nat.ofDigits_digits]
  have hlow_lt : ∀ x ∈ low, x < 10 := by
    intro x hx
    simp only [low, List.mem_append, List.mem_replicate] at hx
    rcases hx with h | ⟨_, rfl⟩
    · exact Nat.digits_lt_base (by decide) h
    · omega
  have hkd_cons : kd = (k % 10) :: Nat.digits 10 (k / 10) :=
    Nat.digits_eq_cons_digits_div (by decide) (by omega)
  have hk_mod10 : k % 10 ≠ 0 := fun h => h10 (Nat.dvd_of_mod_eq_zero h)
  let high : List ℕ := low.reverse
  have hhigh_len : high.length = D := by simp [high, hlow_len]
  have hhigh_lt : ∀ x ∈ high, x < 10 := fun x hx => hlow_lt x (List.mem_reverse.mp hx)
  have hhigh_ne : high ≠ [] := by
    intro h
    have : high.length = 0 := by simp [h]
    omega
  have hhigh_last : high.getLast hhigh_ne = k % 10 := by
    have hlow_ne : low ≠ [] := by
      intro h
      have : low.length = 0 := by simp [h]
      omega
    have hlow_head : low.head hlow_ne = k % 10 := by
      simp [low, hkd_cons]
    have : high.getLast hhigh_ne = low.head hlow_ne := by
      simp [high]
    rw [this, hlow_head]
  have hhigh_pos : 0 < Nat.ofDigits 10 high := by
    have heq := List.dropLast_append_getLast hhigh_ne
    have hval : Nat.ofDigits 10 high =
        Nat.ofDigits 10 high.dropLast + 10 ^ high.dropLast.length * (k % 10) := by
      conv_lhs => rw [← heq]
      rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hhigh_last]
    rw [hval]
    have hpos1 : 0 < 10 ^ high.dropLast.length * (k % 10) :=
      Nat.mul_pos (by positivity) (by omega)
    omega
  let t0 : ℕ := D + 1
  let pad : ℕ := t0 * phi - D
  have hD_le_t0phi : D ≤ t0 * phi := by
    have : t0 ≤ t0 * phi := Nat.le_mul_of_pos_right t0 hphi
    omega
  have hpad_add : D + pad = t0 * phi := by omega
  let e0 : ℕ := 2 * t0 * phi + 1 - D
  let C : ℕ := k + 10 ^ e0 * Nat.ofDigits 10 high
  have hu_odd : u % 2 = 1 := by
    have h2 : ¬ 2 ∣ u := fun h => by
      have hg : 2 ∣ Nat.gcd u 10 := Nat.dvd_gcd h (by decide)
      rw [hcop.gcd_eq_one] at hg
      omega
    omega
  let r : ℕ := (u - C % u) * ((u + 1) / 2)
  let left : List ℕ := List.replicate pad 0 ++ repBlocks phi r
  let L : List ℕ := low ++ left ++ [0] ++ left.reverse ++ high
  have hL_rev : L.reverse = L := by
    dsimp [L, high]
    simp [List.append_assoc]
  have hL_lt : ∀ x ∈ L, x < 10 := by
    intro x hx
    simp only [L, left, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_reverse] at hx
    rcases hx with (((h | (⟨_, rfl⟩ | h)) | rfl) | (⟨_, rfl⟩ | h)) | h
    · exact hlow_lt x h
    · omega
    · exact repBlocks_lt_ten h
    · omega
    · omega
    · exact repBlocks_lt_ten h
    · exact hhigh_lt x h
  have hL_ne : L ≠ [] := by
    intro h
    have : high.length ≤ L.length := by
      dsimp [L]
      simp only [List.length_append]
      omega
    rw [h, List.length_nil, hhigh_len] at this
    dsimp [D] at this
    omega
  have hL_last : L.getLast hL_ne ≠ 0 := by
    have : L.getLast hL_ne = high.getLast hhigh_ne := by
      dsimp [L]
      exact List.getLast_append_of_ne_nil _ hhigh_ne
    rw [this, hhigh_last]
    exact hk_mod10
  let P : ℕ := Nat.ofDigits 10 L
  have hP_pal : IsPalindrome P := by
    unfold IsPalindrome
    have hdig : Nat.digits 10 P = L := by
      apply Nat.digits_ofDigits 10 (by decide) L hL_lt
      intro hne
      exact hL_last
    rw [hdig, hL_rev]
  -- Compute P explicitly
  have hleft_len : left.length = pad + r * phi := by
    simp [left, repBlocks_length hphi]
  have hP_split : P = k + 10 ^ D * Nat.ofDigits 10 (left ++ [0] ++ left.reverse ++ high) := by
    dsimp [P, L]
    have hassoc : low ++ left ++ [0] ++ left.reverse ++ high =
        low ++ (left ++ [0] ++ left.reverse ++ high) := by simp [List.append_assoc]
    rw [hassoc, Nat.ofDigits_append, hlow_val, hlow_len]
  have hP_ge : 10 ^ D ≤ P := by
    have hmid_ge : 1 ≤ Nat.ofDigits 10 (left ++ [0] ++ left.reverse ++ high) := by
      rw [Nat.ofDigits_append]
      have : 1 ≤ 10 ^ (left ++ [0] ++ left.reverse).length * Nat.ofDigits 10 high :=
        Nat.mul_pos (by positivity) hhigh_pos
      omega
    rw [hP_split]
    have : 10 ^ D * 1 ≤ 10 ^ D * Nat.ofDigits 10 (left ++ [0] ++ left.reverse ++ high) :=
      Nat.mul_le_mul_left _ hmid_ge
    omega
  -- Prove u ∣ P
  have hP_expand : P =
      k + 10 ^ (t0 * phi) * Nat.ofDigits 10 (repBlocks phi r) +
      10 ^ ((t0 + r) * phi) * (10 * Nat.ofDigits 10 (repBlocks phi r).reverse) +
      10 ^ (e0 + 2 * r * phi) * Nat.ofDigits 10 high := by
    dsimp [P, L]
    have h1 : low ++ left ++ [0] ++ left.reverse ++ high =
        low ++ (List.replicate pad 0 ++ (repBlocks phi r ++ ([0] ++ ((repBlocks phi r).reverse ++ (List.replicate pad 0 ++ high))))) := by
      dsimp [left]
      simp [List.append_assoc]
    rw [h1]
    simp only [Nat.ofDigits_append, ofDigits_replicate_zero, hlow_val, hlow_len,
      repBlocks_length hphi, List.length_replicate, List.length_cons, List.length_nil,
      List.length_reverse, Nat.ofDigits_cons, Nat.ofDigits_nil, pow_one, mul_zero,
      add_zero, zero_add]
    have he1 : D + pad = t0 * phi := hpad_add
    have he2 : t0 * phi + r * phi = (t0 + r) * phi := by ring
    have he3 : (t0 + r) * phi + 1 + r * phi + pad = e0 + 2 * r * phi := by
      have hD2 : D ≤ 2 * t0 * phi + 1 := by nlinarith [hD_le_t0phi]
      have hsum : (t0 + r) * phi + 1 + r * phi + pad + D = (2 * t0 * phi + 1) + 2 * r * phi := by
        linarith [hpad_add]
      dsimp [e0]
      omega
    -- Algebraic simplification of powers of 10
    have hpow_a : 10 ^ D * (10 ^ pad * Nat.ofDigits 10 (repBlocks phi r)) =
        10 ^ (t0 * phi) * Nat.ofDigits 10 (repBlocks phi r) := by
      rw [← mul_assoc, ← pow_add, he1]
    have hpow_b : 10 ^ D * (10 ^ pad * (10 ^ (r * phi) * (10 * Nat.ofDigits 10 (repBlocks phi r).reverse))) =
        10 ^ ((t0 + r) * phi) * (10 * Nat.ofDigits 10 (repBlocks phi r).reverse) := by
      calc 10 ^ D * (10 ^ pad * (10 ^ (r * phi) * (10 * Nat.ofDigits 10 (repBlocks phi r).reverse)))
          = (10 ^ D * 10 ^ pad * 10 ^ (r * phi)) * (10 * Nat.ofDigits 10 (repBlocks phi r).reverse) := by ring
        _ = 10 ^ (D + pad + r * phi) * (10 * Nat.ofDigits 10 (repBlocks phi r).reverse) := by rw [← pow_add, ← pow_add]
        _ = 10 ^ ((t0 + r) * phi) * (10 * Nat.ofDigits 10 (repBlocks phi r).reverse) := by rw [he1, he2]
    have hpow_c : 10 ^ D * (10 ^ pad * (10 ^ (r * phi) * (10 * (10 ^ (r * phi) * (10 ^ pad * Nat.ofDigits 10 high))))) =
        10 ^ (e0 + 2 * r * phi) * Nat.ofDigits 10 high := by
      calc 10 ^ D * (10 ^ pad * (10 ^ (r * phi) * (10 * (10 ^ (r * phi) * (10 ^ pad * Nat.ofDigits 10 high)))))
          = (10 ^ D * 10 ^ pad * 10 ^ (r * phi) * 10 ^ 1 * 10 ^ (r * phi) * 10 ^ pad) * Nat.ofDigits 10 high := by ring
        _ = 10 ^ (D + pad + r * phi + 1 + r * phi + pad) * Nat.ofDigits 10 high := by
            simp only [← pow_add]
        _ = 10 ^ (e0 + 2 * r * phi) * Nat.ofDigits 10 high := by
            rw [he1, he2, he3]
    simp only [mul_add]
    rw [hpow_a, hpow_b, hpow_c]
    ring
  have hu_dvd_P : u ∣ P := by
    have hm1 : 10 ^ (t0 * phi) * Nat.ofDigits 10 (repBlocks phi r) ≡ 1 * r [MOD u] :=
      (pow_mul_modEq_one h10phi t0).mul (ofDigits_repBlocks_modEq hphi h10phi r)
    have hm2 : 10 ^ ((t0 + r) * phi) * (10 * Nat.ofDigits 10 (repBlocks phi r).reverse) ≡ 1 * r [MOD u] :=
      (pow_mul_modEq_one h10phi (t0 + r)).mul (ofDigits_repBlocks_rev_modEq hphi h10phi r)
    have hm3 : 10 ^ (e0 + 2 * r * phi) * Nat.ofDigits 10 high ≡ 10 ^ e0 * Nat.ofDigits 10 high [MOD u] := by
      rw [pow_add, mul_assoc]
      have := (pow_mul_modEq_one h10phi (2 * r)).mul_right (Nat.ofDigits 10 high)
      simpa [mul_assoc] using this.mul_left (10 ^ e0)
    have hP_mod : P ≡ C + 2 * r [MOD u] := by
      rw [hP_expand]
      have hsum := ((Nat.ModEq.refl k).add hm1).add hm2
      have hsum2 := hsum.add hm3
      have hrew : k + 1 * r + 1 * r + 10 ^ e0 * Nat.ofDigits 10 high = C + 2 * r := by
        dsimp [C]; ring
      rw [hrew] at hsum2
      exact hsum2
    have hCr : C + 2 * r ≡ 0 [MOD u] := by
      have h2half : 2 * ((u + 1) / 2) = u + 1 := by omega
      have h2r : 2 * r = (u - C % u) * (u + 1) := by
        dsimp [r]
        calc 2 * ((u - C % u) * ((u + 1) / 2)) = (u - C % u) * (2 * ((u + 1) / 2)) := by ring
          _ = (u - C % u) * (u + 1) := by rw [h2half]
      have hCmod : C = u * (C / u) + C % u := (Nat.div_add_mod C u).symm
      have hC_le : C % u ≤ u := le_of_lt (Nat.mod_lt C hu)
      have htot : C + 2 * r = u * (C / u + (u - C % u) + 1) := by
        rw [h2r]
        zify [hC_le]
        have : (C : ℤ) = (u : ℤ) * (C / u : ℤ) + (C % u : ℤ) := by exact_mod_cast hCmod
        linarith
      rw [Nat.ModEq, htot]
      simp
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hP_mod.trans hCr)
  exact extract_multiplier hk hd hkeq h10u (by dsimp [D]; omega) hBk_lt_pow hP_split hP_ge hu_dvd_P hP_pal
