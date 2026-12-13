import OMAReductions.R_oeis_a132399_R1

theorem L1 : ∀ (d k n : ℕ), n ≤ 70000 → ((Nat.rec (motive := fun _ => ℕ) 1 (fun j b => b ||| (b <<< min 70001 (d * 2 ^ j))) k).testBit n = true ↔ ∃ m : ℕ, m < 2 ^ k ∧ n = d * m) := by
  intro d k n
  induction k generalizing n with
  | zero =>
      intro _
      change ((1 : ℕ).testBit n = true ↔ ∃ m : ℕ, m < 2 ^ (0 : ℕ) ∧ n = d * m)
      have hz : (1 : ℕ).testBit n = true ↔ n = 0 := by
        first
        | (simp [Nat.testBit_one, eq_comm]; done)
        | change (2 ^ (0 : ℕ) : ℕ).testBit n = true ↔ n = 0
          rw [Nat.testBit_two_pow] <;> simp [eq_comm]
      rw [hz]
      constructor
      · intro h
        exact ⟨0, by simp, by simpa using h⟩
      · rintro ⟨m, hm, he⟩
        have hm0 : m = 0 := by
          simp only [pow_zero] at hm
          omega
        simpa [hm0] using he
  | succ k ih =>
      intro hn
      let b := Nat.rec (motive := fun _ => ℕ) 1
        (fun j b => b ||| (b <<< min 70001 (d * 2 ^ j))) k
      change (b ||| (b <<< min 70001 (d * 2 ^ k))).testBit n = true ↔
        ∃ m : ℕ, m < 2 ^ (k + 1) ∧ n = d * m
      have hb (i : ℕ) (hi : i ≤ 70000) :
          b.testBit i = true ↔ ∃ m : ℕ, m < 2 ^ k ∧ i = d * m :=
        ih i hi
      have hs : (b <<< min 70001 (d * 2 ^ k)).testBit n = true ↔
          d * 2 ^ k ≤ n ∧ b.testBit (n - d * 2 ^ k) = true := by
        by_cases h : d * 2 ^ k ≤ n
        · have hc : d * 2 ^ k ≤ 70001 := by omega
          rw [min_eq_right hc, Nat.testBit_shiftLeft]
          simp [h, Nat.not_lt_of_ge h]
        · have hc : n < min 70001 (d * 2 ^ k) := lt_min (by omega) (by omega)
          rw [Nat.testBit_shiftLeft]
          simp [h, hc, Nat.not_le_of_gt hc]
      rw [Nat.testBit_or, Bool.or_eq_true, hs, hb n hn,
        hb (n - d * 2 ^ k) (by omega), pow_succ]
      constructor
      · rintro (⟨m, hm, he⟩ | ⟨hle, m, hm, he⟩)
        · exact ⟨m, by omega, he⟩
        · refine ⟨2 ^ k + m, by omega, ?_⟩
          rw [Nat.mul_add]
          omega
      · rintro ⟨m, hm, he⟩
        by_cases hlo : m < 2 ^ k
        · exact Or.inl ⟨m, hlo, he⟩
        · have hsum : 2 ^ k + (m - 2 ^ k) = m := by omega
          have hprod : d * 2 ^ k + d * (m - 2 ^ k) = d * m := by
            rw [← Nat.mul_add, hsum]
          exact Or.inr ⟨by omega, m - 2 ^ k, by omega, by omega⟩

theorem L2 : ∀ (xs : List ℕ) (f : ℕ → ℕ) (b n : ℕ), (xs.foldl (fun c k => c ||| f k) b).testBit n = true ↔ b.testBit n = true ∨ ∃ k : ℕ, k ∈ xs ∧ (f k).testBit n = true := by
  intro xs f b n
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
      have hor : (b ||| f x).testBit n = (b.testBit n || (f x).testBit n) := by
        first
        | apply Nat.testBit_or
        | apply Nat.testBit_lor
        | exact?
      simp only [List.foldl_cons, ih, hor, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((hb | hx) | ⟨k, hk, hf⟩)
        · exact Or.inl hb
        · exact Or.inr ⟨x, Or.inl rfl, hx⟩
        · exact Or.inr ⟨k, Or.inr hk, hf⟩
      · rintro (hb | ⟨k, hk, hf⟩)
        · exact Or.inl (Or.inl hb)
        · rcases hk with h | h
          · subst k
            exact Or.inl (Or.inr hf)
          · exact Or.inr ⟨k, h, hf⟩

theorem L3 : ∀ (xs : List ℕ) (f : ℕ → ℕ) (b n : ℕ), (xs.foldl (fun c d => c &&& (c ^^^ f d)) b).testBit n = true ↔ b.testBit n = true ∧ ∀ d : ℕ, d ∈ xs → (f d).testBit n = false := by
  intro xs f b n
  induction xs generalizing b with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    have hbit : (b &&& (b ^^^ f a)).testBit n = true ↔
        b.testBit n = true ∧ (f a).testBit n = false := by
      rw [Nat.testBit_and, Nat.testBit_xor]
      cases b.testBit n <;> cases (f a).testBit n <;> decide
    rw [hbit]
    constructor
    · rintro ⟨⟨hb, ha⟩, ht⟩
      refine ⟨hb, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with h | h
      · subst d
        exact ha
      · exact ht d h
    · rintro ⟨hb, h⟩
      exact ⟨⟨hb, h a (List.mem_cons.mpr (Or.inl rfl))⟩,
        fun d hd => h d (List.mem_cons.mpr (Or.inr hd))⟩

theorem L4 : ∀ (n : ℕ), n ≤ 70000 → n ≠ 1 → (∀ (d : ℕ), 2 ≤ d → d ≤ 264 → d + d ≤ n → ¬ (d ∣ n)) → n = 0 ∨ Nat.Prime n := by
  intro n hn hn1 hsieve
  by_cases hn0 : n = 0
  · exact Or.inl hn0
  · right
    rw [Nat.prime_def_lt]
    refine ⟨by omega, ?_⟩
    intro d hdlt hdvd
    by_cases hd1 : d = 1
    · exact hd1
    · exfalso
      obtain ⟨q, heq⟩ := hdvd
      have hd0 : d ≠ 0 := by
        intro h
        apply hn0
        simpa [h] using heq
      have hq0 : q ≠ 0 := by
        intro h
        apply hn0
        simpa [h] using heq
      have hq1 : q ≠ 1 := by
        intro h
        have hnd : n = d := by simpa [h] using heq
        omega
      have hd2 : 2 ≤ d := by omega
      have hq2 : 2 ≤ q := by omega
      have eliminate (a b : ℕ) (ha2 : 2 ≤ a) (ha264 : a ≤ 264)
          (hb2 : 2 ≤ b) (hab : n = a * b) : False := by
        have hdouble : a + a ≤ n := calc
          a + a = a * 2 := (Nat.mul_two a).symm
          _ ≤ a * b := Nat.mul_le_mul (Nat.le_refl a) hb2
          _ = n := hab.symm
        exact hsieve a ha2 ha264 hdouble ⟨b, hab⟩
      by_cases hd264 : d ≤ 264
      · exact eliminate d q hd2 hd264 hq2 heq
      by_cases hq264 : q ≤ 264
      · exact eliminate q d hq2 hq264 hd2 (heq.trans (Nat.mul_comm d q))
      have hlarge : 70225 ≤ n := calc
        70225 = 265 * 265 := by decide
        _ ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
        _ = n := heq.symm
      omega

theorem L5_aux1 (a b c d e f g n : ℕ)
    (h : a.testBit n = true ∨ b.testBit n = true ∨
      c.testBit n = true ∨ d.testBit n = true ∨ e.testBit n = true ∨
      f.testBit n = true ∨ g.testBit n = true) :
    (a ||| b ||| c ||| d ||| e ||| f ||| g).testBit n = true := by
  simp only [Nat.testBit_or, Bool.or_eq_true]
  tauto

theorem L5_aux2 (b s n : ℕ) (hs : s ≤ n)
    (hb : b.testBit (n - s) = true) :
    (b <<< s).testBit n = true := by
  simp [Nat.testBit_shiftLeft, hs, not_lt_of_ge hs, hb]

theorem L5 : ∀ (n : ℕ), n ≤ 70000 →
    let r := fun (d k : ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 1
        (fun j b => b ||| (b <<< min 70001 (d * 2 ^ j))) k
    let mask := r 1 16 ||| (r 1 12 <<< 65536) ||| (r 1 8 <<< 69632) |||
      (r 1 6 <<< 69888) ||| (r 1 5 <<< 69952) ||| (r 1 4 <<< 69984) |||
      ((1 : ℕ) <<< 70000)
    mask.testBit n = true := by
  intro n hn
  let r := fun (d k : ℕ) =>
    Nat.rec (motive := fun _ => ℕ) 1
      (fun j b => b ||| (b <<< min 70001 (d * 2 ^ j))) k
  have hrun (k i : ℕ) (hi : i ≤ 70000) (hk : i < 2 ^ k) :
      (r 1 k).testBit i = true := by
    exact (L1 1 k i hi).2 ⟨i, hk, by simp⟩
  have hblock (s k : ℕ) (hs : s ≤ n) (hk : n - s < 2 ^ k) :
      (r 1 k <<< s).testBit n = true := by
    exact L5_aux2 (r 1 k) s n hs (hrun k (n - s) (by omega) hk)
  change (r 1 16 ||| (r 1 12 <<< 65536) ||| (r 1 8 <<< 69632) |||
    (r 1 6 <<< 69888) ||| (r 1 5 <<< 69952) ||| (r 1 4 <<< 69984) |||
    ((1 : ℕ) <<< 70000)).testBit n = true
  refine L5_aux1 (r 1 16) (r 1 12 <<< 65536) (r 1 8 <<< 69632)
    (r 1 6 <<< 69888) (r 1 5 <<< 69952) (r 1 4 <<< 69984)
    ((1 : ℕ) <<< 70000) n ?_
  by_cases h0 : n < 65536
  · left
    exact hrun 16 n hn (by norm_num <;> omega)
  right
  by_cases h1 : n < 69632
  · left
    exact hblock 65536 12 (by omega) (by norm_num <;> omega)
  right
  by_cases h2 : n < 69888
  · left
    exact hblock 69632 8 (by omega) (by norm_num <;> omega)
  right
  by_cases h3 : n < 69952
  · left
    exact hblock 69888 6 (by omega) (by norm_num <;> omega)
  right
  by_cases h4 : n < 69984
  · left
    exact hblock 69952 5 (by omega) (by norm_num <;> omega)
  right
  by_cases h5 : n < 70000
  · left
    exact hblock 69984 4 (by omega) (by norm_num <;> omega)
  right
  exact L5_aux2 1 70000 n (by omega) (by
    have hz : n - 70000 = 0 := by omega
    rw [hz] <;> decide)

theorem L6 : ∀ (b n : ℕ), n ≤ 70000 → b.testBit 1 = false → let r := fun (d k : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun j c => c ||| (c <<< min 70001 (d * 2 ^ j))) k; let ps := (List.range' 2 263).foldl (fun c d => c &&& (c ^^^ (r d 16 <<< (d + d)))) b; ps.testBit n = true → n = 0 ∨ Nat.Prime n := by
  intro b n hn hb r ps hps
  have hs := (L3 (List.range' 2 263) (fun d => r d 16 <<< (d + d)) b n).mp hps
  refine L4 n hn ?_ ?_
  · intro he
    have hbit := hs.1
    rw [he, hb] at hbit
    exact Bool.noConfusion hbit
  · intro d hd hdmax hdn hdiv
    obtain ⟨q, hq⟩ := hdiv
    have hq2 : 2 ≤ q := by
      by_contra h
      have hcases : q = 0 ∨ q = 1 := by omega
      rcases hcases with h0 | h1
      · simp [h0] at hq
        omega
      · simp [h1] at hq
        omega
    have hmul : 2 * q ≤ n := by
      rw [hq]
      exact Nat.mul_le_mul_right q hd
    have hlt : q - 2 < (2 : ℕ) ^ 16 := by
      norm_num
      omega
    have hsplit : q - 2 + 2 = q := by omega
    have hsum : n = d * (q - 2) + (d + d) := by
      calc
        n = d * q := hq
        _ = d * (q - 2 + 2) := congrArg (fun t : ℕ => d * t) hsplit.symm
        _ = d * (q - 2) + (d + d) := by rw [Nat.mul_add, mul_two]
    have hsub : n - (d + d) = d * (q - 2) := by omega
    have hsmall : n - (d + d) ≤ 70000 := by omega
    have hr : (r d 16).testBit (n - (d + d)) = true :=
      (L1 d 16 (n - (d + d)) hsmall).mpr ⟨q - 2, hlt, hsub⟩
    have hrem : (r d 16 <<< (d + d)).testBit n = true := by
      simp [Nat.testBit_shiftLeft, hdn, Nat.not_lt.mpr hdn, hr]
    have hm : d ∈ List.range' 2 263 := by
      first
      | rw [List.mem_range'_1]
        omega
      | rw [List.mem_range']
        first
        | omega
        | exact ⟨d - 2, by omega, by simp <;> omega⟩
        | exact ⟨d - 2, by simp <;> omega, by omega⟩
    have hf := hs.2 d hm
    rw [hrem] at hf
    exact Bool.noConfusion hf

theorem L7 : let r := fun (d k : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun j b => b ||| (b <<< min 70001 (d * 2 ^ j))) k; let mask := r 1 16 ||| (r 1 12 <<< 65536) ||| (r 1 8 <<< 69632) ||| (r 1 6 <<< 69888) ||| (r 1 5 <<< 69952) ||| (r 1 4 <<< 69984) ||| ((1 : ℕ) <<< 70000); let ps := (List.range' 2 263).foldl (fun c d => c &&& (c ^^^ (r d 16 <<< (d + d)))) (mask ^^^ 2); let sums := (List.range 374).foldl (fun c k => c ||| (ps <<< OMA.S_oeis_a132399.T k)) 0; ((sums ||| ((1 : ℕ) <<< 216)) &&& mask) = mask := by
  set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
      decide +kernel

theorem L8 : ∀ (n i k : ℕ), (i = 0 ∨ Nat.Prime i) → i + OMA.S_oeis_a132399.T k = n → 0 < OMA.S_oeis_a132399.a n := by
  intro n i k hp hsum
  have hkT : k ≤ OMA.S_oeis_a132399.T k := by
    by_cases hk0 : k = 0
    · subst k
      exact Nat.zero_le _
    · have htwo : 2 ≤ k + 1 := by omega
      unfold OMA.S_oeis_a132399.T
      exact (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr
        (Nat.mul_le_mul_left k htwo)
  have hi : i ≤ n := by omega
  have hk : k ≤ n := by omega
  unfold OMA.S_oeis_a132399.a
  refine Finset.card_pos.mpr ⟨(i, k), Finset.mem_filter.mpr ⟨?_, ⟨hp, hsum⟩⟩⟩
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩

theorem L9_aux1 (x s n : ℕ) :
    (x <<< s).testBit n = true → s ≤ n ∧ x.testBit (n - s) = true := by
  intro hb
  by_cases hs : s ≤ n
  · have hlt : ¬ n < s := by omega
    refine ⟨hs, ?_⟩
    simpa [Nat.testBit_shiftLeft, hs, hlt] using hb
  · have hlt : n < s := by omega
    simp [Nat.testBit_shiftLeft, hs, hlt] at hb

theorem L9 : ∀ (n : ℕ), n ≠ 216 → n ≤ 70000 → 0 < OMA.S_oeis_a132399.a n := by
  intro n hne hn
  let r := fun (d k : ℕ) =>
    Nat.rec (motive := fun _ => ℕ) 1
      (fun j b => b ||| (b <<< min 70001 (d * 2 ^ j))) k
  let mask := r 1 16 ||| (r 1 12 <<< 65536) ||| (r 1 8 <<< 69632) |||
    (r 1 6 <<< 69888) ||| (r 1 5 <<< 69952) ||| (r 1 4 <<< 69984) |||
    ((1 : ℕ) <<< 70000)
  let ps := (List.range' 2 263).foldl
    (fun c d => c &&& (c ^^^ (r d 16 <<< (d + d)))) (mask ^^^ 2)
  let sums := (List.range 374).foldl
    (fun c k => c ||| (ps <<< OMA.S_oeis_a132399.T k)) 0
  have hm : mask.testBit n = true := L5 n hn
  have hx : ((1 : ℕ) <<< 216).testBit n = false := by
    cases h : ((1 : ℕ) <<< 216).testBit n with
    | false => rfl
    | true =>
      obtain ⟨hle, hb⟩ := L9_aux1 1 216 n h
      have hl : (1 : ℕ).testBit (n - 216) = true ↔
          ∃ m : ℕ, m < 2 ^ (0 : ℕ) ∧ n - 216 = 1 * m :=
        L1 1 0 (n - 216) (by omega)
      obtain ⟨m, hm', heq⟩ := hl.mp hb
      simp only [pow_zero] at hm'
      simp only [one_mul] at heq
      exact (hne (by omega)).elim
  have he : ((sums ||| ((1 : ℕ) <<< 216)) &&& mask) = mask := L7
  have hb := congrArg (fun x : ℕ => x.testBit n) he
  change ((sums ||| ((1 : ℕ) <<< 216)) &&& mask).testBit n = mask.testBit n at hb
  have hs : sums.testBit n = true := by
    simpa only [Nat.testBit_land, Nat.testBit_lor, hx, hm, Bool.or_false,
      Bool.and_true] using hb
  have hd := (L2 (List.range 374)
    (fun k => ps <<< OMA.S_oeis_a132399.T k) 0 n).mp hs
  rcases hd with h0 | ⟨k, hmem, hk⟩
  · simp at h0
  · obtain ⟨hkn, hiBit⟩ := L9_aux1 ps (OMA.S_oeis_a132399.T k) n hk
    have hm1 : mask.testBit 1 = true := L5 1 (by decide)
    have htwo : (2 : ℕ).testBit 1 = true := by decide
    have hbase : (mask ^^^ 2).testBit 1 = false := by
      rw [Nat.testBit_xor, hm1, htwo] <;> rfl
    have hi : n - OMA.S_oeis_a132399.T k ≤ 70000 := by omega
    have hp := L6 (mask ^^^ 2) (n - OMA.S_oeis_a132399.T k) hi hbase hiBit
    exact L8 n (n - OMA.S_oeis_a132399.T k) k hp (by omega)

theorem OMA.solution : OMA.R_oeis_a132399_R1.H1 := by
  intro n hn hbound
  exact L9 n hn hbound
