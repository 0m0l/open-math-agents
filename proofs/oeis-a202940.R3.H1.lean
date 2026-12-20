import OMAReductions.R_oeis_a202940_R3

/-!
# Classification of two-digit squares in A202940 (`oeis-a202940.R3.H1`)

We prove that for every `n` not divisible by `10`, `(n^2)` has at most two distinct
decimal digits and `(n^3)` has at most three distinct decimal digits if and only if
`n ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 173]`.

The small range `n < 10^7` is exhausted by a seven-place suffix search (`roots 1 .. roots 7`).
For `n ≥ 10^7`, a fourteen-place suffix search (`roots 14`) leaves only:
1. the quadratic-base family with `n^2 ≡ t^2 (mod 10^5)` and `ds (n^2) = {0, t^2}` for `t ∈ {1,2,3}`,
   refuted by cubic expansion at the first nonconstant digit;
2. `ds (n^2) = {8, 9}`, `ds (n^3) = {0, 3, 7}`, refuted by leading digits of `n^2` and `n^3`;
3. `ds (n^2) = {5, 6}`, `ds (n^3) = {2, 6, 9}`, refuted by leading digits of `n^2` and `n^3`.
-/

namespace A202940R3H1

def ds (n : ℕ) : Finset ℕ := (Nat.digits 10 n).toFinset
def digit (n i : ℕ) : ℕ := n / 10 ^ i % 10

theorem digit_mem {n i : ℕ} (h : 10 ^ i ≤ n) : digit n i ∈ ds n := by
  induction i generalizing n with
  | zero =>
    have hn : n ≠ 0 := by simp at h; omega
    simp [ds, Nat.digits_eq_cons_digits_div (b := 10) (by decide) hn, digit]
  | succ i ih =>
    have hn : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) h)
    have hh : 10 ^ i ≤ n / 10 :=
      (Nat.le_div_iff_mul_le (by decide)).2 (by simpa [pow_succ] using h)
    have hi := ih hh
    have de : digit n (i + 1) = digit (n / 10) i := by
      simp [digit, Nat.div_div_eq_div_mul, pow_succ']
    rw [de]
    simpa [ds, Nat.digits_eq_cons_digits_div (b := 10) (by decide) hn] using
      (show digit (n / 10) i = n % 10 ∨ digit (n / 10) i ∈ ds (n / 10) from Or.inr hi)

def low : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | j + 1, n => insert (n % 10) (low j (n / 10))

theorem low_subset {j n : ℕ} (h : 10 ^ j ≤ 10 * n) (hn : 0 < n) : low j n ⊆ ds n := by
  induction j generalizing n with
  | zero => simp [low]
  | succ j ih =>
    rw [low, ds, Nat.digits_eq_cons_digits_div (b := 10) (by decide) hn.ne', List.toFinset_cons]
    apply Finset.insert_subset_insert
    cases j with
    | zero => simp [low]
    | succ j =>
      apply ih
      · rw [pow_succ'] at h
        have he : 10 ^ (j + 1) ≤ n := by omega
        rw [pow_succ']
        exact Nat.mul_le_mul_left 10 ((Nat.le_div_iff_mul_le (by decide)).2
          (by simpa [pow_succ] using he))
      · have hpow : 100 ≤ 10 ^ (j + 1 + 1) :=
          Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 2 ≤ j + 1 + 1)
        omega

theorem low_mod (j n : ℕ) : low j (n % 10 ^ j) = low j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', low, low]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 10 (10 ^ j)), Nat.mod_mul_right_div_self, ih]

theorem low_lt_ten {j n d : ℕ} (hd : d ∈ low j n) : d < 10 := by
  induction j generalizing n with
  | zero => simp [low] at hd
  | succ j ih =>
    simp only [low, Finset.mem_insert] at hd
    rcases hd with rfl | hd
    · exact Nat.mod_lt _ (by decide)
    · exact ih hd

def lowMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, n => 2 ^ (n % 10) ||| lowMask j (n / 10)

def digitsMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m = 0 then 0 else 2 ^ (m % 10) ||| digitsMask f (m / 10)

def popcount10 (m : ℕ) : ℕ :=
  (m % 2) + (m / 2 % 2) + (m / 4 % 2) + (m / 8 % 2) + (m / 16 % 2) +
  (m / 32 % 2) + (m / 64 % 2) + (m / 128 % 2) + (m / 256 % 2) + (m / 512 % 2)

theorem testBit_lowMask (j n d : ℕ) : (lowMask j n).testBit d = true ↔ d ∈ low j n := by
  induction j generalizing n with
  | zero => simp [lowMask, low]
  | succ j ih =>
    simp only [lowMask, low, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, Finset.mem_insert, ih]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem testBit_digitsMask {f m d : ℕ} (hm : m < 10 ^ f) :
    (digitsMask f m).testBit d = true ↔ d ∈ ds m := by
  induction f generalizing m with
  | zero =>
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [digitsMask, ds]
  | succ f ih =>
    simp only [digitsMask]
    by_cases hm0 : m = 0
    · subst hm0; simp [ds]
    · simp only [hm0, ↓reduceIte, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq]
      have hdiv : m / 10 < 10 ^ f := by
        rw [pow_succ'] at hm
        exact Nat.div_lt_of_lt_mul hm
      simp only [ih hdiv, ds, Nat.digits_eq_cons_digits_div (b := 10) (by decide) hm0,
        List.toFinset_cons, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h

theorem popcount10_eq (m : ℕ) : popcount10 m = ∑ d ∈ Finset.range 10, (m.testBit d).toNat := by
  simp only [Nat.toNat_testBit, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rfl

theorem popcount10_lowMask (j n : ℕ) : popcount10 (lowMask j n) = (low j n).card := by
  rw [popcount10_eq]
  have hterm : ∀ d ∈ Finset.range 10,
      ((lowMask j n).testBit d).toNat = if d ∈ low j n then 1 else 0 := by
    intro d _
    cases htb : (lowMask j n).testBit d
    · have hd : d ∉ low j n := fun h => by
        have := (testBit_lowMask j n d).mpr h
        rw [htb] at this
        cases this
      simp [hd]
    · have hd : d ∈ low j n := (testBit_lowMask j n d).mp htb
      simp [hd]
  rw [Finset.sum_congr rfl hterm, ← Finset.card_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨low_lt_ten h, h⟩⟩

theorem popcount10_digitsMask {f m : ℕ} (hm : m < 10 ^ f) :
    popcount10 (digitsMask f m) = (ds m).card := by
  rw [popcount10_eq]
  have hterm : ∀ d ∈ Finset.range 10,
      ((digitsMask f m).testBit d).toNat = if d ∈ ds m then 1 else 0 := by
    intro d _
    cases htb : (digitsMask f m).testBit d
    · have hd : d ∉ ds m := fun h => by
        have := (testBit_digitsMask hm).mpr h
        rw [htb] at this
        cases this
      simp [hd]
    · have hd : d ∈ ds m := (testBit_digitsMask hm).mp htb
      simp [hd]
  rw [Finset.sum_congr rfl hterm, ← Finset.card_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact Nat.digits_lt_base (by decide) (List.mem_toFinset.mp (by simpa [ds] using h))

theorem low_eq_of_mask {j y mask : ℕ} {S : Finset ℕ}
    (hm : lowMask j y = mask) (hbound : mask < 1024)
    (hS : ∀ d < 10, (mask.testBit d = true ↔ d ∈ S))
    (hS10 : ∀ d ∈ S, d < 10) : low j y = S := by
  ext d
  rw [← testBit_lowMask, hm]
  by_cases hd : d < 10
  · exact hS d hd
  · have h1 : mask.testBit d = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hbound
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ d)))
    have h2 : d ∉ S := fun h => hd (hS10 d h)
    simp [h1, h2]

def okMask (j x : ℕ) : Bool :=
  popcount10 (lowMask j (x ^ 2)) ≤ 2 && popcount10 (lowMask j (x ^ 3)) ≤ 3

theorem okMask_mod (j x : ℕ) : okMask j (x % 10 ^ j) = okMask j x := by
  have hp (p : ℕ) : low j ((x % 10 ^ j) ^ p) = low j (x ^ p) := by
    rw [← low_mod j ((x % 10 ^ j) ^ p), ← Nat.pow_mod, low_mod]
  simp only [okMask, popcount10_lowMask, hp]

def roots : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => ((roots j).flatMap (fun r => (List.range 10).map (fun d => r + d * 10 ^ j))).filter
      (fun r => r % 10 != 0 && okMask (j + 1) r)

theorem root_mem (n j : ℕ) (hn : n % 10 ≠ 0) (h : ∀ i ≤ j, okMask i n = true) :
    n % 10 ^ j ∈ roots j := by
  induction j with
  | zero => simp [roots, Nat.mod_one]
  | succ j ih =>
    have hmod : n % 10 ^ (j + 1) % 10 = n % 10 :=
      Nat.mod_mod_of_dvd _ (show 10 ∣ 10 ^ (j + 1) by rw [pow_succ']; exact dvd_mul_right ..)
    have split : n % 10 ^ (j + 1) = n % 10 ^ j + (n / 10 ^ j % 10) * 10 ^ j := by
      rw [pow_succ, Nat.mod_mul, Nat.mul_comm (10 ^ j)]
    simp only [roots, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
      Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨_, ih (fun i hi => h i (by omega)), _, Nat.mod_lt _ (by decide), split.symm⟩,
      hmod ▸ hn, (okMask_mod ..).trans (h _ le_rfl)⟩

theorem okMask_of_good {x j : ℕ} (h2 : (ds (x ^ 2)).card ≤ 2) (h3 : (ds (x ^ 3)).card ≤ 3)
    (hx : 0 < x) (hj : 10 ^ j ≤ 10 * x ^ 2) : okMask j x = true := by
  have hp2 := low_subset hj (pow_pos hx 2)
  have hp3 : low j (x ^ 3) ⊆ ds (x ^ 3) := by
    apply low_subset _ (pow_pos hx 3)
    exact hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide)))
  simp only [okMask, popcount10_lowMask, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨(Finset.card_le_card hp2).trans h2, (Finset.card_le_card hp3).trans h3⟩

theorem core_mem {x j : ℕ} (h2 : (ds (x ^ 2)).card ≤ 2) (h3 : (ds (x ^ 3)).card ≤ 3)
    (hx : x % 10 ≠ 0) (hj : 10 ^ j ≤ 10 * x ^ 2) : x % 10 ^ j ∈ roots j := by
  apply root_mem _ _ hx
  intro i hi
  apply okMask_of_good h2 h3 (by by_contra! hz; simp [show x = 0 by omega] at hx)
  exact (Nat.pow_le_pow_right (by decide : 0 < 10) hi).trans hj

def smallOK (x : ℕ) : Bool :=
  if popcount10 (digitsMask 22 (x ^ 2)) ≤ 2 && popcount10 (digitsMask 22 (x ^ 3)) ≤ 3 then
    [1,2,3,4,5,6,7,8,9,11,15,173].contains x
  else true

theorem small_check :
    ([1,2,3,4,5,6,7] : List ℕ).all (fun j => (roots j).all smallOK) = true := by
  decide +kernel

def suffixOK (r : ℕ) : Bool :=
  let m2 := lowMask 14 (r ^ 2)
  let m3 := lowMask 14 (r ^ 3)
  (m2 == (2 ^ 8 ||| 2 ^ 9) && m3 == (2 ^ 0 ||| 2 ^ 3 ||| 2 ^ 7)) ||
  (m2 == (2 ^ 5 ||| 2 ^ 6) && m3 == (2 ^ 2 ||| 2 ^ 6 ||| 2 ^ 9)) ||
  (let t := if r ^ 2 % 10 == 1 then 1 else if r ^ 2 % 10 == 4 then 2 else 3
   m2 == (1 ||| 2 ^ (t ^ 2)) && r ^ 2 % 100000 == t ^ 2 &&
   (r % 10000 == t || r % 10000 == 10000 - t))

theorem suffix_check : (roots 14).all suffixOK = true := by
  decide +kernel

theorem small_core {x : ℕ} (hunit : x % 10 ≠ 0) (hx : x < 10000000)
    (h2 : (ds (x ^ 2)).card ≤ 2) (h3 : (ds (x ^ 3)).card ≤ 3) :
    x ∈ ([1,2,3,4,5,6,7,8,9,11,15,173] : List ℕ) := by
  have hpos : 0 < x := by by_contra! hh; simp [show x = 0 by omega] at hunit
  have hex : ∃ j ∈ ([1,2,3,4,5,6,7] : List ℕ), x < 10 ^ j ∧ 10 ^ j ≤ 10 * x ^ 2 := by
    by_cases h1 : x < 10
    · exact ⟨1, by decide, h1, by nlinarith [Nat.one_le_pow 2 x hpos]⟩
    by_cases h2' : x < 100
    · exact ⟨2, by decide, h2', by nlinarith⟩
    by_cases h3' : x < 1000
    · exact ⟨3, by decide, h3', by nlinarith⟩
    by_cases h4 : x < 10000
    · exact ⟨4, by decide, h4, by nlinarith⟩
    by_cases h5 : x < 100000
    · exact ⟨5, by decide, h5, by nlinarith⟩
    by_cases h6 : x < 1000000
    · exact ⟨6, by decide, h6, by nlinarith⟩
    exact ⟨7, by decide, hx, by nlinarith⟩
  obtain ⟨j, hj, hxj, hs⟩ := hex
  have hm := core_mem h2 h3 hunit hs
  rw [Nat.mod_eq_of_lt hxj] at hm
  have hok : smallOK x = true := by
    have ha := List.all_eq_true.mp small_check j hj
    exact List.all_eq_true.mp ha x hm
  have hsq : x ^ 2 < 10 ^ 22 := by
    have : x ^ 2 < 10000000 ^ 2 := Nat.pow_lt_pow_left hx (by decide)
    exact lt_of_lt_of_le this (by norm_num)
  have hcb : x ^ 3 < 10 ^ 22 := by
    have : x ^ 3 < 10000000 ^ 3 := Nat.pow_lt_pow_left hx (by decide)
    exact lt_of_lt_of_le this (by norm_num)
  simp only [smallOK, popcount10_digitsMask hsq, popcount10_digitsMask hcb] at hok
  have hcond : (decide ((ds (x ^ 2)).card ≤ 2) && decide ((ds (x ^ 3)).card ≤ 3)) = true := by
    simp [h2, h3]
  rw [hcond, if_pos rfl] at hok
  simpa using hok

lemma lt_ten_cases {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) : ∀ d < 10, P d
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4
  | 5, _ => h5 | 6, _ => h6 | 7, _ => h7 | 8, _ => h8 | 9, _ => h9
  | _ + 10, hd => by omega

lemma mask_89 {y : ℕ} (hm : lowMask 14 y = 2 ^ 8 ||| 2 ^ 9) : low 14 y = {8, 9} :=
  low_eq_of_mask hm (by decide)
    (lt_ten_cases (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

lemma mask_037 {y : ℕ} (hm : lowMask 14 y = 2 ^ 0 ||| 2 ^ 3 ||| 2 ^ 7) : low 14 y = {0, 3, 7} :=
  low_eq_of_mask hm (by decide)
    (lt_ten_cases (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

lemma mask_56 {y : ℕ} (hm : lowMask 14 y = 2 ^ 5 ||| 2 ^ 6) : low 14 y = {5, 6} :=
  low_eq_of_mask hm (by decide)
    (lt_ten_cases (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

lemma mask_269 {y : ℕ} (hm : lowMask 14 y = 2 ^ 2 ||| 2 ^ 6 ||| 2 ^ 9) : low 14 y = {2, 6, 9} :=
  low_eq_of_mask hm (by decide)
    (lt_ten_cases (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

lemma mask_0t2 {y t : ℕ} (ht : t = 1 ∨ t = 2 ∨ t = 3)
    (hm : lowMask 14 y = 1 ||| 2 ^ (t ^ 2)) : low 14 y = {0, t ^ 2} := by
  rcases ht with rfl | rfl | rfl
  · exact low_eq_of_mask hm (by decide)
      (lt_ten_cases (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact low_eq_of_mask hm (by decide)
      (lt_ten_cases (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact low_eq_of_mask hm (by decide)
      (lt_ten_cases (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

lemma suffixOK_elim {r : ℕ} (hsuf : suffixOK r = true) :
    (low 14 (r ^ 2) = {8, 9} ∧ low 14 (r ^ 3) = {0, 3, 7}) ∨
    (low 14 (r ^ 2) = {5, 6} ∧ low 14 (r ^ 3) = {2, 6, 9}) ∨
    (∃ t ∈ ([1, 2, 3] : List ℕ), low 14 (r ^ 2) = {0, t ^ 2} ∧ r ^ 2 % 100000 = t ^ 2 ∧
      (r % 10000 = t ∨ r % 10000 = 10000 - t)) := by
  simp only [suffixOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsuf
  rcases hsuf with (⟨hm2, hm3⟩ | ⟨hm2, hm3⟩) | ⟨⟨hm2, hv⟩, hq⟩
  · exact Or.inl ⟨mask_89 hm2, mask_037 hm3⟩
  · exact Or.inr (Or.inl ⟨mask_56 hm2, mask_269 hm3⟩)
  · refine Or.inr (Or.inr ?_)
    set t := if r ^ 2 % 10 = 1 then 1 else if r ^ 2 % 10 = 4 then 2 else 3
    have ht : t ∈ ([1, 2, 3] : List ℕ) := by
      dsimp [t]; split <;> first | decide | split <;> decide
    have ht' : t = 1 ∨ t = 2 ∨ t = 3 := by simpa using ht
    exact ⟨t, ht, mask_0t2 ht' hm2, hv, hq⟩

lemma eq_of_low_subset {j y : ℕ} {S T : Finset ℕ} (hlow : low j y = S) (hsub : low j y ⊆ T)
    (hcard : T.card ≤ S.card) : T = S :=
  (Finset.eq_of_subset_of_card_le (hlow ▸ hsub) hcard).symm

theorem large_core {x : ℕ} (hunit : x % 10 ≠ 0) (hx : 10000000 ≤ x)
    (h2 : (ds (x ^ 2)).card ≤ 2) (h3 : (ds (x ^ 3)).card ≤ 3) :
    (ds (x ^ 2) = {8, 9} ∧ ds (x ^ 3) = {0, 3, 7}) ∨
    (ds (x ^ 2) = {5, 6} ∧ ds (x ^ 3) = {2, 6, 9}) ∨
    (∃ t ∈ ([1,2,3] : List ℕ), ds (x ^ 2) = {0, t ^ 2} ∧ x ^ 2 % 100000 = t ^ 2 ∧
      (x % 10000 = t ∨ x % 10000 = 10000 - t)) := by
  obtain ⟨r, hr_def⟩ : ∃ r, r = x % 10 ^ 14 := ⟨_, rfl⟩
  have hxpos : 0 < x := by omega
  have hxs : 10 ^ 14 ≤ 10 * x ^ 2 :=
    (by norm_num : (10 : ℕ) ^ 14 ≤ 10 * 10000000 ^ 2).trans
      (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hx 2))
  have hxc : 10 ^ 14 ≤ 10 * x ^ 3 :=
    hxs.trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hxpos (by decide)))
  have hr : r ∈ roots 14 := by rw [hr_def]; exact core_mem h2 h3 hunit hxs
  have hsame2 : low 14 (r ^ 2) = low 14 (x ^ 2) := by
    rw [hr_def, ← low_mod 14 ((x % 10 ^ 14) ^ 2), ← Nat.pow_mod, low_mod]
  have hsame3 : low 14 (r ^ 3) = low 14 (x ^ 3) := by
    rw [hr_def, ← low_mod 14 ((x % 10 ^ 14) ^ 3), ← Nat.pow_mod, low_mod]
  have hsub2 : low 14 (r ^ 2) ⊆ ds (x ^ 2) := by
    rw [hsame2]; exact low_subset hxs (pow_pos hxpos 2)
  have hsub3 : low 14 (r ^ 3) ⊆ ds (x ^ 3) := by
    rw [hsame3]; exact low_subset hxc (pow_pos hxpos 3)
  rcases suffixOK_elim (List.all_eq_true.mp suffix_check r hr) with
    ⟨hl2, hl3⟩ | ⟨hl2, hl3⟩ | ⟨t, ht, hl2, hv, hq⟩
  · exact Or.inl ⟨eq_of_low_subset hl2 hsub2 (by rw [(by decide : ({8, 9} : Finset ℕ).card = 2)]; exact h2),
      eq_of_low_subset hl3 hsub3 (by rw [(by decide : ({0, 3, 7} : Finset ℕ).card = 3)]; exact h3)⟩
  · exact Or.inr (Or.inl ⟨eq_of_low_subset hl2 hsub2 (by rw [(by decide : ({5, 6} : Finset ℕ).card = 2)]; exact h2),
      eq_of_low_subset hl3 hsub3 (by rw [(by decide : ({2, 6, 9} : Finset ℕ).card = 3)]; exact h3)⟩)
  · refine Or.inr (Or.inr ?_)
    have ht' : t = 1 ∨ t = 2 ∨ t = 3 := by simpa using ht
    have hc2 : ({0, t ^ 2} : Finset ℕ).card = 2 := by
      rcases ht' with rfl | rfl | rfl <;> decide
    refine ⟨t, ht, eq_of_low_subset hl2 hsub2 (by rw [hc2]; exact h2), ?_, ?_⟩
    · have hp : r ^ 2 % 100000 = x ^ 2 % 100000 := by
        rw [hr_def]
        have hdvd : (100000 : ℕ) ∣ 10 ^ 14 := ⟨10 ^ 9, by norm_num⟩
        have hr1 := Nat.mod_mod_of_dvd (x ^ 2) hdvd
        rw [← hr1, Nat.pow_mod x 2 (10 ^ 14), Nat.mod_mod_of_dvd _ hdvd]
      rw [← hp]; exact hv
    · have hp : r % 10000 = x % 10000 := by
        rw [hr_def]
        exact Nat.mod_mod_of_dvd x (⟨10 ^ 10, by norm_num⟩ : 10000 ∣ 10 ^ 14)
      rw [← hp]; exact hq

def BinaryDigits (m : ℕ) : Prop := ∀ i, digit m i ≤ 1

theorem digit_succ (m i : ℕ) : digit m (i + 1) = digit (m / 10) i := by
  simp [digit, pow_succ', Nat.div_div_eq_div_mul]

theorem read_binary_list (l : List ℕ) (d : ℕ) (h : ∀ a ∈ l, a = 0 ∨ a = d) :
    ∃ m, Nat.ofDigits 10 l = d * m ∧ BinaryDigits m := by
  induction l with
  | nil => exact ⟨0, by simp, fun i => by simp [digit]⟩
  | cons a l ih =>
    obtain ⟨m, hm, hb⟩ := ih (by intro b hh; exact h b (by simp [hh]))
    obtain ha | ha := h a (by simp)
    · refine ⟨10 * m, ?_, ?_⟩
      · rw [Nat.ofDigits_cons, ha, hm]; ring
      · intro i; cases i with
        | zero => simp [digit]
        | succ i =>
          simpa only [digit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 10)] using hb i
    · refine ⟨10 * m + 1, ?_, ?_⟩
      · rw [Nat.ofDigits_cons, ha, hm]; ring
      · intro i; cases i with
        | zero => simp [digit]
        | succ i =>
          rw [digit_succ, show (10 * m + 1) / 10 = m by omega]; exact hb i

theorem bin_rem {m : ℕ} (h : BinaryDigits m) (i : ℕ) :
    9 * (m % 10 ^ i) < 10 ^ i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have hb := h i
    unfold digit at hb
    rw [pow_succ, Nat.mod_mul]
    have hv := Nat.mul_le_mul_left (10 ^ i) hb
    simp only [Nat.mul_one] at hv
    omega

theorem normalized {x t : ℕ} (hx : 10000 ≤ x) (ht : t ∈ ([1, 2, 3] : List ℕ))
    (hds : ds (x ^ 2) = {0, t ^ 2}) (hmod : x ^ 2 % 100000 = t ^ 2) :
    ∃ u e a : ℕ, x = t * u ∧ u ^ 2 = 1 + 10 ^ (e + 5) * a ∧ BinaryDigits a ∧ a % 10 = 1 := by
  have ht' : t = 1 ∨ t = 2 ∨ t = 3 := by simpa using ht
  have ht0 : 0 < t := by omega
  have hd (d) (hh : d ∈ Nat.digits 10 (x ^ 2)) : d = 0 ∨ d = t ^ 2 := by
    have hc : d ∈ ds (x ^ 2) := by simpa [ds] using hh
    simpa [hds] using hc
  obtain ⟨m, hm, hb⟩ := read_binary_list _ _ hd
  rw [Nat.ofDigits_digits] at hm
  have hdvd : t ∣ x := by
    rcases ht' with rfl | rfl | rfl
    · simp
    · exact Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by rw [hm]; exact ⟨2 * m, by ring⟩)
    · exact Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x ^ 2 by rw [hm]; exact ⟨3 * m, by ring⟩)
  obtain ⟨u, hu⟩ := hdvd
  have hum : u ^ 2 = m := by
    rw [hu, mul_pow] at hm
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hm
  have hrem := bin_rem hb 5
  change 9 * (m % 100000) < 100000 at hrem
  have hs : t ^ 2 * (m % 100000) < 100000 := by
    rcases ht' with rfl | rfl | rfl <;> norm_num <;> omega
  have hv : t ^ 2 * (m % 100000) = t ^ 2 * 1 := by
    have hs2 : t ^ 2 < 100000 := by rcases ht' with rfl | rfl | rfl <;> decide
    have out := hmod
    rw [hm, Nat.mul_mod, Nat.mod_eq_of_lt hs2, Nat.mod_eq_of_lt hs] at out
    simpa only [mul_one] using out
  have hm1 : m % 100000 = 1 := Nat.eq_of_mul_eq_mul_left (by positivity) hv
  have hbig : 1 < m := by
    rcases ht' with rfl | rfl | rfl <;> nlinarith
  have hq : m / 100000 ≠ 0 := by omega
  obtain ⟨e, a, ha, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq 10 (by decide)
  have hform : m = 1 + 10 ^ (e + 5) * a := by
    have hh := Nat.mod_add_div m 100000
    rw [hm1, he] at hh
    rw [pow_add]; norm_num; nlinarith [hh]
  have hdiv : m / 10 ^ (e + 5) = a := by
    rw [hform, Nat.add_mul_div_left _ _ (by positivity)]
    have hp : 1 < 10 ^ (e + 5) := one_lt_pow₀ (by decide) (by omega)
    rw [Nat.div_eq_of_lt hp, zero_add]
  have hab : BinaryDigits a := by
    intro i
    have h := hb (e + 5 + i)
    rw [← hdiv]
    simpa only [digit, Nat.div_div_eq_div_mul, ← pow_add] using h
  refine ⟨u, e, a, hu, hum.trans hform, hab, ?_⟩
  have h1 := hab 0
  simp [digit] at h1
  have h0 : a % 10 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using ha
  omega

theorem expansion (e : ℕ) (v a : ℤ)
    (hmod : v % 100 = 1) (ha : a % 10 = 1)
    (h : v ^ 2 = 1 + 100000 * (10 : ℤ) ^ e * a) :
    ∃ k z : ℤ, v = 1 + 50000 * (10 : ℤ) ^ e * k ∧
    v ^ 3 = 1 + 150000 * (10 : ℤ) ^ e * a + 750000000 * ((10 : ℤ) ^ e) ^ 2 +
      1000000000 * ((10 : ℤ) ^ e) ^ 2 * z := by
  let P := (10 : ℤ) ^ e
  change v ^ 2 = 1 + 100000 * P * a at h
  obtain ⟨w, hw⟩ : ∃ w : ℤ, v = 1 + 100 * w := ⟨v / 100, by omega⟩
  have hc : IsCoprime (10 : ℤ) (1 + 50 * w) := ⟨-5 * w, 1, by ring⟩
  have hc' : IsCoprime ((10 : ℤ) ^ (e + 5)) (1 + 50 * w) := hc.pow_left
  have hd : (10 : ℤ) ^ (e + 5) ∣ (2 * (v - 1)) * (1 + 50 * w) := by
    refine ⟨a, ?_⟩
    rw [pow_add]
    change 2 * (v - 1) * (1 + 50 * w) = P * 100000 * a
    have h2 : 2 * (1 + 50 * w) = v + 1 := by omega
    nlinarith [show 2 * (v - 1) * (1 + 50 * w) = (v - 1) * (2 * (1 + 50 * w)) by ring,
      congrArg (fun n : ℤ => (v - 1) * n) h2]
  obtain ⟨k, hk⟩ := hc'.dvd_of_dvd_mul_right hd
  rw [pow_add] at hk
  change 2 * (v - 1) = P * 100000 * k at hk
  have hv : v = 1 + 50000 * P * k := by linarith
  obtain ⟨d, hodd⟩ : ∃ d : ℤ, a = 2 * d + 1 := ⟨a / 2, by omega⟩
  refine ⟨k, 15 * d * (d + 1) + 3 - 15625 * P * k ^ 3 * (3 * v + 1), hv, ?_⟩
  change v ^ 3 = 1 + 150000 * P * a + 750000000 * P ^ 2 + 1000000000 * P ^ 2 * _
  have hid : 8 * v ^ 3 - (8 + 12 * (v ^ 2 - 1) + 3 * (v ^ 2 - 1) ^ 2) = -(v - 1) ^ 3 * (3 * v + 1) := by
    ring
  have hY : v ^ 2 - 1 = 100000 * P * a := by linarith
  rw [hY, show v - 1 = 50000 * P * k by linarith] at hid
  rw [hodd] at hid ⊢
  linarith only [hid]

def rd (z w : ℤ) : ℤ := z / w % 10

theorem rd_scale {r w b : ℤ} (hr : 0 ≤ r) (hw : r < w) (q : ℤ) (_hq : 0 < q) :
    rd (r + w * b) (w * q) = rd b q := by
  have hpos : 0 < w := by omega
  unfold rd
  rw [← Int.ediv_ediv_of_nonneg (by omega : 0 ≤ w),
    Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hr hw, zero_add]

theorem rd_neg {z w : ℤ} (hw : 0 < w) (h : ¬ w ∣ z) :
    rd (-z) w = 9 - rd z w := by
  have hh := Int.emod_add_ediv_mul z w
  have hm := Int.emod_nonneg z hw.ne'
  have hlt := Int.emod_lt_of_pos z hw
  have hn : z % w ≠ 0 := fun hz => h (Int.dvd_of_emod_eq_zero hz)
  have eq : -z = (w - z % w) + (-1 - z / w) * w := by linarith only [hh]
  rw [rd, eq, Int.add_mul_ediv_right _ _ hw.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  unfold rd
  omega

theorem linear_digits {a : ℕ} (hb : BinaryDigits a) (i : ℕ) :
    digit (15 * a) (i + 1) ∈ ([0, 1, 5, 6] : List ℕ) := by
  let Q := 10 ^ i
  let d := a / Q % 10
  let v := a / Q / 10
  have hd : d ≤ 1 := hb i
  have hq : 0 < Q := by dsimp [Q]; positivity
  have ha : a = a % Q + Q * (d + 10 * v) := by
    dsimp [v, d]; rw [Nat.mod_add_div, Nat.mod_add_div]
  have hb0 := bin_rem hb i
  change 9 * (a % Q) < Q at hb0
  have hrem : 15 * (a % Q) + 5 * Q * d < 10 * Q := by
    have hh := Nat.mul_le_mul_left (5 * Q) hd
    simp only [Nat.mul_one] at hh
    omega
  have hdv : v % 10 ≤ 1 := by
    have hh := hb (i + 1)
    simpa only [v, Q, digit, pow_succ, Nat.div_div_eq_div_mul] using hh
  have eq : 15 * a = (15 * (a % Q) + 5 * Q * d) + (10 * Q) * (d + 15 * v) := by
    calc
      15 * a = 15 * (a % Q + Q * (d + 10 * v)) := congrArg (15 * ·) ha
      _ = _ := by ring
  change 15 * a / 10 ^ (i + 1) % 10 ∈ _
  rw [pow_succ', eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem, zero_add]
  simp only [List.mem_cons]
  omega

theorem rd_cast (n i : ℕ) : rd (n : ℤ) ((10 : ℤ) ^ i) = (digit n i : ℤ) := by
  unfold rd digit
  push_cast
  rfl

theorem critical {a : ℕ} (hb : BinaryDigits a) (e : ℕ) (z : ℤ) :
    let P := (10 : ℤ) ^ e
    rd (15 * (a : ℤ) + 75000 * P + 100000 * P * z) (10000 * P) ∉ ([0, 1, 5, 6] : List ℤ) := by
  let P := (10 : ℤ) ^ e
  let Q := 1000 * P
  let L := 15 * (a : ℤ)
  have hp : 0 < P := by dsimp [P]; positivity
  have hq : 0 < Q := by dsimp [Q]; positivity
  have hh (i : ℕ) : rd L ((10 : ℤ) ^ (i + 1)) ∈ ([0, 1, 5, 6] : List ℤ) := by
    have hv := linear_digits hb i
    have eq : L = ((15 * a : ℕ) : ℤ) := by dsimp [L]
    rw [eq, rd_cast]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    omega
  have hd := hh (e + 2)
  have ht := hh (e + 3)
  have E1 : (10 : ℤ) ^ (e + 2 + 1) = Q := by dsimp [Q, P]; ring
  have E2 : (10 : ℤ) ^ (e + 3 + 1) = Q * 10 := by dsimp [Q, P]; ring
  rw [E1] at hd
  rw [E2] at ht
  have HE : L + 75000 * P + 100000 * P * z = L % Q + Q * (L / Q + 75 + 100 * z) := by
    have hv := Int.emod_add_mul_ediv L Q
    dsimp [Q] at hv ⊢
    linarith only [hv]
  change rd (L + 75000 * P + 100000 * P * z) (10000 * P) ∉ _
  rw [HE, show 10000 * P = Q * 10 by dsimp [Q]; ring,
    rd_scale (Int.emod_nonneg _ hq.ne') (Int.emod_lt_of_pos _ hq) _ (by decide)]
  unfold rd at hd ht ⊢
  rw [← Int.ediv_ediv_of_nonneg hq.le] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ht ⊢
  omega

theorem four_impossible {C : Finset ℤ} (hc : C.card ≤ 3) {a b c d : ℤ}
    (ha : a ∈ C) (hb : b ∈ C) (hcm : c ∈ C) (hd : d ∈ C)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    False := by
  have hs : ({a, b, c, d} : Finset ℤ) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hh := Finset.card_le_card hs
  simp [hab, hac, had, hbc, hbd, hcd] at hh
  omega

theorem table_impossible {C : Finset ℤ} (hc : C.card ≤ 3) (t : ℕ) (ht : t ∈ ([1, 2, 3] : List ℕ))
    (a e : ℕ) (ha : a % 10 = 1) (hb : BinaryDigits a) (z D : ℤ)
    (heq : let P := (10 : ℤ) ^ e
      D = (t : ℤ) ^ 3 + (10000 * P) * ((t : ℤ) ^ 3 * (15 * a + 75000 * P + 100000 * P * z)))
    (hu : rd D 1 ∈ C ∨ rd D 1 - 1 ∈ C)
    (hh : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * e + 8 → rd D ((10 : ℤ) ^ i) ∈ C) : False := by
  let P := (10 : ℤ) ^ e
  let S := 10000 * P
  let B := 15 * (a : ℤ) + 75000 * P + 100000 * P * z
  change D = (t : ℤ) ^ 3 + S * ((t : ℤ) ^ 3 * B) at heq
  have hP : 0 < P := by dsimp [P]; positivity
  have ht' : t = 1 ∨ t = 2 ∨ t = 3 := by simpa using ht
  have htlo : 0 ≤ (t : ℤ) ^ 3 := by positivity
  have hts : (t : ℤ) ^ 3 < S := by
    dsimp [S]; rcases ht' with rfl | rfl | rfl <;> norm_num <;> omega
  have scale (q : ℤ) (hq : 0 < q) : rd D (S * q) = rd ((t : ℤ) ^ 3 * B) q := by
    rw [heq]; exact rd_scale htlo hts _ hq
  obtain ⟨k, hk⟩ : ∃ k : ℤ, D = (t : ℤ) ^ 3 + 10000 * k := by
    refine ⟨P * ((t : ℤ) ^ 3 * B), ?_⟩; rw [heq]; dsimp [S]; ring
  obtain ⟨j, hj⟩ : ∃ j : ℤ, B = 15 * (a : ℤ) + 1000 * j := by
    refine ⟨75 * P + 100 * P * z, ?_⟩; dsimp [B]; ring
  have ha2 := hb 1
  change a / 10 % 10 ≤ 1 at ha2
  have ha' : (a : ℤ) % 100 = 1 ∨ (a : ℤ) % 100 = 11 := by omega
  have h10 := hh 1 (by decide) (by omega)
  have h100 := hh 2 (by decide) (by omega)
  change rd D 10 ∈ C at h10
  change rd D 100 ∈ C at h100
  have hx1 := hh (e + 4) (by omega) (by omega)
  have hx2 := hh (e + 5) (by omega) (by omega)
  have hx3 := hh (e + 6) (by omega) (by omega)
  have hx4 := hh (2 * e + 8) (by omega) (by omega)
  rw [show (10 : ℤ) ^ (e + 4) = S * 1 by dsimp [S, P]; ring, scale _ (by decide)] at hx1
  rw [show (10 : ℤ) ^ (e + 5) = S * 10 by dsimp [S, P]; ring, scale _ (by decide)] at hx2
  rw [show (10 : ℤ) ^ (e + 6) = S * 100 by dsimp [S, P]; ring, scale _ (by decide)] at hx3
  rw [show (10 : ℤ) ^ (2 * e + 8) = S * (10000 * P) by
      dsimp [S, P]; rw [pow_add, pow_mul']; ring,
    scale _ (by dsimp [P]; positivity)] at hx4
  rcases ht' with rfl | rfl | rfl
  · norm_num at hk hx1 hx2 hx4
    have hcrit := critical hb e z
    change rd B (10000 * P) ∉ ([0, 1, 5, 6] : List ℤ) at hcrit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcrit
    have hd0 : rd D 10 = 0 := by unfold rd; omega
    have hd5 : rd B 1 = 5 := by unfold rd; omega
    have hd16 : rd B 10 = 1 ∨ rd B 10 = 6 := by unfold rd; omega
    rw [hd0] at h10
    rw [hd5] at hx1
    exact four_impossible hc h10 hx1 hx2 hx4 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · norm_num at hk hx2 hx3
    have hd0 : rd D 10 = 0 := by unfold rd; omega
    have hu8 : rd D 1 = 8 := by unfold rd; omega
    have h2 : rd (8 * B) 10 = 2 := by unfold rd; omega
    have h13 : rd (8 * B) 100 = 1 ∨ rd (8 * B) 100 = 3 := by unfold rd; omega
    rw [hd0] at h10; rw [hu8] at hu; rw [h2] at hx2
    rcases hu with hu | hu <;> exact four_impossible hc h10 hu hx2 hx3 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · norm_num at hk hx1
    have hd0 : rd D 100 = 0 := by unfold rd; omega
    have hu7 : rd D 1 = 7 := by unfold rd; omega
    have hd2 : rd D 10 = 2 := by unfold rd; omega
    have hd5 : rd (27 * B) 1 = 5 := by unfold rd; omega
    rw [hd0] at h100; rw [hu7] at hu; rw [hd2] at h10; rw [hd5] at hx1
    rcases hu with hu | hu <;> exact four_impossible hc h100 hu h10 hx1 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)

theorem signed_access (n e : ℕ) (D : ℤ) (hsign : D = (n : ℤ) ∨ D = -(n : ℤ))
    (hd : ¬ (10 : ℤ) ∣ D) (hn : 10 ^ (2 * e + 8) ≤ n) (hcard : (ds n).card ≤ 3) :
    ∃ C : Finset ℤ, C.card ≤ 3 ∧ (rd D 1 ∈ C ∨ rd D 1 - 1 ∈ C) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 2 * e + 8 → rd D ((10 : ℤ) ^ i) ∈ C := by
  let A : Finset ℤ := (ds n).image (fun d : ℕ => (d : ℤ))
  have hc : A.card ≤ 3 := Finset.card_image_le.trans hcard
  have hm (i : ℕ) (hi : i ≤ 2 * e + 8) : rd (n : ℤ) ((10 : ℤ) ^ i) ∈ A := by
    rw [rd_cast]
    exact Finset.mem_image_of_mem _ (digit_mem ((Nat.pow_le_pow_right (by decide : 0 < 10) hi).trans hn))
  have h0 : rd (n : ℤ) 1 ∈ A := by simpa using hm 0 (by omega)
  rcases hsign with h | h
  · exact ⟨A, hc, Or.inl (h ▸ h0), fun i _ hi => h ▸ hm i hi⟩
  · subst D
    let C := A.image (fun d : ℤ => 9 - d)
    have hnd : ¬ (10 : ℤ) ∣ (n : ℤ) := fun hh => hd (dvd_neg.mpr hh)
    refine ⟨C, Finset.card_image_le.trans hc, Or.inr ?_, ?_⟩
    · have hh := Finset.mem_image_of_mem (fun d : ℤ => 9 - d) h0
      have he : rd (-(n : ℤ)) 1 - 1 = 9 - rd (n : ℤ) 1 := by
        unfold rd; simp only [Int.ediv_one]; omega
      exact he ▸ hh
    · intro i hi hj
      have hw : ¬ (10 : ℤ) ^ i ∣ (n : ℤ) := fun hn =>
        hnd ((dvd_pow_self (10 : ℤ) (by omega : i ≠ 0)).trans hn)
      rw [rd_neg (by positivity) hw]
      exact Finset.mem_image_of_mem _ (hm i hj)

theorem enough_places (x u t e : ℕ) (hu : x = t * u) (ht : 0 < t) (v k : ℤ)
    (hsign : v = (u : ℤ) ∨ v = -(u : ℤ)) (hk : v = 1 + 50000 * (10 : ℤ) ^ e * k) (hn : k ≠ 0) :
    10 ^ (2 * e + 8) ≤ x ^ 3 := by
  let P : ℤ := 10 ^ e
  have hp : 0 < P := by dsimp [P]; positivity
  change v = 1 + 50000 * P * k at hk
  have hbig : 10000 * P ≤ (u : ℤ) := by
    by_cases hkpos : 0 < k
    · have hge := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ 50000 * P by positivity)
      rcases hsign with he | he <;> simp only [mul_one] at hge <;> omega
    · have hle := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ 50000 * P by positivity)
      rcases hsign with he | he <;> simp only [mul_neg_one] at hle <;> omega
  have hux : u ≤ x := by rw [hu]; simpa using Nat.mul_le_mul_right u ht
  have hh : 10000 * (10 : ℕ) ^ e ≤ u := by dsimp [P] at hbig; exact_mod_cast hbig
  have xpos : 0 < x := by
    have hpp : 0 < (10 : ℕ) ^ e := by positivity
    omega
  calc
    10 ^ (2 * e + 8) = (10000 * 10 ^ e) ^ 2 := by rw [pow_add, pow_mul']; ring
    _ ≤ x ^ 2 := Nat.pow_le_pow_left (hh.trans hux) _
    _ ≤ x ^ 3 := Nat.pow_le_pow_right xpos (by decide)

theorem choose_sign {t u x : ℕ} (ht : t ∈ ([1, 2, 3] : List ℕ)) (hu : x = t * u)
    (hm : x % 10000 = t ∨ x % 10000 = 10000 - t) :
    ∃ v : ℤ, (v = (u : ℤ) ∨ v = -(u : ℤ)) ∧ v % 100 = 1 := by
  have ht' : t = 1 ∨ t = 2 ∨ t = 3 := by simpa using ht
  rcases hm with hm | hm
  · refine ⟨u, Or.inl rfl, ?_⟩
    rcases ht' with rfl | rfl | rfl <;> omega
  · refine ⟨-(u : ℤ), Or.inr rfl, ?_⟩
    rcases ht' with rfl | rfl | rfl <;> omega

theorem no_large_t123 {x t : ℕ} (hx : 10000000 ≤ x) (ht : t ∈ ([1, 2, 3] : List ℕ))
    (hds2 : ds (x ^ 2) = {0, t ^ 2}) (hm : x ^ 2 % 100000 = t ^ 2)
    (hs : x % 10000 = t ∨ x % 10000 = 10000 - t) (h3 : (ds (x ^ 3)).card ≤ 3) : False := by
  obtain ⟨u, e, a, hu, hua, hb, ha⟩ := normalized (by omega : 10000 ≤ x) ht hds2 hm
  obtain ⟨v, hv, hvm⟩ := choose_sign ht hu hs
  have he : v ^ 2 = 1 + 100000 * (10 : ℤ) ^ e * a := by
    have h : (u : ℤ) ^ 2 = 1 + (10 : ℤ) ^ (e + 5) * a := by exact_mod_cast hua
    rw [pow_add] at h
    rcases hv with hsign | hsign <;> rw [hsign] <;> nlinarith only [h]
  have ha' : (a : ℤ) % 10 = 1 := by omega
  obtain ⟨k, w, hk, hw⟩ := expansion e v a hvm ha' he
  let D := (t : ℤ) ^ 3 * v ^ 3
  let P := (10 : ℤ) ^ e
  have hD : D = (t : ℤ) ^ 3 + (10000 * P) * ((t : ℤ) ^ 3 * (15 * a + 75000 * P + 100000 * P * w)) := by
    dsimp [D, P]; rw [hw]; ring
  have hsign : D = ((x ^ 3 : ℕ) : ℤ) ∨ D = -((x ^ 3 : ℕ) : ℤ) := by
    rw [hu]
    rcases hv with hh | hh
    · left; dsimp [D]; rw [hh]; ring
    · right; dsimp [D]; rw [hh]; ring
  have ht' : t = 1 ∨ t = 2 ∨ t = 3 := by simpa using ht
  have hnd : ¬ (10 : ℤ) ∣ D := by
    obtain ⟨m, h⟩ : ∃ m : ℤ, D = (t : ℤ) ^ 3 + 10 * m := by
      refine ⟨1000 * P * ((t : ℤ) ^ 3 * (15 * a + 75000 * P + 100000 * P * w)), ?_⟩
      rw [hD]; ring
    rcases ht' with rfl | rfl | rfl <;> norm_num at h <;> omega
  have hkn : k ≠ 0 := by
    intro hh
    rw [hh] at hk; simp at hk
    rw [hk] at he
    have hpos : 0 < 100000 * (10 : ℤ) ^ e * (a : ℤ) := by
      have hap : 0 < (a : ℤ) := by omega
      positivity
    linarith
  have hsize := enough_places x u t e hu (by omega) v k hv hk hkn
  obtain ⟨C, hc, h0, hi⟩ := signed_access (x ^ 3) e D hsign hnd hsize h3
  exact table_impossible hc t ht a e ha hb w D hD h0 hi

lemma sq_bounds_imp_digit {m a c : ℕ} (ha : 0 < a)
    (hlo : a * 10 ^ c ≤ m) (hhi : m < (a + 1) * 10 ^ c) :
    digit m c = a % 10 ∧ 10 ^ c ≤ m := by
  have h10 : 10 ^ c ≤ m := le_trans (Nat.le_mul_of_pos_left _ ha) hlo
  have hge : a ≤ m / 10 ^ c :=
    (Nat.le_div_iff_mul_le (by positivity)).2 hlo
  have hlt : m / 10 ^ c < a + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hhi)
  have hdiv : m / 10 ^ c = a := by omega
  exact ⟨by simp [digit, hdiv], h10⟩

lemma digits_len_ge {x : ℕ} (hx : 10000000 ≤ x) :
    ∃ L : ℕ, 10 ^ (L + 2) ≤ x ^ 2 ∧ x ^ 2 < 10 ^ (L + 3) := by
  have h14 : 10 ^ 14 ≤ x ^ 2 := by
    have : (10000000 : ℕ) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
    exact le_trans (by norm_num) this
  have hx0 : x ^ 2 ≠ 0 := by omega
  have hlt : x ^ 2 < 10 ^ (Nat.digits 10 (x ^ 2)).length :=
    Nat.lt_base_pow_length_digits (by decide)
  have hle : 10 ^ (Nat.digits 10 (x ^ 2)).length ≤ 10 * x ^ 2 :=
    Nat.base_pow_length_digits_le 10 (x ^ 2) (by decide) hx0
  have hlen : 15 ≤ (Nat.digits 10 (x ^ 2)).length := by
    by_contra h
    have hpow : 10 ^ (Nat.digits 10 (x ^ 2)).length ≤ 10 ^ 14 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨(Nat.digits 10 (x ^ 2)).length - 3, ?_, ?_⟩
  · have he : (Nat.digits 10 (x ^ 2)).length = ((Nat.digits 10 (x ^ 2)).length - 3) + 3 := by omega
    rw [he, pow_succ'] at hle
    omega
  · have he : ((Nat.digits 10 (x ^ 2)).length - 3) + 3 = (Nat.digits 10 (x ^ 2)).length := by omega
    rw [he]
    exact hlt

lemma cube_between {x A B C F E D : ℕ}
    (h1 : A * 10 ^ E ≤ x ^ 2) (h2 : x ^ 2 < B * 10 ^ E)
    (hC : C ^ 2 * 10 ^ (2 * D) < A ^ 3 * 10 ^ (3 * E))
    (hF : B ^ 3 * 10 ^ (3 * E) ≤ F ^ 2 * 10 ^ (2 * D)) :
    C * 10 ^ D < x ^ 3 ∧ x ^ 3 < F * 10 ^ D := by
  have hlo : (C * 10 ^ D) ^ 2 < (x ^ 3) ^ 2 := by
    calc (C * 10 ^ D) ^ 2 = C ^ 2 * 10 ^ (2 * D) := by ring
      _ < A ^ 3 * 10 ^ (3 * E) := hC
      _ = (A * 10 ^ E) ^ 3 := by ring
      _ ≤ (x ^ 2) ^ 3 := Nat.pow_le_pow_left h1 3
      _ = (x ^ 3) ^ 2 := by ring
  have hhi : (x ^ 3) ^ 2 < (F * 10 ^ D) ^ 2 := by
    calc (x ^ 3) ^ 2 = (x ^ 2) ^ 3 := by ring
      _ < (B * 10 ^ E) ^ 3 := Nat.pow_lt_pow_left h2 (by decide)
      _ = B ^ 3 * 10 ^ (3 * E) := by ring
      _ ≤ F ^ 2 * 10 ^ (2 * D) := hF
      _ = (F * 10 ^ D) ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hle' : x ^ 3 ≤ C * 10 ^ D := not_lt.mp hle
    have := Nat.pow_le_pow_left hle' 2
    omega
  · by_contra hle
    have hle' : F * 10 ^ D ≤ x ^ 3 := not_lt.mp hle
    have := Nat.pow_le_pow_left hle' 2
    omega

lemma mul_le_of_le_div {m A P : ℕ} (h : A ≤ m / P) : A * P ≤ m :=
  (Nat.mul_le_mul_right P h).trans (Nat.div_mul_le_self m P)

lemma lt_mul_of_div_lt {m B P : ℕ} (hP : 0 < P) (h : m / P < B) : m < B * P := by
  have hB : m / P + 1 ≤ B := h
  have h1 := Nat.div_add_mod m P
  have h2 := Nat.mod_lt m hP
  calc m = P * (m / P) + m % P := h1.symm
    _ < P * (m / P) + P := by omega
    _ = P * (m / P + 1) := by ring
    _ ≤ P * B := Nat.mul_le_mul_left P hB
    _ = B * P := mul_comm _ _

theorem no_89_037 {x : ℕ} (hx : 10000000 ≤ x)
    (hds2 : ds (x ^ 2) = {8, 9}) (hds3 : ds (x ^ 3) = {0, 3, 7}) : False := by
  obtain ⟨L, hlo, hhi⟩ := digits_len_ge hx
  have hd2_mem : digit (x ^ 2) (L + 2) ∈ ds (x ^ 2) := digit_mem hlo
  have hd1_mem : digit (x ^ 2) (L + 1) ∈ ds (x ^ 2) :=
    digit_mem (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hlo)
  have hd0_mem : digit (x ^ 2) L ∈ ds (x ^ 2) :=
    digit_mem (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hlo)
  rw [hds2] at hd2_mem hd1_mem hd0_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd2_mem hd1_mem hd0_mem
  have hdiv2_lt : x ^ 2 / 10 ^ (L + 2) < 10 := by
    rw [pow_succ] at hhi
    exact Nat.div_lt_of_lt_mul hhi
  have hd2_eq : x ^ 2 / 10 ^ (L + 2) = digit (x ^ 2) (L + 2) := by
    simp [digit, Nat.mod_eq_of_lt hdiv2_lt]
  have hd1_eq : x ^ 2 / 10 ^ (L + 1) = 10 * digit (x ^ 2) (L + 2) + digit (x ^ 2) (L + 1) := by
    have hsplit := Nat.div_add_mod (x ^ 2 / 10 ^ (L + 1)) 10
    have hdiv10 : (x ^ 2 / 10 ^ (L + 1)) / 10 = digit (x ^ 2) (L + 2) := by
      rw [← hd2_eq, Nat.div_div_eq_div_mul, ← pow_succ]
    have hmod10 : (x ^ 2 / 10 ^ (L + 1)) % 10 = digit (x ^ 2) (L + 1) := rfl
    omega
  have hd0_eq : x ^ 2 / 10 ^ L =
      100 * digit (x ^ 2) (L + 2) + 10 * digit (x ^ 2) (L + 1) + digit (x ^ 2) L := by
    have hsplit := Nat.div_add_mod (x ^ 2 / 10 ^ L) 10
    have hdiv10 : (x ^ 2 / 10 ^ L) / 10 = x ^ 2 / 10 ^ (L + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have hmod10 : (x ^ 2 / 10 ^ L) % 10 = digit (x ^ 2) L := rfl
    omega
  rcases Nat.even_or_odd L with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hL2 : k + k = 2 * k := by omega
    rw [hL2] at hlo hhi hd2_eq hd1_eq hd0_eq hd2_mem hd1_mem hd0_mem
    rcases hd2_mem with h2 | h2
    · have ha1 : 88 * 10 ^ (2 * k + 1) ≤ x ^ 2 := mul_le_of_le_div (by omega)
      have ha2 : x ^ 2 < 90 * 10 ^ (2 * k + 1) := lt_mul_of_div_lt (by positivity) (by omega)
      have hcb := cube_between (C := 2) (F := 3) (D := 3 * k + 4) ha1 ha2
        (by rw [show 2 * (3 * k + 4) = 6 * k + 8 by omega,
                show 3 * (2 * k + 1) = 6 * k + 3 by omega, pow_add, pow_add]
            have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
            nlinarith)
        (by rw [show 2 * (3 * k + 4) = 6 * k + 8 by omega,
                show 3 * (2 * k + 1) = 6 * k + 3 by omega, pow_add, pow_add]
            have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
            nlinarith)
      obtain ⟨hd, h10⟩ := sq_bounds_imp_digit (by decide) hcb.1.le hcb.2
      have hmem := digit_mem h10
      rw [hd, hds3] at hmem
      simp at hmem
    · have ha1 : 988 * 10 ^ (2 * k) ≤ x ^ 2 := mul_le_of_le_div (by omega)
      have ha2 : x ^ 2 < 1000 * 10 ^ (2 * k) := lt_mul_of_div_lt (by positivity) (by omega)
      have hcb := cube_between (C := 31) (F := 32) (D := 3 * k + 3) ha1 ha2
        (by rw [show 2 * (3 * k + 3) = 6 * k + 6 by omega,
                show 3 * (2 * k) = 6 * k by omega, pow_add]
            have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
            nlinarith)
        (by rw [show 2 * (3 * k + 3) = 6 * k + 6 by omega,
                show 3 * (2 * k) = 6 * k by omega, pow_add]
            have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
            nlinarith)
      obtain ⟨hd, h10⟩ := sq_bounds_imp_digit (by decide) hcb.1.le hcb.2
      have hmem := digit_mem h10
      rw [hd, hds3] at hmem
      simp at hmem
  · have he1 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    have he2 : 2 * k + 1 + 2 = 2 * k + 3 := by omega
    simp only [he1, he2] at hlo hhi hd2_eq hd1_eq hd0_eq hd2_mem hd1_mem hd0_mem
    rcases hd2_mem with h2 | h2
    · have ha1 : 88 * 10 ^ (2 * k + 2) ≤ x ^ 2 := mul_le_of_le_div (by omega)
      have ha2 : x ^ 2 < 90 * 10 ^ (2 * k + 2) := lt_mul_of_div_lt (by positivity) (by omega)
      have hcb := cube_between (C := 8) (F := 9) (D := 3 * k + 5) ha1 ha2
        (by rw [show 2 * (3 * k + 5) = 6 * k + 10 by omega,
                show 3 * (2 * k + 2) = 6 * k + 6 by omega, pow_add, pow_add]
            have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
            nlinarith)
        (by rw [show 2 * (3 * k + 5) = 6 * k + 10 by omega,
                show 3 * (2 * k + 2) = 6 * k + 6 by omega, pow_add, pow_add]
            have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
            nlinarith)
      obtain ⟨hd, h10⟩ := sq_bounds_imp_digit (by decide) hcb.1.le hcb.2
      have hmem := digit_mem h10
      rw [hd, hds3] at hmem
      simp at hmem
    · have ha1 : 98 * 10 ^ (2 * k + 2) ≤ x ^ 2 := mul_le_of_le_div (by omega)
      have ha2 : x ^ 2 < 100 * 10 ^ (2 * k + 2) := lt_mul_of_div_lt (by positivity) (by omega)
      have hcb := cube_between (C := 9) (F := 10) (D := 3 * k + 5) ha1 ha2
        (by rw [show 2 * (3 * k + 5) = 6 * k + 10 by omega,
                show 3 * (2 * k + 2) = 6 * k + 6 by omega, pow_add, pow_add]
            have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
            nlinarith)
        (by rw [show 2 * (3 * k + 5) = 6 * k + 10 by omega,
                show 3 * (2 * k + 2) = 6 * k + 6 by omega, pow_add, pow_add]
            have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
            nlinarith)
      obtain ⟨hd, h10⟩ := sq_bounds_imp_digit (by decide) hcb.1.le hcb.2
      have hmem := digit_mem h10
      rw [hd, hds3] at hmem
      simp at hmem

theorem no_56_269 {x : ℕ} (hx : 10000000 ≤ x)
    (hds2 : ds (x ^ 2) = {5, 6}) (hds3 : ds (x ^ 3) = {2, 6, 9}) : False := by
  obtain ⟨L, hlo, hhi⟩ := digits_len_ge hx
  let M := L + 2
  have hlo' : 10 ^ M ≤ x ^ 2 := hlo
  have hhi' : x ^ 2 < 10 ^ (M + 1) := hhi
  have hd_mem : digit (x ^ 2) M ∈ ds (x ^ 2) := digit_mem hlo'
  rw [hds2] at hd_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
  have hdiv_lt : x ^ 2 / 10 ^ M < 10 := by
    rw [pow_succ] at hhi'
    exact Nat.div_lt_of_lt_mul hhi'
  have hd_eq : x ^ 2 / 10 ^ M = digit (x ^ 2) M := by
    simp [digit, Nat.mod_eq_of_lt hdiv_lt]
  have ha1 : 5 * 10 ^ M ≤ x ^ 2 := mul_le_of_le_div (by omega)
  have ha2 : x ^ 2 < 7 * 10 ^ M := lt_mul_of_div_lt (by positivity) (by omega)
  rcases Nat.even_or_odd M with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hM2 : M = 2 * k := by omega
    rw [hM2] at ha1 ha2
    have hcb := cube_between (C := 1) (F := 2) (D := 3 * k + 1) ha1 ha2
      (by rw [show 2 * (3 * k + 1) = 6 * k + 2 by omega,
              show 3 * (2 * k) = 6 * k by omega, pow_add]
          have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
          nlinarith)
      (by rw [show 2 * (3 * k + 1) = 6 * k + 2 by omega,
              show 3 * (2 * k) = 6 * k by omega, pow_add]
          have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
          nlinarith)
    obtain ⟨hd, h10⟩ := sq_bounds_imp_digit (by decide) hcb.1.le hcb.2
    have hmem := digit_mem h10
    rw [hd, hds3] at hmem
    simp at hmem
  · have hM2 : M = 2 * k + 1 := by omega
    rw [hM2] at ha1 ha2
    have hcb := cube_between (C := 3) (F := 6) (D := 3 * k + 2) ha1 ha2
      (by rw [show 2 * (3 * k + 2) = 6 * k + 4 by omega,
              show 3 * (2 * k + 1) = 6 * k + 3 by omega, pow_add, pow_add]
          have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
          nlinarith)
      (by rw [show 2 * (3 * k + 2) = 6 * k + 4 by omega,
              show 3 * (2 * k + 1) = 6 * k + 3 by omega, pow_add, pow_add]
          have hp : 0 < (10 : ℕ) ^ (6 * k) := by positivity
          nlinarith)
    have h10 : 10 ^ (3 * k + 2) ≤ x ^ 3 :=
      le_trans (Nat.le_mul_of_pos_left _ (by decide)) hcb.1.le
    have hge : 3 ≤ x ^ 3 / 10 ^ (3 * k + 2) :=
      (Nat.le_div_iff_mul_le (by positivity)).2 hcb.1.le
    have hlt : x ^ 3 / 10 ^ (3 * k + 2) < 6 :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hcb.2)
    have hdig : digit (x ^ 3) (3 * k + 2) = x ^ 3 / 10 ^ (3 * k + 2) := by
      simp [digit, Nat.mod_eq_of_lt (by omega : x ^ 3 / 10 ^ (3 * k + 2) < 10)]
    have hmem := digit_mem h10
    rw [hdig, hds3] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega

lemma small_ok_exact (n : ℕ) (hsq : n ^ 2 < 10 ^ 7) (hcb : n ^ 3 < 10 ^ 7)
    (hok : popcount10 (digitsMask 7 (n ^ 2)) ≤ 2 ∧ popcount10 (digitsMask 7 (n ^ 3)) ≤ 3) :
    (ds (n ^ 2)).card ≤ 2 ∧ (ds (n ^ 3)).card ≤ 3 := by
  rw [← popcount10_digitsMask hsq, ← popcount10_digitsMask hcb]
  exact hok

end A202940R3H1

theorem OMA.solution : OMA.R_oeis_a202940_R3.H1 := by
  intro n h10
  constructor
  · rintro ⟨h2, h3⟩
    have hunit : n % 10 ≠ 0 := fun h => h10 (Nat.dvd_of_mod_eq_zero h)
    by_cases hsmall : n < 10000000
    · exact A202940R3H1.small_core hunit hsmall h2 h3
    · exfalso
      rcases A202940R3H1.large_core hunit (by omega) h2 h3 with
        ⟨hs2, hs3⟩ | ⟨hs2, hs3⟩ | ⟨t, ht, hs2, hm, hs⟩
      · exact A202940R3H1.no_89_037 (by omega) hs2 hs3
      · exact A202940R3H1.no_56_269 (by omega) hs2 hs3
      · exact A202940R3H1.no_large_t123 (by omega) ht hs2 hm hs h3
  · intro hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact A202940R3H1.small_ok_exact _ (by decide) (by decide) (by decide +kernel)
