import OMAReductions.R_oeis_a351327_R1

namespace OMA.R_oeis_a351327_R1_H2_R1

open OMA.S_oeis_a351327

/-- These two normalized successors both send their square to 100 and then to one. -/
def H1 : Prop := ∀ p a b c : ℕ, p ∈ ([2, 5] : List ℕ) →
  let r := p ^ a * 3 ^ b * 7 ^ c
  10 ^ 12 < r → ∀ w q : ℕ, q ∈ ([5, 105] : List ℕ) → f (r ^ 2) ≠ (10 ^ w * q) ^ 2

/-- A different successor leading to a nontrivial power of 100 has to be large
itself, not just the original root. -/
def H2 : Prop := ∀ p a b c : ℕ, p ∈ ([2, 5] : List ℕ) →
  let r := p ^ a * 3 ^ b * 7 ^ c
  10 ^ 12 < r → ∀ t A B C w : ℕ, t ∈ ([2, 5] : List ℕ) →
    let q := t ^ A * 3 ^ B * 7 ^ C
    10 ^ 12 < q → f (r ^ 2) = (10 ^ w * q) ^ 2 → ∀ z : ℕ, 0 < z → f (q ^ 2) ≠ (10 ^ z) ^ 2

/-- The other possible last square has a nontrivial root made up of threes
and sevens after stripping zeros. The last three digits impose the exponent congruence;
the last nine digits exclude the whole exponent box through 1000. -/
def H3 : Prop := ∀ p a b c : ℕ, p ∈ ([2, 5] : List ℕ) →
  let r := p ^ a * 3 ^ b * 7 ^ c
  10 ^ 130 < r → ∀ z i j : ℕ, 1000 < max i j → 50 ∣ i + 5 * j →
    f^[2] (r ^ 2) = (10 ^ z * (3 ^ i * 7 ^ j)) ^ 2 → f ((3 ^ i * 7 ^ j) ^ 2) ≠ 1

lemma one_fixed : f 1 = 1 := by decide

/-- Once an orbit reaches one, any later starting point on it also reaches one. -/
lemma next_reaches {x : ℕ} (h : ∃ t : ℕ, f^[t] x = 1) : ∃ t : ℕ, f^[t] (f x) = 1 := by
  obtain ⟨_ | t, ht⟩ := h
  · change x = 1 at ht
    exact ⟨0, ht ▸ one_fixed⟩
  · exact ⟨t, ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- For small digit products the orbit either hits one within the bound, or enters
an explicit forward-invariant set disjoint from one. No bound on orbit length is assumed. -/
lemma small_root {d : ℕ} (hd : d ≤ 100) (h : ∃ t : ℕ, f^[t] (d ^ 2) = 1) :
    f^[2] (d ^ 2) = 1 := by
  let trap : List ℕ := [4, 16, 36, 64, 81, 144, 256, 324, 400, 576, 900, 1024, 1296,
    1764, 2304, 2916, 3136, 3600, 4096, 5184, 6400, 8100, 9216, 11664, 15876, 16384,
    19600, 20736, 25600, 26244, 28224, 32400, 36864, 44100, 46656, 50176, 63504,
    65536, 72900, 82944, 90000, 104976, 112896, 129600, 147456, 331776, 589824, 614656,
    656100, 705600, 746496, 1285956, 1327104, 2125764, 2160900, 2286144, 2822400,
    2985984, 3572100, 5308416, 7001316, 7290000, 8294400, 9437184, 11289600, 11943936,
    18662400, 306110016, 466560000, 530841600, 585252864, 1316818944, 27518828544,
    42998169600, 64524128256, 234101145600, 268738560000, 386983526400, 557256278016,
    589824000000, 849346560000, 2821109907456, 4740548198400, 26635508121600,
    32883343360000, 49787136000000, 55725627801600]
  have closed : ∀ x ∈ trap, f x ∈ trap := by unfold trap; decide +kernel
  have start : ∀ i : Fin 101, f^[2] (i.val ^ 2) = 1 ∨ f (i.val ^ 2) ∈ trap := by
    unfold trap; decide +kernel
  rcases start ⟨d, by omega⟩ with done | inside
  · exact done
  · obtain ⟨t, ht⟩ := next_reaches h
    have stays (j : ℕ) : f^[j] (f (d ^ 2)) ∈ trap := by
      induction j with
      | zero => exact inside
      | succ j ih => rw [Function.iterate_succ_apply']; exact closed _ ih
    have not_one : 1 ∉ trap := by unfold trap; decide
    exact False.elim (not_one (ht ▸ stays t))

lemma square_shift (e r : ℕ) : f ((10 ^ e * r) ^ 2) = f (r ^ 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [mul_pow, ← pow_mul, f, Nat.digits_base_pow_mul (by decide) (pow_pos hr 2)]
    simp [f]

/-- Even unbounded digit products are covered when their zero-stripped part is small. -/
lemma small_core {x r e : ℕ} (hx : f x = (10 ^ e * r) ^ 2) (hr : r ≤ 100)
    (hit : ∃ t : ℕ, f^[t] x = 1) : f^[3] x = 1 := by
  obtain ⟨t, ht⟩ := next_reaches (next_reaches hit)
  rw [hx, square_shift] at ht
  change f (f (f x)) = 1
  rw [hx, square_shift]
  exact small_root hr ⟨t + 1, ht⟩

lemma digit_factors (l : List ℕ) (h : ∀ u ∈ l, 0 < u ∧ u < 10) :
    ∃ a b c e : ℕ, l.prod = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ e := by
  induction l with
  | nil => exact ⟨0, 0, 0, 0, rfl⟩
  | cons u l ih =>
    obtain ⟨hu, hu'⟩ := h u (by simp)
    have digits : ∀ i : Fin 10, 0 < i.val → ∃ a b c e : Fin 4,
        i.val = 2 ^ a.val * 3 ^ b.val * 5 ^ c.val * 7 ^ e.val := by decide +kernel
    obtain ⟨a, b, c, e, h₁⟩ := digits ⟨u, hu'⟩ hu
    obtain ⟨A, B, C, E, h₂⟩ := ih (fun v hv => h v (by simp [hv]))
    refine ⟨a.val + A, b.val + B, c.val + C, e.val + E, ?_⟩
    change u = _ at h₁
    rw [List.prod_cons, h₁, h₂]; simp only [pow_add]; ac_rfl

lemma normalized_first (x : ℕ) : ∃ z a b c : ℕ,
    f x = (10 ^ z * (2 ^ a * 3 ^ b * 7 ^ c)) ^ 2 ∨
    f x = (10 ^ z * (5 ^ (a + 1) * 3 ^ b * 7 ^ c)) ^ 2 := by
  obtain ⟨A, B, C, E, h⟩ := digit_factors ((Nat.digits 10 x).filter (· ≠ 0)) (by
    intro u hu
    obtain ⟨hd, hn⟩ := List.mem_filter.mp hu
    exact ⟨Nat.pos_of_ne_zero (by simpa using hn), Nat.digits_lt_base (by decide) hd⟩)
  unfold f; rw [h]
  rcases le_or_gt C A with hle | hlt
  · refine ⟨C, A-C, B, E, Or.inl ?_⟩
    have hA : 2 ^ A = (2 : ℕ) ^ C * 2 ^ (A - C) := by rw [← pow_add]; congr 1; omega
    rw [hA, show (10 : ℕ) = 2 * 5 by decide, mul_pow 2 5 C]; ring
  · refine ⟨A, C-A-1, B, E, Or.inr ?_⟩
    have hC : 5 ^ C = (5 : ℕ) ^ A * 5 ^ (C - A - 1 + 1) := by rw [← pow_add]; congr 1; omega
    rw [hC, show (10 : ℕ) = 2 * 5 by decide, mul_pow 2 5 A]; ring

lemma exponent_bounds {p a b c r N A B C : ℕ} (hp : 2 ≤ p)
    (hr : r = p ^ a * 3 ^ b * 7 ^ c) (hb : r ≤ N)
    (hA : N < 2 ^ A) (hB : N < 3 ^ B) (hC : N < 7 ^ C) : a < A ∧ b < B ∧ c < C := by
  have cutoff {m i k : ℕ} (hm : 0 < m) (h : m ^ i ≤ N) (hk : N < m ^ k) : i < k := by
    by_contra! hc
    exact (not_lt_of_ge h) (hk.trans_le (Nat.pow_le_pow_right hm hc))
  have hab : p ^ a * 3 ^ b ≤ r := hr ▸ Nat.le_mul_of_pos_right _ (by positivity)
  exact ⟨cutoff (by decide : 0 < 2) ((Nat.pow_le_pow_left hp a).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 3) b)).trans (hab.trans hb))) hA,
    cutoff (by decide : 0 < 3) ((Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < p) a)).trans (hab.trans hb)) hB,
    cutoff (by decide : 0 < 7) ((hr ▸ Nat.le_mul_of_pos_left _ (by positivity) : 7 ^ c ≤ r).trans hb) hC⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- All normalized roots through one million are classified by their eventual behavior.
The list consists of non-one cycles; the finite check only needs to enter their union. -/
lemma bounded_classification {p a b c r : ℕ} (hp : p = 2 ∨ p = 5)
    (hr : r = p ^ a * 3 ^ b * 7 ^ c) (hb : r ≤ 1000000)
    (hit : ∃ t : ℕ, f^[t] (r ^ 2) = 1) : r = 1 ∨ r = 5 ∨ r = 105 := by
  let bad : List ℕ := [324, 576, 44100, 256, 3600, 11664, 20736, 63504, 129600,
    15876, 2822400, 65536, 7290000, 49787136000000, 64524128256, 849346560000,
    386983526400, 55725627801600, 5308416, 8294400, 914457600, 3657830400]
  have closed : ∀ x ∈ bad, f x ∈ bad := by unfold bad; decide +kernel
  have tab : ∀ (v : Bool) (i : Fin 20) (j : Fin 13) (k : Fin 8),
      let s : ℕ := (if v then 2 else 5) ^ i.val * 3 ^ j.val * 7 ^ k.val
      1000000 < s ∨ (s = 1 ∨ s = 5 ∨ s = 105) ∨ f^[30] (s ^ 2) ∈ bad := by
    unfold bad; decide +kernel
  obtain ⟨hi, hj, hk⟩ := exponent_bounds (by omega : 2 ≤ p) hr hb
    (by decide : 1000000 < 2 ^ 20) (by decide : 1000000 < 3 ^ 13) (by decide : 1000000 < 7 ^ 8)
  have H : 1000000 < r ∨ (r = 1 ∨ r = 5 ∨ r = 105) ∨ f^[30] (r ^ 2) ∈ bad := by
    rcases hp with rfl | rfl <;> subst r
    · exact tab true ⟨a, hi⟩ ⟨b, hj⟩ ⟨c, hk⟩
    · exact tab false ⟨a, hi⟩ ⟨b, hj⟩ ⟨c, hk⟩
  rcases H with large | good | cycling
  · omega
  · exact good
  · have later (j : ℕ) : ∃ t : ℕ, f^[t] (f^[j] (r ^ 2)) = 1 := by
      induction j with
      | zero => exact hit
      | succ j ih => rw [Function.iterate_succ_apply']; exact next_reaches ih
    obtain ⟨t, ht⟩ := later 30
    have stays (j : ℕ) : f^[j] (f^[30] (r ^ 2)) ∈ bad := by
      induction j with
      | zero => exact cycling
      | succ j ih => rw [Function.iterate_succ_apply']; exact closed _ ih
    have h1 : 1 ∉ bad := by unfold bad; decide
    exact False.elim (h1 (ht ▸ stays t))

lemma exceptional_roots {r : ℕ} (h : r = 1 ∨ r = 5 ∨ r = 105) : f^[2] (r ^ 2) = 1 := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- Exact membership for a positive input from either normalized family below the cutoff. -/
lemma bounded_membership {x p a b c r e : ℕ} (hx : 0 < x) (hp : p = 2 ∨ p = 5)
    (hr : r = p ^ a * 3 ^ b * 7 ^ c) (hb : r ≤ 1000000)
    (hfirst : f x = (10 ^ e * r) ^ 2) : IsTerm x ↔ r = 1 ∨ r = 5 ∨ r = 105 := by
  constructor
  · intro hx'
    obtain ⟨t, ht⟩ := next_reaches (next_reaches hx'.2)
    rw [hfirst, square_shift] at ht
    exact bounded_classification hp hr hb ⟨t + 1, ht⟩
  · intro hg
    refine ⟨hx, 3, ?_⟩
    change f (f (f x)) = 1
    rw [hfirst, square_shift]
    exact exceptional_roots hg

lemma binary_digit {n : ℕ} (h : f n = 1) (k : ℕ) : n / 10 ^ k % 10 ≤ 1 := by
  let ds := Nat.digits 10 n
  have hp : (ds.filter (· ≠ 0)).prod = 1 := by
    change (ds.filter (· ≠ 0)).prod ^ 2 = 1 at h
    simpa only [Nat.pow_eq_one, Nat.reduceEqDiff, or_false] using h
  rw [← Nat.getD_digits n k (by decide : 2 ≤ 10)]
  change ds.getD k 0 ≤ 1
  rw [List.getD_eq_getElem?_getD]
  cases he : ds[k]? with
  | none => decide
  | some u =>
    change u ≤ 1
    by_cases hu : u = 0
    · omega
    · have hu' : u ∈ ds.filter (· ≠ 0) := List.mem_filter.mpr ⟨List.mem_of_getElem? he, by simpa using hu⟩
      have hv := List.dvd_prod hu'
      rw [hp] at hv
      exact Nat.le_of_dvd (by decide) hv

lemma binary_square_suffix {r : ℕ} (hr : ¬ 10 ∣ r) (h : f (r ^ 2) = 1) : r ^ 2 ≡ 1 [MOD 1000] := by
  have h0 := binary_digit h 0
  have h1 := binary_digit h 1
  have h2 := binary_digit h 2
  simp only [pow_zero, Nat.div_one, pow_one, Nat.reducePow] at h0 h1 h2
  have hmod : (r % 1000) ^ 2 % 1000 = r ^ 2 % 1000 := (Nat.mod_modEq r 1000).pow 2
  have check : ∀ i : Fin 1000, ¬ 10 ∣ i.val →
      let s := i.val ^ 2 % 1000
      s % 10 ≤ 1 → s / 10 % 10 ≤ 1 → s / 100 ≤ 1 → s = 1 := by decide +kernel
  change r ^ 2 % 1000 = 1
  rw [← hmod]
  apply check ⟨r % 1000, Nat.mod_lt _ (by decide)⟩ (by change ¬ 10 ∣ r % 1000; omega)
  all_goals dsimp only; rw [hmod]; omega

lemma terminal_residue {b c : ℕ} (h : f ((3 ^ b * 7 ^ c) ^ 2) = 1) : 50 ∣ b + 5*c := by
  have hr : Odd (3 ^ b * 7 ^ c : ℕ) := ((by decide : Odd (3:ℕ)).pow).mul ((by decide : Odd (7:ℕ)).pow)
  have hs := binary_square_suffix (r := 3 ^ b * 7 ^ c) (by obtain ⟨k, hk⟩ := hr; omega) h
  have hp : 9 ^ (b + 5*c) ≡ (3 ^ b * 7 ^ c)^2 [MOD 1000] := by
    rw [pow_add, pow_mul, mul_pow, pow_right_comm 3 b 2, pow_right_comm 7 c 2]
    exact (Nat.ModEq.refl _).mul ((by decide : 9 ^ 5 ≡ 7 ^ 2 [MOD 1000]).pow c)
  let m := b + 5*c
  have per : 9 ^ m ≡ 9 ^ (m % 50) [MOD 1000] := by
    calc 9 ^ m = 9 ^ (50 * (m / 50) + m % 50) := by rw [Nat.div_add_mod]
         _ = (9 ^ 50) ^ (m / 50) * 9 ^ (m % 50) := by rw [pow_add, pow_mul]
         _ ≡ 1 ^ (m / 50) * 9 ^ (m % 50) [MOD 1000] := ((by decide : 9^50 ≡ 1 [MOD 1000]).pow _).mul_right _
         _ = _ := by simp
  have H : 9 ^ (m % 50) ≡ 1 [MOD 1000] := per.symm.trans (hp.trans hs)
  have test : ∀ i : Fin 50, 9 ^ i.val ≡ 1 [MOD 1000] → i.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (test ⟨m % 50, Nat.mod_lt _ (by decide)⟩ H)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma terminal_box {i j : ℕ} (h : f ((3 ^ i * 7 ^ j) ^ 2) = 1) (hb : max i j ≤ 1000) :
    i = 0 ∧ j = 0 := by
  have screen : ∀ (q : Fin 201) (m : Fin 101),
      let s := 10 * m.val + (10 - q.val % 10) % 10
      let t := (3 ^ (5 * q.val) * 7 ^ s : ℕ) ^ 2
      (∀ k : Fin 9, t / 10 ^ k.val % 10 ≤ 1) → q.val = 0 ∧ s = 0 := by decide +kernel
  have hc := terminal_residue h
  obtain ⟨hi, hj⟩ := max_le_iff.mp hb
  let q := i / 5
  have hiq : 5 * q = i := by dsimp [q]; omega
  have hjs : 10 * (j / 10) + (10 - q % 10) % 10 = j := by omega
  have hs := screen ⟨q, by dsimp [q]; omega⟩ ⟨j / 10, by omega⟩
  dsimp only at hs
  rw [hjs, hiq] at hs
  have hz := hs (fun k => binary_digit h k.val)
  omega

lemma remove_base {p a b c : ℕ} (hp : p = 2 ∨ p = 5)
    (h : f ((p ^ a * 3 ^ b * 7 ^ c) ^ 2) = 1) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a =>
    let r := p ^ (a+1) * 3 ^ b * 7 ^ c
    have hd : p ∣ r := ⟨p ^ a * 3 ^ b * 7 ^ c, by dsimp [r]; rw [pow_succ']; ring⟩
    have hd₂ : p ∣ r ^ 2 := dvd_pow hd (by decide)
    have hn : ¬ 10 ∣ r := by
      rcases hp with rfl | rfl
      · have h5 : r.Coprime 5 := (((by decide : Nat.Coprime 2 5).pow_left _).mul_left
            ((by decide : Nat.Coprime 3 5).pow_left _)).mul_left ((by decide : Nat.Coprime 7 5).pow_left _)
        intro dvd
        have := h5.symm.eq_one_of_dvd (dvd_trans (by decide : 5 ∣ 10) dvd)
        omega
      · have odd : Odd r := (((by decide : Odd (5:ℕ)).pow).mul ((by decide : Odd (3:ℕ)).pow)).mul ((by decide : Odd (7:ℕ)).pow)
        obtain ⟨t, ht⟩ := odd
        omega
    have hs : r ^ 2 % 1000 = 1 := binary_square_suffix hn h
    rcases hp with rfl | rfl <;> omega

lemma terminal_shape (y : ℕ) (h : f (f y) = 1) : ∃ z i j : ℕ,
    f y = (10 ^ z * (3 ^ i * 7 ^ j)) ^ 2 ∧ 50 ∣ i + 5*j ∧ f ((3 ^ i * 7 ^ j) ^ 2) = 1 := by
  obtain ⟨z, a, b, c, hy | hy⟩ := normalized_first y
  · rw [hy, square_shift] at h
    have ha := remove_base (Or.inl rfl) h
    subst a; simp only [pow_zero, one_mul] at h hy
    exact ⟨z, b, c, hy, terminal_residue h, h⟩
  · rw [hy, square_shift] at h
    have := remove_base (Or.inr rfl) h
    omega

lemma product_le_nines {n k : ℕ} (h : n < 10 ^ k) :
    ((Nat.digits 10 n).filter (· ≠ 0)).prod ≤ 9 ^ k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n; decide
  | succ k ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · change 1 ≤ 9 ^ (k + 1)
      exact pow_pos (by decide : 0 < (9 : ℕ)) _
    have tail := ih (n := n / 10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using h))
    rw [Nat.digits_def' (by decide) hn, pow_succ']
    by_cases hz : n % 10 = 0
    · simpa [List.filter_cons, hz] using tail.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 9))
    · exact (by simpa [List.filter_cons, hz] using Nat.mul_le_mul (show n % 10 ≤ 9 by omega) tail)

lemma terminal_lower {L i j : ℕ} (large : L ≤ max i j) : (3 : ℕ) ^ L ≤ 3 ^ i * 7 ^ j := by
  rcases le_max_iff.mp large with hi | hj
  · exact (Nat.pow_le_pow_right (by decide : 0 < 3) hi).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 7) j))
  · exact (Nat.pow_le_pow_left (by decide : 3 ≤ 7) L).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 7) hj).trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 3) i)))

set_option maxRecDepth 8192 in
/-- A nontrivial terminal root would be at least three to the power 1001, but
for a starting root at most ten to the power 130 it is at most nine to the power 500. -/
lemma terminal_growth {r z i j : ℕ} (large : 1000 < max i j)
    (hy : f^[2] (r ^ 2) = (10 ^ z * (3 ^ i * 7 ^ j)) ^ 2) : 10 ^ 130 < r := by
  by_contra! hr
  have h₁ := product_le_nines ((Nat.pow_le_pow_left hr 2).trans_lt
    (by decide +kernel : ((10 : ℕ) ^ 130) ^ 2 < 10 ^ 261))
  have h₂ := (Nat.pow_le_pow_left h₁ 2).trans_lt
    (by decide +kernel : ((9 : ℕ) ^ 261) ^ 2 < 10 ^ 500)
  change f (r ^ 2) < 10 ^ 500 at h₂
  have heq : ((Nat.digits 10 (f (r ^ 2))).filter (· ≠ 0)).prod = 10 ^ z * (3 ^ i * 7 ^ j) :=
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hy
  have upper := product_le_nines h₂
  rw [heq] at upper
  have lower := terminal_lower (L := 1001) large
  have hle := (lower.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 10) z))).trans upper
  exact absurd hle (by decide +kernel : ¬ (3 : ℕ) ^ 1001 ≤ 9 ^ 500)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- This longer window excludes first hits at step four; unlike bounded_membership,
it does not need to classify what happens along the entire orbit. -/
lemma quick_hits {p a b c r : ℕ} (hp : p = 2 ∨ p = 5) (hr : r = p ^ a * 3 ^ b * 7 ^ c)
    (hb : r ≤ 10 ^ 12) (h : f^[3] (r ^ 2) = 1) : r = 1 ∨ r = 5 ∨ r = 105 := by
  by_cases small : r ≤ 1000000
  · exact bounded_classification hp hr small ⟨3, h⟩
  have tab : ∀ (v : Bool) (i : Fin 40) (j : Fin 26) (k : Fin 15),
      let s : ℕ := (if v then 2 else 5) ^ i.val * 3 ^ j.val * 7 ^ k.val
      10 ^ 12 < s ∨ (f^[3] (s ^ 2) = 1 → s = 1 ∨ s = 5 ∨ s = 105) := by decide +kernel
  obtain ⟨hi, hj, hk⟩ := exponent_bounds (by omega : 2 ≤ p) hr hb
    (by decide : 10 ^ 12 < 2 ^ 40) (by decide : 10 ^ 12 < 3 ^ 26) (by decide : 10 ^ 12 < 7 ^ 15)
  have H : 10 ^ 12 < r ∨ (f^[3] (r ^ 2) = 1 → r = 1 ∨ r = 5 ∨ r = 105) := by
    rcases hp with rfl | rfl <;> subst r
    · exact tab true ⟨a, hi⟩ ⟨b, hj⟩ ⟨c, hk⟩
    · exact tab false ⟨a, hi⟩ ⟨b, hj⟩ ⟨c, hk⟩
  exact (H.resolve_left (not_lt_of_ge hb)) h

lemma power_parent (hnear : H1) (hfar : H2) {p a b c r z : ℕ} (hp : p ∈ ([2, 5] : List ℕ))
    (hr : r = p ^ a * 3 ^ b * 7 ^ c) (hb : 10 ^ 12 < r) (hz : 0 < z) :
    f^[2] (r ^ 2) ≠ (10 ^ z) ^ 2 := by
  intro last
  have reduce {t A B C q w : ℕ} (ht : t = 2 ∨ t = 5) (hq : q = t ^ A * 3 ^ B * 7 ^ C)
      (step : f (r ^ 2) = (10 ^ w * q) ^ 2) : False := by
    have hh : f (q ^ 2) = (10 ^ z) ^ 2 := by
      change f (f (r ^ 2)) = _ at last
      rwa [step, square_shift] at last
    by_cases cap : q ≤ 10 ^ 12
    · have end1 : f ((10 ^ z) ^ 2) = 1 := by simpa using (square_shift z 1).trans one_fixed
      have qhit : f^[3] (q ^ 2) = 1 := by
        change f (f (f (q ^ 2))) = 1
        rw [hh, end1, one_fixed]
      rcases quick_hits ht hq cap qhit with h | h
      · rw [h] at hh
        have impossible : 1 = (10 ^ z : ℕ) ^ 2 := one_fixed.symm.trans hh
        exact (ne_of_lt (Nat.one_lt_pow (by decide : 2 ≠ 0) (Nat.one_lt_pow hz.ne' (by decide : 1 < 10)))) impossible
      · exact hnear p a b c hp (hr ▸ hb) w q (by simpa using h) (hr ▸ step)
    · subst q; subst r
      exact hfar p a b c hp hb t A B C w (by simpa using ht) (by omega) step z hz hh
  obtain ⟨w, A, B, C, hs | hs⟩ := normalized_first (r ^ 2)
  · exact reduce (Or.inl rfl) rfl hs
  · exact reduce (Or.inr rfl) rfl hs

lemma root_step (he : H1) (hf : H2) (ho : H3) {p a b c r : ℕ} (hp : p = 2 ∨ p = 5)
    (hr : r = p ^ a * 3 ^ b * 7 ^ c) (h : f^[3] (r ^ 2) = 1) : f^[2] (r ^ 2) = 1 := by
  by_cases hb : r ≤ 10 ^ 12
  · exact exceptional_roots (quick_hits hp hr hb h)
  obtain ⟨z, i, j, hy, congruence, last⟩ := terminal_shape (f (r ^ 2)) h
  have hp' : p ∈ ([2, 5] : List ℕ) := by simpa using hp
  subst r
  by_cases hu : 3 ^ i * 7 ^ j = (1 : ℕ)
  · rw [hu, mul_one] at hy
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · exact hy
    · exact False.elim (power_parent he hf hp' rfl (by omega) hz hy)
  · have large : 1000 < max i j := by
      by_contra! hb'
      obtain ⟨rfl, rfl⟩ := terminal_box last hb'
      exact hu rfl
    exact False.elim (ho p a b c hp' (terminal_growth large hy) z i j large congruence hy last)

lemma four_to_three (he : H1) (hf : H2) (ho : H3) (x : ℕ) (h : f^[4] x = 1) : f^[3] x = 1 := by
  obtain ⟨z, a, b, c, hx | hx⟩ := normalized_first x
  all_goals
    change f (f (f (f x))) = 1 at h
    change f (f (f x)) = 1
    rw [hx, square_shift] at h ⊢
  · exact root_step he hf ho (Or.inl rfl) rfl h
  · exact root_step he hf ho (Or.inr rfl) rfl h

lemma shorten (he : H1) (hf : H2) (ho : H3) {x t : ℕ} (ht : f^[t] x = 1) : f^[3] x = 1 := by
  induction t generalizing x with
  | zero =>
    change x = 1 at ht
    subst x
    exact Function.iterate_fixed one_fixed 3
  | succ t ih =>
    apply four_to_three he hf ho
    exact ih (x := f x) ht

theorem main : H1 → H2 → H3 → OMA.R_oeis_a351327_R1.H2 := by
  intro he hf ho x _ hx
  obtain ⟨t, ht⟩ := hx.2
  exact shorten he hf ho ht

end OMA.R_oeis_a351327_R1_H2_R1
