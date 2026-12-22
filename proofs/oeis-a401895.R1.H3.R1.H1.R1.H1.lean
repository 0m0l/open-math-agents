import OMAReductions.R_oeis_a401895_R1_H3_R1_H1_R1

-- Step oeis-a401895.R1.H3.R1.H1.R1.H1
-- Credit: @1E1E1EE

/- The prefix consists of two sets of base-million positions. The first
   missing diagonal has no representation. On the next diagonal, the
   off-diagonal cross sums inject into an interval of length twice the
   prefix length. This controls the entire remaining geometric tail. -/


open Finset
namespace DecimalGap

def row (r : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ × ℕ => p.1+p.2=k), a p.1*b p.2

def high (r : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range r, a i * (1000000:ℤ)^(r-1-i)

def low (r : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range r, a i * (1000000:ℤ)^i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a2368321145ba6cfa0c48e5c06a8dc2a874624c1/reductions/oeis-a401895.R1.H3.R1.H1.R1.lean#L646-L700 (via LTS Wiki)
-- Adapted from the high/low prefix identities in classify_from_steps_port.
lemma high_step (r : ℕ) (a : ℕ → ℤ) :
    high (r+1) a = 1000000 * high r a + a r := by
  unfold high
  rw [sum_range_succ,mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show r-i=(r-1-i)+1 by omega,pow_succ]
  ring

lemma low_step (r : ℕ) (a : ℕ → ℤ) :
    low (r+1) a = low r a + 1000000^r * a r := by
  simp [low,sum_range_succ,mul_comm]

lemma high_scale (r : ℕ) (x a : ℕ → ℤ) (c : ℤ) (h : ∀ i < r, x i=c*a i) :
    high r x = c * high r a := by
  unfold high
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi),mul_assoc]

lemma low_scale (r : ℕ) (x a : ℕ → ℤ) (c : ℤ) (h : ∀ i < r, x i=c*a i) :
    low r x = c * low r a := by
  unfold low
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi),mul_assoc]

lemma high_lower (r : ℕ) (a : ℕ → ℤ) (hr : 0 < r) (ha : a 0=1)
    (hn : ∀ i < r, 0 ≤ a i) : (1000000:ℤ)^r ≤ 1000000 * high r a := by
  have t := single_le_sum (s:=range r) (f:=fun i => a i*(1000000:ℤ)^(r-1-i))
    (fun i hi => mul_nonneg (hn i (mem_range.mp hi)) (by positivity)) (mem_range.mpr hr)
  change a 0*(1000000:ℤ)^(r-1-0) ≤ high r a at t
  simp only [ha,one_mul,Nat.sub_zero] at t
  calc (1000000:ℤ)^r = 1000000 * (1000000:ℤ)^(r-1) := by
          conv_lhs => rw [show r = (r-1)+1 by omega, pow_succ']
       _ ≤ _ := mul_le_mul_of_nonneg_left t (by norm_num)

/-- A string of unit digits is bounded by the geometric sum. -/
lemma high_cap (r : ℕ) (a : ℕ → ℤ) (ha : ∀ i < r, a i = 0 ∨ a i = 1) :
    999999 * high r a ≤ (1000000:ℤ)^r - 1 := by
  induction r with
  | zero => simp [high]
  | succ r ih =>
    have t := ih (fun i hi => ha i (by omega))
    have u := ha r (by omega)
    rw [high_step, pow_succ]
    omega

lemma row_cap (r : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ i < r, a i = 0 ∨ a i = 1) (hb : ∀ i < r, b i = 0 ∨ b i = 1)
    (k : ℕ) : row r a b k ≤ (r:ℤ) := by
  let s := (range r ×ˢ range r).filter fun p : ℕ × ℕ => p.1+p.2=k
  have sz : s.card ≤ (range r).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq e
      have u := (mem_filter.mp hp).2
      have v := (mem_filter.mp hq).2
      exact Prod.ext e (by omega)
  rw [card_range] at sz
  calc
    row r a b k ≤ ∑ _p ∈ s, (1:ℤ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
      rcases ha _ (mem_range.mp h₁) with e|e <;>
        rcases hb _ (mem_range.mp h₂) with f|f <;> simp [e,f]
    _ = s.card := by simp
    _ ≤ (r:ℤ) := by exact_mod_cast sz

/-- Expand the product along the diagonals, shifting the exponents by two. -/
lemma convolution (r : ℕ) (a b : ℕ → ℤ) :
    2*999999 * (∑ k ∈ range (2*r+1), row r a b k * (1000000:ℤ)^(2*r-k)) =
      1000000 * 3 * (777000 * high r a) * (858000 * high r b) := by
  have hf := sum_fiberwise_of_maps_to
    (s := range r ×ˢ range r) (t := range (2*r+1))
    (g := fun p : ℕ × ℕ => p.1+p.2)
    (by intro p hp; simp only [mem_product,mem_range] at hp ⊢; omega)
    (fun p : ℕ × ℕ => a p.1*b p.2*(1000000:ℤ)^(2*r-(p.1+p.2)))
  have z : (∑ k ∈ range (2*r+1), row r a b k * (1000000:ℤ)^(2*r-k)) =
      1000000^2 * (high r a * high r b) := by
    calc
      _ = ∑ k ∈ range (2*r+1), ∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ × ℕ => p.1+p.2=k),
          a p.1*b p.2*(1000000:ℤ)^(2*r-(p.1+p.2)) := by
        apply sum_congr rfl
        intro k _
        unfold row
        rw [sum_mul]
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      _ = _ := by
        rw [hf, sum_product]
        unfold high
        rw [sum_mul, mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [mul_sum, mul_sum]
        apply sum_congr rfl
        intro j hj
        have ix := mem_range.mp hi
        have jx := mem_range.mp hj
        rw [show 2*r-(i+j) = 2+(r-1-i)+(r-1-j) by omega, pow_add, pow_add]
        ring
  rw [z]
  ring

/-- An upper bound on the completed next prefixes contradicts the
    interval test, even when the unprocessed decimal tails are maximal. -/
lemma too_small (T U V x y : ℤ) (ht : 1000000 ≤ T)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (cap : 2574*x + 2331*y ≤ 1998200000)
    (hu : 999999*U ≤ 777000*(T-1))
    (hv : 999999*V ≤ 858000*(T-1))
    (h : 1000000 * 3 * U * V ≤ 2*1000000*T*(T-1)+1662*T)
    (front : 2*(1000000*T)^2 ≤ 3*(1000000*U+x)*(1000000*V+y)) : False := by
  have h1 : 1000000*U ≤ 777001*T := by omega
  have h2 : 1000000*V ≤ 858001*T := by omega
  have hx' : x ≤ 1000000 := by omega
  have hy' : y ≤ 1000000 := by omega
  have t0 : 0 ≤ T := by omega
  have prod : x*y ≤ 1000000*1000000 := mul_le_mul hx' hy' hy (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h1 hy, mul_le_mul_of_nonneg_right h2 hx,
    mul_le_mul_of_nonneg_right cap t0, mul_le_mul_of_nonneg_right hx' t0,
    mul_le_mul_of_nonneg_right hy' t0, h, front, prod, ht]


/-- Count ordered pairs of distinct representations using their cross sums. -/
lemma cross_bound (r : ℕ) (a b : ℕ → ℤ) (hr : r ≤ 340010)
    (ha : ∀ i < r, a i = 0 ∨ a i = 1)
    (hb : ∀ i < r, b i = 0 ∨ b i = 1)
    (h : ∀ k ≤ r, (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ × ℕ =>
      p.1 + p.2 = k), a p.1 * b p.2) ≤ 1) :
    (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ × ℕ =>
      p.1 + p.2 = r + 1), a p.1 * b p.2) ≤ 830 := by
  let S (k : ℕ) := ((range r ×ˢ range r).filter fun p : ℕ × ℕ =>
    p.1 + p.2 = k).filter fun p => a p.1 = 1 ∧ b p.2 = 1
  have count (k : ℕ) : (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ × ℕ =>
      p.1 + p.2 = k), a p.1 * b p.2) = ((S k).card : ℤ) := by
    unfold S
    rw [natCast_card_filter]
    refine sum_congr rfl ?_
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_filter.mp hp).1
    rcases ha _ (mem_range.mp h₁) with h₃ | h₃ <;>
      rcases hb _ (mem_range.mp h₂) with h₄ | h₄ <;> simp [h₃, h₄]
  have memS (p : ℕ × ℕ) (k : ℕ) : p ∈ S k ↔
      p.1 < r ∧ p.2 < r ∧ p.1 + p.2 = k ∧ a p.1 = 1 ∧ b p.2 = 1 := by
    simp [S, and_assoc]
  have uniq (p q u v : ℕ × ℕ) (hp : p ∈ S (r + 1)) (hq : q ∈ S (r + 1))
      (hu : u ∈ S (r + 1)) (hv : v ∈ S (r + 1))
      (hl : p.1 + q.2 ≤ r) (he : p.1 + q.2 = u.1 + v.2) : p = u ∧ q = v := by
    rw [memS] at hp hq hu hv
    have hk := h _ hl
    rw [count] at hk
    have hc : (S (p.1 + q.2)).card ≤ 1 := by exact_mod_cast hk
    have heq := (card_le_one.mp hc) (p.1, q.2)
      ((memS _ _).mpr ⟨hp.1, hq.2.1, rfl, hp.2.2.2.1, hq.2.2.2.2⟩) (u.1, v.2)
      ((memS _ _).mpr ⟨hu.1, hv.2.1, he.symm, hu.2.2.2.1, hv.2.2.2.2⟩)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
    exact ⟨Prod.ext h₁ (by omega), Prod.ext (by omega) h₂⟩
  -- Reversing the two points replaces a cross sum by its complement to 2 * (r + 1).
  have hbound : (S (r + 1)).offDiag.card ≤ (range (2 * r)).card := by
    refine card_le_card_of_injOn (fun x => x.1.1 + x.2.2) ?_ ?_
    · intro x hx
      obtain ⟨hp, hq, _⟩ := mem_offDiag.mp hx
      have h₁ := ((memS _ _).mp hp).1
      have h₂ := ((memS _ _).mp hq).2.1
      exact mem_range.mpr (show x.1.1 + x.2.2 < 2 * r by omega)
    · intro x hx y hy hxy
      obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hx
      obtain ⟨hu, hv, _⟩ := mem_offDiag.mp hy
      change x.1.1 + x.2.2 = y.1.1 + y.2.2 at hxy
      by_cases hl : x.1.1 + x.2.2 ≤ r
      · obtain ⟨h₁, h₂⟩ := uniq _ _ _ _ hp hq hu hv hl hxy
        exact Prod.ext h₁ h₂
      · have h₁ := ((memS _ _).mp hp).2.2.1
        have h₂ := ((memS _ _).mp hq).2.2.1
        have h₃ := ((memS _ _).mp hu).2.2.1
        have h₄ := ((memS _ _).mp hv).2.2.1
        have hl' : x.2.1 + x.1.2 ≤ r := by
          by_contra! hlarge
          exact hne (Prod.ext (by omega) (by omega))
        obtain ⟨h₅, h₆⟩ := uniq _ _ _ _ hq hp hv hu hl' (by omega)
        exact Prod.ext h₆ h₅
  rw [offDiag_card, card_range] at hbound
  rw [count]
  have hcard : (S (r + 1)).card ≤ 830 := by
    by_contra! hbad
    have hlarge := Nat.mul_le_mul_left (S (r + 1)).card (show 831 ≤ (S (r + 1)).card from hbad)
    omega
  exact_mod_cast hcard

/-- Sum the capped diagonals by telescoping in base one million. -/
lemma tail_cap (r : ℕ) (hr : 0 < r) (c : ℕ → ℤ) (hc : ∀ i < r, c i = 1)
    (hz : c r = 0) (hn : c (r+1) ≤ 830) (hb : ∀ i, c i ≤ 340010) :
    2*999999 * (∑ k ∈ range (2*r+1), c k * (1000000:ℤ)^(2*r-k)) ≤
      2*1000000 * ((1000000:ℤ)^r) * ((1000000:ℤ)^r-1) +
        1662 * ((1000000:ℤ)^r) := by
  let f : ℕ → ℤ := fun k =>
    if k ≤ r then 2 * (1000000:ℤ)^(2*r+1-k) - 1998338 * (1000000:ℤ)^r
    else if k = r+1 then 1662 * (1000000:ℤ)^r
    else 680020 * (1000000:ℤ)^(2*r+1-k)
  have step (k : ℕ) (hk : k ∈ range (2*r+1)) :
      2*999999 * (c k * (1000000:ℤ)^(2*r-k)) ≤ f k - f (k+1) := by
    have hk' := mem_range.mp hk
    unfold f
    by_cases h : k < r
    · rw [if_pos (show k ≤ r by omega), if_pos (show k+1 ≤ r by omega), hc k h,
        show 2*r+1-(k+1) = 2*r-k by omega, show 2*r+1-k = 2*r-k+1 by omega, pow_succ]
      exact le_of_eq (by ring)
    by_cases e : k = r
    · subst k
      rw [if_pos (le_refl r), if_neg (show ¬ r+1 ≤ r by omega), if_pos rfl, hz,
        show 2*r+1-r = r+1 by omega, pow_succ]
      exact le_of_eq (by ring)
    rw [if_neg (show ¬ k ≤ r by omega), if_neg (show ¬ k+1 ≤ r by omega),
      if_neg (show k+1 ≠ r+1 by omega), show 2*r+1-(k+1) = 2*r-k by omega]
    by_cases t : k = r+1
    · rw [if_pos t]
      have hp : (1000000:ℤ)^r = (1000000:ℤ)^(2*r-k) * 1000000 := by
        rw [← pow_succ, show 2*r-k+1 = r by omega]
      rw [hp]
      calc
        _ ≤ 2 * 999999 * (830 * (1000000:ℤ)^(2*r-k)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (t.symm ▸ hn : c k ≤ 830) (by positivity)) (by norm_num)
        _ ≤ _ := by
          linarith only [show (0:ℤ) ≤ (1000000:ℤ)^(2*r-k) by positivity]
    rw [if_neg t, show 2*r+1-k = 2*r-k+1 by omega, pow_succ]
    calc
      _ ≤ 2 * 999999 * (340010 * (1000000:ℤ)^(2*r-k)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hb k) (by positivity)) (by norm_num)
      _ = _ := by ring
  have hend : 0 ≤ f (2*r+1) := by
    unfold f
    rw [if_neg (show ¬ 2*r+1 ≤ r by omega), if_neg (show 2*r+1 ≠ r+1 by omega)]
    positivity
  rw [Finset.mul_sum]
  refine (sum_le_sum step).trans ?_
  rw [sum_range_sub']
  refine (sub_le_self _ hend).trans ?_
  unfold f
  rw [if_pos (Nat.zero_le r), Nat.sub_zero, pow_succ, show 2*r = r+r by omega, pow_add]
  exact le_of_eq (by ring)

lemma digit_cap_prefix (xs : List ℕ) (k : ℕ) (hx : xs.length = 6)
    (dx : ∀ d ∈ xs, d < 10) :
    10 ^ (6 - k) * Nat.ofDigits 10 (xs.take k).reverse ≤ (Nat.ofDigits 10 xs.reverse : ℕ) ∧
    (Nat.ofDigits 10 xs.reverse : ℕ) < 10 ^ (6 - k) * (Nat.ofDigits 10 (xs.take k).reverse + 1) := by
  have hr : (Nat.ofDigits 10 xs.reverse : ℕ) = Nat.ofDigits 10 (xs.drop k).reverse +
      10 ^ (6 - k) * Nat.ofDigits 10 (xs.take k).reverse := by
    conv =>
      lhs
      rw [← List.take_append_drop k xs, List.reverse_append, Nat.ofDigits_append,
        List.length_reverse, List.length_drop, hx]
  have hd := Nat.ofDigits_lt_base_pow_length (b := 10) (l := (xs.drop k).reverse)
    (by decide) (fun d h => dx d (List.mem_of_mem_drop (List.mem_reverse.mp h)))
  rw [List.length_reverse, List.length_drop, hx] at hd
  rw [hr, Nat.mul_add, Nat.mul_one]
  omega

lemma digit_cap_fourth (xs : List ℕ) (hx : xs.length = 6)
    (dx : ∀ d ∈ xs, d < 10) (r s t : ℕ) (hs : s < 10) (ht : t < 10)
    (hp : (Nat.ofDigits 10 (xs.take 3).reverse : ℕ) = t + 10 * (s + 10 * r)) :
    ∃ d u : ℕ, d < 10 ∧ (Nat.ofDigits 10 xs : ℕ) =
      r + 10 * s + 100 * t + 1000 * d + 10000 * u ∧
      (Nat.ofDigits 10 xs.reverse : ℕ) < 100 * (d + 10 * (t + 10 * (s + 10 * r)) + 1) := by
  have h4 := (digit_cap_prefix xs 4 hx dx).2
  obtain ⟨a, xs, rfl, hx5⟩ := (List.length_eq_succ_iff (n := 5)).mp hx
  obtain ⟨b, xs, rfl, hx4⟩ := (List.length_eq_succ_iff (n := 4)).mp hx5
  obtain ⟨c, xs, rfl, hx3⟩ := (List.length_eq_succ_iff (n := 3)).mp hx4
  obtain ⟨d, xs, rfl, _⟩ := (List.length_eq_succ_iff (n := 2)).mp hx3
  have hb : b < 10 := dx b (by simp)
  have hc : c < 10 := dx c (by simp)
  have hd : d < 10 := dx d (by simp)
  change c + 10 * (b + 10 * a) = t + 10 * (s + 10 * r) at hp
  have ec : c = t := by omega
  have eb : b = s := by omega
  have ea : a = r := by omega
  subst a b c
  refine ⟨d, Nat.ofDigits 10 xs, hd, ?_, h4⟩
  change r + 10 * (s + 10 * (t + 10 * (d + 10 * (Nat.ofDigits 10 xs : ℕ)))) = _
  ring

lemma digit_cap_mod (d e : ℕ) (hd : d < 10) (he : e < 10)
    (h : (10 : ℤ) ∣ 4 * (d : ℤ) + e + 8) : 2574 * d + 2331 * e ≤ 38315 := by
  by_cases h1 : d ≤ 6
  · omega
  by_cases h2 : e ≤ 6
  · omega
  have h42 : 4 * d + e = 42 := by omega
  omega

set_option maxHeartbeats 1000000 in
lemma digit_cap (xs ys : List ℕ) (k : ℕ) (hx : xs.length = 6) (hy : ys.length = 6)
    (dx : ∀ d ∈ xs, d < 10) (dy : ∀ d ∈ ys, d < 10)
    (seed : (k, Nat.ofDigits 10 (xs.take k).reverse, Nat.ofDigits 10 (ys.take k).reverse) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ × ℕ × ℕ)))
    (H : ℤ)
    (hc : (1000000 : ℤ) ∣ 2574 * ((Nat.ofDigits 10 xs : ℕ) : ℤ) +
      2331 * ((Nat.ofDigits 10 ys : ℕ) : ℤ) + 2 * (1 - H))
    (hh : 2574 * ((Nat.ofDigits 10 xs.reverse : ℕ) : ℤ) +
      2331 * ((Nat.ofDigits 10 ys.reverse : ℕ) : ℤ) ≤
      (if H = 0 then 2000000000 else 2000)) :
    H = 0 ∧ 2574 * (((Nat.ofDigits 10 xs.reverse : ℕ) : ℤ) + 1) +
      2331 * (((Nat.ofDigits 10 ys.reverse : ℕ) : ℤ) + 1) ≤ 1998200000 := by
  have px := digit_cap_prefix xs k hx dx
  have py := digit_cap_prefix ys k hy dy
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seed
  rcases seed with ⟨rfl, sx, sy⟩ | ⟨rfl, sx, sy⟩ | ⟨rfl, sx, sy⟩ |
    ⟨rfl, sx, sy⟩ | ⟨rfl, sx, sy⟩ | ⟨rfl, sx, sy⟩
  all_goals
    rw [sx] at px
    rw [sy] at py
    norm_num at px py
    have hH : H = 0 := by
      by_contra hn
      rw [if_neg hn] at hh
      clear hc
      omega
    refine ⟨hH, ?_⟩
  · clear hc hh
    omega
  · clear hc hh
    omega
  · clear hc hh
    omega
  · clear hc hh
    omega
  · clear hc hh
    omega
  obtain ⟨d, u, hd, hdx, ux⟩ := digit_cap_fourth xs hx dx 7 7 1 (by decide) (by decide) sx
  obtain ⟨e, v, he, hdy, uy⟩ := digit_cap_fourth ys hy dy 0 0 4 (by decide) (by decide) sy
  have hm : (10 : ℤ) ∣ 4 * (d : ℤ) + e + 8 := by
    obtain ⟨w, hw⟩ := hc
    rw [hdx, hdy, hH] at hw
    push_cast at hw
    refine ⟨100 * w - 138 - 257 * (d : ℤ) - 233 * (e : ℤ) -
      2574 * (u : ℤ) - 2331 * (v : ℤ), ?_⟩
    omega
  have hb := digit_cap_mod d e hd he hm
  clear hc hh px py hdx hdy hm
  omega

open OMA.R_oeis_a401895_R1_H3_R1_H1_R1

/-- Recover uniqueness on every diagonal preceding the departure.
    In a pure block the low congruence says that the old multiplicity
    plus the two new indicators is exactly one. -/
lemma ones_before (r : ℕ) (a b X Y RX RY : ℕ → ℤ)
    (hr : 0 < r)
    (ha : ∀ i < r, a i = 0 ∨ a i = 1) (hb : ∀ i < r, b i = 0 ∨ b i = 1)
    (ca : ∀ i < r, X i = 777000 * a i ∧ RX i = 777 * a i)
    (cb : ∀ i < r, Y i = 858000 * b i ∧ RY i = 858 * b i)
    (posX : ∀ i, 0 ≤ X i) (posY : ∀ i, 0 ≤ Y i)
    (test : ∀ j ≤ r+1, 3 * high j X * high j Y < 2*((1000000:ℤ)^j)^2 ∧
      (1000000:ℤ)^j ∣ 3 * low j RX * low j RY + 2) :
    (∀ k < r, row r a b k = 1) ∧
    (1000000:ℤ) ∣ 2574*RX r + 2331*RY r + 2*(1-row r a b r) ∧
    2574*X r + 2331*Y r ≤ (if row r a b r = 0 then 2000000000 else 2000) := by
  have first := (test 1 (by omega)).2
  simp only [low, sum_range_one, pow_zero, mul_one, pow_one, (ca 0 hr).2, (cb 0 hr).2] at first
  have a0 : a 0 = 1 := (ha 0 hr).resolve_left (by
    intro e
    rw [e] at first
    norm_num at first)
  have b0 : b 0 = 1 := (hb 0 hr).resolve_left (by
    intro e
    rw [e] at first
    norm_num at first)
  have advance (j : ℕ) (hj : 0 < j) (le : j ≤ r) (prev : ∀ k < j, row j a b k = 1) :
      (row j a b j = 0 ∨ row j a b j = 1) ∧
      (1000000:ℤ) ∣ 2574*RX j + 2331*RY j + 2*(1-row j a b j) ∧
      2574*X j + 2331*Y j ≤ (if row j a b j = 0 then 2000000000 else 2000) ∧
      (row j a b j + a j + b j = 1 → ∀ k < j+1, row (j+1) a b k = 1) := by
    have na : ∀ i < j, 0 ≤ a i := by
      intro i hi
      have := ha i (by omega)
      omega
    have nb : ∀ i < j, 0 ≤ b i := by
      intro i hi
      have := hb i (by omega)
      omega
    have ua := high_scale j X a 777000 (fun i h => (ca i (by omega)).1)
    have vb := high_scale j Y b 858000 (fun i h => (cb i (by omega)).1)
    have la := low_scale j RX a 777 (fun i h => (ca i (by omega)).2)
    have lb := low_scale j RY b 858 (fun i h => (cb i (by omega)).2)
    obtain ⟨front, back⟩ := test (j+1) (by omega)
    rw [high_step, high_step, pow_succ' (1000000:ℤ) j] at front
    rw [low_step, low_step, la, lb] at back
    exact arithmetic_port j a b (RX j) (RY j) (X j) (Y j) (high j X) (high j Y)
      hj a0 b0 na nb prev back ua vb (posX j) (posY j)
      (by rw [ua]; linarith only [high_lower j a hj a0 na])
      (by rw [vb]; linarith only [high_lower j b hj b0 nb]) front
  have all (j : ℕ) (hj : j ≤ r) : ∀ k < j, row j a b k = 1 := by
    induction j with
    | zero => intro k hk; omega
    | succ j ih =>
      by_cases h0 : j = 0
      · subst j
        intro k hk
        have : k = 0 := by omega
        subst k
        have e : ((range 1 ×ˢ range 1).filter (fun p : ℕ×ℕ => p.1+p.2=0)) = {(0,0)} := by decide
        unfold row
        rw [e,sum_singleton]
        simp [a0,b0]
      obtain ⟨h01, hd, _, step⟩ := advance j (by omega) (by omega) (ih (by omega))
      apply step
      have ja := ha j hj
      have jb := hb j hj
      rw [(ca j hj).2, (cb j hj).2] at hd
      omega
  obtain ⟨_, hd, cap, _⟩ := advance r hr le_rfl (all r le_rfl)
  exact ⟨all r le_rfl, hd, cap⟩

def chunk (s : List ℕ) (i : ℕ) : List ℕ := (s.drop (6*i)).take 6

def big (s : List ℕ) (i : ℕ) : ℤ :=
  ((Nat.ofDigits 10 (chunk s i).reverse : ℕ) : ℤ)

def little (s : List ℕ) (i : ℕ) : ℤ :=
  ((Nat.ofDigits 10 (chunk s i) : ℕ) : ℤ)

def bit (s : List ℕ) (i : ℕ) : ℤ :=
  if big s i = 0 then 0 else 1

lemma bit01 (s : List ℕ) (i : ℕ) : bit s i = 0 ∨ bit s i = 1 := by
  unfold bit
  split <;> simp

lemma chunk_size (s : List ℕ) (i : ℕ) (h : 6*(i+1) ≤ s.length) :
    (chunk s i).length = 6 := by
  simp only [chunk,List.length_take,List.length_drop]
  omega

lemma chunk_small (s : List ℕ) (small : ∀ d ∈ s, d < 10) (i : ℕ) :
    ∀ d ∈ chunk s i, d < 10 :=
  fun d hd => small d (List.mem_of_mem_drop (List.mem_of_mem_take hd))

lemma decode (s : List ℕ) (small : ∀ d ∈ s, d < 10) (i : ℕ) (h : 6*(i+1) ≤ s.length) :
    ((Nat.ofDigits 10 (chunk s i).reverse : ℕ) = 0 →
        big s i = 0 ∧ little s i = 0) ∧
    ((Nat.ofDigits 10 (chunk s i).reverse : ℕ) = 777000 →
        big s i = 777000 ∧ little s i = 777) ∧
    ((Nat.ofDigits 10 (chunk s i).reverse : ℕ) = 858000 →
        big s i = 858000 ∧ little s i = 858) := by
  obtain ⟨e,f,g⟩ := reversed_block_values (chunk s i).reverse
    (by rw [List.length_reverse,chunk_size s i h])
    (fun d hd => chunk_small s small i d (List.mem_reverse.mp hd))
  unfold big little
  have back : ∀ (t : List ℕ), (chunk s i).reverse = t → chunk s i = t.reverse :=
    fun t ht => by rw [← ht, List.reverse_reverse]
  refine ⟨fun h0 => ?_, fun h7 => ?_, fun h8 => ?_⟩
  · rw [back _ (e h0)]
    decide
  · rw [back _ (f h7)]
    decide
  · rw [back _ (g h8)]
    decide

/-- Evaluate both ends of the actual decimal word and keep both sides
    of the interval test, including its upper endpoint. -/
lemma interval (s : List ℕ) (small : ∀ d ∈ s, d < 10)
    (prod : 3 * Nat.ofDigits (10:ℕ) s.reverse * Nat.ofDigits (10:ℕ) s + 2 =
      2 * 10^(2*s.length))
    (j : ℕ) (hj : 6*j ≤ s.length) :
    (3 * high j (big s) * high j (big s.reverse) < 2*((1000000:ℤ)^j)^2 ∧
     (1000000:ℤ)^j ∣ 3 * low j (little s) * low j (little s.reverse) + 2) ∧
    2*((1000000:ℤ)^j)^2 ≤ 3*(high j (big s)+1)*(high j (big s.reverse)+1) := by
  have rev : 6*j ≤ s.reverse.length := by simpa using hj
  have one := ends s small (6*j) hj
  have two := ends s.reverse (fun d hd => small d (List.mem_reverse.mp hd)) (6*j) rev
  simp only [List.reverse_reverse,List.length_reverse] at two
  have t : 3 * Nat.ofDigits (10:ℕ) s.reverse * Nat.ofDigits (10:ℕ) s + 2 =
      2*(10^(6*j)*10^(s.length-6*j))^2 := by
    rw [← pow_add, Nat.add_sub_of_le hj, ← pow_mul, Nat.mul_comm s.length 2]
    exact prod
  have p := prefix_tests _ _ _ _ _ _ _ _ (by positivity : (0 : ℕ) < 10^(s.length-6*j))
    t one.2.1 one.2.2 two.2.1 two.2.2 one.1 two.1
  have hpow : (1000000:ℤ)^j = (10:ℤ)^(6*j) := by rw [pow_mul]; norm_num
  unfold high low big little chunk
  rw [high_fold s j hj, high_fold s.reverse j rev, low_fold s j hj, low_fold s.reverse j rev, hpow]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact_mod_cast p.1
  · exact_mod_cast Nat.dvd_of_mod_eq_zero p.2.2
  · exact_mod_cast p.2.1

/- A first departure of the indicated types would require too large
    a tail. The upper bound on length limits the number of cross sums. -/
set_option maxHeartbeats 1400000 in
lemma exclude (s : List ℕ) (r k : ℕ) (small : ∀ d ∈ s, d < 10)
    (hr : 0 < r) (room : 6*(r+1) ≤ s.length) (short : r ≤ 340010)
    (blocks : ∀ i < r,
      ((Nat.ofDigits 10 (chunk s i).reverse : ℕ) = 0 ∨
       (Nat.ofDigits 10 (chunk s i).reverse : ℕ) = 777000) ∧
      ((Nat.ofDigits 10 (chunk s.reverse i).reverse : ℕ) = 0 ∨
       (Nat.ofDigits 10 (chunk s.reverse i).reverse : ℕ) = 858000))
    (seed : (k, Nat.ofDigits 10 ((chunk s r).take k).reverse,
        Nat.ofDigits 10 ((chunk s.reverse r).take k).reverse) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ × ℕ × ℕ)))
    (prod : 3 * Nat.ofDigits (10:ℕ) s.reverse * Nat.ofDigits (10:ℕ) s + 2 =
      2 * 10^(2*s.length)) : False := by
  have ds : ∀ d ∈ s.reverse, d < 10 := fun d hd => small d (List.mem_reverse.mp hd)
  have room' : 6*(r+1) ≤ s.reverse.length := by simpa using room
  have ca (i : ℕ) (hi : i < r) :
      big s i = 777000 * bit s i ∧ little s i = 777 * bit s i := by
    obtain ⟨d0,d7,_⟩ := decode s small i (by omega)
    rcases (blocks i hi).1 with e|e
    · obtain ⟨p,q⟩ := d0 e
      simp [bit,p,q]
    · obtain ⟨p,q⟩ := d7 e
      simp [bit,p,q]
  have cb (i : ℕ) (hi : i < r) :
      big s.reverse i = 858000 * bit s.reverse i ∧ little s.reverse i = 858 * bit s.reverse i := by
    obtain ⟨d0,_,d8⟩ := decode s.reverse ds i (by omega)
    rcases (blocks i hi).2 with e|e
    · obtain ⟨p,q⟩ := d0 e
      simp [bit,p,q]
    · obtain ⟨p,q⟩ := d8 e
      simp [bit,p,q]
  have ha := fun i (_ : i < r) => bit01 s i
  have hb := fun i (_ : i < r) => bit01 s.reverse i
  have pos (w : List ℕ) (i : ℕ) : 0 ≤ big w i := Int.natCast_nonneg _
  obtain ⟨ones, hd, hh⟩ := ones_before r (bit s) (bit s.reverse) (big s) (big s.reverse)
    (little s) (little s.reverse) hr ha hb ca cb (pos _) (pos _)
    (fun j hj => (interval s small prod j (by omega)).1)
  obtain ⟨hz, cap⟩ := digit_cap (chunk s r) (chunk s.reverse r) k
    (chunk_size s r room) (chunk_size s.reverse r room')
    (chunk_small s small r) (chunk_small s.reverse ds r) seed
    (row r (bit s) (bit s.reverse) r) hd hh
  have unique (i : ℕ) (hi : i ≤ r) : row r (bit s) (bit s.reverse) i ≤ 1 := by
    rcases hi.eq_or_lt with e | e
    · rw [e,hz]; decide
    · exact (ones i e).le
  have next := cross_bound r (bit s) (bit s.reverse) short ha hb unique
  have all (i : ℕ) : row r (bit s) (bit s.reverse) i ≤ 340010 :=
    (row_cap r _ _ ha hb i).trans (by exact_mod_cast short)
  have total := tail_cap r hr (row r (bit s) (bit s.reverse)) ones hz next all
  rw [convolution] at total
  have front := (interval s small prod (r+1) room).2
  rw [high_step,high_step,pow_succ' (1000000:ℤ) r, high_scale r _ _ 777000
    (fun i h => (ca i h).1), high_scale r _ _ 858000 (fun i h => (cb i h).1),
    add_assoc,add_assoc (1000000 * (858000 * high r (bit s.reverse)))] at front
  have ht : (1000000:ℤ) ≤ 1000000^r :=
    le_self_pow₀ (by norm_num) (Nat.ne_of_gt hr)
  apply too_small _ _ _ (big s r + 1) (big s.reverse r + 1) ht
    (by have := pos s r; omega) (by have := pos s.reverse r; omega) cap
    _ _ total front
  · linarith only [high_cap r _ ha]
  · linarith only [high_cap r _ hb]

end DecimalGap

theorem OMA.solution : OMA.R_oeis_a401895_R1_H3_R1_H1_R1.H1 := by
  intro s r k small hr room _ _ length _ blocks seed
  exact fun prod => DecimalGap.exclude s r k small hr room (by omega) blocks seed prod

