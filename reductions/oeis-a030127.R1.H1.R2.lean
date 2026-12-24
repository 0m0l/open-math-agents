import OMAReductions.R_oeis_a030127_R1

-- Reduction oeis-a030127.R1.H1.R2 of step oeis-a030127.R1.H1
-- Credit: @X-Immortal
-- Parent reduction by ordinarybob. The weighted row idea appears in
-- sunidhiashtekar’s LTS note for the odd-order problem.

/-!
The even order Somos denominator tests admit a short linear recurrence.
All sums in the proof are finite. The parameters u and h satisfy u = 1 - h.
-/
namespace HannaEven
open Finset

private lemma reverseSum (h : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ Icc 1 h, f j) = ∑ i ∈ range h, f (h-i) := by
  refine sum_bij' (fun j _ => h - j) (fun i _ => h - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨_, _⟩ := mem_Icc.mp hj
    apply mem_range.mpr
    omega
  · intro i hi
    have := mem_range.mp hi
    apply mem_Icc.mpr
    omega
  · intro j hj
    obtain ⟨_, _⟩ := mem_Icc.mp hj
    omega
  · intro i hi
    have := mem_range.mp hi
    omega
  · intro j hj
    obtain ⟨_, _⟩ := mem_Icc.mp hj
    congr 1
    omega

private lemma slide (h s : ℕ) (b : ℕ → ℤ) :
    (∑ i ∈ range h, b (s+1+i)) + b s =
    (∑ i ∈ range h, b (s+i)) + b (s+h) := by
  have a := sum_range_succ' (fun i => b (s+i)) h
  rw [sum_range_succ] at a
  simpa only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] using a.symm

private lemma early (h : ℕ) (b : ℕ → ℤ) (hi : ∀ i < 2*h, b i = 1)
    (hr : ∀ i, 2*h ≤ i → i < 4*h → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-2*h+j)) :
    ∀ s < h, b (2*h+s) = 1 - (1-(h:ℤ))*2^s := by
  have row (s : ℕ) (hs : s < h) :
      b (2*h+s) = ∑ i ∈ range h, b (h+s+i) := by
    rw [hr _ (by omega) (by omega), reverseSum]
    apply sum_congr rfl
    intro i hI
    have := mem_range.mp hI
    rw [hi (2*h+s-2*h+(h-i)) (by omega), mul_one]
    congr 1
    omega
  intro s hs
  induction s with
  | zero =>
    rw [row 0 hs]
    have c : (∑ i ∈ range h, b (h+0+i)) = ∑ _i ∈ range h, (1:ℤ) := by
      apply sum_congr rfl
      intro i hI
      have := mem_range.mp hI
      exact hi _ (by omega)
    rw [c, sum_const, card_range, nsmul_eq_mul, pow_zero]
    ring
  | succ s ih =>
    have h0 : s < h := by omega
    have a := slide h (h+s) b
    rw [hi (h+s) (by omega), ← row s h0, show h+s+h = 2*h+s by omega,
      ih h0, show h+s+1 = h+(s+1) by omega, ← row _ hs] at a
    rw [pow_succ]
    linear_combination a

private lemma winStep (w : ℤ) (b : ℕ → ℤ) (r n : ℕ) :
    (∑ i ∈ range (n+1), w^(n+1-1-i)*b (r+i)) =
      w * (∑ i ∈ range n, w^(n-1-i)*b (r+i)) + b (r+n) := by
  rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [← mul_assoc, ← pow_succ', show n-1-i+1 = n-i by omega]

private lemma trimWindow (e g : ℕ → ℤ) (h r n : ℕ) (w : ℤ) (hr : r ≤ h)
    (he : ∀ i < h, e i = 0) (hg : ∀ j, e (h+j) = g j) :
    (∑ i ∈ range n, w^(n-1-i)*e (r+i)) =
    (∑ j ∈ range (r+n-h), w^(r+n-h-1-j)*g j) := by
  induction n with
  | zero => simp [Nat.sub_eq_zero_of_le hr]
  | succ n ih =>
    rw [winStep, ih]
    by_cases h0 : r+n < h
    · rw [he _ h0, show r+n-h = 0 by omega, show r+(n+1)-h = 0 by omega]
      simp
    · have a := winStep w g 0 (r+n-h)
      simp only [Nat.zero_add] at a
      rw [show r+(n+1)-h = r+n-h+1 by omega, a]
      congr 1
      rw [← hg, show h+(r+n-h) = r+n by omega]

private lemma geo (n : ℕ) :
    (∑ i ∈ range n, (2:ℤ)^i) = 2^n-1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

private lemma row (h t : ℕ) (ht : t < h) (u : ℤ) (b : ℕ → ℤ)
    (hi : ∀ i < 2*h, b i = 1)
    (low : ∀ i < h, b (2*h+i) = 1-u*2^i)
    (hr : ∀ i, 2*h ≤ i → i < 4*h → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-2*h+j)) :
    b (3*h+t) = (∑ i ∈ range h, b (2*h+(t+i))) -
      u * (∑ i ∈ range (t+1), (2:ℤ)^(t-i)*b (2*h+(t+i))) := by
  let f (i : ℕ) := b (2*h+(t+i)) * (1-b (2*h+t-i))
  have sub : (∑ i ∈ range (t+1), f i) = ∑ i ∈ range h, f i := by
    apply sum_subset (range_mono (show t+1 ≤ h by omega))
    intro i _ hi'
    have : t+1 ≤ i := by simpa using hi'
    dsimp [f]
    rw [hi (2*h+t-i) (by omega)]
    ring
  have small : u * (∑ i ∈ range (t+1), (2:ℤ)^(t-i)*b (2*h+(t+i))) =
      ∑ i ∈ range (t+1), f i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi'
    have := mem_range.mp hi'
    dsimp [f]
    rw [show 2*h+t-i = 2*h+(t-i) by omega, low (t-i) (by omega)]
    ring
  rw [hr _ (by omega) (by omega), reverseSum, small, sub, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi'
  have := mem_range.mp hi'
  dsimp [f]
  rw [show 3*h+t-(h-i) = 2*h+(t+i) by omega,
    show 3*h+t-2*h+(h-i) = 2*h+t-i by omega]
  ring

private lemma plainWindow (h r : ℕ) (hr : r ≤ h) (u : ℤ) (b e g : ℕ → ℤ)
    (hb : ∀ i, b (2*h+i) = 1-u*2^i-e i)
    (he : ∀ i < h, e i = 0) (hg : ∀ i, e (h+i) = g i) :
    (∑ i ∈ range h, b (2*h+(r+i))) =
    (h:ℤ) - u * (2^(h+r)-2^r) - ∑ i ∈ range r, g i := by
  have hw := trimWindow e g h r h 1 hr he hg
  simp only [one_pow, one_mul, Nat.add_sub_cancel] at hw
  have hs : (∑ i ∈ range h, b (2*h+(r+i))) =
      ∑ i ∈ range h, ((1:ℤ) - (u*2^r)*2^i - e (r+i)) := by
    apply sum_congr rfl
    intro i _
    rw [hb, pow_add, mul_assoc]
  rw [hs, sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, geo, hw, pow_add]
  ring

private lemma weightedWindow (h t : ℕ) (ht : t < h) (u : ℤ) (b e g : ℕ → ℤ)
    (hb : ∀ i, b (2*h+i) = 1-u*2^i-e i)
    (he : ∀ i < h, e i = 0) (hg : ∀ i, e (h+i) = g i) :
    (∑ i ∈ range (t+1), (2:ℤ)^(t-i)*b (2*h+(t+i))) =
    2^(t+1)-1 - (t+1:ℤ)*u*4^t -
      (∑ i ∈ range (2*t+1-h), (2:ℤ)^(2*t+1-h-1-i)*g i) := by
  have hw := trimWindow e g h t (t+1) 2 ht.le he hg
  rw [Nat.add_sub_cancel, show t+(t+1) = 2*t+1 by omega] at hw
  have a := sum_range_reflect (fun i => (2:ℤ)^i) (t+1)
  rw [Nat.add_sub_cancel, geo] at a
  have hs : (∑ i ∈ range (t+1), (2:ℤ)^(t-i)*b (2*h+(t+i))) =
      ∑ i ∈ range (t+1), ((2:ℤ)^(t-i)-u*4^t-2^(t-i)*e (t+i)) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have hp : (2:ℤ)^(t-i) * 2^(t+i) = 4^t := by
      rw [← pow_add, show t-i+(t+i) = 2*t by omega, pow_mul]
      norm_num
    rw [hb, ← hp]
    ring
  rw [hs, sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    a, hw, Nat.cast_add, Nat.cast_one]
  ring

private lemma correctedRow (h t : ℕ) (ht : t < h) (u : ℤ) (hu : u = 1-(h:ℤ))
    (b e g : ℕ → ℤ) (hi : ∀ i < 2*h, b i = 1)
    (hr : ∀ i, 2*h ≤ i → i < 4*h → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-2*h+j))
    (hb : ∀ i, b (2*h+i) = 1-u*2^i-e i)
    (he : ∀ i < h, e i = 0) (hg : ∀ i, e (h+i) = g i) :
    g t = u * (2^t - u*(t+1:ℤ)*4^t) + (∑ i ∈ range t, g i) -
      u * (∑ i ∈ range (2*t+1-h), (2:ℤ)^(2*t+1-h-1-i)*g i) := by
  have low (i : ℕ) (hI : i < h) : b (2*h+i) = 1-u*2^i := by rw [hb, he i hI, sub_zero]
  have a := row h t ht u b hi low hr
  rw [plainWindow h t ht.le u b e g hb he hg, weightedWindow h t ht u b e g hb he hg,
    show 3*h+t = 2*h+(h+t) by omega, hb, hg, pow_succ] at a
  linear_combination -a - hu

/- The coefficients of the two moving sums are 1 and 2. Taking two
   differences removes both windows. The two remaining nonlocal values
   have indices 2r and 2r+1 in reverse coordinates. -/
private lemma identities (g P W L : ℕ → ℤ)
    (hp : ∀ n, P n = ∑ i ∈ range n, g i)
    (hw : ∀ n, W n = ∑ i ∈ range n, (2:ℤ)^(n-1-i)*g i)
    (hl : ∀ n, L n = 2 * W n - P n) :
    L 0 = 0 ∧ (∀ n, W n = L n - L (n-1)) ∧ (∀ n, P n = L n - 2*L (n-1)) ∧
    (∀ t, L (t+1) - 4*L t + 4*L (t-1) = g t - P t) := by
  have sP (n : ℕ) : P (n+1) = P n + g n := by rw [hp, sum_range_succ, hp]
  have sW (n : ℕ) : W (n+1) = 2*W n + g n := by
    rw [hw, hw]
    simpa only [Nat.zero_add] using winStep 2 g 0 n
  have p0 : P 0 = 0 := by simp [hp]
  have w0 : W 0 = 0 := by simp [hw]
  have l0 : L 0 = 0 := by rw [hl, w0, p0]; ring
  have ww (n : ℕ) : W n = L n - L (n-1) := by
    cases n with
    | zero => simp [w0, l0]
    | succ n =>
      rw [Nat.succ_sub_one, hl, hl, sW, sP]
      ring
  have pp (n : ℕ) : P n = L n - 2*L (n-1) := by
    linear_combination hl n + 2 * ww n
  refine ⟨l0, ww, pp, ?_⟩
  intro t
  have a := sP t
  rw [pp (t+1), Nat.add_sub_cancel] at a
  linear_combination a + 2 * pp t

private lemma reversedLaw (h : ℕ) (u : ℤ) (g P W L M : ℕ → ℤ)
    (l0 : L 0 = 0)
    (ww : ∀ n, W n = L n - L (n-1))
    (diff : ∀ t, L (t+1) - 4*L t + 4*L (t-1) = g t - P t)
    (hm : ∀ r, M r = L (h+1-r))
    (gc : ∀ t < h, g t = u * (2^t - u*(t+1:ℤ)*4^t) + P t - u * W (2*t+1-h)) :
    (∀ r > h, M r = 0) ∧
    (∀ r, 1 ≤ r → r ≤ h → M r =
      4 * (M (r+1)-M (r+2)) + u * (M (2*r+1)-M (2*r) +
        2^(h-r) - u*((h-r:ℕ)+1:ℤ)*4^(h-r))) := by
  constructor
  · intro r hr
    rw [hm, Nat.sub_eq_zero_of_le (by omega), l0]
  intro r hr hr'
  have a := diff (h-r)
  rw [gc _ (by omega), ww, show 2*(h-r)+1-h = h+1-2*r by omega,
    show h+1-2*r-1 = h+1-(2*r+1) by omega, show h-r+1 = h+1-r by omega,
    show h-r-1 = h+1-(r+2) by omega] at a
  simp only [hm]
  rw [show h+1-(r+1) = h-r by omega]
  linear_combination a

private lemma upperSums (h : ℕ) (u : ℤ) (x g P W M : ℕ → ℤ)
    (hx : ∀ i, x i = 1-u*(2^h*2^i)-g i)
    (hp : ∀ n, P n = ∑ i ∈ range n, g i)
    (hw : ∀ n, W n = ∑ i ∈ range n, (2:ℤ)^(n-1-i)*g i)
    (pm : P h = M 1 - 2*M 2) (wm : W h = M 1 - M 2) :
    (∑ i ∈ range h, x i) = (h:ℤ)-u*((2^h)^2-2^h)-M 1+2*M 2 ∧
    (∑ i ∈ range h, (2:ℤ)^(h-i)*x i) =
      2*2^h-2-u*h*(2^h)^2-2*M 1+2*M 2 := by
  constructor
  · simp only [hx, ← mul_assoc, sum_sub_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul, geo, ← hp, pm]
    ring
  have a := sum_range_reflect (fun i => (2:ℤ)^i) h
  rw [geo] at a
  have b : (∑ i ∈ range h, (2:ℤ)^(h-i)*x i) =
      ∑ i ∈ range h, (2*2^(h-1-i)-u*(2^h)^2-2*(2^(h-1-i)*g i)) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have s : (2:ℤ)^(h-i) = 2*2^(h-1-i) := by
      rw [← pow_succ', show h-1-i+1 = h-i by omega]
    have c : (2:ℤ)^(h-i)*2^i = 2^h := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hx]
    linear_combination (1-g i) * s - u * 2^h * c
  rw [b, sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, ← mul_sum, a, ← hw, wm]
  ring

private lemma firstNumerator (h : ℕ) (hh : 4 ≤ h) (u : ℤ) (b e g x : ℕ → ℤ)
    (hb : ∀ i, b (2*h+i) = 1-u*2^i-e i)
    (he : ∀ i < h, e i = 0) (hg : ∀ i, e (h+i) = g i)
    (hx : ∀ i, b (2*h+(h+i)) = x i) :
    (∑ j ∈ Icc 1 h, b (4*h-j) * b (2*h+j)) =
      (∑ i ∈ range h, x i) - u * (∑ i ∈ range h, (2:ℤ)^(h-i)*x i) - g 0*x 0 := by
  have corr : (∑ i ∈ range h, e (h-i)*x i) = g 0*x 0 := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simpa using congrArg (fun z => z*x 0) (hg 0)
    · intro i _ hne
      rw [he _ (by omega), zero_mul]
  rw [reverseSum, ← corr, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show 4*h-(h-i) = 2*h+(h+i) by omega, hx, hb]
  ring

private lemma tailNumerator (h : ℕ) (hh : 4 ≤ h) (u : ℤ) (b e g x : ℕ → ℤ)
    (hb : ∀ i, b (2*h+i) = 1-u*2^i-e i)
    (he : ∀ i < h, e i = 0) (hg : ∀ i, e (h+i) = g i)
    (hx : ∀ i, b (2*h+(h+i)) = x i) :
    (∑ j ∈ Icc 2 h, b (4*h+1-j) * b (2*h+1+j)) =
      (∑ i ∈ range h, x i) - 4*u * (∑ i ∈ range h, (2:ℤ)^(h-i)*x i)
        - (g 2*x 0 + g 1*x 1 + g 0*x 2) - x 0*x 2 := by
  have corr : (∑ i ∈ range h, e (h+2-i)*x i) = g 2*x 0 + g 1*x 1 + g 0*x 2 := by
    have a : (∑ i ∈ range 3, e (h+2-i)*x i) = ∑ i ∈ range h, e (h+2-i)*x i := by
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      have : 3 ≤ i := by simpa using hi
      rw [he _ (by omega), zero_mul]
    rw [← a, show 3 = 2+1 by rfl, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero, zero_add, Nat.sub_zero, hg 2, show h+2-1 = h+1 by omega, hg 1,
      show h+2-2 = h+0 by omega, hg 0]
  have rev : (∑ j ∈ Icc 2 (h+1), b (4*h+1-j) * b (2*h+1+j)) =
      ∑ i ∈ range h, x i * b (2*h+(h+2-i)) := by
    refine sum_bij' (fun j _ => h+1-j) (fun i _ => h+1-i) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨_, _⟩ := mem_Icc.mp hj
      apply mem_range.mpr
      omega
    · intro i hi
      have := mem_range.mp hi
      apply mem_Icc.mpr
      omega
    · intro j hj
      obtain ⟨_, _⟩ := mem_Icc.mp hj
      omega
    · intro i hi
      have := mem_range.mp hi
      omega
    · intro j hj
      obtain ⟨_, _⟩ := mem_Icc.mp hj
      rw [← hx]
      congr 2 <;> omega
  rw [sum_Icc_succ_top (by omega), show 4*h+1-(h+1) = 2*h+(h+0) by omega,
    show 2*h+1+(h+1) = 2*h+(h+2) by omega, hx, hx] at rev
  apply eq_sub_iff_add_eq.mpr
  rw [rev, ← corr, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [hb, show h+2-i = h-i+2 by omega, pow_add]
  ring

private lemma gInitial (h : ℕ) (hh : 4 ≤ h) (u : ℤ) (g P W : ℕ → ℤ)
    (hp : ∀ n, P n = ∑ i ∈ range n, g i)
    (hw : ∀ n, W n = ∑ i ∈ range n, (2:ℤ)^(n-1-i)*g i)
    (gc : ∀ t < h, g t = u * (2^t - u*(t+1:ℤ)*4^t) + P t - u * W (2*t+1-h)) :
    g 0 = u-u^2 ∧ g 1 = 3*u-9*u^2 ∧
    g 2 = 8*u-58*u^2 - (if h = 4 then u*(u-u^2) else 0) := by
  have a := gc 0 (by omega)
  have b := gc 1 (by omega)
  have c := gc 2 (by omega)
  rw [show 2*0+1-h = 0 by omega, hp, hw, sum_range_zero, sum_range_zero] at a
  have a0 : g 0 = u-u^2 := by rw [a]; norm_num; ring
  rw [show 2*1+1-h = 0 by omega, hp, hw, sum_range_zero, sum_range_one, a0] at b
  have a1 : g 1 = 3*u-9*u^2 := by rw [b]; norm_num; ring
  refine ⟨a0, a1, ?_⟩
  rw [hp, sum_range_succ, sum_range_one, a0, a1] at c
  by_cases h4 : h = 4
  · rw [if_pos h4, c, show 2*2+1-h = 1 by omega, hw, sum_range_one, a0]
    norm_num
    ring
  · rw [if_neg h4, c, show 2*2+1-h = 0 by omega, hw, sum_range_zero]
    norm_num
    ring

private lemma firstTest (h p u X Y x g L N : ℤ)
    (hu : u = 1-h) (hx : x = 1-u*p-g) (hg : g = u-u^2)
    (hX : X = h-u*(p^2-p)-L+2*N) (hY : Y = 2*p-2-u*h*p^2-2*L+2*N) :
    X-u*Y-g*x ≡ L-p^2-p+2 [ZMOD h] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(-2*L+2*N+h^3+h^2*p^2+h^2*p-2*h^2-2*h*p^2-2*h*p+2*h+2*p^2+2*p-2), ?_⟩
  rw [hX, hY, hx, hg, hu]
  ring

private lemma secondTest (h p u X Y x y z a b c L N : ℤ)
    (hu : u = 1-h) (hx : x = 1-u*p-a) (hy : y = 1-u*(p*2)-b)
    (hz : z = 1-u*(p*4)-c) (ha : a = u-u^2) (hb : b = 3*u-9*u^2)
    (hc : c = 8*u-58*u^2)
    (hX : X = h-u*(p^2-p)-L+2*N) (hY : Y = 2*p-2-u*h*p^2-2*L+2*N) :
    16*(X-4*u*Y-(c*x+b*y+a*z)-x*z-2*(X-u*Y-a*x)) ≡
    48*L-64*N-4*p^2-16*p-7 [ZMOD 2*h-1] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(-32*L+32*N+1096*h^3+16*h^2*p^2+128*h^2*p-2908*h^2-56*h*p^2
    -288*h*p+2514*h+44*p^2+176*p-727), ?_⟩
  rw [hX, hY, hx, hy, hz, ha, hb, hc, hu]
  ring

/-- Both denominator tests of the even order Somos conjecture in terms of
    a single finite, linear, reverse recurrence. -/
theorem transform (h : ℕ) (hh : 4 ≤ h) (b : ℕ → ℤ)
    (hi : ∀ i < 2*h, b i = 1)
    (hr : ∀ i, 2*h ≤ i → i < 4*h → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-2*h+j)) :
    let u := 1-(h:ℤ)
    let A := ∑ j ∈ Icc 1 h, b (4*h-j) * b (2*h+j)
    let B := ∑ j ∈ Icc 2 h, b (4*h+1-j) * b (2*h+1+j)
    ∃ M : ℕ → ℤ, (∀ r > h, M r = 0) ∧
    (∀ r, 1 ≤ r → r ≤ h → M r =
      4 * (M (r+1)-M (r+2)) + u * (M (2*r+1)-M (2*r) +
        2^(h-r) - u*((h-r:ℕ)+1:ℤ)*4^(h-r))) ∧
    A ≡ M 1-(2^h)^2-2^h+2 [ZMOD (h:ℤ)] ∧
    (5 ≤ h → 16*(B-2*A) ≡ 48*M 1-64*M 2-4*(2^h)^2-16*2^h-7 [ZMOD 2*(h:ℤ)-1]) ∧
    (h = 4 → B-2*A = 109399) := by
  intro u A B
  let e := fun i => 1-u*2^i-b (2*h+i)
  let g := fun i => e (h+i)
  let x := fun i => b (2*h+(h+i))
  let P := fun n => ∑ i ∈ range n, g i
  let W := fun n => ∑ i ∈ range n, (2:ℤ)^(n-1-i)*g i
  let L := fun n => 2*W n-P n
  let M := fun r => L (h+1-r)
  have hb (i) : b (2*h+i) = 1-u*2^i-e i := by dsimp [e]; ring
  have he (i : ℕ) (hI : i < h) : e i = 0 := by
    dsimp [e, u]
    rw [early h b hi hr i hI, sub_self]
  have hg (i) : e (h+i) = g i := rfl
  have hx (i) : x i = 1-u*(2^h*2^i)-g i := by
    dsimp only [x]
    rw [hb, hg, pow_add]
  have gc (t : ℕ) (ht : t < h) :
      g t = u * (2^t-u*(t+1:ℤ)*4^t) + P t - u * W (2*t+1-h) :=
    correctedRow h t ht u rfl b e g hi hr hb he hg
  obtain ⟨l0, ww, pp, diff⟩ := identities g P W L (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨z, law⟩ := reversedLaw h u g P W L M l0 ww diff (fun _ => rfl) gc
  refine ⟨M, z, law, ?_⟩
  have m1 : M 1 = L h := by dsimp only [M]; rw [Nat.add_sub_cancel]
  have m2 : M 2 = L (h-1) := by dsimp only [M]; rw [show h+1-2 = h-1 by omega]
  obtain ⟨s, w⟩ := upperSums h u x g P W M hx (fun _ => rfl) (fun _ => rfl)
    (by rw [m1, m2]; exact pp h) (by rw [m1, m2]; exact ww h)
  obtain ⟨a0, a1, a2⟩ := gInitial h hh u g P W (fun _ => rfl) (fun _ => rfl) gc
  have x0 : x 0 = 1-u*2^h-g 0 := by rw [hx, pow_zero, mul_one]
  have x1 : x 1 = 1-u*(2^h*2)-g 1 := by rw [hx, pow_one]
  have x2 : x 2 = 1-u*(2^h*4)-g 2 := by rw [hx]; norm_num
  dsimp only [A, B]
  rw [firstNumerator h hh u b e g x hb he hg (fun _ => rfl),
    tailNumerator h hh u b e g x hb he hg (fun _ => rfl)]
  refine ⟨firstTest h _ u _ _ _ _ _ _ rfl x0 a0 s w, ?_, ?_⟩
  · intro h5
    rw [if_neg (show h ≠ 4 by omega), sub_zero] at a2
    exact secondTest h _ u _ _ _ _ _ _ _ _ _ _ rfl x0 x1 x2 a0 a1 a2 s w
  · intro h4
    have u4 : u = -3 := by dsimp only [u]; rw [h4]; norm_num
    have m4 : ∀ i > 4, M i = 0 := by intro i hi'; exact z i (by omega)
    have t4 := law 4 (by decide) (by omega)
    have t3 := law 3 (by decide) (by omega)
    have t2 := law 2 (by decide) (by omega)
    have t1 := law 1 (by decide) (by omega)
    rw [h4, u4] at t4 t3 t2 t1
    norm_num [m4 5 (by decide), m4 6 (by decide), m4 7 (by decide),
      m4 8 (by decide), m4 9 (by decide)] at t4
    norm_num [m4 5 (by decide), m4 6 (by decide), m4 7 (by decide), t4] at t3
    norm_num [m4 5 (by decide), t4, t3] at t2
    norm_num [t2, t3] at t1
    rw [s, w, x0, x1, x2, a0, a1, a2, h4, u4, t1, t2]
    norm_num

private lemma signRules (s : ℕ → ℤ)
    (hs : ∀ n, s n = (-1:ℤ)^((Nat.digits 2 n).count 0)) :
    s 1 = 1 ∧ (∀ i > 0, s (2*i) = -s i) ∧ (∀ i, s (2*i+1) = s i) ∧
    (∀ i, s i = 1 ∨ s i = -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs, Nat.digits_of_lt 2 1 (by decide) (by decide)]
    decide
  · intro i hi
    rw [hs, hs, Nat.digits_base_mul (by decide) hi]
    simp [pow_succ]
  · intro i
    rw [hs, hs, Nat.add_comm, Nat.digits_add 2 (by decide) 1 i (by decide) (Or.inl (by decide))]
    simp
  · intro i
    rw [hs]
    generalize (Nat.digits 2 i).count 0 = m
    induction m with
    | zero => left; rfl
    | succ m ih =>
      rw [pow_succ]
      rcases ih with h | h <;> rw [h] <;> decide

private lemma treeSum (h : ℕ) (f : ℕ → ℤ) (hz : ∀ i > h, f i = 0) :
    (∑ i ∈ Icc 1 h, (f i - f (2*i) - f (2*i+1))) = f 1 := by
  have a (n : ℕ) : (∑ i ∈ Icc 1 n, (f i - f (2*i) - f (2*i+1))) =
      f 1 + (∑ i ∈ range (n+1), f i) - ∑ i ∈ range (2*n+2), f i := by
    induction n with
    | zero =>
      rw [Icc_eq_empty_of_lt (by decide), sum_empty, show 2*0+2 = 1+1 by rfl, sum_range_succ f 1]
      ring
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ih, sum_range_succ f (n+1),
        show 2*(n+1)+2 = 2*n+2+1+1 by omega, sum_range_succ f (2*n+2+1),
        sum_range_succ f (2*n+2), show 2*(n+1) = 2*n+2 by omega]
      ring
  have b : (∑ i ∈ range (h+1), f i) = ∑ i ∈ range (2*h+2), f i := by
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    exact hz i (by simp at hi; omega)
  rw [a h, b]
  ring

private lemma forcing (t : ℕ) :
    (2:ℤ)^t - (t+1:ℤ)*4^t ≡ (if t = 1 then 2 else 0) +
      (if t = 2 then 4 else 0) [ZMOD 8] := by
  match t with
  | 0 | 1 | 2 => decide
  | k+3 =>
    rw [if_neg (by omega), if_neg (by omega), pow_add, pow_add]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨((k+3:ℕ)+1:ℤ)*8*4^k-2^k, ?_⟩
    ring

private lemma splitLaw (h : ℕ) (hh : 4 ≤ h) (h8 : 8 ∣ h) (M : ℕ → ℤ)
    (z : ∀ r > h, M r = 0)
    (law : ∀ r, 1 ≤ r → r ≤ h → M r =
      4 * (M (r+1)-M (r+2)) + (1-(h:ℤ)) * (M (2*r+1)-M (2*r) +
        2^(h-r) - (1-(h:ℤ))*((h-r:ℕ)+1:ℤ)*4^(h-r))) :
    ∀ r, 1 ≤ r → r ≤ h → M r - M (2*r+1) + M (2*r) ≡
    (if r = h-1 then 2 else 0) + (if r = h-2 then 4 else 0) [ZMOD 8] := by
  have hu : 1-(h:ℤ) ≡ 1 [ZMOD 8] := by rw [Int.modEq_iff_dvd]; omega
  have reduced (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ h) :
      (8:ℤ) ∣ ((if r = h-1 then 2 else 0) + (if r = h-2 then 4 else 0) -
        (M r - 4 * (M (r+1)-M (r+2)) - M (2*r+1) + M (2*r))) := by
    apply Int.modEq_iff_dvd.mp
    have a := hu.mul ((Int.ModEq.refl (n:=8) (M (2*r+1)-M (2*r)+(2:ℤ)^(h-r))).sub
      ((hu.mul (Int.ModEq.refl ((h-r:ℕ)+1:ℤ))).mul (Int.ModEq.refl ((4:ℤ)^(h-r)))))
    simp only [one_mul] at a
    have w := (a.sub (Int.ModEq.refl (M (2*r+1)-M (2*r))))
    have b := forcing (h-r)
    simp only [show (h-r = 1) = (r = h-1) by apply propext; omega,
      show (h-r = 2) = (r = h-2) by apply propext; omega] at b
    rw [law r hr hr']
    apply Int.ModEq.trans _ b
    convert w using 1 <;> ring
  have parity (n r : ℕ) (hr : 1 ≤ r) (hn : h < r+n) : (2:ℤ) ∣ M r := by
    induction n generalizing r with
    | zero => rw [z r (by omega)]; exact dvd_zero _
    | succ n ih =>
      by_cases hl : h < r
      · rw [z r hl]; exact dvd_zero _
      have a := ih (2*r) (by omega) (by omega)
      have b := ih (2*r+1) (by omega) (by omega)
      have c := reduced r hr (by omega)
      split_ifs at c <;> omega
  intro r hr hr'
  have a := parity h (r+1) (by omega) (by omega)
  have b := parity h (r+2) (by omega) (by omega)
  have c := reduced r hr hr'
  rw [Int.modEq_iff_dvd]
  omega

private lemma weightedTree (h : ℕ) (hh : 4 ≤ h) (M s : ℕ → ℤ)
    (z : ∀ r > h, M r = 0)
    (ss : s 1 = 1) (se : ∀ i > 0, s (2*i) = -s i)
    (so : ∀ i, s (2*i+1) = s i)
    (rec8 : ∀ r, 1 ≤ r → r ≤ h → M r - M (2*r+1) + M (2*r) ≡
      (if r = h-1 then 2 else 0) + (if r = h-2 then 4 else 0) [ZMOD 8]) :
    M 1 ≡ 2*s (h-1) + 4*s (h-2) [ZMOD 8] := by
  let f := fun i => s i * M i
  have zf (i : ℕ) (hi : h < i) : f i = 0 := by dsimp only [f]; rw [z _ hi, mul_zero]
  have a := treeSum h f zf
  have f1 : f 1 = M 1 := by dsimp [f]; rw [ss, one_mul]
  rw [f1] at a
  have b : (∑ i ∈ Icc 1 h, ((if i = h-1 then 2*s i else 0) +
      (if i = h-2 then 4*s i else 0))) = 2*s (h-1) + 4*s (h-2) := by
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (by rw [mem_Icc]; omega),
      if_pos (by rw [mem_Icc]; omega)]
  rw [← a, ← b, Int.modEq_iff_dvd, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  obtain ⟨lo, up⟩ := mem_Icc.mp hi
  apply Int.modEq_iff_dvd.mp
  dsimp only [f]
  rw [se i lo, so]
  have c := (Int.ModEq.refl (n:=8) (s i)).mul (rec8 i lo up)
  convert c using 1
  · ring
  · split_ifs <;> ring

/-- The exact residue of the first numerator modulo eight, encoded by
    the parity of the number of zeros among the significant binary digits. -/
theorem modEight (h : ℕ) (hh : 4 ≤ h) (h8 : 8 ∣ h) (M : ℕ → ℤ)
    (z : ∀ r > h, M r = 0)
    (law : ∀ r, 1 ≤ r → r ≤ h → M r =
      4 * (M (r+1)-M (r+2)) + (1-(h:ℤ)) * (M (2*r+1)-M (2*r) +
        2^(h-r) - (1-(h:ℤ))*((h-r:ℕ)+1:ℤ)*4^(h-r))) (A : ℤ)
    (ha : A ≡ M 1-(2^h)^2-2^h+2 [ZMOD (h:ℤ)]) :
    A ≡ 6 + 2*(-1:ℤ)^((Nat.digits 2 (h-1)).count 0) [ZMOD 8] := by
  let s := fun i => (-1:ℤ)^((Nat.digits 2 i).count 0)
  obtain ⟨ss, se, so, sg⟩ := signRules s (fun _ => rfl)
  have m := weightedTree h hh M s z ss se so (splitLaw h hh h8 M z law)
  have aa := Int.ModEq.of_dvd (show (8:ℤ) ∣ (h:ℤ) by omega) ha
  have p : (8:ℤ) ∣ 2^h := by
    have a := pow_dvd_pow (2:ℤ) (show 3 ≤ h by omega)
    exact a
  have q : (8:ℤ) ∣ (2^h)^2 := dvd_pow p (by decide)
  change A ≡ 6 + 2*s (h-1) [ZMOD 8]
  rw [Int.modEq_iff_dvd] at aa m ⊢
  rcases sg (h-2) with b | b <;> omega


/- A refinement modulo sixteen. The multiplier at the left child of
   the root absorbs the extra term 4*M 2 in the telescoping sum. -/
private lemma leftChild (i b : ℕ) (hi : 2 ≤ i) (hb : b ≤ 1) :
    (∃ j : ℕ, 2*2^j ≤ 2*i+b ∧ 2*i+b < 3*2^j) ↔
    (∃ j : ℕ, 2*2^j ≤ i ∧ i < 3*2^j) := by
  constructor
  · rintro ⟨j, l, r⟩
    cases j with
    | zero => simp at r; omega
    | succ j => rw [pow_succ] at l r; exact ⟨j, by omega, by omega⟩
  · rintro ⟨j, l, r⟩
    refine ⟨j+1, ?_, ?_⟩ <;> rw [pow_succ] <;> omega

open scoped Classical in
private lemma multiplier (s t : ℕ → ℤ)
    (hs : ∀ n, s n = (-1:ℤ)^((Nat.digits 2 n).count 0))
    (ht : ∀ n, t n = (if (∃ j : ℕ, 2*2^j ≤ n ∧ n < 3*2^j) then -3 else 1) * s n) :
    t 1 = 1 ∧ t 2 = 3 ∧ (∀ i, 2 ≤ i → t (2*i) = -t i) ∧
    (∀ i, 1 ≤ i → t (2*i+1) = t i) ∧
    (∀ i, t i = 1 ∨ t i = -1 ∨ t i = 3 ∨ t i = -3) := by
  obtain ⟨ss, se, so, sg⟩ := signRules s hs
  have n1 : ¬ ∃ j : ℕ, 2*2^j ≤ 1 ∧ 1 < 3*2^j := by rintro ⟨j, a, b⟩; omega
  have n3 : ¬ ∃ j : ℕ, 2*2^j ≤ 3 ∧ 3 < 3*2^j := by rintro ⟨j, a, b⟩; omega
  have a : t 1 = 1 := by rw [ht, if_neg n1, ss, mul_one]
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · rw [ht, if_pos (by exact ⟨0, by decide, by decide⟩), se 1 (by decide), ss]
    norm_num
  · intro i hi
    have c := leftChild i 0 hi (by decide)
    rw [Nat.add_zero] at c
    rw [ht, ht, se i (by omega)]
    simp only [c, mul_neg]
  · intro i hi
    by_cases hi' : i = 1
    · subst i
      rw [ht, if_neg n3, so, ss, a, one_mul]
    rw [ht, ht, so]
    simp only [leftChild i 1 (by omega) (by decide)]
  · intro i
    rw [ht]
    rcases sg i with he | he <;> rw [he] <;> split_ifs <;> decide

private lemma forcing16 (t : ℕ) :
    (2:ℤ)^t - (t+1:ℤ)*4^t ≡ (if t = 1 then -6 else 0) +
      (if t = 2 then 4 else 0) + (if t = 3 then 8 else 0) [ZMOD 16] := by
  match t with
  | 0 | 1 | 2 | 3 => decide
  | k+4 =>
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), pow_add, pow_add]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨((k+4:ℕ)+1:ℤ)*16*4^k-2^k, ?_⟩
    ring

private lemma split16 (h : ℕ) (hh : 4 ≤ h) (h16 : 16 ∣ h) (M : ℕ → ℤ)
    (z : ∀ r > h, M r = 0)
    (law : ∀ r, 1 ≤ r → r ≤ h → M r =
      4 * (M (r+1)-M (r+2)) + (1-(h:ℤ)) * (M (2*r+1)-M (2*r) +
        2^(h-r) - (1-(h:ℤ))*((h-r:ℕ)+1:ℤ)*4^(h-r))) :
    (∀ r ≥ 1, (2:ℤ) ∣ M r) ∧
    ∀ r, 1 ≤ r → r ≤ h → M r - M (2*r+1) + M (2*r) ≡
    4*(M (r+1)-M (r+2)) + ((if r = h-1 then -6 else 0) +
      (if r = h-2 then 4 else 0) + (if r = h-3 then 8 else 0)) [ZMOD 16] := by
  constructor
  · have a := splitLaw h hh (by omega) M z law
    have parity (n r : ℕ) (hr : 1 ≤ r) (hn : h < r+n) : (2:ℤ) ∣ M r := by
      induction n generalizing r with
      | zero => rw [z r (by omega)]; exact dvd_zero _
      | succ n ih =>
        by_cases hl : h < r
        · rw [z r hl]; exact dvd_zero _
        have l := ih (2*r) (by omega) (by omega)
        have b := ih (2*r+1) (by omega) (by omega)
        have c := Int.modEq_iff_dvd.mp (a r hr (by omega))
        split_ifs at c <;> omega
    exact fun r hr => parity h r hr (by omega)
  intro r hr hr'
  have hu : 1-(h:ℤ) ≡ 1 [ZMOD 16] := by rw [Int.modEq_iff_dvd]; omega
  have a := hu.mul ((Int.ModEq.refl (n:=16) (M (2*r+1)-M (2*r)+(2:ℤ)^(h-r))).sub
    ((hu.mul (Int.ModEq.refl ((h-r:ℕ)+1:ℤ))).mul (Int.ModEq.refl ((4:ℤ)^(h-r)))))
  simp only [one_mul] at a
  have b := forcing16 (h-r)
  simp only [show (h-r = 1) = (r = h-1) by apply propext; omega,
    show (h-r = 2) = (r = h-2) by apply propext; omega,
    show (h-r = 3) = (r = h-3) by apply propext; omega] at b
  rw [law r hr hr']
  rw [Int.modEq_iff_dvd] at a b ⊢
  omega

private lemma weighted16 (h : ℕ) (hh : 4 ≤ h) (M t : ℕ → ℤ)
    (z : ∀ r > h, M r = 0)
    (tt : t 1 = 1) (t2 : t 2 = 3) (te : ∀ i, 2 ≤ i → t (2*i) = -t i)
    (to' : ∀ i, 1 ≤ i → t (2*i+1) = t i)
    (tv : ∀ i, t i = 1 ∨ t i = -1 ∨ t i = 3 ∨ t i = -3)
    (par : ∀ r ≥ 1, (2:ℤ) ∣ M r)
    (rec16 : ∀ r, 1 ≤ r → r ≤ h → M r - M (2*r+1) + M (2*r) ≡
      4*(M (r+1)-M (r+2)) + ((if r = h-1 then -6 else 0) +
      (if r = h-2 then 4 else 0) + (if r = h-3 then 8 else 0)) [ZMOD 16]) :
    M 1 ≡ -6*t (h-1) + 4*t (h-2) + 8*t (h-3) [ZMOD 16] := by
  let f := fun i => t i * M i
  let b := fun i => ((if i = h-1 then (-6:ℤ) else 0) + (if i = h-2 then 4 else 0) +
      (if i = h-3 then 8 else 0))
  have zf (i : ℕ) (hi : h < i) : f i = 0 := by dsimp only [f]; rw [z _ hi, mul_zero]
  have a := treeSum h f zf
  have f1 : f 1 = M 1 := by dsimp only [f]; rw [tt, one_mul]
  rw [f1] at a
  have sumB : (∑ i ∈ Icc 1 h, t i * b i) =
      -6*t (h-1) + 4*t (h-2) + 8*t (h-3) := by
    simp only [b, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq']
    rw [if_pos (by rw [mem_Icc]; omega), if_pos (by rw [mem_Icc]; omega),
      if_pos (by rw [mem_Icc]; omega)]
    ring
  have tel (n : ℕ) : (∑ i ∈ Icc 1 n, (4*(M (i+1)-M (i+2)))) = 4*(M 2-M (n+2)) := by
    induction n with
    | zero => rw [Icc_eq_empty_of_lt (by decide), sum_empty]; norm_num
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ih, show n+1+1 = n+2 by omega]
      ring
  have c : (∑ i ∈ Icc 1 h, (t i*b i + 4*(M (i+1)-M (i+2)) -
      (if i = 1 then 4*M 2 else 0))) = -6*t (h-1)+4*t (h-2)+8*t (h-3) := by
    rw [sum_sub_distrib, sum_add_distrib, sumB, tel h, z (h+2) (by omega),
      sum_ite_eq', if_pos (by rw [mem_Icc]; omega)]
    ring
  rw [← a, ← c, Int.modEq_iff_dvd, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  obtain ⟨lo, up⟩ := mem_Icc.mp hi
  have adj : f i - f (2*i) - f (2*i+1) =
      t i * (M i - M (2*i+1) + M (2*i)) - (if i = 1 then 4*M 2 else 0) := by
    dsimp only [f]
    rw [to' _ lo]
    by_cases j : i = 1
    · subst i
      rw [if_pos rfl, tt, show 2*1 = 2 by rfl, t2]
      ring
    rw [if_neg j, te i (by omega)]
    ring
  rw [adj]
  have y : (16:ℤ) ∣ 4*(M (i+1)-M (i+2)) + b i -
      (M i-M (2*i+1)+M (2*i)) := Int.modEq_iff_dvd.mp (rec16 i lo up)
  have e := par (i+1) (by omega)
  have g := par (i+2) (by omega)
  rcases tv i with j | j | j | j <;> rw [j] <;> omega

open scoped Classical in
/-- When sixteen divides the half-order, the next bit of the residue
    also depends on whether the second significant bit of h-1 is zero. -/
theorem modSixteen (h : ℕ) (hh : 4 ≤ h) (h16 : 16 ∣ h) (M : ℕ → ℤ)
    (z : ∀ r > h, M r = 0)
    (law : ∀ r, 1 ≤ r → r ≤ h → M r =
      4 * (M (r+1)-M (r+2)) + (1-(h:ℤ)) * (M (2*r+1)-M (2*r) +
        2^(h-r) - (1-(h:ℤ))*((h-r:ℕ)+1:ℤ)*4^(h-r))) (A : ℤ)
    (ha : A ≡ M 1-(2^h)^2-2^h+2 [ZMOD (h:ℤ)]) :
    A ≡ 10-10*(-1:ℤ)^((Nat.digits 2 (h-1)).count 0) +
      (if (∃ j : ℕ, 2*2^j ≤ h-1 ∧ h-1 < 3*2^j) then 8 else 0) [ZMOD 16] := by
  let s := fun n => (-1:ℤ)^((Nat.digits 2 n).count 0)
  let t := fun n => (if (∃ j : ℕ, 2*2^j ≤ n ∧ n < 3*2^j) then -3 else 1) * s n
  obtain ⟨tt, t2, te, to', tv⟩ := multiplier s t (fun _ => rfl) (fun _ => rfl)
  obtain ⟨par, rec16⟩ := split16 h hh h16 M z law
  have m := weighted16 h hh M t z tt t2 te to' tv par rec16
  have aa := Int.ModEq.of_dvd (show (16:ℤ) ∣ (h:ℤ) by omega) ha
  have p : (16:ℤ) ∣ 2^h := pow_dvd_pow (2:ℤ) (show 4 ≤ h from hh)
  have q : (16:ℤ) ∣ (2^h)^2 := dvd_pow p (by decide)
  obtain ⟨_, se, so, sv⟩ := signRules s (fun _ => rfl)
  have a : s (h-2) = -s (h-1) := by
    rw [show h-2 = 2*(h/2-1) by omega, show h-1 = 2*(h/2-1)+1 by omega,
      so, se _ (by omega)]
  have b : (16:ℤ) ∣ 4*t (h-2)+4*s (h-1) := by
    dsimp only [t]
    rw [a]
    split_ifs <;> omega
  have c : (16:ℤ) ∣ 8*t (h-3)-8 := by
    rcases tv (h-3) with v | v | v | v <;> omega
  change A ≡ 10-10*s (h-1) + (if (∃ j : ℕ, 2*2^j ≤ h-1 ∧ h-1 < 3*2^j)
    then 8 else 0) [ZMOD 16]
  rw [Int.modEq_iff_dvd] at aa m ⊢
  have d : t (h-1) = (if (∃ j : ℕ, 2*2^j ≤ h-1 ∧ h-1 < 3*2^j)
      then -3 else 1) * s (h-1) := rfl
  rcases sv (h-1) with v | v <;> split_ifs at d ⊢ <;> omega

/-- Two necessary binary conditions for integrality of the first quotient. -/
theorem digitFilter (h : ℕ) (hh : 4 ≤ h) (M : ℕ → ℤ)
    (z : ∀ r > h, M r = 0)
    (law : ∀ r, 1 ≤ r → r ≤ h → M r =
      4 * (M (r+1)-M (r+2)) + (1-(h:ℤ)) * (M (2*r+1)-M (2*r) +
        2^(h-r) - (1-(h:ℤ))*((h-r:ℕ)+1:ℤ)*4^(h-r))) (A : ℤ)
    (ha : A ≡ M 1-(2^h)^2-2^h+2 [ZMOD (h:ℤ)]) (da : (h:ℤ) ∣ A) :
    (8 ∣ h → Even ((Nat.digits 2 (h-1)).count 0)) ∧
    (16 ∣ h → ¬ ∃ j : ℕ, 2*2^j ≤ h-1 ∧ h-1 < 3*2^j) := by
  have digits (h8 : 8 ∣ h) : Even ((Nat.digits 2 (h-1)).count 0) := by
    by_contra hn
    have odd := Nat.not_even_iff_odd.mp hn
    have m := modEight h hh h8 M z law A ha
    rw [odd.neg_one_pow, Int.modEq_iff_dvd] at m
    have smallDiv := dvd_trans (show (8:ℤ) ∣ (h:ℤ) by omega) da
    omega
  refine ⟨digits, ?_⟩
  intro h16 left
  have m := modSixteen h hh h16 M z law A ha
  rw [if_pos left, (digits (by omega)).neg_one_pow, Int.modEq_iff_dvd] at m
  have smallDiv := dvd_trans (show (16:ℤ) ∣ (h:ℤ) by omega) da
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7f7026ba698682675c0d69cd43e511349f45052/reductions/oeis-a030127.R1.lean#L70-L92 (via LTS Wiki)
private theorem integral_prefix {order half : ℕ} (small : half < order) (seq : ℕ → ℚ)
    (initial : ∀ i < order, seq i = 1)
    (rule : ∀ i, order ≤ i → seq i =
      (∑ j ∈ Icc 1 half, seq (i-j) * seq (i-order+j)) / seq (i-order)) :
    ∀ i < 2*order, ((seq i).num : ℚ) = seq i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro bound
    by_cases low : i < order
    · rw [initial i low]
      norm_num
    · let total : ℤ := ∑ j ∈ Icc 1 half, (seq (i-j)).num * (seq (i-order+j)).num
      have castTotal : (total : ℚ) = seq i := by
        rw [rule i (by omega), initial _ (by omega), div_one]
        dsimp [total]
        push_cast
        apply sum_congr rfl
        intro j hj
        obtain ⟨lower, upper⟩ := mem_Icc.mp hj
        rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      rw [← castTotal]
      simp
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7f7026ba698682675c0d69cd43e511349f45052/reductions/oeis-a030127.R1.lean#L94-L171 (via LTS Wiki)
/-- For k positive, either digit test suffices for the first nonintegral
    entry of Somos-(16k) to be at index 32k. The first test counts zeros
    in the binary expansion of k-1. For the second, k is even and the
    leading two bits of 8k-1 are 10. The initial terms start at zero. -/
theorem first_noninteger (k : ℕ) (hk : 1 ≤ k)
    (hd : Odd ((Nat.digits 2 (k-1)).count 0) ∨
      (Even k ∧ ∃ j : ℕ, 2*2^j ≤ 8*k-1 ∧ 8*k-1 < 3*2^j)) (S : ℕ → ℚ)
    (initial : ∀ i < 16*k, S i = 1)
    (rule : ∀ i, 16*k ≤ i → S i =
      (∑ j ∈ Icc 1 (8*k), S (i-j) * S (i-16*k+j)) / S (i-16*k)) :
    (¬ ∃ z : ℤ, S (32*k) = z) ∧ ∀ i < 32*k, ∃ z : ℤ, S i = z := by
  let b := fun i => (S i).num
  have castB : ∀ i < 2*(16*k), (b i : ℚ) = S i := integral_prefix (by omega) S initial rule
  have bi (i : ℕ) (hi : i < 2*(8*k)) : b i = 1 := by
    dsimp [b]
    rw [initial i (by omega)]
    rfl
  have br (i : ℕ) (lo : 2*(8*k) ≤ i) (up : i < 4*(8*k)) :
      b i = ∑ j ∈ Icc 1 (8*k), b (i-j) * b (i-2*(8*k)+j) := by
    apply Rat.intCast_injective
    push_cast
    rw [castB i (by omega), rule i (by omega), initial _ (by omega), div_one,
      show 2*(8*k) = 16*k by omega]
    apply sum_congr rfl
    intro j hj
    obtain ⟨_, _⟩ := mem_Icc.mp hj
    rw [castB _ (by omega), castB _ (by omega)]
  refine ⟨?_, fun i hi => ⟨b i, (castB i (by omega)).symm⟩⟩
  let A := ∑ j ∈ Icc 1 (8*k), b (4*(8*k)-j) * b (2*(8*k)+j)
  have firstCast : (A : ℚ) = ∑ j ∈ Icc 1 (8*k), S (32*k-j) * S (32*k-16*k+j) := by
    dsimp only [A]
    push_cast
    apply sum_congr rfl
    intro j hj
    obtain ⟨_, _⟩ := mem_Icc.mp hj
    rw [castB _ (by omega), castB _ (by omega),
      show 4*(8*k) = 32*k by omega, show 2*(8*k) = 32*k-16*k by omega]
  have base : b (32*k-16*k) = ((8*k:ℕ):ℤ) := by
    rw [show 32*k-16*k = 2*(8*k)+0 by omega, early (8*k) b bi br 0 (by omega), pow_zero]
    ring
  rintro ⟨v, hv⟩
  have hdiv : ((8*k:ℕ):ℤ) ∣ A := by
    refine ⟨v, ?_⟩
    apply Rat.intCast_injective
    have a := rule (32*k) (by omega)
    rw [← firstCast, ← castB (32*k-16*k) (by omega), base, hv] at a
    rw [Int.cast_mul, mul_comm]
    exact ((eq_div_iff (by positivity)).mp a).symm
  obtain ⟨M, z, law, ha, _⟩ := transform (8*k) (by omega) b bi br
  rcases hd with hd | ⟨ek, left⟩
  case inr =>
    have h16 : 16 ∣ 8*k := by obtain ⟨i, hI⟩ := ek; omega
    exact (digitFilter (8*k) (by omega) M z law A ha hdiv).2 h16 left
  have r := modEight (8*k) (by omega) (dvd_mul_right _ _) M z law A ha
  let s := fun i => (-1:ℤ)^((Nat.digits 2 i).count 0)
  have so := (signRules s (fun _ => rfl)).2.2.1
  change A ≡ 6+2*s (8*k-1) [ZMOD 8] at r
  have sk : s (k-1) = -1 := by dsimp [s]; exact hd.neg_one_pow
  rw [show 8*k-1 = 2*(2*(2*(k-1)+1)+1)+1 by omega, so, so, so, sk,
    Int.modEq_iff_dvd] at r
  have ha8 : (8:ℤ) ∣ A := dvd_trans (by norm_cast; exact dvd_mul_right _ _) hdiv
  omega

end HannaEven

namespace OMA.R_oeis_a030127_R1_H1_R2

/- The residual questions have only a sparse linear recurrence. There is
   no Somos sequence, variable-length sum, or product of unknowns.
   Odd h corresponds to orders congruent to two modulo four. -/
def H1 : Prop :=
  ∀ h : ℕ, 5 ≤ h → Odd h →
  let u := 1-(h:ℤ)
  ∀ M : ℕ → ℤ, (∀ r > h, M r = 0) →
    (∀ r, 1 ≤ r → r ≤ h → M r =
      4 * (M (r+1)-M (r+2)) + u * (M (2*r+1)-M (2*r) +
        2^(h-r) - u*((h-r:ℕ)+1:ℤ)*4^(h-r))) →
    (h:ℤ) ∣ M 1-(2^h)^2-2^h+2 →
    ¬ (2*(h:ℤ)-1 ∣ 48*M 1-64*M 2-4*(2^h)^2-16*2^h-7)

/-- For even h the binary test eliminates an infinite family first. -/
def H2 : Prop :=
  ∀ h : ℕ, 6 ≤ h → Even h → (8 ∣ h → Even ((Nat.digits 2 (h-1)).count 0)) →
  (16 ∣ h → ¬ ∃ j : ℕ, 2*2^j ≤ h-1 ∧ h-1 < 3*2^j) →
  let u := 1-(h:ℤ)
  ∀ M : ℕ → ℤ, (∀ r > h, M r = 0) →
    (∀ r, 1 ≤ r → r ≤ h → M r =
      4 * (M (r+1)-M (r+2)) + u * (M (2*r+1)-M (2*r) +
        2^(h-r) - u*((h-r:ℕ)+1:ℤ)*4^(h-r))) →
    (h:ℤ) ∣ M 1-(2^h)^2-2^h+2 →
    ¬ (2*(h:ℤ)-1 ∣ 48*M 1-64*M 2-4*(2^h)^2-16*2^h-7)

theorem main : H1 → H2 → OMA.R_oeis_a030127_R1.H1 := by
  intro oddHalf evenHalf h hh n b hi hr A B both
  dsimp only [A, B, n] at both
  dsimp only [n] at hi hr
  rw [show 2*(2*h) = 4*h by omega] at hr both
  obtain ⟨M, z, law, a, d, small⟩ := HannaEven.transform h hh b hi hr
  obtain ⟨da, db⟩ := both
  have h5 : 5 ≤ h := by
    by_contra hn
    have e : h = 4 := by omega
    rw [small e, e] at db
    norm_num at db
  have first := a.dvd_iff.mp da
  have second := (d h5).dvd_iff.mp (dvd_mul_of_dvd_right db 16)
  rcases Nat.even_or_odd h with he | ho
  · obtain ⟨digits, leading⟩ := HannaEven.digitFilter h hh M z law _ a da
    have h6 : 6 ≤ h := by obtain ⟨t, ht⟩ := he; omega
    exact evenHalf h h6 he digits leading M z law first second
  · exact oddHalf h h5 ho M z law first second

end OMA.R_oeis_a030127_R1_H1_R2
