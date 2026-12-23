import OMAStatements.S_mo_460699

-- Reduction mo-460699.R1 of Sequence of digits of powers of two
-- Credit: @yuka30240

/- For a digit x put y = 2x - 9. Under the uniform law the first four
moments of y are 0, 33, 0, 9669/5. It suffices to show cancellation in
each of the four centered sums below. They use the first n complete
powers and the simple normalization n^2.

The key is the decimal doubling rule. There are five independent weights
F with F(0) = 0 and F(2k+1) - F(2k) = F(1). These can be taken as the
indicators of the pairs starting at 2, 4, 6, 8 and the parity indicator.
Each yields a difference whose sum over the powers is just a boundary
term. The certificate below expresses every digit discrepancy using
these differences and the four moments. The final argument also handles
prefixes ending strictly inside a power. -/

namespace OMA.R_mo_460699_R1

open Filter Topology

def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    ((∑ i ∈ Finset.range n,
      ((Nat.digits 10 (2 ^ i)).map fun x : ℕ => 2 * (x : ℤ) - 9).sum : ℤ) : ℝ) /
        (n : ℝ) ^ 2) atTop (𝓝 0)

def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    ((∑ i ∈ Finset.range n,
      ((Nat.digits 10 (2 ^ i)).map fun x : ℕ => (2 * (x : ℤ) - 9) ^ 2 - 33).sum : ℤ) : ℝ) /
        (n : ℝ) ^ 2) atTop (𝓝 0)

def H3 : Prop :=
  Tendsto (fun n : ℕ =>
    ((∑ i ∈ Finset.range n,
      ((Nat.digits 10 (2 ^ i)).map fun x : ℕ => (2 * (x : ℤ) - 9) ^ 3).sum : ℤ) : ℝ) /
        (n : ℝ) ^ 2) atTop (𝓝 0)

def H4 : Prop :=
  Tendsto (fun n : ℕ =>
    ((∑ i ∈ Finset.range n,
      ((Nat.digits 10 (2 ^ i)).map fun x : ℕ => 5 * (2 * (x : ℤ) - 9) ^ 4 - 9669).sum : ℤ) : ℝ) /
        (n : ℝ) ^ 2) atTop (𝓝 0)

/-- On doubling a decimal numeral the incoming carry changes only the parity
of the output digit. The outgoing carry is the indicator of a digit at least
five. This also accounts for creation of a new leading digit. -/
lemma double_digits (F : ℕ → ℤ) (h0 : F 0 = 0)
    (hpair : ∀ x : Fin 10, ∀ c : Fin 2,
      F ((2 * x.val + c.val) % 10) = F (2 * x.val % 10) + F c.val)
    (n c : ℕ) (hc : c ≤ 1) :
    ((Nat.digits 10 (2 * n + c)).map F).sum =
      F c + ((Nat.digits 10 n).map fun x => F (2 * x % 10) + F (x / 5)).sum := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      interval_cases c
      · simp [h0]
      · simp
    have hx : n % 10 < 10 := Nat.mod_lt n (by decide)
    have hy : (2 * n + c) % 10 = (2 * (n % 10) + c) % 10 := by omega
    have hz : (2 * n + c) / 10 = 2 * (n / 10) + n % 10 / 5 := by omega
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show 2 * n + c ≠ 0 by omega),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, hy, hz]
    simp only [List.map_cons, List.sum_cons]
    rw [ih (n / 10) (by omega) (n % 10 / 5) (by omega)]
    have hs := hpair ⟨n % 10, hx⟩ ⟨c, by omega⟩
    change F ((2 * (n % 10) + c) % 10) = F (2 * (n % 10) % 10) + F c at hs
    rw [hs]
    abel

lemma map_sub_sum (l : List ℕ) (F G : ℕ → ℤ) :
    (l.map fun x => F x - G x).sum = (l.map F).sum - (l.map G).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

lemma telescope (F : ℕ → ℤ) (h0 : F 0 = 0)
    (hpair : ∀ x : Fin 10, ∀ k : Fin 2,
      F ((2 * x.val + k.val) % 10) = F (2 * x.val % 10) + F k.val)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, ((Nat.digits 10 (2 ^ i)).map
      fun x => F x - (F (2 * x % 10) + F (x / 5))).sum) =
      F 1 - ((Nat.digits 10 (2 ^ n)).map F).sum := by
  let T := fun i : ℕ => ((Nat.digits 10 (2 ^ i)).map F).sum
  have he : T 0 = F 1 := by simp [T]
  rw [← he]
  refine Eq.trans ?_ (Finset.sum_range_sub' T n)
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := double_digits F h0 hpair (2 ^ i) 0 (by decide)
  rw [add_zero, h0, zero_add, ← pow_succ'] at hi
  rw [map_sub_sum, ← hi]

/- An integer certificate for the change of basis. Four moments together
with five differences that telescope under doubling span all centered digit
weights. Clearing denominators gives the common factor 4608. -/
set_option maxHeartbeats 1600000 in
lemma moment_certificate (d : ℕ) (hd : d < 10) :
    ∃ (F : ℕ → ℤ) (a b c e : ℤ),
      F 0 = 0 ∧
      (∀ x : Fin 10, ∀ k : Fin 2,
        F ((2 * x.val + k.val) % 10) = F (2 * x.val % 10) + F k.val) ∧
      ∀ y : Fin 10, let x := y.val
        4608 * (if x = d then (9 : ℤ) else -1) =
          F x - (F (2 * x % 10) + F (x / 5)) +
          a * (2 * (x : ℤ) - 9) + b * ((2 * (x : ℤ) - 9) ^ 2 - 33) +
          c * (2 * (x : ℤ) - 9) ^ 3 + e * (5 * (2 * (x : ℤ) - 9) ^ 4 - 9669) := by
  interval_cases d
  · refine ⟨(fun x => ([0, -2720, 1760, -960, -6080, -8800, -6240, -8960, -4480, -7200] : List ℤ).getD x 0),
      2300, -580, -60, 2, ?_⟩
    decide
  · refine ⟨(fun x => ([0, 10320, -9840, 480, 12000, 22320, 6960, 17280, 4800, 15120] : List ℤ).getD x 0),
      -2430, 1350, 30, -3, ?_⟩
    decide
  · refine ⟨(fun x => ([0, -15120, 24240, 9120, 16800, 1680, 28560, 13440, 14400, -720] : List ℤ).getD x 0),
      -7290, 1350, 90, -3, ?_⟩
    decide
  · refine ⟨(fun x => ([0, 12720, -28560, -15840, -50400, -37680, -45360, -32640, -4800, 7920] : List ℤ).getD x 0),
      2430, -3470, -30, 7, ?_⟩
    decide
  · refine ⟨(fun x => ([0, -10320, 2160, -8160, 7200, -3120, -14640, -24960, -50880, -61200] : List ℤ).getD x 0),
      2430, 1350, -30, -3, ?_⟩
    decide
  · refine ⟨(fun x => ([0, 10320, 36240, 46560, 58080, 68400, 53040, 63360, 50880, 61200] : List ℤ).getD x 0),
      -2430, 1350, 30, -3, ?_⟩
    decide
  · refine ⟨(fun x => ([0, -12720, -40560, -53280, -45600, -58320, -23760, -36480, 4800, -7920] : List ℤ).getD x 0),
      -2430, -3470, 30, 7, ?_⟩
    decide
  · refine ⟨(fun x => ([0, 15120, 14160, 29280, 2400, 17520, 9840, 24960, -14400, 720] : List ℤ).getD x 0),
      7290, 1350, -90, -3, ?_⟩
    decide
  · refine ⟨(fun x => ([0, -10320, 2160, -8160, 7200, -3120, -14640, -24960, -4800, -15120] : List ℤ).getD x 0),
      2430, 1350, -30, -3, ?_⟩
    decide
  · refine ⟨(fun x => ([0, 2720, -1760, 960, -1600, 1120, 6240, 8960, 4480, 7200] : List ℤ).getD x 0),
      -2300, -580, 60, 2, ?_⟩
    decide

lemma digit_length_bounds (n : ℕ) :
    n < 4 * (Nat.digits 10 (2 ^ n)).length ∧
    (Nat.digits 10 (2 ^ n)).length ≤ n + 1 := by
  constructor
  · apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    rw [pow_mul]
    exact (Nat.lt_base_pow_length_digits (by decide : 1 < 10)).trans_le
      (Nat.pow_le_pow_left (by decide : 10 ≤ 2 ^ 4) _)
  · rw [Nat.digits_length_le_iff (by decide : 1 < 10)]
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 10) n).trans_lt
      ((pow_lt_pow_iff_right₀ (by decide : 1 < (10 : ℕ))).mpr (by omega))

lemma linear_error (u : ℕ → ℝ) (B : ℝ) (h : ∀ n, |u n| ≤ B * (n + 2 : ℝ)) :
    Tendsto (fun n : ℕ => u n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hu : Tendsto (fun n : ℕ => B * (n + 2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hh := (ht.add ((ht.mul ht).const_mul 2)).const_mul B
    simp only [mul_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hu
  simp only [Function.comp_apply, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  exact div_le_div_of_nonneg_right (h n) (sq_nonneg _)

lemma endpoint (F : ℕ → ℤ) :
    Tendsto (fun n : ℕ => ((F 1 - ((Nat.digits 10 (2 ^ n)).map F).sum : ℤ) : ℝ) /
      (n : ℝ) ^ 2) atTop (𝓝 0) := by
  let B : ℝ := ∑ i ∈ Finset.range 10, |(F i : ℝ)|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF (x : ℕ) (hx : x < 10) : |(F x : ℝ)| ≤ B :=
    Finset.single_le_sum (f := fun i => |(F i : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hx)
  have hL (l : List ℕ) (hl : ∀ x ∈ l, x < 10) :
      |((l.map F).sum : ℝ)| ≤ B * l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.cast_add, Nat.cast_add,
        Nat.cast_one]
      refine (abs_add_le _ _).trans ?_
      have hx := hF x (hl x List.mem_cons_self)
      have hs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      linarith
  apply linear_error _ B
  intro n
  rw [Int.cast_sub]
  refine (abs_sub _ _).trans ?_
  have hh := hL (Nat.digits 10 (2 ^ n)) (fun _ hx => Nat.digits_lt_base (by decide) hx)
  have hlen : ((Nat.digits 10 (2 ^ n)).length : ℝ) ≤ n + 1 := by
    exact_mod_cast (digit_length_bounds n).2
  linarith [hF 1 (by decide), mul_le_mul_of_nonneg_left hlen hB]

/-- Sum a pointwise certificate over the digits of the first n powers. -/
lemma sum_certificate (w F p q r s : ℕ → ℤ) (a b c e : ℤ)
    (h0 : F 0 = 0) (hpair : ∀ x : Fin 10, ∀ k : Fin 2,
      F ((2 * x.val + k.val) % 10) = F (2 * x.val % 10) + F k.val)
    (h : ∀ x < 10, 4608 * w x =
      F x - (F (2 * x % 10) + F (x / 5)) +
        a * p x + b * q x + c * r x + e * s x)
    (n : ℕ) :
    let S := fun f : ℕ → ℤ => ∑ i ∈ Finset.range n, ((Nat.digits 10 (2 ^ i)).map f).sum
    4608 * S w = F 1 - ((Nat.digits 10 (2 ^ n)).map F).sum +
      a * S p + b * S q + c * S r + e * S s := by
  dsimp only
  rw [← telescope F h0 hpair n]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← List.sum_map_mul_left, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun x hx =>
    h x (Nat.digits_lt_base (by decide) hx))

lemma moment_limit (w F p q r s : ℕ → ℤ) (a b c e : ℤ)
    (h0 : F 0 = 0) (hpair : ∀ x : Fin 10, ∀ k : Fin 2,
      F ((2 * x.val + k.val) % 10) = F (2 * x.val % 10) + F k.val)
    (h : ∀ x < 10, 4608 * w x =
      F x - (F (2 * x % 10) + F (x / 5)) +
        a * p x + b * q x + c * r x + e * s x) :
    let M := fun (f : ℕ → ℤ) (n : ℕ) =>
      ((∑ i ∈ Finset.range n, ((Nat.digits 10 (2 ^ i)).map f).sum : ℤ) : ℝ) /
        (n : ℝ) ^ 2
    Tendsto (M p) atTop (𝓝 0) → Tendsto (M q) atTop (𝓝 0) →
    Tendsto (M r) atTop (𝓝 0) → Tendsto (M s) atTop (𝓝 0) →
    Tendsto (M w) atTop (𝓝 0) := by
  intro M hp hq hr hs
  have hh := (((((endpoint F).add (hp.const_mul (a : ℝ))).add
    (hq.const_mul (b : ℝ))).add (hr.const_mul (c : ℝ))).add
      (hs.const_mul (e : ℝ))).div_const 4608
  simp only [mul_zero, add_zero, zero_div] at hh
  apply hh.congr
  intro n
  dsimp only [M]
  have he := congrArg (fun z : ℤ => (z : ℝ))
    (sum_certificate w F p q r s a b c e h0 hpair h n)
  dsimp only at he
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at he
  simp only [← mul_div_assoc, ← add_div]
  rw [← he]
  ring

open OMA.S_mo_460699

lemma split_at_power (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ (n : ℕ) (t : List ℕ), m ≤ n ∧ n ^ 2 ≤ 8 * N ∧
      t.length ≤ n + 1 ∧ (prefixA000455 N).length = N ∧
      prefixA000455 N =
        (List.range n).flatMap (fun i => (Nat.digits 10 (2 ^ i)).reverse) ++ t := by
  let f := fun i : ℕ => (Nat.digits 10 (2 ^ i)).reverse
  let l := fun i : ℕ => (List.range i).flatMap f
  have hstep (i : ℕ) : l (i + 1) = l i ++ f i := by simp [l, List.range_succ]
  have hlen (i : ℕ) : i ≤ (l i).length ∧ i ^ 2 ≤ 8 * (l i).length := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hstep, List.length_append, show (f i).length =
        (Nat.digits 10 (2 ^ i)).length by simp [f], add_sq]
      have hh := (digit_length_bounds i).1
      simp only [one_pow, mul_one]
      omega
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (l m).length] with N hN hm
  let P := fun i : ℕ => (l i).length ≤ N
  let n := Nat.findGreatest P N
  have hn : n ≤ N := Nat.findGreatest_le N
  have hmn : m ≤ n := le_of_not_gt fun h => Nat.findGreatest_is_greatest
    (P := P) (n := N) h hN hm
  have hlo : (l n).length ≤ N :=
    Nat.findGreatest_spec (P := P) hN hm
  have hhi : N ≤ (l (n + 1)).length := by
    by_cases he : n = N
    · exact (show N ≤ n + 1 by omega).trans (hlen (n + 1)).1
    · have h := Nat.findGreatest_is_greatest (P := P) (n := N)
        (show n < n + 1 by omega) (by omega)
      exact le_of_not_ge h
  have hcut : prefixA000455 N = (l (n + 1)).take N := by
    change (l (N + 1)).take N = _
    rw [show N + 1 = n + 1 + (N - n) by omega]
    unfold l
    rw [List.range_add, List.flatMap_append, List.take_append_of_le_length hhi]
  refine ⟨n, (f n).take (N - (l n).length), hmn, (hlen n).2.trans
    (Nat.mul_le_mul_left 8 hlo), ?_, ?_, ?_⟩
  · rw [List.length_take]
    exact (min_le_right _ _).trans (by simpa [f] using (digit_length_bounds n).2)
  · rw [hcut, List.length_take, min_eq_left hhi]
  · rw [hcut, hstep, List.take_append, List.take_of_length_le hlo]

lemma count_weight (d : ℕ) (l : List ℕ) :
    (l.map fun x => if x = d then (9 : ℤ) else -1).sum =
      10 * (l.count d : ℤ) - l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.count_cons, beq_iff_eq, ih]
    split <;> push_cast <;> ring

lemma whole_blocks (w : ℕ → ℤ) (n : ℕ) :
    (((List.range n).flatMap (fun i => (Nat.digits 10 (2 ^ i)).reverse)).map w).sum =
      ∑ i ∈ Finset.range n, ((Nat.digits 10 (2 ^ i)).map w).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.map_reverse, List.sum_append, List.sum_reverse,
      ih, Finset.sum_range_succ]

/-- A cut through a power affects only a linearly bounded number of digits,
whereas the length of the whole blocks has quadratic growth. -/
lemma to_prefix (d : ℕ)
    (h : Tendsto (fun n : ℕ => ((∑ i ∈ Finset.range n,
      ((Nat.digits 10 (2 ^ i)).map fun x => if x = d then (9 : ℤ) else -1).sum : ℤ) : ℝ) /
      (n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((prefixA000455 N).count d : ℝ) / N) atTop (𝓝 (1 / 10)) := by
  let w := fun x : ℕ => if x = d then (9 : ℤ) else -1
  let S := fun n => ∑ i ∈ Finset.range n, ((Nat.digits 10 (2 ^ i)).map w).sum
  have hr := linear_error (fun n => 9 * (n + 1 : ℝ)) 9 (by
    intro n
    rw [abs_of_nonneg (by positivity)]
    linarith)
  have hu : Tendsto (fun n : ℕ => (|(S n : ℝ)| + 9 * (n + 1 : ℝ)) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have hh := h.abs.add hr
    simp only [abs_zero, zero_add, abs_div, abs_pow, Nat.abs_cast, ← add_div] at hh
    exact hh
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds hε))
  filter_upwards [split_at_power (m + 1), eventually_gt_atTop (0 : ℕ)] with N hsplit hN
  obtain ⟨n, t, hn, hsq, ht, hlen, heq⟩ := hsplit
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsmall : |(S n : ℝ)| + 9 * (n + 1 : ℝ) < ε * n ^ 2 :=
    (div_lt_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mp (hm n (by omega))
  have hweight : 10 * ((prefixA000455 N).count d : ℤ) - N =
      S n + (10 * (t.count d : ℤ) - t.length) := by
    have hw := count_weight d (prefixA000455 N)
    rw [hlen, heq, List.map_append, List.sum_append, whole_blocks, count_weight] at hw
    rw [heq]
    exact hw.symm
  have hweight' : 10 * ((prefixA000455 N).count d : ℝ) - N =
      (S n : ℝ) + (10 * (t.count d : ℝ) - t.length) := by exact_mod_cast hweight
  have hc : (t.count d : ℝ) ≤ t.length := by exact_mod_cast List.count_le_length
  have ht' : (t.length : ℝ) ≤ n + 1 := by exact_mod_cast ht
  have htiny : |10 * (t.count d : ℝ) - t.length| ≤ 9 * (n + 1 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (t.count d : ℝ) by positivity]
  have hsq' : (n : ℝ) ^ 2 ≤ 8 * N := by exact_mod_cast hsq
  rw [Real.dist_eq, show ((prefixA000455 N).count d : ℝ) / N - 1 / 10 =
      (10 * ((prefixA000455 N).count d : ℝ) - N) / (10 * N) by field_simp,
    abs_div, abs_of_pos (by positivity : 0 < 10 * (N : ℝ)), div_lt_iff₀ (by positivity),
    hweight']
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  linarith [mul_le_mul_of_nonneg_left hsq' hε.le, mul_pos hε hN']

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_460699.main := by
  intro h₁ h₂ h₃ h₄ d hd
  obtain ⟨F, a, b, c, e, h0, hp, h⟩ := moment_certificate d hd
  apply to_prefix d
  exact moment_limit (fun x => if x = d then (9 : ℤ) else -1) F
    (fun x => 2 * (x : ℤ) - 9) (fun x => (2 * (x : ℤ) - 9) ^ 2 - 33)
    (fun x => (2 * (x : ℤ) - 9) ^ 3) (fun x => 5 * (2 * (x : ℤ) - 9) ^ 4 - 9669)
    a b c e h0 hp (fun x hx => h ⟨x, hx⟩) h₁ h₂ h₃ h₄

end OMA.R_mo_460699_R1
