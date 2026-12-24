import OMAReductions.R_OeisA38098_conjecture2_R2
import Mathlib

/-!
Step OeisA38098.conjecture2.R2.H2: hypothesis H2 of reduction OeisA38098.conjecture2.R2.
Credit: @RGerhardt-Pressmind

Claim: `pi (15648 ^ 2) / 15648 ^ 2` is smaller than `pi (m ^ 2) / m ^ 2` for `2 ≤ m ≤ 15646` (`pi` counts the primes up to its argument).

The proof counts the primes up to `15648 ^ 2 = 244859904` inside the kernel, one range `lo ≤ m < hi` at a
time. The numbers above `lo ^ 2` up to `hi ^ 2` are one packed bit vector. For each `d` of a list `PL`
containing all primes up to `15648`, the positions of the multiples of `d` form the bit mask
`2 ^ (d * c + a) / (2 ^ d - 1) = 2 ^ a * (1 + 2 ^ d + ... + 2 ^ (d * (c - 1)))` (`mask`, `geo_div`); the
masks are combined with `|||` (`sieve`). A bit is set iff the number is not prime: a composite number
`n ≤ hi ^ 2` has a prime factor at most `hi`, and the ranges are chosen with `hi ≤ lo ^ 2`, so no prime is
a proper multiple. The set bits of the slice belonging to `(m ^ 2, (m + 1) ^ 2]` are counted by adding
neighbouring fields of 1, 2, 4, ... bits (`pop`, with the verified field lemma `up1_spec`). Starting from
the number `c` of primes up to `lo ^ 2`, the check `segOK lo hi c c'` adds these counts, checks the claim
`13413353 * m ^ 2 < pi (m ^ 2) * 15648 ^ 2` at every `m` of the range and that the count reaches `c'` at
`hi ^ 2` (`U hi c'`). The last range gives `pi (15648 ^ 2) = 13413353`.

The checks are definitions, so that the kernel checks them one after the other and the memory of one check
is released before the next; the ranges are small enough for each check to stay small.
-/

namespace OMA.A38098


/-- `ones w m = 1 + 2^w + ... + 2^(w(m-1))`. -/
def ones (w m : ℕ) : ℕ := (2 ^ (w * m) - 1) / (2 ^ w - 1)

/-- Trusted: combine neighbouring fields of `h` bits into fields of `2 * h` bits, `lo + D * hi`. -/
def up1 (h m D P : ℕ) : ℕ :=
  let E := P &&& ((2 ^ h - 1) * ones (2 * h) m)
  E + D * ((P - E) >>> h)

/-- The `m` least significant base-`B` digits of `X`. -/
def chunks (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, X => (X % B) :: chunks B m (X / B)

@[simp] theorem chunks_length (B m X : ℕ) : (chunks B m X).length = m := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih => simp [chunks, ih]

theorem chunks_lt {B : ℕ} (hB : 0 < B) : ∀ (m X x : ℕ), x ∈ chunks B m X → x < B := by
  intro m
  induction m with
  | zero => intro X x hx; simp [chunks] at hx
  | succ m ih =>
    intro X x hx
    simp only [chunks, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ hB
    · exact ih _ _ hx

theorem ofDigits_chunks (B : ℕ) : ∀ (m X : ℕ), Nat.ofDigits B (chunks B m X) = X % B ^ m := by
  intro m
  induction m with
  | zero => intro X; simp [chunks, Nat.mod_one]
  | succ m ih =>
    intro X
    rw [chunks, Nat.ofDigits_cons, ih, pow_succ', Nat.mod_mul]

theorem ofDigits_chunks_of_lt {B m X : ℕ} (h : X < B ^ m) :
    Nat.ofDigits B (chunks B m X) = X := by
  rw [ofDigits_chunks, Nat.mod_eq_of_lt h]

theorem chunks_ofDigits {B : ℕ} : ∀ (l : List ℕ), (∀ x ∈ l, x < B) →
    chunks B l.length (Nat.ofDigits B l) = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have ha : a < B := h a (by simp)
    have hl : ∀ x ∈ l, x < B := fun x hx => h x (by simp [hx])
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) ha
    simp only [List.length_cons, chunks, Nat.ofDigits_cons]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt ha, zero_add, ih hl]

theorem chunks_ofDigits' {B m : ℕ} (l : List ℕ) (hm : l.length = m) (h : ∀ x ∈ l, x < B) :
    chunks B m (Nat.ofDigits B l) = l := by
  subst hm; exact chunks_ofDigits l h

theorem ofDigits_map_add (B : ℕ) (f g : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits B (l.map fun u => f u + g u) =
      Nat.ofDigits B (l.map f) + Nat.ofDigits B (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih]
    ring

theorem ofDigits_map_mul (B c : ℕ) (f : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits B (l.map fun u => c * f u) = c * Nat.ofDigits B (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih]
    ring

theorem ofDigits_replicate_one (B m : ℕ) :
    Nat.ofDigits B (List.replicate m 1) = ∑ k ∈ Finset.range m, B ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ, mul_comm, add_comm]

theorem ones_eq (w m : ℕ) (hw : 0 < w) : ones w m = Nat.ofDigits (2 ^ w) (List.replicate m 1) := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [ofDigits_replicate_one, Nat.geomSum_eq h2, ones, pow_mul]

theorem mul_ones_eq (w m c : ℕ) (hw : 0 < w) :
    c * ones w m = Nat.ofDigits (2 ^ w) (List.replicate m c) := by
  rw [ones_eq w m hw]
  have := ofDigits_map_mul (2 ^ w) c (fun u => u) (List.replicate m 1)
  simpa [List.map_replicate] using this.symm

theorem chunks_mul_ones (w m c : ℕ) (hw : 0 < w) (hc : c < 2 ^ w) :
    chunks (2 ^ w) m (c * ones w m) = List.replicate m c := by
  rw [mul_ones_eq w m c hw]
  exact chunks_ofDigits' _ (by simp) (by intro x hx; rw [List.eq_of_mem_replicate hx]; exact hc)

theorem chunks_and (w : ℕ) : ∀ (m X Y : ℕ), chunks (2 ^ w) m (X &&& Y) =
    List.zipWith (· &&& ·) (chunks (2 ^ w) m X) (chunks (2 ^ w) m Y) := by
  intro m
  induction m with
  | zero => intro X Y; rfl
  | succ m ih =>
    intro X Y
    simp only [chunks, List.zipWith_cons_cons, Nat.and_mod_two_pow, Nat.and_div_two_pow, ih]

theorem zipWith_replicate (f : ℕ → ℕ → ℕ) (c : ℕ) : ∀ (l : List ℕ),
    List.zipWith f l (List.replicate l.length c) = l.map (fun x => f x c) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

theorem chunks_and_const (w m c X : ℕ) (hw : 0 < w) (hc : c < 2 ^ w) :
    chunks (2 ^ w) m (X &&& (c * ones w m)) = (chunks (2 ^ w) m X).map (fun x => x &&& c) := by
  rw [chunks_and, chunks_mul_ones w m c hw hc]
  have := zipWith_replicate (· &&& ·) c (chunks (2 ^ w) m X)
  simpa using this

theorem chunks_sq (b : ℕ) : ∀ (m X : ℕ), chunks b (2 * m) X =
    (chunks (b * b) m X).flatMap (fun v => [v % b, v / b]) := by
  intro m
  induction m with
  | zero => intro X; rfl
  | succ m ih =>
    intro X
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring]
    simp only [chunks, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [ih, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]

theorem ofDigits_flatMap_pair (D : ℕ) (f g : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits D (l.flatMap fun v => [f v, g v]) =
      Nat.ofDigits (D * D) (l.map fun v => f v + D * g v) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      Nat.ofDigits_cons, ih]
    ring

/-- The combination step as a digit list. -/
theorem up1_eq (h m D P : ℕ) (hh : 0 < h) (hP : P < (2 ^ (2 * h)) ^ m) :
    up1 h m D P = Nat.ofDigits (2 ^ (2 * h))
      ((chunks (2 ^ (2 * h)) m P).map fun u => u % 2 ^ h + D * (u / 2 ^ h)) := by
  have h2 : 0 < 2 * h := by omega
  have hb : 0 < 2 ^ h := by positivity
  have hc : 2 ^ h - 1 < 2 ^ (2 * h) := by
    have : 2 ^ h ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set l := chunks (2 ^ (2 * h)) m P with hl
  have hEl : chunks (2 ^ (2 * h)) m (P &&& ((2 ^ h - 1) * ones (2 * h) m)) =
      l.map (fun x => x % 2 ^ h) := by
    rw [chunks_and_const (2 * h) m (2 ^ h - 1) P h2 hc]
    simp [hl, Nat.and_two_pow_sub_one_eq_mod]
  have hElt : P &&& ((2 ^ h - 1) * ones (2 * h) m) < (2 ^ (2 * h)) ^ m :=
    lt_of_le_of_lt Nat.and_le_left hP
  have hE : P &&& ((2 ^ h - 1) * ones (2 * h) m) =
      Nat.ofDigits (2 ^ (2 * h)) (l.map (fun x => x % 2 ^ h)) := by
    rw [← hEl, ofDigits_chunks_of_lt hElt]
  have hPl : P = Nat.ofDigits (2 ^ (2 * h)) (l.map fun u => u % 2 ^ h + 2 ^ h * (u / 2 ^ h)) := by
    have : (l.map fun u => u % 2 ^ h + 2 ^ h * (u / 2 ^ h)) = l := by
      simp [Nat.mod_add_div]
    rw [this, hl, ofDigits_chunks_of_lt hP]
  have hPE : P - (P &&& ((2 ^ h - 1) * ones (2 * h) m)) =
      2 ^ h * Nat.ofDigits (2 ^ (2 * h)) (l.map fun u => u / 2 ^ h) := by
    rw [hE]
    conv_lhs => rw [hPl]
    rw [ofDigits_map_add, ofDigits_map_mul]
    omega
  unfold up1
  simp only []
  rw [hPE, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ hb, hE, ofDigits_map_add,
    ofDigits_map_mul]

theorem up1_spec (h m D P : ℕ) (hh : 0 < h) (hD : D < 2 ^ h) (hP : P < (2 ^ (2 * h)) ^ m) :
    up1 h m D P < (2 ^ (2 * h)) ^ m ∧
    Nat.ofDigits (D * D) (chunks (2 ^ (2 * h)) m (up1 h m D P)) =
      Nat.ofDigits D (chunks (2 ^ h) (2 * m) P) := by
  have hb : 0 < 2 ^ h := by positivity
  have hBB : (2 : ℕ) ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [two_mul, pow_add]
  have hB1 : 1 < 2 ^ (2 * h) := Nat.one_lt_two_pow (by omega)
  set l := chunks (2 ^ (2 * h)) m P with hl
  have hlt : ∀ x ∈ l.map (fun u => u % 2 ^ h + D * (u / 2 ^ h)), x < 2 ^ (2 * h) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have hu' : u < 2 ^ h * 2 ^ h := by
      rw [← hBB]; exact chunks_lt (by positivity) m P u hu
    have h1 : u % 2 ^ h < 2 ^ h := Nat.mod_lt _ hb
    have h2 : u / 2 ^ h < 2 ^ h := Nat.div_lt_of_lt_mul hu'
    rw [hBB]
    nlinarith [Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.lt_succ_of_le (Nat.le_sub_one_of_lt hD)))
      (Nat.le_sub_one_of_lt h2), Nat.sub_add_cancel hb]
  have hlen : (l.map (fun u => u % 2 ^ h + D * (u / 2 ^ h))).length = m := by simp [hl]
  rw [up1_eq h m D P hh hP]
  refine ⟨?_, ?_⟩
  · have := Nat.ofDigits_lt_base_pow_length hB1 hlt
    rwa [hlen] at this
  · rw [chunks_ofDigits' _ hlen hlt, ← ofDigits_flatMap_pair, hl, hBB, ← chunks_sq]


/-- Sum of the base `2 ^ h` digits of `x`, by combining neighbouring fields `j` times. -/
def popL : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | j + 1, h, x => popL j (2 * h) (up1 h (2 ^ j) 1 x)

theorem popL_spec : ∀ (j h x : ℕ), 0 < h → x < (2 ^ h) ^ 2 ^ j →
    popL j h x = Nat.ofDigits 1 (chunks (2 ^ h) (2 ^ j) x) := by
  intro j
  induction j with
  | zero =>
    intro h x _ hx
    simp only [pow_zero, pow_one] at hx
    simp [popL, chunks, Nat.mod_eq_of_lt hx]
  | succ j ih =>
    intro h x hh hx
    have hx' : x < (2 ^ (2 * h)) ^ 2 ^ j := by
      rw [← pow_mul] at hx ⊢
      rw [show 2 * h * 2 ^ j = h * 2 ^ (j + 1) by ring]
      exact hx
    have hD : 1 < 2 ^ h := Nat.one_lt_two_pow (by omega)
    obtain ⟨h1, h2⟩ := up1_spec h (2 ^ j) 1 x hh hD hx'
    rw [popL, ih (2 * h) _ (by omega) h1]
    rw [Nat.mul_one] at h2
    rw [h2, show 2 * 2 ^ j = 2 ^ (j + 1) by ring]

theorem chunks_two_sum : ∀ (n x : ℕ), Nat.ofDigits 1 (chunks 2 n x) =
    ((Finset.range n).filter (fun i => x.testBit i = true)).card := by
  intro n
  induction n with
  | zero => intro x; simp [chunks]
  | succ n ih =>
    intro x
    rw [chunks, Nat.ofDigits_cons, ih, Finset.card_filter, Finset.card_filter,
      Finset.sum_range_succ']
    have h0 : (if x.testBit 0 = true then 1 else 0) = x % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [h0]
    simp only [Nat.testBit_succ, Nat.cast_one, one_mul]
    omega

/-- The number of set bits among the lowest `2 ^ k` bits. -/
def pop (k x : ℕ) : ℕ := popL k 1 x

theorem pop_spec (k x : ℕ) (hx : x < 2 ^ 2 ^ k) :
    pop k x = ((Finset.range (2 ^ k)).filter (fun i => x.testBit i = true)).card := by
  have h := popL_spec k 1 x (by norm_num) (by simpa using hx)
  rw [pop, h, pow_one]
  exact chunks_two_sum _ _

theorem gs_lt (d : ℕ) (hd : 0 < d) : ∀ c, ∑ j ∈ Finset.range c, 2 ^ (d * j) < 2 ^ (d * c) := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ]
    calc ∑ j ∈ Finset.range c, 2 ^ (d * j) + 2 ^ (d * c) < 2 ^ (d * c) + 2 ^ (d * c) := by omega
      _ = 2 ^ (d * c + 1) := by ring
      _ ≤ 2 ^ (d * (c + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem gs_testBit (d : ℕ) (hd : 0 < d) : ∀ (c i : ℕ),
    (∑ j ∈ Finset.range c, 2 ^ (d * j)).testBit i = decide (d ∣ i ∧ i / d < c) := by
  intro c
  induction c with
  | zero => intro i; simp
  | succ c ih =>
    intro i
    rw [Finset.sum_range_succ, add_comm]
    have hlt := gs_lt d hd c
    rcases lt_trichotomy i (d * c) with h | h | h
    · rw [Nat.testBit_two_pow_add_gt h, ih]
      have h1 : i / d < c := Nat.div_lt_of_lt_mul h
      have h2 : i / d < c + 1 := by omega
      simp [h1, h2]
    · subst h
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
      simp [Nat.mul_div_cancel_left c hd]
    · have h1 : 2 ^ (d * c) + ∑ j ∈ Finset.range c, 2 ^ (d * j) < 2 ^ i := by
        calc 2 ^ (d * c) + ∑ j ∈ Finset.range c, 2 ^ (d * j) < 2 ^ (d * c) + 2 ^ (d * c) := by omega
          _ = 2 ^ (d * c + 1) := by ring
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [Nat.testBit_lt_two_pow h1]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨t, rfl⟩, hq⟩
      rw [Nat.mul_div_cancel_left t hd] at hq
      have h2 : d * t ≤ d * c := Nat.mul_le_mul_left d (Nat.lt_succ_iff.mp hq)
      omega

/-- `2 ^ (d * c + a) / (2 ^ d - 1)` has the bits `a, a + d, ..., a + d * (c - 1)`. -/
theorem geo_div (d c a : ℕ) (hd : 2 ≤ d) (ha : a < d) :
    2 ^ (d * c + a) / (2 ^ d - 1) = (∑ j ∈ Finset.range c, 2 ^ (d * j)) <<< a := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hg := geom_sum_mul_add (2 ^ d - 1) c
  rw [Nat.sub_add_cancel h1] at hg
  simp only [← pow_mul] at hg
  have hlt : 2 ^ a < 2 ^ d - 1 := by
    have h2 : 2 ^ a ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h4 : 2 ^ 1 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [Nat.shiftLeft_eq, pow_add, ← hg,
    show ((∑ j ∈ Finset.range c, 2 ^ (d * j)) * (2 ^ d - 1) + 1) * 2 ^ a =
      2 ^ a + (∑ j ∈ Finset.range c, 2 ^ (d * j)) * 2 ^ a * (2 ^ d - 1) by ring,
    Nat.add_mul_div_right _ _ (lt_of_le_of_lt (Nat.zero_le _) hlt), Nat.div_eq_of_lt hlt, zero_add]

/-- Bit `i` is set iff `d ∣ s + i`, for `i < W`. -/
def mask (W s d : ℕ) : ℕ := 2 ^ (d * (W / d + 1) + (d - s % d) % d) / (2 ^ d - 1)

theorem mask_testBit (W s d i : ℕ) (hd : 2 ≤ d) (hi : i < W) :
    (mask W s d).testBit i = decide (d ∣ s + i) := by
  have hsa : d ∣ s + (d - s % d) % d := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
    rcases Nat.eq_zero_or_pos (s % d) with h0 | h0
    · rw [h0]
      simp
    · have h1 : s % d < d := Nat.mod_lt _ (by omega)
      rw [Nat.mod_eq_of_lt (show d - s % d < d by omega), show s % d + (d - s % d) = d by omega,
        Nat.mod_self]
  have ha : (d - s % d) % d < d := Nat.mod_lt _ (by omega)
  unfold mask
  rw [geo_div d _ _ hd ha, Nat.testBit_shiftLeft, gs_testBit d (by omega)]
  generalize (d - s % d) % d = a at hsa ha
  by_cases hai : a ≤ i
  · have hq : (i - a) / d < W / d + 1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    have e : s + i = (s + a) + (i - a) := by omega
    have hiff : d ∣ i - a ↔ d ∣ s + i := by
      rw [e]
      exact (Nat.dvd_add_right hsa).symm
    simp [hai, hq, hiff]
  · have hnd : ¬ d ∣ s + i := by
      intro hdv
      have h1 : d ∣ (s + a) - (s + i) := Nat.dvd_sub hsa hdv
      rw [show (s + a) - (s + i) = a - i by omega] at h1
      have h2 := Nat.le_of_dvd (by omega) h1
      omega
    simp [hai, hnd]

/-- Bit `i` is set iff some `d` of the list divides `s + i`, for `i < W`. -/
def sieve (W s : ℕ) (L : List ℕ) : ℕ := L.foldl (fun acc d => acc ||| mask W s d) 0

theorem foldl_or_testBit (g : ℕ → ℕ) (i : ℕ) : ∀ (L : List ℕ) (z : ℕ),
    (L.foldl (fun acc d => acc ||| g d) z).testBit i =
      (z.testBit i || L.any (fun d => (g d).testBit i)) := by
  intro L
  induction L with
  | nil => intro z; simp
  | cons a L ih =>
    intro z
    rw [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem sieve_testBit (W s : ℕ) (L : List ℕ) (i : ℕ) (hi : i < W) (hL : ∀ d ∈ L, 2 ≤ d) :
    (sieve W s L).testBit i = true ↔ ∃ d ∈ L, d ∣ s + i := by
  unfold sieve
  rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨d, hd, h⟩
    rw [mask_testBit W s d i (hL d hd) hi, decide_eq_true_eq] at h
    exact ⟨d, hd, h⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨d, hd, ?_⟩
    rw [mask_testBit W s d i (hL d hd) hi, decide_eq_true_eq]
    exact h

/-- A list of numbers containing all primes up to `15648`. -/
def PL : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
  809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
  937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
  1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
  2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377,
  2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
  2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
  2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861,
  2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
  3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
  3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301,
  3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541,
  3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671,
  3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797,
  3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
  3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
  4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211,
  4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337,
  4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481,
  4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
  4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751,
  4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909,
  4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011,
  5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167,
  5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309,
  5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
  5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573,
  5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711,
  5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849,
  5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007,
  6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133,
  6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271,
  6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379,
  6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563,
  6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701,
  6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833,
  6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971,
  6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121,
  7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253,
  7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457,
  7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
  7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691,
  7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853,
  7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009,
  8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161,
  8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291,
  8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443,
  8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609,
  8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731,
  8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861,
  8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011,
  9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161,
  9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311,
  9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433,
  9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587,
  9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733,
  9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857,
  9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009,
  10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141,
  10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267,
  10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391,
  10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529,
  10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663,
  10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799,
  10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939,
  10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083,
  11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213,
  11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351,
  11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489,
  11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633,
  11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789,
  11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909,
  11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037,
  12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157,
  12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281,
  12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421,
  12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539,
  12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647,
  12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791,
  12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919,
  12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037,
  13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171,
  13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313,
  13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457,
  13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613,
  13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721,
  13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859,
  13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997,
  13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149,
  14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321,
  14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437,
  14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561,
  14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713,
  14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813,
  14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939,
  14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091,
  15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227,
  15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329,
  15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451,
  15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601,
  15607, 15619, 15629, 15641, 15643, 15647]

/-- The list `PL` consists of numbers between `2` and `15648`, and every number from `2` to `15648` is in
the list or a multiple of one of its first 30 entries. -/
def plOK : Bool :=
  PL.all (fun d => decide (2 ≤ d) && decide (d ≤ 15648)) &&
  Nat.beq ((PL.foldl (fun acc p => acc ||| 1 <<< p) 0 ||| sieve 15649 0 (PL.take 30) ||| 3) % 2 ^ 15649)
    (2 ^ 15649 - 1)

theorem plOK_true : plOK = true := by decide +kernel

theorem pl_range {d : ℕ} (hd : d ∈ PL) : 2 ≤ d ∧ d ≤ 15648 := by
  have h := plOK_true
  unfold plOK at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 d hd
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
  exact h1

theorem pl_complete {p : ℕ} (hp : p.Prime) (hle : p ≤ 15648) : p ∈ PL := by
  have h := plOK_true
  unfold plOK at h
  rw [Bool.and_eq_true] at h
  have hp2 := hp.two_le
  have h1 := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h.2)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or] at h1
  have h3 : (3 : ℕ).testBit p = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hp2))
  rw [h3, Bool.or_false, show decide (p < 15649) = true by simp; omega, Bool.true_and,
    Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true] at h1
    obtain ⟨q, hq, h2⟩ := h1
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h2
    rw [← h2]
    exact hq
  · rw [sieve_testBit _ _ _ _ (by omega) (fun d hd => (pl_range (List.mem_of_mem_take hd)).1),
      zero_add] at h1
    obtain ⟨e, he, h2⟩ := h1
    have he2 := (pl_range (List.mem_of_mem_take he)).1
    rcases (Nat.dvd_prime hp).mp h2 with h3 | h3
    · omega
    · rw [← h3]
      exact List.mem_of_mem_take he


theorem sq_le_sq {a b : ℕ} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h 2

/-- The sieve marks exactly the numbers that are not prime. -/
theorem sieve_prime (lo hi n : ℕ) (h2 : hi ≤ lo ^ 2) (hhi : hi ≤ 15648)
    (hn1 : lo ^ 2 + 1 ≤ n) (hn2 : n ≤ hi ^ 2) :
    (sieve (hi ^ 2 - lo ^ 2) (lo ^ 2 + 1) (PL.filter (fun d => decide (d ≤ hi)))).testBit
      (n - (lo ^ 2 + 1)) = true ↔ ¬ n.Prime := by
  have hL : ∀ d ∈ PL.filter (fun d => decide (d ≤ hi)), 2 ≤ d :=
    fun d hd => (pl_range (List.mem_filter.mp hd).1).1
  rw [sieve_testBit _ _ _ _ (by omega) hL, show lo ^ 2 + 1 + (n - (lo ^ 2 + 1)) = n by omega]
  constructor
  · rintro ⟨d, hd, hdv⟩ hp
    rw [List.mem_filter, decide_eq_true_eq] at hd
    have hr := pl_range hd.1
    rcases (Nat.dvd_prime hp).mp hdv with h3 | h3 <;> omega
  · intro hnp
    have hn0 : 0 < n := by omega
    have hn' : n ≠ 1 := by
      rintro rfl
      have hlo0 : lo ^ 2 = 0 := by omega
      have hhi0 : hi = 0 := by omega
      subst hhi0
      norm_num at hn2
    have hpp := Nat.minFac_prime hn'
    have hsq := Nat.minFac_sq_le_self hn0 hnp
    have hle : n.minFac ≤ hi := by
      by_contra hc
      rw [not_le] at hc
      have := Nat.pow_lt_pow_left hc (by norm_num : (2 : ℕ) ≠ 0)
      omega
    exact ⟨n.minFac, List.mem_filter.mpr ⟨pl_complete hpp (by omega), by simpa using hle⟩,
      Nat.minFac_dvd n⟩

/-- The number of primes in `(m ^ 2, (m + 1) ^ 2]` according to the sieve `S` of the numbers above
`lo ^ 2`. -/
def cnt (S lo m : ℕ) : ℕ := 2 * m + 1 - pop 15 ((S >>> (m ^ 2 - lo ^ 2)) % 2 ^ (2 * m + 1))

theorem cnt_spec (lo hi m : ℕ) (h2 : hi ≤ lo ^ 2) (hhi : hi ≤ 15648) (hm1 : lo ≤ m) (hm2 : m < hi) :
    cnt (sieve (hi ^ 2 - lo ^ 2) (lo ^ 2 + 1) (PL.filter (fun d => decide (d ≤ hi)))) lo m =
      Nat.count (fun k => Nat.Prime (m ^ 2 + 1 + k)) (2 * m + 1) := by
  set S := sieve (hi ^ 2 - lo ^ 2) (lo ^ 2 + 1) (PL.filter (fun d => decide (d ≤ hi))) with hS
  have hlo : lo ^ 2 ≤ m ^ 2 := sq_le_sq hm1
  have hmh : (m + 1) ^ 2 ≤ hi ^ 2 := sq_le_sq (by omega)
  have hb1 : ∀ i, lo ^ 2 + 1 ≤ m ^ 2 + 1 + i := fun i => by omega
  have hb2 : ∀ i, i < 2 * m + 1 → m ^ 2 + 1 + i ≤ hi ^ 2 := fun i hi1 => by
    have e : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega
  have hb3 : ∀ i, m ^ 2 - lo ^ 2 + i = m ^ 2 + 1 + i - (lo ^ 2 + 1) := fun i => by omega
  have hlen : 2 * m + 1 ≤ 2 ^ 15 := by
    have : (2 : ℕ) ^ 15 = 32768 := by norm_num
    omega
  have hx : (S >>> (m ^ 2 - lo ^ 2)) % 2 ^ (2 * m + 1) < 2 ^ 2 ^ 15 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hlen)
  have hset : (Finset.range (2 ^ 15)).filter
      (fun i => ((S >>> (m ^ 2 - lo ^ 2)) % 2 ^ (2 * m + 1)).testBit i = true) =
      (Finset.range (2 * m + 1)).filter (fun k => ¬ Nat.Prime (m ^ 2 + 1 + k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
    rw [hb3 i]
    constructor
    · rintro ⟨-, hi1, hb⟩
      exact ⟨hi1, (sieve_prime lo hi (m ^ 2 + 1 + i) h2 hhi (hb1 i) (hb2 i hi1)).mp hb⟩
    · rintro ⟨hi1, hnp⟩
      exact ⟨lt_of_lt_of_le hi1 hlen, hi1,
        (sieve_prime lo hi (m ^ 2 + 1 + i) h2 hhi (hb1 i) (hb2 i hi1)).mpr hnp⟩
  unfold cnt
  rw [pop_spec 15 _ hx, hset, Nat.count_eq_card_filter_range]
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * m + 1))
    (fun k => Nat.Prime (m ^ 2 + 1 + k))
  rw [Finset.card_range] at hsum
  omega

theorem pi_succ (m : ℕ) : ((m + 1) ^ 2).primeCounting =
    (m ^ 2).primeCounting + Nat.count (fun k => Nat.Prime (m ^ 2 + 1 + k)) (2 * m + 1) := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [show (m + 1) ^ 2 + 1 = (m ^ 2 + 1) + (2 * m + 1) by ring, Nat.count_add]

/-- From the number `c` of primes up to `m ^ 2`, check the claim at `t` values `m, m + 1, ...` and that
the number of primes up to `(m + t) ^ 2` is `c'`. -/
def segLoop (S lo c' : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, c => Nat.beq c c'
  | t + 1, m, c => (decide (15646 < m) || decide (13413353 * m ^ 2 < c * 15648 ^ 2)) &&
      segLoop S lo c' t (m + 1) (c + cnt S lo m)

theorem segLoop_spec (S lo c' hi : ℕ) (hS : ∀ m, lo ≤ m → m < hi →
      cnt S lo m = Nat.count (fun k => Nat.Prime (m ^ 2 + 1 + k)) (2 * m + 1)) :
    ∀ t m c, segLoop S lo c' t m c = true → lo ≤ m → m + t ≤ hi → (m ^ 2).primeCounting = c →
      ((m + t) ^ 2).primeCounting = c' ∧ ∀ k, m ≤ k → k < m + t → k ≤ 15646 →
        13413353 * k ^ 2 < (k ^ 2).primeCounting * 15648 ^ 2 := by
  intro t
  induction t with
  | zero =>
    intro m c h _ _ hc
    rw [segLoop] at h
    exact ⟨by rw [← Nat.eq_of_beq_eq_true h]; exact hc, fun k h1 h2 => by omega⟩
  | succ t ih =>
    intro m c h h1 h2 hc
    rw [segLoop, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨e, hall⟩ := ih (m + 1) _ h.2 (by omega) (by omega)
      (by rw [pi_succ, hc, hS m h1 (by omega)])
    refine ⟨by rw [show m + (t + 1) = m + 1 + t by omega]; exact e, fun k h3 h4 h5 => ?_⟩
    rcases Nat.eq_or_lt_of_le h3 with h6 | h6
    · subst h6
      rcases h.1 with h7 | h7
      · omega
      · rw [hc]
        exact h7
    · exact hall k h6 (by omega) h5

/-- The claim below `n` and the number `c` of primes up to `n ^ 2`. -/
abbrev U (n c : ℕ) : Prop := (n ^ 2).primeCounting = c ∧
  ∀ m, 2 ≤ m → m < n → m ≤ 15646 → 13413353 * m ^ 2 < (m ^ 2).primeCounting * 15648 ^ 2

/-- The check of the range `lo ≤ m < hi`, from `c` primes up to `lo ^ 2` to `c'` primes up to `hi ^ 2`. -/
def segOK (lo hi c c' : ℕ) : Bool :=
  decide (lo ≤ hi ∧ hi ≤ lo ^ 2 ∧ hi ≤ 15648) &&
  segLoop (sieve (hi ^ 2 - lo ^ 2) (lo ^ 2 + 1) (PL.filter (fun d => decide (d ≤ hi)))) lo c' (hi - lo) lo c

theorem st {lo hi c c' : ℕ} (h : U lo c) (hs : segOK lo hi c c' = true := by decide +kernel) :
    U hi c' := by
  unfold segOK at hs
  rw [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨hlh, h2, hhi⟩, hloop⟩ := hs
  obtain ⟨e, hall⟩ := segLoop_spec _ lo c' hi (fun m hm1 hm2 => cnt_spec lo hi m h2 hhi hm1 hm2)
    (hi - lo) lo c hloop le_rfl (by omega) h.1
  rw [show lo + (hi - lo) = hi by omega] at e hall
  exact ⟨e, fun m h1 h2 h3 => if hm : m < lo then h.2 m h1 hm h3 else hall m (by omega) h2 h3⟩

def a0 : U 2 2 := ⟨by decide +kernel, by intros; omega⟩

def a1 : U 4 6 := st a0

def a2 : U 16 54 := st a1

def a3 : U 256 6542 := st a2

def a4 : U 988 76806 := st a3

def a5 : U 1408 147705 := st a4

def a6 : U 1714 212653 := st a5

def a7 : U 1962 273287 := st a6

def a8 : U 2171 329821 := st a7

def a9 : U 2354 383443 := st a8

def a10 : U 2518 434652 := st a9

def a11 : U 2667 483852 := st a10

def a12 : U 2802 530410 := st a11

def a13 : U 2928 575743 := st a12

def a14 : U 3046 619806 := st a13

def a15 : U 3157 662552 := st a14

def a16 : U 3262 704296 := st a15

def a17 : U 3361 744790 := st a16

def a18 : U 3456 784612 := st a17

def a19 : U 3546 823203 := st a18

def a20 : U 3632 860865 := st a19

def a21 : U 3715 898001 := st a20

def a22 : U 3795 934560 := st a21

def a23 : U 3872 970244 := st a22

def a24 : U 3946 1005211 := st a23

def a25 : U 4018 1039803 := st a24

def a26 : U 4088 1073907 := st a25

def a27 : U 4156 1107599 := st a26

def a28 : U 4222 1140849 := st a27

def a29 : U 4286 1173424 := st a28

def a30 : U 4348 1205352 := st a29

def a31 : U 4409 1237249 := st a30

def a32 : U 4469 1268928 := st a31

def a33 : U 4527 1299872 := st a32

def a34 : U 4584 1330746 := st a33

def a35 : U 4640 1361322 := st a34

def a36 : U 4694 1391277 := st a35

def a37 : U 4747 1420663 := st a36

def a38 : U 4799 1450061 := st a37

def a39 : U 4850 1479029 := st a38

def a40 : U 4901 1508295 := st a39

def a41 : U 4951 1537316 := st a40

def a42 : U 5000 1565927 := st a41

def a43 : U 5048 1594157 := st a42

def a44 : U 5095 1622103 := st a43

def a45 : U 5141 1649709 := st a44

def a46 : U 5186 1676867 := st a45

def a47 : U 5231 1704257 := st a46

def a48 : U 5275 1731247 := st a47

def a49 : U 5318 1757850 := st a48

def a50 : U 5361 1784611 := st a49

def a51 : U 5403 1810801 := st a50

def a52 : U 5445 1837299 := st a51

def a53 : U 5486 1863515 := st a52

def a54 : U 5526 1889069 := st a53

def a55 : U 5566 1914870 := st a54

def a56 : U 5605 1940020 := st a55

def a57 : U 5644 1965404 := st a56

def a58 : U 5682 1990270 := st a57

def a59 : U 5720 2015403 := st a58

def a60 : U 5757 2039881 := st a59

def a61 : U 5794 2064638 := st a60

def a62 : U 5831 2089407 := st a61

def a63 : U 5867 2113474 := st a62

def a64 : U 5903 2137803 := st a63

def a65 : U 5938 2161709 := st a64

def a66 : U 5973 2185702 := st a65

def a67 : U 6008 2209795 := st a66

def a68 : U 6042 2233357 := st a67

def a69 : U 6076 2256855 := st a68

def a70 : U 6110 2280705 := st a69

def a71 : U 6143 2303938 := st a70

def a72 : U 6176 2327207 := st a71

def a73 : U 6209 2350688 := st a72

def a74 : U 6241 2373596 := st a73

def a75 : U 6273 2396560 := st a74

def a76 : U 6305 2419595 := st a75

def a77 : U 6336 2441954 := st a76

def a78 : U 6367 2464472 := st a77

def a79 : U 6398 2487005 := st a78

def a80 : U 6428 2508938 := st a79

def a81 : U 6458 2530911 := st a80

def a82 : U 6488 2552982 := st a81

def a83 : U 6518 2575298 := st a82

def a84 : U 6548 2597556 := st a83

def a85 : U 6577 2619138 := st a84

def a86 : U 6606 2640897 := st a85

def a87 : U 6635 2662692 := st a86

def a88 : U 6664 2684557 := st a87

def a89 : U 6692 2705878 := st a88

def a90 : U 6720 2727178 := st a89

def a91 : U 6748 2748706 := st a90

def a92 : U 6776 2770217 := st a91

def a93 : U 6803 2790917 := st a92

def a94 : U 6830 2811798 := st a93

def a95 : U 6857 2832731 := st a94

def a96 : U 6884 2853715 := st a95

def a97 : U 6911 2874684 := st a96

def a98 : U 6937 2895008 := st a97

def a99 : U 6963 2915372 := st a98

def a100 : U 6989 2935854 := st a99

def a101 : U 7015 2956446 := st a100

def a102 : U 7041 2977151 := st a101

def a103 : U 7066 2997084 := st a102

def a104 : U 7091 3017000 := st a103

def a105 : U 7116 3037056 := st a104

def a106 : U 7141 3057135 := st a105

def a107 : U 7166 3077251 := st a106

def a108 : U 7191 3097473 := st a107

def a109 : U 7216 3117850 := st a108

def a110 : U 7240 3137326 := st a109

def a111 : U 7264 3156857 := st a110

def a112 : U 7288 3176510 := st a111

def a113 : U 7312 3196199 := st a112

def a114 : U 7336 3215908 := st a113

def a115 : U 7360 3235707 := st a114

def a116 : U 7384 3255475 := st a115

def a117 : U 7407 3274563 := st a116

def a118 : U 7430 3293730 := st a117

def a119 : U 7453 3312883 := st a118

def a120 : U 7476 3332193 := st a119

def a121 : U 7499 3351596 := st a120

def a122 : U 7522 3370841 := st a121

def a123 : U 7545 3390363 := st a122

def a124 : U 7567 3408982 := st a123

def a125 : U 7589 3427691 := st a124

def a126 : U 7611 3446312 := st a125

def a127 : U 7633 3465057 := st a126

def a128 : U 7655 3483894 := st a127

def a129 : U 7677 3502821 := st a128

def a130 : U 7699 3521584 := st a129

def a131 : U 7721 3540559 := st a130

def a132 : U 7742 3558683 := st a131

def a133 : U 7763 3576856 := st a132

def a134 : U 7784 3595081 := st a133

def a135 : U 7805 3613442 := st a134

def a136 : U 7826 3631677 := st a135

def a137 : U 7847 3649961 := st a136

def a138 : U 7868 3668314 := st a137

def a139 : U 7889 3686791 := st a138

def a140 : U 7910 3705229 := st a139

def a141 : U 7931 3723779 := st a140

def a142 : U 7951 3741483 := st a141

def a143 : U 7971 3759229 := st a142

def a144 : U 7991 3777037 := st a143

def a145 : U 8011 3794855 := st a144

def a146 : U 8031 3812728 := st a145

def a147 : U 8051 3830462 := st a146

def a148 : U 8071 3848379 := st a147

def a149 : U 8091 3866368 := st a148

def a150 : U 8111 3884291 := st a149

def a151 : U 8131 3902439 := st a150

def a152 : U 8151 3920629 := st a151

def a153 : U 8170 3937860 := st a152

def a154 : U 8189 3955055 := st a153

def a155 : U 8208 3972393 := st a154

def a156 : U 8227 3989768 := st a155

def a157 : U 8246 4007143 := st a156

def a158 : U 8265 4024524 := st a157

def a159 : U 8284 4041886 := st a158

def a160 : U 8303 4059297 := st a159

def a161 : U 8322 4076762 := st a160

def a162 : U 8341 4094437 := st a161

def a163 : U 8360 4112006 := st a162

def a164 : U 8379 4129545 := st a163

def a165 : U 8397 4146369 := st a164

def a166 : U 8415 4162997 := st a165

def a167 : U 8433 4179750 := st a166

def a168 : U 8451 4196586 := st a167

def a169 : U 8469 4213455 := st a168

def a170 : U 8487 4230257 := st a169

def a171 : U 8505 4247359 := st a170

def a172 : U 8523 4264208 := st a171

def a173 : U 8541 4281230 := st a172

def a174 : U 8559 4298177 := st a173

def a175 : U 8577 4315212 := st a174

def a176 : U 8595 4332291 := st a175

def a177 : U 8613 4349286 := st a176

def a178 : U 8631 4366381 := st a177

def a179 : U 8648 4382618 := st a178

def a180 : U 8665 4398817 := st a179

def a181 : U 8682 4415143 := st a180

def a182 : U 8699 4431475 := st a181

def a183 : U 8716 4447858 := st a182

def a184 : U 8733 4464182 := st a183

def a185 : U 8750 4480501 := st a184

def a186 : U 8767 4496804 := st a185

def a187 : U 8784 4513276 := st a186

def a188 : U 8801 4529725 := st a187

def a189 : U 8818 4546175 := st a188

def a190 : U 8835 4562718 := st a189

def a191 : U 8852 4579190 := st a190

def a192 : U 8869 4595730 := st a191

def a193 : U 8886 4612327 := st a192

def a194 : U 8902 4627992 := st a193

def a195 : U 8918 4643628 := st a194

def a196 : U 8934 4659318 := st a195

def a197 : U 8950 4675013 := st a196

def a198 : U 8966 4690771 := st a197

def a199 : U 8982 4706543 := st a198

def a200 : U 8998 4722422 := st a199

def a201 : U 9014 4738383 := st a200

def a202 : U 9030 4754205 := st a201

def a203 : U 9046 4770054 := st a202

def a204 : U 9062 4786015 := st a203

def a205 : U 9078 4801840 := st a204

def a206 : U 9094 4817863 := st a205

def a207 : U 9110 4833877 := st a206

def a208 : U 9126 4849764 := st a207

def a209 : U 9142 4865783 := st a208

def a210 : U 9158 4881842 := st a209

def a211 : U 9174 4897935 := st a210

def a212 : U 9189 4912973 := st a211

def a213 : U 9204 4928067 := st a212

def a214 : U 9219 4943183 := st a213

def a215 : U 9234 4958290 := st a214

def a216 : U 9249 4973548 := st a215

def a217 : U 9264 4988700 := st a216

def a218 : U 9279 5003973 := st a217

def a219 : U 9294 5019140 := st a218

def a220 : U 9309 5034464 := st a219

def a221 : U 9324 5049766 := st a220

def a222 : U 9339 5065065 := st a221

def a223 : U 9354 5080304 := st a222

def a224 : U 9369 5095657 := st a223

def a225 : U 9384 5111108 := st a224

def a226 : U 9399 5126594 := st a225

def a227 : U 9414 5141895 := st a226

def a228 : U 9429 5157413 := st a227

def a229 : U 9444 5172912 := st a228

def a230 : U 9459 5188341 := st a229

def a231 : U 9474 5203714 := st a230

def a232 : U 9489 5219227 := st a231

def a233 : U 9503 5233829 := st a232

def a234 : U 9517 5248386 := st a233

def a235 : U 9531 5262945 := st a234

def a236 : U 9545 5277480 := st a235

def a237 : U 9559 5292166 := st a236

def a238 : U 9573 5306719 := st a237

def a239 : U 9587 5321333 := st a238

def a240 : U 9601 5335994 := st a239

def a241 : U 9615 5350628 := st a240

def a242 : U 9629 5365339 := st a241

def a243 : U 9643 5380031 := st a242

def a244 : U 9657 5394687 := st a243

def a245 : U 9671 5409489 := st a244

def a246 : U 9685 5424123 := st a245

def a247 : U 9699 5439037 := st a246

def a248 : U 9713 5453788 := st a247

def a249 : U 9727 5468615 := st a248

def a250 : U 9741 5483534 := st a249

def a251 : U 9755 5498401 := st a250

def a252 : U 9769 5513324 := st a251

def a253 : U 9783 5528195 := st a252

def a254 : U 9797 5543176 := st a253

def a255 : U 9811 5558005 := st a254

def a256 : U 9825 5572924 := st a255

def a257 : U 9839 5587999 := st a256

def a258 : U 9852 5601952 := st a257

def a259 : U 9865 5615794 := st a258

def a260 : U 9878 5629871 := st a259

def a261 : U 9891 5643881 := st a260

def a262 : U 9904 5657799 := st a261

def a263 : U 9917 5671756 := st a262

def a264 : U 9930 5685846 := st a263

def a265 : U 9943 5699779 := st a264

def a266 : U 9956 5713787 := st a265

def a267 : U 9969 5727797 := st a266

def a268 : U 9982 5741969 := st a267

def a269 : U 9995 5756003 := st a268

def a270 : U 10008 5770167 := st a269

def a271 : U 10021 5784259 := st a270

def a272 : U 10034 5798347 := st a271

def a273 : U 10047 5812512 := st a272

def a274 : U 10060 5826732 := st a273

def a275 : U 10073 5840969 := st a274

def a276 : U 10086 5855132 := st a275

def a277 : U 10099 5869424 := st a276

def a278 : U 10112 5883737 := st a277

def a279 : U 10125 5898062 := st a278

def a280 : U 10138 5912318 := st a279

def a281 : U 10151 5926604 := st a280

def a282 : U 10164 5940891 := st a281

def a283 : U 10177 5955261 := st a282

def a284 : U 10190 5969519 := st a283

def a285 : U 10203 5983971 := st a284

def a286 : U 10216 5998452 := st a285

def a287 : U 10229 6012865 := st a286

def a288 : U 10242 6027200 := st a287

def a289 : U 10255 6041645 := st a288

def a290 : U 10267 6054962 := st a289

def a291 : U 10279 6068278 := st a290

def a292 : U 10291 6081640 := st a291

def a293 : U 10303 6094956 := st a292

def a294 : U 10315 6108336 := st a293

def a295 : U 10327 6121750 := st a294

def a296 : U 10339 6135151 := st a295

def a297 : U 10351 6148590 := st a296

def a298 : U 10363 6162108 := st a297

def a299 : U 10375 6175571 := st a298

def a300 : U 10387 6189096 := st a299

def a301 : U 10399 6202517 := st a300

def a302 : U 10411 6216111 := st a301

def a303 : U 10423 6229709 := st a302

def a304 : U 10435 6243197 := st a303

def a305 : U 10447 6256720 := st a304

def a306 : U 10459 6270282 := st a305

def a307 : U 10471 6283918 := st a306

def a308 : U 10483 6297516 := st a307

def a309 : U 10495 6311196 := st a308

def a310 : U 10507 6324607 := st a309

def a311 : U 10519 6338259 := st a310

def a312 : U 10531 6351912 := st a311

def a313 : U 10543 6365543 := st a312

def a314 : U 10555 6379224 := st a313

def a315 : U 10567 6392743 := st a314

def a316 : U 10579 6406509 := st a315

def a317 : U 10591 6420274 := st a316

def a318 : U 10603 6433964 := st a317

def a319 : U 10615 6447682 := st a318

def a320 : U 10627 6461448 := st a319

def a321 : U 10639 6475313 := st a320

def a322 : U 10651 6489006 := st a321

def a323 : U 10663 6502753 := st a322

def a324 : U 10675 6516476 := st a323

def a325 : U 10687 6530295 := st a324

def a326 : U 10699 6544084 := st a325

def a327 : U 10710 6556745 := st a326

def a328 : U 10721 6569434 := st a327

def a329 : U 10732 6582136 := st a328

def a330 : U 10743 6594841 := st a329

def a331 : U 10754 6607601 := st a330

def a332 : U 10765 6620288 := st a331

def a333 : U 10776 6633194 := st a332

def a334 : U 10787 6645960 := st a333

def a335 : U 10798 6658758 := st a334

def a336 : U 10809 6671520 := st a335

def a337 : U 10820 6684341 := st a336

def a338 : U 10831 6697170 := st a337

def a339 : U 10842 6709923 := st a338

def a340 : U 10853 6722762 := st a339

def a341 : U 10864 6735646 := st a340

def a342 : U 10875 6748516 := st a341

def a343 : U 10886 6761403 := st a342

def a344 : U 10897 6774306 := st a343

def a345 : U 10908 6787073 := st a344

def a346 : U 10919 6799865 := st a345

def a347 : U 10930 6812841 := st a346

def a348 : U 10941 6825749 := st a347

def a349 : U 10952 6838794 := st a348

def a350 : U 10963 6851770 := st a349

def a351 : U 10974 6864666 := st a350

def a352 : U 10985 6877631 := st a351

def a353 : U 10996 6890523 := st a352

def a354 : U 11007 6903630 := st a353

def a355 : U 11018 6916615 := st a354

def a356 : U 11029 6929631 := st a355

def a357 : U 11040 6942657 := st a356

def a358 : U 11051 6955754 := st a357

def a359 : U 11062 6968763 := st a358

def a360 : U 11073 6981744 := st a359

def a361 : U 11084 6994908 := st a360

def a362 : U 11095 7007966 := st a361

def a363 : U 11106 7021106 := st a362

def a364 : U 11117 7034229 := st a363

def a365 : U 11128 7047437 := st a364

def a366 : U 11139 7060599 := st a365

def a367 : U 11150 7073845 := st a366

def a368 : U 11161 7086929 := st a367

def a369 : U 11172 7100130 := st a368

def a370 : U 11183 7113319 := st a369

def a371 : U 11194 7126536 := st a370

def a372 : U 11205 7139724 := st a371

def a373 : U 11216 7152991 := st a372

def a374 : U 11226 7165048 := st a373

def a375 : U 11236 7177123 := st a374

def a376 : U 11246 7189183 := st a375

def a377 : U 11256 7201268 := st a376

def a378 : U 11266 7213265 := st a377

def a379 : U 11276 7225449 := st a378

def a380 : U 11286 7237443 := st a379

def a381 : U 11296 7249559 := st a380

def a382 : U 11306 7261647 := st a381

def a383 : U 11316 7273814 := st a382

def a384 : U 11326 7285927 := st a383

def a385 : U 11336 7298017 := st a384

def a386 : U 11346 7310261 := st a385

def a387 : U 11356 7322471 := st a386

def a388 : U 11366 7334618 := st a387

def a389 : U 11376 7346846 := st a388

def a390 : U 11386 7359053 := st a389

def a391 : U 11396 7371247 := st a390

def a392 : U 11406 7383324 := st a391

def a393 : U 11416 7395482 := st a392

def a394 : U 11426 7407672 := st a393

def a395 : U 11436 7419998 := st a394

def a396 : U 11446 7432277 := st a395

def a397 : U 11456 7444540 := st a396

def a398 : U 11466 7456817 := st a397

def a399 : U 11476 7469103 := st a398

def a400 : U 11486 7481338 := st a399

def a401 : U 11496 7493622 := st a400

def a402 : U 11506 7505911 := st a401

def a403 : U 11516 7518226 := st a402

def a404 : U 11526 7530495 := st a403

def a405 : U 11536 7542858 := st a404

def a406 : U 11546 7555140 := st a405

def a407 : U 11556 7567517 := st a406

def a408 : U 11566 7579787 := st a407

def a409 : U 11576 7592133 := st a408

def a410 : U 11586 7604542 := st a409

def a411 : U 11596 7616965 := st a410

def a412 : U 11606 7629288 := st a411

def a413 : U 11616 7641813 := st a412

def a414 : U 11626 7654264 := st a413

def a415 : U 11636 7666622 := st a414

def a416 : U 11646 7679010 := st a415

def a417 : U 11656 7691406 := st a416

def a418 : U 11666 7703845 := st a417

def a419 : U 11676 7716234 := st a418

def a420 : U 11686 7728864 := st a419

def a421 : U 11696 7741390 := st a420

def a422 : U 11706 7753825 := st a421

def a423 : U 11716 7766259 := st a422

def a424 : U 11726 7778894 := st a423

def a425 : U 11736 7791361 := st a424

def a426 : U 11746 7803847 := st a425

def a427 : U 11756 7816315 := st a426

def a428 : U 11766 7828841 := st a427

def a429 : U 11776 7841357 := st a428

def a430 : U 11786 7853991 := st a429

def a431 : U 11796 7866568 := st a430

def a432 : U 11806 7879102 := st a431

def a433 : U 11816 7891751 := st a432

def a434 : U 11825 7903152 := st a433

def a435 : U 11834 7914541 := st a434

def a436 : U 11843 7925847 := st a435

def a437 : U 11852 7937170 := st a436

def a438 : U 11861 7948538 := st a437

def a439 : U 11870 7959797 := st a438

def a440 : U 11879 7971179 := st a439

def a441 : U 11888 7982604 := st a440

def a442 : U 11897 7993968 := st a441

def a443 : U 11906 8005431 := st a442

def a444 : U 11915 8016873 := st a443

def a445 : U 11924 8028376 := st a444

def a446 : U 11933 8039910 := st a445

def a447 : U 11942 8051287 := st a446

def a448 : U 11951 8062770 := st a447

def a449 : U 11960 8074302 := st a448

def a450 : U 11969 8085784 := st a449

def a451 : U 11978 8097322 := st a450

def a452 : U 11987 8108766 := st a451

def a453 : U 11996 8120301 := st a452

def a454 : U 12005 8131816 := st a453

def a455 : U 12014 8143350 := st a454

def a456 : U 12023 8154889 := st a455

def a457 : U 12032 8166361 := st a456

def a458 : U 12041 8177832 := st a457

def a459 : U 12050 8189312 := st a458

def a460 : U 12059 8200865 := st a459

def a461 : U 12068 8212408 := st a460

def a462 : U 12077 8223980 := st a461

def a463 : U 12086 8235597 := st a462

def a464 : U 12095 8247252 := st a463

def a465 : U 12104 8258776 := st a464

def a466 : U 12113 8270384 := st a465

def a467 : U 12122 8282021 := st a466

def a468 : U 12131 8293666 := st a467

def a469 : U 12140 8305265 := st a468

def a470 : U 12149 8316880 := st a469

def a471 : U 12158 8328468 := st a470

def a472 : U 12167 8340120 := st a471

def a473 : U 12176 8351768 := st a472

def a474 : U 12185 8363373 := st a473

def a475 : U 12194 8375084 := st a474

def a476 : U 12203 8386761 := st a475

def a477 : U 12212 8398368 := st a476

def a478 : U 12221 8410084 := st a477

def a479 : U 12230 8421701 := st a478

def a480 : U 12239 8433432 := st a479

def a481 : U 12248 8445122 := st a480

def a482 : U 12257 8456874 := st a481

def a483 : U 12266 8468537 := st a482

def a484 : U 12275 8480240 := st a483

def a485 : U 12284 8491985 := st a484

def a486 : U 12293 8503598 := st a485

def a487 : U 12302 8515430 := st a486

def a488 : U 12311 8527161 := st a487

def a489 : U 12320 8538880 := st a488

def a490 : U 12329 8550647 := st a489

def a491 : U 12338 8562342 := st a490

def a492 : U 12347 8574082 := st a491

def a493 : U 12356 8585974 := st a492

def a494 : U 12365 8597792 := st a493

def a495 : U 12374 8609649 := st a494

def a496 : U 12383 8621415 := st a495

def a497 : U 12392 8633259 := st a496

def a498 : U 12401 8645129 := st a497

def a499 : U 12410 8656987 := st a498

def a500 : U 12419 8668796 := st a499

def a501 : U 12428 8680647 := st a500

def a502 : U 12437 8692607 := st a501

def a503 : U 12446 8704409 := st a502

def a504 : U 12455 8716321 := st a503

def a505 : U 12464 8728187 := st a504

def a506 : U 12473 8740082 := st a505

def a507 : U 12482 8752002 := st a506

def a508 : U 12490 8762632 := st a507

def a509 : U 12498 8773265 := st a508

def a510 : U 12506 8783856 := st a509

def a511 : U 12514 8794459 := st a510

def a512 : U 12522 8805102 := st a511

def a513 : U 12530 8815734 := st a512

def a514 : U 12538 8826300 := st a513

def a515 : U 12546 8836956 := st a514

def a516 : U 12554 8847640 := st a515

def a517 : U 12562 8858218 := st a516

def a518 : U 12570 8868883 := st a517

def a519 : U 12578 8879504 := st a518

def a520 : U 12586 8890188 := st a519

def a521 : U 12594 8900768 := st a520

def a522 : U 12602 8911373 := st a521

def a523 : U 12610 8922090 := st a522

def a524 : U 12618 8932794 := st a523

def a525 : U 12626 8943507 := st a524

def a526 : U 12634 8954166 := st a525

def a527 : U 12642 8964912 := st a526

def a528 : U 12650 8975665 := st a527

def a529 : U 12658 8986397 := st a528

def a530 : U 12666 8997086 := st a529

def a531 : U 12674 9007900 := st a530

def a532 : U 12682 9018635 := st a531

def a533 : U 12690 9029430 := st a532

def a534 : U 12698 9040168 := st a533

def a535 : U 12706 9050802 := st a534

def a536 : U 12714 9061585 := st a535

def a537 : U 12722 9072315 := st a536

def a538 : U 12730 9082998 := st a537

def a539 : U 12738 9093823 := st a538

def a540 : U 12746 9104627 := st a539

def a541 : U 12754 9115377 := st a540

def a542 : U 12762 9126190 := st a541

def a543 : U 12770 9136980 := st a542

def a544 : U 12778 9147853 := st a543

def a545 : U 12786 9158694 := st a544

def a546 : U 12794 9169602 := st a545

def a547 : U 12802 9180431 := st a546

def a548 : U 12810 9191224 := st a547

def a549 : U 12818 9202036 := st a548

def a550 : U 12826 9212849 := st a549

def a551 : U 12834 9223768 := st a550

def a552 : U 12842 9234565 := st a551

def a553 : U 12850 9245395 := st a552

def a554 : U 12858 9256238 := st a553

def a555 : U 12866 9267108 := st a554

def a556 : U 12874 9277870 := st a555

def a557 : U 12882 9288777 := st a556

def a558 : U 12890 9299643 := st a557

def a559 : U 12898 9310618 := st a558

def a560 : U 12906 9321593 := st a559

def a561 : U 12914 9332474 := st a560

def a562 : U 12922 9343361 := st a561

def a563 : U 12930 9354345 := st a562

def a564 : U 12938 9365259 := st a563

def a565 : U 12946 9376231 := st a564

def a566 : U 12954 9387145 := st a565

def a567 : U 12962 9398150 := st a566

def a568 : U 12970 9409101 := st a567

def a569 : U 12978 9420031 := st a568

def a570 : U 12986 9431023 := st a569

def a571 : U 12994 9441983 := st a570

def a572 : U 13002 9452978 := st a571

def a573 : U 13010 9463950 := st a572

def a574 : U 13018 9475044 := st a573

def a575 : U 13026 9486076 := st a574

def a576 : U 13034 9497054 := st a575

def a577 : U 13042 9508066 := st a576

def a578 : U 13050 9519130 := st a577

def a579 : U 13058 9530113 := st a578

def a580 : U 13066 9541094 := st a579

def a581 : U 13074 9552124 := st a580

def a582 : U 13082 9563237 := st a581

def a583 : U 13090 9574360 := st a582

def a584 : U 13098 9585408 := st a583

def a585 : U 13106 9596439 := st a584

def a586 : U 13114 9607475 := st a585

def a587 : U 13122 9618564 := st a586

def a588 : U 13130 9629674 := st a587

def a589 : U 13138 9640730 := st a588

def a590 : U 13146 9651810 := st a589

def a591 : U 13154 9662853 := st a590

def a592 : U 13162 9673971 := st a591

def a593 : U 13170 9685132 := st a592

def a594 : U 13178 9696265 := st a593

def a595 : U 13186 9707352 := st a594

def a596 : U 13194 9718523 := st a595

def a597 : U 13202 9729653 := st a596

def a598 : U 13210 9740734 := st a597

def a599 : U 13218 9751770 := st a598

def a600 : U 13226 9762945 := st a599

def a601 : U 13234 9774071 := st a600

def a602 : U 13242 9785334 := st a601

def a603 : U 13250 9796527 := st a602

def a604 : U 13258 9807674 := st a603

def a605 : U 13266 9818866 := st a604

def a606 : U 13273 9828652 := st a605

def a607 : U 13280 9838410 := st a606

def a608 : U 13287 9848226 := st a607

def a609 : U 13294 9857993 := st a608

def a610 : U 13301 9867845 := st a609

def a611 : U 13308 9877734 := st a610

def a612 : U 13315 9887497 := st a611

def a613 : U 13322 9897322 := st a612

def a614 : U 13329 9907134 := st a613

def a615 : U 13336 9916991 := st a614

def a616 : U 13343 9926902 := st a615

def a617 : U 13350 9936812 := st a616

def a618 : U 13357 9946540 := st a617

def a619 : U 13364 9956370 := st a618

def a620 : U 13371 9966193 := st a619

def a621 : U 13378 9976070 := st a620

def a622 : U 13385 9985977 := st a621

def a623 : U 13392 9995801 := st a622

def a624 : U 13399 10005705 := st a623

def a625 : U 13406 10015624 := st a624

def a626 : U 13413 10025599 := st a625

def a627 : U 13420 10035474 := st a626

def a628 : U 13427 10045307 := st a627

def a629 : U 13434 10055164 := st a628

def a630 : U 13441 10064974 := st a629

def a631 : U 13448 10074893 := st a630

def a632 : U 13455 10084736 := st a631

def a633 : U 13462 10094629 := st a632

def a634 : U 13469 10104497 := st a633

def a635 : U 13476 10114338 := st a634

def a636 : U 13483 10124325 := st a635

def a637 : U 13490 10134232 := st a636

def a638 : U 13497 10144110 := st a637

def a639 : U 13504 10154061 := st a638

def a640 : U 13511 10163918 := st a639

def a641 : U 13518 10173809 := st a640

def a642 : U 13525 10183698 := st a641

def a643 : U 13532 10193660 := st a642

def a644 : U 13539 10203582 := st a643

def a645 : U 13546 10213588 := st a644

def a646 : U 13553 10223677 := st a645

def a647 : U 13560 10233591 := st a646

def a648 : U 13567 10243596 := st a647

def a649 : U 13574 10253577 := st a648

def a650 : U 13581 10263635 := st a649

def a651 : U 13588 10273676 := st a650

def a652 : U 13595 10283725 := st a651

def a653 : U 13602 10293759 := st a652

def a654 : U 13609 10303784 := st a653

def a655 : U 13616 10313784 := st a654

def a656 : U 13623 10323805 := st a655

def a657 : U 13630 10333791 := st a656

def a658 : U 13637 10343837 := st a657

def a659 : U 13644 10353814 := st a658

def a660 : U 13651 10363845 := st a659

def a661 : U 13658 10373891 := st a660

def a662 : U 13665 10384017 := st a661

def a663 : U 13672 10393998 := st a662

def a664 : U 13679 10404031 := st a663

def a665 : U 13686 10414159 := st a664

def a666 : U 13693 10424323 := st a665

def a667 : U 13700 10434237 := st a666

def a668 : U 13707 10444292 := st a667

def a669 : U 13714 10454476 := st a668

def a670 : U 13721 10464478 := st a669

def a671 : U 13728 10474563 := st a670

def a672 : U 13735 10484574 := st a671

def a673 : U 13742 10494663 := st a672

def a674 : U 13749 10504790 := st a673

def a675 : U 13756 10515000 := st a674

def a676 : U 13763 10525105 := st a675

def a677 : U 13770 10535080 := st a676

def a678 : U 13777 10545232 := st a677

def a679 : U 13784 10555404 := st a678

def a680 : U 13791 10565528 := st a679

def a681 : U 13798 10575687 := st a680

def a682 : U 13805 10585743 := st a681

def a683 : U 13812 10595864 := st a682

def a684 : U 13819 10605970 := st a683

def a685 : U 13826 10616099 := st a684

def a686 : U 13833 10626218 := st a685

def a687 : U 13840 10636284 := st a686

def a688 : U 13847 10646387 := st a687

def a689 : U 13854 10656514 := st a688

def a690 : U 13861 10666648 := st a689

def a691 : U 13868 10676868 := st a690

def a692 : U 13875 10687076 := st a691

def a693 : U 13882 10697320 := st a692

def a694 : U 13889 10707545 := st a693

def a695 : U 13896 10717729 := st a694

def a696 : U 13903 10727875 := st a695

def a697 : U 13910 10738098 := st a696

def a698 : U 13917 10748375 := st a697

def a699 : U 13924 10758632 := st a698

def a700 : U 13931 10768882 := st a699

def a701 : U 13938 10779072 := st a700

def a702 : U 13945 10789387 := st a701

def a703 : U 13952 10799533 := st a702

def a704 : U 13959 10809831 := st a703

def a705 : U 13966 10820156 := st a704

def a706 : U 13973 10830378 := st a705

def a707 : U 13980 10840546 := st a706

def a708 : U 13987 10850809 := st a707

def a709 : U 13994 10861049 := st a708

def a710 : U 14001 10871375 := st a709

def a711 : U 14008 10881567 := st a710

def a712 : U 14015 10891745 := st a711

def a713 : U 14022 10902036 := st a712

def a714 : U 14029 10912282 := st a713

def a715 : U 14036 10922626 := st a714

def a716 : U 14043 10932855 := st a715

def a717 : U 14050 10943153 := st a716

def a718 : U 14057 10953380 := st a717

def a719 : U 14064 10963613 := st a718

def a720 : U 14071 10973926 := st a719

def a721 : U 14078 10984140 := st a720

def a722 : U 14085 10994528 := st a721

def a723 : U 14092 11004926 := st a722

def a724 : U 14099 11015231 := st a723

def a725 : U 14106 11025495 := st a724

def a726 : U 14113 11035829 := st a725

def a727 : U 14120 11046226 := st a726

def a728 : U 14127 11056560 := st a727

def a729 : U 14134 11066856 := st a728

def a730 : U 14141 11077227 := st a729

def a731 : U 14148 11087699 := st a730

def a732 : U 14155 11098057 := st a731

def a733 : U 14162 11108421 := st a732

def a734 : U 14169 11118780 := st a733

def a735 : U 14176 11129124 := st a734

def a736 : U 14183 11139561 := st a735

def a737 : U 14190 11149916 := st a736

def a738 : U 14197 11160285 := st a737

def a739 : U 14204 11170677 := st a738

def a740 : U 14211 11181150 := st a739

def a741 : U 14218 11191542 := st a740

def a742 : U 14225 11201943 := st a741

def a743 : U 14232 11212300 := st a742

def a744 : U 14239 11222671 := st a743

def a745 : U 14246 11233138 := st a744

def a746 : U 14252 11242075 := st a745

def a747 : U 14258 11251008 := st a746

def a748 : U 14264 11260015 := st a747

def a749 : U 14270 11268862 := st a748

def a750 : U 14276 11277860 := st a749

def a751 : U 14282 11286886 := st a750

def a752 : U 14288 11295818 := st a751

def a753 : U 14294 11304725 := st a752

def a754 : U 14300 11313739 := st a753

def a755 : U 14306 11322706 := st a754

def a756 : U 14312 11331752 := st a755

def a757 : U 14318 11340747 := st a756

def a758 : U 14324 11349675 := st a757

def a759 : U 14330 11358651 := st a758

def a760 : U 14336 11367652 := st a759

def a761 : U 14342 11376621 := st a760

def a762 : U 14348 11385601 := st a761

def a763 : U 14354 11394567 := st a762

def a764 : U 14360 11403552 := st a763

def a765 : U 14366 11412609 := st a764

def a766 : U 14372 11421615 := st a765

def a767 : U 14378 11430598 := st a766

def a768 : U 14384 11439646 := st a767

def a769 : U 14390 11448652 := st a768

def a770 : U 14396 11457683 := st a769

def a771 : U 14402 11466725 := st a770

def a772 : U 14408 11475800 := st a771

def a773 : U 14414 11484856 := st a772

def a774 : U 14420 11493877 := st a773

def a775 : U 14426 11502856 := st a774

def a776 : U 14432 11511905 := st a775

def a777 : U 14438 11520877 := st a776

def a778 : U 14444 11529890 := st a777

def a779 : U 14450 11539001 := st a778

def a780 : U 14456 11548038 := st a779

def a781 : U 14462 11557047 := st a780

def a782 : U 14468 11566124 := st a781

def a783 : U 14474 11575249 := st a782

def a784 : U 14480 11584379 := st a783

def a785 : U 14486 11593484 := st a784

def a786 : U 14492 11602581 := st a785

def a787 : U 14498 11611603 := st a786

def a788 : U 14504 11620693 := st a787

def a789 : U 14510 11629713 := st a788

def a790 : U 14516 11638750 := st a789

def a791 : U 14522 11647842 := st a790

def a792 : U 14528 11656883 := st a791

def a793 : U 14534 11666013 := st a792

def a794 : U 14540 11675197 := st a793

def a795 : U 14546 11684292 := st a794

def a796 : U 14552 11693454 := st a795

def a797 : U 14558 11702451 := st a796

def a798 : U 14564 11711572 := st a797

def a799 : U 14570 11720660 := st a798

def a800 : U 14576 11729792 := st a799

def a801 : U 14582 11738947 := st a800

def a802 : U 14588 11748024 := st a801

def a803 : U 14594 11757208 := st a802

def a804 : U 14600 11766388 := st a803

def a805 : U 14606 11775469 := st a804

def a806 : U 14612 11784636 := st a805

def a807 : U 14618 11793663 := st a806

def a808 : U 14624 11802772 := st a807

def a809 : U 14630 11811922 := st a808

def a810 : U 14636 11821099 := st a809

def a811 : U 14642 11830205 := st a810

def a812 : U 14648 11839360 := st a811

def a813 : U 14654 11848637 := st a812

def a814 : U 14660 11857838 := st a813

def a815 : U 14666 11867070 := st a814

def a816 : U 14672 11876270 := st a815

def a817 : U 14678 11885442 := st a816

def a818 : U 14684 11894617 := st a817

def a819 : U 14690 11903751 := st a818

def a820 : U 14696 11912926 := st a819

def a821 : U 14702 11922166 := st a820

def a822 : U 14708 11931379 := st a821

def a823 : U 14714 11940549 := st a822

def a824 : U 14720 11949700 := st a823

def a825 : U 14726 11958876 := st a824

def a826 : U 14732 11968046 := st a825

def a827 : U 14738 11977292 := st a826

def a828 : U 14744 11986594 := st a827

def a829 : U 14750 11995732 := st a828

def a830 : U 14756 12004915 := st a829

def a831 : U 14762 12014097 := st a830

def a832 : U 14768 12023368 := st a831

def a833 : U 14774 12032675 := st a832

def a834 : U 14780 12041812 := st a833

def a835 : U 14786 12051024 := st a834

def a836 : U 14792 12060293 := st a835

def a837 : U 14798 12069571 := st a836

def a838 : U 14804 12078783 := st a837

def a839 : U 14810 12088076 := st a838

def a840 : U 14816 12097282 := st a839

def a841 : U 14822 12106523 := st a840

def a842 : U 14828 12115709 := st a841

def a843 : U 14834 12125008 := st a842

def a844 : U 14840 12134259 := st a843

def a845 : U 14846 12143473 := st a844

def a846 : U 14852 12152722 := st a845

def a847 : U 14858 12161991 := st a846

def a848 : U 14864 12171282 := st a847

def a849 : U 14870 12180587 := st a848

def a850 : U 14876 12189959 := st a849

def a851 : U 14882 12199201 := st a850

def a852 : U 14888 12208469 := st a851

def a853 : U 14894 12217775 := st a852

def a854 : U 14900 12227097 := st a853

def a855 : U 14906 12236491 := st a854

def a856 : U 14912 12245761 := st a855

def a857 : U 14918 12255064 := st a856

def a858 : U 14924 12264450 := st a857

def a859 : U 14930 12273705 := st a858

def a860 : U 14936 12283091 := st a859

def a861 : U 14942 12292531 := st a860

def a862 : U 14948 12301857 := st a861

def a863 : U 14954 12311283 := st a862

def a864 : U 14960 12320606 := st a863

def a865 : U 14966 12329796 := st a864

def a866 : U 14972 12339187 := st a865

def a867 : U 14978 12348627 := st a866

def a868 : U 14984 12357969 := st a867

def a869 : U 14990 12367290 := st a868

def a870 : U 14996 12376569 := st a869

def a871 : U 15002 12386006 := st a870

def a872 : U 15008 12395291 := st a871

def a873 : U 15014 12404626 := st a872

def a874 : U 15020 12413949 := st a873

def a875 : U 15026 12423275 := st a874

def a876 : U 15032 12432726 := st a875

def a877 : U 15038 12442161 := st a876

def a878 : U 15044 12451517 := st a877

def a879 : U 15050 12460871 := st a878

def a880 : U 15056 12470262 := st a879

def a881 : U 15062 12479689 := st a880

def a882 : U 15068 12489111 := st a881

def a883 : U 15074 12498527 := st a882

def a884 : U 15080 12507950 := st a883

def a885 : U 15086 12517270 := st a884

def a886 : U 15092 12526565 := st a885

def a887 : U 15098 12535952 := st a886

def a888 : U 15104 12545381 := st a887

def a889 : U 15110 12554850 := st a888

def a890 : U 15116 12564251 := st a889

def a891 : U 15122 12573721 := st a890

def a892 : U 15128 12583153 := st a891

def a893 : U 15134 12592643 := st a892

def a894 : U 15140 12602040 := st a893

def a895 : U 15146 12611387 := st a894

def a896 : U 15152 12620859 := st a895

def a897 : U 15158 12630290 := st a896

def a898 : U 15164 12639771 := st a897

def a899 : U 15170 12649278 := st a898

def a900 : U 15176 12658678 := st a899

def a901 : U 15182 12668138 := st a900

def a902 : U 15188 12677719 := st a901

def a903 : U 15194 12687213 := st a902

def a904 : U 15200 12696679 := st a903

def a905 : U 15206 12706141 := st a904

def a906 : U 15212 12715677 := st a905

def a907 : U 15218 12725113 := st a906

def a908 : U 15224 12734615 := st a907

def a909 : U 15230 12744129 := st a908

def a910 : U 15236 12753575 := st a909

def a911 : U 15242 12763030 := st a910

def a912 : U 15248 12772482 := st a911

def a913 : U 15254 12781928 := st a912

def a914 : U 15260 12791528 := st a913

def a915 : U 15266 12800970 := st a914

def a916 : U 15272 12810425 := st a915

def a917 : U 15278 12819895 := st a916

def a918 : U 15284 12829453 := st a917

def a919 : U 15290 12838898 := st a918

def a920 : U 15296 12848312 := st a919

def a921 : U 15302 12857873 := st a920

def a922 : U 15308 12867383 := st a921

def a923 : U 15314 12876879 := st a922

def a924 : U 15320 12886450 := st a923

def a925 : U 15326 12896125 := st a924

def a926 : U 15332 12905671 := st a925

def a927 : U 15338 12915204 := st a926

def a928 : U 15344 12924818 := st a927

def a929 : U 15350 12934431 := st a928

def a930 : U 15356 12943872 := st a929

def a931 : U 15362 12953430 := st a930

def a932 : U 15368 12963045 := st a931

def a933 : U 15374 12972652 := st a932

def a934 : U 15380 12982136 := st a933

def a935 : U 15386 12991744 := st a934

def a936 : U 15392 13001353 := st a935

def a937 : U 15398 13010993 := st a936

def a938 : U 15404 13020618 := st a937

def a939 : U 15410 13030176 := st a938

def a940 : U 15416 13039900 := st a939

def a941 : U 15422 13049436 := st a940

def a942 : U 15427 13057507 := st a941

def a943 : U 15432 13065534 := st a942

def a944 : U 15437 13073582 := st a943

def a945 : U 15442 13081560 := st a944

def a946 : U 15447 13089567 := st a945

def a947 : U 15452 13097609 := st a946

def a948 : U 15457 13105603 := st a947

def a949 : U 15462 13113563 := st a948

def a950 : U 15467 13121579 := st a949

def a951 : U 15472 13129513 := st a950

def a952 : U 15477 13137637 := st a951

def a953 : U 15482 13145652 := st a952

def a954 : U 15487 13153647 := st a953

def a955 : U 15492 13161650 := st a954

def a956 : U 15497 13169717 := st a955

def a957 : U 15502 13177840 := st a956

def a958 : U 15507 13185918 := st a957

def a959 : U 15512 13193947 := st a958

def a960 : U 15517 13202018 := st a959

def a961 : U 15522 13210109 := st a960

def a962 : U 15527 13218094 := st a961

def a963 : U 15532 13226165 := st a962

def a964 : U 15537 13234171 := st a963

def a965 : U 15542 13242246 := st a964

def a966 : U 15547 13250214 := st a965

def a967 : U 15552 13258265 := st a966

def a968 : U 15557 13266324 := st a967

def a969 : U 15562 13274398 := st a968

def a970 : U 15567 13282412 := st a969

def a971 : U 15572 13290426 := st a970

def a972 : U 15577 13298412 := st a971

def a973 : U 15582 13306453 := st a972

def a974 : U 15587 13314546 := st a973

def a975 : U 15592 13322626 := st a974

def a976 : U 15597 13330743 := st a975

def a977 : U 15602 13338773 := st a976

def a978 : U 15607 13346870 := st a977

def a979 : U 15612 13354912 := st a978

def a980 : U 15617 13363019 := st a979

def a981 : U 15622 13371001 := st a980

def a982 : U 15627 13379126 := st a981

def a983 : U 15632 13387234 := st a982

def a984 : U 15637 13395330 := st a983

def a985 : U 15642 13403472 := st a984

def a986 : U 15647 13411736 := st a985

def a987 : U 15648 13413353 := st a986

end OMA.A38098

theorem OMA.solution : OMA.R_OeisA38098_conjecture2_R2.H2 := by
  intro m h1 h2
  obtain ⟨e, h⟩ := OMA.A38098.a987
  rw [e]
  exact h m h1 (by omega) h2
