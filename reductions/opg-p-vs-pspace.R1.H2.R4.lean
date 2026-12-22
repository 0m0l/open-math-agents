import OMAReductions.R_opg_p_vs_pspace_R1

/-!
# Counting inside the alternating bit game: `P ≠ PP` implies `R1.H2`

`R1.H2` asks for a polynomial-time referee whose alternating bit game of horizon
`2 * (n ^ D + D)` (with `n` the bit length of the input) defines a language outside `P`.
This reduction realises the classical inclusion `PP ⊆ PSPACE` inside that game, by a
counting protocol. The hypothesis it leaves open, `H2`, is `P ≠ PP`: some majority language
`x ↦ [2 ^ m < 2 · #{w < 2 ^ m | W ⟨x, w⟩}]` (with `m = n ^ d + d` and `W` polynomial time) is
not in `P`. Since `NP ⊆ PP` and `PH ⊆ P ^ PP`, `P ≠ PP` is implied by `P ≠ NP` and by
`P ≠ PH` (the hypotheses of the sibling steps `R1.H2.R2` and `R1.H2.R3`), so this step
replaces them by a weaker lower bound.

The protocol (with `m = n ^ d + d` and `N = m + 1`): the first player claims that at least
`c₀ = 2 ^ m / 2 + 1` witnesses `w < 2 ^ m` are accepted. In each of `m` steps the claim
"at least `c` accepted witnesses extend the fixed low bits `w` (weight `e = 2 ^ i` for the next
bit)" is split: the first player names `c₀' < 2 ^ N` (claimed count with next bit `0`), the
claim for next bit `1` is `c - c₀'`, and the second player chooses the branch. At the end
the referee checks the last claim against `W ⟨x, w⟩`. `main` proves that the first player
wins iff the claim is true (`protocol`), by induction over the steps: a true claim splits
into two true claims, and a false one has a false half.

Each step is one existential block of `N` rounds (the first player's `N` bits are the binary
digits of `c₀'`) followed by one universal block of `N` rounds (the parity of the second
player's block is the chosen bit). The block combinatorics of the bit game is the same as
in `R1.H2.R3`: a dummy move does not change the value (`gameVal_congr`), a block owned by
the player to move is an existential choice of its `N` bits, a block owned by the other
player is a universal one, and padding rounds do not change the value. The degree
`D = 2 (d + 1) (d + 2) + 4 d + 3` gives the `2 m N` rounds needed (`horizon`).

Hypotheses:
* `H1` (referee construction, a polynomial-time machine): for every polynomial-time `W` and
  every `d` there is a polynomial-time `V` which, on the code of a play, keeps the bits of the
  owners of the first `2 m` blocks of `N` rounds (chronological positions `t` with
  `t / 2 / N < 2 m` and `t % 2 = t / 2 / N % 2`), reads the packed code `s` block by block
  (`m` iterations of: `c₀' = s % 2 ^ N`, bit `b = s / 2 ^ N % 2`, new claim
  `b ? c - c₀' : c₀'`, new prefix `w + b e`, `e ↦ 2 e`, `s ↦ s / 2 ^ (2 N)`), and accepts iff
  the final claim is at most `[W ⟨x, w⟩]`. The packed code depends only on the code of the
  play (extra most recent `false` moves only add leading zeros), so `H1` is a well-defined
  machine construction; it runs `m` iterations of arithmetic on `O(m²)`-bit numbers.
* `H2` (`P ≠ PP` in the statement's encoding): for some `d` and polynomial-time `W`, the
  majority language above is not in `P`.
-/

namespace OMA.R_opg_p_vs_pspace_R1_H2_R4

open OMA.S_opg_p_vs_pspace Computability

/-- A polynomial-time referee can run the counting protocol on the bits of the owners of the
first `2 m` blocks of `m + 1` rounds (`m = n ^ d + d`) and check its last claim with `W`. -/
def H1 : Prop :=
  ∀ (d : ℕ) (W : ℕ → Bool), InP W → ∃ V : ℕ → Bool, InP V ∧
    ∀ (x : ℕ) (c : List Bool),
      V (Nat.pair x (bitsVal c)) =
        (fun z : ℕ × ℕ × ℕ × ℕ =>
            decide (z.2.1 ≤ if W (Nat.pair x z.2.2.1) = true then 1 else 0))
          ((fun z : ℕ × ℕ × ℕ × ℕ =>
              (z.1 / 2 ^ (2 * ((encodeNat x).length ^ d + d + 1)),
                if z.1 / 2 ^ ((encodeNat x).length ^ d + d + 1) % 2 = 1 then
                  z.2.1 - z.1 % 2 ^ ((encodeNat x).length ^ d + d + 1)
                else z.1 % 2 ^ ((encodeNat x).length ^ d + d + 1),
                z.2.2.1 + z.1 / 2 ^ ((encodeNat x).length ^ d + d + 1) % 2 * z.2.2.2,
                2 * z.2.2.2))^[(encodeNat x).length ^ d + d]
            (bitsVal ((c.reverse.zipIdx.filter fun p =>
                decide (p.2 / 2 / ((encodeNat x).length ^ d + d + 1) <
                    2 * ((encodeNat x).length ^ d + d) ∧
                  p.2 % 2 = p.2 / 2 / ((encodeNat x).length ^ d + d + 1) % 2)).map
                Prod.fst).reverse,
              2 ^ ((encodeNat x).length ^ d + d) / 2 + 1, 0, 1))

/-- `P ≠ PP`: for some `d` and polynomial-time `W`, the language "a strict majority of the
witnesses `w < 2 ^ (n ^ d + d)` satisfy `W ⟨x, w⟩`" is not decidable in polynomial time. -/
def H2 : Prop :=
  ∃ (d : ℕ) (W : ℕ → Bool), InP W ∧
    ∀ L : ℕ → Bool,
      (∀ x : ℕ, L x = true ↔
        2 ^ ((encodeNat x).length ^ d + d) <
          2 * ((Finset.range (2 ^ ((encodeNat x).length ^ d + d))).filter
            fun w => W (Nat.pair x w) = true).card) →
      ¬ InP L

/-- The game value depends on the play so far only through the outcomes it allows. -/
lemma gameVal_congr (G : ℕ → Bool) :
    ∀ (m : ℕ) (bs bs' : List Bool),
      (∀ c : List Bool, c.length = m → G (bitsVal (c ++ bs)) = G (bitsVal (c ++ bs'))) →
      gameVal G m bs = gameVal G m bs' := by
  intro m
  induction m with
  | zero =>
    intro bs bs' h
    simpa [gameVal] using h [] rfl
  | succ m ih =>
    intro bs bs' h
    have hb : ∀ b : Bool, gameVal G m (b :: bs) = gameVal G m (b :: bs') := by
      intro b
      apply ih
      intro c hc
      simpa using h (c ++ [b]) (by simp [hc])
    simp only [gameVal, hb]

/-- If every outcome reachable in `2 P` more moves has the same value, that is the game value. -/
lemma gameVal_const (G : ℕ → Bool) :
    ∀ (P : ℕ) (bs : List Bool) (v : Bool),
      (∀ c : List Bool, c.length = 2 * P → G (bitsVal (c ++ bs)) = v) →
      gameVal G (2 * P) bs = v := by
  intro P
  induction P with
  | zero =>
    intro bs v h
    simpa [gameVal] using h [] rfl
  | succ P ih =>
    intro bs v h
    have hb : ∀ b b' : Bool, gameVal G (2 * P) (b' :: b :: bs) = v := by
      intro b b'
      apply ih
      intro c hc
      simpa using h (c ++ [b', b]) (by simp [hc]; omega)
    rw [show 2 * (P + 1) = 2 * P + 1 + 1 by ring]
    simp only [gameVal, hb, Bool.or_self, Bool.not_not]

lemma sel_dummy (κ : ℕ → Bool) (sel : List Bool → List Bool)
    (hsel : ∀ (b : Bool) (X : List Bool), sel (b :: X) = if κ X.length then b :: sel X else sel X)
    (y : List Bool) (hy : κ y.length = false) :
    ∀ (c : List Bool) (b : Bool), sel (c ++ b :: y) = sel (c ++ false :: y) := by
  intro c
  induction c with
  | nil => intro b; simp [hsel, hy]
  | cons a c ih =>
    intro b
    simp only [List.cons_append, hsel, ih b, List.length_append, List.length_cons]

lemma sel_pad (κ : ℕ → Bool) (sel : List Bool → List Bool)
    (hsel : ∀ (b : Bool) (X : List Bool), sel (b :: X) = if κ X.length then b :: sel X else sel X)
    (y : List Bool) :
    ∀ c : List Bool, (∀ j, j < c.length → κ (y.length + j) = false) → sel (c ++ y) = sel y := by
  intro c
  induction c with
  | nil => intro _; rfl
  | cons a c ih =>
    intro h
    have h1 : κ (c ++ y).length = false := by
      rw [List.length_append, Nat.add_comm]
      exact h c.length (by simp)
    rw [List.cons_append, hsel, h1]
    exact ih (fun j hj => h j (by simp; omega))

lemma ex_split (r : ℕ) (Φ : List Bool → Prop) (S : List Bool) :
    ((∃ t : List Bool, t.length = r ∧ Φ (t ++ false :: S)) ∨
        (∃ t : List Bool, t.length = r ∧ Φ (t ++ true :: S))) ↔
      ∃ t : List Bool, t.length = r + 1 ∧ Φ (t ++ S) := by
  constructor
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact ⟨t ++ [false], by simp [ht], by simpa using h⟩
    · exact ⟨t ++ [true], by simp [ht], by simpa using h⟩
  · rintro ⟨t, ht, h⟩
    have hne : t ≠ [] := by rintro rfl; simp at ht
    rw [← List.dropLast_append_getLast hne] at h
    have hlen : t.dropLast.length = r := by simp [ht]
    cases hb : t.getLast hne
    · left; exact ⟨t.dropLast, hlen, by simpa [hb] using h⟩
    · right; exact ⟨t.dropLast, hlen, by simpa [hb] using h⟩

lemma all_split (r : ℕ) (Φ : List Bool → Prop) (S : List Bool) :
    ((∀ t : List Bool, t.length = r → Φ (t ++ false :: S)) ∧
        (∀ t : List Bool, t.length = r → Φ (t ++ true :: S))) ↔
      ∀ t : List Bool, t.length = r + 1 → Φ (t ++ S) := by
  constructor
  · rintro ⟨h0, h1⟩ t ht
    have hne : t ≠ [] := by rintro rfl; simp at ht
    rw [← List.dropLast_append_getLast hne]
    have hlen : t.dropLast.length = r := by simp [ht]
    cases hb : t.getLast hne
    · simpa using h0 t.dropLast hlen
    · simpa using h1 t.dropLast hlen
  · intro h
    exact ⟨fun t ht => by simpa using h (t ++ [false]) (by simp [ht]),
      fun t ht => by simpa using h (t ++ [true]) (by simp [ht])⟩

/-- A block of `N` rounds in which only the first player's bits are read is an existential
choice of those `N` bits. -/
lemma block_first (G κ : ℕ → Bool) (sel : List Bool → List Bool)
    (hsel : ∀ (b : Bool) (X : List Bool), sel (b :: X) = if κ X.length then b :: sel X else sel X)
    (W' : List Bool → Bool) (hG : ∀ c : List Bool, G (bitsVal c) = W' (sel c))
    (N o m : ℕ) (hκ : ∀ r, r < N → κ (o + 2 * r) = true ∧ κ (o + 2 * r + 1) = false)
    (Φ : List Bool → Prop)
    (hΦ : ∀ X : List Bool, X.length = o + 2 * N → (gameVal G m X = true ↔ Φ (sel X))) :
    ∀ r, r ≤ N → ∀ X : List Bool, X.length = o + 2 * (N - r) →
      (gameVal G (2 * r + m) X = true ↔ ∃ t : List Bool, t.length = r ∧ Φ (t ++ sel X)) := by
  intro r
  induction r with
  | zero =>
    intro _ X hX
    rw [Nat.mul_zero, Nat.zero_add, hΦ X (by omega)]
    constructor
    · intro h; exact ⟨[], rfl, h⟩
    · rintro ⟨t, ht, h⟩
      rw [List.length_eq_zero_iff] at ht
      subst ht
      simpa using h
  | succ r ih =>
    intro hr X hX
    obtain ⟨h1, h2⟩ := hκ (N - r - 1) (by omega)
    have hX' : X.length = o + 2 * (N - r - 1) := by omega
    have hdum : ∀ b : Bool,
        gameVal G (2 * r + m) (true :: b :: X) = gameVal G (2 * r + m) (false :: b :: X) := by
      intro b
      apply gameVal_congr
      intro c _
      rw [hG, hG, sel_dummy κ sel hsel (b :: X) (by simp [hX', h2]) c true]
    have hs2 : ∀ b : Bool, sel (false :: b :: X) = b :: sel X := by
      intro b
      rw [hsel, hsel]
      simp [hX', h1, h2]
    rw [show 2 * (r + 1) + m = 2 * r + m + 1 + 1 by ring]
    simp only [gameVal, hdum, Bool.or_self, Bool.not_not, Bool.or_eq_true]
    rw [ih (by omega) _ (by simp; omega), ih (by omega) _ (by simp; omega), hs2, hs2]
    exact ex_split r Φ (sel X)

/-- A block of `N` rounds in which only the second player's bits are read is a universal
choice of those `N` bits. -/
lemma block_second (G κ : ℕ → Bool) (sel : List Bool → List Bool)
    (hsel : ∀ (b : Bool) (X : List Bool), sel (b :: X) = if κ X.length then b :: sel X else sel X)
    (W' : List Bool → Bool) (hG : ∀ c : List Bool, G (bitsVal c) = W' (sel c))
    (N o m : ℕ) (hκ : ∀ r, r < N → κ (o + 2 * r) = false ∧ κ (o + 2 * r + 1) = true)
    (Φ : List Bool → Prop)
    (hΦ : ∀ X : List Bool, X.length = o + 2 * N → (gameVal G m X = true ↔ Φ (sel X))) :
    ∀ r, r ≤ N → ∀ X : List Bool, X.length = o + 2 * (N - r) →
      (gameVal G (2 * r + m) X = true ↔ ∀ t : List Bool, t.length = r → Φ (t ++ sel X)) := by
  intro r
  induction r with
  | zero =>
    intro _ X hX
    rw [Nat.mul_zero, Nat.zero_add, hΦ X (by omega)]
    constructor
    · intro h t ht
      rw [List.length_eq_zero_iff] at ht
      subst ht
      simpa using h
    · intro h; simpa using h [] rfl
  | succ r ih =>
    intro hr X hX
    obtain ⟨h1, h2⟩ := hκ (N - r - 1) (by omega)
    have hX' : X.length = o + 2 * (N - r - 1) := by omega
    have hdum : gameVal G (2 * r + m + 1) (true :: X) = gameVal G (2 * r + m + 1) (false :: X) := by
      apply gameVal_congr
      intro c _
      rw [hG, hG, sel_dummy κ sel hsel X (by rw [hX']; exact h1) c true]
    have hs2 : ∀ b : Bool, sel (b :: false :: X) = b :: sel X := by
      intro b
      rw [hsel, hsel]
      simp [hX', h1, h2]
    rw [show 2 * (r + 1) + m = 2 * r + m + 1 + 1 by ring]
    simp only [gameVal] at hdum ⊢
    rw [hdum, Bool.or_self]
    simp only [Bool.not_or, Bool.not_not, Bool.and_eq_true]
    rw [ih (by omega) _ (by simp; omega), ih (by omega) _ (by simp; omega), hs2, hs2]
    exact all_split r Φ (sel X)

lemma div_block (N j r : ℕ) (hr : r < N) :
    (2 * N * j + 2 * r) / 2 / N = j ∧ (2 * N * j + 2 * r + 1) / 2 / N = j := by
  have e : 2 * N * j = 2 * (N * j) := by ring
  rw [e]
  generalize hA : N * j = A
  have e1 : (2 * A + 2 * r) / 2 = A + r := by omega
  have e2 : (2 * A + 2 * r + 1) / 2 = A + r := by omega
  have hdiv : (A + r) / N = j := by
    apply Nat.div_eq_of_lt_le
    · rw [← hA, Nat.mul_comm]; omega
    · rw [← hA, Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  rw [e1, e2]
  exact ⟨hdiv, hdiv⟩

/-- The bit game with the extracting referee has the value of the block formula, from every
position at the start of a block. -/
lemma blocks (G κ : ℕ → Bool) (sel : List Bool → List Bool)
    (hsel : ∀ (b : Bool) (X : List Bool), sel (b :: X) = if κ X.length then b :: sel X else sel X)
    (W' : List Bool → Bool) (hG : ∀ c : List Bool, G (bitsVal c) = W' (sel c))
    (N k P : ℕ) (hN : 0 < N)
    (hκ : ∀ t, κ t = decide (t / 2 / N < 2 * k ∧ t % 2 = t / 2 / N % 2))
    (NR : ℕ → List Bool → Prop) (h0 : ∀ bs, NR 0 bs ↔ W' bs = true)
    (hs : ∀ i bs, NR (i + 1) bs ↔
      if i % 2 = 1 then ∃ t : List Bool, t.length = N ∧ NR i (t ++ bs)
      else ∀ t : List Bool, t.length = N → NR i (t ++ bs)) :
    ∀ i, i ≤ 2 * k → ∀ X : List Bool, X.length = 2 * N * (2 * k - i) →
      (gameVal G (2 * N * i + 2 * P) X = true ↔ NR i (sel X)) := by
  intro i
  induction i with
  | zero =>
    intro _ X hX
    rw [Nat.mul_zero, Nat.zero_add, h0]
    have hpad : ∀ c : List Bool, c.length = 2 * P → G (bitsVal (c ++ X)) = W' (sel X) := by
      intro c _
      rw [hG, sel_pad κ sel hsel X c ?_]
      intro j _
      rw [hκ, decide_eq_false_iff_not]
      have hge : 2 * k ≤ (X.length + j) / 2 / N := by
        rw [Nat.le_div_iff_mul_le hN, Nat.le_div_iff_mul_le (by norm_num), hX]
        have : 2 * k * N * 2 = 2 * N * (2 * k - 0) := by rw [Nat.sub_zero]; ring
        omega
      omega
    rw [gameVal_const G P X (W' (sel X)) hpad]
  | succ i ih =>
    intro hi X hX
    obtain ⟨j, hj⟩ : ∃ j, 2 * k - i = j + 1 := ⟨2 * k - i - 1, by omega⟩
    have hXo : X.length = 2 * N * j := by rw [hX]; congr 1; omega
    have hΦ : ∀ X' : List Bool, X'.length = 2 * N * j + 2 * N →
        (gameVal G (2 * N * i + 2 * P) X' = true ↔ NR i (sel X')) := by
      intro X' hX'
      apply ih (by omega) X'
      rw [hX', hj]
      ring
    rw [show 2 * N * (i + 1) + 2 * P = 2 * N + (2 * N * i + 2 * P) by ring, hs]
    have hX2 : X.length = 2 * N * j + 2 * (N - N) := by rw [hXo]; simp
    split_ifs with hpar
    · have hκ1 : ∀ r, r < N → κ (2 * N * j + 2 * r) = true ∧ κ (2 * N * j + 2 * r + 1) = false := by
        intro r hr
        obtain ⟨d1, d2⟩ := div_block N j r hr
        have hp1 : (2 * N * j + 2 * r) % 2 = 0 := by
          rw [show 2 * N * j + 2 * r = 2 * (N * j + r) by ring]; exact Nat.mul_mod_right 2 _
        have hp2 : (2 * N * j + 2 * r + 1) % 2 = 1 := by
          rw [show 2 * N * j + 2 * r + 1 = 2 * (N * j + r) + 1 by ring]; omega
        rw [hκ, hκ, d1, d2, hp1, hp2]
        simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_and]
        refine ⟨⟨by omega, by omega⟩, fun _ => by omega⟩
      have := block_first G κ sel hsel W' hG N (2 * N * j) (2 * N * i + 2 * P) hκ1 (NR i) hΦ
        N le_rfl X hX2
      simpa using this
    · have hκ2 : ∀ r, r < N → κ (2 * N * j + 2 * r) = false ∧ κ (2 * N * j + 2 * r + 1) = true := by
        intro r hr
        obtain ⟨d1, d2⟩ := div_block N j r hr
        have hp1 : (2 * N * j + 2 * r) % 2 = 0 := by
          rw [show 2 * N * j + 2 * r = 2 * (N * j + r) by ring]; exact Nat.mul_mod_right 2 _
        have hp2 : (2 * N * j + 2 * r + 1) % 2 = 1 := by
          rw [show 2 * N * j + 2 * r + 1 = 2 * (N * j + r) + 1 by ring]; omega
        rw [hκ, hκ, d1, d2, hp1, hp2]
        simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_and]
        refine ⟨fun _ => by omega, ⟨by omega, by omega⟩⟩
      have := block_second G κ sel hsel W' hG N (2 * N * j) (2 * N * i + 2 * P) hκ2 (NR i) hΦ
        N le_rfl X hX2
      simpa using this

lemma bitsVal_append (l₁ l₂ : List Bool) :
    bitsVal (l₁ ++ l₂) = bitsVal l₂ + 2 ^ l₂.length * bitsVal l₁ := by
  induction l₁ with
  | nil => simp [bitsVal]
  | cons b l ih =>
    simp only [List.cons_append, bitsVal, ih, List.length_append]
    cases b
    · simp
    · simp [pow_add]; ring

lemma bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
    simp only [bitsVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

lemma bitsVal_surj (N : ℕ) : ∀ v : ℕ, v < 2 ^ N → ∃ t : List Bool, t.length = N ∧ bitsVal t = v := by
  induction N with
  | zero => intro v hv; exact ⟨[], rfl, by simp [bitsVal]; omega⟩
  | succ N ih =>
    intro v hv
    by_cases h : 2 ^ N ≤ v
    · obtain ⟨t, ht, hv'⟩ := ih (v - 2 ^ N) (by rw [pow_succ] at hv; omega)
      exact ⟨true :: t, by simp [ht], by simp [bitsVal, ht, hv']; omega⟩
    · obtain ⟨t, ht, hv'⟩ := ih v (by omega)
      exact ⟨false :: t, by simp [ht], by simp [bitsVal, hv']⟩

lemma sum_split (h : ℕ → ℕ) (n : ℕ) : ∑ u ∈ Finset.range (2 * n), h u =
    ∑ u ∈ Finset.range n, h (2 * u) + ∑ u ∈ Finset.range n, h (2 * u + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

lemma cnt_succ (W0 : ℕ → Bool) (r w e : ℕ) :
    (∑ u ∈ Finset.range (2 ^ (r + 1)), if W0 (w + e * u) = true then 1 else 0) =
      (∑ u ∈ Finset.range (2 ^ r), if W0 (w + 2 * e * u) = true then 1 else 0) +
      (∑ u ∈ Finset.range (2 ^ r), if W0 (w + 1 * e + 2 * e * u) = true then 1 else 0) := by
  rw [pow_succ, mul_comm, sum_split]
  congr 1 <;> refine Finset.sum_congr rfl (fun u _ => ?_) <;> ring_nf

lemma cnt_le (W0 : ℕ → Bool) (r w e : ℕ) :
    (∑ u ∈ Finset.range (2 ^ r), if W0 (w + e * u) = true then 1 else 0) ≤ 2 ^ r := by
  calc _ ≤ ∑ _u ∈ Finset.range (2 ^ r), 1 := Finset.sum_le_sum (fun u _ => by split <;> omega)
    _ = 2 ^ r := by simp

lemma iter_split (N : ℕ) (hN : 0 < N) (f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ)
    (hf : ∀ s c w e : ℕ, f (s, c, w, e) = (s / 2 ^ (2 * N),
      if s / 2 ^ N % 2 = 1 then c - s % 2 ^ N else s % 2 ^ N, w + s / 2 ^ N % 2 * e, 2 * e)) :
    ∀ j a q c w e : ℕ, a < 2 ^ (2 * N * j) →
      f^[j] (a + 2 ^ (2 * N * j) * q, c, w, e) = (q, (f^[j] (a, c, w, e)).2) := by
  intro j
  induction j with
  | zero =>
    intro a q c w e ha
    simp at ha
    subst ha
    simp
  | succ j ih =>
    intro a q c w e ha
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    generalize hZ : 2 * (N' + 1) * j = Z at ih
    have hZ' : 2 * (N' + 1) * (j + 1) = 2 * (N' + 1) + Z := by rw [← hZ]; ring
    rw [hZ'] at ha ⊢
    have h1 : (a + 2 ^ (2 * (N' + 1) + Z) * q) / 2 ^ (2 * (N' + 1)) =
        a / 2 ^ (2 * (N' + 1)) + 2 ^ Z * q := by
      rw [pow_add, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
    have h2 : (a + 2 ^ (2 * (N' + 1) + Z) * q) / 2 ^ (N' + 1) % 2 = a / 2 ^ (N' + 1) % 2 := by
      rw [show 2 ^ (2 * (N' + 1) + Z) * q = 2 ^ (N' + 1) * (2 * (2 ^ (N' + Z) * q)) by
          rw [show 2 * (N' + 1) + Z = (N' + 1) + 1 + (N' + Z) by ring, pow_add, pow_add]; ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    have h3 : (a + 2 ^ (2 * (N' + 1) + Z) * q) % 2 ^ (N' + 1) = a % 2 ^ (N' + 1) := by
      rw [show 2 ^ (2 * (N' + 1) + Z) * q = 2 ^ (N' + 1) * (2 ^ (N' + 1 + Z) * q) by
          rw [show 2 * (N' + 1) + Z = (N' + 1) + (N' + 1 + Z) by ring, pow_add]; ring,
        Nat.add_mul_mod_self_left]
    have ha' : a / 2 ^ (2 * (N' + 1)) < 2 ^ Z := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      rwa [Nat.add_comm]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hf, hf, h1, h2, h3]
    exact ih _ _ _ _ _ ha'

lemma bitsVal_zeros (n : ℕ) : bitsVal (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsVal, ih]

lemma bitsVal_one (n : ℕ) : bitsVal (List.replicate n false ++ [true]) = 1 := by
  rw [bitsVal_append, bitsVal_zeros]
  simp [bitsVal]

lemma protocol (N K c₀ : ℕ) (hN : 0 < N) (hKN : K < N) (f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ)
    (hf : ∀ s c w e : ℕ, f (s, c, w, e) = (s / 2 ^ (2 * N),
      if s / 2 ^ N % 2 = 1 then c - s % 2 ^ N else s % 2 ^ N, w + s / 2 ^ N % 2 * e, 2 * e))
    (W0 : ℕ → Bool) (NR : ℕ → List Bool → Prop)
    (h0 : ∀ bs, NR 0 bs ↔ (f^[K] (bitsVal bs, c₀, 0, 1)).2.1 ≤
      if W0 (f^[K] (bitsVal bs, c₀, 0, 1)).2.2.1 = true then 1 else 0)
    (hs : ∀ i bs, NR (i + 1) bs ↔
      if i % 2 = 1 then ∃ t : List Bool, t.length = N ∧ NR i (t ++ bs)
      else ∀ t : List Bool, t.length = N → NR i (t ++ bs)) :
    ∀ r, r ≤ K → ∀ bs : List Bool, bs.length = 2 * N * (K - r) →
      (NR (2 * r) bs ↔ (f^[K - r] (bitsVal bs, c₀, 0, 1)).2.1 ≤
        ∑ u ∈ Finset.range (2 ^ r), if W0 ((f^[K - r] (bitsVal bs, c₀, 0, 1)).2.2.1 +
          (f^[K - r] (bitsVal bs, c₀, 0, 1)).2.2.2 * u) = true then 1 else 0) := by
  intro r
  induction r with
  | zero =>
    intro _ bs _
    rw [Nat.mul_zero, h0, Nat.sub_zero, pow_zero, Finset.sum_range_one, Nat.mul_zero,
      Nat.add_zero]
  | succ r ih =>
    intro hr bs hbs
    obtain ⟨j, hj⟩ : ∃ j, K - r = j + 1 := ⟨K - r - 1, by omega⟩
    have hj' : K - (r + 1) = j := by omega
    rw [hj'] at hbs ⊢
    generalize hS : (f^[j] (bitsVal bs, c₀, 0, 1)).2 = S
    obtain ⟨c, w, e⟩ := S
    have key : ∀ t₁ t₂ : List Bool, t₁.length = N → t₂.length = N →
        (f^[K - r] (bitsVal (t₂ ++ (t₁ ++ bs)), c₀, 0, 1)).2 =
          (if bitsVal t₂ % 2 = 1 then c - bitsVal t₁ else bitsVal t₁,
            w + bitsVal t₂ % 2 * e, 2 * e) := by
      intro t₁ t₂ h₁ h₂
      have hv := bitsVal_lt t₁
      rw [h₁] at hv
      have hb : bitsVal (t₂ ++ (t₁ ++ bs)) =
          bitsVal bs + 2 ^ (2 * N * j) * (bitsVal t₁ + 2 ^ N * bitsVal t₂) := by
        rw [bitsVal_append, bitsVal_append, List.length_append, hbs, h₁, pow_add]
        ring
      have hlt := bitsVal_lt bs
      rw [hbs] at hlt
      rw [hj, Function.iterate_succ_apply', hb, iter_split N hN f hf j _ _ _ _ _ hlt, hS, hf]
      have e1 : (bitsVal t₁ + 2 ^ N * bitsVal t₂) / 2 ^ N = bitsVal t₂ := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hv, Nat.zero_add]
      have e2 : (bitsVal t₁ + 2 ^ N * bitsVal t₂) % 2 ^ N = bitsVal t₁ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
      simp only [e1, e2]
    have hlen : ∀ t₁ t₂ : List Bool, t₁.length = N → t₂.length = N →
        (t₂ ++ (t₁ ++ bs)).length = 2 * N * (K - r) := by
      intro t₁ t₂ h₁ h₂
      rw [hj]
      simp only [List.length_append, h₁, h₂, hbs]
      ring
    obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hall : ∀ t₁ : List Bool, t₁.length = N →
        (NR (2 * r + 1) (t₁ ++ bs) ↔
          (bitsVal t₁ ≤ ∑ u ∈ Finset.range (2 ^ r),
              if W0 (w + 2 * e * u) = true then 1 else 0) ∧
          (c - bitsVal t₁ ≤ ∑ u ∈ Finset.range (2 ^ r),
              if W0 (w + 1 * e + 2 * e * u) = true then 1 else 0)) := by
      intro t₁ h₁
      rw [hs, if_neg (by omega)]
      have l0 : (List.replicate N false).length = N := by simp
      have l1 : (List.replicate N' false ++ [true]).length = N := by simp [hN']
      constructor
      · intro h
        have h0' := h _ l0
        have h1' := h _ l1
        rw [ih (by omega) _ (hlen _ _ h₁ l0), key _ _ h₁ l0, bitsVal_zeros] at h0'
        rw [ih (by omega) _ (hlen _ _ h₁ l1), key _ _ h₁ l1, bitsVal_one] at h1'
        exact ⟨by simpa using h0', by simpa using h1'⟩
      · rintro ⟨hA, hB⟩ t₂ h₂
        rw [ih (by omega) _ (hlen _ _ h₁ h₂), key _ _ h₁ h₂]
        rcases Nat.mod_two_eq_zero_or_one (bitsVal t₂) with hb | hb
        · rw [hb]; simpa using hA
        · rw [hb]; simpa using hB
    show NR (2 * (r + 1)) bs ↔ c ≤ ∑ u ∈ Finset.range (2 ^ (r + 1)),
      if W0 (w + e * u) = true then 1 else 0
    rw [cnt_succ, show 2 * (r + 1) = 2 * r + 1 + 1 by ring, hs, if_pos (by omega)]
    constructor
    · rintro ⟨t₁, h₁, h⟩
      rw [hall t₁ h₁] at h
      omega
    · intro h
      have hA := cnt_le W0 r w (2 * e)
      have hlt : 2 ^ r < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by omega)
      obtain ⟨t₁, h₁, hv⟩ := bitsVal_surj N (min c (∑ u ∈ Finset.range (2 ^ r),
        if W0 (w + 2 * e * u) = true then 1 else 0)) (by omega)
      refine ⟨t₁, h₁, (hall t₁ h₁).2 ⟨?_, ?_⟩⟩ <;> omega

/-- The degree `2 (d + 1) (d + 2) + 4 d + 3` gives enough rounds for `2 m` blocks of `m + 1`
rounds, `m = n ^ d + d`. -/
lemma horizon (n d : ℕ) :
    2 * (n ^ d + d) * (n ^ d + d + 1) ≤
      n ^ (2 * (d + 1) * (d + 2) + 4 * d + 3) + (2 * (d + 1) * (d + 2) + 4 * d + 3) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : n ^ d ≤ 1 := pow_le_one₀ (Nat.zero_le n) (by omega)
    have h2 : 2 * (n ^ d + d) * (n ^ d + d + 1) ≤ 2 * (1 + d) * (1 + d + 1) := by
      have := Nat.mul_le_mul (Nat.add_le_add_right h1 d) (Nat.add_le_add_right
        (Nat.add_le_add_right h1 d) 1)
      nlinarith
    have h3 : 2 * (1 + d) * (1 + d + 1) = 2 * (d + 1) * (d + 2) := by ring
    omega
  · have a1 : 1 ≤ n ^ d := Nat.one_le_pow _ _ (by omega)
    have hd1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hd2 : d + 2 ≤ 2 ^ (d + 1) := by
      have := Nat.lt_two_pow_self (n := d + 1)
      omega
    have hp : n ^ d * n ^ d * 2 ^ (2 * d + 3) ≤ n ^ (2 * (d + 1) * (d + 2) + 4 * d + 3) := by
      calc n ^ d * n ^ d * 2 ^ (2 * d + 3) ≤ n ^ d * n ^ d * n ^ (2 * d + 3) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
        _ = n ^ (4 * d + 3) := by rw [← pow_add, ← pow_add]; ring_nf
        _ ≤ n ^ (2 * (d + 1) * (d + 2) + 4 * d + 3) :=
            Nat.pow_le_pow_right (by omega) (by omega)
    have e1 : n ^ d + d ≤ n ^ d * (d + 1) := by nlinarith
    have e2 : n ^ d + d + 1 ≤ n ^ d * (d + 2) := by nlinarith
    have e3 : 2 * (d + 1) * (d + 2) ≤ 2 ^ (2 * d + 3) := by
      rw [show 2 * d + 3 = d + (d + 1) + 2 by ring, pow_add, pow_add]
      nlinarith
    calc 2 * (n ^ d + d) * (n ^ d + d + 1) ≤ 2 * (n ^ d * (d + 1)) * (n ^ d * (d + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ e1) e2
      _ = n ^ d * n ^ d * (2 * (d + 1) * (d + 2)) := by ring
      _ ≤ n ^ d * n ^ d * 2 ^ (2 * d + 3) := Nat.mul_le_mul_left _ e3
      _ ≤ _ := by omega

theorem main : H1 → H2 → OMA.R_opg_p_vs_pspace_R1.H2 := by
  rintro h1 ⟨d, W, hW, hL⟩
  obtain ⟨V, hV, hVW⟩ := h1 d W hW
  refine ⟨2 * (d + 1) * (d + 2) + 4 * d + 3, V, hV, hL _ ?_⟩
  intro x
  have hVx := hVW x
  have hHor := horizon (encodeNat x).length d
  set M := (encodeNat x).length ^ d + d with hM
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [hM, h]
    · omega
  obtain ⟨P, hP⟩ : ∃ P, (encodeNat x).length ^ (2 * (d + 1) * (d + 2) + 4 * d + 3) +
      (2 * (d + 1) * (d + 2) + 4 * d + 3) = 2 * M * (M + 1) + P :=
    ⟨_, (Nat.add_sub_cancel' hHor).symm⟩
  rw [hP, show 2 * (2 * M * (M + 1) + P) = 2 * (M + 1) * (2 * M) + 2 * P by ring]
  have hsel : ∀ (b : Bool) (X : List Bool),
      ((((b :: X).reverse.zipIdx.filter fun p =>
          decide (p.2 / 2 / (M + 1) < 2 * M ∧ p.2 % 2 = p.2 / 2 / (M + 1) % 2)).map
            Prod.fst).reverse) =
        if decide (X.length / 2 / (M + 1) < 2 * M ∧ X.length % 2 = X.length / 2 / (M + 1) % 2)
        then b :: (((X.reverse.zipIdx.filter fun p =>
          decide (p.2 / 2 / (M + 1) < 2 * M ∧ p.2 % 2 = p.2 / 2 / (M + 1) % 2)).map
            Prod.fst).reverse)
        else (((X.reverse.zipIdx.filter fun p =>
          decide (p.2 / 2 / (M + 1) < 2 * M ∧ p.2 % 2 = p.2 / 2 / (M + 1) % 2)).map
            Prod.fst).reverse) := by
    intro b X
    rw [List.reverse_cons, List.zipIdx_append, List.zipIdx_singleton, List.filter_append]
    by_cases h : X.length / 2 / (M + 1) < 2 * M ∧ X.length % 2 = X.length / 2 / (M + 1) % 2
    · simp [h]
    · simp [h]
  have key := blocks (fun r => V (Nat.pair x r))
    (fun t => decide (t / 2 / (M + 1) < 2 * M ∧ t % 2 = t / 2 / (M + 1) % 2))
    (fun X => ((X.reverse.zipIdx.filter fun p =>
      decide (p.2 / 2 / (M + 1) < 2 * M ∧ p.2 % 2 = p.2 / 2 / (M + 1) % 2)).map
        Prod.fst).reverse)
    hsel
    (fun l => (fun z : ℕ × ℕ × ℕ × ℕ =>
            decide (z.2.1 ≤ if W (Nat.pair x z.2.2.1) = true then 1 else 0))
          ((fun z : ℕ × ℕ × ℕ × ℕ =>
              (z.1 / 2 ^ (2 * (M + 1)),
                if z.1 / 2 ^ (M + 1) % 2 = 1 then z.2.1 - z.1 % 2 ^ (M + 1)
                else z.1 % 2 ^ (M + 1),
                z.2.2.1 + z.1 / 2 ^ (M + 1) % 2 * z.2.2.2, 2 * z.2.2.2))^[M]
            (bitsVal l, 2 ^ M / 2 + 1, 0, 1)))
    hVx (M + 1) M P (by omega) (fun _ => rfl)
    (fun i => Nat.rec (motive := fun _ => List Bool → Prop)
      (fun bs => (fun l => (fun z : ℕ × ℕ × ℕ × ℕ =>
            decide (z.2.1 ≤ if W (Nat.pair x z.2.2.1) = true then 1 else 0))
          ((fun z : ℕ × ℕ × ℕ × ℕ =>
              (z.1 / 2 ^ (2 * (M + 1)),
                if z.1 / 2 ^ (M + 1) % 2 = 1 then z.2.1 - z.1 % 2 ^ (M + 1)
                else z.1 % 2 ^ (M + 1),
                z.2.2.1 + z.1 / 2 ^ (M + 1) % 2 * z.2.2.2, 2 * z.2.2.2))^[M]
            (bitsVal l, 2 ^ M / 2 + 1, 0, 1))) bs = true)
      (fun i g bs => if i % 2 = 1 then
          ∃ t : List Bool, t.length = M + 1 ∧ g (t ++ bs)
        else
          ∀ t : List Bool, t.length = M + 1 → g (t ++ bs)) i)
    (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (2 * M) le_rfl [] (by simp)
  have hp := protocol (M + 1) M (2 ^ M / 2 + 1) (by omega) (by omega)
    (fun z : ℕ × ℕ × ℕ × ℕ =>
      (z.1 / 2 ^ (2 * (M + 1)),
        if z.1 / 2 ^ (M + 1) % 2 = 1 then z.2.1 - z.1 % 2 ^ (M + 1) else z.1 % 2 ^ (M + 1),
        z.2.2.1 + z.1 / 2 ^ (M + 1) % 2 * z.2.2.2, 2 * z.2.2.2))
    (fun _ _ _ _ => rfl) (fun w => W (Nat.pair x w))
    (fun i => Nat.rec (motive := fun _ => List Bool → Prop)
      (fun bs => (fun l => (fun z : ℕ × ℕ × ℕ × ℕ =>
            decide (z.2.1 ≤ if W (Nat.pair x z.2.2.1) = true then 1 else 0))
          ((fun z : ℕ × ℕ × ℕ × ℕ =>
              (z.1 / 2 ^ (2 * (M + 1)),
                if z.1 / 2 ^ (M + 1) % 2 = 1 then z.2.1 - z.1 % 2 ^ (M + 1)
                else z.1 % 2 ^ (M + 1),
                z.2.2.1 + z.1 / 2 ^ (M + 1) % 2 * z.2.2.2, 2 * z.2.2.2))^[M]
            (bitsVal l, 2 ^ M / 2 + 1, 0, 1))) bs = true)
      (fun i g bs => if i % 2 = 1 then
          ∃ t : List Bool, t.length = M + 1 ∧ g (t ++ bs)
        else
          ∀ t : List Bool, t.length = M + 1 → g (t ++ bs)) i)
    (fun _ => decide_eq_true_iff) (fun _ _ => Iff.rfl) M le_rfl [] (by simp)
  rw [key]
  refine (hp.trans ?_)
  rw [Nat.sub_self, Function.iterate_zero, id, Finset.card_filter]
  simp only [Nat.zero_add, Nat.one_mul]
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ M = 2 * q := ⟨2 ^ (M - 1), by rw [← pow_succ']; congr 1; omega⟩
  rw [hq]
  omega

end OMA.R_opg_p_vs_pspace_R1_H2_R4
