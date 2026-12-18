import OMAReductions.R_opg_p_vs_pspace_R1

/-!
# The polynomial hierarchy inside the alternating bit game: `P ≠ PH` implies `R1.H2`

`R1.H2` asks for a polynomial-time referee whose alternating bit game of horizon
`2 * (n ^ d + d)` (with `n` the bit length of the input) defines a language outside `P`.
This reduction realises the classical inclusion `PH ⊆ PSPACE` inside that game. The hypothesis
it leaves open, `H2`, is `P ≠ PH`: some language with a constant number `2 k` of alternating
blocks of polynomially many bits is not in `P`. By the Meyer–Stockmeyer collapse it is
equivalent to `P ≠ NP`; the point of this step is that a language outside `P` found at any
constant level of the hierarchy (for instance at the second level, with `k = 1`) now gives the
target directly, without first collapsing the hierarchy to `NP`.

The bit game is cut into `2 k` blocks of `N = n ^ d + d` rounds (a round is one move of each
player), followed by padding rounds. In block `j` (counted from the start) only the bits of the
first player (`j` even) or of the second player (`j` odd) are read; the other bits and the
padding are dummy moves. `main` proves by induction (over the blocks, and inside a block over the
rounds) that the value of the bit game is the value of the block formula
`∃ y₁ ∀ y₂ … ∃ y_{2k-1} ∀ y_{2k}, W ⟨x, y₁ … y_{2k}⟩`:
a dummy move does not change the value (`gameVal_congr`), so a block owned by the player to move
is an existential choice of its `N` bits and a block owned by the other player is a universal one.
It also chooses the degree `D = 2 k (d + 1) + d` so that the horizon `n ^ D + D` covers the
`2 k N` rounds of the blocks, and shows that the padding rounds do not change the value.

Moves are listed most recent first, as in `gameVal`; in a chronological play `c`, the move at
position `t` belongs to the first player iff `t` is even, and it lies in block `t / 2 / N`.

Hypotheses:
* `H1` (bit extraction, a polynomial-time machine construction): for every polynomial-time `W`
  there is a polynomial-time `V` that, on the code of a play, keeps exactly the bits of the
  owners of the first `2 k` blocks (positions `t` with `t / 2 / N < 2 k` and
  `t % 2 = t / 2 / N % 2`), packs them in order and runs `W` on the packed code. The packed code
  depends only on the code of the play, since extra leading (most recent) `false` moves only add
  leading zeros.
* `H2` (`P ≠ PH` in the statement's encoding): for some `k`, `d` and polynomial-time `W`, the
  language `x ↦ ∃ y₁ ∀ y₂ … ∀ y_{2k}, W ⟨x, bitsVal (y_{2k} ++ … ++ y₁)⟩` (each `yᵢ` a list of
  `n ^ d + d` bits) is not in `P`.
-/

namespace OMA.R_opg_p_vs_pspace_R1_H2_R3

open OMA.S_opg_p_vs_pspace Computability

/-- A polynomial-time referee can extract, from the code of a play, the bits of the owners of the
first `2 k` blocks of `n ^ d + d` rounds, and run a given polynomial-time referee on them. -/
def H1 : Prop :=
  ∀ (k d : ℕ) (W : ℕ → Bool), InP W → ∃ V : ℕ → Bool, InP V ∧
    ∀ (x : ℕ) (c : List Bool),
      V (Nat.pair x (bitsVal c)) =
        W (Nat.pair x (bitsVal ((c.reverse.zipIdx.filter fun p =>
          decide (p.2 / 2 / ((encodeNat x).length ^ d + d) < 2 * k ∧
            p.2 % 2 = p.2 / 2 / ((encodeNat x).length ^ d + d) % 2)).map Prod.fst).reverse))

/-- `P ≠ PH`: for some number `2 k` of alternating blocks of `n ^ d + d` bits and some
polynomial-time referee `W`, the language `∃ y₁ ∀ y₂ … ∀ y_{2k}, W ⟨x, code of the blocks⟩`
is not decidable in polynomial time. -/
def H2 : Prop :=
  ∃ (k d : ℕ) (W : ℕ → Bool), InP W ∧
    ∀ L : ℕ → Bool,
      (∀ x : ℕ, L x = true ↔
        Nat.rec (motive := fun _ => List Bool → Prop)
          (fun bs => W (Nat.pair x (bitsVal bs)) = true)
          (fun i g bs => if i % 2 = 1 then
              ∃ t : List Bool, t.length = (encodeNat x).length ^ d + d ∧ g (t ++ bs)
            else
              ∀ t : List Bool, t.length = (encodeNat x).length ^ d + d → g (t ++ bs))
          (2 * k) []) →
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

/-- The degree `2 k (d + 1) + d` gives enough rounds for `2 k` blocks of `n ^ d + d` rounds. -/
lemma horizon (n k d : ℕ) :
    2 * k * (n ^ d + d) ≤ n ^ (2 * k * (d + 1) + d) + (2 * k * (d + 1) + d) := by
  have key : 2 * k * n ^ d ≤ n ^ (2 * k * (d + 1) + d) + 2 * k := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have h1 : n ^ d ≤ 1 := pow_le_one₀ (Nat.zero_le n) (by omega)
      calc 2 * k * n ^ d ≤ 2 * k * 1 := Nat.mul_le_mul_left _ h1
        _ ≤ n ^ (2 * k * (d + 1) + d) + 2 * k := by omega
    · rw [pow_add]
      have h1 : 2 * k < 2 ^ (2 * k) := Nat.lt_two_pow_self
      have h2 : 2 ^ (2 * k) ≤ 2 ^ (2 * k * (d + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      have h3 : 2 ^ (2 * k * (d + 1)) ≤ n ^ (2 * k * (d + 1)) := Nat.pow_le_pow_left hn _
      have h4 : 2 * k ≤ n ^ (2 * k * (d + 1)) := by omega
      nlinarith [Nat.mul_le_mul_right (n ^ d) h4]
  nlinarith

theorem main : H1 → H2 → OMA.R_opg_p_vs_pspace_R1.H2 := by
  rintro h1 ⟨k, d, W, hW, hL⟩
  obtain ⟨V, hV, hVW⟩ := h1 k d W hW
  refine ⟨2 * k * (d + 1) + d, V, hV, hL _ ?_⟩
  intro x
  have hN : 0 < (encodeNat x).length ^ d + d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · omega
  obtain ⟨P, hP⟩ : ∃ P, (encodeNat x).length ^ (2 * k * (d + 1) + d) + (2 * k * (d + 1) + d) =
      2 * k * ((encodeNat x).length ^ d + d) + P :=
    ⟨_, (Nat.add_sub_cancel' (horizon (encodeNat x).length k d)).symm⟩
  rw [hP, show 2 * (2 * k * ((encodeNat x).length ^ d + d) + P) =
    2 * ((encodeNat x).length ^ d + d) * (2 * k) + 2 * P by ring]
  have hsel : ∀ (b : Bool) (X : List Bool),
      ((((b :: X).reverse.zipIdx.filter fun p =>
          decide (p.2 / 2 / ((encodeNat x).length ^ d + d) < 2 * k ∧
            p.2 % 2 = p.2 / 2 / ((encodeNat x).length ^ d + d) % 2)).map Prod.fst).reverse) =
        if decide (X.length / 2 / ((encodeNat x).length ^ d + d) < 2 * k ∧
            X.length % 2 = X.length / 2 / ((encodeNat x).length ^ d + d) % 2)
        then b :: (((X.reverse.zipIdx.filter fun p =>
          decide (p.2 / 2 / ((encodeNat x).length ^ d + d) < 2 * k ∧
            p.2 % 2 = p.2 / 2 / ((encodeNat x).length ^ d + d) % 2)).map Prod.fst).reverse)
        else (((X.reverse.zipIdx.filter fun p =>
          decide (p.2 / 2 / ((encodeNat x).length ^ d + d) < 2 * k ∧
            p.2 % 2 = p.2 / 2 / ((encodeNat x).length ^ d + d) % 2)).map Prod.fst).reverse) := by
    intro b X
    rw [List.reverse_cons, List.zipIdx_append, List.zipIdx_singleton, List.filter_append]
    by_cases h : X.length / 2 / ((encodeNat x).length ^ d + d) < 2 * k ∧
        X.length % 2 = X.length / 2 / ((encodeNat x).length ^ d + d) % 2
    · simp [h]
    · simp [h]
  have key := blocks (fun r => V (Nat.pair x r))
    (fun t => decide (t / 2 / ((encodeNat x).length ^ d + d) < 2 * k ∧
      t % 2 = t / 2 / ((encodeNat x).length ^ d + d) % 2))
    (fun X => ((X.reverse.zipIdx.filter fun p =>
      decide (p.2 / 2 / ((encodeNat x).length ^ d + d) < 2 * k ∧
        p.2 % 2 = p.2 / 2 / ((encodeNat x).length ^ d + d) % 2)).map Prod.fst).reverse)
    hsel (fun s => W (Nat.pair x (bitsVal s))) (fun c => hVW x c)
    ((encodeNat x).length ^ d + d) k P hN (fun _ => rfl)
    (fun i => Nat.rec (motive := fun _ => List Bool → Prop)
      (fun bs => W (Nat.pair x (bitsVal bs)) = true)
      (fun i g bs => if i % 2 = 1 then
          ∃ t : List Bool, t.length = (encodeNat x).length ^ d + d ∧ g (t ++ bs)
        else
          ∀ t : List Bool, t.length = (encodeNat x).length ^ d + d → g (t ++ bs)) i)
    (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (2 * k) le_rfl [] (by simp)
  exact key

end OMA.R_opg_p_vs_pspace_R1_H2_R3
