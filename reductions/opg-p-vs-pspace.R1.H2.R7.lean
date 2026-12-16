import OMAReductions.R_opg_p_vs_pspace_R1

/-!
# Deterministic polynomial space inside the alternating bit game: Savitch's midpoint protocol

`R1.H2` asks for a polynomial-time referee whose alternating bit game of horizon
`2 * (n ^ D + D)` (with `n` the bit length of the input) defines a language outside `P`.
The statement models `PSPACE` by alternating games (`PSPACE = AP`). This reduction proves the
half of that characterisation that turns a deterministic polynomial-space computation into such
a game (Stockmeyer–Meyer, via Savitch's midpoint recursion). The hypothesis it leaves open,
`H2`, is `P ≠ PSPACE` stated directly for deterministic space-bounded computation: for some
polynomial-time step function `δ` and `N = n ^ d + d`, the language "the configuration reached
from `0` after `2 ^ N` steps of `c ↦ δ ⟨x, c⟩ mod 2 ^ N` is odd (accepting)" is not in `P`.
Every polynomial-space machine has this form (configurations are `N`-bit numbers, the accept
flag is bit `0`, configuration `0` is a start marker that `δ` maps to the start configuration
on `x`, and the halting configurations are made absorbing), and conversely such a language is
decided in space `O(N)` by iterating `δ`. So `H2` is equivalent to the target, and a lower
bound proved for any concrete space-bounded computation now gives `R1.H2` directly.

The protocol: the first player names the final configuration `B` (it must be odd), which turns
the claim into `T^[2 ^ N] 0 = B` with `T c = δ ⟨x, c⟩ mod 2 ^ N`. In each of the `N` steps the
current claim `T^[2 ^ (t + 1)] A = B` is split at a midpoint `M` named by the first player
(`N` bits), and the second player picks the half `T^[2 ^ t] A = M` or `T^[2 ^ t] M = B` (one
bit). After `N` steps the referee checks the remaining claim `T A = B` with one evaluation of
`δ`. A true claim splits into two true halves (take the true midpoint); if the claim is false,
then for every midpoint at least one half is false.

The game is cut into `2 (N + 1)` blocks of `N` rounds (a round is one move of each player).
Block `1` holds `B`, block `2` is a dummy block of the second player, and blocks `2 i + 1`
and `2 i + 2` hold the `i`-th midpoint and the `i`-th direction bit (the lowest bit of the
block). The block lemmas (`blocks`, `block_first`, `block_second`, `gameVal_congr`,
`gameVal_const`) are those of the sibling step `R1.H2.R3`; they turn the game into the
alternating block formula, and `protocol` evaluates that formula. The degree
`D = 2 (d + 1) (d + 2) + 2 d + 3` gives enough rounds (`horizon`).

Hypotheses:
* `H1` (referee construction, a polynomial-time machine): for every `d` and polynomial-time
  `δ` there is a polynomial-time `V` which, on the code of a play, keeps the bits of the owners
  of the first `2 (N + 1)` blocks (as in `R1.H2.R3.H1`, now with `N + 1` block pairs), packs
  them into `z`, and accepts iff `z mod 2 ^ N` is odd and `δ ⟨x, A⟩ mod 2 ^ N = B` for the
  final state `(A, B)` of `N` iterations of
  `(s, a, b) ↦ (s / 4 ^ N, dir ? s mod 2 ^ N : a, dir ? b : s mod 2 ^ N)`
  (with `dir = s / 2 ^ N mod 2`) from `(z / 4 ^ N, 0, z mod 2 ^ N)`. That is `N` iterations of
  arithmetic on numbers of `O(N ^ 2)` bits and one call of `δ`.
* `H2` (`P ≠ PSPACE` for deterministic iteration): as above.
-/

namespace OMA.R_opg_p_vs_pspace_R1_H2_R7

open OMA.S_opg_p_vs_pspace Computability

/-- A polynomial-time referee can extract the blocks of a play and run Savitch's midpoint
check on them: `N` halving steps of the claim, then one evaluation of the step function `δ`. -/
def H1 : Prop :=
  ∀ (d : ℕ) (δ : ℕ → ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode δ) →
    ∃ V : ℕ → Bool, InP V ∧
      ∀ (x : ℕ) (c : List Bool),
        let N := (encodeNat x).length ^ d + d
        V (Nat.pair x (bitsVal c)) =
          (fun z : ℕ => (fun st : ℕ × ℕ × ℕ =>
              decide (z % 2 ^ N % 2 = 1 ∧ δ (Nat.pair x st.2.1) % 2 ^ N = st.2.2))
            ((fun st : ℕ × ℕ × ℕ =>
                (st.1 / 2 ^ (2 * N), if st.1 / 2 ^ N % 2 = 1 then st.1 % 2 ^ N else st.2.1,
                  if st.1 / 2 ^ N % 2 = 1 then st.2.2 else st.1 % 2 ^ N))^[N]
              (z / 2 ^ (2 * N), 0, z % 2 ^ N)))
          (bitsVal ((c.reverse.zipIdx.filter fun p =>
            decide (p.2 / 2 / N < 2 * (N + 1) ∧ p.2 % 2 = p.2 / 2 / N % 2)).map Prod.fst).reverse)

/-- `P ≠ PSPACE` for deterministic polynomial-space computation: for some `d` and some
polynomial-time step function `δ`, the language "the configuration reached from `0` after
`2 ^ N` steps of `c ↦ δ ⟨x, c⟩ mod 2 ^ N` is odd" (with `N = n ^ d + d`) is not in `P`. -/
def H2 : Prop :=
  ∃ (d : ℕ) (δ : ℕ → ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode δ) ∧
    ∀ L : ℕ → Bool,
      (∀ x : ℕ, L x = true ↔
        ((fun c : ℕ => δ (Nat.pair x c) % 2 ^ ((encodeNat x).length ^ d + d))^[
          2 ^ ((encodeNat x).length ^ d + d)] 0) % 2 = 1) →
      ¬ InP L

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

/-- The referee's state after `j` steps does not depend on the code beyond its first `2 N j`
bits. -/
lemma iter_split (N : ℕ) (hN : 0 < N) (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (hf : ∀ s a b : ℕ, f (s, a, b) = (s / 2 ^ (2 * N),
      if s / 2 ^ N % 2 = 1 then s % 2 ^ N else a, if s / 2 ^ N % 2 = 1 then b else s % 2 ^ N)) :
    ∀ j s q a b : ℕ, s < 2 ^ (2 * N * j) →
      f^[j] (s + 2 ^ (2 * N * j) * q, a, b) = (q, (f^[j] (s, a, b)).2) := by
  intro j
  induction j with
  | zero =>
    intro s q a b hs
    simp at hs
    subst hs
    simp
  | succ j ih =>
    intro s q a b hs
    have hE : 2 ^ (2 * N * (j + 1)) = 2 ^ N * 2 ^ N * 2 ^ (2 * N * j) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [hE] at hs ⊢
    have hF2 : 2 ^ N % 2 = 0 := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [pow_succ]; simp
    have hEE : 2 ^ (2 * N) = 2 ^ N * 2 ^ N := by rw [← pow_add]; congr 1; ring
    have h1 : (s + 2 ^ N * 2 ^ N * 2 ^ (2 * N * j) * q) / 2 ^ (2 * N) =
        s / 2 ^ (2 * N) + 2 ^ (2 * N * j) * q := by
      rw [hEE, mul_assoc (2 ^ N * 2 ^ N), Nat.add_mul_div_left _ _ (by positivity)]
    have h2 : (s + 2 ^ N * 2 ^ N * 2 ^ (2 * N * j) * q) / 2 ^ N % 2 = s / 2 ^ N % 2 := by
      rw [mul_assoc, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod,
        Nat.mul_mod, hF2]
      simp
    have h3 : (s + 2 ^ N * 2 ^ N * 2 ^ (2 * N * j) * q) % 2 ^ N = s % 2 ^ N := by
      rw [mul_assoc, mul_assoc, Nat.add_mul_mod_self_left]
    have hs' : s / 2 ^ (2 * N) < 2 ^ (2 * N * j) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), hEE]
      linarith
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hf, hf, h1, h2, h3]
    exact ih _ _ _ _ hs'

lemma iterate_lt (N : ℕ) (T : ℕ → ℕ) (hT : ∀ c, T c < 2 ^ N) (t a : ℕ) :
    T^[2 ^ t] a < 2 ^ N := by
  obtain ⟨e, he⟩ : ∃ e, 2 ^ t = e + 1 := ⟨2 ^ t - 1, by have := Nat.one_le_two_pow (n := t); omega⟩
  rw [he, Function.iterate_succ_apply']
  exact hT _

/-- Savitch's midpoint protocol: from the start of the step with `t` halvings left, the first
player wins iff the referee's current claim `T^[2^t] A = B` is true (and the claimed final
configuration is accepting). -/
lemma protocol (N : ℕ) (hN : 0 < N) (T : ℕ → ℕ) (hT : ∀ c, T c < 2 ^ N)
    (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (hf : ∀ s a b : ℕ, f (s, a, b) = (s / 2 ^ (2 * N),
      if s / 2 ^ N % 2 = 1 then s % 2 ^ N else a, if s / 2 ^ N % 2 = 1 then b else s % 2 ^ N))
    (NR : ℕ → List Bool → Prop)
    (h0 : ∀ bs, NR 0 bs ↔ (bitsVal bs % 2 ^ N % 2 = 1 ∧
      T (f^[N] (bitsVal bs / 2 ^ (2 * N), 0, bitsVal bs % 2 ^ N)).2.1 =
        (f^[N] (bitsVal bs / 2 ^ (2 * N), 0, bitsVal bs % 2 ^ N)).2.2))
    (hs : ∀ i bs, NR (i + 1) bs ↔
      if i % 2 = 1 then ∃ t : List Bool, t.length = N ∧ NR i (t ++ bs)
      else ∀ t : List Bool, t.length = N → NR i (t ++ bs)) :
    ∀ t, t ≤ N → ∀ bs : List Bool, bs.length = 2 * N * (N - t + 1) →
      (NR (2 * t) bs ↔ (bitsVal bs % 2 ^ N % 2 = 1 ∧
        T^[2 ^ t] (f^[N - t] (bitsVal bs / 2 ^ (2 * N), 0, bitsVal bs % 2 ^ N)).2.1 =
          (f^[N - t] (bitsVal bs / 2 ^ (2 * N), 0, bitsVal bs % 2 ^ N)).2.2)) := by
  intro t
  induction t with
  | zero =>
    intro _ bs _
    rw [Nat.mul_zero, h0, Nat.sub_zero, pow_zero, Function.iterate_one]
  | succ t ih =>
    intro ht bs hbs
    have e1 : ∀ bs', NR (2 * t + 1) bs' ↔ ∀ d : List Bool, d.length = N → NR (2 * t) (d ++ bs') :=
      fun bs' => by rw [hs, if_neg (by omega)]
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, hs, if_pos (by omega)]
    simp only [e1]
    obtain ⟨j, hj⟩ : ∃ j, N - (t + 1) = j := ⟨_, rfl⟩
    have hj1 : N - t = j + 1 := by omega
    have hL : bs.length = 2 * N * (j + 1) := by rw [hbs, ← hj]
    have hlen : ∀ m d : List Bool, m.length = N → d.length = N →
        (d ++ (m ++ bs)).length = 2 * N * (N - t + 1) := by
      intro m d hm hd
      simp only [List.length_append, hm, hd, hL, hj1]
      ring
    generalize hu : bitsVal bs = u
    have hu_lt : u < 2 ^ (2 * N) * 2 ^ (2 * N * j) := by
      rw [← hu, ← pow_add]
      have := bitsVal_lt bs
      rw [hL] at this
      convert this using 2
      ring
    have hEE : 2 ^ (2 * N) = 2 ^ N * 2 ^ N := by rw [← pow_add]; congr 1; ring
    have hval : ∀ m d : List Bool, m.length = N → d.length = N →
        bitsVal (d ++ (m ++ bs)) =
          u + 2 ^ (2 * N) * (2 ^ (2 * N * j) * (bitsVal m + 2 ^ N * bitsVal d)) := by
      intro m d hm hd
      rw [bitsVal_append, bitsVal_append, List.length_append, hm, hL, hu]
      have : 2 ^ (N + 2 * N * (j + 1)) = 2 ^ (2 * N) * 2 ^ (2 * N * j) * 2 ^ N := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rw [this, show 2 ^ (2 * N * (j + 1)) = 2 ^ (2 * N) * 2 ^ (2 * N * j) by
        rw [← pow_add]; congr 1; ring]
      ring
    have hstate : ∀ m d : List Bool, m.length = N → d.length = N →
        (bitsVal (d ++ (m ++ bs)) % 2 ^ N = u % 2 ^ N) ∧
        (f^[N - t] (bitsVal (d ++ (m ++ bs)) / 2 ^ (2 * N), 0,
            bitsVal (d ++ (m ++ bs)) % 2 ^ N)).2 =
          (if bitsVal d % 2 = 1 then bitsVal m
            else (f^[j] (u / 2 ^ (2 * N), 0, u % 2 ^ N)).2.1,
           if bitsVal d % 2 = 1 then (f^[j] (u / 2 ^ (2 * N), 0, u % 2 ^ N)).2.2
            else bitsVal m) := by
      intro m d hm hd
      have hmod : bitsVal (d ++ (m ++ bs)) % 2 ^ N = u % 2 ^ N := by
        rw [hval m d hm hd, hEE, mul_assoc (2 ^ N), Nat.add_mul_mod_self_left]
      refine ⟨hmod, ?_⟩
      have hm_lt : bitsVal m < 2 ^ N := by have := bitsVal_lt m; rwa [hm] at this
      have hdiv : bitsVal (d ++ (m ++ bs)) / 2 ^ (2 * N) =
          u / 2 ^ (2 * N) + 2 ^ (2 * N * j) * (bitsVal m + 2 ^ N * bitsVal d) := by
        rw [hval m d hm hd, Nat.add_mul_div_left _ _ (by positivity)]
      have hs' : u / 2 ^ (2 * N) < 2 ^ (2 * N * j) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        linarith
      rw [hmod, hdiv, hj1, Function.iterate_succ_apply', iter_split N hN f hf j _ _ _ _ hs']
      generalize (f^[j] (u / 2 ^ (2 * N), 0, u % 2 ^ N)).2 = st
      obtain ⟨A, B⟩ := st
      have q1 : (bitsVal m + 2 ^ N * bitsVal d) / 2 ^ N = bitsVal d := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hm_lt, Nat.zero_add]
      have q2 : (bitsVal m + 2 ^ N * bitsVal d) % 2 ^ N = bitsVal m := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm_lt]
      rw [hf, q1, q2]
    have key : ∀ m d : List Bool, m.length = N → d.length = N →
        (NR (2 * t) (d ++ (m ++ bs)) ↔ (u % 2 ^ N % 2 = 1 ∧
          T^[2 ^ t] (if bitsVal d % 2 = 1 then bitsVal m
            else (f^[j] (u / 2 ^ (2 * N), 0, u % 2 ^ N)).2.1) =
          (if bitsVal d % 2 = 1 then (f^[j] (u / 2 ^ (2 * N), 0, u % 2 ^ N)).2.2
            else bitsVal m))) := by
      intro m d hm hd
      rw [ih (by omega) _ (hlen m d hm hd), (hstate m d hm hd).2, (hstate m d hm hd).1]
    rw [hj]
    generalize (f^[j] (u / 2 ^ (2 * N), 0, u % 2 ^ N)).2 = st at key ⊢
    obtain ⟨A, B⟩ := st
    obtain ⟨d0, hd0, hv0⟩ := bitsVal_surj N 0 (by positivity)
    obtain ⟨d1, hd1, hv1⟩ := bitsVal_surj N 1 (Nat.one_lt_two_pow (by omega))
    constructor
    · rintro ⟨m, hm, h⟩
      have k0 := (key m d0 hm hd0).1 (h d0 hd0)
      have k1 := (key m d1 hm hd1).1 (h d1 hd1)
      simp only [hv0, hv1, Nat.zero_mod, if_true] at k0 k1
      simp only [show ¬ (0 = 1) from by omega, if_false] at k0
      refine ⟨k0.1, ?_⟩
      rw [pow_succ, mul_two, Function.iterate_add_apply, k0.2, k1.2]
    · rintro ⟨hodd, h⟩
      obtain ⟨m, hm, hmv⟩ := bitsVal_surj N (T^[2 ^ t] A) (iterate_lt N T hT t A)
      refine ⟨m, hm, fun d hd => (key m d hm hd).2 ⟨hodd, ?_⟩⟩
      rw [pow_succ, mul_two, Function.iterate_add_apply] at h
      split_ifs
      · rw [hmv, h]
      · exact hmv.symm

/-- The top two blocks: the first player names the final configuration `B` (an odd number), the
second player's block is a dummy, and the remaining `N` steps check `T^[2^N] 0 = B`. -/
lemma top (N : ℕ) (hN : 0 < N) (T : ℕ → ℕ) (hT : ∀ c, T c < 2 ^ N)
    (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (hf : ∀ s a b : ℕ, f (s, a, b) = (s / 2 ^ (2 * N),
      if s / 2 ^ N % 2 = 1 then s % 2 ^ N else a, if s / 2 ^ N % 2 = 1 then b else s % 2 ^ N))
    (NR : ℕ → List Bool → Prop)
    (h0 : ∀ bs, NR 0 bs ↔ (bitsVal bs % 2 ^ N % 2 = 1 ∧
      T (f^[N] (bitsVal bs / 2 ^ (2 * N), 0, bitsVal bs % 2 ^ N)).2.1 =
        (f^[N] (bitsVal bs / 2 ^ (2 * N), 0, bitsVal bs % 2 ^ N)).2.2))
    (hs : ∀ i bs, NR (i + 1) bs ↔
      if i % 2 = 1 then ∃ t : List Bool, t.length = N ∧ NR i (t ++ bs)
      else ∀ t : List Bool, t.length = N → NR i (t ++ bs)) :
    NR (2 * (N + 1)) [] ↔ T^[2 ^ N] 0 % 2 = 1 := by
  rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, hs, if_pos (by omega)]
  have e1 : ∀ bs', NR (2 * N + 1) bs' ↔ ∀ d : List Bool, d.length = N → NR (2 * N) (d ++ bs') :=
    fun bs' => by rw [hs, if_neg (by omega)]
  simp only [e1]
  have key : ∀ y d : List Bool, y.length = N → d.length = N →
      (NR (2 * N) (d ++ (y ++ [])) ↔ (bitsVal y % 2 = 1 ∧ T^[2 ^ N] 0 = bitsVal y)) := by
    intro y d hy hd
    have hy_lt : bitsVal y < 2 ^ N := by have := bitsVal_lt y; rwa [hy] at this
    have hv : bitsVal (d ++ (y ++ [])) = bitsVal y + 2 ^ N * bitsVal d := by
      rw [List.append_nil, bitsVal_append, hy]
    rw [protocol N hN T hT f hf NR h0 hs N le_rfl _ (by simp [hy, hd]; ring), Nat.sub_self,
      Function.iterate_zero, id, hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy_lt]
  obtain ⟨d0, hd0, -⟩ := bitsVal_surj N 0 (by positivity)
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨h1, h2⟩ := (key y d0 hy hd0).1 (h d0 hd0)
    rw [h2]; exact h1
  · intro h
    obtain ⟨y, hy, hyv⟩ := bitsVal_surj N (T^[2 ^ N] 0) (iterate_lt N T hT N 0)
    exact ⟨y, hy, fun d hd => (key y d hy hd).2 ⟨by rw [hyv]; exact h, hyv.symm⟩⟩

/-- The horizon `n ^ D + D` with `D = 2 (d + 1) (d + 2) + 2 d + 3` covers the `2 (N + 1)` blocks
of `N = n ^ d + d` rounds. -/
lemma horizon (n d : ℕ) :
    2 * (n ^ d + d) * (n ^ d + d + 1) ≤
      n ^ (2 * (d + 1) * (d + 2) + 2 * d + 3) + (2 * (d + 1) * (d + 2) + 2 * d + 3) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : n ^ d ≤ 1 := pow_le_one₀ (Nat.zero_le n) (by omega)
    have h2 : 2 * (n ^ d + d) * (n ^ d + d + 1) ≤ 2 * (d + 1) * (d + 2) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show n ^ d + d ≤ d + 1 by omega))
        (show n ^ d + d + 1 ≤ d + 2 by omega)
      linarith
    omega
  · have hA : d + 1 ≤ n ^ d := by
      have h1 : d < 2 ^ d := Nat.lt_two_pow_self
      have h2 : 2 ^ d ≤ n ^ d := Nat.pow_le_pow_left hn d
      omega
    have h8 : 8 ≤ n ^ 3 := by
      have : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
      simpa using this
    have hle : n ^ (2 * d + 3) ≤ n ^ (2 * (d + 1) * (d + 2) + 2 * d + 3) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hsplit : n ^ (2 * d + 3) = n ^ d * n ^ d * n ^ 3 := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have : 2 * (n ^ d + d) * (n ^ d + d + 1) ≤ n ^ d * n ^ d * 8 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (n ^ d * n ^ d) h8]

lemma sel_cons (κ : ℕ → Bool) (b : Bool) (X : List Bool) :
    (((b :: X).reverse.zipIdx.filter fun p => κ p.2).map Prod.fst).reverse =
      if κ X.length then b :: ((X.reverse.zipIdx.filter fun p => κ p.2).map Prod.fst).reverse
      else ((X.reverse.zipIdx.filter fun p => κ p.2).map Prod.fst).reverse := by
  rw [List.reverse_cons, List.zipIdx_append, List.zipIdx_singleton, List.filter_append]
  cases h : κ X.length <;> simp [h]

theorem main : H1 → H2 → OMA.R_opg_p_vs_pspace_R1.H2 := by
  rintro h1 ⟨d, δ, hδ, hL⟩
  obtain ⟨V, hV, hVW⟩ := h1 d δ hδ
  refine ⟨2 * (d + 1) * (d + 2) + 2 * d + 3, V, hV, hL _ ?_⟩
  intro x
  set N := (encodeNat x).length ^ d + d with hN
  have hNpos : 0 < N := by
    rw [hN]
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · omega
  obtain ⟨P, hP⟩ : ∃ P, (encodeNat x).length ^ (2 * (d + 1) * (d + 2) + 2 * d + 3) +
      (2 * (d + 1) * (d + 2) + 2 * d + 3) = 2 * N * (N + 1) + P :=
    ⟨_, (Nat.add_sub_cancel' (horizon (encodeNat x).length d)).symm⟩
  rw [hP, show 2 * (2 * N * (N + 1) + P) = 2 * N * (2 * (N + 1)) + 2 * P by ring]
  have key := blocks (fun r => V (Nat.pair x r))
    (fun t => decide (t / 2 / N < 2 * (N + 1) ∧ t % 2 = t / 2 / N % 2))
    (fun X => ((X.reverse.zipIdx.filter fun p =>
      decide (p.2 / 2 / N < 2 * (N + 1) ∧ p.2 % 2 = p.2 / 2 / N % 2)).map Prod.fst).reverse)
    (fun b X => sel_cons (fun t => decide (t / 2 / N < 2 * (N + 1) ∧ t % 2 = t / 2 / N % 2)) b X) _ (fun c => hVW x c)
    N (N + 1) P hNpos (fun _ => rfl)
    (fun i => Nat.rec (motive := fun _ => List Bool → Prop)
      (fun bs => (fun z : ℕ => (fun st : ℕ × ℕ × ℕ =>
              decide (z % 2 ^ N % 2 = 1 ∧ δ (Nat.pair x st.2.1) % 2 ^ N = st.2.2))
            ((fun st : ℕ × ℕ × ℕ =>
                (st.1 / 2 ^ (2 * N), if st.1 / 2 ^ N % 2 = 1 then st.1 % 2 ^ N else st.2.1,
                  if st.1 / 2 ^ N % 2 = 1 then st.2.2 else st.1 % 2 ^ N))^[N]
              (z / 2 ^ (2 * N), 0, z % 2 ^ N))) (bitsVal bs) = true)
      (fun i g bs => if i % 2 = 1 then
          ∃ t : List Bool, t.length = N ∧ g (t ++ bs)
        else
          ∀ t : List Bool, t.length = N → g (t ++ bs)) i)
    (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) (2 * (N + 1)) le_rfl [] (by simp)
  refine key.trans ?_
  exact top N hNpos (fun c => δ (Nat.pair x c) % 2 ^ N) (fun c => Nat.mod_lt _ (by positivity))
    _ (fun _ _ _ => rfl) _ (fun _ => decide_eq_true_iff) (fun _ _ => Iff.rfl)

end OMA.R_opg_p_vs_pspace_R1_H2_R7
