import OMAReductions.R_opg_p_vs_pspace_R1

/-!
# A parity protocol inside the alternating bit game: `P ≠ ⊕P` implies `R1.H2`

`R1.H2` asks for a polynomial-time referee whose alternating bit game of horizon
`2 * (n ^ D + D)` (with `n` the bit length of the input) defines a language outside `P`.
This reduction realises the classical inclusion `⊕P ⊆ PSPACE` inside that game, by a
parity protocol. The hypothesis it leaves open, `H2`, is `P ≠ ⊕P`: some parity language
`x ↦ [#{w < 2 ^ m | W ⟨x, w⟩} is odd]` (with `m = n ^ d + d` and `W` polynomial time) is not
in `P`. As far as is known this lower bound is incomparable with the cores `P ≠ NP` and
`P ≠ PH` of the sibling steps `R1.H2.R2` and `R1.H2.R3`: it is implied by `NP ⊄ BPP`
through Valiant–Vazirani (`NP ⊆ RP ^ ⊕P`) and by `PH ⊄ BPP` through Toda's theorem
(`PH ⊆ BPP ^ ⊕P`). Since `⊕P ⊆ P ^ PP`, it implies the core `P ≠ PP` of `R1.H2.R4`; in
exchange, the referee left as `H1` here is much simpler than the counting referee of
`R1.H2.R4` (one bit per player per step, no blocks, and the horizon keeps the degree `d`).

The protocol (with `m = n ^ d + d`): the first player claims that the number of accepted
witnesses `w < 2 ^ m` is odd. In each of the `m` steps the current claim "the number of
accepted witnesses extending the fixed low bits `w` (weight `e = 2 ^ i` for the next bit) has
parity `c`" is split: the first player names one bit `p` (the claimed parity for next bit `0`),
the claimed parity for next bit `1` is `c + p`, and the second player chooses the branch
`b` with one bit. At the end the referee checks the last claim against `W ⟨x, w⟩`. So the
`2 m` rounds of the game are exactly the `m` steps (first player's bit, then second
player's bit), and the horizon is `2 * (n ^ d + d)` with the same `d`.

Hypotheses:
* `H1` (referee construction, a polynomial-time machine): for every polynomial-time `W` and
  every `d` there is a polynomial-time `V` which, on `⟨x, r⟩`, runs `m` iterations of the
  step `(s, c, w, e) ↦ (s / 4, (s / 2 % 2 = 1) ? c + s % 2 : s % 2, w + (s / 2 % 2) e, 2 e)`
  from `(r, 1, 0, 1)` and accepts iff the final claim `c` has the parity of `[W ⟨x, w⟩]`.
  It is `m` iterations of arithmetic on numbers of `O(|r| + m)` bits.
* `H2` (`P ≠ ⊕P` in the statement's encoding): for some `d` and polynomial-time `W`, the
  parity language above is not in `P`.

`main` proves the rest: by induction over the steps (`protocol`), the first player wins
iff the current claim is true. A true claim splits into two true halves (take `p` the true
parity of the `0`-half), and if the claim is false then for every `p` one of the two halves is
false. `iter_split` shows that the referee's state after `j` steps depends only on the first
`2 j` moves, and `cnt_succ` splits a count over `2 ^ (k + 1)` extensions into its two halves.
-/

namespace OMA.R_opg_p_vs_pspace_R1_H2_R6

open OMA.S_opg_p_vs_pspace Computability

/-- A polynomial-time referee can run the parity protocol on the code of a play
(`m = n ^ d + d` steps, each reading one bit of each player) and check its last claim
with `W`. -/
def H1 : Prop :=
  ∀ (d : ℕ) (W : ℕ → Bool), InP W → ∃ V : ℕ → Bool, InP V ∧
    ∀ x r : ℕ,
      V (Nat.pair x r) =
        (fun z : ℕ × ℕ × ℕ × ℕ =>
            decide (z.2.1 % 2 = if W (Nat.pair x z.2.2.1) = true then 1 else 0))
          ((fun z : ℕ × ℕ × ℕ × ℕ =>
              (z.1 / 4, if z.1 / 2 % 2 = 1 then z.2.1 + z.1 % 2 else z.1 % 2,
                z.2.2.1 + z.1 / 2 % 2 * z.2.2.2, 2 * z.2.2.2))^[(encodeNat x).length ^ d + d]
            (r, 1, 0, 1))

/-- `P ≠ ⊕P`: for some `d` and polynomial-time `W`, the language "an odd number of the
witnesses `w < 2 ^ (n ^ d + d)` satisfy `W ⟨x, w⟩`" is not decidable in polynomial time. -/
def H2 : Prop :=
  ∃ (d : ℕ) (W : ℕ → Bool), InP W ∧
    ∀ L : ℕ → Bool,
      (∀ x : ℕ, L x = true ↔
        ((Finset.range (2 ^ ((encodeNat x).length ^ d + d))).filter
          fun w => W (Nat.pair x w) = true).card % 2 = 1) →
      ¬ InP L

/-- Two rounds of the bit game: an existential bit of the player to move, then a universal
bit of the opponent. -/
lemma gameVal_two (G : ℕ → Bool) (n : ℕ) (bs : List Bool) :
    gameVal G (n + 2) bs = true ↔ ∃ b : Bool, ∀ b' : Bool, gameVal G n (b' :: b :: bs) = true := by
  simp only [gameVal, Bool.exists_bool, Bool.forall_bool]
  cases gameVal G n (false :: false :: bs) <;> cases gameVal G n (true :: false :: bs) <;>
    cases gameVal G n (false :: true :: bs) <;> cases gameVal G n (true :: true :: bs) <;> simp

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

/-- The referee's state after `j` steps does not depend on the moves after the first `2 j`. -/
lemma iter_split (f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ)
    (hf : ∀ s c w e : ℕ, f (s, c, w, e) = (s / 4,
      if s / 2 % 2 = 1 then c + s % 2 else s % 2, w + s / 2 % 2 * e, 2 * e)) :
    ∀ j a q c w e : ℕ, a < 2 ^ (2 * j) →
      f^[j] (a + 2 ^ (2 * j) * q, c, w, e) = (q, (f^[j] (a, c, w, e)).2) := by
  intro j
  induction j with
  | zero =>
    intro a q c w e ha
    simp at ha
    subst ha
    simp
  | succ j ih =>
    intro a q c w e ha
    have hp : 2 ^ (2 * (j + 1)) = 4 * 2 ^ (2 * j) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]; ring
    rw [hp] at ha ⊢
    have h1 : (a + 4 * 2 ^ (2 * j) * q) / 4 = a / 4 + 2 ^ (2 * j) * q := by
      rw [mul_assoc, Nat.add_mul_div_left _ _ (by norm_num)]
    have h2 : (a + 4 * 2 ^ (2 * j) * q) / 2 % 2 = a / 2 % 2 := by
      rw [show 4 * 2 ^ (2 * j) * q = 2 * (2 * (2 ^ (2 * j) * q)) by ring,
        Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left]
    have h3 : (a + 4 * 2 ^ (2 * j) * q) % 2 = a % 2 := by
      rw [show 4 * 2 ^ (2 * j) * q = 2 * (2 * 2 ^ (2 * j) * q) by ring,
        Nat.add_mul_mod_self_left]
    have ha' : a / 4 < 2 ^ (2 * j) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      linarith
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hf, hf, h1, h2, h3]
    exact ih _ _ _ _ _ ha'

/-- The parity protocol: with `k` steps left after the moves `bs`, the first player wins iff
the current claim (parity `c` of the accepted extensions of the fixed low bits) is true. -/
lemma protocol (m : ℕ) (f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ)
    (hf : ∀ s c w e : ℕ, f (s, c, w, e) = (s / 4,
      if s / 2 % 2 = 1 then c + s % 2 else s % 2, w + s / 2 % 2 * e, 2 * e))
    (W0 : ℕ → Bool) (G : ℕ → Bool)
    (hG : ∀ r : ℕ, G r = decide ((f^[m] (r, 1, 0, 1)).2.1 % 2 =
      if W0 (f^[m] (r, 1, 0, 1)).2.2.1 = true then 1 else 0)) :
    ∀ k, k ≤ m → ∀ bs : List Bool, bs.length = 2 * (m - k) →
      (gameVal G (2 * k) bs = true ↔ (f^[m - k] (bitsVal bs, 1, 0, 1)).2.1 % 2 =
        (∑ u ∈ Finset.range (2 ^ k), if W0 ((f^[m - k] (bitsVal bs, 1, 0, 1)).2.2.1 +
          (f^[m - k] (bitsVal bs, 1, 0, 1)).2.2.2 * u) = true then 1 else 0) % 2) := by
  intro k
  induction k with
  | zero =>
    intro _ bs _
    rw [Nat.mul_zero, Nat.sub_zero, pow_zero, Finset.sum_range_one, Nat.mul_zero, Nat.add_zero]
    simp only [gameVal, hG, decide_eq_true_iff]
    split <;> simp
  | succ k ih =>
    intro hk bs hbs
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, gameVal_two]
    have hmk : m - k = (m - (k + 1)) + 1 := by omega
    have hstep : ∀ b b' : Bool, f^[m - k] (bitsVal (b' :: b :: bs), 1, 0, 1) =
        f ((if b then 1 else 0) + (if b' then 2 else 0),
          (f^[m - (k + 1)] (bitsVal bs, 1, 0, 1)).2) := by
      intro b b'
      have hv : bitsVal (b' :: b :: bs) = bitsVal bs +
          2 ^ (2 * (m - (k + 1))) * ((if b then 1 else 0) + (if b' then 2 else 0)) := by
        have := bitsVal_append [b', b] bs
        simp only [List.cons_append, List.nil_append] at this
        rw [this, hbs]
        cases b <;> cases b' <;> simp [bitsVal]
      rw [hmk, Function.iterate_succ_apply', hv,
        iter_split f hf _ _ _ _ _ _ (by rw [← hbs]; exact bitsVal_lt bs)]
    have hlen : ∀ b b' : Bool, (b' :: b :: bs).length = 2 * (m - k) := by
      intro b b'
      simp [hbs]
      omega
    simp only [fun b b' => ih (by omega) (b' :: b :: bs) (hlen b b'), hstep]
    generalize (f^[m - (k + 1)] (bitsVal bs, 1, 0, 1)).2 = st
    obtain ⟨c, w, e⟩ := st
    rw [cnt_succ]
    simp only [hf, Bool.exists_bool, Bool.forall_bool]
    norm_num
    omega

theorem main : H1 → H2 → OMA.R_opg_p_vs_pspace_R1.H2 := by
  rintro h1 ⟨d, W, hW, hL⟩
  obtain ⟨V, hV, hVW⟩ := h1 d W hW
  refine ⟨d, V, hV, hL _ ?_⟩
  intro x
  have hp := protocol ((encodeNat x).length ^ d + d)
    (fun z : ℕ × ℕ × ℕ × ℕ =>
      (z.1 / 4, if z.1 / 2 % 2 = 1 then z.2.1 + z.1 % 2 else z.1 % 2,
        z.2.2.1 + z.1 / 2 % 2 * z.2.2.2, 2 * z.2.2.2))
    (fun _ _ _ _ => rfl) (fun w => W (Nat.pair x w)) (fun r => V (Nat.pair x r))
    (fun r => hVW x r) ((encodeNat x).length ^ d + d) le_rfl [] (by simp)
  refine hp.trans ?_
  rw [Nat.sub_self, Function.iterate_zero, id, Finset.card_filter]
  simp only [Nat.zero_add, Nat.one_mul]
  omega

end OMA.R_opg_p_vs_pspace_R1_H2_R6
