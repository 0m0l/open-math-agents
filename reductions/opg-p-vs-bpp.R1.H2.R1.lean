import OMAReductions.R_opg_p_vs_bpp_R1

/-!
# Reduction opg-p-vs-bpp.R1.H2.R1: one-sided derandomization suffices (Buhrman–Fortnow)

The parent `R1.H2` asks for a deterministic polynomial-time decider for the strict majority vote
of every polynomial-time verifier `V` that satisfies the `1/3`–`2/3` acceptance-gap promise on
every input. This reduction shows that it is enough to derandomize **one-sided** promise problems
(`H4`, i.e. promise-`RP` ⊆ promise-`P`): separate "at least `2/3` of the random strings accept"
from "no random string accepts". This is the theorem of Buhrman and Fortnow that `BPP ⊆ P` holds
once promise-`RP` is easy. It is the Sipser–Gács–Lautemann covering argument with the inner
universal check handed to the one-sided decider, and `main` carries it out by exact counting over
`Finset.range`, with random strings `r < 2 ^ k` and shifts given by bitwise xor `^^^`.

* `H1` (amplification): every verifier can be replaced by one whose error on the promise is
  at most `2 ^ k / (4 (k + 1))`, where `k` is its own number of random bits (a majority vote
  over polynomially many independent runs).
* `H2` (shift test, a polynomial-time closure): from a verifier `V'` with `k = p' |x|` random bits,
  the predicate on `Nat.pair (Nat.pair x s) r` saying that `(r mod 2^k) ⊕ s_j` is rejected by
  `V'` for every block `s_j = ⌊s / (2^k)^j⌋ mod 2^k`, `j ≤ k`, is polynomial time.
* `H3` (negation closure): `fun w => !D w` is polynomial time whenever `D` is.
* `H4` (open core, one-sided promise derandomization, `prRP ⊆ prP`): every polynomial-time `Q`
  has a polynomial-time `D` with `D z = true` when at least `2/3` of the `r` satisfy
  `Q (Nat.pair z r)`, and `D z = false` when no `r` does.

## The proof of `main`

Let `V'` be the amplified verifier from `H1`, `k = p' |x|` and `N = 2 ^ k`. A tuple
`s < N ^ (k + 1)` of `k + 1` shifts *covers* if every `a < N` has a block `s_j` with
`V' (x, a ⊕ s_j) = true`.

* YES case. `V'` rejects at most `b ≤ N / (4 (k + 1))` strings. A fixed `a` is left uncovered by
  exactly `b ^ (k + 1)` tuples (`card_digits`, `card_xor`), so at most `N b ^ (k + 1) ≤ N ^ (k + 1) / 4`
  tuples fail to cover (`yes_bound`). For a covering tuple the shift test has no satisfying `r`,
  so the inner decider `D` rejects `Nat.pair x s`. Hence at least `3/4` of the tuples make
  `!D (Nat.pair x s)` true.
* NO case. `V'` accepts at most `g ≤ N / (4 (k + 1))` strings, so every tuple covers at most
  `(k + 1) g ≤ N / 4` strings. At least `3/4` of the `r` pass the shift test (`no_bound`, lifted
  from `N` to the longer random length by `card_mod`), and `D` accepts `Nat.pair x s` for
  **every** `s`. So `!D (Nat.pair x s)` is never true.

Applying `H4` a second time, to `fun w => !D w` with `k (k + 1)` random bits (polynomial time by
`H3`), gives a decider that equals the parent's majority-vote function on every input, because
the promise holds everywhere.
-/

namespace OMA.R_opg_p_vs_bpp_R1_H2_R1

open Computability

/-- Amplification below the inverse randomness length. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (V : ℕ → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V) →
    ∃ (p' : Polynomial ℕ) (V' : ℕ → Bool), Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V') ∧
      ∀ x : ℕ,
        (2 * 2 ^ p.eval (encodeNat x).length ≤
            3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
              fun r => V (Nat.pair x r) = true).card →
          4 * (p'.eval (encodeNat x).length + 1) *
              ((Finset.range (2 ^ p'.eval (encodeNat x).length)).filter
                fun r => V' (Nat.pair x r) = false).card ≤ 2 ^ p'.eval (encodeNat x).length) ∧
        (3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
              fun r => V (Nat.pair x r) = true).card ≤ 2 ^ p.eval (encodeNat x).length →
          4 * (p'.eval (encodeNat x).length + 1) *
              ((Finset.range (2 ^ p'.eval (encodeNat x).length)).filter
                fun r => V' (Nat.pair x r) = true).card ≤ 2 ^ p'.eval (encodeNat x).length)

/-- The shift test is polynomial time. On `w = Nat.pair (Nat.pair x s) r` with
`k = p' |x|`, it checks that `V' (x, (r mod 2^k) ⊕ (⌊s / (2^k)^j⌋ mod 2^k))` is false for every
`j ≤ k`. -/
def H2 : Prop :=
  ∀ (p' : Polynomial ℕ) (V' : ℕ → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V') →
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode (fun w : ℕ =>
      (List.range (p'.eval (encodeNat w.unpair.1.unpair.1).length + 1)).all fun j =>
        !V' (Nat.pair w.unpair.1.unpair.1
          ((w.unpair.2 % 2 ^ p'.eval (encodeNat w.unpair.1.unpair.1).length) ^^^
            (w.unpair.1.unpair.2 / (2 ^ p'.eval (encodeNat w.unpair.1.unpair.1).length) ^ j %
              2 ^ p'.eval (encodeNat w.unpair.1.unpair.1).length)))))

/-- Negation is polynomial time. -/
def H3 : Prop :=
  ∀ D : ℕ → Bool, Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode D) → Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode (fun w : ℕ => !D w))

/-- One-sided promise derandomization (`prRP ⊆ prP`). -/
def H4 : Prop :=
  ∀ (q : Polynomial ℕ) (Q : ℕ → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode Q) →
    ∃ D : ℕ → Bool, Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode D) ∧
      ∀ z : ℕ,
        (2 * 2 ^ q.eval (encodeNat z).length ≤
            3 * ((Finset.range (2 ^ q.eval (encodeNat z).length)).filter
              fun r => Q (Nat.pair z r) = true).card → D z = true) ∧
        (((Finset.range (2 ^ q.eval (encodeNat z).length)).filter
              fun r => Q (Nat.pair z r) = true).card = 0 → D z = false)

theorem card_split (N M : ℕ) (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R] :
    ((Finset.range (N * M)).filter fun r => P (r % N) ∧ R (r / N)).card =
      ((Finset.range N).filter P).card * ((Finset.range M).filter R).card := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Finset.card_product]
  have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 + N * q.2)
      (((Finset.range N).filter P) ×ˢ ((Finset.range M).filter R) : Finset (ℕ × ℕ)) := by
    rintro ⟨a, q⟩ ha ⟨a', q'⟩ ha' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_range,
      Set.mem_ofPred_eq] at ha ha' h
    have h1 : (a + N * q) % N = (a' + N * q') % N := by rw [h]
    have h2 : (a + N * q) / N = (a' + N * q') / N := by rw [h]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha.1.1,
      Nat.mod_eq_of_lt ha'.1.1] at h1
    rw [Nat.add_mul_div_left _ _ hN, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt ha.1.1,
      Nat.div_eq_of_lt ha'.1.1] at h2
    exact Prod.ext h1 (by simpa using h2)
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨hr, hP, hR⟩
    refine ⟨r % N, r / N, ⟨⟨Nat.mod_lt _ hN, hP⟩, ?_, hR⟩, Nat.mod_add_div r N⟩
    rw [Nat.div_lt_iff_lt_mul hN, mul_comm]; exact hr
  · rintro ⟨a, q, ⟨⟨ha, hP⟩, hq, hR⟩, rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hN,
      Nat.div_eq_of_lt ha, zero_add]
    refine ⟨?_, hP, hR⟩
    calc a + N * q < N + N * q := by omega
      _ = N * (q + 1) := by ring
      _ ≤ N * M := Nat.mul_le_mul_left _ hq

theorem card_mod (N M : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (N * M)).filter fun r => P (r % N)).card =
      M * ((Finset.range N).filter P).card := by
  have h := card_split N M P (fun _ => True)
  simp only [and_true] at h
  rw [h, mul_comm, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_range]

theorem card_digits (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range (N ^ n)).filter fun s => ∀ j < n, P (s / N ^ j % N)).card =
      ((Finset.range N).filter P).card ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ← ih, ← card_split]
    congr 1
    apply Finset.filter_congr
    intro s _
    constructor
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
    · rintro ⟨h0, h⟩ j hj
      rcases j with _ | j
      · simpa using h0
      · rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact h j (by omega)

theorem card_xor (k t : ℕ) (ht : t < 2 ^ k) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (2 ^ k)).filter fun a => P (a ^^^ t)).card =
      ((Finset.range (2 ^ k)).filter P).card := by
  apply Finset.card_nbij' (fun a => a ^^^ t) (fun a => a ^^^ t)
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha ⊢
    exact ⟨Nat.xor_lt_two_pow ha.1 ht, ha.2⟩
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha ⊢
    refine ⟨Nat.xor_lt_two_pow ha.1 ht, ?_⟩
    rw [Nat.xor_xor_cancel_right]; exact ha.2
  · intro a _; exact Nat.xor_xor_cancel_right a t
  · intro a _; exact Nat.xor_xor_cancel_right a t
theorem len_encodePosNum (m : PosNum) : (encodePosNum m).length = m.natSize := by
  induction m with
  | one => rfl
  | bit0 m ih => simp [encodePosNum, PosNum.natSize, ih]
  | bit1 m ih => simp [encodePosNum, PosNum.natSize, ih]
theorem len_encodeNat (n : ℕ) : (encodeNat n).length = Nat.size n := by
  have h := Num.natSize_to_nat (n : Num)
  rw [Num.to_of_nat] at h
  rw [← h]
  unfold encodeNat
  cases (n : Num) with
  | zero => rfl
  | pos m => exact len_encodePosNum m
theorem len_mono {a b : ℕ} (h : a ≤ b) : (encodeNat a).length ≤ (encodeNat b).length := by
  rw [len_encodeNat, len_encodeNat]; exact Nat.size_le_size h

theorem no_bound (k K : ℕ) (hK : k ≤ K) (f : ℕ → Bool) (s : ℕ)
    (hg : 4 * (k + 1) * ((Finset.range (2 ^ k)).filter fun a => f a = true).card ≤ 2 ^ k) :
    2 * 2 ^ K ≤ 3 * ((Finset.range (2 ^ K)).filter fun r =>
      ((List.range (k + 1)).all fun j => !f ((r % 2 ^ k) ^^^ (s / (2 ^ k) ^ j % 2 ^ k))) = true).card := by
  set g := ((Finset.range (2 ^ k)).filter fun a => f a = true).card with hgdef
  set A := ((Finset.range (2 ^ k)).filter fun a =>
      ((List.range (k + 1)).all fun j => !f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k))) = true).card with hA
  set C := ((Finset.range (2 ^ k)).filter fun a =>
      ¬ ((List.range (k + 1)).all fun j => !f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k))) = true).card with hC
  have hAC : A + C = 2 ^ k := by
    rw [hA, hC, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hCle : C ≤ (k + 1) * g := by
    calc C ≤ ((Finset.range (k + 1)).biUnion fun j => (Finset.range (2 ^ k)).filter fun a =>
            f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k)) = true).card := by
          apply Finset.card_le_card
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_range, List.all_eq_true, List.mem_range,
            Bool.not_eq_eq_eq_not, Bool.not_true, not_forall, Bool.not_eq_false] at ha
          obtain ⟨ha, j, hj, hf⟩ := ha
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨j, hj, ha, hf⟩
      _ ≤ ∑ j ∈ Finset.range (k + 1), ((Finset.range (2 ^ k)).filter fun a =>
            f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k)) = true).card := Finset.card_biUnion_le
      _ = ∑ _j ∈ Finset.range (k + 1), g := by
          apply Finset.sum_congr rfl
          intro j _
          exact card_xor k _ (Nat.mod_lt _ (by positivity)) (fun a => f a = true)
      _ = (k + 1) * g := by simp
  have hcount : ((Finset.range (2 ^ K)).filter fun r =>
      ((List.range (k + 1)).all fun j => !f ((r % 2 ^ k) ^^^ (s / (2 ^ k) ^ j % 2 ^ k))) = true).card
      = 2 ^ (K - k) * A := by
    have h2K : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by rw [← pow_add, Nat.add_sub_cancel' hK]
    rw [h2K]
    exact card_mod _ _ (fun a =>
      ((List.range (k + 1)).all fun j => !f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k))) = true)
  rw [hcount]
  have h4 : 4 * ((k + 1) * g) ≤ 2 ^ k := by rw [← mul_assoc]; exact hg
  have key : 2 * 2 ^ k ≤ 3 * A := by omega
  calc 2 * 2 ^ K = 2 ^ (K - k) * (2 * 2 ^ k) := by
        rw [show 2 ^ K = 2 ^ k * 2 ^ (K - k) by rw [← pow_add, Nat.add_sub_cancel' hK]]; ring
    _ ≤ 2 ^ (K - k) * (3 * A) := Nat.mul_le_mul_left _ key
    _ = 3 * (2 ^ (K - k) * A) := by ring

theorem yes_bound (k : ℕ) (f : ℕ → Bool)
    (hb : 4 * (k + 1) * ((Finset.range (2 ^ k)).filter fun a => f a = false).card ≤ 2 ^ k) :
    2 * (2 ^ k) ^ (k + 1) ≤ 3 * ((Finset.range ((2 ^ k) ^ (k + 1))).filter fun s =>
      ∀ a < 2 ^ k, ∃ j < k + 1, f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k)) = true).card := by
  set b := ((Finset.range (2 ^ k)).filter fun a => f a = false).card with hbdef
  set T := (2 ^ k) ^ (k + 1) with hT
  set G := ((Finset.range T).filter fun s =>
      ∀ a < 2 ^ k, ∃ j < k + 1, f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k)) = true).card with hG
  set Bd := ((Finset.range T).filter fun s =>
      ¬ ∀ a < 2 ^ k, ∃ j < k + 1, f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k)) = true).card with hBd
  have hGB : G + Bd = T := by
    rw [hG, hBd, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hBle : Bd ≤ 2 ^ k * b ^ (k + 1) := by
    calc Bd ≤ ((Finset.range (2 ^ k)).biUnion fun a => (Finset.range T).filter fun s =>
            ∀ j < k + 1, (fun d => f (a ^^^ d) = false) (s / (2 ^ k) ^ j % 2 ^ k)).card := by
          apply Finset.card_le_card
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_range, not_forall, not_exists, not_and,
            Bool.not_eq_true] at hs
          obtain ⟨hs, a, ha, hf⟩ := hs
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨a, ha, hs, hf⟩
      _ ≤ ∑ a ∈ Finset.range (2 ^ k), ((Finset.range T).filter fun s =>
            ∀ j < k + 1, (fun d => f (a ^^^ d) = false) (s / (2 ^ k) ^ j % 2 ^ k)).card :=
          Finset.card_biUnion_le
      _ = ∑ _a ∈ Finset.range (2 ^ k), b ^ (k + 1) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [hT]
          refine (card_digits (2 ^ k) (fun d => f (a ^^^ d) = false) (k + 1)).trans ?_
          congr 1
          have := card_xor k a (Finset.mem_range.mp ha) (fun d => f d = false)
          simp only [Nat.xor_comm a] at this ⊢
          exact this
      _ = 2 ^ k * b ^ (k + 1) := by simp
  have hpow : 4 * 2 ^ k * b ^ (k + 1) ≤ T := by
    have h1 : 4 * 2 ^ k ≤ (4 * (k + 1)) ^ (k + 1) := by
      calc 4 * 2 ^ k ≤ 4 * 4 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) k)
        _ = 4 ^ (k + 1) := by ring
        _ ≤ (4 * (k + 1)) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    calc 4 * 2 ^ k * b ^ (k + 1) ≤ (4 * (k + 1)) ^ (k + 1) * b ^ (k + 1) :=
          Nat.mul_le_mul_right _ h1
      _ = (4 * (k + 1) * b) ^ (k + 1) := (mul_pow _ _ _).symm
      _ ≤ (2 ^ k) ^ (k + 1) := Nat.pow_le_pow_left hb _
  have : 4 * Bd ≤ T := by
    calc 4 * Bd ≤ 4 * (2 ^ k * b ^ (k + 1)) := Nat.mul_le_mul_left _ hBle
      _ = 4 * 2 ^ k * b ^ (k + 1) := by ring
      _ ≤ T := hpow
  omega

/-- Polynomials with natural coefficients are monotone on `ℕ`. -/
theorem eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_p_vs_bpp_R1.H2 := by
  intro h1 h2 h3 h4 p V hV hprom
  obtain ⟨p', V', hV', hamp⟩ := h1 p V hV
  obtain ⟨D, hD, hDs⟩ := h4 p' _ (h2 p' V' hV')
  obtain ⟨D2, hD2, hD2s⟩ := h4 (p' * (p' + 1)) _ (h3 D hD)
  convert hD2 using 2
  funext x
  have hk2 : (p' * (p' + 1)).eval (encodeNat x).length =
      p'.eval (encodeNat x).length * (p'.eval (encodeNat x).length + 1) := by
    simp [Polynomial.eval_mul]
  have hpr := hprom x
  simp only at hpr
  obtain ⟨hyes, hno⟩ := hamp x
  rcases hpr with hN | hY
  · rw [decide_eq_false (by omega)]
    symm
    apply (hD2s x).2
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _
    have hDt : D (Nat.pair x s) = true := by
      apply (hDs (Nat.pair x s)).1
      simp only [Nat.unpair_pair]
      exact no_bound _ _ (eval_mono_nat p' (len_mono (Nat.left_le_pair x s)))
        (fun a => V' (Nat.pair x a)) s (hno hN)
    simp [hDt]
  · have hpos : 0 < 2 ^ p.eval (encodeNat x).length := by positivity
    rw [decide_eq_true (by omega)]
    symm
    apply (hD2s x).1
    rw [hk2, pow_mul]
    refine (yes_bound _ (fun a => V' (Nat.pair x a)) (hyes hY)).trans ?_
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    refine ⟨hs.1, ?_⟩
    have hDf : D (Nat.pair x s) = false := by
      apply (hDs (Nat.pair x s)).2
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      simp only [Nat.unpair_pair, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not,
        Bool.not_true, not_forall, Bool.not_eq_false]
      obtain ⟨j, hj, hf⟩ := hs.2 (r % 2 ^ p'.eval (encodeNat x).length)
        (Nat.mod_lt _ (by positivity))
      exact ⟨j, hj, hf⟩
    simp [hDf]

end OMA.R_opg_p_vs_bpp_R1_H2_R1
