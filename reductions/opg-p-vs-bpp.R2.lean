import OMAStatements.S_opg_p_vs_bpp

/-!
# Reduction opg-p-vs-bpp.R2: hitting sets suffice (Goldreich–Vadhan–Wigderson)

`BPP ⊆ P` follows once every **dense** polynomial-time predicate has explicitly constructible
witnesses (`H4`): for every polynomial-time test `T` and polynomial `q` there is a
polynomial-time generator `G` listing polynomially many candidates `G ⟨z, j⟩`, `j < ℓ |z|`, at
least one of which satisfies `T ⟨z, ·⟩` whenever at least `2/3` of the strings `r < 2 ^ q |z|` do.
This is the search form of one-sided derandomization; it is what an explicit hitting-set
generator provides (for instance one derived from the hardness-versus-randomness paradigm), and
it is the hypothesis of the theorem of Andreev, Clementi and Rolim that hitting sets suffice for
two-sided error, in the short proof of Goldreich, Vadhan and Wigderson. Unlike a decision
procedure for promise problems, a hitting set can only certify that a dense set is **non-empty**,
never that a set is empty; the proof below uses it twice, both times in this direction.

* `H1` (amplification, the same statement as `R1.H2.R1.H1`): every verifier can be replaced by one
  whose error is at most `2 ^ k / (4 (k + 1))`, where `k` is its own number of random bits.
* `H2` (shift test, the same statement as `R1.H2.R1.H2`): on `⟨⟨x, s⟩, r⟩` with `k = p' |x|`, the
  predicate "`V' (x, (r mod 2^k) ⊕ s_j)` is false for every block `s_j` of `s`, `j ≤ k`" is
  polynomial time.
* `H3` (bounded search, a polynomial-time closure): for polynomial-time `G` and `T`, both
  `z ↦ ∃ j < ℓ |z|, T ⟨z, G ⟨z, j⟩⟩` and `z ↦ ∀ j < ℓ |z|, ¬ T ⟨z, G ⟨z, j⟩⟩` are polynomial time.
* `H4` (open core): explicit witnesses for dense polynomial-time predicates.

## The proof of `main`

Let `V'` be the amplified verifier, `k = p' |x|`, `N = 2 ^ k`. A tuple `s < N ^ (k + 1)` of
`k + 1` shifts covers if every `a < N` has a block `s_j` with `V' (x, a ⊕ s_j) = true`.

1. Apply `H4` to the shift test `T₂` of `H2` (`q = p'`), giving `G₂, ℓ₂`.
2. `T₁ ⟨x, s⟩ := ∀ j < ℓ₂, ¬ T₂ ⟨⟨x, s⟩, G₂ ⟨⟨x, s⟩, j⟩⟩` ("no generated string escapes the
   shifts `s`"), polynomial time by `H3`. Apply `H4` to `T₁` (`q = p' (p' + 1)`), giving `G₁, ℓ₁`.
3. The decider is `D x := ∃ j < ℓ₁ |x|, T₁ ⟨x, G₁ ⟨x, j⟩⟩`, polynomial time by `H3`.

* YES case. `V'` rejects at most `N / (4 (k + 1))` strings, so at least `3/4` of the tuples cover
  (`yes_bound`). A covering tuple satisfies `T₁` (no string at all escapes it), so `T₁ ⟨x, ·⟩` is
  dense and `G₁` produces a witness: `D x = true`.
* NO case. `V'` accepts at most `N / (4 (k + 1))` strings, so for **every** `s` at least `2/3` of
  the strings escape the shifts (`no_bound`, lifted from `N` to the longer random length of
  `⟨x, s⟩`). Hence `G₂` produces an escaping string for every `s`, `T₁ ⟨x, s⟩` is false for every
  `s`, and in particular for every candidate of `G₁`: `D x = false`.

So `D = L`, and `L` is polynomial time.
-/

namespace OMA.R_opg_p_vs_bpp_R2

open Computability

/-- Amplification below the inverse randomness length (as in `R1.H2.R1.H1`). -/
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


/-- Bounded search over generated candidates, and its negation, are polynomial time. -/
def H3 : Prop :=
  ∀ (ℓ : Polynomial ℕ) (G : ℕ → ℕ) (T : ℕ → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G) →
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T) →
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode
      (fun z : ℕ => (List.range (ℓ.eval (encodeNat z).length)).any fun j =>
        T (Nat.pair z (G (Nat.pair z j))))) ∧
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode
      (fun z : ℕ => (List.range (ℓ.eval (encodeNat z).length)).all fun j =>
        !T (Nat.pair z (G (Nat.pair z j)))))

/-- Explicit witnesses for dense polynomial-time predicates (open core): a polynomial-time
generator whose polynomially many candidates contain a witness of `T ⟨z, ·⟩` whenever at least
two thirds of the strings of length `q |z|` are witnesses. -/
def H4 : Prop :=
  ∀ (q : Polynomial ℕ) (T : ℕ → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode T) →
    ∃ (ℓ : Polynomial ℕ) (G : ℕ → ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode G) ∧
      ∀ z : ℕ,
        2 * 2 ^ q.eval (encodeNat z).length ≤
            3 * ((Finset.range (2 ^ q.eval (encodeNat z).length)).filter
              fun r => T (Nat.pair z r) = true).card →
          ∃ j < ℓ.eval (encodeNat z).length, T (Nat.pair z (G (Nat.pair z j))) = true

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


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_p_vs_bpp.main := by
  intro h1 h2 h3 h4 L ⟨p, V, hV, hL⟩
  obtain ⟨p', V', hV', hamp⟩ := h1 p V hV
  obtain ⟨ℓ₂, G₂, hG₂, hit₂⟩ := h4 p' _ (h2 p' V' hV')
  obtain ⟨-, hT₁⟩ := h3 ℓ₂ G₂ _ hG₂ (h2 p' V' hV')
  obtain ⟨ℓ₁, G₁, hG₁, hit₁⟩ := h4 (p' * (p' + 1)) _ hT₁
  obtain ⟨hD, -⟩ := h3 ℓ₁ G₁ _ hG₁ hT₁
  convert hD using 2
  funext x
  have hk2 : (p' * (p' + 1)).eval (encodeNat x).length =
      p'.eval (encodeNat x).length * (p'.eval (encodeNat x).length + 1) := by
    simp [Polynomial.eval_mul]
  have hx := hL x
  obtain ⟨hyes, hno⟩ := hamp x
  have hsum : ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
        fun r => V (Nat.pair x r) = true).card +
      ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
        fun r => ¬ V (Nat.pair x r) = true).card = 2 ^ p.eval (encodeNat x).length := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  cases hLx : L x
  · -- NO instance: every candidate of `G₁` is defeated by a candidate of `G₂`.
    rw [hLx] at hx
    have hfalse : ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
          fun r => V (Nat.pair x r) = false) =
        ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
          fun r => ¬ V (Nat.pair x r) = true) := by
      apply Finset.filter_congr; intro r _; simp
    rw [hfalse] at hx
    have hg := hno (by omega)
    symm
    rw [List.any_eq_false]
    intro j _
    obtain ⟨i, hi, hT⟩ := hit₂ (Nat.pair x (G₁ (Nat.pair x j))) (by
      simp only [Nat.unpair_pair]
      exact no_bound _ _ (eval_mono_nat p' (len_mono (Nat.left_le_pair x _)))
        (fun a => V' (Nat.pair x a)) _ hg)
    rw [Bool.not_eq_true, List.all_eq_false]
    exact ⟨i, List.mem_range.mpr hi, by simp only [hT, Bool.not_true, Bool.false_eq_true,
      not_false_eq_true]⟩
  · -- YES instance: covering tuples are dense and satisfy `T₁`.
    rw [hLx] at hx
    have hb := hyes hx
    have hdense : 2 * 2 ^ (p' * (p' + 1)).eval (encodeNat x).length ≤
        3 * ((Finset.range (2 ^ (p' * (p' + 1)).eval (encodeNat x).length)).filter fun s =>
          ((List.range (ℓ₂.eval (encodeNat (Nat.pair x s)).length)).all fun i =>
            !((List.range (p'.eval (encodeNat (Nat.pair (Nat.pair x s)
              (G₂ (Nat.pair (Nat.pair x s) i))).unpair.1.unpair.1).length + 1)).all fun j =>
              !V' (Nat.pair (Nat.pair (Nat.pair x s) (G₂ (Nat.pair (Nat.pair x s) i))).unpair.1.unpair.1
                (((Nat.pair (Nat.pair x s) (G₂ (Nat.pair (Nat.pair x s) i))).unpair.2 %
                  2 ^ p'.eval (encodeNat (Nat.pair (Nat.pair x s)
                    (G₂ (Nat.pair (Nat.pair x s) i))).unpair.1.unpair.1).length) ^^^
                  ((Nat.pair (Nat.pair x s) (G₂ (Nat.pair (Nat.pair x s) i))).unpair.1.unpair.2 /
                    (2 ^ p'.eval (encodeNat (Nat.pair (Nat.pair x s)
                      (G₂ (Nat.pair (Nat.pair x s) i))).unpair.1.unpair.1).length) ^ j %
                    2 ^ p'.eval (encodeNat (Nat.pair (Nat.pair x s)
                      (G₂ (Nat.pair (Nat.pair x s) i))).unpair.1.unpair.1).length))))) = true).card := by
      rw [hk2, pow_mul]
      refine (yes_bound _ (fun a => V' (Nat.pair x a)) hb).trans ?_
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
      refine ⟨hs.1, ?_⟩
      simp only [Nat.unpair_pair, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not,
        Bool.not_true, List.all_eq_false, Bool.not_eq_false]
      intro i _
      obtain ⟨j, hj, hf⟩ := hs.2 (G₂ (Nat.pair (Nat.pair x s) i) % 2 ^ p'.eval (encodeNat x).length)
        (Nat.mod_lt _ (by positivity))
      exact ⟨j, hj, hf⟩
    obtain ⟨j, hj, hT⟩ := hit₁ x hdense
    symm
    rw [List.any_eq_true]
    exact ⟨j, List.mem_range.mpr hj, hT⟩

end OMA.R_opg_p_vs_bpp_R2
