import OMAStatements.S_opg_unconditional_derandomization_of_mathcal_am

/-!
# Reduction opg-unconditional-derandomization-of-mathcal-am.R2: `AM ⊆ MA` suffices (Lautemann)

`MA` (Merlin sends a witness first, then Arthur tosses coins) is contained in `Σ₂` by the
Sipser–Gács–Lautemann covering argument. So `AM ⊆ Σ₂` follows from the (open) collapse
`AM ⊆ MA`. This reduction isolates that collapse as the only open ingredient and proves the
covering argument in `main`, by exact counting over `Finset.range` with random strings `r < 2 ^ m`
and shifts given by bitwise xor `^^^`.

All notions are those of the statement: inputs are naturals, tuples are `Nat.pair`, and a verifier
with `m = p |x|` reads a witness `w < 2 ^ m` and a coin string `r < 2 ^ m` on `⟨x, ⟨w, r⟩⟩`.

* `H1` (open core, `AM ⊆ MA`): every `AM` language has an `MA` verifier with completeness `2/3`
  and soundness `1/3`.
* `H2` (error reduction for `MA`, true): every `MA` verifier can be replaced by one whose error is
  at most `2 ^ m / (4 (m + 1))`, where `m` is its own witness and coin length (keep the witness,
  take a majority vote over polynomially many independent coin blocks).
* `H3` (polynomial-time closure, true): the `Σ₂` verifier
  `W ⟨x, ⟨y, z⟩⟩ = ∃ j ≤ m, V ⟨x, ⟨y mod 2^m, (z mod 2^m) ⊕ s_j⟩⟩`, with shifts
  `s_j = ⌊⌊y / 2^m⌋ / (2^m)^j⌋ mod 2^m`, is polynomial time when `V` is.

## The proof of `main`

Let `V` be the amplified verifier, `m = p |x|`, `N = 2 ^ m`, and use `q = p (p + 2)`, so that
`2 ^ q = N · N ^ (m + 1)`. Merlin's `Σ₂` move `y = w + N s` packs a witness `w < N` and `m + 1`
shifts `s < N ^ (m + 1)`.

* YES case. Some witness `w` is rejected on at most `b ≤ N / (4 (m + 1))` coin strings. A fixed
  coin string is left uncovered by exactly `b ^ (m + 1)` shift tuples (`card_digits`,
  `card_xor`), so at most `N b ^ (m + 1) ≤ N ^ (m + 1) / 4` tuples fail (`yes_bound`); pick a
  covering one. Then every `z` has a shift `s_j` with `V ⟨x, ⟨w, (z mod N) ⊕ s_j⟩⟩`.
* NO case. For every witness `w < N` the verifier accepts at most `g ≤ N / (4 (m + 1))` coin
  strings, so `m + 1` shifts of the accepting set cover at most `N / 4 < N` strings, and some
  `z < N` defeats every `y`.
-/

namespace OMA.R_opg_unconditional_derandomization_of_mathcal_am_R2

open Computability
open OMA.S_opg_unconditional_derandomization_of_mathcal_am

/-- `AM ⊆ MA` (open). -/
def H1 : Prop :=
  ∀ L : ℕ → Bool, InAM L →
    ∃ (p : Polynomial ℕ) (V : ℕ → Bool), InP V ∧ ∀ x : ℕ,
      (L x = true → ∃ w < 2 ^ p.eval (encodeNat x).length,
        2 * 2 ^ p.eval (encodeNat x).length ≤
          3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card) ∧
      (L x = false → ∀ w < 2 ^ p.eval (encodeNat x).length,
        3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card ≤
          2 ^ p.eval (encodeNat x).length)

/-- Error reduction for `MA` below the inverse witness and coin length. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (V : ℕ → Bool), InP V →
    ∃ (p' : Polynomial ℕ) (V' : ℕ → Bool), InP V' ∧ ∀ x : ℕ,
      ((∃ w < 2 ^ p.eval (encodeNat x).length,
        2 * 2 ^ p.eval (encodeNat x).length ≤
          3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card) →
        ∃ w < 2 ^ p'.eval (encodeNat x).length,
          4 * (p'.eval (encodeNat x).length + 1) *
              ((Finset.range (2 ^ p'.eval (encodeNat x).length)).filter
                fun r => V' (Nat.pair x (Nat.pair w r)) = false).card ≤
            2 ^ p'.eval (encodeNat x).length) ∧
      ((∀ w < 2 ^ p.eval (encodeNat x).length,
        3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card ≤
          2 ^ p.eval (encodeNat x).length) →
        ∀ w < 2 ^ p'.eval (encodeNat x).length,
          4 * (p'.eval (encodeNat x).length + 1) *
              ((Finset.range (2 ^ p'.eval (encodeNat x).length)).filter
                fun r => V' (Nat.pair x (Nat.pair w r)) = true).card ≤
            2 ^ p'.eval (encodeNat x).length)

/-- The Lautemann `Σ₂` verifier is polynomial time. On `t = ⟨x, ⟨y, z⟩⟩` with `m = p |x|`, it
accepts when `V ⟨x, ⟨y mod 2^m, (z mod 2^m) ⊕ (⌊⌊y / 2^m⌋ / (2^m)^j⌋ mod 2^m)⟩⟩` holds for
some `j ≤ m`. -/
def H3 : Prop :=
  ∀ (p : Polynomial ℕ) (V : ℕ → Bool), InP V →
    InP (fun t : ℕ =>
      (List.range (p.eval (encodeNat t.unpair.1).length + 1)).any fun j =>
        V (Nat.pair t.unpair.1 (Nat.pair
          (t.unpair.2.unpair.1 % 2 ^ p.eval (encodeNat t.unpair.1).length)
          ((t.unpair.2.unpair.2 % 2 ^ p.eval (encodeNat t.unpair.1).length) ^^^
            (t.unpair.2.unpair.1 / 2 ^ p.eval (encodeNat t.unpair.1).length /
                (2 ^ p.eval (encodeNat t.unpair.1).length) ^ j %
              2 ^ p.eval (encodeNat t.unpair.1).length)))))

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

/-- If the accepting set has density at most `1 / (4 (k + 1))`, then `k + 1` shifts of it never
cover all strings `a < 2 ^ k`. -/
theorem no_cover (k : ℕ) (f : ℕ → Bool) (s : ℕ)
    (hg : 4 * (k + 1) * ((Finset.range (2 ^ k)).filter fun a => f a = true).card ≤ 2 ^ k) :
    ∃ a < 2 ^ k, ∀ j < k + 1, f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k)) = false := by
  set g := ((Finset.range (2 ^ k)).filter fun a => f a = true).card with hgdef
  by_contra hcon
  have hcov : ∀ a < 2 ^ k, ∃ j < k + 1, f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k)) = true := by
    intro a ha
    by_contra hna
    apply hcon
    refine ⟨a, ha, fun j hj => ?_⟩
    cases hfa : f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k))
    · rfl
    · exact absurd ⟨j, hj, hfa⟩ hna
  have hle : 2 ^ k ≤ (k + 1) * g := by
    calc 2 ^ k = (Finset.range (2 ^ k)).card := (Finset.card_range _).symm
      _ ≤ ((Finset.range (k + 1)).biUnion fun j => (Finset.range (2 ^ k)).filter fun a =>
            f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k)) = true).card := by
          apply Finset.card_le_card
          intro a ha
          obtain ⟨j, hj, hf⟩ := hcov a (Finset.mem_range.mp ha)
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨j, hj, Finset.mem_range.mp ha, hf⟩
      _ ≤ ∑ j ∈ Finset.range (k + 1), ((Finset.range (2 ^ k)).filter fun a =>
            f (a ^^^ (s / (2 ^ k) ^ j % 2 ^ k)) = true).card := Finset.card_biUnion_le
      _ = ∑ _j ∈ Finset.range (k + 1), g := by
          apply Finset.sum_congr rfl
          intro j _
          exact card_xor k _ (Nat.mod_lt _ (by positivity)) (fun a => f a = true)
      _ = (k + 1) * g := by simp
  have hpos : 0 < 2 ^ k := by positivity
  have h4 : 4 * ((k + 1) * g) ≤ 2 ^ k := by rw [← mul_assoc]; exact hg
  omega

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_unconditional_derandomization_of_mathcal_am.main := by
  intro h1 h2 h3 L hL
  obtain ⟨p, V, hV, hMA⟩ := h1 L hL
  obtain ⟨p', V', hV', hamp⟩ := h2 p V hV
  refine ⟨p' * (p' + 2), _, h3 p' V' hV', fun x => ?_⟩
  simp only [Nat.unpair_pair]
  set m := p'.eval (encodeNat x).length with hm
  have hq : (p' * (p' + 2)).eval (encodeNat x).length = m + m * (m + 1) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, ← hm]
    ring
  have hQ : 2 ^ (m + m * (m + 1)) = 2 ^ m * (2 ^ m) ^ (m + 1) := by
    rw [pow_add, pow_mul]
  rw [hq, hQ]
  have hN : 0 < 2 ^ m := by positivity
  cases hLx : L x
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and, not_forall]
    intro y _
    have hw : y % 2 ^ m < 2 ^ m := Nat.mod_lt _ hN
    have hg := (hamp x).2 ((hMA x).2 hLx) (y % 2 ^ m) hw
    obtain ⟨a, ha, hall⟩ :=
      no_cover m (fun r => V' (Nat.pair x (Nat.pair (y % 2 ^ m) r))) (y / 2 ^ m) hg
    refine ⟨a, lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
    rw [Nat.mod_eq_of_lt ha]
    simp only [List.any_eq_true, List.mem_range, not_exists, not_and, Bool.not_eq_true]
    exact hall
  · obtain ⟨w0, hw0, hacc⟩ := (hMA x).1 hLx
    obtain ⟨w, hw', hbad⟩ := (hamp x).1 ⟨w0, hw0, hacc⟩
    have hw : w < 2 ^ m := hw'
    have hyes := yes_bound m (fun r => V' (Nat.pair x (Nat.pair w r))) hbad
    have hT : 0 < (2 ^ m) ^ (m + 1) := by positivity
    have hne : 0 < ((Finset.range ((2 ^ m) ^ (m + 1))).filter fun s =>
        ∀ a < 2 ^ m, ∃ j < m + 1,
          V' (Nat.pair x (Nat.pair w (a ^^^ (s / (2 ^ m) ^ j % 2 ^ m)))) = true).card := by
      omega
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hne
    rw [Finset.mem_filter, Finset.mem_range] at hS
    obtain ⟨hSlt, hcov⟩ := hS
    refine iff_of_true rfl ⟨w + 2 ^ m * S, ?_, fun z _ => ?_⟩
    · calc w + 2 ^ m * S < 2 ^ m + 2 ^ m * S := by omega
        _ = 2 ^ m * (S + 1) := by ring
        _ ≤ 2 ^ m * (2 ^ m) ^ (m + 1) := Nat.mul_le_mul_left _ hSlt
    · have hmod : (w + 2 ^ m * S) % 2 ^ m = w := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
      have hdiv : (w + 2 ^ m * S) / 2 ^ m = S := by
        rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hw, zero_add]
      rw [hmod, hdiv]
      obtain ⟨j, hj, hf⟩ := hcov (z % 2 ^ m) (Nat.mod_lt _ hN)
      simp only [List.any_eq_true, List.mem_range]
      exact ⟨j, hj, hf⟩

end OMA.R_opg_unconditional_derandomization_of_mathcal_am_R2
