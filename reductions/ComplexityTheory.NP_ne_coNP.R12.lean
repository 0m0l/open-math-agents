import FormalConjectures.Millennium.PvsNP

/-!
# `coAM ⊄ NP` suffices for `NP ≠ coNP` (Lautemann's `AM ⊆ Π₂ᴾ` plus the second-level collapse)

If `NP = coNP`, the polynomial hierarchy collapses to `NP`, and `AM ⊆ Π₂ᴾ` by the
Sipser–Gács–Lautemann covering argument, so `coAM ⊆ Σ₂ᴾ ⊆ NP`. Contrapositively, one language
whose complement has an Arthur–Merlin protocol but which is not in `NP` gives the target. `H4` is
that separation. It is equivalent to the target, since `coNP ⊆ coAM`, so it isolates the open
content while the covering argument and the collapse are proved here.

An Arthur–Merlin protocol for a language `M` is given by polynomials `p` (coin length) and `q`
(witness length) and a polynomial-time verifier `V`. With `m = p |x|`, Arthur's coins are a number
`r < 2 ^ m`, sent as the bit list `[r.testBit 0, …, r.testBit (m - 1)]`. Merlin answers with a
witness of length exactly `q |x|`. Outside an error set `B` of at most `2 ^ m / (4 (m + 1))`
coin strings, `M x` holds iff Merlin has an accepted answer. Error this small is reached from the
usual `1/3` by parallel repetition, so this is the standard class `AM`.

## The proof of `main`

Assume `NP = coNP`, and let `L` be the language of `H4`, so that the complement of `L` has the
protocol `(p, q, V)`. Write `A_x = {r < 2 ^ m | Merlin can answer r}`.

* `x ∈ L`: `A_x ⊆ B`, so the rejecting coin strings have density at least `1 - 1/(4(m+1))`.
  Lautemann's counting (`yes_bound`) gives `m + 1` shifts `s_j` such that every `z < 2 ^ m` has
  some `z ⊕ s_j ∉ A_x`. Packing the shifts into one number `s < 2 ^ (m (m + 1))` gives a `Σ₂ᴾ`
  certificate: for every `z` and every tuple of answers `w_0, …, w_m`, some `V` test fails.
* `x ∉ L`: `A_x` misses only coin strings in `B`, so for every `s`, the `m + 1` shifts of the
  complement of `A_x` do not cover everything (`no_cover`). Some `z` has all `z ⊕ s_j ∈ A_x`,
  and the answers for these coin strings defeat the certificate `s`.

So `L ∈ Σ₂ᴾ`, with the polynomial-time `Π`-verifier of `H3`. The Meyer–Stockmeyer collapse
(`sigma2_mem_NP`, from `H1` and `H2`) puts `L` in `NP`, contradicting `H4`.

`H1`, `H2` and `H3` are closure properties of polynomial time for the encoding used by
`ComplexityTheory.IsPolyTime`. In `H3`, bit lists are read back as numbers with
`foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0`, the universal string carries `z` in its first `m` bits
and the answer `w_j` in the block of length `q |x|` that starts at `m + j · q |x|`.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R12

open ComplexityTheory BitstringEncoding

/-- Negating a Boolean verifier preserves polynomial time. -/
def H1 : Prop :=
  ∀ R : List Bool × List Bool → Bool, IsPolyTime R → IsPolyTime (fun q => !R q)

/-- Two witnesses joined by `delimit` can be checked in polynomial time, with both length
bounds and a polynomial-time verifier on the extended input. -/
def H2 : Prop :=
  ∀ (p q : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    IsPolyTime (fun xt : List Bool × List Bool =>
      match undelimit xt.2 with
      | none => false
      | some (w, v) => decide (w.length ≤ p.eval xt.1.length) &&
          decide (v.length ≤ q.eval (delimit xt.1 ++ w).length) && R (delimit xt.1 ++ w, v))

/-- The Lautemann `Π`-verifier is polynomial time. On `(delimit x ++ S, y)` with `m = p |x|` and
`Q = q |x|`, it reads the shifts `s_j = ⌊s / (2^m)^j⌋ mod 2^m` from the number `s` written by `S`,
the coin string `z` from the first `m` bits of `y`, and the answer `w_j` from the block
`y[m + j Q, m + (j + 1) Q)`. It accepts short `y`, and otherwise accepts iff `V` rejects
`(delimit x ++ bits (z ⊕ s_j), w_j)` for some `j ≤ m`. -/
def H3 : Prop :=
  ∀ (p q : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V →
    IsPolyTime (fun uy : List Bool × List Bool =>
      match undelimit uy.1 with
      | none => false
      | some (x, S) =>
        decide (uy.2.length < p.eval x.length + (p.eval x.length + 1) * q.eval x.length) ||
        (List.range (p.eval x.length + 1)).any fun j =>
          !V (delimit x ++ (List.range (p.eval x.length)).map
              (((uy.2.take (p.eval x.length)).foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 ^^^
                (S.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 / (2 ^ p.eval x.length) ^ j %
                  2 ^ p.eval x.length)).testBit),
            (uy.2.drop (p.eval x.length + j * q.eval x.length)).take (q.eval x.length)))

/-- `coAM ⊄ NP` (open core, equivalent to the target): some language whose complement has an
Arthur–Merlin protocol (coin length `p`, witness length `q`, error at most
`2 ^ m / (4 (m + 1))` on `m = p |x|` coins) is not in `NP`. -/
def H4 : Prop :=
  ∃ L : DecisionProblem,
    (∃ (p q : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
      ∀ x : List Bool, ∃ B : Finset ℕ, 4 * (p.eval x.length + 1) * B.card ≤ 2 ^ p.eval x.length ∧
        ∀ r < 2 ^ p.eval x.length, r ∉ B →
          (L x = false ↔ ∃ w : List Bool, w.length = q.eval x.length ∧
            V (delimit x ++ (List.range (p.eval x.length)).map r.testBit, w) = true)) ∧
    L ∉ NP

/-- Polynomials with natural coefficients are monotone on `ℕ`. -/
theorem eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- If `NP = coNP`, every `Σ₂ᴾ` language given by `p` and `R` is in `NP`. -/
theorem sigma2_mem_NP (neg : H1) (merge : H2) (eq : NP = coNP) (L : DecisionProblem)
    (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (hR : IsPolyTime R)
    (hL : ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
      ∀ y : List Bool, y.length ≤ p.eval (delimit x ++ w).length →
        R (delimit x ++ w, y) = true) : L ∈ NP := by
  classical
  let U : DecisionProblem := fun z =>
    decide (∀ y : List Bool, y.length ≤ p.eval z.length → R (z, y) = true)
  have hU : U ∈ coNP := by
    refine ⟨p, fun q => !R q, neg R hR, fun z => ?_⟩
    change (!U z) = true ↔ _
    simp only [U, decide_eq_false_iff_not, not_forall, exists_prop, Bool.not_eq_eq_eq_not,
      Bool.not_true, Bool.not_eq_true]
  rw [← eq] at hU
  obtain ⟨p₃, R₃, hR₃, hU₃⟩ := hU
  have key : ∀ z, U z = true ↔ ∀ y : List Bool, y.length ≤ p.eval z.length → R (z, y) = true :=
    fun z => by simp only [U, decide_eq_true_eq]
  refine ⟨2 * p + 1 + p₃.comp (2 * Polynomial.X + 1 + p), _, merge p p₃ R₃ hR₃, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w, hw, hall⟩ := (hL x).1 hx
    obtain ⟨v, hv, hRv⟩ := (hU₃ (delimit x ++ w)).1 ((key _).2 hall)
    refine ⟨delimit w ++ v, ?_, ?_⟩
    · have hz : (delimit x ++ w).length ≤ 2 * x.length + 1 + p.eval x.length := by
        simp only [List.length_append, length_delimit]; omega
      have hm := eval_mono_nat p₃ hz
      simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        at hv hm ⊢
      omega
    · simp only [undelimit_delimit, hw, hv, hRv, decide_true, Bool.and_self]
  · rintro ⟨t, -, ht⟩
    simp only at ht
    split at ht
    · exact absurd ht Bool.false_ne_true
    · rename_i w v _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨hw, hv⟩, hRv⟩ := ht
      exact (hL x).2 ⟨w, hw, (key _).1 ((hU₃ _).2 ⟨v, hv, hRv⟩)⟩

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

/-- Reading back the first `n` bits of `s < 2 ^ n` gives `s`. -/
theorem ofBits_bits (n : ℕ) : ∀ s < 2 ^ n,
    ((List.range n).map s.testBit).foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 = s := by
  induction n with
  | zero => intro s hs; simp at hs; simp [hs]
  | succ n ih =>
    intro s hs
    have hmap : (List.range n).map (s.testBit ∘ Nat.succ) = (List.range n).map (s / 2).testBit := by
      apply List.map_congr_left
      intro i _
      simp [Nat.testBit_succ]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, hmap, List.foldr_cons,
      ih (s / 2) (by rw [pow_succ] at hs; omega), Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h] <;> omega

/-- A bit list of length `n` reads back as a number below `2 ^ n`. -/
theorem ofBits_lt (l : List Bool) : l.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.foldr_cons, List.length_cons, pow_succ]
    have := Bool.toNat_le b
    omega

theorem length_flatMap_range (Q : ℕ) (ws : ℕ → List Bool) (hws : ∀ j, (ws j).length = Q) :
    ∀ n, ((List.range n).flatMap ws).length = n * Q := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hws, Nat.succ_mul]

/-- Block `j` of a concatenation of blocks of length `Q`. -/
theorem block (Q : ℕ) (ws : ℕ → List Bool) (hws : ∀ j, (ws j).length = Q) :
    ∀ n j, j < n → (((List.range n).flatMap ws).drop (j * Q)).take Q = ws j := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have hlen := length_flatMap_range Q ws hws n
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have hjQ : j * Q + Q ≤ n * Q := by
        have := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at this; exact this
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop, hlen]; omega), ih j hj]
    · rw [← hlen, List.drop_left]
      simp [hws]

theorem main : H1 → H2 → H3 → H4 → type_of% @ComplexityTheory.NP_ne_coNP := by
  classical
  rintro neg merge lau ⟨L, ⟨p, q, V, hV, hAM⟩, hL⟩ eq
  apply hL
  refine sigma2_mem_NP neg merge eq L (p + (p + 1) * q + p * (p + 1)) _ (lau p q V hV)
    (fun x => ?_)
  obtain ⟨B, hB, hBx⟩ := hAM x
  set m := p.eval x.length with hm
  set Q := q.eval x.length with hQ
  set P := p + (p + 1) * q + p * (p + 1) with hP
  have hPx : P.eval x.length = m + (m + 1) * Q + m * (m + 1) := by
    simp only [hP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, ← hm, ← hQ]
  have hPmono : ∀ S : List Bool, m + (m + 1) * Q + m * (m + 1) ≤
      P.eval (delimit x ++ S).length := by
    intro S
    rw [← hPx]
    exact eval_mono_nat P (by simp only [List.length_append, length_delimit]; omega)
  set A : ℕ → Prop := fun r => ∃ w : List Bool, w.length = Q ∧
    V (delimit x ++ (List.range m).map r.testBit, w) = true with hA
  set f : ℕ → Bool := fun r => decide (¬ A r) with hf
  have hN : 0 < 2 ^ m := by positivity
  have hpm : (2 ^ m) ^ (m + 1) = 2 ^ (m * (m + 1)) := (pow_mul _ _ _).symm
  constructor
  · intro hx
    -- the coin strings Merlin can answer all lie in `B`
    have hsub : ((Finset.range (2 ^ m)).filter fun a => f a = false) ⊆ B := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, hf, decide_eq_false_iff_not,
        not_not] at hr
      by_contra hrB
      have := (hBx r hr.1 hrB).2 hr.2
      rw [hx] at this
      exact absurd this (by decide)
    have hb : 4 * (m + 1) * ((Finset.range (2 ^ m)).filter fun a => f a = false).card ≤ 2 ^ m :=
      le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)) hB
    have hyes := yes_bound m f hb
    have hT : 0 < (2 ^ m) ^ (m + 1) := by positivity
    have hne : 0 < ((Finset.range ((2 ^ m) ^ (m + 1))).filter fun s =>
        ∀ a < 2 ^ m, ∃ j < m + 1, f (a ^^^ (s / (2 ^ m) ^ j % 2 ^ m)) = true).card := by
      omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hne
    rw [Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hslt, hcov⟩ := hs
    refine ⟨(List.range (m * (m + 1))).map s.testBit, ?_, fun y hy => ?_⟩
    · simp only [List.length_map, List.length_range, hPx]
      omega
    · simp only [undelimit_delimit, ← hm, ← hQ]
      rw [ofBits_bits _ s (hpm ▸ hslt)]
      rcases Nat.lt_or_ge y.length (m + (m + 1) * Q) with hy' | hy'
      · simp [hy']
      · have hym : (y.take m).length = m := by
          rw [List.length_take]
          have : m ≤ m + (m + 1) * Q := Nat.le_add_right _ _
          omega
        have hz := ofBits_lt (y.take m)
        rw [hym] at hz
        obtain ⟨j, hj, hfj⟩ := hcov _ hz
        simp only [hf, decide_eq_true_eq, hA, not_exists, not_and] at hfj
        have hjQ : j * Q + Q ≤ (m + 1) * Q := by
          have := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hj)
          rw [Nat.succ_mul] at this; exact this
        have hwl : ((y.drop (m + j * Q)).take Q).length = Q := by
          rw [List.length_take, List.length_drop]; omega
        have hVf := hfj _ hwl
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
          Bool.not_eq_true']
        right
        exact ⟨j, hj, Bool.eq_false_iff.mpr hVf⟩
  · rintro ⟨S, -, hall⟩
    by_contra hx
    have hx' : L x = false := by simpa using hx
    set s := S.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 with hs
    -- outside `B`, Merlin can answer every coin string
    have hsub : ((Finset.range (2 ^ m)).filter fun a => f a = true) ⊆ B := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, hf, decide_eq_true_eq] at hr
      by_contra hrB
      exact hr.2 ((hBx r hr.1 hrB).1 hx')
    have hg : 4 * (m + 1) * ((Finset.range (2 ^ m)).filter fun a => f a = true).card ≤ 2 ^ m :=
      le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)) hB
    obtain ⟨a, ha, hall'⟩ := no_cover m f s hg
    have hans : ∀ j, ∃ w : List Bool, w.length = Q ∧ (j < m + 1 →
        V (delimit x ++ (List.range m).map (a ^^^ (s / (2 ^ m) ^ j % 2 ^ m)).testBit, w) =
          true) := by
      intro j
      by_cases hj : j < m + 1
      · have := hall' j hj
        simp only [hf, decide_eq_false_iff_not, not_not, hA] at this
        obtain ⟨w, hw, hVw⟩ := this
        exact ⟨w, hw, fun _ => hVw⟩
      · exact ⟨List.replicate Q false, by simp, fun h => absurd h hj⟩
    choose ws hwsl hwsV using hans
    set y := (List.range m).map a.testBit ++ (List.range (m + 1)).flatMap ws with hy
    have hlen : y.length = m + (m + 1) * Q := by
      simp only [hy, List.length_append, List.length_map, List.length_range,
        length_flatMap_range Q ws hwsl]
    have hyb : y.length ≤ P.eval (delimit x ++ S).length := by
      have := hPmono S
      omega
    have hR := hall y hyb
    simp only [undelimit_delimit, ← hm, ← hQ, ← hs] at hR
    have htake : y.take m = (List.range m).map a.testBit := by
      rw [hy]
      exact List.take_left' (by simp)
    have hdrop : ∀ j, y.drop (m + j * Q) = ((List.range (m + 1)).flatMap ws).drop (j * Q) := by
      intro j
      rw [hy, ← List.drop_drop, List.drop_left' (by simp)]
    simp only [htake, ofBits_bits m a ha, hdrop, hlen, lt_self_iff_false, decide_false,
      Bool.false_or, List.any_eq_true, List.mem_range, Bool.not_eq_true'] at hR
    obtain ⟨j, hj, hVj⟩ := hR
    rw [block Q ws hwsl (m + 1) j hj, hwsV j hj] at hVj
    exact absurd hVj (by decide)

end OMA.R_ComplexityTheory_NP_ne_coNP_R12
