import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2

/-!
# Reduction ComplexityTheory.P_eq_BPP.R2.H1.R1: `BPP ⊆ NP` from one-sided promise problems

The parent `R2.H1` asks for `BPP ⊆ NP`. This reduction proves that it is enough to put the
**one-sided** promise problems in (promise) `NP`. These are the problems that separate "no random
string accepts" from "at least `2/3` of them accept", i.e. complements of promise-`RP`
problems. The argument is the Sipser–Gács–Lautemann shift construction. Its inner universal
check over random strings is a promise-`coRP` question. An `NP` machine for that question,
combined with an existential guess of the shifts, gives an `NP` machine for the `BPP` language.
This is the promise form of `BPP ⊆ NP^prRP` (Buhrman–Fortnow, Goldreich–Zuckerman).

* `H1` (amplification): every `BPP` language has a verifier `R'` with `k = p' |x|` random bits
  that errs on at most `2^k / (4 (k + 1))` strings. This is a majority vote over polynomially many
  independent runs.
* `H2` (shift test, a polynomial-time closure): on `z = delimit x ++ s`, where `s` is cut into
  `k + 1` blocks of length `k`, the predicate "`r` is covered by none of the shifts" is
  polynomial time. It is verbatim the closure `R4.H2.R1.H2` of the same tree.
* `H3` (open core, `prcoRP ⊆ prNP`): every polynomial-time `Q` has a polynomial-time verifier `V`
  with a short accepted witness whenever no `r` satisfies `Q (z, r)`, and no accepted witness at
  all when at least `2/3` of the `r` do. It follows from one-sided derandomization
  (`prRP ⊆ prP`, the leaf `R4.H2.R1.H4`), by taking `V (z, w) = !D z`.
* `H4` (verifier, a polynomial-time closure): `(x, u) ↦ [f |x| ≤ |u|] ∧ V (delimit x ++ s, w)`,
  where `s` is the first `f |x|` bits of `u` and `w` is the rest, is polynomial time whenever
  `V` is.

## The proof of `main`

Let `L ∈ BPP`, let `R'` be the amplified verifier from `H1` and `k = p' |x|`. A tuple of `k + 1`
shifts *covers* if every `a ∈ {0,1}^k` has some shift `s_j` with `R' (x, a ⊕ s_j) = true`.

* If `L x` holds, `R'` rejects at most `2^k / (4 (k + 1))` strings `b`. A fixed `a` is left
  uncovered by exactly `b^(k+1)` tuples, so at most a quarter of all tuples fail to cover, and
  some tuple `s` covers. For it the shift test `Q` has no satisfying `r`. So `H3` gives a short
  witness `w`, and `s ++ w` is a witness for `x`.
* If `L x` fails, `R'` accepts at most `2^k / (4 (k + 1))` strings. Every tuple covers at most
  `(k + 1) g ≤ 2^k / 4` strings, so for **every** `s` at least `3/4` of the `r` satisfy `Q`. Then
  `H3` rejects every witness, and no `u` is accepted.

The witness bound is `(k + 1) k + q (2 |x| + 1 + (k + 1) k)`. The counting lemmas are exact
(`Finset` cardinalities over `Fin k → Bool`), and `main` uses no further assumptions.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R1

open ComplexityTheory BitstringEncoding

/-- Amplification below the inverse randomness length: every `BPP` language has a verifier with
`k = p' |x|` random bits that errs on at most `2^k / (4 (k + 1))` random strings. -/
def H1 : Prop :=
  ∀ L ∈ BPP, ∃ (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool), IsPolyTime R' ∧
    ∀ x : List Bool, 4 * (p'.eval x.length + 1) *
      (Finset.univ.filter fun r : Fin (p'.eval x.length) → Bool =>
        R' (x, List.ofFn r) ≠ L x).card ≤ 2 ^ p'.eval x.length

/-- The shift test is polynomial time: on `z = delimit x ++ s` and `r`, with `k = p' |x|`, check
that `R' (x, take k r ⊕ s_j)` is false for each block `s_j` of `s` of length `k`, `j ≤ k`. -/
def H2 : Prop :=
  ∀ (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool), IsPolyTime R' →
    IsPolyTime (fun zr : List Bool × List Bool =>
      match undelimit zr.1 with
      | none => false
      | some (x, s) =>
        (List.range (p'.eval x.length + 1)).all fun j =>
          !R' (x, List.zipWith Bool.xor (zr.2.take (p'.eval x.length))
            ((s.drop (j * p'.eval x.length)).take (p'.eval x.length))))

/-- One-sided promise problems have `NP` verifiers (`prcoRP ⊆ prNP`): a short accepted witness
when no `r` satisfies `Q (z, r)`, and no accepted witness when at least `2/3` of the `r` do. -/
def H3 : Prop :=
  ∀ (p : Polynomial ℕ) (Q : List Bool × List Bool → Bool), IsPolyTime Q →
    ∃ (q : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
      ∀ z : List Bool,
        ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card = 0 →
          ∃ w : List Bool, w.length ≤ q.eval z.length ∧ V (z, w) = true) ∧
        ((2 : ℚ) / 3 ≤ ((Finset.univ.filter fun r : Fin (p.eval z.length) → Bool =>
            Q (z, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (p.eval z.length) →
          ∀ w : List Bool, V (z, w) = false)

/-- The combined verifier is polynomial time: split `u` into its first `f |x|` bits `s` and the
rest `w`, check the length, and run `V` on `(delimit x ++ s, w)`. -/
def H4 : Prop :=
  ∀ (f : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V →
    IsPolyTime (fun xu : List Bool × List Bool =>
      decide (f.eval xu.1.length ≤ xu.2.length) &&
        V (delimit xu.1 ++ xu.2.take (f.eval xu.1.length), xu.2.drop (f.eval xu.1.length)))

/-- Polynomials with natural coefficients are monotone on `ℕ`. -/
theorem eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- Taking the first `k` bits of a longer list. -/
theorem take_ofFn_append (k d : ℕ) (a : Fin k → Bool) (b : Fin d → Bool) :
    (List.ofFn (Fin.append a b)).take k = List.ofFn a := by
  rw [List.ofFn_fin_append, List.take_left' (by simp)]

/-- A predicate of the first `k` of `K ≥ k` random bits: each `k`-bit prefix has `2^(K-k)`
extensions. -/
theorem card_take (k K : ℕ) (hk : k ≤ K) (f : List Bool → Bool) :
    (Finset.univ.filter fun r : Fin K → Bool => f ((List.ofFn r).take k) = true).card =
      2 ^ (K - k) * (Finset.univ.filter fun a : Fin k → Bool => f (List.ofFn a) = true).card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  have hset : (Finset.univ.filter fun r : Fin (k + d) → Bool => f ((List.ofFn r).take k) = true) =
      ((Finset.univ.filter fun a : Fin k → Bool => f (List.ofFn a) = true) ×ˢ
        (Finset.univ : Finset (Fin d → Bool))).map (Fin.appendEquiv k d).toEmbedding := by
    ext r
    rw [Finset.mem_map_equiv]
    obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendEquiv k d).surjective r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
      Finset.mem_product, and_true]
    rw [show (Fin.appendEquiv k d) (a, b) = Fin.append a b from rfl, take_ofFn_append]
  rw [hset, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, mul_comm]

/-- Shifting by a fixed `t` permutes `{0,1}^k`. -/
theorem card_xor (k : ℕ) (g : (Fin k → Bool) → Bool) (t : Fin k → Bool) (b : Bool) :
    (Finset.univ.filter fun a : Fin k → Bool => g (fun i => Bool.xor (a i) (t i)) = b).card =
      (Finset.univ.filter fun a : Fin k → Bool => g a = b).card := by
  let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun a i => Bool.xor (a i) (t i)
      invFun := fun a i => Bool.xor (a i) (t i)
      left_inv := fun a => by funext i; simp
      right_inv := fun a => by funext i; simp }
  exact Finset.card_equiv e (fun a => by simp [e])

/-- Pointwise `xor` of two lists of length `k`. -/
theorem zipWith_xor_ofFn (k : ℕ) (a t : Fin k → Bool) :
    List.zipWith Bool.xor (List.ofFn a) (List.ofFn t) =
      List.ofFn fun i => Bool.xor (a i) (t i) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp

/-- The `j`-th block of length `k` of a list of `(k + 1) k` bits. -/
theorem block_ofFn (k : ℕ) (s : Fin ((k + 1) * k) → Bool) (j : Fin (k + 1)) :
    ((List.ofFn s).drop (j.val * k)).take k =
      List.ofFn fun i : Fin k => s (finProdFinEquiv (j, i)) := by
  have hj := j.isLt
  have hle : j.val * k + k ≤ (k + 1) * k := by nlinarith
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro n h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    ext
    simp only [List.length_ofFn] at h2
    simp only [finProdFinEquiv_apply_val]
    ring

/-- The block decomposition `{0,1}^((k+1) k) ≃ ({0,1}^k)^(k+1)`. -/
theorem card_blocks (k : ℕ) (P : (Fin (k + 1) → Fin k → Bool) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun s : Fin ((k + 1) * k) → Bool =>
        P fun j i => s (finProdFinEquiv (j, i))).card =
      (Finset.univ.filter P).card := by
  let e : (Fin ((k + 1) * k) → Bool) ≃ (Fin (k + 1) → Fin k → Bool) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  refine Finset.card_equiv e (fun s => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

/-- Lautemann's union bound: at most `2^k b^(k+1)` shift tuples leave some `a` uncovered,
where `b` is the number of rejecting strings. -/
theorem card_not_cover (k : ℕ) (g : (Fin k → Bool) → Bool) :
    (Finset.univ.filter fun S : Fin (k + 1) → Fin k → Bool =>
        ∃ a : Fin k → Bool, ∀ j, g (fun i => Bool.xor (a i) (S j i)) = false).card ≤
      2 ^ k * (Finset.univ.filter fun a : Fin k → Bool => g a = false).card ^ (k + 1) := by
  classical
  have hsub : (Finset.univ.filter fun S : Fin (k + 1) → Fin k → Bool =>
        ∃ a : Fin k → Bool, ∀ j, g (fun i => Bool.xor (a i) (S j i)) = false) ⊆
      (Finset.univ : Finset (Fin k → Bool)).biUnion fun a =>
        Fintype.piFinset fun _ : Fin (k + 1) =>
          Finset.univ.filter fun t : Fin k → Bool => g (fun i => Bool.xor (a i) (t i)) = false := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨a, ha⟩ := hS
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_filter]
    exact ⟨a, ha⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hterm : ∀ a : Fin k → Bool,
      (Fintype.piFinset fun _ : Fin (k + 1) =>
          Finset.univ.filter fun t : Fin k → Bool =>
            g (fun i => Bool.xor (a i) (t i)) = false).card =
        (Finset.univ.filter fun a : Fin k → Bool => g a = false).card ^ (k + 1) := by
    intro a
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have := card_xor k g a false
    rw [← this]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> convert h using 2 <;> funext i <;> exact Bool.xor_comm _ _
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]

/-- With at most `2^k / (4 (k + 1))` rejecting strings, a quarter of the tuples suffices. -/
theorem lautemann_arith (k b : ℕ) (hb : 4 * (k + 1) * b ≤ 2 ^ k) :
    4 * (2 ^ k * b ^ (k + 1)) ≤ 2 ^ ((k + 1) * k) := by
  have h1 : 4 * 2 ^ k ≤ (4 * (k + 1)) ^ (k + 1) := by
    calc 4 * 2 ^ k ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by norm_num) k)
      _ = 4 ^ (k + 1) := by ring
      _ ≤ (4 * (k + 1)) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
  calc 4 * (2 ^ k * b ^ (k + 1)) = 4 * 2 ^ k * b ^ (k + 1) := by ring
    _ ≤ (4 * (k + 1)) ^ (k + 1) * b ^ (k + 1) := Nat.mul_le_mul_right _ h1
    _ = (4 * (k + 1) * b) ^ (k + 1) := (mul_pow _ _ _).symm
    _ ≤ (2 ^ k) ^ (k + 1) := Nat.pow_le_pow_left hb _
    _ = 2 ^ ((k + 1) * k) := by rw [← pow_mul, mul_comm]

/-- The union bound in the other direction: `k + 1` shifts of a set of `g` strings cover at
most `(k + 1) g` strings. -/
theorem card_cover_le (k : ℕ) (g : (Fin k → Bool) → Bool) (S : Fin (k + 1) → Fin k → Bool) :
    (Finset.univ.filter fun a : Fin k → Bool =>
        ∃ j, g (fun i => Bool.xor (a i) (S j i)) = true).card ≤
      (k + 1) * (Finset.univ.filter fun a : Fin k → Bool => g a = true).card := by
  classical
  have hsub : (Finset.univ.filter fun a : Fin k → Bool =>
        ∃ j, g (fun i => Bool.xor (a i) (S j i)) = true) ⊆
      (Finset.univ : Finset (Fin (k + 1))).biUnion fun j =>
        Finset.univ.filter fun a : Fin k → Bool => g (fun i => Bool.xor (a i) (S j i)) = true := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ha
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  rw [Finset.sum_congr rfl fun j _ => card_xor k g (S j) true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The inner test on `z = delimit x ++ s` depends only on the first `k = p' |x|` random
bits, and is true exactly when `a` is covered by none of the `k + 1` blocks of `s`. -/
theorem inner_count (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool) (x : List Bool)
    (s : Fin ((p'.eval x.length + 1) * p'.eval x.length) → Bool) :
    (Finset.univ.filter fun r : Fin (p'.eval (delimit x ++ List.ofFn s).length) → Bool =>
      (match undelimit (delimit x ++ List.ofFn s) with
        | none => false
        | some (x, s) =>
          (List.range (p'.eval x.length + 1)).all fun j =>
            !R' (x, List.zipWith Bool.xor ((List.ofFn r).take (p'.eval x.length))
              ((s.drop (j * p'.eval x.length)).take (p'.eval x.length)))) = true).card =
      2 ^ (p'.eval (delimit x ++ List.ofFn s).length - p'.eval x.length) *
        (Finset.univ.filter fun a : Fin (p'.eval x.length) → Bool =>
          ∀ j : Fin (p'.eval x.length + 1),
            R' (x, List.ofFn fun i => Bool.xor (a i) (s (finProdFinEquiv (j, i)))) =
              false).card := by
  have hkK : p'.eval x.length ≤ p'.eval (delimit x ++ List.ofFn s).length := by
    apply eval_mono_nat
    simp only [List.length_append, length_delimit]
    omega
  simp only [undelimit_delimit]
  rw [card_take _ _ hkK (fun t => (List.range (p'.eval x.length + 1)).all fun j =>
    !R' (x, List.zipWith Bool.xor t
      (((List.ofFn s).drop (j * p'.eval x.length)).take (p'.eval x.length))))]
  congr 2
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true, List.mem_range,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h j
    have := h j.val j.isLt
    rwa [block_ofFn _ s j, zipWith_xor_ofFn] at this
  · intro h j hj
    have := h ⟨j, hj⟩
    rwa [block_ofFn _ s ⟨j, hj⟩, zipWith_xor_ofFn]


/-- A list of length `N` is `List.ofFn` of some `Fin N → Bool`. -/
theorem exists_ofFn (l : List Bool) (N : ℕ) (h : l.length = N) :
    ∃ s : Fin N → Bool, List.ofFn s = l := by
  subst h
  exact ⟨_, List.ofFn_getElem⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_eq_BPP_R2.H1 := by
  intro h1 h2 h3 h4 L hL
  obtain ⟨p', R', hR', hamp⟩ := h1 L hL
  obtain ⟨q, V, hV, hVspec⟩ := h3 p' _ (h2 p' R' hR')
  refine ⟨(p' + 1) * p' + q.comp (2 * Polynomial.X + 1 + (p' + 1) * p'), _,
    h4 ((p' + 1) * p') V hV, fun x => ?_⟩
  have hN : ((p' + 1) * p').eval x.length = (p'.eval x.length + 1) * p'.eval x.length := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one]
  have hB : ((p' + 1) * p' + q.comp (2 * Polynomial.X + 1 + (p' + 1) * p')).eval x.length =
      (p'.eval x.length + 1) * p'.eval x.length +
        q.eval (2 * x.length + 1 + (p'.eval x.length + 1) * p'.eval x.length) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat]
  have hinner := inner_count p' R' x
  have hamx := hamp x
  rw [hB]
  dsimp only
  simp only [hN]
  set k := p'.eval x.length with hk
  constructor
  · intro hLx
    have hb : 4 * (k + 1) * (Finset.univ.filter fun a : Fin k → Bool =>
        R' (x, List.ofFn a) = false).card ≤ 2 ^ k := by
      have hset : (Finset.univ.filter fun a : Fin k → Bool => R' (x, List.ofFn a) = false) =
          (Finset.univ.filter fun a : Fin k → Bool => R' (x, List.ofFn a) ≠ L x) := by
        ext a
        simp [hLx]
      rw [hset]
      exact hamx
    have hnc := card_not_cover k (fun a => R' (x, List.ofFn a))
    have hblk := card_blocks k (fun S => ∃ a : Fin k → Bool, ∀ j,
      (fun a => R' (x, List.ofFn a)) (fun i => Bool.xor (a i) (S j i)) = false)
    have harith := lautemann_arith k _ hb
    obtain ⟨s, hs⟩ : ∃ s : Fin ((k + 1) * k) → Bool, ¬ ∃ a : Fin k → Bool, ∀ j : Fin (k + 1),
        R' (x, List.ofFn fun i => Bool.xor (a i) (s (finProdFinEquiv (j, i)))) = false := by
      by_contra hall
      have hfull : (Finset.univ.filter fun s : Fin ((k + 1) * k) → Bool =>
          ∃ a : Fin k → Bool, ∀ j : Fin (k + 1),
            R' (x, List.ofFn fun i => Bool.xor (a i) (s (finProdFinEquiv (j, i)))) = false) =
          Finset.univ := by
        rw [Finset.filter_eq_self]
        intro s _
        by_contra hs
        exact hall ⟨s, hs⟩
      simp only at hblk hnc
      rw [hfull, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hblk
      have hpos : 0 < 2 ^ ((k + 1) * k) := by positivity
      omega
    have h0 := (hVspec (delimit x ++ List.ofFn s)).1
    rw [hinner s] at h0
    have hemp : (Finset.univ.filter fun a : Fin k → Bool => ∀ j : Fin (k + 1),
        R' (x, List.ofFn fun i => Bool.xor (a i) (s (finProdFinEquiv (j, i)))) = false) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ ha
      exact hs ⟨a, ha⟩
    rw [hemp, Finset.card_empty, mul_zero] at h0
    obtain ⟨w, hw, hVw⟩ := h0 rfl
    have hzlen : (delimit x ++ List.ofFn s).length = 2 * x.length + 1 + (k + 1) * k := by
      simp only [List.length_append, length_delimit, List.length_ofFn]
    rw [hzlen] at hw
    refine ⟨List.ofFn s ++ w, ?_, ?_⟩
    · simp only [List.length_append, List.length_ofFn]
      omega
    · have htake : (List.ofFn s ++ w).take ((k + 1) * k) = List.ofFn s :=
        List.take_left' (by simp)
      have hdrop : (List.ofFn s ++ w).drop ((k + 1) * k) = w :=
        List.drop_left' (by simp)
      simp only [List.length_append, List.length_ofFn, htake, hdrop, hVw, Bool.and_true,
        decide_eq_true_eq]
      omega
  · rintro ⟨u, -, hu⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hu
    obtain ⟨hlen, hVu⟩ := hu
    by_contra hLx
    have hLf : L x = false := by simpa using hLx
    have hg : 4 * (k + 1) * (Finset.univ.filter fun a : Fin k → Bool =>
        R' (x, List.ofFn a) = true).card ≤ 2 ^ k := by
      have hset : (Finset.univ.filter fun a : Fin k → Bool => R' (x, List.ofFn a) = true) =
          (Finset.univ.filter fun a : Fin k → Bool => R' (x, List.ofFn a) ≠ L x) := by
        ext a
        simp [hLf]
      rw [hset]
      exact hamx
    obtain ⟨s, hs⟩ := exists_ofFn (u.take ((k + 1) * k)) ((k + 1) * k)
      (by rw [List.length_take]; omega)
    rw [← hs] at hVu
    have hrej := (hVspec (delimit x ++ List.ofFn s)).2 ?_ (u.drop ((k + 1) * k))
    · rw [hrej] at hVu
      exact Bool.false_ne_true hVu
    rw [hinner s]
    have hkK : k ≤ p'.eval (delimit x ++ List.ofFn s).length := by
      apply eval_mono_nat
      simp only [List.length_append, length_delimit]
      omega
    have hcl := card_cover_le k (fun a => R' (x, List.ofFn a))
      (fun j i => s (finProdFinEquiv (j, i)))
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun a : Fin k → Bool => ∀ j : Fin (k + 1),
        R' (x, List.ofFn fun i => Bool.xor (a i) (s (finProdFinEquiv (j, i)))) = false)
    have hneg : (Finset.univ.filter fun a : Fin k → Bool => ¬ ∀ j : Fin (k + 1),
          R' (x, List.ofFn fun i => Bool.xor (a i) (s (finProdFinEquiv (j, i)))) = false) =
        (Finset.univ.filter fun a : Fin k → Bool => ∃ j : Fin (k + 1),
          R' (x, List.ofFn fun i => Bool.xor (a i) (s (finProdFinEquiv (j, i)))) = true) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, Bool.not_eq_false]
    rw [hneg, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsplit
    have hU : 3 * 2 ^ k ≤ 4 * (Finset.univ.filter fun a : Fin k → Bool => ∀ j : Fin (k + 1),
        R' (x, List.ofFn fun i => Bool.xor (a i) (s (finProdFinEquiv (j, i)))) = false).card := by
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    generalize p'.eval (delimit x ++ List.ofFn s).length = K at hkK ⊢
    generalize (Finset.univ.filter fun a : Fin k → Bool => ∀ j : Fin (k + 1),
        R' (x, List.ofFn fun i => Bool.xor (a i) (s (finProdFinEquiv (j, i)))) = false).card = U
      at hU ⊢
    have hpow : 2 ^ (K - k) * 2 ^ k = 2 ^ K := by
      rw [← pow_add, Nat.sub_add_cancel hkK]
    have hnat : 3 * 2 ^ K ≤ 4 * (2 ^ (K - k) * U) := by
      have hm := Nat.mul_le_mul_left (2 ^ (K - k)) hU
      rw [← hpow]
      calc 3 * (2 ^ (K - k) * 2 ^ k) = 2 ^ (K - k) * (3 * 2 ^ k) := by ring
        _ ≤ 2 ^ (K - k) * (4 * U) := hm
        _ = 4 * (2 ^ (K - k) * U) := by ring
    have hq : ((3 * 2 ^ K : ℕ) : ℚ) ≤ ((4 * (2 ^ (K - k) * U) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hTpos : (0 : ℚ) ≤ 2 ^ K := by positivity
    push_cast at hq ⊢
    linarith

end OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R1
