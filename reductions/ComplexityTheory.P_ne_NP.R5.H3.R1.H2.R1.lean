import OMAReductions.R_ComplexityTheory_P_ne_NP_R5_H3_R1
import Mathlib

/-!
# From predicting one table bit to a lower bound for block replay

The first hypothesis concerns distributions supported on small circuits.
Even with a fixed completion of the unknown suffix and a choice of output
polarity, a polynomial size circuit cannot predict the next bit well.
The second hypothesis is a simulation problem for an arbitrary transition
rule. It asks for a circuit for the complement of bounded rejection,
with no promise about the language recognized.

We count all small tables, including programs that read future wires.
We then replace uniform bits by generated bits one at a time. Pairing
completions that differ only at the next bit converts the change in test
acceptance to prediction advantage. All averages are finite.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1_H2_R1

open Finset
open scoped BigOperators

/-- Hard prediction at arbitrarily large arities. Each seed selects a small
circuit. The predictor sees the earlier bits and arbitrary fixed padding. -/
def H1 : Prop :=
  ∀ d n₀ : ℕ, ∃ n ≥ n₀, ∃ (m : ℕ) (G : (Fin m → Bool) → Fin (2^n) → Bool),
    (∀ z, ∃ (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ 2 ^ Nat.sqrt n ∧
      ∀ j : Fin (2^n), G z j =
        (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j.val k.val)).getD o false) ∧
    ∀ (i : Fin (2^n)) (r : Fin (2^n) → Bool) (b : Bool)
      (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ (2^n + 2)^d →
      (𝔼 z : (Fin m → Bool),
        let x := List.ofFn fun j : Fin (2^n) => if j.val < i.val then G z j else r j
        let a := (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: x)).getD o false
        if (a == b) = G z i then (1 : ℚ) else 0) ≤ 1/2 + 1/(4 * (2 : ℚ)^n)

/-- Polynomial size simulation of the bounded block replay predicate.
Output zero means that a rejecting transcript exists. -/
def H2 : Prop :=
  ∀ (Q A C : ℕ) (hQ : 0 < Q) (hA : 0 < A)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3)),
    ∃ d : ℕ, ∀ n : ℕ, ∃ (gates : List (ℕ × ℕ)) (out : ℕ),
      gates.length ≤ (2^n + 2)^d ∧ ∀ tt : List Bool, tt.length = 2^n →
      let a := (gates.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
        (false :: true :: tt)).getD out false
      let B := 2 ^ (Nat.log 2 (tt.length + 1) / 2)
      let fB : Sum Bool (Fin Q × ℕ × (Fin B → Fin A) × ℤ) → _ := fun
        | .inl b => .inl b
        | .inr (st, i, l, o) => if h : 0 ≤ o ∧ o < B then
            match δ st tt[i]? (l ⟨o.toNat, by omega⟩) with
            | .inl b => .inl b
            | .inr (st', a, s, d) =>
              .inr (st', if a then i + 1 else i, Function.update l ⟨o.toNat, by omega⟩ s, o + d.val - 1)
          else .inr (st, i, l, o)
      a = false ↔ ∃ (r : Fin B) (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)),
        (∃ d, g[0]? = some (0, d, ⟨0, hQ⟩, r, 0)) ∧ B * (g.length - 1) ≤ (g.map (·.2.1)).sum ∧
        ((g.map (·.2.1)).sum : ℝ) ≤ (C : ℝ) * ((tt.length + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) ∧
        ∀ k : ℤ, ((List.range g.length).foldl (fun acc j => match acc, g[j]? with
          | some l, some (kj, dt, st, o, i) => if kj = k then
              match fB^[dt] (.inr (st, i, l, o.val)), g[j + 1]? with
              | .inr (st1, i1, l', o1), some (k', _, st', o', i') =>
                if (st1, i1, o1) = (st', i', (o'.val : ℤ) + (k' - kj) * B) then some l' else none
              | .inl false, none => some l
              | _, _ => none else some l
          | _, _ => none) (some (fun _ : Fin B => ⟨0, hA⟩))).isSome

section Counting

private def gate (w : List Bool) (p : ℕ × ℕ) : List Bool :=
  w ++ [!(w.getD p.1 false && w.getD p.2 false)]

private def tab (n : ℕ) (g : List (ℕ × ℕ)) (o : ℕ) (j : Fin (2^n)) : Bool :=
  (g.foldl gate (false :: true :: List.ofFn fun k : Fin n =>
    Nat.testBit j.val k.val)).getD o false

private def clip (L : ℕ) (p : ℕ × ℕ) := (min p.1 L, min p.2 L)

private lemma clip_read {w : List Bool} {L : ℕ} (hw : w.length ≤ L) (i : ℕ) :
    w.getD (min i L) false = w.getD i false := by
  rcases le_total i L with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.getD_eq_default _ _ hw, List.getD_eq_default _ _ (hw.trans h)]

private lemma clip_run (L : ℕ) (g : List (ℕ × ℕ)) (w : List Bool)
    (hw : w.length + g.length ≤ L) (o : ℕ) :
    ((g.map (clip L)).foldl gate w).getD (min o L) false =
      (g.foldl gate w).getD o false := by
  induction g generalizing w with
  | nil => exact clip_read (by simpa using hw) o
  | cons p g ih =>
    rw [List.length_cons] at hw
    have h : w.length ≤ L := by omega
    have he : gate w (clip L p) = gate w p := by
      simp only [gate, clip, clip_read h]
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, he]
    apply ih
    simp only [gate, List.length_append, List.length_cons, List.length_nil]
    omega

private abbrev Code (s L : ℕ) :=
  Fin (s+1) × (Fin s → Fin (L+1) × Fin (L+1)) × Fin (L+1)

private def decode {s L : ℕ} (n : ℕ) (c : Code s L) : Fin (2^n) → Bool :=
  tab n (List.ofFn fun i : Fin c.1.val =>
    let p := c.2.1 (i.castLE (Nat.le_of_lt_succ c.1.isLt))
    (p.1.val, p.2.val)) c.2.2.val

private lemma encode {s n L : ℕ} (hL : n + 2 + s ≤ L)
    (g : List (ℕ × ℕ)) (o : ℕ) (hg : g.length ≤ s) :
    ∃ c : Code s L, decode n c = tab n g o := by
  let a : Fin s → Fin (L+1) × Fin (L+1) := fun i =>
    let p := g.getD i.val (0, 0)
    (⟨min p.1 L, Nat.lt_succ_of_le (min_le_right _ _)⟩,
     ⟨min p.2 L, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  refine ⟨(⟨g.length, Nat.lt_succ_of_le hg⟩, a,
    ⟨min o L, Nat.lt_succ_of_le (min_le_right _ _)⟩), ?_⟩
  have he : (List.ofFn fun i : Fin g.length =>
      ((a (i.castLE hg)).1.val, (a (i.castLE hg)).2.val)) = g.map (clip L) := by
    apply List.ext_getElem
    · simp
    intro i _ hi
    rw [List.length_map] at hi
    simp [a, clip, List.getD_eq_getElem?_getD]
  funext j
  simp only [decode, he, tab]
  apply clip_run
  simp only [List.length_cons, List.length_ofFn]
  omega

private lemma room (k : ℕ) (hk : 8 ≤ k) : (k+1)*(k+1) + 3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

private lemma code_count (n : ℕ) (hn : 64 ≤ n) :
    let s := 2^n.sqrt
    2 * Fintype.card (Code s (n+2+s)) ≤ 2^(2^n) := by
  let k := n.sqrt
  let s := 2^k
  let L := n+2+s+1
  have hk : 8 ≤ k := Nat.le_sqrt.mpr hn
  have hn' : n < (k+1)*(k+1) := Nat.lt_succ_sqrt n
  have hL : L ≤ 2*s := by
    have hr : (k+1)*(k+1)+3 ≤ s := room k hk
    unfold L
    omega
  have hs : 2 ≤ s := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ k by omega)
  have hpow : 8*s*s ≤ 2^n := by
    have hk' : k*k ≤ n := Nat.sqrt_le n
    change 2^3 * 2^k * 2^k ≤ 2^n
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  change 2 * ((s+1) * ((L * L)^s * L)) ≤ 2^(2^n)
  have ha : s+1 ≤ 2^L := (show s+1 ≤ L by unfold L; omega).trans Nat.lt_two_pow_self.le
  have hb : L ≤ 2^L := Nat.lt_two_pow_self.le
  calc
    _ ≤ 2^1 * (2^L * ((2^L * 2^L)^s * 2^L)) :=
      Nat.mul_le_mul (by decide) (Nat.mul_le_mul ha (Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.mul_le_mul hb hb) _) hb))
    _ = 2^(1 + (L + ((L+L)*s + L))) := by simp only [pow_add, pow_mul]
    _ ≤ 2^(2^n) := by
      apply Nat.pow_le_pow_right (by decide)
      nlinarith [Nat.mul_le_mul_right s hL, Nat.mul_le_mul_right s hs]

private lemma sparse (n : ℕ) (hn : 64 ≤ n) (D : (Fin (2^n) → Bool) → Bool)
    (h : ∀ x, D x = true → ∃ g o, List.length g ≤ 2^n.sqrt ∧ x = tab n g o) :
    (𝔼 x : (Fin (2^n) → Bool), if D x then (1 : ℚ) else 0) ≤ 1/2 := by
  let s := 2^n.sqrt
  let L := n+2+s
  have hc : (univ.filter fun x => D x = true).card ≤ Fintype.card (Code s L) := by
    rw [← card_univ]
    apply card_le_card_of_surjOn (decode n)
    intro x hx
    obtain ⟨g, o, hg, he⟩ := h x (mem_filter.mp hx).2
    obtain ⟨c, hc⟩ := encode (s := s) (n := n) (L := L) le_rfl g o hg
    exact ⟨c, mem_univ _, hc.trans he.symm⟩
  have htwo := (Nat.mul_le_mul_left 2 hc).trans (code_count n hn)
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [one_mul, mul_comm]
  exact_mod_cast htwo

end Counting

section Hybrid

variable {N : ℕ}

private def mix (x r : Fin N → Bool) (k : ℕ) (j : Fin N) : Bool :=
  if j.val < k then x j else r j

private def toggle (i : Fin N) (r : Fin N → Bool) (j : Fin N) : Bool :=
  if j = i then !(r j) else r j

private lemma twice (i : Fin N) : Function.Involutive (toggle i) := by
  intro r
  funext j
  by_cases h : j = i <;> simp [toggle, h]

private def accept (D : (Fin N → Bool) → Bool) (x : Fin N → Bool) : ℚ :=
  if D x then 1 else 0

private def win (D : (Fin N → Bool) → Bool) (x : Fin N → Bool)
    (i : Fin N) (r : Fin N → Bool) : ℚ :=
  if (D (mix x r i.val) == r i) = x i then 1 else 0

private lemma paired (D : (Fin N → Bool) → Bool) (x : Fin N → Bool)
    (i : Fin N) (r : Fin N → Bool) :
    let F := fun t => win D x i t + accept D (mix x t i.val)
    F r + F (toggle i r) = 1 + 2 * accept D (mix x r (i.val+1)) := by
  have h : mix x r (i.val+1) =
      if r i = x i then mix x r i.val else mix x (toggle i r) i.val := by
    funext j
    by_cases hj : j = i
    · subst j
      cases hr : r i <;> cases hx : x i <;> simp [mix, toggle, hr, hx]
    · have e : j.val < i.val + 1 ↔ j.val < i.val := by omega
      split <;> simp [mix, e, toggle, hj]
  have ht : toggle i r i = !(r i) := by simp [toggle]
  dsimp only [win, accept]
  rw [h, ht]
  cases hx : x i <;> cases hr : r i <;>
    cases ha : D (mix x r i.val) <;> cases hb : D (mix x (toggle i r) i.val) <;>
    norm_num [ha, hb]

private lemma step_change (D : (Fin N → Bool) → Bool) (x : Fin N → Bool) (i : Fin N) :
    (𝔼 r, accept D (mix x r (i.val+1))) - (𝔼 r, accept D (mix x r i.val)) =
      (𝔼 r, win D x i r) - 1/2 := by
  let F := fun r => win D x i r + accept D (mix x r i.val)
  have ht : (𝔼 r, F (toggle i r)) = 𝔼 r, F r :=
    Fintype.expect_equiv (Equiv.ofBijective _ (twice i).bijective) _ _ (fun _ => rfl)
  have hp : (𝔼 r, (F r + F (toggle i r))) =
      𝔼 r, ((1 : ℚ) + (accept D (mix x r (i.val+1)) + accept D (mix x r (i.val+1)))) := by
    apply expect_congr rfl
    intro r _
    rw [← two_mul]
    exact paired D x i r
  rw [expect_add_distrib, ht] at hp
  simp only [F, expect_add_distrib, Fintype.expect_const] at hp
  linarith

private lemma gap {m : ℕ} (D : (Fin N → Bool) → Bool)
    (G : (Fin m → Bool) → Fin N → Bool) (ε : ℚ)
    (hyes : ∀ z, D (G z) = true)
    (hpred : ∀ i r, (𝔼 z, win D (G z) i r) ≤ 1/2 + ε) :
    1 - (𝔼 r, accept D r) ≤ (N : ℚ) * ε := by
  let P := fun k => 𝔼 z, 𝔼 r, accept D (mix (G z) r k)
  have step (k : ℕ) (hk : k < N) : P (k+1) - P k ≤ ε := by
    let i : Fin N := ⟨k, hk⟩
    have he : P (k+1) - P k = (𝔼 z, 𝔼 r, win D (G z) i r) - 1/2 := by
      unfold P
      rw [← expect_sub_distrib]
      calc
        _ = 𝔼 z, ((𝔼 r, win D (G z) i r) - 1/2) := by
          apply expect_congr rfl
          exact fun z _ => step_change D (G z) i
        _ = _ := by rw [expect_sub_distrib, Fintype.expect_const]
    rw [he, expect_comm]
    have hu : (𝔼 r, 𝔼 z, win D (G z) i r) ≤ 1/2 + ε :=
      expect_le univ_nonempty (fun r _ => hpred i r)
    linarith
  have hs : (∑ k ∈ range N, (P (k+1) - P k)) ≤ ∑ _k ∈ range N, ε :=
    sum_le_sum (fun k hk => step k (mem_range.mp hk))
  have hend : P N = 1 := by
    have hm (z : Fin m → Bool) (r : Fin N → Bool) : mix (G z) r N = G z := by
      funext j
      simp [mix, j.isLt]
    simp only [P, hm, accept, hyes, if_true, Fintype.expect_const]
  have hstart : P 0 = 𝔼 r, accept D r := by
    have hm (x r : Fin N → Bool) : mix x r 0 = r := by funext j; simp [mix]
    simp only [P, hm, Fintype.expect_const]
  simpa only [sum_range_sub, hend, hstart, sum_const, card_range, nsmul_eq_mul] using hs

end Hybrid

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1.H2 := by
  rintro hard sim ⟨Q, A, C, hQ, hA, δ, cert⟩
  obtain ⟨d, hd⟩ := sim Q A C hQ hA δ
  obtain ⟨n, hn, m, G, small, pred⟩ := hard d 64
  obtain ⟨g, o, hg, test⟩ := hd n
  let D := fun x : Fin (2^n) → Bool =>
    (g.foldl gate (false :: true :: List.ofFn x)).getD o false
  have classify (x : Fin (2^n) → Bool) :
      D x = true ↔ ∃ w a, List.length w ≤ 2^n.sqrt ∧ x = tab n w a := by
    have he := (test (List.ofFn x) List.length_ofFn).trans (cert (List.ofFn x)).symm
    change D x = false ↔ ¬ _ at he
    rw [← Bool.not_eq_false, he, not_not]
    constructor
    · rintro ⟨k, hk, w, a, hw, heval⟩
      rw [List.length_ofFn] at hk
      have e : n = k := Nat.pow_right_injective (by decide : 2 ≤ 2) hk
      subst k
      refine ⟨w, a, hw, ?_⟩
      funext j
      have hj := heval j.val j.isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        List.getElem_ofFn] at hj
      exact hj
    · rintro ⟨w, a, hw, rfl⟩
      refine ⟨n, List.length_ofFn, w, a, hw, ?_⟩
      intro j hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj),
        List.getElem_ofFn]
      rfl
  have yes (z : Fin m → Bool) : D (G z) = true := by
    obtain ⟨w, a, hw, heval⟩ := small z
    exact (classify _).mpr ⟨w, a, hw, funext heval⟩
  have hlow := gap D G (1 / (4 * (2 : ℚ)^n)) yes
    (fun i r => pred i r (r i) g o hg)
  have hhigh := sparse n hn D (fun x => (classify x).mp)
  have he : ((2^n : ℕ) : ℚ) * (1 / (4 * (2 : ℚ)^n)) = 1/4 := by
    push_cast
    field_simp
  rw [he] at hlow
  unfold accept at hlow
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1_H2_R1
