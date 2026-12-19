import FormalConjectures.ErdosProblems.«1157»
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# An exact product formula for configuration extremal numbers

One product encodes edge choices and a second encodes the slack in each local
edge budget. A single radix digit counts the choices meeting all budgets,
weighted by a power of the edge-count base. The integer logarithm in that
base gives the answer. The formula uses only individual r-sets and k-sets,
not a sum or optimization over hypergraphs. The integers involved are large.
-/

namespace OMA

open Finset

def digit (b t x : ℕ) : ℕ := x / b ^ t % b

lemma digit_sum {ι : Type*} (I : Finset ι) (a e : ι → ℕ) {b : ℕ}
    (hb : 1 < b) (ha : (∑ i ∈ I, a i) < b) (t : ℕ) :
    digit b t (∑ i ∈ I, a i * b ^ e i) = ∑ i ∈ I, if e i = t then a i else 0 := by
  let L := ∑ i ∈ I, if e i < t then a i * b ^ e i else 0
  let D := ∑ i ∈ I, if e i = t then a i else 0
  let U := ∑ i ∈ I, if t < e i then a i * b ^ (e i - (t + 1)) else 0
  have hp : 0 < b ^ t := pow_pos (by omega) _
  have hD : D < b := lt_of_le_of_lt (Finset.sum_le_sum fun i _ => by split <;> simp) ha
  have hL : L < b ^ t := by
    have h : L * b ≤ (∑ i ∈ I, a i) * b ^ t := by
      simp only [L, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      split
      next hi =>
        rw [mul_assoc, ← pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      next => simp
    apply lt_of_mul_lt_mul_right (a := b) _ (Nat.zero_le _)
    rw [mul_comm (b ^ t) b]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right ha hp)
  have heq : (∑ i ∈ I, a i * b ^ e i) = b ^ t * (D + b * U) + L := by
    simp only [L, D, U, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (e i) t with hi | hi | hi
    · simp [hi, hi.ne, Nat.not_lt_of_ge hi.le]
    · simp [hi, mul_comm]
    · have he : t + 1 + (e i - (t + 1)) = e i := by omega
      rw [if_neg (Nat.not_lt_of_ge hi.le), if_neg hi.ne', if_pos hi]
      simp only [mul_zero, zero_add, add_zero]
      calc
        a i * b ^ e i = a i * (b ^ (t + 1) * b ^ (e i - (t + 1))) := by rw [← pow_add, he]
        _ = _ := by rw [pow_succ]; ac_rfl
  unfold digit
  rw [heq, Nat.mul_add_div hp, Nat.div_eq_of_lt hL, add_zero,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hD]

def family (n j : ℕ) : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard j

def code {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ v ∈ S, 2 ^ v.val

lemma code_injective (n : ℕ) : Function.Injective (@code n) := by
  intro S T h
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  apply Finset.map_injective emb
  apply Finset.geomSum_injective (n := 2) (by omega)
  simpa [emb, code] using h

variable {α : Type*} [DecidableEq α]

def load (H : Finset (Finset α)) (S : Finset α) : ℕ := (H.filter (· ⊆ S)).card

def weight (K : Finset (Finset α)) (p : Finset α → ℕ) (e : Finset α) : ℕ :=
  ∑ S ∈ K, if e ⊆ S then p S else 0

def packed (E K : Finset (Finset α)) (p : Finset α → ℕ) (s x b : ℕ) : ℕ :=
  (∏ e ∈ E, (x * b ^ weight K p e + 1)) *
    ∏ S ∈ K, ∑ j : Fin s, b ^ (j.val * p S)

def exponent (K : Finset (Finset α)) (p : Finset α → ℕ) {s : ℕ}
    (H : Finset (Finset α)) (j : ↥K → Fin s) : ℕ :=
  ∑ S : ↥K, (load H S.val + (j S).val) * p S.val

lemma weight_sum (H K : Finset (Finset α)) (p : Finset α → ℕ) :
    (∑ e ∈ H, weight K p e) = ∑ S : ↥K, load H S.val * p S.val := by
  rw [Finset.sum_coe_sort K (fun S => load H S * p S)]
  simp only [weight, sum_comm (s := H) (t := K), load]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter]
  simp

lemma packed_expand (E K : Finset (Finset α)) (p : Finset α → ℕ) (s x b : ℕ) :
    packed E K p s x b = ∑ z ∈ E.powerset ×ˢ (univ : Finset (↥K → Fin s)),
      x ^ z.1.card * b ^ exponent K p z.1 z.2 := by
  classical
  unfold packed
  rw [Finset.prod_add, ← Finset.prod_coe_sort, Finset.prod_univ_sum, Finset.sum_product]
  simp only [Finset.prod_const_one, mul_one, Fintype.piFinset_univ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro H _
  apply sum_congr rfl
  intro j _
  simp only [exponent, add_mul, sum_add_distrib, pow_add, Finset.prod_pow_eq_pow_sum,
    Finset.prod_mul_distrib, Finset.prod_const, weight_sum, mul_assoc]

lemma packed_bound (E K : Finset (Finset α)) (s x : ℕ) :
    (∑ z ∈ E.powerset ×ˢ (univ : Finset (↥K → Fin s)), x ^ z.1.card) <
      (x + 1)^E.card * s^K.card + 1 := by
  classical
  rw [sum_product]
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
  change (∑ H ∈ E.powerset, s^K.card * x^H.card) < _
  have hp : (∑ H ∈ E.powerset, x ^ H.card) = (x+1)^E.card := by
    simpa using (Finset.sum_pow_mul_eq_add_pow x 1 E)
  rw [← mul_sum, hp, mul_comm]
  exact Nat.lt_succ_self _

lemma exponent_eq (E K : Finset (Finset α)) (c : Finset α → ℕ) (hc : Function.Injective c)
    {s : ℕ} (hs : 0 < s) {H : Finset (Finset α)} (hH : H ⊆ E) (j : ↥K → Fin s) :
    let q := (E.card + s) * (K.card + 1) + 1
    let p := fun S => q ^ c S
    exponent K p H j = (∑ S ∈ K, (s-1) * p S) ↔
      ∀ S : ↥K, load H S.val + (j S).val = s - 1 := by
  classical
  dsimp only
  let q := (E.card + s) * (K.card + 1) + 1
  have hq : 1 < q := by
    dsimp [q]
    have := Nat.le_mul_of_pos_right (E.card + s) (by omega : 0 < K.card + 1)
    omega
  let a : ↥K → ℕ := fun S => load H S.val + (j S).val
  let d : ↥K → ℕ := fun _ => s - 1
  let e : ↥K → ℕ := fun S => c S.val
  have he : Function.Injective e := fun _ _ h => Subtype.ext (hc h)
  have hA : (∑ S, a S) < q := by
    calc
      (∑ S, a S) ≤ ∑ _S : ↥K, (E.card+s) := by
        apply sum_le_sum
        intro S _
        have h₁ : load H S.val ≤ E.card := (card_filter_le _ _).trans (card_le_card hH)
        have h₂ := (j S).isLt
        dsimp [a]
        omega
      _ < q := by simp [q, mul_add, mul_comm]
  have hD : (∑ S, d S) < q := by
    calc
      (∑ S, d S) ≤ ∑ _S : ↥K, (E.card+s) := by
        apply sum_le_sum
        intro S _
        dsimp [d]
        omega
      _ < q := by simp [q, mul_add, mul_comm]
  rw [← Finset.sum_coe_sort]
  change (∑ S, a S * q ^ e S) = (∑ S, d S * q ^ e S) ↔ ∀ S, a S = d S
  constructor
  · intro h S
    have h' := congrArg (digit q (e S)) h
    rw [digit_sum univ a e hq hA, digit_sum univ d e hq hD] at h'
    simpa [he.eq_iff] using h'
  · intro h
    simp only [h]

lemma log_sum_card {ι : Type*} (A : Finset (Finset ι)) (hn : A.Nonempty) {x : ℕ}
    (hx : 1 < x) (hcard : A.card < x) :
    Nat.log x (∑ H ∈ A, x ^ H.card) = A.sup Finset.card := by
  obtain ⟨H, hH, heq⟩ := Finset.exists_mem_eq_sup A hn Finset.card
  have hlo : x ^ (A.sup Finset.card) ≤ ∑ H ∈ A, x ^ H.card := by
    rw [heq]
    exact Finset.single_le_sum (f := fun T => x ^ T.card) (fun _ _ => Nat.zero_le _) hH
  have hhi : (∑ H ∈ A, x ^ H.card) < x ^ (A.sup Finset.card + 1) := by
    rw [pow_succ]
    calc
      _ ≤ ∑ _H ∈ A, x ^ (A.sup Finset.card) := by
        apply Finset.sum_le_sum
        intro T hT
        exact Nat.pow_le_pow_right (by omega) (Finset.le_sup hT)
      _ < _ := by
        simpa [nsmul_eq_mul, mul_comm] using Nat.mul_lt_mul_of_pos_left hcard
          (pow_pos (by omega : 0 < x) (A.sup Finset.card))
  have hz : (∑ H ∈ A, x ^ H.card) ≠ 0 := ne_of_gt (lt_of_lt_of_le (pow_pos (by omega) _) hlo)
  have := Nat.le_log_of_pow_le hx hlo
  have := Nat.log_lt_of_lt_pow hz hhi
  omega

end OMA

/-- Extract the digit with every local budget filled, then read its leading degree. -/
noncomputable def OMA.answer : ℕ → ℕ → ℕ → ℕ → ℕ := fun n r k s =>
  let E := OMA.family n r
  let K := OMA.family n k
  let x := 2 ^ E.card + 1
  let b := (x+1)^E.card * s^K.card + 1
  let q := (E.card + s) * (K.card + 1) + 1
  let p := fun S => q ^ OMA.code S
  Nat.log x (OMA.digit b (∑ S ∈ K, (s-1) * p S) (OMA.packed E K p s x b))

namespace OMA

open Finset

lemma exact_formula (n r k s : ℕ) (hs : 0 < s) :
    Hypergraph.configurationExtremalNumber n r k s = answer n r k s := by
  classical
  let E := family n r
  let K := family n k
  let x := 2 ^ E.card + 1
  let b := (x+1)^E.card * s^K.card + 1
  let q := (E.card + s) * (K.card + 1) + 1
  let p := fun S : Finset (Fin n) => q ^ code S
  let t := ∑ S ∈ K, (s-1) * p S
  let A := E.powerset.filter (fun H => ¬ H.ContainsSubgraph k s)
  have hleft : Hypergraph.configurationExtremalNumber n r k s = A.sup Finset.card := by
    unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
    congr 1
    ext H
    simp [A, E, family, Finset.ContainsSubgraph]
  rw [hleft]
  unfold answer
  change A.sup Finset.card = Nat.log x (digit b t (packed E K p s x b))
  have hx : 1 < x := by
    have : 0 < (2 : ℕ) ^ E.card := by positivity
    dsimp only [x]
    omega
  have hb : 1 < b := by
    have : 0 < (x+1)^E.card * s^K.card := by positivity
    dsimp only [b]
    omega
  have hmem (H : Finset (Finset (Fin n))) : (¬ H.ContainsSubgraph k s) ↔
      ∀ S : ↥K, load H S.val < s := by
    simp only [Finset.ContainsSubgraph, not_exists, not_and, not_le, Subtype.forall, load]
    simp [K, family, mem_powersetCard]
  have hextract : digit b t (packed E K p s x b) = ∑ H ∈ A, x ^ H.card := by
    rw [packed_expand, digit_sum _ _ _ hb (packed_bound E K s x), sum_product]
    simp only [A, sum_filter]
    apply sum_congr rfl
    intro H hH
    have hfit (j : ↥K → Fin s) : exponent K p H j = t ↔
        ∀ S : ↥K, load H S.val + (j S).val = s - 1 :=
      exponent_eq E K code (code_injective n) hs (mem_powerset.mp hH) j
    by_cases h : ¬ H.ContainsSubgraph k s
    · rw [if_pos h]
      have hl := (hmem H).mp h
      let j₀ : ↥K → Fin s := fun S => ⟨s - 1 - load H S.val, by omega⟩
      have hj : exponent K p H j₀ = t := (hfit j₀).mpr (fun S => by
        have := hl S
        change load H S.val + (s - 1 - load H S.val) = s - 1
        omega)
      rw [Finset.sum_eq_single j₀]
      · simp [hj]
      · intro j _ hne
        apply if_neg
        intro hh
        apply hne
        funext S
        apply Fin.ext
        have := (hfit j).mp hh S
        change (j S).val = s - 1 - load H S.val
        omega
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro j _
      apply if_neg
      intro hj
      apply h
      exact (hmem H).mpr (fun S => by have := (hfit j).mp hj S; omega)
  have hA : A.Nonempty := ⟨∅, by simp [A, Finset.ContainsSubgraph, hs]⟩
  have hAc : A.card < x := by
    have hh : A.card ≤ E.powerset.card :=
      card_filter_le E.powerset (fun H => ¬ H.ContainsSubgraph k s)
    simpa only [x, card_powerset] using Nat.lt_succ_of_le hh
  rw [hextract, log_sum_card A hA hx hAc]

end OMA

theorem OMA.solution : Erdos1157.erdos_1157.answer = OMA.answer → type_of% @Erdos1157.erdos_1157 := by
  intro h
  rw [h]
  intro r k s hr hk hs n
  exact OMA.exact_formula n r k s (by omega)
