import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @Zauberio

/-!
# Polynomial-Size NAND Circuit Simulation of `FinTM2` with Hardwired Prefix
(`ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1.R1.H1`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1.H1`:
for any polynomial-time `solve : ((List Bool × List Bool) × List Bool) → List Bool`, there exist
constants `A, d : ℕ` such that for any hardwired `(a, b, w)` and payload length `n` and output
bit index `i`, there is a NAND circuit `g : List (ℕ × ℕ) × ℕ` with
`g.1.length ≤ A * (3*a.length + 3*b.length + w.length + n + 3)^d` computing
`x ↦ (solve ((a, b), w ++ x))[i]?.getD false` on all length-`n` inputs `x`.
-/

namespace OMA.R4H1CircuitSim

open ComplexityTheory BitstringEncoding Turing Computability Function
open scoped Classical
abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

def evalWires (gates : List Gate) (x : List Bool) : List Bool :=
  gates.foldl (fun (w : List Bool) g =>
    w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

def gatesValid (n : ℕ) (gates : List Gate) : Prop :=
  ∀ i (hi : i < gates.length), gates[i].2.1 < n + i ∧ gates[i].2.2 < n + i

lemma evalWires_nil (x : List Bool) : evalWires [] x = x := rfl

lemma evalWires_append (g₁ g₂ : List Gate) (x : List Bool) :
    evalWires (g₁ ++ g₂) x = evalWires g₂ (evalWires g₁ x) :=
  List.foldl_append

lemma evalWires_snoc (gates : List Gate) (g : Gate) (x : List Bool) :
    evalWires (gates ++ [g]) x =
      evalWires gates x ++
        [g.1 ((evalWires gates x)[g.2.1]?.getD false) ((evalWires gates x)[g.2.2]?.getD false)] := by
  rw [evalWires_append]; rfl

lemma evalWires_length (gates : List Gate) (x : List Bool) :
    (evalWires gates x).length = x.length + gates.length := by
  induction gates generalizing x with
  | nil => simp [evalWires]
  | cons g gs ih =>
    simp only [evalWires, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma evalWires_prefix (gates : List Gate) (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (evalWires gates x)[i]? = x[i]? := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalWires, List.foldl_cons] at ih ⊢
    have hi' : i < (x ++ [g.1 (x[g.2.1]?.getD false) (x[g.2.2]?.getD false)]).length := by
      simp; omega
    rw [ih _ hi', List.getElem?_append_left hi]

/- ### 1. Monotone Circuit `Builder` -/

structure Builder (n : ℕ) where
  gates : List Gate
  valid : gatesValid n gates

def Builder.next {n : ℕ} (b : Builder n) : ℕ := n + b.gates.length

def Builder.empty (n : ℕ) : Builder n :=
  ⟨[], fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

def valAt {n : ℕ} (b : Builder n) (x : List Bool) (w : ℕ) : Bool :=
  (evalWires b.gates x)[w]?.getD false

def Extends {n : ℕ} (b₁ b₂ : Builder n) : Prop :=
  ∃ extra : List Gate, b₂.gates = b₁.gates ++ extra

lemma Extends.refl {n : ℕ} (b : Builder n) : Extends b b := ⟨[], by simp⟩

lemma Extends.trans {n : ℕ} {b₁ b₂ b₃ : Builder n} (h₁ : Extends b₁ b₂) (h₂ : Extends b₂ b₃) :
    Extends b₁ b₃ := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩

lemma Extends.next_le {n : ℕ} {b₁ b₂ : Builder n} (h : Extends b₁ b₂) :
    b₁.next ≤ b₂.next := by
  rcases h with ⟨e, he⟩
  simp only [Builder.next, he, List.length_append]; omega

lemma Extends.valAt_eq {n : ℕ} {b₁ b₂ : Builder n} (h : Extends b₁ b₂)
    {x : List Bool} (hx : x.length = n) {w : ℕ} (hw : w < b₁.next) :
    valAt b₂ x w = valAt b₁ x w := by
  rcases h with ⟨e, he⟩
  unfold valAt
  rw [he, evalWires_append, evalWires_prefix e (evalWires b₁.gates x)]
  rw [evalWires_length, hx]
  exact hw

lemma valAt_input {n : ℕ} (b : Builder n) {x : List Bool} (hx : x.length = n) {i : ℕ} (hi : i < n) :
    valAt b x i = x[i]?.getD false := by
  unfold valAt
  rw [evalWires_prefix b.gates x (by omega)]

def Builder.addGate {n : ℕ} (b : Builder n) (op : Bool → Bool → Bool) (i j : ℕ)
    (hi : i < b.next) (hj : j < b.next) : Builder n × ℕ :=
  let g : Gate := (op, i, j)
  let hval : gatesValid n (b.gates ++ [g]) := by
    intro idx hidx
    rw [List.length_append, List.length_singleton] at hidx
    by_cases hlt : idx < b.gates.length
    · rw [List.getElem_append_left hlt]
      exact b.valid idx hlt
    · have heq : idx = b.gates.length := by omega
      subst heq
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_singleton]
      exact ⟨hi, hj⟩
  (⟨b.gates ++ [g], hval⟩, b.next)

lemma Builder.addGate_extends {n : ℕ} (b : Builder n) (op i j hi hj) :
    Extends b (b.addGate op i j hi hj).1 :=
  ⟨[(op, i, j)], rfl⟩

lemma Builder.addGate_len {n : ℕ} (b : Builder n) (op i j hi hj) :
    (b.addGate op i j hi hj).1.gates.length = b.gates.length + 1 := by
  simp [Builder.addGate]

lemma Builder.addGate_lt {n : ℕ} (b : Builder n) (op i j hi hj) :
    (b.addGate op i j hi hj).2 < (b.addGate op i j hi hj).1.next := by
  simp [Builder.addGate, Builder.next]

lemma Builder.addGate_valAt {n : ℕ} (b : Builder n) (op i j hi hj)
    {x : List Bool} (hx : x.length = n) :
    valAt (b.addGate op i j hi hj).1 x (b.addGate op i j hi hj).2 =
      op (valAt b x i) (valAt b x j) := by
  unfold valAt Builder.addGate Builder.next
  dsimp only
  rw [evalWires_snoc]
  have hlen : (evalWires b.gates x).length = n + b.gates.length := by
    rw [evalWires_length, hx]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

-- Mux: `if sel then t else f` in 3 gates
def Builder.addMux {n : ℕ} (b : Builder n) (sel t f : ℕ)
    (hs : sel < b.next) (ht : t < b.next) (hf : f < b.next) : Builder n × ℕ :=
  let r1 := b.addGate (fun s a => s && a) sel t hs ht
  have he1 : Extends b r1.1 := b.addGate_extends _ _ _ hs ht
  let r2 := r1.1.addGate (fun s a => !s && a) sel f
    (lt_of_lt_of_le hs he1.next_le) (lt_of_lt_of_le hf he1.next_le)
  have he2 : Extends r1.1 r2.1 := r1.1.addGate_extends _ _ _ _ _
  r2.1.addGate (fun a c => a || c) r1.2 r2.2
    (lt_of_lt_of_le (b.addGate_lt _ _ _ hs ht) he2.next_le) (r1.1.addGate_lt _ _ _ _ _)

lemma Builder.addMux_extends {n : ℕ} (b : Builder n) (sel t f hs ht hf) :
    Extends b (b.addMux sel t f hs ht hf).1 := by
  unfold Builder.addMux
  exact ((b.addGate_extends _ _ _ hs ht).trans (Builder.addGate_extends _ _ _ _ _ _)).trans
    (Builder.addGate_extends _ _ _ _ _ _)

lemma Builder.addMux_len {n : ℕ} (b : Builder n) (sel t f hs ht hf) :
    (b.addMux sel t f hs ht hf).1.gates.length = b.gates.length + 3 := by
  unfold Builder.addMux
  simp only [Builder.addGate_len]

lemma Builder.addMux_lt {n : ℕ} (b : Builder n) (sel t f hs ht hf) :
    (b.addMux sel t f hs ht hf).2 < (b.addMux sel t f hs ht hf).1.next := by
  unfold Builder.addMux
  exact Builder.addGate_lt _ _ _ _ _ _

lemma Builder.addMux_valAt {n : ℕ} (b : Builder n) (sel t f hs ht hf)
    {x : List Bool} (hx : x.length = n) :
    valAt (b.addMux sel t f hs ht hf).1 x (b.addMux sel t f hs ht hf).2 =
      if valAt b x sel then valAt b x t else valAt b x f := by
  unfold Builder.addMux
  dsimp only
  set r1 := b.addGate (fun s a => s && a) sel t hs ht
  have he1 : Extends b r1.1 := b.addGate_extends _ _ _ hs ht
  set r2 := r1.1.addGate (fun s a => !s && a) sel f
    (lt_of_lt_of_le hs he1.next_le) (lt_of_lt_of_le hf he1.next_le)
  have he2 : Extends r1.1 r2.1 := r1.1.addGate_extends _ _ _ _ _
  rw [Builder.addGate_valAt _ _ _ _ _ _ hx]
  rw [he2.valAt_eq hx (b.addGate_lt _ _ _ hs ht)]
  rw [Builder.addGate_valAt _ _ _ _ _ _ hx, Builder.addGate_valAt _ _ _ _ _ _ hx]
  rw [he1.valAt_eq hx hs, he1.valAt_eq hx hf]
  cases valAt b x sel <;> simp

-- OR of a list of valid wires starting from `cFalse`
def addOrList {n : ℕ} (b : Builder n) (cFalse : ℕ) (hcF : cFalse < b.next) :
    (ws : List ℕ) → (∀ w ∈ ws, w < b.next) →
    { r : Builder n × ℕ // Extends b r.1 ∧ r.2 < r.1.next ∧
      r.1.gates.length ≤ b.gates.length + ws.length ∧
      ∀ x : List Bool, x.length = n →
        valAt r.1 x r.2 = (valAt b x cFalse || ws.any (fun w => valAt b x w)) }
  | [], _ =>
    ⟨(b, cFalse), Extends.refl b, hcF, le_rfl, fun _ _ => by simp⟩
  | w :: ws, hws =>
    let rec1 := addOrList b cFalse hcF ws (fun u hu => hws u (List.mem_cons_of_mem w hu))
    let b1 := rec1.1.1
    let acc := rec1.1.2
    let he1 := rec1.2.1
    let hacc := rec1.2.2.1
    let hlen1 := rec1.2.2.2.1
    let hval1 := rec1.2.2.2.2
    let hw1 : w < b1.next := lt_of_lt_of_le (hws w List.mem_cons_self) he1.next_le
    let r2 := b1.addGate (fun a c => a || c) w acc hw1 hacc
    ⟨r2,
      he1.trans (b1.addGate_extends _ _ _ hw1 hacc),
      b1.addGate_lt _ _ _ hw1 hacc,
      by rw [b1.addGate_len]; simp only [List.length_cons]; dsimp only [b1] at *; omega,
      fun x hx => by
        rw [b1.addGate_valAt _ _ _ hw1 hacc hx, he1.valAt_eq hx (hws w List.mem_cons_self),
            hval1 x hx, List.any_cons]
        cases valAt b x cFalse <;> cases valAt b x w <;> simp⟩

-- Pairwise AND-OR: OR over pairs `(u, v)` in `ps` of `(valAt u && valAt v)`
def addOrAndList {n : ℕ} (b : Builder n) (cFalse : ℕ) (hcF : cFalse < b.next) :
    (ps : List (ℕ × ℕ)) → (∀ p ∈ ps, p.1 < b.next ∧ p.2 < b.next) →
    { r : Builder n × ℕ // Extends b r.1 ∧ r.2 < r.1.next ∧
      r.1.gates.length ≤ b.gates.length + 2 * ps.length ∧
      ∀ x : List Bool, x.length = n →
        valAt r.1 x r.2 = (valAt b x cFalse || ps.any (fun p => valAt b x p.1 && valAt b x p.2)) }
  | [], _ =>
    ⟨(b, cFalse), Extends.refl b, hcF, le_rfl, fun _ _ => by simp⟩
  | (u, v) :: ps, hps =>
    let rec1 := addOrAndList b cFalse hcF ps (fun p hp => hps p (List.mem_cons_of_mem _ hp))
    let b1 := rec1.1.1
    let acc := rec1.1.2
    let he1 := rec1.2.1
    let hacc := rec1.2.2.1
    let hlen1 := rec1.2.2.2.1
    let hval1 := rec1.2.2.2.2
    let huv := hps (u, v) List.mem_cons_self
    let hu1 : u < b1.next := lt_of_lt_of_le huv.1 he1.next_le
    let hv1 : v < b1.next := lt_of_lt_of_le huv.2 he1.next_le
    let rAnd := b1.addGate (fun a c => a && c) u v hu1 hv1
    let he2 := b1.addGate_extends _ _ _ hu1 hv1
    let hacc2 : acc < rAnd.1.next := lt_of_lt_of_le hacc he2.next_le
    let hAndLt : rAnd.2 < rAnd.1.next := b1.addGate_lt _ _ _ hu1 hv1
    let rOr := rAnd.1.addGate (fun a c => a || c) rAnd.2 acc hAndLt hacc2
    ⟨rOr,
      (he1.trans he2).trans (rAnd.1.addGate_extends _ _ _ hAndLt hacc2),
      rAnd.1.addGate_lt _ _ _ hAndLt hacc2,
      by rw [rAnd.1.addGate_len, b1.addGate_len]; simp only [List.length_cons]; dsimp only [b1] at *; omega,
      fun x hx => by
        rw [rAnd.1.addGate_valAt _ _ _ hAndLt hacc2 hx,
            he2.valAt_eq hx hacc,
            b1.addGate_valAt _ _ _ hu1 hv1 hx,
            he1.valAt_eq hx huv.1, he1.valAt_eq hx huv.2,
            hval1 x hx, List.any_cons]
        cases valAt b x cFalse <;> cases valAt b x u <;> cases valAt b x v <;> simp⟩

-- Helper for `List.any` congruence
private lemma list_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

-- Fold a builder over a list of keys `keys` satisfying predicate `P`
noncomputable def buildTable {n : ℕ} {α : Type} (b : Builder n)
    (dflt : ℕ) (hdflt : dflt < b.next)
    (P : α → Prop) (cost : ℕ) (sem : α → List Bool → Bool)
    (mkOne : ∀ (a : α), P a → ∀ (bcur : Builder n), Extends b bcur →
      { r : Builder n × ℕ // Extends bcur r.1 ∧ r.2 < r.1.next ∧
        r.1.gates.length ≤ bcur.gates.length + cost ∧
        ∀ x : List Bool, x.length = n → valAt r.1 x r.2 = sem a x }) :
    (keys : List α) → (∀ a ∈ keys, P a) →
    { r : Builder n × (α → ℕ) // Extends b r.1 ∧
      (∀ a ∈ keys, r.2 a < r.1.next) ∧
      r.1.gates.length ≤ b.gates.length + keys.length * cost ∧
      ∀ a ∈ keys, ∀ x : List Bool, x.length = n → valAt r.1 x (r.2 a) = sem a x }
  | [], _ =>
    ⟨(b, fun _ => dflt), Extends.refl b, fun _ h => (List.not_mem_nil h).elim,
      by simp, fun _ h => (List.not_mem_nil h).elim⟩
  | a :: rest, hkeys =>
    let rec1 := buildTable b dflt hdflt P cost sem mkOne rest (fun a' ha' => hkeys a' (List.mem_cons_of_mem a ha'))
    let b1 := rec1.1.1
    let tbl1 := rec1.1.2
    let he1 := rec1.2.1
    let hlt1 := rec1.2.2.1
    let hlen1 := rec1.2.2.2.1
    let hsem1 := rec1.2.2.2.2
    let one := mkOne a (hkeys a List.mem_cons_self) b1 he1
    let b2 := one.1.1
    let w := one.1.2
    let he2 := one.2.1
    let hw := one.2.2.1
    let hlen2 := one.2.2.2.1
    let hsem2 := one.2.2.2.2
    ⟨(b2, fun a' => if a' = a then w else tbl1 a'),
      he1.trans he2,
      fun a' ha' => by
        by_cases heq : a' = a
        · simp only [heq, ↓reduceIte]; exact hw
        · simp only [heq, ↓reduceIte]
          have hmem : a' ∈ rest := (List.mem_cons.mp ha').resolve_left heq
          exact lt_of_lt_of_le (hlt1 a' hmem) he2.next_le,
      by
        have h1 : b1.gates.length ≤ b.gates.length + rest.length * cost := hlen1
        have h2 : b2.gates.length ≤ b1.gates.length + cost := hlen2
        simp only [List.length_cons, Nat.add_mul, one_mul]
        omega,
      fun a' ha' x hx => by
        by_cases heq : a' = a
        · subst heq; simp only [↓reduceIte]; exact hsem2 x hx
        · simp only [heq, ↓reduceIte]
          have hmem : a' ∈ rest := (List.mem_cons.mp ha').resolve_left heq
          rw [he2.valAt_eq hx (hlt1 a' hmem)]
          exact hsem1 a' hmem x hx⟩

/- ### 2. Reachable stack alphabets & bounded-height `FinTM2` simulation -/

section Sim

variable (tm : FinTM2)

noncomputable def stmtPushed (k : tm.K) : TM2.Stmt tm.Γ tm.Λ tm.σ → Finset (tm.Γ k)
  | .push k' fn q =>
      (if h : k' = k then
        @Finset.image tm.σ (tm.Γ k) (Classical.decEq _) (fun v => h ▸ fn v) (@Finset.univ tm.σ tm.σFin)
      else ∅) ∪ stmtPushed k q
  | .peek _ _ q => stmtPushed k q
  | .pop _ _ q => stmtPushed k q
  | .load _ q => stmtPushed k q
  | .branch _ q₁ q₂ => stmtPushed k q₁ ∪ stmtPushed k q₂
  | .goto _ => ∅
  | .halt => ∅

noncomputable def symFinset (k : tm.K) : Finset (tm.Γ k) :=
  (if h : k = tm.k₀ then
    @Finset.image (tm.Γ tm.k₀) (tm.Γ k) (Classical.decEq _) (fun a => h ▸ a) (@Finset.univ (tm.Γ tm.k₀) tm.Γk₀Fin)
  else ∅) ∪
  (@Finset.biUnion tm.Λ (tm.Γ k) (Classical.decEq _) (@Finset.univ tm.Λ tm.ΛFin)
    fun l => stmtPushed tm k (tm.m l))

noncomputable def optSyms (k : tm.K) : Finset (Option (tm.Γ k)) :=
  insert none ((symFinset tm k).image some)

def stmtMaxPush : TM2.Stmt tm.Γ tm.Λ tm.σ → ℕ
  | .push _ _ q => stmtMaxPush q + 1
  | .peek _ _ q => stmtMaxPush q
  | .pop _ _ q => stmtMaxPush q
  | .load _ q => stmtMaxPush q
  | .branch _ q₁ q₂ => max (stmtMaxPush q₁) (stmtMaxPush q₂)
  | .goto _ => 0
  | .halt => 0

noncomputable def maxPush : ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup fun l => stmtMaxPush tm (tm.m l)

def StackClosed (stk : ∀ k : tm.K, List (tm.Γ k)) : Prop :=
  ∀ k : tm.K, ∀ a ∈ stk k, a ∈ symFinset tm k

lemma stackClosed_head? {stk : ∀ k : tm.K, List (tm.Γ k)} (h : StackClosed tm stk) (k : tm.K) :
    (stk k).head? ∈ optSyms tm k := by
  cases hsk : stk k with
  | nil => simp [optSyms]
  | cons a t =>
    simp only [List.head?_cons, optSyms, Finset.mem_insert, Finset.mem_image]
    right; refine ⟨a, h k a (by rw [hsk]; exact List.mem_cons_self), rfl⟩

lemma stackClosed_initList (inp : List (tm.Γ tm.k₀)) :
    StackClosed tm (initList tm inp).stk := by
  intro k a ha
  unfold initList at ha
  dsimp only at ha
  split_ifs at ha with hk
  · subst hk
    simp only [symFinset, ↓reduceDIte, Finset.mem_union, Finset.mem_image]
    left
    exact ⟨a, @Finset.mem_univ _ tm.Γk₀Fin a, rfl⟩
  · cases ha

lemma stepAux_stackClosed (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (hq : ∀ k, stmtPushed tm k q ⊆ symFinset tm k)
    (v : tm.σ) (stk : ∀ k, List (tm.Γ k)) (hstk : StackClosed tm stk) :
    StackClosed tm (TM2.stepAux q v stk).stk := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  induction q generalizing v stk with
  | push k fn q ih =>
    apply ih (fun k' => Finset.subset_union_right.trans (hq k')) v
    intro k' a ha
    by_cases hk : k' = k
    · subst hk
      rw [Function.update_self] at ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · apply hq k'
        simp only [stmtPushed, ↓reduceDIte, Finset.mem_union, Finset.mem_image]
        left; exact ⟨v, @Finset.mem_univ _ tm.σFin v, rfl⟩
      · exact hstk k' a ha'
    · rw [Function.update_of_ne hk] at ha
      exact hstk k' a ha
  | peek k fn q ih => exact ih hq (fn v (stk k).head?) stk hstk
  | pop k fn q ih =>
    apply ih hq (fn v (stk k).head?)
    intro k' a ha
    by_cases hk : k' = k
    · subst hk
      rw [Function.update_self] at ha
      exact hstk k' a (List.mem_of_mem_tail ha)
    · rw [Function.update_of_ne hk] at ha
      exact hstk k' a ha
  | load fn q ih => exact ih hq (fn v) stk hstk
  | branch fn q₁ q₂ ih₁ ih₂ =>
    dsimp only [TM2.stepAux]
    cases fn v
    · exact ih₂ (fun k => Finset.subset_union_right.trans (hq k)) v stk hstk
    · exact ih₁ (fun k => Finset.subset_union_left.trans (hq k)) v stk hstk
  | goto _ => exact hstk
  | halt => exact hstk

lemma stepAux_len_le (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (stk : ∀ k, List (tm.Γ k)) (k : tm.K) :
    ((TM2.stepAux q v stk).stk k).length ≤ (stk k).length + stmtMaxPush tm q := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  induction q generalizing v stk with
  | push k' fn q ih =>
    have h := ih v (Function.update stk k' (fn v :: stk k'))
    dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' fn q ih => exact ih (fn v (stk k').head?) stk
  | pop k' fn q ih =>
    have h := ih (fn v (stk k').head?) (Function.update stk k' (stk k').tail)
    dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simp only [Function.update_of_ne hk] at h; exact h
  | load fn q ih => exact ih (fn v) stk
  | branch fn q₁ q₂ ih₁ ih₂ =>
    dsimp only [TM2.stepAux, stmtMaxPush]
    cases fn v
    · exact (ih₂ v stk).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v stk).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ => simp [TM2.stepAux, stmtMaxPush]
  | halt => simp [TM2.stepAux, stmtMaxPush]

-- Freezing single-step transition: halted configs stay frozen
def frozenStep (c : tm.Cfg) : tm.Cfg :=
  match c.l with
  | none => c
  | some l => TM2.stepAux (tm.m l) c.var c.stk

lemma frozenStep_stackClosed (c : tm.Cfg) (hc : StackClosed tm c.stk) :
    StackClosed tm (frozenStep tm c).stk := by
  cases hl : c.l with
  | none => simp [frozenStep, hl, hc]
  | some l =>
    simp only [frozenStep, hl]
    refine stepAux_stackClosed tm (tm.m l) ?_ c.var c.stk hc
    intro k a ha
    simp only [symFinset, Finset.mem_union, Finset.mem_biUnion]
    right; exact ⟨l, @Finset.mem_univ _ tm.ΛFin l, ha⟩

lemma frozenStep_len_le (c : tm.Cfg) (k : tm.K) :
    ((frozenStep tm c).stk k).length ≤ (c.stk k).length + maxPush tm := by
  cases hl : c.l with
  | none => simp [frozenStep, hl]
  | some l =>
    simp only [frozenStep, hl]
    have h1 := stepAux_len_le tm (tm.m l) c.var c.stk k
    have h2 : stmtMaxPush tm (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f := fun l' : tm.Λ => stmtMaxPush tm (tm.m l')) (@Finset.mem_univ _ tm.ΛFin l)
    omega

lemma frozenStep_iter_stackClosed (t : ℕ) (c : tm.Cfg) (hc : StackClosed tm c.stk) :
    StackClosed tm ((frozenStep tm)^[t] c).stk := by
  induction t generalizing c with
  | zero => exact hc
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (frozenStep_stackClosed tm c hc)

lemma frozenStep_iter_len_le (t : ℕ) (c : tm.Cfg) (k : tm.K) :
    (((frozenStep tm)^[t] c).stk k).length ≤ (c.stk k).length + maxPush tm * t := by
  induction t generalizing c with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (frozenStep tm c)
    have h2 := frozenStep_len_le tm c k
    have hm : maxPush tm * (t + 1) = maxPush tm + maxPush tm * t := by ring
    omega

lemma frozenStep_halted (t : ℕ) (c : tm.Cfg) (hl : c.l = none) :
    (frozenStep tm)^[t] c = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have h1 : frozenStep tm c = c := by unfold frozenStep; rw [hl]
    rw [h1, ih]

lemma frozenStep_matches_evals (steps T : ℕ) (hle : steps ≤ T) (c c_end : tm.Cfg)
    (hend : c_end.l = none)
    (heval : (flip bind tm.step)^[steps] (some c) = some c_end) :
    (frozenStep tm)^[T] c = c_end := by
  induction steps generalizing T c with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at heval
    injection heval with heq
    subst heq
    exact frozenStep_halted tm T c hend
  | succ s ih =>
    rw [Function.iterate_succ_apply] at heval
    cases hl : c.l with
    | none =>
      have hnone : flip bind tm.step (some c) = none := by
        cases c with | mk l v stk => simp only at hl; subst hl; rfl
      rw [hnone] at heval
      have hnit : ∀ k, (flip bind tm.step)^[k] none = none := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnit] at heval; cases heval
    | some l =>
      have hstep : flip bind tm.step (some c) = some (frozenStep tm c) := by
        cases c with | mk l' v stk => simp only at hl; subst hl; rfl
      rw [hstep] at heval
      cases T with
      | zero => omega
      | succ T' =>
        rw [Function.iterate_succ_apply]
        exact ih T' (by omega) (frozenStep tm c) heval

/- ### 3. One-hot Wire Representation `CfgWires` and Circuit Compilation -/

structure CfgWires (C : ℕ) where
  lbl : Option tm.Λ → ℕ
  var : tm.σ → ℕ
  stk : ∀ k : tm.K, Fin C → Option (tm.Γ k) → ℕ

def CfgWires.valid {n C : ℕ} (b : Builder n) (cw : CfgWires tm C) : Prop :=
  (∀ l : Option tm.Λ, cw.lbl l < b.next) ∧
  (∀ v : tm.σ, cw.var v < b.next) ∧
  (∀ (k : tm.K) (j : Fin C) (o : Option (tm.Γ k)), o ∈ optSyms tm k → cw.stk k j o < b.next)

lemma CfgWires.valid_mono {n C : ℕ} {b₁ b₂ : Builder n} (he : Extends b₁ b₂)
    {cw : CfgWires tm C} (hv : cw.valid tm b₁) : cw.valid tm b₂ :=
  ⟨fun l => lt_of_lt_of_le (hv.1 l) he.next_le,
   fun v => lt_of_lt_of_le (hv.2.1 v) he.next_le,
   fun k j o ho => lt_of_lt_of_le (hv.2.2 k j o ho) he.next_le⟩

def Represents {n C : ℕ} (b : Builder n) (x : List Bool) (cw : CfgWires tm C) (c : tm.Cfg) : Prop :=
  (∀ l : Option tm.Λ, valAt b x (cw.lbl l) = decide (c.l = l)) ∧
  (∀ v : tm.σ, valAt b x (cw.var v) = decide (c.var = v)) ∧
  (∀ (k : tm.K) (j : Fin C) (o : Option (tm.Γ k)), o ∈ optSyms tm k →
    valAt b x (cw.stk k j o) = decide ((c.stk k)[j.val]? = o))

lemma Represents.mono {n C : ℕ} {b₁ b₂ : Builder n} (he : Extends b₁ b₂)
    {x : List Bool} (hx : x.length = n)
    {cw : CfgWires tm C} (hv : cw.valid tm b₁) {c : tm.Cfg}
    (hr : Represents tm b₁ x cw c) : Represents tm b₂ x cw c :=
  ⟨fun l => by rw [he.valAt_eq hx (hv.1 l)]; exact hr.1 l,
   fun v => by rw [he.valAt_eq hx (hv.2.1 v)]; exact hr.2.1 v,
   fun k j o ho => by rw [he.valAt_eq hx (hv.2.2 k j o ho)]; exact hr.2.2 k j o ho⟩

noncomputable def cardL : ℕ := @Fintype.card tm.Λ tm.ΛFin
noncomputable def cardS : ℕ := @Fintype.card tm.σ tm.σFin
noncomputable def sumOptCard : ℕ :=
  (@Finset.univ tm.K tm.kFin).sum fun k => (optSyms tm k).card

noncomputable def muxCfgCost (C : ℕ) : ℕ :=
  (cardL tm + 1) * 3 + cardS tm * 3 + (C * sumOptCard tm) * 3

noncomputable def muxCfg {n C : ℕ} (b : Builder n) (cFalse : ℕ) (hcF : cFalse < b.next)
    (sel : ℕ) (hsel : sel < b.next)
    (cw1 cw2 : CfgWires tm C) (hv1 : cw1.valid tm b) (hv2 : cw2.valid tm b) :
    { r : Builder n × CfgWires tm C // Extends b r.1 ∧ r.2.valid tm r.1 ∧
      r.1.gates.length ≤ b.gates.length + muxCfgCost tm C ∧
      ∀ (x : List Bool) (c1 c2 : tm.Cfg), x.length = n →
        Represents tm b x cw1 c1 → Represents tm b x cw2 c2 →
        Represents tm r.1 x r.2 (if valAt b x sel then c1 else c2) } := by
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype tm.σ := tm.σFin
  letI : DecidableEq tm.K := tm.kDecidableEq
  -- 1. Mux labels
  let lblKeys : List (Option tm.Λ) := (Finset.univ : Finset (Option tm.Λ)).toList
  have hlblLen : lblKeys.length = cardL tm + 1 := by
    simp [lblKeys, cardL]
  let rLbl := buildTable b cFalse hcF (fun _ => True) 3
    (fun l x => if valAt b x sel then valAt b x (cw1.lbl l) else valAt b x (cw2.lbl l))
    (fun l _ bcur he =>
      let hs' := lt_of_lt_of_le hsel he.next_le
      let h1' := lt_of_lt_of_le (hv1.1 l) he.next_le
      let h2' := lt_of_lt_of_le (hv2.1 l) he.next_le
      let rm := bcur.addMux sel (cw1.lbl l) (cw2.lbl l) hs' h1' h2'
      ⟨rm, bcur.addMux_extends _ _ _ hs' h1' h2', bcur.addMux_lt _ _ _ hs' h1' h2',
        by rw [bcur.addMux_len],
        fun x hx => by
          rw [bcur.addMux_valAt _ _ _ hs' h1' h2' hx, he.valAt_eq hx hsel,
              he.valAt_eq hx (hv1.1 l), he.valAt_eq hx (hv2.1 l)]⟩)
    lblKeys (fun _ _ => trivial)
  -- 2. Mux state variables
  let b1 := rLbl.1.1
  let he1 := rLbl.2.1
  let varKeys : List tm.σ := (Finset.univ : Finset tm.σ).toList
  have hvarLen : varKeys.length = cardS tm := by simp [varKeys, cardS]
  let rVar := buildTable b1 cFalse (lt_of_lt_of_le hcF he1.next_le) (fun _ => True) 3
    (fun v x => if valAt b x sel then valAt b x (cw1.var v) else valAt b x (cw2.var v))
    (fun v _ bcur he =>
      let het := he1.trans he
      let hs' := lt_of_lt_of_le hsel het.next_le
      let h1' := lt_of_lt_of_le (hv1.2.1 v) het.next_le
      let h2' := lt_of_lt_of_le (hv2.2.1 v) het.next_le
      let rm := bcur.addMux sel (cw1.var v) (cw2.var v) hs' h1' h2'
      ⟨rm, bcur.addMux_extends _ _ _ hs' h1' h2', bcur.addMux_lt _ _ _ hs' h1' h2',
        by rw [bcur.addMux_len],
        fun x hx => by
          rw [bcur.addMux_valAt _ _ _ hs' h1' h2' hx, het.valAt_eq hx hsel,
              het.valAt_eq hx (hv1.2.1 v), het.valAt_eq hx (hv2.2.1 v)]⟩)
    varKeys (fun _ _ => trivial)
  -- 3. Mux stack slots
  let b2 := rVar.1.1
  let he2 := rVar.2.1
  let he12 := he1.trans he2
  let stkFinset : Finset (Σ k : tm.K, Fin C × Option (tm.Γ k)) :=
    Finset.univ.biUnion fun k =>
      (Finset.univ ×ˢ optSyms tm k).image fun p => ⟨k, p⟩
  let stkKeys : List (Σ k : tm.K, Fin C × Option (tm.Γ k)) := stkFinset.toList
  have hstkMem : ∀ (k : tm.K) (j : Fin C) (o : Option (tm.Γ k)),
      o ∈ optSyms tm k → (⟨k, (j, o)⟩ : Σ k : tm.K, Fin C × Option (tm.Γ k)) ∈ stkKeys := by
    intro k j o ho
    rw [Finset.mem_toList]
    simp only [stkFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
    exact ⟨k, (j, o), ho, rfl⟩
  have hstkP : ∀ key ∈ stkKeys, key.2.2 ∈ optSyms tm key.1 := by
    intro key hkey
    rw [Finset.mem_toList] at hkey
    simp only [stkFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product] at hkey
    rcases hkey with ⟨k, ⟨j, o⟩, ho, rfl⟩
    exact ho
  have hstkLen : stkKeys.length ≤ C * sumOptCard tm := by
    rw [Finset.length_toList]
    calc stkFinset.card
        ≤ ∑ k : tm.K, ((Finset.univ ×ˢ optSyms tm k).image fun p : Fin C × Option (tm.Γ k) => (⟨k, p⟩ : Σ k : tm.K, Fin C × Option (tm.Γ k))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k : tm.K, (Finset.univ ×ˢ optSyms tm k).card :=
          Finset.sum_le_sum fun k _ => Finset.card_image_le
      _ = ∑ k : tm.K, C * (optSyms tm k).card := by
          apply Finset.sum_congr rfl; intro k _; simp [Finset.card_product]
      _ = C * sumOptCard tm := by
          rw [← Finset.mul_sum]; rfl
  let rStk := buildTable b2 cFalse (lt_of_lt_of_le hcF he12.next_le)
    (fun key : Σ k : tm.K, Fin C × Option (tm.Γ k) => key.2.2 ∈ optSyms tm key.1) 3
    (fun key x =>
      if valAt b x sel then valAt b x (cw1.stk key.1 key.2.1 key.2.2)
      else valAt b x (cw2.stk key.1 key.2.1 key.2.2))
    (fun key hmem bcur he =>
      let het := he12.trans he
      let hs' := lt_of_lt_of_le hsel het.next_le
      let h1' := lt_of_lt_of_le (hv1.2.2 key.1 key.2.1 key.2.2 hmem) het.next_le
      let h2' := lt_of_lt_of_le (hv2.2.2 key.1 key.2.1 key.2.2 hmem) het.next_le
      let rm := bcur.addMux sel (cw1.stk key.1 key.2.1 key.2.2) (cw2.stk key.1 key.2.1 key.2.2) hs' h1' h2'
      ⟨rm, bcur.addMux_extends _ _ _ hs' h1' h2', bcur.addMux_lt _ _ _ hs' h1' h2',
        by rw [bcur.addMux_len],
        fun x hx => by
          rw [bcur.addMux_valAt _ _ _ hs' h1' h2' hx, het.valAt_eq hx hsel,
              het.valAt_eq hx (hv1.2.2 _ _ _ hmem), het.valAt_eq hx (hv2.2.2 _ _ _ hmem)]⟩)
    stkKeys hstkP
  let b3 := rStk.1.1
  let he3 := rStk.2.1
  let he23 := he2.trans he3
  let cwOut : CfgWires tm C :=
    { lbl := rLbl.1.2
      var := rVar.1.2
      stk := fun k j o => rStk.1.2 ⟨k, (j, o)⟩ }
  refine ⟨(b3, cwOut), he12.trans he3, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro l
      exact lt_of_lt_of_le (rLbl.2.2.1 l (by simp [lblKeys])) he23.next_le
    · intro v
      exact lt_of_lt_of_le (rVar.2.2.1 v (by simp [varKeys])) he3.next_le
    · intro k j o ho
      exact rStk.2.2.1 ⟨k, (j, o)⟩ (hstkMem k j o ho)
  · have h1 : b1.gates.length ≤ b.gates.length + (cardL tm + 1) * 3 :=
      rLbl.2.2.2.1.trans (by rw [hlblLen])
    have h2 : b2.gates.length ≤ b1.gates.length + cardS tm * 3 :=
      rVar.2.2.2.1.trans (by rw [hvarLen])
    have h3 : b3.gates.length ≤ b2.gates.length + (C * sumOptCard tm) * 3 :=
      rStk.2.2.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 3 hstkLen) _)
    change b3.gates.length ≤ b.gates.length + muxCfgCost tm C
    unfold muxCfgCost
    omega
  · intro x c1 c2 hx hr1 hr2
    refine ⟨?_, ?_, ?_⟩
    · intro l
      rw [he23.valAt_eq hx (rLbl.2.2.1 l (by simp [lblKeys])),
          rLbl.2.2.2.2 l (by simp [lblKeys]) x hx, hr1.1 l, hr2.1 l]
      cases valAt b x sel <;> rfl
    · intro v
      rw [he3.valAt_eq hx (rVar.2.2.1 v (by simp [varKeys])),
          rVar.2.2.2.2 v (by simp [varKeys]) x hx, hr1.2.1 v, hr2.2.1 v]
      cases valAt b x sel <;> rfl
    · intro k j o ho
      rw [rStk.2.2.2.2 ⟨k, (j, o)⟩ (hstkMem k j o ho) x hx, hr1.2.2 k j o ho, hr2.2.2 k j o ho]
      cases valAt b x sel <;> rfl

-- Compile any `TM2.Stmt` recursively
noncomputable def stmtCost (C : ℕ) : TM2.Stmt tm.Γ tm.Λ tm.σ → ℕ
  | .push k _ q => (symFinset tm k).card * cardS tm + stmtCost C q
  | .peek k _ q => cardS tm * (2 * (cardS tm * (optSyms tm k).card)) + stmtCost C q
  | .pop k _ q => cardS tm * (2 * (cardS tm * (optSyms tm k).card)) + stmtCost C q
  | .load _ q => cardS tm * cardS tm + stmtCost C q
  | .branch _ q₁ q₂ => cardS tm + stmtCost C q₁ + stmtCost C q₂ + muxCfgCost tm C
  | .goto _ => cardL tm * cardS tm
  | .halt => 0

lemma stmtCost_linear (q : TM2.Stmt tm.Γ tm.Λ tm.σ) :
    ∃ A B : ℕ, ∀ C : ℕ, stmtCost tm C q ≤ A + B * C := by
  induction q with
  | push k fn q ih =>
    rcases ih with ⟨A, B, h⟩
    exact ⟨(symFinset tm k).card * cardS tm + A, B, fun C => by
      simp only [stmtCost]; have := h C; omega⟩
  | peek k fn q ih =>
    rcases ih with ⟨A, B, h⟩
    exact ⟨cardS tm * (2 * (cardS tm * (optSyms tm k).card)) + A, B, fun C => by
      simp only [stmtCost]; have := h C; omega⟩
  | pop k fn q ih =>
    rcases ih with ⟨A, B, h⟩
    exact ⟨cardS tm * (2 * (cardS tm * (optSyms tm k).card)) + A, B, fun C => by
      simp only [stmtCost]; have := h C; omega⟩
  | load fn q ih =>
    rcases ih with ⟨A, B, h⟩
    exact ⟨cardS tm * cardS tm + A, B, fun C => by
      simp only [stmtCost]; have := h C; omega⟩
  | branch fn q₁ q₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨A₁, B₁, h₁⟩
    rcases ih₂ with ⟨A₂, B₂, h₂⟩
    refine ⟨cardS tm + A₁ + A₂ + (cardL tm + 1) * 3 + cardS tm * 3,
      B₁ + B₂ + 3 * sumOptCard tm, fun C => ?_⟩
    simp only [stmtCost, muxCfgCost]
    have e1 := h₁ C; have e2 := h₂ C
    have hm : (B₁ + B₂ + 3 * sumOptCard tm) * C = B₁ * C + B₂ * C + (C * sumOptCard tm) * 3 := by ring
    omega
  | goto _ => exact ⟨cardL tm * cardS tm, 0, fun _ => by simp [stmtCost]⟩
  | halt => exact ⟨0, 0, fun _ => by simp [stmtCost]⟩

-- Helper to build the `peek`/`pop` variable-update table
noncomputable def buildPeekVar {n C : ℕ} (hC : 0 < C) (b : Builder n)
    (cFalse : ℕ) (hcF : cFalse < b.next) (hcF_val : ∀ x : List Bool, x.length = n → valAt b x cFalse = false)
    (cw : CfgWires tm C) (hv : cw.valid tm b)
    (k : tm.K) (fn : tm.σ → Option (tm.Γ k) → tm.σ) :
    { r : Builder n × (tm.σ → ℕ) // Extends b r.1 ∧
      (∀ v : tm.σ, r.2 v < r.1.next) ∧
      r.1.gates.length ≤ b.gates.length + cardS tm * (2 * (cardS tm * (optSyms tm k).card)) ∧
      ∀ (x : List Bool) (c : tm.Cfg), x.length = n →
        Represents tm b x cw c → StackClosed tm c.stk →
        ∀ v' : tm.σ, valAt r.1 x (r.2 v') = decide (fn c.var (c.stk k).head? = v') } := by
  letI : Fintype tm.σ := tm.σFin
  let varKeys : List tm.σ := (Finset.univ : Finset tm.σ).toList
  have hvarLen : varKeys.length = cardS tm := by simp [varKeys, cardS]
  let pairFinset (v' : tm.σ) : Finset (tm.σ × Option (tm.Γ k)) :=
    (Finset.univ ×ˢ optSyms tm k).filter fun p => fn p.1 p.2 = v'
  have hpairLen : ∀ v' : tm.σ, (pairFinset v').toList.length ≤ cardS tm * (optSyms tm k).card := by
    intro v'
    rw [Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_product, cardS])
  let j0 : Fin C := ⟨0, hC⟩
  let rTbl := buildTable b cFalse hcF (fun _ => True) (2 * (cardS tm * (optSyms tm k).card))
    (fun v' x => (pairFinset v').toList.any fun p => valAt b x (cw.var p.1) && valAt b x (cw.stk k j0 p.2))
    (fun v' _ bcur he =>
      let ps := (pairFinset v').toList.map fun p => (cw.var p.1, cw.stk k j0 p.2)
      have hps : ∀ q ∈ ps, q.1 < bcur.next ∧ q.2 < bcur.next := by
        intro q hq
        rw [List.mem_map] at hq
        rcases hq with ⟨⟨v, o⟩, hp, rfl⟩
        rw [Finset.mem_toList] at hp
        have ho : o ∈ optSyms tm k := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        exact ⟨lt_of_lt_of_le (hv.2.1 v) he.next_le, lt_of_lt_of_le (hv.2.2 k j0 o ho) he.next_le⟩
      let rOA := addOrAndList bcur cFalse (lt_of_lt_of_le hcF he.next_le) ps hps
      ⟨rOA.1, rOA.2.1, rOA.2.2.1,
        by
          have h1 := rOA.2.2.2.1
          have h2 : ps.length ≤ cardS tm * (optSyms tm k).card := by
            rw [List.length_map]; exact hpairLen v'
          omega,
        fun x hx => by
          rw [rOA.2.2.2.2 x hx, he.valAt_eq hx hcF, hcF_val x hx, Bool.false_or]
          simp only [ps, List.any_map]
          apply list_any_congr
          intro p hp
          rw [Finset.mem_toList] at hp
          have ho : p.2 ∈ optSyms tm k := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
          simp only [Function.comp_def]
          rw [he.valAt_eq hx (hv.2.1 p.1), he.valAt_eq hx (hv.2.2 k j0 p.2 ho)]⟩)
    varKeys (fun _ _ => trivial)
  refine ⟨rTbl.1, rTbl.2.1,
    fun v => rTbl.2.2.1 v (by simp [varKeys]),
    rTbl.2.2.2.1.trans (by rw [hvarLen]),
    fun x c hx hr hclosed v' => ?_⟩
  rw [rTbl.2.2.2.2 v' (by simp [varKeys]) x hx]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, o⟩, hp, hval⟩
    rw [Finset.mem_toList] at hp
    have hmem := Finset.mem_filter.mp hp
    have ho : o ∈ optSyms tm k := (Finset.mem_product.mp hmem.1).2
    rw [hr.2.1 v, hr.2.2 k j0 o ho, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hval
    have hhd : (c.stk k).head? = o := by
      have : (c.stk k)[0]? = (c.stk k).head? := by cases c.stk k <;> rfl
      rw [← this]; exact hval.2
    rw [hval.1, hhd, hmem.2]
  · intro heq
    refine ⟨(c.var, (c.stk k).head?), ?_, ?_⟩
    · rw [Finset.mem_toList]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, stackClosed_head? tm hclosed k⟩, heq⟩
    · rw [hr.2.1 c.var, hr.2.2 k j0 (c.stk k).head? (stackClosed_head? tm hclosed k)]
      have hhd : (c.stk k)[0]? = (c.stk k).head? := by cases c.stk k <;> rfl
      rw [hhd]; simp

noncomputable def buildStmt {n C : ℕ} (hC : 0 < C)
    (cFalse cTrue : ℕ)
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (hq : ∀ k, stmtPushed tm k q ⊆ symFinset tm k)
    (b : Builder n) (hcF : cFalse < b.next) (hcT : cTrue < b.next)
    (hcF_val : ∀ x : List Bool, x.length = n → valAt b x cFalse = false)
    (hcT_val : ∀ x : List Bool, x.length = n → valAt b x cTrue = true)
    (cw : CfgWires tm C) (hv : cw.valid tm b) :
    { r : Builder n × CfgWires tm C // Extends b r.1 ∧ r.2.valid tm r.1 ∧
      r.1.gates.length ≤ b.gates.length + stmtCost tm C q ∧
      ∀ (x : List Bool) (c : tm.Cfg), x.length = n →
        Represents tm b x cw c → StackClosed tm c.stk →
        (∀ k, (c.stk k).length + stmtMaxPush tm q ≤ C) →
        Represents tm r.1 x r.2 (TM2.stepAux q c.var c.stk) } := by
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : DecidableEq tm.K := tm.kDecidableEq
  induction q generalizing b cw with
  | push k fn q ih =>
    -- Build one-hot wires `symW : tm.Γ k → ℕ` for `fn c.var` over `symFinset tm k`
    let symKeys : List (tm.Γ k) := (symFinset tm k).toList
    have hsymLen : symKeys.length = (symFinset tm k).card := Finset.length_toList _
    let rSym := buildTable b cFalse hcF (fun _ => True) (cardS tm)
      (fun a x => ((Finset.univ.filter fun v : tm.σ => fn v = a).toList).any fun v => valAt b x (cw.var v))
      (fun a _ bcur he =>
        let ws := ((Finset.univ.filter fun v : tm.σ => fn v = a).toList).map cw.var
        have hws : ∀ w ∈ ws, w < bcur.next := by
          intro w hw
          rw [List.mem_map] at hw
          rcases hw with ⟨v, _, rfl⟩
          exact lt_of_lt_of_le (hv.2.1 v) he.next_le
        let rO := addOrList bcur cFalse (lt_of_lt_of_le hcF he.next_le) ws hws
        ⟨rO.1, rO.2.1, rO.2.2.1,
          by
            have h1 := rO.2.2.2.1
            have h2 : ws.length ≤ cardS tm := by
              rw [List.length_map, Finset.length_toList]
              exact (Finset.card_filter_le _ _).trans (by simp [cardS])
            omega,
          fun x hx => by
            rw [rO.2.2.2.2 x hx, he.valAt_eq hx hcF, hcF_val x hx, Bool.false_or]
            simp only [ws, List.any_map]
            apply list_any_congr
            intro v _
            simp only [Function.comp_def]
            exact he.valAt_eq hx (hv.2.1 v)⟩)
      symKeys (fun _ _ => trivial)
    let b1 := rSym.1.1
    let symW := rSym.1.2
    let he1 := rSym.2.1
    let hcF1 : cFalse < b1.next := lt_of_lt_of_le hcF he1.next_le
    let hcT1 : cTrue < b1.next := lt_of_lt_of_le hcT he1.next_le
    let cw1 : CfgWires tm C :=
      { lbl := cw.lbl
        var := cw.var
        stk := fun k' j o =>
          if hk : k' = k then
            if hj : j.val = 0 then
              match hk ▸ o with
              | none => cFalse
              | some a => symW a
            else
              cw.stk k ⟨j.val - 1, by omega⟩ (hk ▸ o)
          else cw.stk k' j o }
    have hv1 : cw1.valid tm b1 := by
      refine ⟨fun l => lt_of_lt_of_le (hv.1 l) he1.next_le,
              fun v => lt_of_lt_of_le (hv.2.1 v) he1.next_le, ?_⟩
      intro k' j o ho
      dsimp only [cw1]
      split_ifs with hk hj
      · subst hk
        cases o with
        | none => exact hcF1
        | some a =>
          have ha : a ∈ symFinset tm k' := by
            simp only [optSyms, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or] at ho
            rcases ho with ⟨a', ha', heq⟩
            injection heq with heq; subst heq; exact ha'
          exact rSym.2.2.1 a (Finset.mem_toList.mpr ha)
      · subst hk
        exact lt_of_lt_of_le (hv.2.2 k' ⟨j.val - 1, by omega⟩ o ho) he1.next_le
      · exact lt_of_lt_of_le (hv.2.2 k' j o ho) he1.next_le
    have hq' : ∀ k', stmtPushed tm k' q ⊆ symFinset tm k' :=
      fun k' => Finset.subset_union_right.trans (hq k')
    let rec1 := ih hq' b1 hcF1 hcT1
      (fun x hx => by rw [he1.valAt_eq hx hcF]; exact hcF_val x hx)
      (fun x hx => by rw [he1.valAt_eq hx hcT]; exact hcT_val x hx)
      cw1 hv1
    refine ⟨rec1.1, he1.trans rec1.2.1, rec1.2.2.1, ?_, ?_⟩
    · have h1 : b1.gates.length ≤ b.gates.length + (symFinset tm k).card * cardS tm :=
        rSym.2.2.2.1.trans (by rw [hsymLen])
      have h2 : rec1.1.1.gates.length ≤ b1.gates.length + stmtCost tm C q := rec1.2.2.2.1
      simp only [stmtCost]
      omega
    · intro x c hx hr hclosed hlen
      let c1 : tm.Cfg := ⟨c.l, c.var, Function.update c.stk k (fn c.var :: c.stk k)⟩
      have hr1 : Represents tm b1 x cw1 c1 := by
        refine ⟨fun l => by rw [he1.valAt_eq hx (hv.1 l)]; exact hr.1 l,
                fun v => by rw [he1.valAt_eq hx (hv.2.1 v)]; exact hr.2.1 v, ?_⟩
        intro k' j o ho
        dsimp only [cw1, c1]
        by_cases hk : k' = k
        · subst hk
          simp only [↓reduceDIte, Function.update_self]
          by_cases hj : j.val = 0
          · simp only [hj, ↓reduceDIte]
            cases o with
            | none =>
              rw [he1.valAt_eq hx hcF, hcF_val x hx]; rfl
            | some a =>
              have ha : a ∈ symFinset tm k' := by
                simp only [optSyms, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or] at ho
                rcases ho with ⟨a', ha', heq⟩
                injection heq with heq; subst heq; exact ha'
              rw [rSym.2.2.2.2 a (Finset.mem_toList.mpr ha) x hx]
              apply Bool.eq_iff_iff.mpr
              rw [List.any_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨v, hvmem, hvv⟩
                rw [hr.2.1 v, decide_eq_true_eq] at hvv
                rw [Finset.mem_toList] at hvmem
                have hfeq := (Finset.mem_filter.mp hvmem).2
                rw [← hvv] at hfeq
                simp [hfeq]
              · intro heq
                simp only [List.getElem?_cons_zero, Option.some.injEq] at heq
                refine ⟨c.var, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩), ?_⟩
                rw [hr.2.1 c.var]; simp
          · simp only [hj, ↓reduceDIte]
            have hidx : (fn c.var :: c.stk k')[j.val]? = (c.stk k')[j.val - 1]? := by
              cases hjv : j.val with
              | zero => exact absurd hjv hj
              | succ j' => simp
            rw [hidx, he1.valAt_eq hx (hv.2.2 k' ⟨j.val - 1, by omega⟩ o ho)]
            exact hr.2.2 k' ⟨j.val - 1, by omega⟩ o ho
        · simp only [hk, ↓reduceDIte, Function.update_of_ne hk]
          rw [he1.valAt_eq hx (hv.2.2 k' j o ho)]
          exact hr.2.2 k' j o ho
      have hclosed1 : StackClosed tm c1.stk := by
        intro k' a ha
        dsimp only [c1] at ha
        by_cases hk : k' = k
        · subst hk
          rw [Function.update_self] at ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · apply hq k'
            simp only [stmtPushed, ↓reduceDIte, Finset.mem_union, Finset.mem_image]
            left; exact ⟨c.var, Finset.mem_univ _, rfl⟩
          · exact hclosed k' a ha'
        · rw [Function.update_of_ne hk] at ha
          exact hclosed k' a ha
      have hlen1 : ∀ k', (c1.stk k').length + stmtMaxPush tm q ≤ C := by
        intro k'
        have hklen := hlen k'
        simp only [stmtMaxPush] at hklen
        dsimp only [c1]
        by_cases hk : k' = k
        · subst hk; simp only [Function.update_self, List.length_cons]; omega
        · rw [Function.update_of_ne hk]; omega
      exact rec1.2.2.2.2 x c1 hx hr1 hclosed1 hlen1
  | peek k fn q ih =>
    let rPV := buildPeekVar tm hC b cFalse hcF hcF_val cw hv k fn
    let b1 := rPV.1.1
    let he1 := rPV.2.1
    let cw1 : CfgWires tm C := { lbl := cw.lbl, var := rPV.1.2, stk := cw.stk }
    have hv1 : cw1.valid tm b1 :=
      ⟨fun l => lt_of_lt_of_le (hv.1 l) he1.next_le,
       rPV.2.2.1,
       fun k' j o ho => lt_of_lt_of_le (hv.2.2 k' j o ho) he1.next_le⟩
    let rec1 := ih hq b1 (lt_of_lt_of_le hcF he1.next_le) (lt_of_lt_of_le hcT he1.next_le)
      (fun x hx => by rw [he1.valAt_eq hx hcF]; exact hcF_val x hx)
      (fun x hx => by rw [he1.valAt_eq hx hcT]; exact hcT_val x hx)
      cw1 hv1
    refine ⟨rec1.1, he1.trans rec1.2.1, rec1.2.2.1, ?_, ?_⟩
    · have h1 : b1.gates.length ≤ b.gates.length + cardS tm * (2 * (cardS tm * (optSyms tm k).card)) :=
        rPV.2.2.2.1
      have h2 : rec1.1.1.gates.length ≤ b1.gates.length + stmtCost tm C q := rec1.2.2.2.1
      simp only [stmtCost]; omega
    · intro x c hx hr hclosed hlen
      let c1 : tm.Cfg := ⟨c.l, fn c.var (c.stk k).head?, c.stk⟩
      have hr1 : Represents tm b1 x cw1 c1 :=
        ⟨fun l => by rw [he1.valAt_eq hx (hv.1 l)]; exact hr.1 l,
         rPV.2.2.2.2 x c hx hr hclosed,
         fun k' j o ho => by rw [he1.valAt_eq hx (hv.2.2 k' j o ho)]; exact hr.2.2 k' j o ho⟩
      exact rec1.2.2.2.2 x c1 hx hr1 hclosed hlen
  | pop k fn q ih =>
    let rPV := buildPeekVar tm hC b cFalse hcF hcF_val cw hv k fn
    let b1 := rPV.1.1
    let he1 := rPV.2.1
    let hcF1 : cFalse < b1.next := lt_of_lt_of_le hcF he1.next_le
    let hcT1 : cTrue < b1.next := lt_of_lt_of_le hcT he1.next_le
    let cw1 : CfgWires tm C :=
      { lbl := cw.lbl
        var := rPV.1.2
        stk := fun k' j o =>
          if hk : k' = k then
            if hj : j.val + 1 < C then
              cw.stk k ⟨j.val + 1, hj⟩ (hk ▸ o)
            else
              match hk ▸ o with
              | none => cTrue
              | some _ => cFalse
          else cw.stk k' j o }
    have hv1 : cw1.valid tm b1 := by
      refine ⟨fun l => lt_of_lt_of_le (hv.1 l) he1.next_le, rPV.2.2.1, ?_⟩
      intro k' j o ho
      dsimp only [cw1]
      split_ifs with hk hj
      · subst hk; exact lt_of_lt_of_le (hv.2.2 k' ⟨j.val + 1, hj⟩ o ho) he1.next_le
      · subst hk; cases o <;> [exact hcT1; exact hcF1]
      · exact lt_of_lt_of_le (hv.2.2 k' j o ho) he1.next_le
    let rec1 := ih hq b1 hcF1 hcT1
      (fun x hx => by rw [he1.valAt_eq hx hcF]; exact hcF_val x hx)
      (fun x hx => by rw [he1.valAt_eq hx hcT]; exact hcT_val x hx)
      cw1 hv1
    refine ⟨rec1.1, he1.trans rec1.2.1, rec1.2.2.1, ?_, ?_⟩
    · have h1 : b1.gates.length ≤ b.gates.length + cardS tm * (2 * (cardS tm * (optSyms tm k).card)) :=
        rPV.2.2.2.1
      have h2 : rec1.1.1.gates.length ≤ b1.gates.length + stmtCost tm C q := rec1.2.2.2.1
      simp only [stmtCost]; omega
    · intro x c hx hr hclosed hlen
      let c1 : tm.Cfg := ⟨c.l, fn c.var (c.stk k).head?, Function.update c.stk k (c.stk k).tail⟩
      have hr1 : Represents tm b1 x cw1 c1 := by
        refine ⟨fun l => by rw [he1.valAt_eq hx (hv.1 l)]; exact hr.1 l,
                rPV.2.2.2.2 x c hx hr hclosed, ?_⟩
        intro k' j o ho
        dsimp only [cw1, c1]
        by_cases hk : k' = k
        · subst hk
          simp only [↓reduceDIte, Function.update_self]
          by_cases hj : j.val + 1 < C
          · simp only [hj, ↓reduceDIte]
            have htail : (c.stk k').tail[j.val]? = (c.stk k')[j.val + 1]? := by
              cases c.stk k' <;> simp
            rw [htail, he1.valAt_eq hx (hv.2.2 k' ⟨j.val + 1, hj⟩ o ho)]
            exact hr.2.2 k' ⟨j.val + 1, hj⟩ o ho
          · simp only [hj, ↓reduceDIte]
            have hle : (c.stk k').tail.length ≤ j.val := by
              have hcl := hlen k'
              have hjlt := j.isLt
              simp only [List.length_tail]
              omega
            have hnone : (c.stk k').tail[j.val]? = none := List.getElem?_eq_none hle
            rw [hnone]
            cases o with
            | none => rw [he1.valAt_eq hx hcT, hcT_val x hx]; rfl
            | some _ => rw [he1.valAt_eq hx hcF, hcF_val x hx]; rfl
        · simp only [hk, ↓reduceDIte, Function.update_of_ne hk]
          rw [he1.valAt_eq hx (hv.2.2 k' j o ho)]
          exact hr.2.2 k' j o ho
      have hclosed1 : StackClosed tm c1.stk := by
        intro k' a ha; dsimp only [c1] at ha
        by_cases hk : k' = k
        · subst hk; rw [Function.update_self] at ha; exact hclosed k' a (List.mem_of_mem_tail ha)
        · rw [Function.update_of_ne hk] at ha; exact hclosed k' a ha
      have hlen1 : ∀ k', (c1.stk k').length + stmtMaxPush tm q ≤ C := by
        intro k'; have hcl := hlen k'; simp only [stmtMaxPush] at hcl; dsimp only [c1]
        by_cases hk : k' = k
        · subst hk; rw [Function.update_self, List.length_tail]; omega
        · rw [Function.update_of_ne hk]; exact hcl
      exact rec1.2.2.2.2 x c1 hx hr1 hclosed1 hlen1
  | load fn q ih =>
    let varKeys : List tm.σ := (Finset.univ : Finset tm.σ).toList
    have hvarLen : varKeys.length = cardS tm := by simp [varKeys, cardS]
    let rVar := buildTable b cFalse hcF (fun _ => True) (cardS tm)
      (fun v' x => ((Finset.univ.filter fun v : tm.σ => fn v = v').toList).any fun v => valAt b x (cw.var v))
      (fun v' _ bcur he =>
        let ws := ((Finset.univ.filter fun v : tm.σ => fn v = v').toList).map cw.var
        have hws : ∀ w ∈ ws, w < bcur.next := by
          intro w hw; rw [List.mem_map] at hw; rcases hw with ⟨v, _, rfl⟩
          exact lt_of_lt_of_le (hv.2.1 v) he.next_le
        let rO := addOrList bcur cFalse (lt_of_lt_of_le hcF he.next_le) ws hws
        ⟨rO.1, rO.2.1, rO.2.2.1,
          by
            have h1 := rO.2.2.2.1
            have h2 : ws.length ≤ cardS tm := by
              rw [List.length_map, Finset.length_toList]
              exact (Finset.card_filter_le _ _).trans (by simp [cardS])
            omega,
          fun x hx => by
            rw [rO.2.2.2.2 x hx, he.valAt_eq hx hcF, hcF_val x hx, Bool.false_or]
            simp only [ws, List.any_map]
            apply list_any_congr; intro v _; simp only [Function.comp_def]
            exact he.valAt_eq hx (hv.2.1 v)⟩)
      varKeys (fun _ _ => trivial)
    let b1 := rVar.1.1
    let he1 := rVar.2.1
    let cw1 : CfgWires tm C := { lbl := cw.lbl, var := rVar.1.2, stk := cw.stk }
    have hv1 : cw1.valid tm b1 :=
      ⟨fun l => lt_of_lt_of_le (hv.1 l) he1.next_le,
       fun v => rVar.2.2.1 v (by simp [varKeys]),
       fun k' j o ho => lt_of_lt_of_le (hv.2.2 k' j o ho) he1.next_le⟩
    let rec1 := ih hq b1 (lt_of_lt_of_le hcF he1.next_le) (lt_of_lt_of_le hcT he1.next_le)
      (fun x hx => by rw [he1.valAt_eq hx hcF]; exact hcF_val x hx)
      (fun x hx => by rw [he1.valAt_eq hx hcT]; exact hcT_val x hx)
      cw1 hv1
    refine ⟨rec1.1, he1.trans rec1.2.1, rec1.2.2.1, ?_, ?_⟩
    · have h1 : b1.gates.length ≤ b.gates.length + cardS tm * cardS tm :=
        rVar.2.2.2.1.trans (by rw [hvarLen])
      have h2 : rec1.1.1.gates.length ≤ b1.gates.length + stmtCost tm C q := rec1.2.2.2.1
      simp only [stmtCost]; omega
    · intro x c hx hr hclosed hlen
      let c1 : tm.Cfg := ⟨c.l, fn c.var, c.stk⟩
      have hr1 : Represents tm b1 x cw1 c1 := by
        refine ⟨fun l => by rw [he1.valAt_eq hx (hv.1 l)]; exact hr.1 l,
                fun v' => ?_,
                fun k' j o ho => by rw [he1.valAt_eq hx (hv.2.2 k' j o ho)]; exact hr.2.2 k' j o ho⟩
        rw [rVar.2.2.2.2 v' (by simp [varKeys]) x hx]
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, decide_eq_true_eq]
        dsimp only [c1]
        constructor
        · rintro ⟨v, hvm, hvv⟩
          rw [hr.2.1 v, decide_eq_true_eq] at hvv
          rw [Finset.mem_toList] at hvm
          rw [hvv]; exact (Finset.mem_filter.mp hvm).2
        · intro heq
          refine ⟨c.var, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩), ?_⟩
          rw [hr.2.1 c.var]; simp
      exact rec1.2.2.2.2 x c1 hx hr1 hclosed hlen
  | branch fn q₁ q₂ ih₁ ih₂ =>
    let ws := ((Finset.univ.filter fun v : tm.σ => fn v = true).toList).map cw.var
    have hws : ∀ w ∈ ws, w < b.next := by
      intro w hw; rw [List.mem_map] at hw; rcases hw with ⟨v, _, rfl⟩; exact hv.2.1 v
    let rCond := addOrList b cFalse hcF ws hws
    let b1 := rCond.1.1
    let condW := rCond.1.2
    let he1 := rCond.2.1
    let r1 := ih₁ (fun k => Finset.subset_union_left.trans (hq k)) b1
      (lt_of_lt_of_le hcF he1.next_le) (lt_of_lt_of_le hcT he1.next_le)
      (fun x hx => by rw [he1.valAt_eq hx hcF]; exact hcF_val x hx)
      (fun x hx => by rw [he1.valAt_eq hx hcT]; exact hcT_val x hx)
      cw (CfgWires.valid_mono tm he1 hv)
    let b2 := r1.1.1
    let he2 := r1.2.1
    let he12 := he1.trans he2
    let r2 := ih₂ (fun k => Finset.subset_union_right.trans (hq k)) b2
      (lt_of_lt_of_le hcF he12.next_le) (lt_of_lt_of_le hcT he12.next_le)
      (fun x hx => by rw [he12.valAt_eq hx hcF]; exact hcF_val x hx)
      (fun x hx => by rw [he12.valAt_eq hx hcT]; exact hcT_val x hx)
      cw (CfgWires.valid_mono tm he12 hv)
    let b3 := r2.1.1
    let he3 := r2.2.1
    let he23 := he2.trans he3
    let rM := muxCfg tm b3 cFalse (lt_of_lt_of_le hcF (he12.trans he3).next_le)
      condW (lt_of_lt_of_le rCond.2.2.1 he23.next_le)
      r1.1.2 r2.1.2 (CfgWires.valid_mono tm he3 r1.2.2.1) r2.2.2.1
    refine ⟨rM.1, (he12.trans he3).trans rM.2.1, rM.2.2.1, ?_, ?_⟩
    · have h0 : b1.gates.length ≤ b.gates.length + ws.length := rCond.2.2.2.1
      have hwsLen : ws.length ≤ cardS tm := by
        rw [List.length_map, Finset.length_toList]
        exact (Finset.card_filter_le _ _).trans (by simp [cardS])
      have h1 : b2.gates.length ≤ b1.gates.length + stmtCost tm C q₁ := r1.2.2.2.1
      have h2 : b3.gates.length ≤ b2.gates.length + stmtCost tm C q₂ := r2.2.2.2.1
      have h3 : rM.1.1.gates.length ≤ b3.gates.length + muxCfgCost tm C := rM.2.2.2.1
      simp only [stmtCost]
      omega
    · intro x c hx hr hclosed hlen
      have hcond : valAt b3 x condW = fn c.var := by
        rw [he23.valAt_eq hx rCond.2.2.1, rCond.2.2.2.2 x hx, hcF_val x hx, Bool.false_or]
        apply Bool.eq_iff_iff.mpr
        simp only [ws, List.any_map, List.any_eq_true, Function.comp_def]
        constructor
        · rintro ⟨v, hvm, hvv⟩
          rw [hr.2.1 v, decide_eq_true_eq] at hvv
          rw [Finset.mem_toList] at hvm
          rw [hvv]; exact (Finset.mem_filter.mp hvm).2
        · intro hfn
          refine ⟨c.var, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfn⟩), ?_⟩
          rw [hr.2.1 c.var]; simp
      have hlen1 : ∀ k, (c.stk k).length + stmtMaxPush tm q₁ ≤ C := fun k => by
        have := hlen k; simp only [stmtMaxPush] at this; omega
      have hlen2 : ∀ k, (c.stk k).length + stmtMaxPush tm q₂ ≤ C := fun k => by
        have := hlen k; simp only [stmtMaxPush] at this; omega
      have hr1 := Represents.mono tm he3 hx r1.2.2.1 (r1.2.2.2.2 x c hx (Represents.mono tm he1 hx hv hr) hclosed hlen1)
      have hr2 := r2.2.2.2.2 x c hx (Represents.mono tm he12 hx hv hr) hclosed hlen2
      have hres := rM.2.2.2.2 x (TM2.stepAux q₁ c.var c.stk) (TM2.stepAux q₂ c.var c.stk) hx hr1 hr2
      rw [hcond] at hres
      dsimp only [TM2.stepAux]
      cases hfn : fn c.var <;> simp only [hfn, Bool.false_eq_true, ↓reduceIte, cond_false, cond_true] at hres ⊢ <;> exact hres
  | goto fn =>
    let lKeys : List tm.Λ := (Finset.univ : Finset tm.Λ).toList
    have hlLen : lKeys.length = cardL tm := by simp [lKeys, cardL]
    let rLbl := buildTable b cFalse hcF (fun _ => True) (cardS tm)
      (fun l' x => ((Finset.univ.filter fun v : tm.σ => fn v = l').toList).any fun v => valAt b x (cw.var v))
      (fun l' _ bcur he =>
        let ws := ((Finset.univ.filter fun v : tm.σ => fn v = l').toList).map cw.var
        have hws : ∀ w ∈ ws, w < bcur.next := by
          intro w hw; rw [List.mem_map] at hw; rcases hw with ⟨v, _, rfl⟩
          exact lt_of_lt_of_le (hv.2.1 v) he.next_le
        let rO := addOrList bcur cFalse (lt_of_lt_of_le hcF he.next_le) ws hws
        ⟨rO.1, rO.2.1, rO.2.2.1,
          by
            have h1 := rO.2.2.2.1
            have h2 : ws.length ≤ cardS tm := by
              rw [List.length_map, Finset.length_toList]
              exact (Finset.card_filter_le _ _).trans (by simp [cardS])
            omega,
          fun x hx => by
            rw [rO.2.2.2.2 x hx, he.valAt_eq hx hcF, hcF_val x hx, Bool.false_or]
            simp only [ws, List.any_map]
            apply list_any_congr; intro v _; simp only [Function.comp_def]
            exact he.valAt_eq hx (hv.2.1 v)⟩)
      lKeys (fun _ _ => trivial)
    let b1 := rLbl.1.1
    let he1 := rLbl.2.1
    let cw1 : CfgWires tm C :=
      { lbl := fun ol => match ol with | none => cFalse | some l' => rLbl.1.2 l'
        var := cw.var
        stk := cw.stk }
    refine ⟨(b1, cw1), he1, ?_, ?_, ?_⟩
    · refine ⟨fun ol => ?_, fun v => lt_of_lt_of_le (hv.2.1 v) he1.next_le,
              fun k j o ho => lt_of_lt_of_le (hv.2.2 k j o ho) he1.next_le⟩
      cases ol with
      | none => exact lt_of_lt_of_le hcF he1.next_le
      | some l' => exact rLbl.2.2.1 l' (by simp [lKeys])
    · exact rLbl.2.2.2.1.trans (by simp [hlLen, stmtCost])
    · intro x c hx hr _ _
      refine ⟨fun ol => ?_, fun v => by rw [he1.valAt_eq hx (hv.2.1 v)]; exact hr.2.1 v,
              fun k j o ho => by rw [he1.valAt_eq hx (hv.2.2 k j o ho)]; exact hr.2.2 k j o ho⟩
      cases ol with
      | none =>
        dsimp only [cw1]
        rw [he1.valAt_eq hx hcF, hcF_val x hx]; rfl
      | some l' =>
        dsimp only [cw1]
        rw [rLbl.2.2.2.2 l' (by simp [lKeys]) x hx]
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, decide_eq_true_eq]
        dsimp only [TM2.stepAux]
        constructor
        · rintro ⟨v, hvm, hvv⟩
          rw [hr.2.1 v, decide_eq_true_eq] at hvv
          rw [Finset.mem_toList] at hvm
          rw [hvv, (Finset.mem_filter.mp hvm).2]
        · intro heq
          injection heq with heq
          refine ⟨c.var, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩), ?_⟩
          rw [hr.2.1 c.var]; simp
  | halt =>
    let cw1 : CfgWires tm C :=
      { lbl := fun ol => match ol with | none => cTrue | some _ => cFalse
        var := cw.var
        stk := cw.stk }
    refine ⟨(b, cw1), Extends.refl b, ?_, le_rfl, ?_⟩
    · refine ⟨fun ol => by cases ol <;> [exact hcT; exact hcF], hv.2.1, hv.2.2⟩
    · intro x c hx hr _ _
      refine ⟨fun ol => ?_, hr.2.1, hr.2.2⟩
      cases ol with
      | none => exact hcT_val x hx
      | some _ => exact hcF_val x hx

-- Compile one full freezing `TM2.step`
noncomputable def stepFoldCost (C : ℕ) : List tm.Λ → ℕ
  | [] => 0
  | l :: rest => stmtCost tm C (tm.m l) + stepFoldCost C rest + muxCfgCost tm C

noncomputable def buildStepFold {n C : ℕ} (hC : 0 < C) (cFalse cTrue : ℕ)
    (b : Builder n) (hcF : cFalse < b.next) (hcT : cTrue < b.next)
    (hcF_val : ∀ x : List Bool, x.length = n → valAt b x cFalse = false)
    (hcT_val : ∀ x : List Bool, x.length = n → valAt b x cTrue = true)
    (cw : CfgWires tm C) (hv : cw.valid tm b) :
    (ls : List tm.Λ) →
    { r : Builder n × CfgWires tm C // Extends b r.1 ∧ r.2.valid tm r.1 ∧
      r.1.gates.length ≤ b.gates.length + stepFoldCost tm C ls ∧
      ∀ (x : List Bool) (c : tm.Cfg), x.length = n →
        Represents tm b x cw c → StackClosed tm c.stk →
        (∀ k, (c.stk k).length + maxPush tm ≤ C) →
        Represents tm r.1 x r.2
          (match c.l with
           | some l => if l ∈ ls then TM2.stepAux (tm.m l) c.var c.stk else c
           | none => c) }
  | [] =>
    ⟨(b, cw), Extends.refl b, hv, le_rfl, fun x c _ hr _ _ => by
      cases hl : c.l <;> simpa [hl] using hr⟩
  | l :: rest =>
    have hql : ∀ k, stmtPushed tm k (tm.m l) ⊆ symFinset tm k := fun k a ha => by
      simp only [symFinset, Finset.mem_union, Finset.mem_biUnion]
      right; exact ⟨l, @Finset.mem_univ _ tm.ΛFin l, ha⟩
    let rL := buildStmt tm hC cFalse cTrue (tm.m l) hql b hcF hcT hcF_val hcT_val cw hv
    let b1 := rL.1.1
    let he1 := rL.2.1
    let rRest := buildStepFold hC cFalse cTrue b1
      (lt_of_lt_of_le hcF he1.next_le) (lt_of_lt_of_le hcT he1.next_le)
      (fun x hx => by rw [he1.valAt_eq hx hcF]; exact hcF_val x hx)
      (fun x hx => by rw [he1.valAt_eq hx hcT]; exact hcT_val x hx)
      cw (CfgWires.valid_mono tm he1 hv) rest
    let b2 := rRest.1.1
    let he2 := rRest.2.1
    let he12 := he1.trans he2
    let rM := muxCfg tm b2 cFalse (lt_of_lt_of_le hcF he12.next_le)
      (cw.lbl (some l)) (lt_of_lt_of_le (hv.1 (some l)) he12.next_le)
      rL.1.2 rRest.1.2 (CfgWires.valid_mono tm he2 rL.2.2.1) rRest.2.2.1
    ⟨rM.1, he12.trans rM.2.1, rM.2.2.1,
      by
        have h1 : b1.gates.length ≤ b.gates.length + stmtCost tm C (tm.m l) := rL.2.2.2.1
        have h2 : b2.gates.length ≤ b1.gates.length + stepFoldCost tm C rest := rRest.2.2.2.1
        have h3 : rM.1.1.gates.length ≤ b2.gates.length + muxCfgCost tm C := rM.2.2.2.1
        simp only [stepFoldCost]
        omega,
      fun x c hx hr hclosed hlen => by
        have hlenL : ∀ k, (c.stk k).length + stmtMaxPush tm (tm.m l) ≤ C := fun k => by
          have hk := hlen k
          have hm : stmtMaxPush tm (tm.m l) ≤ maxPush tm :=
            Finset.le_sup (f := fun l' : tm.Λ => stmtMaxPush tm (tm.m l')) (@Finset.mem_univ _ tm.ΛFin l)
          omega
        have hrL := Represents.mono tm he2 hx rL.2.2.1 (rL.2.2.2.2 x c hx hr hclosed hlenL)
        have hrRest := rRest.2.2.2.2 x c hx (Represents.mono tm he1 hx hv hr) hclosed hlen
        have hsel : valAt b2 x (cw.lbl (some l)) = decide (c.l = some l) := by
          rw [he12.valAt_eq hx (hv.1 (some l))]; exact hr.1 (some l)
        have hres := rM.2.2.2.2 x _ _ hx hrL hrRest
        rw [hsel] at hres
        cases hl : c.l with
        | none =>
          simp only [hl, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte] at hres ⊢
          exact hres
        | some l' =>
          by_cases heq : l' = l
          · subst heq
            simp only [hl, decide_true, ↓reduceIte, List.mem_cons_self] at hres ⊢
            exact hres
          · simp only [hl, Option.some.injEq, heq, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, false_or] at hres ⊢
            exact hres⟩

noncomputable def stepCost (C : ℕ) : ℕ :=
  stepFoldCost tm C (@Finset.univ tm.Λ tm.ΛFin).toList

lemma stepCost_linear : ∃ A B : ℕ, ∀ C : ℕ, stepCost tm C ≤ A + B * C := by
  have hfold : ∀ ls : List tm.Λ, ∃ A B : ℕ, ∀ C : ℕ, stepFoldCost tm C ls ≤ A + B * C := by
    intro ls
    induction ls with
    | nil => exact ⟨0, 0, fun _ => by simp [stepFoldCost]⟩
    | cons l rest ih =>
      rcases stmtCost_linear tm (tm.m l) with ⟨A₁, B₁, h₁⟩
      rcases ih with ⟨A₂, B₂, h₂⟩
      refine ⟨A₁ + A₂ + (cardL tm + 1) * 3 + cardS tm * 3, B₁ + B₂ + 3 * sumOptCard tm, fun C => ?_⟩
      simp only [stepFoldCost, muxCfgCost]
      have e1 := h₁ C; have e2 := h₂ C
      have hm : (B₁ + B₂ + 3 * sumOptCard tm) * C = B₁ * C + B₂ * C + (C * sumOptCard tm) * 3 := by ring
      omega
  exact hfold (@Finset.univ tm.Λ tm.ΛFin).toList

-- Iterate `T` freezing steps
noncomputable def buildSteps {n C : ℕ} (hC : 0 < C) (cFalse cTrue : ℕ) :
    (T : ℕ) → (b : Builder n) → cFalse < b.next → cTrue < b.next →
    (∀ x : List Bool, x.length = n → valAt b x cFalse = false) →
    (∀ x : List Bool, x.length = n → valAt b x cTrue = true) →
    (cw : CfgWires tm C) → cw.valid tm b →
    { r : Builder n × CfgWires tm C // Extends b r.1 ∧ r.2.valid tm r.1 ∧
      r.1.gates.length ≤ b.gates.length + T * stepCost tm C ∧
      ∀ (x : List Bool) (c : tm.Cfg), x.length = n →
        Represents tm b x cw c → StackClosed tm c.stk →
        (∀ k, (c.stk k).length + maxPush tm * T ≤ C) →
        Represents tm r.1 x r.2 ((frozenStep tm)^[T] c) }
  | 0, b, _, _, _, _, cw, hv =>
    ⟨(b, cw), Extends.refl b, hv, by simp, fun _ _ _ hr _ _ => hr⟩
  | T + 1, b, hcF, hcT, hcF_val, hcT_val, cw, hv =>
    let ls := (@Finset.univ tm.Λ tm.ΛFin).toList
    let r1 := buildStepFold tm hC cFalse cTrue b hcF hcT hcF_val hcT_val cw hv ls
    let b1 := r1.1.1
    let he1 := r1.2.1
    let rRest := buildSteps hC cFalse cTrue T b1
      (lt_of_lt_of_le hcF he1.next_le) (lt_of_lt_of_le hcT he1.next_le)
      (fun x hx => by rw [he1.valAt_eq hx hcF]; exact hcF_val x hx)
      (fun x hx => by rw [he1.valAt_eq hx hcT]; exact hcT_val x hx)
      r1.1.2 r1.2.2.1
    ⟨rRest.1, he1.trans rRest.2.1, rRest.2.2.1,
      by
        have h1 : b1.gates.length ≤ b.gates.length + stepCost tm C := r1.2.2.2.1
        have h2 : rRest.1.1.gates.length ≤ b1.gates.length + T * stepCost tm C := rRest.2.2.2.1
        rw [Nat.add_mul, one_mul]
        omega,
      fun x c hx hr hclosed hlen => by
        rw [Function.iterate_succ_apply]
        have hlen1 : ∀ k, (c.stk k).length + maxPush tm ≤ C := fun k => by
          have hk := hlen k
          have hm : maxPush tm * 1 ≤ maxPush tm * (T + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        have hr1 := r1.2.2.2.2 x c hx hr hclosed hlen1
        have hmatch : (match c.l with
            | some l => if l ∈ ls then TM2.stepAux (tm.m l) c.var c.stk else c
            | none => c) = frozenStep tm c := by
          cases c with
          | mk cl cv cstk =>
            cases cl with
            | none => rfl
            | some l =>
              have hmem : l ∈ ls := Finset.mem_toList.mpr (@Finset.mem_univ _ tm.ΛFin l)
              exact if_pos hmem
        rw [hmatch] at hr1
        have hclosed1 := frozenStep_stackClosed tm c hclosed
        have hlenRest : ∀ k, ((frozenStep tm c).stk k).length + maxPush tm * T ≤ C := fun k => by
          have h1 := frozenStep_len_le tm c k
          have hk := hlen k
          have hm : maxPush tm * (T + 1) = maxPush tm + maxPush tm * T := by ring
          omega
        exact rRest.2.2.2.2 x (frozenStep tm c) hx hr1 hclosed1 hlenRest⟩

end Sim

/- ### 4. Polynomial bound helpers & `main` for `R2.H3.R3.H1.R1.H1` -/

private lemma poly_eval_le_const_pow (p : Polynomial ℕ) :
    ∃ K d : ℕ, ∀ m : ℕ, 1 ≤ m → p.eval m ≤ K * m ^ d := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i, p.natDegree, fun m hm => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hilt : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hilt)

private lemma bitEncode_list_bool_len (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t).length = 3 * (t.length + 1)
    simp only [List.length_cons, ih]; omega

private lemma bitEncode_prod_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

-- Build negated wire list for a list of valid input wires
private def buildNotList {n : ℕ} (b : Builder n) :
    (ws : List ℕ) → (∀ w ∈ ws, w < b.next) →
    { r : Builder n × List ℕ // Extends b r.1 ∧ r.2.length = ws.length ∧
      (∀ w ∈ r.2, w < r.1.next) ∧
      r.1.gates.length ≤ b.gates.length + ws.length ∧
      ∀ (x : List Bool) (j : ℕ), x.length = n → j < ws.length →
        valAt r.1 x (r.2[j]?.getD 0) = !(valAt b x (ws[j]?.getD 0)) }
  | [], _ =>
    ⟨(b, []), Extends.refl b, rfl, fun _ h => (List.not_mem_nil h).elim, le_rfl,
      fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | w :: ws, hws =>
    let rec1 := buildNotList b ws (fun u hu => hws u (List.mem_cons_of_mem w hu))
    let b1 := rec1.1.1
    let ns := rec1.1.2
    let he1 := rec1.2.1
    let hlen := rec1.2.2.1
    let hlt := rec1.2.2.2.1
    let hg := rec1.2.2.2.2.1
    let hval := rec1.2.2.2.2.2
    let hw1 : w < b1.next := lt_of_lt_of_le (hws w List.mem_cons_self) he1.next_le
    let rN := b1.addGate (fun a _ => !a) w w hw1 hw1
    let he2 := b1.addGate_extends _ _ _ hw1 hw1
    ⟨(rN.1, rN.2 :: ns),
      he1.trans he2,
      by simp only [List.length_cons]; exact congrArg (· + 1) hlen,
      fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact b1.addGate_lt _ _ _ hw1 hw1
        · exact lt_of_lt_of_le (hlt u hu') he2.next_le,
      by rw [b1.addGate_len]; simp only [List.length_cons]; dsimp only [b1] at *; omega,
      fun x j hx hj => by
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.getD_some]
          rw [b1.addGate_valAt _ _ _ hw1 hw1 hx, he1.valAt_eq hx (hws w List.mem_cons_self)]
        | succ j' =>
          simp only [List.getElem?_cons_succ]
          have hj' : j' < ws.length := by simp at hj; omega
          have hmem : ns[j']?.getD 0 ∈ ns := by
            have hlt' : j' < ns.length := by dsimp only [ns] at hlen ⊢; omega
            rw [List.getElem?_eq_getElem hlt', Option.getD_some]
            exact List.getElem_mem hlt'
          rw [he2.valAt_eq hx (hlt _ hmem)]
          exact hval x j' hx hj'⟩


/- ### 7. Shifted Input Wire Encoding and `B₂ → NAND` Compiler -/

/- ### 7. Input Wire Encoding, `bitEncode` Lemmas, and Direct `Builder → List (ℕ × ℕ)` NAND Compiler -/

private lemma bitEncode_list_bool_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    change true :: b :: false :: bitEncode (t ++ ys) =
      true :: b :: false :: (bitEncode t ++ bitEncode ys)
    rw [ih]

private lemma bitEncode_list_bool_getElem?_mid (xs : List Bool) (i : ℕ) :
    (bitEncode xs)[3 * i + 1]? = xs[i]? := by
  induction xs generalizing i with
  | nil => rfl
  | cons b t ih =>
    change (true :: b :: false :: bitEncode t)[3 * i + 1]? = (b :: t)[i]?
    cases i with
    | zero => rfl
    | succ j =>
      have hidx : 3 * (j + 1) + 1 = (3 * j + 1) + 3 := by omega
      rw [hidx]
      simp only [List.getElem?_cons_succ]
      exact ih j

private lemma xWires_getElem (n : ℕ) :
    let xWires : List ℕ := (List.ofFn fun j : Fin n => [1, j.val + 2, 0]).flatten
    xWires.length = 3 * n ∧
    ∀ (x : List Bool) (hx : x.length = n) (b : Builder (n + 2)) (j : ℕ) (hj : j < 3 * n),
      valAt b (false :: true :: x) (xWires[j]?.getD 0) = (bitEncode x)[j]?.getD false := by
  intro xWires
  have hlen_fn : ∀ (m : ℕ) (f : ℕ → List ℕ), (∀ i < m, (f i).length = 3) →
      ((List.ofFn fun i : Fin m => f i.val).flatten).length = 3 * m := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro f hf
      rw [List.ofFn_succ, List.flatten_cons, List.length_append]
      simp only [Fin.val_zero, Fin.val_succ]
      rw [hf 0 (by omega), ihm (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega))]
      omega
  have hget_fn : ∀ (m : ℕ) (f : ℕ → List ℕ), (∀ i < m, (f i).length = 3) →
      ∀ q r, q < m → r < 3 →
        ((List.ofFn fun i : Fin m => f i.val).flatten)[3 * q + r]? = (f q)[r]? := by
    intro m
    induction m with
    | zero => intro _ _ _ _ hq; omega
    | succ m ihm =>
      intro f hf q r hq hr
      rw [List.ofFn_succ, List.flatten_cons]
      simp only [Fin.val_zero, Fin.val_succ]
      cases q with
      | zero =>
        simp only [mul_zero, zero_add]
        rw [List.getElem?_append_left (by rw [hf 0 (by omega)]; exact hr)]
      | succ q' =>
        have h0 : (f 0).length = 3 := hf 0 (by omega)
        rw [List.getElem?_append_right (by rw [h0]; omega), h0]
        have hsub : 3 * (q' + 1) + r - 3 = 3 * q' + r := by omega
        rw [hsub]
        exact ihm (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega)) q' r (by omega) hr
  have hget_bit : ∀ (xs : List Bool) (q r : ℕ), q < xs.length → r < 3 →
      (bitEncode xs)[3 * q + r]? = ([true, xs[q]?.getD false, false])[r]? := by
    intro xs
    induction xs with
    | nil => intro _ _ hq; simp at hq
    | cons hd tl iht =>
      intro q r hq hr
      change (true :: hd :: false :: bitEncode tl)[3 * q + r]? = _
      cases q with
      | zero =>
        simp only [mul_zero, zero_add, List.getElem?_cons_zero, Option.getD_some]
        match r, hr with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      | succ q' =>
        have hidx : 3 * (q' + 1) + r = (3 * q' + r) + 3 := by omega
        rw [hidx]
        simp only [List.getElem?_cons_succ]
        exact iht q' r (by simp at hq; omega) hr
  refine ⟨hlen_fn n (fun i => [1, i + 2, 0]) (fun _ _ => rfl), ?_⟩
  intro x hx b j hj
  set q := j / 3
  set r := j % 3
  have hq : q < n := by omega
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hjqr : j = 3 * q + r := by omega
  rw [hjqr]
  have hg1 := hget_fn n (fun i => [1, i + 2, 0]) (fun _ _ => rfl) q r hq hr
  have hg2 := hget_bit x q r (by omega) hr
  have hinp_len : (false :: true :: x).length = n + 2 := by simp [hx]
  dsimp only [xWires]
  rw [hg1, hg2]
  match r, hr with
  | 0, _ =>
    simp only [List.getElem?_cons_zero, Option.getD_some]
    rw [valAt_input b hinp_len (by omega)]
    rfl
  | 1, _ =>
    have hq2 : q + 2 < n + 2 := by omega
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [valAt_input b hinp_len hq2]
    rfl
  | 2, _ =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [valAt_input b hinp_len (by omega)]
    rfl

def nandEval (gs : List (ℕ × ℕ)) (init : List Bool) : List Bool :=
  gs.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]) init

private lemma nandEval_append (g₁ g₂ : List (ℕ × ℕ)) (init : List Bool) :
    nandEval (g₁ ++ g₂) init = nandEval g₂ (nandEval g₁ init) :=
  List.foldl_append

private lemma nandEval_length (gs : List (ℕ × ℕ)) (init : List Bool) :
    (nandEval gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [nandEval]
  | cons p gs ih =>
    simp only [nandEval, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private lemma nandEval_prefix (gs : List (ℕ × ℕ)) (init : List Bool) {i : ℕ} (hi : i < init.length) :
    (nandEval gs init)[i]? = init[i]? := by
  induction gs generalizing init with
  | nil => rfl
  | cons p gs ih =>
    simp only [nandEval, List.foldl_cons] at ih ⊢
    have hi' : i < (init ++ [!(init[p.1]?.getD false && init[p.2]?.getD false)]).length := by
      simp; omega
    rw [ih _ hi', List.getElem?_append_left hi]

def nandMapW (n w : ℕ) : ℕ :=
  if w < n + 2 then w else n + 2 + 11 * (w - (n + 2)) + 10

private lemma nandMapW_lt {n idx w : ℕ} (hw : w < n + 2 + idx) :
    nandMapW n w < n + 2 + 11 * idx := by
  unfold nandMapW
  split_ifs <;> omega

def nandMuxBit (bit : Bool) : ℕ := if bit then 1 else 0

def nandBlockList (n idx : ℕ) (g : Gate) : List (ℕ × ℕ) :=
  let op := g.1
  let wA := nandMapW n g.2.1
  let wB := nandMapW n g.2.2
  let base := n + 2 + 11 * idx
  [(wA, wA),
   (wB, wB),
   (wB, nandMuxBit (op false true)),
   (base + 1, nandMuxBit (op false false)),
   (base + 2, base + 3),
   (wB, nandMuxBit (op true true)),
   (base + 1, nandMuxBit (op true false)),
   (base + 5, base + 6),
   (wA, base + 7),
   (base + 0, base + 4),
   (base + 8, base + 9)]

private lemma nand11_eq (op : Bool → Bool → Bool) (a b : Bool) :
    (!(!(a && !(!(b && op true true) && !(!(b && b) && op true false))) &&
      !(!(a && a) && !(!(b && op false true) && !(!(b && b) && op false false))))) = op a b := by
  cases a <;> cases b <;> simp

private lemma nandEval_step_get (W : List Bool) (p : ℕ × ℕ) :
    let v := !(W[p.1]?.getD false && W[p.2]?.getD false)
    (W ++ [v]).length = W.length + 1 ∧
    (W ++ [v])[W.length]? = some v ∧
    ∀ i < W.length, (W ++ [v])[i]? = W[i]? := by
  refine ⟨by simp, by rw [List.getElem?_append_right le_rfl]; simp,
    fun i hi => List.getElem?_append_left hi⟩

private lemma nandEval_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) (W : List Bool) :
    nandEval (p :: ps) W = nandEval ps (W ++ [!(W[p.1]?.getD false && W[p.2]?.getD false)]) := rfl

private lemma nandEval_block (n idx : ℕ) (g : Gate) (W : List Bool)
    (hWlen : W.length = n + 2 + 11 * idx)
    (hW0 : W[0]? = some false) (hW1 : W[1]? = some true)
    (hwA : nandMapW n g.2.1 < n + 2 + 11 * idx)
    (hwB : nandMapW n g.2.2 < n + 2 + 11 * idx) :
    (nandEval (nandBlockList n idx g) W)[n + 2 + 11 * idx + 10]?.getD false =
      g.1 (W[nandMapW n g.2.1]?.getD false) (W[nandMapW n g.2.2]?.getD false) := by
  set base := n + 2 + 11 * idx
  set wA := nandMapW n g.2.1
  set wB := nandMapW n g.2.2
  set a := W[wA]?.getD false
  set b := W[wB]?.getD false
  set op := g.1
  have hmux : ∀ bit : Bool, W[nandMuxBit bit]?.getD false = bit := fun bit => by
    cases bit <;> simp [nandMuxBit, hW0, hW1]
  have hmux_lt : ∀ bit : Bool, nandMuxBit bit < base := fun bit => by
    cases bit <;> simp [nandMuxBit, base] <;> omega
  have h_get : ∀ (L : List Bool) (v : Bool) (k : ℕ), k < L.length → (L ++ [v])[k]? = L[k]? :=
    fun L v k hk => List.getElem?_append_left hk
  have h_last : ∀ (L : List Bool) (v : Bool), (L ++ [v])[L.length]? = some v := fun L v => by
    rw [List.getElem?_append_right le_rfl]; simp
  unfold nandBlockList
  dsimp only
  rw [nandEval_cons]
  generalize hW1_eq : W ++ [!(W[wA]?.getD false && W[wA]?.getD false)] = W1
  have hL1 : W1.length = base + 1 := by rw [← hW1_eq, List.length_append, List.length_singleton, hWlen]
  have h1_prev : ∀ k < base, W1[k]? = W[k]? := fun k hk => by
    rw [← hW1_eq]; exact h_get W _ k (by omega)
  have h1_0 : W1[base]? = some !(a && a) := by
    rw [← hW1_eq, ← hWlen]; exact h_last W _
  rw [nandEval_cons]
  generalize hW2_eq : W1 ++ [!(W1[wB]?.getD false && W1[wB]?.getD false)] = W2
  have hL2 : W2.length = base + 2 := by rw [← hW2_eq, List.length_append, List.length_singleton, hL1]
  have h2_prev : ∀ k < base + 1, W2[k]? = W1[k]? := fun k hk => by
    rw [← hW2_eq]; exact h_get W1 _ k (by omega)
  have h2_1 : W2[base + 1]? = some !(b && b) := by
    rw [← hW2_eq, ← hL1, h_last W1 _, h1_prev wB hwB]
  rw [nandEval_cons]
  generalize hW3_eq : W2 ++ [!(W2[wB]?.getD false && W2[nandMuxBit (op false true)]?.getD false)] = W3
  have hL3 : W3.length = base + 3 := by rw [← hW3_eq, List.length_append, List.length_singleton, hL2]
  have h3_prev : ∀ k < base + 2, W3[k]? = W2[k]? := fun k hk => by
    rw [← hW3_eq]; exact h_get W2 _ k (by omega)
  have h3_2 : W3[base + 2]? = some !(b && op false true) := by
    rw [← hW3_eq, ← hL2, h_last W2 _, h2_prev wB (by omega), h1_prev wB hwB,
      h2_prev _ (by have := hmux_lt (op false true); omega),
      h1_prev _ (hmux_lt (op false true)), hmux]
  rw [nandEval_cons]
  generalize hW4_eq : W3 ++ [!(W3[base + 1]?.getD false && W3[nandMuxBit (op false false)]?.getD false)] = W4
  have hL4 : W4.length = base + 4 := by rw [← hW4_eq, List.length_append, List.length_singleton, hL3]
  have h4_prev : ∀ k < base + 3, W4[k]? = W3[k]? := fun k hk => by
    rw [← hW4_eq]; exact h_get W3 _ k (by omega)
  have h4_3 : W4[base + 3]? = some !(!(b && b) && op false false) := by
    rw [← hW4_eq, ← hL3, h_last W3 _, h3_prev (base + 1) (by omega), h2_1, Option.getD_some,
      h3_prev _ (by have := hmux_lt (op false false); omega),
      h2_prev _ (by have := hmux_lt (op false false); omega),
      h1_prev _ (hmux_lt (op false false)), hmux]
  rw [nandEval_cons]
  generalize hW5_eq : W4 ++ [!(W4[base + 2]?.getD false && W4[base + 3]?.getD false)] = W5
  have hL5 : W5.length = base + 5 := by rw [← hW5_eq, List.length_append, List.length_singleton, hL4]
  have h5_prev : ∀ k < base + 4, W5[k]? = W4[k]? := fun k hk => by
    rw [← hW5_eq]; exact h_get W4 _ k (by omega)
  have h5_4 : W5[base + 4]? = some !(!(b && op false true) && !(!(b && b) && op false false)) := by
    rw [← hW5_eq, ← hL4, h_last W4 _, h4_prev (base + 2) (by omega), h3_2, h4_3, Option.getD_some, Option.getD_some]
  rw [nandEval_cons]
  generalize hW6_eq : W5 ++ [!(W5[wB]?.getD false && W5[nandMuxBit (op true true)]?.getD false)] = W6
  have hL6 : W6.length = base + 6 := by rw [← hW6_eq, List.length_append, List.length_singleton, hL5]
  have h6_prev : ∀ k < base + 5, W6[k]? = W5[k]? := fun k hk => by
    rw [← hW6_eq]; exact h_get W5 _ k (by omega)
  have h6_5 : W6[base + 5]? = some !(b && op true true) := by
    rw [← hW6_eq, ← hL5, h_last W5 _,
      h5_prev wB (by omega), h4_prev wB (by omega), h3_prev wB (by omega), h2_prev wB (by omega), h1_prev wB hwB,
      h5_prev _ (by have := hmux_lt (op true true); omega),
      h4_prev _ (by have := hmux_lt (op true true); omega),
      h3_prev _ (by have := hmux_lt (op true true); omega),
      h2_prev _ (by have := hmux_lt (op true true); omega),
      h1_prev _ (hmux_lt (op true true)), hmux]
  rw [nandEval_cons]
  generalize hW7_eq : W6 ++ [!(W6[base + 1]?.getD false && W6[nandMuxBit (op true false)]?.getD false)] = W7
  have hL7 : W7.length = base + 7 := by rw [← hW7_eq, List.length_append, List.length_singleton, hL6]
  have h7_prev : ∀ k < base + 6, W7[k]? = W6[k]? := fun k hk => by
    rw [← hW7_eq]; exact h_get W6 _ k (by omega)
  have h7_6 : W7[base + 6]? = some !(!(b && b) && op true false) := by
    rw [← hW7_eq, ← hL6, h_last W6 _,
      h6_prev (base + 1) (by omega), h5_prev (base + 1) (by omega), h4_prev (base + 1) (by omega),
      h3_prev (base + 1) (by omega), h2_1, Option.getD_some,
      h6_prev _ (by have := hmux_lt (op true false); omega),
      h5_prev _ (by have := hmux_lt (op true false); omega),
      h4_prev _ (by have := hmux_lt (op true false); omega),
      h3_prev _ (by have := hmux_lt (op true false); omega),
      h2_prev _ (by have := hmux_lt (op true false); omega),
      h1_prev _ (hmux_lt (op true false)), hmux]
  rw [nandEval_cons]
  generalize hW8_eq : W7 ++ [!(W7[base + 5]?.getD false && W7[base + 6]?.getD false)] = W8
  have hL8 : W8.length = base + 8 := by rw [← hW8_eq, List.length_append, List.length_singleton, hL7]
  have h8_prev : ∀ k < base + 7, W8[k]? = W7[k]? := fun k hk => by
    rw [← hW8_eq]; exact h_get W7 _ k (by omega)
  have h8_7 : W8[base + 7]? = some !(!(b && op true true) && !(!(b && b) && op true false)) := by
    rw [← hW8_eq, ← hL7, h_last W7 _, h7_prev (base + 5) (by omega), h6_5, h7_6, Option.getD_some, Option.getD_some]
  rw [nandEval_cons]
  generalize hW9_eq : W8 ++ [!(W8[wA]?.getD false && W8[base + 7]?.getD false)] = W9
  have hL9 : W9.length = base + 9 := by rw [← hW9_eq, List.length_append, List.length_singleton, hL8]
  have h9_prev : ∀ k < base + 8, W9[k]? = W8[k]? := fun k hk => by
    rw [← hW9_eq]; exact h_get W8 _ k (by omega)
  have h9_8 : W9[base + 8]? = some !(a && !(!(b && op true true) && !(!(b && b) && op true false))) := by
    rw [← hW9_eq, ← hL8, h_last W8 _,
      h8_prev wA (by omega), h7_prev wA (by omega), h6_prev wA (by omega), h5_prev wA (by omega),
      h4_prev wA (by omega), h3_prev wA (by omega), h2_prev wA (by omega), h1_prev wA hwA,
      h8_7, Option.getD_some]
  rw [nandEval_cons]
  generalize hW10_eq : W9 ++ [!(W9[base + 0]?.getD false && W9[base + 4]?.getD false)] = W10
  have hL10 : W10.length = base + 10 := by rw [← hW10_eq, List.length_append, List.length_singleton, hL9]
  have h10_prev : ∀ k < base + 9, W10[k]? = W9[k]? := fun k hk => by
    rw [← hW10_eq]; exact h_get W9 _ k (by omega)
  have h10_9 : W10[base + 9]? =
      some !(!(a && a) && !(!(b && op false true) && !(!(b && b) && op false false))) := by
    rw [← hW10_eq, ← hL9, h_last W9 _,
      Nat.add_zero,
      h9_prev base (by omega), h8_prev base (by omega), h7_prev base (by omega),
      h6_prev base (by omega), h5_prev base (by omega), h4_prev base (by omega),
      h3_prev base (by omega), h2_prev base (by omega), h1_0, Option.getD_some,
      h9_prev (base + 4) (by omega), h8_prev (base + 4) (by omega), h7_prev (base + 4) (by omega),
      h6_prev (base + 4) (by omega), h5_4, Option.getD_some]
  rw [nandEval_cons]
  change (W10 ++ [!(W10[base + 8]?.getD false && W10[base + 9]?.getD false)])[base + 10]?.getD false = op a b
  have h11 : (W10 ++ [!(W10[base + 8]?.getD false && W10[base + 9]?.getD false)])[base + 10]? =
      some (op a b) := by
    rw [← hL10, h_last W10 _, h10_prev (base + 8) (by omega), h9_8, h10_9,
      Option.getD_some, Option.getD_some, nand11_eq]
  rw [h11]
  rfl

def compileNandList (n : ℕ) (gates : List Gate) : List (ℕ × ℕ) :=
  (List.range gates.length).flatMap (fun idx =>
    nandBlockList n idx (gates[idx]?.getD ((fun _ _ => false), 0, 0)))

private lemma compileNandList_nil (n : ℕ) : compileNandList n [] = [] := rfl

private lemma compileNandList_snoc (n : ℕ) (gs : List Gate) (g : Gate) :
    compileNandList n (gs ++ [g]) = compileNandList n gs ++ nandBlockList n gs.length g := by
  unfold compileNandList
  rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
    List.flatMap_singleton]
  congr 1
  · apply List.flatMap_congr
    intro idx hidx
    have hlt : idx < gs.length := List.mem_range.mp hidx
    rw [List.getElem?_append_left hlt]
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private lemma compileNandList_length (n : ℕ) (gates : List Gate) :
    (compileNandList n gates).length = 11 * gates.length := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [compileNandList_snoc, List.length_append, ih, List.length_append, List.length_singleton]
    have hbl : (nandBlockList n gs.length g).length = 11 := rfl
    rw [hbl]
    omega

private lemma compileNandList_eval {n : ℕ} (b : Builder (n + 2)) (x : List Bool) (hx : x.length = n)
    (w : ℕ) (hw : w < b.next) :
    (nandEval (compileNandList n b.gates) (false :: true :: x))[nandMapW n w]?.getD false =
      valAt b (false :: true :: x) w := by
  have hinp_len : (false :: true :: x).length = n + 2 := by simp [hx]
  have hstep : ∀ (gs : List Gate), gatesValid (n + 2) gs →
      ∀ u < n + 2 + gs.length,
        (nandEval (compileNandList n gs) (false :: true :: x))[nandMapW n u]?.getD false =
          (evalWires gs (false :: true :: x))[u]?.getD false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _ u hu
      have hu' : u < n + 2 := by simpa using hu
      simp only [compileNandList_nil, nandEval, List.foldl_nil, evalWires_nil, nandMapW, hu', ↓reduceIte]
    | append_singleton gs g ih =>
      intro hval u hu
      have hval_gs : gatesValid (n + 2) gs := by
        intro idx hidx
        have hlt : idx < (gs ++ [g]).length := by simp; omega
        have h := hval idx hlt
        rw [List.getElem_append_left hidx] at h
        exact h
      have hval_g : g.2.1 < n + 2 + gs.length ∧ g.2.2 < n + 2 + gs.length := by
        have hlt : gs.length < (gs ++ [g]).length := by simp
        have h := hval gs.length hlt
        simpa using h
      rw [compileNandList_snoc, nandEval_append, evalWires_snoc]
      set W := nandEval (compileNandList n gs) (false :: true :: x)
      have hWlen : W.length = n + 2 + 11 * gs.length := by
        rw [nandEval_length, hinp_len, compileNandList_length]
      have hW0 : W[0]? = some false := by
        rw [nandEval_prefix _ _ (by rw [hinp_len]; omega)]; rfl
      have hW1 : W[1]? = some true := by
        rw [nandEval_prefix _ _ (by rw [hinp_len]; omega)]; rfl
      have hElen : (evalWires gs (false :: true :: x)).length = n + 2 + gs.length := by
        rw [evalWires_length, hinp_len]
      simp only [List.length_append, List.length_singleton] at hu
      rcases Nat.lt_or_ge u (n + 2 + gs.length) with hlt | hge
      · have hmap_lt : nandMapW n u < W.length := by rw [hWlen]; exact nandMapW_lt hlt
        rw [nandEval_prefix _ _ hmap_lt, List.getElem?_append_left (by omega)]
        exact ih hval_gs u hlt
      · obtain rfl : u = n + 2 + gs.length := by omega
        rw [List.getElem?_append_right (by omega), hElen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        have hmap : nandMapW n (n + 2 + gs.length) = n + 2 + 11 * gs.length + 10 := by
          unfold nandMapW
          rw [if_neg (by omega)]
          omega
        rw [hmap, nandEval_block n gs.length g W hWlen hW0 hW1
          (nandMapW_lt hval_g.1) (nandMapW_lt hval_g.2)]
        rw [ih hval_gs g.2.1 hval_g.1, ih hval_gs g.2.2 hval_g.2]
  exact hstep b.gates b.valid w hw

/- ### 8. Main theorem for `ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1.R1.H1` -/

theorem main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1.H1]
  intro solve hsolve
  obtain ⟨M⟩ := hsolve
  let tm := M.tm
  obtain ⟨Kt, dt, hKt⟩ := poly_eval_le_const_pow M.time
  obtain ⟨As, Bs, hStep⟩ := stepCost_linear tm
  -- Let `S = 3*a.length + 3*b.length + w.length + n + 3 ≥ 3`.
  -- `L = 12*a.length + 6*b.length + 3*w.length + 3*n + 3 ≤ 4 * S`.
  let C1 := Kt * 4 ^ dt
  let C2 := 5 + maxPush tm * C1
  let d := 2 * dt + 2
  let A := 11 * (4 + C1 * (As + Bs * C2))
  refine ⟨A, d, fun a b w n i => ?_⟩
  let S := 3 * a.length + 3 * b.length + w.length + n + 3
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  let prefBits : List Bool := delimit (bitEncode (a, b)) ++ bitEncode w
  have hprefLen : prefBits.length = 12 * a.length + 6 * b.length + 3 * w.length + 3 := by
    dsimp only [prefBits]
    rw [List.length_append, length_delimit, bitEncode_prod_len,
      bitEncode_list_bool_len, bitEncode_list_bool_len, bitEncode_list_bool_len]
    omega
  let L : ℕ := prefBits.length + 3 * n
  have hL_le : L ≤ 4 * S := by dsimp only [L, S]; omega
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  let T : ℕ := M.time.eval L
  let C : ℕ := L + maxPush tm * T + 1
  have hCpos : 0 < C := by dsimp only [C]; omega
  -- 1. Constants `cFalse = 0`, `cTrue = 1` directly from `false :: true :: x` in `Builder (n + 2)`
  let b0 := Builder.empty (n + 2)
  let cFalse : ℕ := 0
  let cTrue : ℕ := 1
  have hcF0 : cFalse < b0.next := by simp [b0, Builder.empty, Builder.next, cFalse]
  have hcT0 : cTrue < b0.next := by simp [b0, Builder.empty, Builder.next, cTrue]
  have hcF0_val : ∀ inp : List Bool, inp.length = n + 2 →
      inp[0]? = some false → valAt b0 inp cFalse = false := fun inp hinp h0 => by
    rw [valAt_input b0 hinp (by omega), h0]; rfl
  have hcT0_val : ∀ inp : List Bool, inp.length = n + 2 →
      inp[1]? = some true → valAt b0 inp cTrue = true := fun inp hinp h1 => by
    rw [valAt_input b0 hinp (by omega), h1]; rfl
  -- 2. Input wire list `inWires` of length `L`
  let prefWires : List ℕ := prefBits.map (fun bit => if bit then cTrue else cFalse)
  let xWires : List ℕ := (List.ofFn fun j : Fin n => [1, j.val + 2, 0]).flatten
  let inWires : List ℕ := prefWires ++ xWires
  have hxW := xWires_getElem n
  have hinLen : inWires.length = L := by
    dsimp only [inWires, prefWires, L]
    rw [List.length_append, List.length_map, hxW.1]
  have hinValid : ∀ u ∈ inWires, u < b0.next := by
    intro u hu
    rcases List.mem_append.mp hu with hp | hx
    · rw [List.mem_map] at hp
      rcases hp with ⟨bit, _, rfl⟩
      cases bit <;> simp [hcF0, hcT0]
    · rw [List.mem_flatten] at hx
      rcases hx with ⟨l, hl, hul⟩
      rw [List.mem_ofFn] at hl
      rcases hl with ⟨j, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hul
      rcases hul with rfl | rfl | rfl
      · exact hcT0
      · simp [b0, Builder.empty, Builder.next]
      · exact hcF0
  -- 3. Negate every wire in `inWires`
  let rNot := buildNotList b0 inWires hinValid
  let b3 := rNot.1.1
  let notWires := rNot.1.2
  let he3 := rNot.2.1
  have hcF3 : cFalse < b3.next := lt_of_lt_of_le hcF0 he3.next_le
  have hcT3 : cTrue < b3.next := lt_of_lt_of_le hcT0 he3.next_le
  -- Note: `buildSteps` needs `∀ inp, inp.length = n + 2 → valAt b3 inp cFalse = false` (unconditional!).
  -- So we add 2 constant gates (`fun _ _ => false`, `fun _ _ => true`) on `b3` to get unconditional constants!
  let rCF := b3.addGate (fun _ _ => false) 0 0 hcF3 hcF3
  let b4 := rCF.1
  let cF := rCF.2
  have he4 : Extends b3 b4 := b3.addGate_extends _ _ _ hcF3 hcF3
  have hcF4 : cF < b4.next := b3.addGate_lt _ _ _ hcF3 hcF3
  have h0lt4 : 0 < b4.next := lt_of_lt_of_le hcF3 he4.next_le
  let rCT := b4.addGate (fun _ _ => true) 0 0 h0lt4 h0lt4
  let b5 := rCT.1
  let cT := rCT.2
  have he5 : Extends b4 b5 := b4.addGate_extends _ _ _ h0lt4 h0lt4
  have he35 : Extends b3 b5 := he4.trans he5
  have he05 : Extends b0 b5 := he3.trans he35
  have hcF5 : cF < b5.next := lt_of_lt_of_le hcF4 he5.next_le
  have hcT5 : cT < b5.next := b4.addGate_lt _ _ _ h0lt4 h0lt4
  have hcF5_val : ∀ inp : List Bool, inp.length = n + 2 → valAt b5 inp cF = false := fun inp hinp => by
    rw [he5.valAt_eq hinp hcF4, b3.addGate_valAt _ _ _ hcF3 hcF3 hinp]
  have hcT5_val : ∀ inp : List Bool, inp.length = n + 2 → valAt b5 inp cT = true := fun inp hinp => by
    rw [b4.addGate_valAt _ _ _ h0lt4 h0lt4 hinp]
  -- 4. Build initial `CfgWires tm C`
  letI : DecidableEq tm.K := tm.kDecidableEq
  let cwInit : CfgWires tm C :=
    { lbl := fun ol => if ol = some tm.main then cT else cF
      var := fun v => if v = tm.initialState then cT else cF
      stk := fun k' j o =>
        if hk : k' = tm.k₀ then
          if hj : j.val < L then
            match hk ▸ o with
            | none => cF
            | some sym =>
              if M.inputAlphabet sym then inWires[j.val]?.getD 0 else notWires[j.val]?.getD 0
          else
            match o with
            | none => cT
            | some _ => cF
        else
          match o with
          | none => cT
          | some _ => cF }
  have hvInit : cwInit.valid tm b5 := by
    refine ⟨fun ol => by dsimp only [cwInit]; split_ifs <;> [exact hcT5; exact hcF5],
            fun v => by dsimp only [cwInit]; split_ifs <;> [exact hcT5; exact hcF5], ?_⟩
    intro k' j o _
    dsimp only [cwInit]
    split_ifs with hk hj
    · subst hk
      cases o with
      | none => exact hcF5
      | some sym =>
        dsimp only
        split_ifs
        · have hj' : j.val < inWires.length := by rw [hinLen]; exact hj
          rw [List.getElem?_eq_getElem hj', Option.getD_some]
          exact lt_of_lt_of_le (hinValid _ (List.getElem_mem hj')) he05.next_le
        · have hj' : j.val < notWires.length := by
            have hnlen : notWires.length = inWires.length := rNot.2.2.1
            rw [hnlen, hinLen]; exact hj
          rw [List.getElem?_eq_getElem hj', Option.getD_some]
          exact lt_of_lt_of_le (rNot.2.2.2.1 _ (List.getElem_mem hj')) he35.next_le
    · cases o <;> [exact hcT5; exact hcF5]
    · cases o <;> [exact hcT5; exact hcF5]
  -- 5. Run `T` freezing steps
  let rSim := buildSteps tm hCpos cF cT T b5 hcF5 hcT5 hcF5_val hcT5_val cwInit hvInit
  let bEnd := rSim.1.1
  let cwEnd := rSim.1.2
  let heEnd := rSim.2.1
  let hvEnd := rSim.2.2.1
  -- 6. Pick output wire for bit `i` of `solve ((a, b), w ++ x)`
  let outSym : tm.Γ tm.k₁ := M.outputAlphabet.invFun true
  let pos : ℕ := 3 * i + 1
  let outW : ℕ :=
    if hpos : pos < C then
      if hmem : outSym ∈ symFinset tm tm.k₁ then
        cwEnd.stk tm.k₁ ⟨pos, hpos⟩ (some outSym)
      else cF
    else cF
  have houtLt : outW < bEnd.next := by
    dsimp only [outW]
    split_ifs with hpos hmem
    · have ho : some outSym ∈ optSyms tm tm.k₁ := by
        simp only [optSyms, Finset.mem_insert, Finset.mem_image]
        right; exact ⟨outSym, hmem, rfl⟩
      exact hvEnd.2.2 tm.k₁ ⟨pos, hpos⟩ (some outSym) ho
    · exact lt_of_lt_of_le hcF5 heEnd.next_le
    · exact lt_of_lt_of_le hcF5 heEnd.next_le
  -- 7. Compile `bEnd` to `List (ℕ × ℕ) × ℕ`
  refine ⟨(compileNandList n bEnd.gates, nandMapW n outW), ?_, ?_⟩
  · -- Size bound: `(compileNandList n bEnd.gates).length ≤ A * S ^ d`
    rw [compileNandList_length]
    have hg3 : b3.gates.length ≤ L := by
      have := rNot.2.2.2.2.1
      simp only [b0, Builder.empty, List.length_nil, zero_add, hinLen] at this
      exact this
    have hg5 : b5.gates.length ≤ L + 2 := by
      have h4 : b4.gates.length = b3.gates.length + 1 := b3.addGate_len _ _ _ _ _
      have h5 : b5.gates.length = b4.gates.length + 1 := b4.addGate_len _ _ _ _ _
      omega
    have hgEnd : bEnd.gates.length ≤ L + 2 + T * stepCost tm C := by
      have hsim : bEnd.gates.length ≤ b5.gates.length + T * stepCost tm C := rSim.2.2.2.1
      omega
    have hT_le : T ≤ C1 * S ^ dt := by
      have h1 : T ≤ Kt * L ^ dt := hKt L hL1
      have h2 : L ^ dt ≤ (4 * S) ^ dt := Nat.pow_le_pow_left hL_le dt
      rw [mul_pow] at h2
      calc T ≤ Kt * (4 ^ dt * S ^ dt) := h1.trans (Nat.mul_le_mul_left Kt h2)
        _ = C1 * S ^ dt := by dsimp only [C1]; ring
    have hSdt : 1 ≤ S ^ dt := Nat.one_le_pow _ _ hS1
    have hC_le : C ≤ C2 * S ^ (dt + 1) := by
      have hL_pow : L ≤ 4 * S ^ (dt + 1) := by
        calc L ≤ 4 * S := hL_le
          _ = 4 * (S * 1) := by ring
          _ ≤ 4 * (S * S ^ dt) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left S hSdt)
          _ = 4 * S ^ (dt + 1) := by rw [pow_succ']
      have h1_pow : 1 ≤ S ^ (dt + 1) := Nat.one_le_pow _ _ hS1
      have hT_pow : T ≤ C1 * S ^ (dt + 1) := by
        calc T ≤ C1 * S ^ dt := hT_le
          _ ≤ C1 * S ^ (dt + 1) := Nat.mul_le_mul_left C1 (Nat.pow_le_pow_right hS1 (by omega))
      dsimp only [C, C2]
      calc L + maxPush tm * T + 1
          ≤ 4 * S ^ (dt + 1) + maxPush tm * (C1 * S ^ (dt + 1)) + S ^ (dt + 1) := by
            have := Nat.mul_le_mul_left (maxPush tm) hT_pow; omega
        _ = (5 + maxPush tm * C1) * S ^ (dt + 1) := by ring
    have hStep_le : stepCost tm C ≤ (As + Bs * C2) * S ^ (dt + 1) := by
      have h1 := hStep C
      have hAs : As ≤ As * S ^ (dt + 1) := Nat.le_mul_of_pos_right As (Nat.one_le_pow _ _ hS1)
      have hBs : Bs * C ≤ Bs * (C2 * S ^ (dt + 1)) := Nat.mul_le_mul_left Bs hC_le
      calc stepCost tm C ≤ As + Bs * C := h1
        _ ≤ As * S ^ (dt + 1) + Bs * (C2 * S ^ (dt + 1)) := Nat.add_le_add hAs hBs
        _ = (As + Bs * C2) * S ^ (dt + 1) := by ring
    have hTStep : T * stepCost tm C ≤ (C1 * (As + Bs * C2)) * S ^ d := by
      have hmul := Nat.mul_le_mul hT_le hStep_le
      have hpow : S ^ dt * S ^ (dt + 1) ≤ S ^ d := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right hS1 (by dsimp only [d]; omega)
      calc T * stepCost tm C
          ≤ (C1 * S ^ dt) * ((As + Bs * C2) * S ^ (dt + 1)) := hmul
        _ = (C1 * (As + Bs * C2)) * (S ^ dt * S ^ (dt + 1)) := by ring
        _ ≤ (C1 * (As + Bs * C2)) * S ^ d := Nat.mul_le_mul_left _ hpow
    have hL2_d : L + 2 ≤ 4 * S ^ d := by
      have hL2 : L + 2 ≤ 4 * S := by
        -- Wait: L = 12|a| + 6|b| + 3|w| + 3n + 3, 4*S = 12|a| + 12|b| + 4|w| + 4n + 12
        dsimp only [L, S]; omega
      have hSd1 : S ≤ S ^ d := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ d := Nat.pow_le_pow_right hS1 (by dsimp only [d]; omega)
      exact hL2.trans (Nat.mul_le_mul_left 4 hSd1)
    have hB_le : bEnd.gates.length ≤ (4 + C1 * (As + Bs * C2)) * S ^ d := by
      calc bEnd.gates.length ≤ L + 2 + T * stepCost tm C := hgEnd
        _ ≤ 4 * S ^ d + (C1 * (As + Bs * C2)) * S ^ d := Nat.add_le_add hL2_d hTStep
        _ = (4 + C1 * (As + Bs * C2)) * S ^ d := by ring
    calc 11 * bEnd.gates.length
        ≤ 11 * ((4 + C1 * (As + Bs * C2)) * S ^ d) := Nat.mul_le_mul_left 11 hB_le
      _ = A * S ^ d := by dsimp only [A]; ring
  · -- Evaluation correctness
    intro x hx
    change (nandEval (compileNandList n bEnd.gates) (false :: true :: x))[nandMapW n outW]?.getD false = _
    rw [compileNandList_eval bEnd x hx outW houtLt]
    let inp : List Bool := false :: true :: x
    have hinp : inp.length = n + 2 := by simp [inp, hx]
    let encIn : List Bool := bitEncode ((a, b), w ++ x)
    have hencEq : encIn = prefBits ++ bitEncode x := by
      change delimit (bitEncode (a, b)) ++ bitEncode (w ++ x) = _
      rw [bitEncode_list_bool_append, List.append_assoc]
    have hencLen : encIn.length = L := by
      rw [hencEq, List.length_append, bitEncode_list_bool_len, hx]
    have hinVal : ∀ j < L, valAt b0 inp (inWires[j]?.getD 0) = encIn[j]?.getD false := by
      intro j hj
      dsimp only [inWires]
      rw [hencEq]
      by_cases hjp : j < prefBits.length
      · have hjp' : j < prefWires.length := by simp [prefWires, hjp]
        rw [List.getElem?_append_left hjp', List.getElem?_append_left hjp]
        simp only [prefWires, List.getElem?_map, List.getElem?_eq_getElem hjp,
          Option.map_some, Option.getD_some]
        cases prefBits[j]
        · exact hcF0_val inp hinp rfl
        · exact hcT0_val inp hinp rfl
      · have hjp' : prefWires.length ≤ j := by simp [prefWires]; omega
        rw [List.getElem?_append_right hjp', List.getElem?_append_right (Nat.le_of_not_lt hjp)]
        have hlenp : prefWires.length = prefBits.length := List.length_map _
        rw [hlenp]
        have hj2 : j - prefBits.length < 3 * n := by dsimp only [L] at hj; omega
        exact hxW.2 x hx b0 (j - prefBits.length) hj2
    let initCfg : tm.Cfg := initList tm (List.map M.inputAlphabet.invFun encIn)
    have hrInit : Represents tm b5 inp cwInit initCfg := by
      refine ⟨?_, ?_, ?_⟩
      · intro ol
        dsimp only [cwInit, initCfg, initList]
        split_ifs with h
        · rw [hcT5_val inp hinp]; simp [h]
        · rw [hcF5_val inp hinp]; simp [Ne.symm h]
      · intro v'
        dsimp only [cwInit, initCfg, initList]
        split_ifs with h
        · rw [hcT5_val inp hinp]; simp [h]
        · rw [hcF5_val inp hinp]; simp [Ne.symm h]
      · intro k' j o _
        by_cases hk : k' = tm.k₀
        · subst hk
          have hstk0 : initCfg.stk tm.k₀ = List.map M.inputAlphabet.invFun encIn := by
            simp [initCfg, initList]
          rw [hstk0]
          dsimp only [cwInit]
          simp only [↓reduceDIte]
          by_cases hj : j.val < L
          · simp only [hj, ↓reduceDIte]
            have hget : (List.map M.inputAlphabet.invFun encIn)[j.val]? =
                some (M.inputAlphabet.invFun (encIn[j.val]?.getD false)) := by
              have hj' : j.val < encIn.length := by rw [hencLen]; exact hj
              rw [List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
            rw [hget]
            cases o with
            | none => rw [hcF5_val inp hinp]; rfl
            | some sym =>
              dsimp only
              have hinv_iff : (M.inputAlphabet.invFun (encIn[j.val]?.getD false) = sym) ↔
                  (encIn[j.val]?.getD false = M.inputAlphabet sym) :=
                M.inputAlphabet.symm_apply_eq
              split_ifs with hsym
              · have hj' : j.val < inWires.length := by rw [hinLen]; exact hj
                have hmem : inWires[j.val]?.getD 0 ∈ inWires := by
                  rw [List.getElem?_eq_getElem hj', Option.getD_some]; exact List.getElem_mem hj'
                rw [he05.valAt_eq hinp (hinValid _ hmem), hinVal j.val hj]
                apply Bool.eq_iff_iff.mpr
                rw [decide_eq_true_eq, Option.some.injEq, hinv_iff, hsym]
              · have hj' : j.val < inWires.length := by rw [hinLen]; exact hj
                have hj'' : j.val < notWires.length := by
                  rw [show notWires.length = inWires.length from rNot.2.2.1, hinLen]; exact hj
                have hmem : notWires[j.val]?.getD 0 ∈ notWires := by
                  rw [List.getElem?_eq_getElem hj'', Option.getD_some]; exact List.getElem_mem hj''
                rw [he35.valAt_eq hinp (rNot.2.2.2.1 _ hmem),
                  rNot.2.2.2.2.2 inp j.val hinp hj', hinVal j.val hj]
                have hsymF : M.inputAlphabet sym = false := Bool.eq_false_iff.mpr hsym
                apply Bool.eq_iff_iff.mpr
                rw [decide_eq_true_eq, Option.some.injEq, hinv_iff, hsymF]
                cases encIn[j.val]?.getD false <;> simp
          · simp only [hj, ↓reduceDIte]
            have hnone : (List.map M.inputAlphabet.invFun encIn)[j.val]? = none :=
              List.getElem?_eq_none (by rw [List.length_map, hencLen]; omega)
            rw [hnone]
            cases o <;> simp [hcT5_val inp hinp, hcF5_val inp hinp]
        · dsimp only [cwInit]
          simp only [hk, ↓reduceDIte]
          have hstkn : initCfg.stk k' = [] := by simp [initCfg, initList, hk]
          rw [hstkn]
          cases o <;> simp [hcT5_val inp hinp, hcF5_val inp hinp]
    have hclosedInit : StackClosed tm initCfg.stk := stackClosed_initList tm _
    have hlenInit : ∀ k', (initCfg.stk k').length + maxPush tm * T ≤ C := fun k' => by
      by_cases hk : k' = tm.k₀
      · subst hk
        have hstk0 : initCfg.stk tm.k₀ = List.map M.inputAlphabet.invFun encIn := by
          simp [initCfg, initList]
        rw [hstk0, List.length_map, hencLen]; dsimp only [C]; omega
      · have hstkn : initCfg.stk k' = [] := by simp [initCfg, initList, hk]
        rw [hstkn]; simp only [List.length_nil, zero_add]; dsimp only [C]; omega
    have hrEnd := rSim.2.2.2.2 inp initCfg hinp hrInit hclosedInit hlenInit
    have hrun := M.outputsFun ((a, b), w ++ x)
    have hT_eq : M.time.eval encIn.length = T := by rw [hencLen]
    have hsteps_le : hrun.steps ≤ T := hT_eq ▸ hrun.steps_le_m
    let res := solve ((a, b), w ++ x)
    have hfrozen : (frozenStep tm)^[T] initCfg =
        haltList tm (List.map M.outputAlphabet.invFun (bitEncode res)) :=
      frozenStep_matches_evals tm hrun.steps T hsteps_le initCfg _ rfl hrun.evals_in_steps
    rw [hfrozen] at hrEnd
    have hclosedEnd : StackClosed tm
        (haltList tm (List.map M.outputAlphabet.invFun (bitEncode res))).stk := by
      rw [← hfrozen]
      exact frozenStep_iter_stackClosed tm T initCfg hclosedInit
    have hlenEnd : ((haltList tm (List.map M.outputAlphabet.invFun (bitEncode res))).stk tm.k₁).length ≤ C := by
      rw [← hfrozen]
      exact (frozenStep_iter_len_le tm T initCfg tm.k₁).trans (hlenInit tm.k₁)
    have hstk1 : (haltList tm (List.map M.outputAlphabet.invFun (bitEncode res))).stk tm.k₁ =
        List.map M.outputAlphabet.invFun (bitEncode res) := by
      simp [haltList]
    have hres_len : 3 * res.length ≤ C := by
      rw [hstk1, List.length_map, bitEncode_list_bool_len] at hlenEnd
      exact hlenEnd
    change valAt bEnd inp outW = res[i]?.getD false
    dsimp only [outW]
    split_ifs with hpos hmem
    · have ho : some outSym ∈ optSyms tm tm.k₁ := by
        simp only [optSyms, Finset.mem_insert, Finset.mem_image]
        right; exact ⟨outSym, hmem, rfl⟩
      rw [hrEnd.2.2 tm.k₁ ⟨pos, hpos⟩ (some outSym) ho, hstk1, List.getElem?_map,
        bitEncode_list_bool_getElem?_mid]
      cases hri : res[i]? with
      | none => rfl
      | some bit =>
        simp only [Option.map_some, Option.some.injEq, Option.getD_some]
        have hinj : (M.outputAlphabet.invFun bit = outSym) ↔ (bit = true) := by
          dsimp only [outSym]
          exact M.outputAlphabet.symm.injective.eq_iff
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, hinj]
    · rw [heEnd.valAt_eq hinp hcF5, hcF5_val inp hinp]
      cases hri : res[i]? with
      | none => rfl
      | some bit =>
        cases bit with
        | false => rfl
        | true =>
          exfalso
          apply hmem
          have hget : (List.map M.outputAlphabet.invFun (bitEncode res))[pos]? = some outSym := by
            rw [List.getElem?_map, bitEncode_list_bool_getElem?_mid, hri]; rfl
          have hmem_stk : outSym ∈ (haltList tm (List.map M.outputAlphabet.invFun (bitEncode res))).stk tm.k₁ := by
            rw [hstk1]
            exact List.mem_of_getElem? hget
          exact hclosedEnd tm.k₁ outSym hmem_stk
    · rw [heEnd.valAt_eq hinp hcF5, hcF5_val inp hinp]
      have hge : res.length ≤ i := by dsimp only [pos] at hpos; omega
      rw [List.getElem?_eq_none hge]
      rfl

end OMA.R4H1CircuitSim

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.R4H1CircuitSim.main
