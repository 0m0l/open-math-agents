-- Credit: @longvvy
import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-!
Finite refutation certificate for `Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1`.
-/

namespace Erdos64R3H3H2H1

open SimpleGraph

/- ### Cycle copy helper -/

private theorem fin_sub_one {N : ℕ} (hN : 2 ≤ N) (a b : Fin N) :
    (a - b).val = 1 ↔ (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = N)) := by
  rcases le_or_gt b a with h | h
  · have e := Fin.coe_sub_iff_le.2 h
    have h2 : b.val ≤ a.val := h
    omega
  · have e := Fin.coe_sub_iff_lt.2 h
    have h2 : a.val < b.val := h
    have := b.isLt
    omega

private theorem cycle_copy_of_fun {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : ℕ → V)
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hstep : ∀ k, k + 1 < n → G.Adj (f k) (f (k + 1)))
    (hclose : G.Adj (f (n - 1)) (f 0)) :
    cycleGraph n ⊑ G := by
  refine ⟨⟨⟨fun k : Fin n => f k.val, ?_⟩, ?_⟩⟩
  · intro a b hab
    rw [cycleGraph_adj'] at hab
    have hN : 2 ≤ n := by omega
    rcases hab with h | h
    · rw [fin_sub_one hN] at h
      have hb := b.isLt
      rcases h with h1 | ⟨h1, h2⟩
      · have e := hstep b.val (by omega)
        rw [h1] at e
        exact e.symm
      · have hb' : b.val = n - 1 := by omega
        have e : G.Adj (f b.val) (f a.val) := by rw [h1, hb']; exact hclose
        exact e.symm
    · rw [fin_sub_one hN] at h
      have ha := a.isLt
      rcases h with h1 | ⟨h1, h2⟩
      · have e := hstep a.val (by omega)
        rw [h1] at e
        exact e
      · have ha' : a.val = n - 1 := by omega
        rw [h1, ha']
        exact hclose
  · intro a b hab
    exact Fin.ext (hinj a.val a.isLt b.val b.isLt hab)

private theorem cycle_of_list {V : Type*} {G : SimpleGraph V} (L : List V)
    (hlen : 3 ≤ L.length) (hnodup : L.Nodup)
    (hchain : L.IsChain G.Adj)
    (hclose : ∀ hne : L ≠ [], G.Adj (L.getLast hne) (L.head hne)) :
    cycleGraph L.length ⊑ G := by
  have hne : L ≠ [] := by intro h; simp [h] at hlen
  let dflt : V := L.head hne
  refine cycle_copy_of_fun hlen (fun i => (L[i]?).getD dflt) ?_ ?_ ?_
  · intro i hi j hj hij
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] at hij
    exact (hnodup.getElem_inj_iff (i := i) (j := j) (hi := hi) (hj := hj)).mp hij
  · intro k hk
    have hk0 : k < L.length := by omega
    simp only [List.getElem?_eq_getElem hk0, List.getElem?_eq_getElem hk, Option.getD_some]
    exact (List.isChain_iff_getElem.mp hchain) k hk
  · have h0 : 0 < L.length := by omega
    have h1 : L.length - 1 < L.length := by omega
    simp only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h0, Option.getD_some]
    have hlast : L[L.length - 1] = L.getLast hne := (List.getLast_eq_getElem hne).symm
    have hhead : L[0] = L.head hne := (List.head_eq_getElem hne).symm
    rw [hlast, hhead]
    exact hclose hne

/- ### Fast bitmask verifier (stride 32, up to 21 vertices) -/

def hasEdge (m u v : ℕ) : Bool := ((m >>> (32 * u + v)) &&& 1) == 1

def addEdge (m u v : ℕ) : ℕ :=
  m ||| (1 <<< (32 * u + v)) ||| (1 <<< (32 * v + u))

def row (m u : ℕ) : ℕ := (m >>> (32 * u)) &&& 0x1fffff

def satMask : ℕ := 0x77

def pop7 (y : ℕ) : ℕ :=
  let y := y - ((y >>> 1) &&& 0x55)
  let y := (y &&& 0x33) + ((y >>> 2) &&& 0x33)
  (y + (y >>> 4)) &&& 0x0f

def pop21 (x : ℕ) : ℕ :=
  pop7 (x &&& 0x7f) + pop7 ((x >>> 7) &&& 0x7f) + pop7 ((x >>> 14) &&& 0x7f)

def popAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (x &&& 1) + popAux k (x >>> 1)

def rowDeg (m u : ℕ) : ℕ := pop21 (row m u)

def existsNbDeg4 (adj rv : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => ((((rv >>> k) &&& 1) == 1) && Nat.ble 4 (rowDeg adj k)) || existsNbDeg4 adj rv k

def hasDeg4 (adj n v : ℕ) : Bool :=
  Nat.ble 3 (rowDeg adj v) && existsNbDeg4 adj (row adj v) n

def hasC4Aux (adj ru v rv : ℕ) : ℕ → Bool
  | 0 => false
  | x + 1 =>
    ((!(x == v)) && (((ru >>> x) &&& 1) == 1) &&
      ((row adj x &&& rv &&& (0x1fffff ^^^ (1 <<< x))) != 0)) ||
    hasC4Aux adj ru v rv x

def hasC4 (adj n u v : ℕ) : Bool :=
  hasC4Aux adj (row adj u) v (row adj v &&& (0x1fffff ^^^ (1 <<< u))) n

def autoBlocked (adj forb n u v : ℕ) : Bool :=
  (u == v) || hasEdge forb u v || (((satMask >>> v) &&& 1) == 1) ||
  hasDeg4 adj n v || hasC4 adj n u v

def checkCycleLoop (adj n u : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, cur, _, bs =>
    if hasEdge adj cur u then some bs else none
  | k + 1, cur, seen, bs =>
    let w := bs &&& 31
    let bs' := bs >>> 5
    if Nat.blt w n && (((seen >>> w) &&& 1) == 0) && hasEdge adj cur w then
      checkCycleLoop adj n u k w (seen ||| (1 <<< w)) bs'
    else none

def checkCycle (adj n u v k bs : ℕ) : Option ℕ :=
  checkCycleLoop adj n u k v ((1 <<< u) ||| (1 <<< v)) bs

def scanVerts (adj forb n u : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Option (ℕ × ℕ × List ℕ)
  | 0, _, curForb, bs, revCands => some (curForb, bs, revCands.reverse)
  | rem + 1, v, curForb, bs, revCands =>
    if hasEdge adj u v || autoBlocked adj forb n u v then
      scanVerts adj forb n u rem (v + 1) curForb bs revCands
    else
      let tag := bs &&& 3
      let bs1 := bs >>> 2
      if tag == 0 then
        scanVerts adj forb n u rem (v + 1) curForb bs1 (v :: revCands)
      else if tag == 1 then
        match checkCycle adj n u v 6 bs1 with
        | none => none
        | some bs2 => scanVerts adj forb n u rem (v + 1) (addEdge curForb u v) bs2 revCands
      else if tag == 2 then
        match checkCycle adj n u v 14 bs1 with
        | none => none
        | some bs2 => scanVerts adj forb n u rem (v + 1) (addEdge curForb u v) bs2 revCands
      else none

def verifyBranches (n adj u du : ℕ) (step : ℕ → ℕ → ℕ → ℕ → Option ℕ) :
    List ℕ → ℕ → ℕ → Option ℕ
  | [], curForb, bs =>
    if Nat.blt n 21 then step (n + 1) (addEdge adj u n) curForb bs else none
  | v :: rest, curForb, bs =>
    match step n (addEdge adj u v) curForb bs with
    | none => none
    | some bs' =>
      let curForb' := addEdge curForb u v
      if Nat.blt (du + rest.length + (21 - n)) 3 then some bs'
      else verifyBranches n adj u du step rest curForb' bs'

def verifyStream (done : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _, _ => none
  | fuel + 1, n, adj, forb, bs =>
    if done n adj forb then some bs
    else
      let u := bs &&& 31
      let bs0 := bs >>> 5
      if Nat.blt u n && (((satMask >>> u) &&& 1) == 0) then
        let du := rowDeg adj u
        if Nat.blt du 3 then
          match scanVerts adj forb n u n 0 forb bs0 [] with
          | none => none
          | some (forb2, bs1, cands) =>
            if Nat.blt (du + cands.length + (21 - n)) 3 then some bs1
            else verifyBranches n adj u du (verifyStream done fuel) cands forb2 bs1
        else none
      else none

def doneEmpty (_ _ _ : ℕ) : Bool := false

def initEdges : List (ℕ × ℕ) :=
  [(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,3),(7,5),(8,6),(9,5),(10,2),(11,6),(12,4)]

def initAdj : ℕ := 0x10000000400000000400000020000000400000002800000902000002810000100a00000094000004090000005000000024
def initForb : ℕ := 0x80000000000000020000000000000000000000000000000000000000000000000000000000
def adjA : ℕ := 0x10000000400000000400000020000000c00000012800000902000002810000100a00000094000004090000005000000024
def forbA : ℕ := 0x80000000000000020000000000000000000000000000000000000000000000000000000000
def adjB : ℕ := 0x8000000010000000400000000400000020000000400000202800000902000002810000100a00000094000004090000005000000024
def forbB : ℕ := 0x8000000000000000800000008000000b0000000000000000000000000000000000000000000000000000000000

/- ### Bitmask arithmetic lemmas -/

private lemma and_one_beq_one (n : ℕ) : ((n &&& 1) == 1) = ((n &&& 1) != 0) := by
  rw [Nat.and_one_is_mod]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  interval_cases (n % 2) <;> rfl

private lemma and_one_beq_zero (n : ℕ) : ((n &&& 1) == 0) = !((n &&& 1) != 0) := by
  rw [Nat.and_one_is_mod]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  interval_cases (n % 2) <;> rfl

private lemma bit1_eq_testBit (x k : ℕ) :
    (((x >>> k) &&& 1) == 1) = x.testBit k := by
  rw [Nat.testBit, Nat.and_comm 1, and_one_beq_one]

private lemma bit0_eq_not_testBit (x k : ℕ) :
    (((x >>> k) &&& 1) == 0) = !(x.testBit k) := by
  rw [Nat.testBit, Nat.and_comm 1, and_one_beq_zero]

private lemma hasEdge_eq_testBit (m u v : ℕ) :
    hasEdge m u v = m.testBit (32 * u + v) :=
  bit1_eq_testBit m (32 * u + v)

private lemma testBit_one_shiftLeft (a b : ℕ) :
    (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma hasEdge_addEdge {m u v i j : ℕ}
    (hu : u < 21) (hv : v < 21) (hj : j < 21) :
    hasEdge (addEdge m u v) i j =
      (hasEdge m i j || (decide (i = u) && decide (j = v)) || (decide (i = v) && decide (j = u))) := by
  simp only [hasEdge_eq_testBit, addEdge, Nat.testBit_or, testBit_one_shiftLeft]
  have h1 : decide (32 * u + v = 32 * i + j) = (decide (i = u) && decide (j = v)) := by
    by_cases hiu : i = u <;> by_cases hjv : j = v <;> simp [hiu, hjv] <;> omega
  have h2 : decide (32 * v + u = 32 * i + j) = (decide (i = v) && decide (j = u)) := by
    by_cases hiv : i = v <;> by_cases hju : j = u <;> simp [hiv, hju] <;> omega
  rw [h1, h2]

private lemma testBit_row (m u j : ℕ) (hj : j < 21) :
    (row m u).testBit j = hasEdge m u j := by
  rw [hasEdge_eq_testBit]
  simp only [row, Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : (0x1fffff : ℕ).testBit j = true := by
    rw [show (0x1fffff : ℕ) = 2 ^ 21 - 1 by decide, Nat.testBit_two_pow_sub_one]
    simp [hj]
  rw [hmask, Bool.and_true]

private lemma testBit_row_ge (m u j : ℕ) (hj : 21 ≤ j) :
    (row m u).testBit j = false := by
  simp only [row, Nat.testBit_and]
  have hmask : (0x1fffff : ℕ).testBit j = false := by
    rw [show (0x1fffff : ℕ) = 2 ^ 21 - 1 by decide, Nat.testBit_two_pow_sub_one]
    simp [Nat.not_lt.mpr hj]
  rw [hmask, Bool.and_false]

private lemma exists_testBit_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    ∃ y, m.testBit y = true := by
  by_contra h
  push Not at h
  apply hm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  exact Bool.eq_false_iff.mpr (h i)

private lemma popAux_eq : ∀ (k x : ℕ),
    popAux k x = ((Finset.range k).filter (fun i => x.testBit i)).card
  | 0, _ => by simp [popAux]
  | k + 1, x => by
    rw [popAux, popAux_eq k (x >>> 1)]
    have hshift :
        ((Finset.range k).filter (fun i => (x >>> 1).testBit i)).card =
        (((Finset.range (k + 1)).filter (fun i => x.testBit i)).erase 0).card := by
      refine Finset.card_bij (fun i _ => i + 1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_shiftRight] at hi
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        have h2 : x.testBit (1 + i) = true := hi.2
        rw [Nat.add_comm] at h2
        exact ⟨Nat.succ_ne_zero i, by omega, h2⟩
      · intro a _ b _ hab; omega
      · intro b hb
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hb
        refine ⟨b - 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_shiftRight]
        refine ⟨by omega, ?_⟩
        have hb' : 1 + (b - 1) = b := by omega
        rw [hb']; exact hb.2.2
    rw [hshift]
    have hbit0 : (x &&& 1) = if x.testBit 0 then 1 else 0 := by
      rw [Nat.and_one_is_mod, Nat.testBit_zero]
      by_cases h : x % 2 = 1
      · simp [h]
      · have h0 : x % 2 = 0 := by omega
        simp [h0]
    rw [hbit0]
    by_cases hx : x.testBit 0 = true
    · have hmem : 0 ∈ (Finset.range (k + 1)).filter (fun i => x.testBit i) := by
        simp [hx]
      rw [if_pos hx, Nat.add_comm, Finset.card_erase_add_one hmem]
    · have hmem : 0 ∉ (Finset.range (k + 1)).filter (fun i => x.testBit i) := by
        simp [hx]
      rw [if_neg hx, zero_add, Finset.erase_eq_of_notMem hmem]

private lemma popAux_add : ∀ (a b x : ℕ),
    popAux (a + b) x = popAux a x + popAux b (x >>> a)
  | 0, b, x => by simp [popAux]
  | a + 1, b, x => by
    rw [Nat.succ_add, popAux, popAux, popAux_add a b (x >>> 1), Nat.add_assoc,
      ← Nat.shiftRight_add, Nat.add_comm 1 a]

private lemma popAux_and_mask (k x : ℕ) :
    popAux k (x &&& (2 ^ k - 1)) = popAux k x := by
  rw [popAux_eq, popAux_eq]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  constructor
  · rintro ⟨hi, h⟩; simp [hi] at h; exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩; simp [hi, h]

private lemma pop7_eq_popAux (y : ℕ) (hy : y < 128) : pop7 y = popAux 7 y := by
  have h : ∀ z : Fin 128, pop7 z.1 = popAux 7 z.1 := by decide
  exact h ⟨y, hy⟩

private lemma pop21_eq_popAux (x : ℕ) : pop21 x = popAux 21 x := by
  have hmask : (0x7f : ℕ) = 2 ^ 7 - 1 := by decide
  have hlt : ∀ z : ℕ, z &&& 0x7f < 128 := fun z => by
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt z (by decide)
  rw [pop21, pop7_eq_popAux _ (hlt _), pop7_eq_popAux _ (hlt _), pop7_eq_popAux _ (hlt _)]
  rw [hmask, popAux_and_mask 7, popAux_and_mask 7, popAux_and_mask 7]
  have h14 : popAux 14 x = popAux 7 x + popAux 7 (x >>> 7) := popAux_add 7 7 x
  have h21 : popAux 21 x = popAux 14 x + popAux 7 (x >>> 14) := popAux_add 14 7 x
  omega

private lemma rowDeg_eq_range21 (m u : ℕ) :
    rowDeg m u = ((Finset.range 21).filter (fun j => hasEdge m u j)).card := by
  rw [rowDeg, pop21_eq_popAux, popAux_eq]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hb⟩; exact ⟨hj, by rwa [testBit_row m u j hj] at hb⟩
  · rintro ⟨hj, hb⟩; exact ⟨hj, by rwa [testBit_row m u j hj]⟩

/- ### Graph context and ValidState -/

structure Ctx {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Prop where
  card_le : Fintype.card V ≤ 21
  deg_min : ∀ v, 2 ≤ G.degree v
  deg_ord : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v
  deg_a : G.degree a ≤ 2
  deg_b : G.degree b ≤ 2
  deg_nb : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3
  no_44 : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False
  no_dyadic : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

structure Emb {V : Type*} (G : SimpleGraph V) (a b : V) (n adj forb : ℕ) (f : ℕ → V) : Prop where
  f0 : f 0 = a
  f1 : f 1 = b
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  adj_ok : ∀ i < n, ∀ j < n, hasEdge adj i j = true → G.Adj (f i) (f j)
  forb_ok : ∀ i < n, ∀ j < n, hasEdge forb i j = true → ¬ G.Adj (f i) (f j)

structure ValidState {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (n adj forb : ℕ) : Prop where
  hn_lo : 13 ≤ n
  hn_hi : n ≤ 21
  adj_symm : ∀ i < 21, ∀ j < 21, hasEdge adj i j = hasEdge adj j i
  adj_irrefl : ∀ i < 21, hasEdge adj i i = false
  adj_lt : ∀ i < 21, ∀ j < 21, hasEdge adj i j = true → i < n ∧ j < n
  forb_lt : ∀ i < 21, ∀ j < 21, hasEdge forb i j = true → i < n ∧ j < n
  init_sub : ∀ i < 13, ∀ j < 13, hasEdge initAdj i j = true → hasEdge adj i j = true
  exists_emb : ∃ f, Emb G a b n adj forb f

private lemma rowDeg_eq_range_n {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {n adj forb : ℕ} (hs : ValidState G a b n adj forb) (u : ℕ) (hu : u < n) :
    rowDeg adj u = ((Finset.range n).filter (fun j => hasEdge adj u j)).card := by
  have hhi := hs.hn_hi
  rw [rowDeg_eq_range21]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj21, he⟩
    exact ⟨(hs.adj_lt u (by omega) j hj21 he).2, he⟩
  · rintro ⟨hjn, he⟩
    exact ⟨by omega, he⟩

private lemma rowDeg_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {u : ℕ} (hu : u < n) :
    rowDeg adj u ≤ G.degree (f u) := by
  rw [rowDeg_eq_range_n hs u hu, SimpleGraph.degree]
  let S := (Finset.range n).filter (fun j => hasEdge adj u j)
  have hcard : S.card = (S.image f).card := by
    symm
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    exact hf.inj i hi.1 j hj.1 hij
  rw [hcard]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
  simp only [S, Finset.mem_filter, Finset.mem_range] at hj
  exact (SimpleGraph.mem_neighborFinset G (f u) (f j)).mpr (hf.adj_ok u hu j hj.1 hj.2)

private lemma rowDeg_add_one_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {u v : ℕ} (hu : u < n) (hv : v < n)
    (hnot : hasEdge adj u v = false) (huv : G.Adj (f u) (f v)) :
    rowDeg adj v + 1 ≤ G.degree (f v) := by
  have hhi := hs.hn_hi
  have hnot' : hasEdge adj v u = false := by
    rw [hs.adj_symm v (by omega) u (by omega)]; exact hnot
  let S := (Finset.range n).filter (fun j => hasEdge adj v j)
  have hu_notin : u ∉ S := by simp [S, hnot']
  have hsub : (insert u S).image f ⊆ G.neighborFinset (f v) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact huv.symm
    · simp only [S, Finset.mem_filter, Finset.mem_range] at hjS
      exact hf.adj_ok v hv j hjS.1 hjS.2
  have hinj : Set.InjOn f (insert u S : Finset ℕ) := by
    intro i hi j hj hij
    have hi' : i < n := by
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact hu
      · exact Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
    have hj' : j < n := by
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact hu
      · exact Finset.mem_range.mp (Finset.mem_filter.mp hjS).1
    exact hf.inj i hi' j hj' hij
  have hcard : S.card + 1 ≤ G.degree (f v) := by
    rw [SimpleGraph.degree, ← Finset.card_insert_of_notMem hu_notin, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hS : rowDeg adj v = S.card := rowDeg_eq_range_n hs v hv
  omega

private lemma state_addEdge_adj {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {u v : ℕ} (hu : u < n) (hv : v < n) (huv : G.Adj (f u) (f v)) :
    ValidState G a b n (addEdge adj u v) forb ∧ Emb G a b n (addEdge adj u v) forb f := by
  have hhi := hs.hn_hi
  have hne : u ≠ v := by rintro rfl; exact huv.ne rfl
  have hu21 : u < 21 := by omega
  have hv21 : v < 21 := by omega
  have hf' : Emb G a b n (addEdge adj u v) forb f := {
    f0 := hf.f0
    f1 := hf.f1
    inj := hf.inj
    adj_ok := fun i hi j hj he => by
      rw [hasEdge_addEdge hu21 hv21 (by omega)] at he
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      rcases he with (he | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact hf.adj_ok i hi j hj he
      · exact huv
      · exact huv.symm
    forb_ok := hf.forb_ok
  }
  refine ⟨{
    hn_lo := hs.hn_lo
    hn_hi := hs.hn_hi
    adj_symm := fun i hi j hj => by
      rw [hasEdge_addEdge hu21 hv21 hj, hasEdge_addEdge hu21 hv21 hi, hs.adj_symm i hi j hj]
      by_cases hiu : i = u <;> by_cases hjv : j = v <;>
        by_cases hiv : i = v <;> by_cases hju : j = u <;> simp [hiu, hjv, hiv, hju]
    adj_irrefl := fun i hi => by
      rw [hasEdge_addEdge hu21 hv21 hi, hs.adj_irrefl i hi]
      by_cases hiu : i = u <;> by_cases hiv : i = v <;> simp [hiu, hiv] <;> omega
    adj_lt := fun i hi j hj he => by
      rw [hasEdge_addEdge hu21 hv21 hj] at he
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      rcases he with (he | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact hs.adj_lt i hi j hj he
      · exact ⟨hu, hv⟩
      · exact ⟨hv, hu⟩
    forb_lt := hs.forb_lt
    init_sub := fun i hi j hj he => by
      rw [hasEdge_addEdge hu21 hv21 (by omega), hs.init_sub i hi j hj he]
      simp
    exists_emb := ⟨f, hf'⟩
  }, hf'⟩

private lemma state_addEdge_forb {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {u v : ℕ} (hu : u < n) (hv : v < n) (huv : ¬ G.Adj (f u) (f v)) :
    ValidState G a b n adj (addEdge forb u v) ∧ Emb G a b n adj (addEdge forb u v) f := by
  have hhi := hs.hn_hi
  have hu21 : u < 21 := by omega
  have hv21 : v < 21 := by omega
  have hf' : Emb G a b n adj (addEdge forb u v) f := {
    f0 := hf.f0
    f1 := hf.f1
    inj := hf.inj
    adj_ok := hf.adj_ok
    forb_ok := fun i hi j hj he => by
      rw [hasEdge_addEdge hu21 hv21 (by omega)] at he
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      rcases he with (he | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact hf.forb_ok i hi j hj he
      · exact huv
      · exact fun h => huv h.symm
  }
  refine ⟨{
    hn_lo := hs.hn_lo
    hn_hi := hs.hn_hi
    adj_symm := hs.adj_symm
    adj_irrefl := hs.adj_irrefl
    adj_lt := hs.adj_lt
    forb_lt := fun i hi j hj he => by
      rw [hasEdge_addEdge hu21 hv21 hj] at he
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      rcases he with (he | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact hs.forb_lt i hi j hj he
      · exact ⟨hu, hv⟩
      · exact ⟨hv, hu⟩
    init_sub := hs.init_sub
    exists_emb := ⟨f, hf'⟩
  }, hf'⟩

private lemma state_addFresh {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {u : ℕ} (hu : u < n) (hn21 : n < 21) {x : V}
    (hx_fresh : ∀ i < n, f i ≠ x) (hx_adj : G.Adj (f u) x) :
    ValidState G a b (n + 1) (addEdge adj u n) forb := by
  have hlo := hs.hn_lo
  let f' : ℕ → V := fun i => if i = n then x else f i
  have hu21 : u < 21 := by omega
  have hn_lt21 : n < 21 := hn21
  have hne_un : u ≠ n := by omega
  have hf' : Emb G a b (n + 1) (addEdge adj u n) forb f' := {
    f0 := by simp [f', show (0 : ℕ) ≠ n by omega, hf.f0]
    f1 := by simp [f', show (1 : ℕ) ≠ n by omega, hf.f1]
    inj := fun i hi j hj hij => by
      by_cases hin : i = n <;> by_cases hjn : j = n
      · omega
      · simp only [f', if_pos hin, if_neg hjn] at hij
        exact False.elim (hx_fresh j (by omega) hij.symm)
      · simp only [f', if_neg hin, if_pos hjn] at hij
        exact False.elim (hx_fresh i (by omega) hij)
      · simp only [f', if_neg hin, if_neg hjn] at hij
        exact hf.inj i (by omega) j (by omega) hij
    adj_ok := fun i hi j hj he => by
      rw [hasEdge_addEdge hu21 hn_lt21 (by omega)] at he
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      rcases he with (he | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · have hlt := hs.adj_lt i (by omega) j (by omega) he
        simp only [f', if_neg (show i ≠ n by omega), if_neg (show j ≠ n by omega)]
        exact hf.adj_ok i hlt.1 j hlt.2 he
      · simp only [f', if_neg hne_un, if_pos rfl]
        exact hx_adj
      · simp only [f', if_pos rfl, if_neg hne_un]
        exact hx_adj.symm
    forb_ok := fun i hi j hj he => by
      have hlt := hs.forb_lt i (by omega) j (by omega) he
      simp only [f', if_neg (show i ≠ n by omega), if_neg (show j ≠ n by omega)]
      exact hf.forb_ok i hlt.1 j hlt.2 he
  }
  exact {
    hn_lo := by omega
    hn_hi := by omega
    adj_symm := fun i hi j hj => by
      rw [hasEdge_addEdge hu21 hn_lt21 hj, hasEdge_addEdge hu21 hn_lt21 hi, hs.adj_symm i hi j hj]
      by_cases hiu : i = u <;> by_cases hjn : j = n <;>
        by_cases hin : i = n <;> by_cases hju : j = u <;> simp [hiu, hjn, hin, hju]
    adj_irrefl := fun i hi => by
      rw [hasEdge_addEdge hu21 hn_lt21 hi, hs.adj_irrefl i hi]
      by_cases hiu : i = u <;> by_cases hin : i = n <;> simp [hiu, hin] <;> omega
    adj_lt := fun i hi j hj he => by
      rw [hasEdge_addEdge hu21 hn_lt21 hj] at he
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      rcases he with (he | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · have hlt := hs.adj_lt i hi j hj he; omega
      · omega
      · omega
    forb_lt := fun i hi j hj he => by
      have hlt := hs.forb_lt i hi j hj he; omega
    init_sub := fun i hi j hj he => by
      rw [hasEdge_addEdge hu21 hn_lt21 (by omega), hs.init_sub i hi j hj he]
      simp
    exists_emb := ⟨f', hf'⟩
  }

/- ### Soundness of pruning rules -/

private lemma satMask_deg_bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {v : ℕ} (hsat : satMask.testBit v = true) :
    G.degree (f v) ≤ rowDeg adj v := by
  have hlo := hs.hn_lo
  have hv7 : v < 7 := by
    by_contra h
    have hge : 7 ≤ v := by omega
    have hlt : satMask < 2 ^ 7 := by decide
    have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hge))
    rw [this] at hsat
    cases hsat
  have hle : rowDeg initAdj v ≤ rowDeg adj v := by
    rw [rowDeg_eq_range21, rowDeg_eq_range21]
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    have hj13 : j < 13 := by
      have : ∀ i : Fin 7, ∀ k : Fin 21, hasEdge initAdj i.1 k.1 = true → k.1 < 13 := by decide
      exact this ⟨v, hv7⟩ ⟨j, hj.1⟩ hj.2
    exact ⟨hj.1, hs.init_sub v (by omega) j hj13 hj.2⟩
  have h02 : G.Adj a (f 2) := by
    rw [← hf.f0]
    exact hf.adj_ok 0 (by omega) 2 (by omega) (hs.init_sub 0 (by omega) 2 (by omega) (by decide))
  have h14 : G.Adj b (f 4) := by
    rw [← hf.f1]
    exact hf.adj_ok 1 (by omega) 4 (by omega) (hs.init_sub 1 (by omega) 4 (by omega) (by decide))
  have h05 : G.Adj a (f 5) := by
    rw [← hf.f0]
    exact hf.adj_ok 0 (by omega) 5 (by omega) (hs.init_sub 0 (by omega) 5 (by omega) (by decide))
  have h16 : G.Adj b (f 6) := by
    rw [← hf.f1]
    exact hf.adj_ok 1 (by omega) 6 (by omega) (hs.init_sub 1 (by omega) 6 (by omega) (by decide))
  interval_cases v
  · rw [hf.f0]; exact le_trans ctx.deg_a (le_trans (by decide : 2 ≤ rowDeg initAdj 0) hle)
  · rw [hf.f1]; exact le_trans ctx.deg_b (le_trans (by decide : 2 ≤ rowDeg initAdj 1) hle)
  · rw [ctx.deg_nb (f 2) (Or.inl h02)]; exact le_trans (by decide : 3 ≤ rowDeg initAdj 2) hle
  · exfalso; revert hsat; decide
  · rw [ctx.deg_nb (f 4) (Or.inr h14)]; exact le_trans (by decide : 3 ≤ rowDeg initAdj 4) hle
  · rw [ctx.deg_nb (f 5) (Or.inl h05)]; exact le_trans (by decide : 3 ≤ rowDeg initAdj 5) hle
  · rw [ctx.deg_nb (f 6) (Or.inr h16)]; exact le_trans (by decide : 3 ≤ rowDeg initAdj 6) hle

private lemma satMask_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {u v : ℕ} (hu : u < n) (hv : v < n)
    (hnot : hasEdge adj u v = false) (hsat : satMask.testBit v = true) :
    ¬ G.Adj (f u) (f v) := by
  intro huv
  have hle : G.degree (f v) ≤ rowDeg adj v := satMask_deg_bound ctx hs hf hsat
  have hge : rowDeg adj v + 1 ≤ G.degree (f v) := rowDeg_add_one_le_degree hs hf hu hv hnot huv
  omega

private lemma existsNbDeg4_sound {adj rv : ℕ} : ∀ {k : ℕ},
    existsNbDeg4 adj rv k = true → ∃ w < k, rv.testBit w = true ∧ 4 ≤ rowDeg adj w
  | 0, h => by simp [existsNbDeg4] at h
  | k + 1, h => by
    simp only [existsNbDeg4, Bool.or_eq_true, Bool.and_eq_true, bit1_eq_testBit, Nat.ble_eq] at h
    rcases h with ⟨he, hd⟩ | hrest
    · exact ⟨k, by omega, he, hd⟩
    · obtain ⟨w, hw, he, hd⟩ := existsNbDeg4_sound hrest
      exact ⟨w, by omega, he, hd⟩

private lemma hasDeg4_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {u v : ℕ} (hu : u < n) (hv : v < n)
    (hnot : hasEdge adj u v = false) (hd4 : hasDeg4 adj n v = true) :
    ¬ G.Adj (f u) (f v) := by
  intro huv
  have hhi := hs.hn_hi
  simp only [hasDeg4, Bool.and_eq_true, Nat.ble_eq] at hd4
  rcases hd4 with ⟨hdv3, hnb⟩
  have hdv4 : 4 ≤ G.degree (f v) := by
    have := rowDeg_add_one_le_degree hs hf hu hv hnot huv
    omega
  obtain ⟨w, hwn, hrw, hdw4⟩ := existsNbDeg4_sound hnb
  have hew : hasEdge adj v w = true := by rwa [testBit_row adj v w (by omega)] at hrw
  exact ctx.no_44 (f v) (f w) (hf.adj_ok v hv w hwn hew) hdv4
    (le_trans hdw4 (rowDeg_le_degree hs hf hwn))

private lemma hasC4Aux_sound {adj ru v rv : ℕ} : ∀ {k : ℕ},
    hasC4Aux adj ru v rv k = true →
    ∃ x < k, x ≠ v ∧ ru.testBit x = true ∧
      (row adj x &&& rv &&& (0x1fffff ^^^ (1 <<< x))) ≠ 0
  | 0, h => by simp [hasC4Aux] at h
  | k + 1, h => by
    simp only [hasC4Aux, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, bit1_eq_testBit, bne_iff_ne] at h
    rcases h with ⟨⟨hne, he⟩, hnz⟩ | hrest
    · exact ⟨k, by omega, hne, he, hnz⟩
    · obtain ⟨x, hx, hne, he, hnz⟩ := hasC4Aux_sound hrest
      exact ⟨x, by omega, hne, he, hnz⟩

private lemma hasC4_sound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {u v : ℕ} (hu : u < n) (hv : v < n) (hc4 : hasC4 adj n u v = true) :
    ¬ G.Adj (f u) (f v) := by
  intro huv
  have hhi := hs.hn_hi
  obtain ⟨x, hxn, hxv, hux_row, hnz⟩ := hasC4Aux_sound hc4
  have hux : hasEdge adj u x = true := by rwa [testBit_row adj u x (by omega)] at hux_row
  obtain ⟨y, hybit⟩ := exists_testBit_of_ne_zero hnz
  simp only [Nat.testBit_and, Bool.and_eq_true] at hybit
  rcases hybit with ⟨⟨hxy_row, hyv_row, hyu_xor⟩, hyx_xor⟩
  have hy21 : y < 21 := by
    by_contra h
    rw [testBit_row_ge adj x y (by omega)] at hxy_row
    cases hxy_row
  have hxy : hasEdge adj x y = true := by rwa [testBit_row adj x y hy21] at hxy_row
  have hvy : hasEdge adj v y = true := by rwa [testBit_row adj v y hy21] at hyv_row
  have hyn : y < n := (hs.adj_lt x (by omega) y hy21 hxy).2
  have hmask_y : (0x1fffff : ℕ).testBit y = true := by
    rw [show (0x1fffff : ℕ) = 2 ^ 21 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [hy21]
  have hyu : y ≠ u := by
    intro heq; subst heq
    rw [Nat.testBit_xor, hmask_y, testBit_one_shiftLeft] at hyu_xor
    simp at hyu_xor
  have hyx : y ≠ x := by
    intro heq; subst heq
    rw [Nat.testBit_xor, hmask_y, testBit_one_shiftLeft] at hyx_xor
    simp at hyx_xor
  have e_uv : G.Adj (f u) (f v) := huv
  have e_vy : G.Adj (f v) (f y) := hf.adj_ok v hv y hyn hvy
  have e_yx : G.Adj (f y) (f x) := (hf.adj_ok x hxn y hyn hxy).symm
  have e_xu : G.Adj (f x) (f u) := (hf.adj_ok u hu x hxn hux).symm
  have h_uv : u ≠ v := by rintro rfl; exact e_uv.ne rfl
  have h_vy : v ≠ y := by rintro rfl; exact e_vy.ne rfl
  have h_ux : u ≠ x := by rintro rfl; exact e_xu.ne rfl
  have hnodup : [f u, f v, f y, f x].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨fun h => h_uv (hf.inj u hu v hv h),
             fun h => hyu (hf.inj y hyn u hu h.symm),
             fun h => h_ux (hf.inj u hu x hxn h)⟩,
            ⟨fun h => h_vy (hf.inj v hv y hyn h),
             fun h => hxv (hf.inj x hxn v hv h.symm)⟩,
            fun h => hyx (hf.inj y hyn x hxn h)⟩
  have hchain : [f u, f v, f y, f x].IsChain G.Adj := by
    simp [e_uv, e_vy, e_yx]
  have hcyc : cycleGraph 4 ⊑ G := by
    simpa using cycle_of_list [f u, f v, f y, f x] (by simp) hnodup hchain (fun _ => e_xu)
  exact ctx.no_dyadic ⟨2, by decide, hcyc⟩

private lemma autoBlocked_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {u v : ℕ} (hu : u < n) (hv : v < n)
    (hnot : hasEdge adj u v = false) (hb : autoBlocked adj forb n u v = true) :
    ¬ G.Adj (f u) (f v) := by
  simp only [autoBlocked, Bool.or_eq_true, beq_iff_eq, bit1_eq_testBit] at hb
  rcases hb with (((rfl | hforb) | hsat) | hd4) | hc4
  · exact fun h => h.ne rfl
  · exact hf.forb_ok u hu v hv hforb
  · exact satMask_sound ctx hs hf hu hv hnot hsat
  · exact hasDeg4_sound ctx hs hf hu hv hnot hd4
  · exact hasC4_sound ctx hs hf hu hv hc4

private lemma checkCycleLoop_sound {adj n u : ℕ} :
    ∀ (k cur seen bs bs' : ℕ),
      checkCycleLoop adj n u k cur seen bs = some bs' →
      ∃ L : List ℕ,
        L.length = k ∧
        (∀ w ∈ L, w < n ∧ seen.testBit w = false) ∧
        L.Nodup ∧
        (cur :: L ++ [u]).IsChain (fun x y => hasEdge adj x y = true)
  | 0, cur, _, bs, bs', h => by
    simp only [checkCycleLoop] at h
    split_ifs at h with he
    exact ⟨[], rfl, (fun _ hw => by cases hw), List.nodup_nil, by simp [he]⟩
  | k + 1, cur, seen, bs, bs', h => by
    simp only [checkCycleLoop] at h
    split_ifs at h with hcond
    simp only [Bool.and_eq_true, Nat.blt_eq, bit0_eq_not_testBit, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨hw_lt, hw_seen⟩, he⟩
    set w := bs &&& 31
    obtain ⟨L, hlen, hmem, hnodup, hchain⟩ :=
      checkCycleLoop_sound k w (seen ||| (1 <<< w)) (bs >>> 5) bs' h
    have hw_notin : w ∉ L := by
      intro hwl
      have hbit := (hmem w hwl).2
      rw [Nat.testBit_or, testBit_one_shiftLeft] at hbit
      simp at hbit
    refine ⟨w :: L, by simp [hlen], ?_, List.nodup_cons.mpr ⟨hw_notin, hnodup⟩, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hzL
      · exact ⟨hw_lt, hw_seen⟩
      · have hz' := hmem z hzL
        refine ⟨hz'.1, ?_⟩
        have hbit := hz'.2
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hbit
        exact hbit.1
    · exact List.IsChain.cons_cons he hchain

private lemma checkCycle_sound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj forb : ℕ} {f : ℕ → V}
    (hf : Emb G a b n adj forb f)
    {u v k bs bs' : ℕ} (hu : u < n) (hv : v < n)
    (hk : k = 6 ∨ k = 14)
    (hchk : checkCycle adj n u v k bs = some bs') :
    ¬ G.Adj (f u) (f v) := by
  intro huv
  obtain ⟨L, hlen, hmem, hnodup, hchain⟩ :=
    checkCycleLoop_sound k v ((1 <<< u) ||| (1 <<< v)) bs bs' hchk
  have hne_uv : u ≠ v := by rintro rfl; exact huv.ne rfl
  have hmem' : ∀ w ∈ L, w < n ∧ w ≠ u ∧ w ≠ v := by
    intro w hw
    have ⟨hlt, hbit⟩ := hmem w hw
    rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft, Bool.or_eq_false_iff] at hbit
    exact ⟨hlt, fun h => by subst h; simp at hbit, fun h => by subst h; simp at hbit⟩
  let ring : List ℕ := u :: v :: L
  have hring_lt : ∀ w ∈ ring, w < n := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw1
    · exact hu
    · rcases List.mem_cons.mp hw1 with rfl | hw2
      · exact hv
      · exact (hmem' w hw2).1
  have hring_nodup : ring.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hnodup⟩⟩
    · intro h
      rcases List.mem_cons.mp h with rfl | hL
      · exact hne_uv rfl
      · exact (hmem' u hL).2.1 rfl
    · intro hL
      exact (hmem' v hL).2.2 rfl
  have hmap_nodup : (ring.map f).Nodup := by
    rw [List.nodup_map_iff_inj_on hring_nodup]
    intro x hx y hy hxy
    exact hf.inj x (hring_lt x hx) y (hring_lt y hy) hxy
  have hchain_vL : (v :: L).IsChain (fun x y => hasEdge adj x y = true) := by
    have h1 : (v :: L ++ [u]) = (v :: L) ++ [u] := rfl
    rw [h1] at hchain
    exact (List.isChain_append.mp hchain).1
  have hlast_adj : ∀ hne : (v :: L) ≠ [],
      hasEdge adj ((v :: L).getLast hne) u = true := by
    intro hne
    have h1 : (v :: L ++ [u]) = (v :: L) ++ [u] := rfl
    rw [h1] at hchain
    have h2 := (List.isChain_append.mp hchain).2.2
    exact h2 ((v :: L).getLast hne) (List.getLast?_eq_some_getLast hne) u rfl
  have hring_chain : (ring.map f).IsChain G.Adj := by
    change (f u :: (v :: L).map f).IsChain G.Adj
    have htail : ((v :: L).map f).IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      have hhe := (List.isChain_iff_getElem.mp hchain_vL) i hi
      have h1 : (v :: L)[i] < n := hring_lt _ (List.mem_cons_of_mem u (List.getElem_mem (by omega)))
      have h2 : (v :: L)[i + 1] < n := hring_lt _ (List.mem_cons_of_mem u (List.getElem_mem hi))
      exact hf.adj_ok _ h1 _ h2 hhe
    cases L with
    | nil => simp [huv]
    | cons w ws =>
      exact List.IsChain.cons_cons huv htail
  have hring_close : ∀ hne : (ring.map f) ≠ [],
      G.Adj ((ring.map f).getLast hne) ((ring.map f).head hne) := by
    intro hne
    have hne_vL : (v :: L) ≠ [] := List.cons_ne_nil v L
    have hne_map : ((v :: L).map f) ≠ [] := by simp
    have hlast_eq : (ring.map f).getLast hne = f ((v :: L).getLast hne_vL) := by
      change (f u :: (v :: L).map f).getLast hne = _
      rw [List.getLast_cons hne_map, List.getLast_map hne_map]
    have hhead_eq : (ring.map f).head hne = f u := by simp [ring]
    rw [hlast_eq, hhead_eq]
    have hlt_last : (v :: L).getLast hne_vL < n :=
      hring_lt _ (List.mem_cons_of_mem u (List.getLast_mem hne_vL))
    exact hf.adj_ok _ hlt_last u hu (hlast_adj hne_vL)
  have hlen_map : (ring.map f).length = k + 2 := by simp [ring, hlen]
  have hcyc : cycleGraph (k + 2) ⊑ G := by
    have h := cycle_of_list (ring.map f) (by omega) hmap_nodup hring_chain hring_close
    rwa [hlen_map] at h
  rcases hk with rfl | rfl
  · exact ctx.no_dyadic ⟨3, by decide, hcyc⟩
  · exact ctx.no_dyadic ⟨4, by decide, hcyc⟩

/- ### Soundness of scanVerts, degree bound, verifyBranches, verifyStream -/

private lemma scanVerts_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj forb u : ℕ} {f : ℕ → V}
    (hs0 : ValidState G a b n adj forb) (hf0 : Emb G a b n adj forb f)
    (hu : u < n) :
    ∀ (rem v curForb bs : ℕ) (revCands : List ℕ) (forb2 bs' : ℕ) (cands : List ℕ),
      v + rem = n →
      ValidState G a b n adj curForb →
      Emb G a b n adj curForb f →
      revCands.Nodup →
      (∀ w ∈ revCands, w < v ∧ hasEdge adj u w = false) →
      (∀ w < v, G.Adj (f u) (f w) → hasEdge adj u w = true ∨ w ∈ revCands) →
      scanVerts adj forb n u rem v curForb bs revCands = some (forb2, bs', cands) →
      ValidState G a b n adj forb2 ∧
      Emb G a b n adj forb2 f ∧
      cands.Nodup ∧
      (∀ w ∈ cands, w < n ∧ hasEdge adj u w = false) ∧
      (∀ w < n, G.Adj (f u) (f w) → hasEdge adj u w = true ∨ w ∈ cands)
  | 0, v, curForb, bs, revCands, forb2, bs', cands, hvn, hs, hf, hnd, hrc, hcov, hscan => by
    simp only [scanVerts, Option.some.injEq, Prod.mk.injEq] at hscan
    rcases hscan with ⟨rfl, rfl, rfl⟩
    have hv : v = n := by omega
    subst hv
    refine ⟨hs, hf, List.nodup_reverse.mpr hnd, ?_, ?_⟩
    · intro w hw; exact hrc w (List.mem_reverse.mp hw)
    · intro w hw hadj
      rcases hcov w hw hadj with he | hm
      · exact Or.inl he
      · exact Or.inr (List.mem_reverse.mpr hm)
  | rem + 1, v, curForb, bs, revCands, forb2, bs', cands, hvn, hs, hf, hnd, hrc, hcov, hscan => by
    have hv_lt : v < n := by omega
    simp only [scanVerts] at hscan
    by_cases hskip : (hasEdge adj u v || autoBlocked adj forb n u v) = true
    · rw [if_pos hskip] at hscan
      have hv_cov : G.Adj (f u) (f v) → hasEdge adj u v = true := by
        intro hadj
        rcases Bool.or_eq_true _ _ |>.mp hskip with he | hb
        · exact he
        · by_cases he : hasEdge adj u v = true
          · exact he
          · exfalso
            exact autoBlocked_sound ctx hs0 hf0 hu hv_lt (Bool.eq_false_iff.mpr he) hb hadj
      refine scanVerts_sound ctx hs0 hf0 hu rem (v + 1) curForb bs revCands forb2 bs' cands
        (by omega) hs hf hnd ?_ ?_ hscan
      · intro w hw; have := hrc w hw; exact ⟨by omega, this.2⟩
      · intro w hw hadj
        by_cases hwv : w = v
        · subst hwv; exact Or.inl (hv_cov hadj)
        · exact hcov w (by omega) hadj
    · rw [if_neg hskip] at hscan
      have hnot_e : hasEdge adj u v = false :=
        (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hskip)).1
      by_cases htag0 : ((bs &&& 3) == 0) = true
      · rw [if_pos htag0] at hscan
        have hv_notin : v ∉ revCands := fun hv_in => by
          have := (hrc v hv_in).1; omega
        refine scanVerts_sound ctx hs0 hf0 hu rem (v + 1) curForb (bs >>> 2) (v :: revCands)
          forb2 bs' cands (by omega) hs hf (List.nodup_cons.mpr ⟨hv_notin, hnd⟩) ?_ ?_ hscan
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨by omega, hnot_e⟩
          · have := hrc w hw'; exact ⟨by omega, this.2⟩
        · intro w hw hadj
          by_cases hwv : w = v
          · subst hwv; exact Or.inr (List.mem_cons_self ..)
          · rcases hcov w (by omega) hadj with he | hm
            · exact Or.inl he
            · exact Or.inr (List.mem_cons_of_mem v hm)
      · rw [if_neg htag0] at hscan
        by_cases htag1 : ((bs &&& 3) == 1) = true
        · rw [if_pos htag1] at hscan
          cases hchk : checkCycle adj n u v 6 (bs >>> 2) with
          | none => rw [hchk] at hscan; cases hscan
          | some bs2 =>
            rw [hchk] at hscan
            have hnot_adj : ¬ G.Adj (f u) (f v) :=
              checkCycle_sound ctx hf hu hv_lt (Or.inl rfl) hchk
            have ⟨hs', hf'⟩ := state_addEdge_forb hs hf hu hv_lt hnot_adj
            refine scanVerts_sound ctx hs0 hf0 hu rem (v + 1) (addEdge curForb u v) bs2 revCands
              forb2 bs' cands (by omega) hs' hf' hnd ?_ ?_ hscan
            · intro w hw; have := hrc w hw; exact ⟨by omega, this.2⟩
            · intro w hw hadj
              by_cases hwv : w = v
              · subst hwv; exact False.elim (hnot_adj hadj)
              · exact hcov w (by omega) hadj
        · rw [if_neg htag1] at hscan
          by_cases htag2 : ((bs &&& 3) == 2) = true
          · rw [if_pos htag2] at hscan
            cases hchk : checkCycle adj n u v 14 (bs >>> 2) with
            | none => rw [hchk] at hscan; cases hscan
            | some bs2 =>
              rw [hchk] at hscan
              have hnot_adj : ¬ G.Adj (f u) (f v) :=
                checkCycle_sound ctx hf hu hv_lt (Or.inr rfl) hchk
              have ⟨hs', hf'⟩ := state_addEdge_forb hs hf hu hv_lt hnot_adj
              refine scanVerts_sound ctx hs0 hf0 hu rem (v + 1) (addEdge curForb u v) bs2 revCands
                forb2 bs' cands (by omega) hs' hf' hnd ?_ ?_ hscan
              · intro w hw; have := hrc w hw; exact ⟨by omega, this.2⟩
              · intro w hw hadj
                by_cases hwv : w = v
                · subst hwv; exact False.elim (hnot_adj hadj)
                · exact hcov w (by omega) hadj
          · rw [if_neg htag2] at hscan
            cases hscan

private lemma deg_ge_three_of_not_sat {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {u : ℕ} (hu : u < n) (hunsat : satMask.testBit u = false) :
    3 ≤ G.degree (f u) := by
  have hlo := hs.hn_lo
  have hu0 : u ≠ 0 := by intro h; subst h; revert hunsat; decide
  have hu1 : u ≠ 1 := by intro h; subst h; revert hunsat; decide
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  apply ctx.deg_ord (f u)
  · intro h; rw [← hf.f0] at h; exact hu0 (hf.inj u hu 0 hn0 h)
  · intro h; rw [← hf.f1] at h; exact hu1 (hf.inj u hu 1 hn1 h)

private lemma deg_count_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj forb : ℕ} {f : ℕ → V}
    (hs : ValidState G a b n adj forb) (hf : Emb G a b n adj forb f)
    {u : ℕ} (hu : u < n) (hunsat : satMask.testBit u = false)
    (cands : List ℕ)
    (hcov : ∀ w < n, G.Adj (f u) (f w) → hasEdge adj u w = true ∨ w ∈ cands) :
    3 ≤ rowDeg adj u + cands.length + (21 - n) := by
  have hdeg : 3 ≤ G.degree (f u) := deg_ge_three_of_not_sat ctx hs hf hu hunsat
  let N := G.neighborFinset (f u)
  let Img := (Finset.range n).image f
  have hImg_card : Img.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact hf.inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij
  have hsplit : (N \ Img).card + (N ∩ Img).card = N.card :=
    Finset.card_sdiff_add_card_inter N Img
  let AdjSet := (Finset.range n).filter (fun j => hasEdge adj u j)
  have hsub_in : N ∩ Img ⊆ (AdjSet ∪ cands.toFinset).image f := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxN, hxImg⟩
    rcases Finset.mem_image.mp hxImg with ⟨w, hwn, rfl⟩
    have hw_lt : w < n := Finset.mem_range.mp hwn
    have hadj : G.Adj (f u) (f w) := (SimpleGraph.mem_neighborFinset G (f u) (f w)).mp hxN
    apply Finset.mem_image.mpr
    refine ⟨w, ?_, rfl⟩
    rcases hcov w hw_lt hadj with he | hm
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwn, he⟩)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hm)
  have hin_card : (N ∩ Img).card ≤ rowDeg adj u + cands.length := by
    calc (N ∩ Img).card
        ≤ ((AdjSet ∪ cands.toFinset).image f).card := Finset.card_le_card hsub_in
      _ ≤ (AdjSet ∪ cands.toFinset).card := Finset.card_image_le
      _ ≤ AdjSet.card + cands.toFinset.card := Finset.card_union_le _ _
      _ ≤ rowDeg adj u + cands.length := by
        rw [rowDeg_eq_range_n hs u hu]
        exact Nat.add_le_add_left (List.toFinset_card_le cands) _
  have hout_card : (N \ Img).card ≤ 21 - n := by
    have hsub_out : N \ Img ⊆ Finset.univ \ Img :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ N) (Finset.Subset.refl Img)
    have h1 : (N \ Img).card ≤ (Finset.univ \ Img).card := Finset.card_le_card hsub_out
    have h2 : (Finset.univ \ Img).card + Img.card = Fintype.card V := by
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) Img
      rw [Finset.univ_inter, Finset.card_univ] at h
      exact h
    have h3 : Fintype.card V ≤ 21 := ctx.card_le
    omega
  have hN : N.card = G.degree (f u) := rfl
  omega

private lemma verifyBranches_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj u : ℕ} {f : ℕ → V}
    (step : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (hstep : ∀ n' a' f' bs', (step n' a' f' bs').isSome = true → ¬ ValidState G a b n' a' f')
    (hu : u < n) (hunsat : satMask.testBit u = false) (hdu_lt : rowDeg adj u < 3) :
    ∀ (cands : List ℕ) (curForb bs : ℕ),
      ValidState G a b n adj curForb →
      Emb G a b n adj curForb f →
      (∀ w ∈ cands, w < n) →
      (∀ w < n, G.Adj (f u) (f w) → hasEdge adj u w = true ∨ w ∈ cands) →
      (verifyBranches n adj u (rowDeg adj u) step cands curForb bs).isSome = true →
      False
  | [], curForb, bs, hs, hf, _, hcov, hvb => by
    simp only [verifyBranches] at hvb
    split_ifs at hvb with hn21
    · rw [Nat.blt_eq] at hn21
      have hdeg : 3 ≤ G.degree (f u) := deg_ge_three_of_not_sat ctx hs hf hu hunsat
      let N := G.neighborFinset (f u)
      let Img := (Finset.range n).image f
      let AdjSet := (Finset.range n).filter (fun j => hasEdge adj u j)
      have hsub : N ∩ Img ⊆ AdjSet.image f := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxN, hxImg⟩
        rcases Finset.mem_image.mp hxImg with ⟨w, hwn, rfl⟩
        have hadj : G.Adj (f u) (f w) := (SimpleGraph.mem_neighborFinset G (f u) (f w)).mp hxN
        rcases hcov w (Finset.mem_range.mp hwn) hadj with he | hm
        · exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwn, he⟩, rfl⟩
        · cases hm
      have hin : (N ∩ Img).card ≤ rowDeg adj u := by
        calc (N ∩ Img).card
            ≤ (AdjSet.image f).card := Finset.card_le_card hsub
          _ ≤ AdjSet.card := Finset.card_image_le
          _ = rowDeg adj u := (rowDeg_eq_range_n hs u hu).symm
      have hne_sdiff : (N \ Img).Nonempty := by
        have hsplit := Finset.card_sdiff_add_card_inter N Img
        have : G.degree (f u) = N.card := rfl
        exact Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne_sdiff
      rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxNotImg⟩
      have hx_adj : G.Adj (f u) x := (SimpleGraph.mem_neighborFinset G (f u) x).mp hxN
      have hx_fresh : ∀ i < n, f i ≠ x := fun i hi heq =>
        hxNotImg (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq⟩)
      exact hstep (n + 1) (addEdge adj u n) curForb bs hvb
        (state_addFresh hs hf hu hn21 hx_fresh hx_adj)
    · cases hvb
  | v :: rest, curForb, bs, hs, hf, hmem, hcov, hvb => by
    simp only [verifyBranches] at hvb
    cases hst : step n (addEdge adj u v) curForb bs with
    | none => rw [hst] at hvb; cases hvb
    | some bs' =>
      rw [hst] at hvb
      have hv : v < n := hmem v (List.mem_cons_self ..)
      have hnot_adj : ¬ G.Adj (f u) (f v) := by
        intro huv
        have ⟨hs', _⟩ := state_addEdge_adj hs hf hu hv huv
        exact hstep n (addEdge adj u v) curForb bs (by simp [hst]) hs'
      have ⟨hs', hf'⟩ := state_addEdge_forb hs hf hu hv hnot_adj
      have hcov' : ∀ w < n, G.Adj (f u) (f w) → hasEdge adj u w = true ∨ w ∈ rest := by
        intro w hw hadj
        rcases hcov w hw hadj with he | hm
        · exact Or.inl he
        · rcases List.mem_cons.mp hm with rfl | hrest
          · exact False.elim (hnot_adj hadj)
          · exact Or.inr hrest
      split_ifs at hvb with hlt
      · rw [Nat.blt_eq] at hlt
        have hbd := deg_count_bound ctx hs' hf' hu hunsat rest hcov'
        omega
      · exact verifyBranches_sound ctx step hstep hu hunsat hdu_lt rest
          (addEdge curForb u v) bs' hs' hf'
          (fun w hw => hmem w (List.mem_cons_of_mem v hw)) hcov' hvb

private theorem verifyStream_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {done : ℕ → ℕ → ℕ → Bool}
    (hdone : ∀ n a' f', done n a' f' = true → ¬ ValidState G a b n a' f') :
    ∀ {fuel n adj forb bs : ℕ},
      (verifyStream done fuel n adj forb bs).isSome = true →
      ¬ ValidState G a b n adj forb
  | 0, _, _, _, _, h, _ => by simp [verifyStream] at h
  | fuel + 1, n, adj, forb, bs, h, hs => by
    simp only [verifyStream] at h
    by_cases hd : done n adj forb = true
    · exact hdone n adj forb hd hs
    · rw [if_neg hd] at h
      by_cases hcond : (Nat.blt (bs &&& 31) n && (((satMask >>> (bs &&& 31)) &&& 1) == 0)) = true
      · rw [if_pos hcond] at h
        simp only [Bool.and_eq_true, Nat.blt_eq, bit0_eq_not_testBit, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨hu, hunsat⟩
        by_cases hdu : Nat.blt (rowDeg adj (bs &&& 31)) 3 = true
        · rw [if_pos hdu] at h
          rw [Nat.blt_eq] at hdu
          cases hsc : scanVerts adj forb n (bs &&& 31) n 0 forb (bs >>> 5) [] with
          | none => rw [hsc] at h; cases h
          | some res =>
            rcases res with ⟨forb2, bs1, cands⟩
            rw [hsc] at h
            dsimp only at h
            obtain ⟨f, hf⟩ := hs.exists_emb
            obtain ⟨hs2, hf2, _, hc_mem, hc_cov⟩ :=
              scanVerts_sound ctx hs hf hu n 0 forb (bs >>> 5) [] forb2 bs1 cands
                (by omega) hs hf List.nodup_nil
                (fun _ hw => by cases hw)
                (fun _ hw => by omega) hsc
            by_cases hprune : Nat.blt (rowDeg adj (bs &&& 31) + cands.length + (21 - n)) 3 = true
            · rw [Nat.blt_eq] at hprune
              have hbd := deg_count_bound ctx hs2 hf2 hu hunsat cands hc_cov
              omega
            · rw [if_neg hprune] at h
              exact verifyBranches_sound ctx (verifyStream done fuel)
                (fun n' a' f' bs' h' => verifyStream_sound ctx hdone h')
                hu hunsat hdu cands forb2 bs1 hs2 hf2
                (fun w hw => (hc_mem w hw).1) hc_cov h
        · rw [if_neg hdu] at h; cases h
      · rw [if_neg hcond] at h; cases h

/- ### Precomputed chunk certificates -/

private def bsA_0 : ℕ := 0x610672a563d06090672804a4b663d06090672804a4b663d072a68a10c8132e63d072a68a10c8132e18418805584188055ca100a96aa100a96aa4940219d0f610265ca4940219d0f610265ca100a742292538c8a843204c8a494021b4610672a563906090672804a4b663906090672804a4b6639072a68a10c8132e639072a68a10c8132e18418805584188055ea100a96aa100a96aa4940219d0e610265ca4940219d0e610265c284029d0a92538c8a843204c8a494021b463a8a4b563a8a4b56106832d6106832d61062551610620157a8402a5aa8402a5aa8434196a84341968292538c8a843204ca84341cad0c120c4a4e31292d4e31292d40431d15990b083525ab083525a8c20c402af63a0b3216106a4b56106a4b5184188055ef6102642f610265af610265ae1841a92d5841a92d4061062015735250086743d84099735250086743d840997352a19d0b52a1918b52a10c8b5253a0cc9a92804ce4d4940219d0f610265cd4940219d0f610265cd4a86742d4a86462d4a84322d494e832d924a01331a9280433a1ec204cb9a9280433a1ec204cb9a950ce85a950c8c5a9508645a929d0646a4a01299352500867439840997352500867439840997352a1918b52a19d0b52a10c8b5253a0cc9a92804ce4d4940219d0e610265cd4940219d0e610265cd4a86462d4a86742d4a84322d494e832d924a01331a9280433a1cc204cb9a9280433a1cc204cb9a950c8c5a950ce85a9508645a929d0646a4a012993083525ab083525ab9840996b9840996b083100abdcc20d496ac20d496ac20d065ac20d065a3083100ab8e31292d4e31292d4040864099688640996a4a71918a4a71918a4a010ce8a6b1e83048339402536531e83048339402536531e83952d50864099731e83952d5086409970c7a0e312c20c402ac20c402ae63906090672804a6ca63906090672804a6ca639072a5aa10c8132e639072a5aa10c8132e18e41c6258418805584188055e71894d9271894d9207188054a72a5aa12893081320e3100a953653083394025365159913081320e3100a953653081320e31292d94570c20ce54ac20c402ac20c402ae6a8433a191c620152d9456609191c620152d9456609191c6201529ca96a84a18409907188054a9b298419ca0129b282cc898409907189496ca0b98409907188054a9b28610672a561062015610620157354219d0c8e3100a96ca0b3048c8e3100a96ca0b3048c8e3100a94e54b542500d5086462d5086462d4a84322d494e832d4a8433ad494021ad524a01326a4a74196a4a74196a5421918a542191889280433a9508053ad5a92d5990a843204cb6a4a7452529250086409914935728433952d95106091928433952d951060919292538c88a494021b0508640996d494e89ca525ab321524a010c81322726ae508672a5b29a0c1232508672a5b29a0c1232524a71911492804360a100a743d840996d94a100a743d840996d94a4940219d0f610265ca4b56642a10c8132da929d0f64a494e32229250086c142014e87308132db2942014e87308132db2949280433a1cc204cb942190265b5253a1cc9496acc854929c644524a010d80182418948196d4a84a24a100a7418241c9ab8ca100a7418241c9ab8ca100a96c8674182464a100a96c8674182464a494e3222843204cc22b6c86252b6c86462b6c86462b320e322b6a4a012b6a4a01316a4a01296acc12316acc12316a5421916a4a74196acc83956a54219d6a4a010d24929d065a95086462950864629508053ad6a4a01295a4a71918a4a7191888640996a4a010cea5ab3048a90b3048c5cc20d496ac20d496ac204cb82c204cb823083100a8e10ce85c110ce85c1494e3231494e32314940219d14d6a542014e3204c85c26a542014e3204c85c26a4a742d6a8432316a8432316a5421916a4a74196a54219d6a4a010d6a9250099b5253a1705253a17052a10c8c52a10c8c44940219d4a84029d6c1683048c5683048c56641ca956641c645683940256838c4a5683940260838c4a4ab320e3231320e32310c8394024320e50095b16c720c120ce50095196c720c120ce5009519660918e41c620152d9660918e41c620152d96641ca956641c645660906256c20ce556c204c85664398464c20c4a8ac20c4a8ac598241a0e5009496cc598241a0e5009496cc20c402ae394025453940254538c4a4b538c4a4b504456c204c838c402a551a4a4940219d060918b9515982463a2a10ce54b65982463a2a10ce54b6599072a559907191598241895b0833955b0813215b1d150992cc1231c838c402a632cc1231c838c402a5b2cc1231c838c402a5b2cc838c8ad8419caad840990acc87308c9841895158b30483394025452d98b30483394025452d98418805462cc120d725421918c5421918b5420152d5420152d4524a719114219026549280436327308132d07188054c61cc204cb41c620152d9cc204cb41c620152d8730833957308132d7308132173166091945421918e5421918e5420152d5420152d54929c64450864099524a010d8ba4a100a96aa100a96aa494e322e610672aa10c8132a494021b1730831297308132d07188054b67308132d07188054b673168304833940252674542191745420157454219d745420157316609193862d06090672804a4b662d06090672804a4b66106201562cc120d71824189499072a5a99072a5a990719188b5b08132199c735b1c9c735b1c9c62525a9c62525a982462e6a1660918e5660918e56c204c838d420152d96c204c838d420152d96641ca956641c6456c20ce549b525009433a0c1231d3525009433a0c1231d352a10c88d4a8433ad494025307bda9280433a0c1231d3da9280433a0c1231d3e0d4940219d0609193da950c8bda929d0bda950cebda92804cdf06a4a010ce83048c7506a4a010ce83048c7506bd2500867418246506a5432306a4a74306a5433b06a4a01336bd25008674182463a6bd25008674182463a6a5421916a54219d6bd2500983525009433a0c1231d3525009433a0c1231d0d4a84322352a10ceb5250094bcc83952d4c83952d45b9ed4a8433a1cc204cb8cd494e872d4a8433a1cc204cb8c352a10c88d4a8433ad4940252f598246398b08132e2b9660918e41c620152d9660918e41c620152d96641ca956641c6456c20ce55664398462641ca96a641ca96ab6106a4b56106a4b561067419610620151c929c64622014e83221918b3229ab3048c72b3048c72b6102641c620152d7cb6102641c620152d7cb6102641c620152a6cb320e54ab320e322b3048312b610672ab610264251ed4940219d060918e9ed4940219d060918e9ed508645ed508675ed4a8435ed494026307b525008674182463a7b525008674182463a7b5421917b54219d7b52a10d7b5250098bda9280433a0c1231d3da9280433a0c1231d03daa10c8bdaa10cebda95086bda92804c18409907188054a9af98409907188054a9af8c83940245b9660918e64c204cb92e5b1c830483100a96be5b1c830483100a96be5982463907188054b6599072a559907191598241895b0833955b0813215990e6119182463907188054b5f182463907188054b5f19072804ad8b3048339402525af98b3048339402525af98419d0658419ca958418805462cc120d73daa10c8c5a9508645a929d065a9508675a9280435aa494025ed4a8432314a8432311250086752a100a75ac5086c8c95086c8c95086743950867439508640996a5436464a5436464a5433a1ca5433a1ca543204cb443232324432323244029d0e44029d0e410d840991528b0674398b0674398b0813218b0672a58b0640998b0672a58b0620158b06409993081321cb081321cb0640990b0620152b0833a0cb0672804b083100ab062014ec6515990e6515990e62b60ce86515b081320e3100a9a2b6106262b60ce562b61026651598246728c9664398c9664398ad833a18c96c204c838c402a68ad841898ad833958ad840998c9660919915982460c4a494e87515982460c4a494e87515b0674315b064099072804a4c456c20c4c56c19cac56c204cc5660918ca2b60ce872b60ce872b6102642b60ce54ab3048312b60c402b1610264396102643960c402a560ce500958c81321c8c81321c8c720e31292a0e50086a0c120c4a0e3100aba4c204cb64c204cb64c204c819ca01292da4c204c819ca01292da4c19ca964c1902664c19ca964c1880566c190265ac190265ac19ca96ac19ca96ac188054ac20ce832c19ca012c20c402b220ce832d20ce832d188054b5188054b562d421b1705421b1705421a0cb5420152d5420152d542190265421a0e566d4a84029d03204cb84d4a84029d03204cb8435250094bdce6a542014e3204cb84e6a542014e3204cb84e7b52a100a7190265ce6a54362e6a4a013373da95080538c8132e13da95080538c8132e13dae4a84029c6409973da950d8bda92804cdae4a84029c64099709ae4a84029c64099709ae494025ed4a84029d03204cb84d4a84029d03204cb840d4940252e10d065c110d065c11505b081320672804a4b65b081320672804a4b65b0672a5598241895b06201582cc83952d4c83952d4320e50095b52a10d065253a06252a100a75a7188054a71b08132609183122083100a9420ce500920c4029d189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkA_0 :
    (verifyStream doneEmpty 25 13 0x10000000400000020400000420000000c00000012800000902000002810000100a00000094000004090000005000000024 0x200000002000000000000001880000000000000020000000000000000000000000000000000000000000000000000000000 bsA_0).isSome = true := by
  decide +kernel

private def bsA_1 : ℕ := 0x28432320c60c204cb60c204cb483081321830672a5830672a520c1880560c1902662b5982464159824641598241b15b9253a1599072a5599072a55b9250095b9250099ad6609190566091905660906c56d494e856641ca956641ca956d4940256d4940266b30483641304836410320e5009320e50095c183204c8583100a9583100a958419d065833940258418805583100a760a8c16609183508053a1f416609183508053a1f105b081320e3508054d05b081320e3508054c416c19cac16c204cc1660918c44029d0f44029d0f44323170443231704053de83952d50864099709e83952d50864099709e838d8b5e832d8419ca0129a99e838c4a5e83048c5ee4b542014e3610269e83940266a10ce87aa10d8b82a10d8b82a190265aa1902642a188054aa188054aa10c8132a19d0f72a10c8133419d0f725508053a1e886462e0886462e088053a1e829ef41ca972843204cb84f41ca972843204cb84f41c6c5af41c6252f4196c20ce50094e4cf4182462f6a5ca100a71b08134f41ca01335086743d5086c5c15086c5c150c8132d50c8132150c402a550c402a55086409950ce87b550864099a0ce87b52a84029d0f44323170443231704100a743d14f41c6c5c141c6c5c104182418941c620157c16c204c856c19ca956c19ca95660906256c1880560c188054ac188054ac19ca012b188053a1183100a96a419d065a419d065a4099071b9a92804a7c4099071b9a92804a7cc494e832d494e832d4940253d4940253d1cd494021b171067419690674196902641c6d724a0129f102641c6d724a0129f312d1a0cb52d1a0cb5250094f5250094f4724a74196a4a74196a4a0129ea4a0129e835707a84029d03610265ca7a84029d03610265ca1ea100a95ea100a947a8433957a84029d8496c1894f56c1894f56c20c4a56c19ca956c19ca95660906256c1880564b3206253d3206253d320672a5320672a516f508672a5508672a55080538d50864099508683957a4a74196a4a74196a4a0129ea4a0129eb5250094b9a968d065a968d065a92804a7a92804a7a92804a1ae494e832d494e832d4940253d4940253d06adea1b1725ea1b17247a8402a57a8402a57a8620158496c1894f56c1894f56c20c4a56c19ca956c19ca956c1880564b3206253d3206253d320672a5320672a516f50c402a550c402a550864099508683957a84341ca944341ca944361026451c6201529c6201529c6c204c982460c488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkA_1 :
    (verifyStream doneEmpty 25 15 0x2000000020000000018000000400000000400006020000000c00000012800000902000002810000100a00001094000004090000005000000024 0x10000000100000006700000002000000120000001c80000010000000020000000000000000000000000000000000000000000000000000000000 bsA_1).isSome = true := by
  decide +kernel

private def bsA_2 : ℕ := 0xf6102642fa20cb82fa20cb82f610265afa20e54afa20e54afa20c122fa20e312f610672af6102642fa20c12337b0813217cd065c17cd065c17b08132d7cd072a57cd072a57cd060917cd071897b0833957b0813217cd06091a286832d8f46832d8f54021a0cb8221a0cb8221a0e54a21a0e54a280c1231704c1231704e3100a94e3100a94cb61062443d06090672804a7b170906090672804a7b1709060918b5072804a507190265b1ea100a9907190265b1ea100a99071894f50609062507188055065b0836660918b8260918b827188054a7188054a65b0831265b1ea1284b942014e32316643e4940219d0f610265c24940219d0f610265c2494e31294940219d4b942014e87b1660926a5aa100a71918b321f24a010ce87b08132e124a010ce87b08132e124a71894a4a010cea5aa100a743d8b3049394219d0f5432317054323170543204cb543204c8543100a9543100a9543204cb54219026450864099a25ca100a71918b321f24a010ce87b08132e124a010ce87b08132e124a71894a4a010cea5ca100a743d8b3049352d5080538c8c5990f9250086743d84099709250086743d840997092538c4a5250086752d508053a1ec598249c0a100a743d10c8c5c110c8c5c1010c8c5991483048312f610265c1610265c1610672a5610672a518418805462cc120d7c2283048c7a83048c7a830483820832e032283048312838c402b17c0672804a7b081322340620152c0620152c06253d8c0672804c16641cac16c204cc16c7a84c90609070507190265b1ea100a9907190265b1ea100a99065c064506090625071880562c204cb82c5c06742c20ce54ac20ce54a3083100abd6c204c86065c064627188054a7188054a65b0831260918b828599072a5599072a559907191598241895b0833955b08132120929c6252929c625224a010cea5b17b08b9a929c6252929c625224a010cea5b07b08b9ad4940252d4940252d724a010ce83048c7cd724a010ce83048c7cd724a010ce85982464d494e322d494e832d724a01235250086b5c92804d1c9280433a1660918f9c9280433a1660918f9ae4940252e4940252e68c8c7ae68c8c7ae4b46462e494e322e68c8132e6a4a012e68c81334724a71894a4a71894a5a3231ea5a3231e8968c8132e494e3129494e312901250086746aa4a10c8c7aa10ce54aa10ce54aa10ce85af610672aa10c8132f610264315086463d5086463d508672a5508672a55086742d50864099545ec204cb41c6201650864099545ec20d92a4a10c8c7aa10ce54aa10ce54aa10ce85af610672aa10c8132f610264305086463d5086463d508672a5508672a55086742d50864099541ec204cb41c6201650864099541ec20d929c9280433a1660918f9c9280433a1660918f9ca10c8c5c929c645c929d065c929c625ca10ce55ca100a75c9280435ca100a766929c6252a10c8c7aa10c8c7aa10ce54aa10c8132e724a010ce85982463e724a010ce85982463e535250086742cc1231f35250086742cc1231f35421918b52538c8b5253a0cb52538c4b54219cab542014eb5250086b542014ecd2538c4a5421918f5421918f54219ca9542190265ad4940219d0b3048c7cd4940219d0b3048c7ca941ec5a0c120c402a6941ec5a0c120c402a683d841899522f62d060906201683d840999522f611992083e2c5a0c120c402a683e2c5a0c120c402a683d8418983e2c204cb41c6201683d8409983d8b41d945ec204cb41c6a100a99ec204cb41c6a100a987b16838d7b0833957b08132d7b1660918c2507b08132d07188054d07b08132d07188054d07b08312f610672b07b08132f62cc1231845ec5a0c120c402a6845ec5a0c120c402a683d8409983d84189845ec204cb41c6201683d8409983d8b41d94125008674182463e32925008674182463e3292538c4a5250086746a4a010ce83048c7c6524a010ce83048c7c6528620152a843204cb46463e3246463e3241528be0c5a0c120c402a68be0c5a0c120c402a68bd841898be0c204cb41c620168bd840998bd8b41d93e0c204cb41c6201533e0c204cb41c6201533e0c20c4bd8419cabe0c204cbd8b3048c47b08132d071a8402a67b08132d071a8402a61ec5a0e35ec20ce55ec204cb5ec59824600021918b3229ec20ce54ac20ce54ac5a0e312c20c402ac598241af320e3231610672a5610672a5320e500916c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkA_2 :
    (verifyStream doneEmpty 25 15 0x2000000020000000810000010400000000400006020000000c00000012800000902000002810000100a00000094000004090000005000000024 0x10000000100000006708000002000000120000001c80000010000000020000000000000000000000000000001000000000000000000000000000 bsA_2).isSome = true := by
  decide +kernel

private def bsA_3 : ℕ := 0x1c929d065a929d065a929c6462929c646224a010ce8e6a906090620152e6cdec8402a5b354d724a012907190265cd724a012907190265c0d494e322d494e832d4940252d494021ad724a01336b92538c4a8308132e6b92538c4a8308132e6a4a01296b925009433a0c12326a4a71916a4a74191ae4940266d724a71894f610265cd724a71894f610265cd724a0128674182464d4940252d494e322d494e83235c92804cc14219ca972219ca96a2190265a2190265a00a6106e4b5641420152d70c8132e641420152d70c8132e6102641c6e6a4a012a610620156414219d7b083725ab1ea100a96b864099731ea100a96b86409973081320e37352500953083100ab1ea10cec0433952d443204cb443204cb4043724a74402a5ae54929d065a929d065a929c6462929c6462d494e3129280433a39ae19ca96ae190265ae190265ae4b543100a74182464e4b543100a74182464e494e322e494e832e1a8402ae4b5433ae49402534100a71b910ce54b510c8132d10c8132d6a5c32316a5c323110dc929d14e494e832d494e832d494e3231494e32314940219d1ca10ce54ad68ce54b968c8132d68c8132d6a5ca188053a0c12326a5ca188053a0c12326a4a71916a4a741968d420156a5ca19d6a4a0129988672a5c880538da8864099688640996b92d1918b92d1918886d494e8a724a74196a4a74196a4a71918a4a719188968c8132e6106d4b9641420152e68c8132e641420152e68c8132e6102641c6d724a012a610620156414219d7b0836a5cb1ea100a973464099731ea100a97346409973081320e36b92500953083100ab1ea10cec0433952e443204cb443204cb40436a4a74402a5cd54d190265ad190265a929c6462929c6462d19ca012968c8132e1a929d065a929d065a929c6462929c646209280433a356a72cc120ce8508054b672cc120ce8508054b672cc123172cc1231724a7191724a741972cc8395724a0129724a010d72cc8509a1ca010c8132e326a5d18241a8402a5cb8c9b1ca972e29c620152d9456609191c620152d945660919196e494ea016e4940250ce83048c96e4940250ce83048c96641c6456e4940262219ca972219ca96a219ca96a2190265a00a520e3725aa0e3725aa0e54b96a0e3508054b966091920e3508054b96609190832dc322838c402b410c8132110ce54b510ce54b510c8132d0142014e89a219ca96a2190265a2014e3725b341824642014e3725b3418246429071b92d5072a5cb5a970c8c5a970c8c5a929c645060906250718805662014e892219ca96a2190265a2014e3725b241824642014e3725b2418246429071b92d5072a5cb5a970c8c5a970c8c5a929c64506090625071880564065b8646265b8646272a5c31265b9253a8494e832d494e3231494e3231598241891cd5b9253a0c120c4a6ca5b9253a0c120c4a6ca5b92d508053a0c12325b92d508053a0c1232599072a5599071915b92500916e49402632725aa100a7190265c672cc123172cc1231724a7191724a7419724a718972cc839572e326a84029c6409a724a010d72e326a84029d060929a4a74196a4a71918a4a71918ae326a84b86a8432316a8432316a4a71916a4a74196a4a71896a8433956a84029d6a4a010d6a84029d935253a0cb52538c8c52538c8c5253a0cb44940219d4b9660916ad4d5982419d0a100a974d5982419d0a100a974d5982462d5982462d494e322d494e832d599072ad4940252d494021ad5990a13439402190265c64e4b630483508054b57193a3952d5c538c402a5d28acc123238c402a5d28acc123232da929d402da92804a19d0609192da92804a19d0609192cc838c8ada92804c4433952d4433952e4433952e443204cb4014a41c6d4b941c6d4b941ca96ad41c6a100a96acc123241c6a100a96acc12321065b464507188056821902642219ca972219ca9722190265a0284029d134433952e443204cb44029c6d4ba683048c84029c6d4ba683048c8520e36a5ca0e54b56b92d1918b92d1918b92538c8a0c120c4a0e3100acc4029d124433952e443204cb44029c6d4ba483048c84029c6d4ba483048c8520e36a5ca0e54b56b92d1918b92d1918b92538c8a0c120c4a0e3100ac80cb68c8c4cb68c8c4e54b4624cb6a4a750929d065a929c6462929c6462b304831235cb6a4a7418241894e94b6a4a7418241894e94b6a5ca100a74182464b6a5ca100a74182464b320e54ab320e322b6a4a0122da92804c64d4b942014e3204cb8cd5982462d5982462d494e322d494e832d494e312d599072ad5c64e5080538c8134d494021ad5c64e508053a0c1253494e832d494e3231494e32315c64e50968e5086462e5086462e494e322e494e832e494e312e508672ae508053ae494021ae508053b2724a74196a4a71918a4a71918a4a7419689280433a96acc122e5c5660918c5660918c5683952c5683952c5683048c56838c4c56641cac5660906c5683048ce5159824631598246315a0e54b15a0e54b15a0c12315a0e3131599072b1598241b15a0c123322b3048c62b3048c62b41ca962b41ca962b4182448ad071898acc83958acc120d8ad06091945840996838c402a6329840996838c402a6328610672a5610672a56106201563d4219d61062015821660918a0c120c4bd840996838c402a6329840996838c402a6328610672a5610672a5184188054610620157ca2b3048c62b3048c62b4182462929d0662929c6262b320e56292804362b418246515a0c12315a0c1231599072a5599072a5599071915a0e50091683940262219ca96a219ca96a20152e8a20152d9c5cb418246420152d9c5cb41824642190265a29a219ca96a20152e8a219ca96a20152d945cb418246420152d945cb41824642190265a29aa6a4a010c813216e8ca6a4a010c813216e8ca100a972a6a4a010ce85982464a6a4a010ce85982464a10ce54aa10ce54a2843204ca843204ca9a972d0d1840996838c402a5d19840996838c402a5d19840996838c402a5aa9841880559050867584188055ec204cb41c620152e8cc204cb41c620152e8cc204cb41c620152d54c20c402ac7a8433ac20c402b0100a9745100a9745010c8132d6a5cb41d5024a71918a4a7191889280433a972cc122d8b9660918b9660918b9683048b9253a0cb92538c4b96641cab9250086b9683048c5683048c5683048c56641ca956839402568394025c219ca972219ca97220152d8a20152e9c5ab418246420152e9c5ab41824642190265a29c219ca97220152d8a219ca97220152e945ab418246420152e945ab41824642190265a29ca724a010c813216d8ca724a010c813216d8ca100a96aa724a010ce85982464a724a010ce85982464a10ce54aa10ce54a2843204ca843204ca9c96ad0d1840996838c402a5b19840996838c402a5b19840996838c402a5ca9841880559050867584188055ec204cb41c620152d8cc204cb41c620152d8cc204cb41c620152e54c20c402ac7a8433ac20c402b0100a96c5100a96c5010c8132d725ab41d5024a71918a4a7191889280433a96acc122e8b5660918b5660918b5683048b5253a0cb52538c4b56641cab5250086b5683048c5683048c5683048c56641ca956839402568394025a0b320e3231320e32310320e50090c83940256c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkA_3 :
    (verifyStream doneEmpty 25 16 0x1000000002000000020000008010000000400000000400006020000000c00000012800000902000002810000100a00000094000004090000005000000024 0x10000000100000006f08000012000000120000001c80000010000000020000000000000000000000000000001000000000000000000000000000 bsA_3).isSome = true := by
  decide +kernel

private def doneA (n adj forb : ℕ) : Bool :=
  (n == 13 && adj == 0x10000000400000020400000420000000c00000012800000902000002810000100a00000094000004090000005000000024 && forb == 0x200000002000000000000001880000000000000020000000000000000000000000000000000000000000000000000000000) || (
  (n == 15 && adj == 0x2000000020000000018000000400000000400006020000000c00000012800000902000002810000100a00001094000004090000005000000024 && forb == 0x10000000100000006700000002000000120000001c80000010000000020000000000000000000000000000000000000000000000000000000000) || (
  (n == 15 && adj == 0x2000000020000000810000010400000000400006020000000c00000012800000902000002810000100a00000094000004090000005000000024 && forb == 0x10000000100000006708000002000000120000001c80000010000000020000000000000000000000000000001000000000000000000000000000) || (
  (n == 16 && adj == 0x1000000002000000020000008010000000400000000400006020000000c00000012800000902000002810000100a00000094000004090000005000000024 && forb == 0x10000000100000006f08000012000000120000001c80000010000000020000000000000000000000000000001000000000000000000000000000))))

private theorem doneA_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj forb : ℕ} (hd : doneA n adj forb = true) :
    ¬ ValidState G a b n adj forb := by
  unfold doneA at hd
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkA_0
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkA_1
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkA_2
  rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hd) with ⟨⟨rfl, rfl⟩, rfl⟩
  exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkA_3

private def topBsA : ℕ := 0x4188054a4188054a106728049062014e8c494e8304894e3204c89

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem topA_ok :
    (verifyStream doneA 25 13 adjA forbA topBsA).isSome = true := by
  decide +kernel

private theorem caseA_refuted {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) : ¬ ValidState G a b 13 adjA forbA :=
  verifyStream_sound ctx (fun _ _ _ hd => doneA_sound ctx hd) topA_ok

private def bsB_0 : ℕ := 0x8b0833b569c6464569c6253969c6253969ca012969c6252569c640998b12500969c640998b12a10d9b62c20ced5a7191915a71894e5a71894e5a72804a5a7189495a71902662c494025a71902662c4a84364d38c8132d59824645598246456b4e32322b4e32322b4e3129cb4e3129cb4e3204cace3204c850609191506091915ad38c8c8ad38c8c8ad38c4a72d38c4a72d38c8132869c6464569c6464568ce54b169c6253969c6253969ca012968c402a569c6409968ce500969c6201569c64099a2cc12322acc12322ada71918ada3129cada3129cada71894ada33952ada72804ada3100ad1a7191915a7191915a71894e5a71894e5a7190265683048c8a83048c8a869c6462868c4a72868c4a72869c6252868ce54a869ca012868c402b469c6464569c6464569c6253969c6253969c6409940ce54b228ce54b228340e50094e4e50094e406c62c20ced667190265b31a719191469c6253969c6253969ca012969c6252569c6409969c6462569c6201569c6409926d69c6464569c6253969c6253969ca012969c6252569c6409969c6462569c6201569c640996ca2c20d9b5a7191915a71894e5a71894e5a72804a5a7189495a7190265a7191895a7188055a7190265ab3048366d69c646456a0c123169c6253969c6253969ca012969c6252569c6409969c6462569c6201569c640996a0c120da1c640990a0c12322b5a7191915a71894e5a71894e5a71902650d38c8c8ad190265ad38c4a72d38c4a72d3940252d188054ad38c8132d19ca012d38c402ad38c81333190265c519ca9645191915996872804a7272804a7203631610676b338c8132198d38c8c8a34e3129cb4e3129cb4e50094b4e31292b4e3204cb4e32312b4e3100ab4e3204c936b4e32322b4e3129cb4e3129cb4e50094b4e31292b4e3204cb4e32312b4e3100ab4e3204cb6516106cdad38c8c8ad5982462d38c4a72d38c4a72d3940252d38c4a4ad38c8132d38c8c4ad38c402ad38c8132d598241b438c8132d598246456b4e32322b4e3129cb4e3129cb4e3204cada7191915a71894e5a71894e5a72804a5a7189495a7190265a7191895a7188055a7190265a83048366d69c6464568c8132169c6253969c6253969ca012968c402a569c6409968ce500969c6201569c6409998c8132228c8c8a0c8ce54b22b4394025393940253901b16106253961062539624a01296254219d184188054624a010d8b4640996b4640990b4640990b4e3129cb4e3129cb4e50094b4620152b4e3204cb4672804b4e3100ab4e3204cd1a7190265a719026427190264272804a7272804a7235841894e5841894e589508675687b94219ca9610264467b94219ca9610264467b94219d728432317292c20d7292500983dcf508672a584099119cf508672a584099119cf508675ca10c8c5ca4b0835ca4940260e508672a584099688ce508672a584099688c3942014eb94219188e525841ae524a012f8a16c4a9ca16c4a9ca0cb6254a0c120cea0c120c4a1660918a1660906a16c4a84c5065b12a7265b12a7265b0833a196c4a84a1a3204cb5a3204c85a3204cb5a71894e5a71894e5a72804a5a3204c85a7190265a3394025a7188055a71902668d38c8132d38c8132138c8132d39402539394025391ab61062539610625396254219d43dca10ce54b08132e33dca10ce54b08132e33dca10ceb9421918b9496106b9492804c1ee7a8433952c204cb8ce7a8433952c204cb8ce7a8433ae5086462e525841ae524a0130728433952c204c85c6728433952c204c85c61ca100a74728432317292c20d729250097c5686254e5686254e5664312a56609067566090625683048c568304835686254262b32189539321895393218419d0c8625425692804a7292804a729280433a09508053ac734e54b9eb4e54b9ec9a72a5cb4e31292b4e3204cb4e3100ab4e3204cce4d3952e7ad3952e7ad91ca972d38c4a4ad38c8132d38c402ad38c813331a72a5cf5a72a5cf5a71894e5a7189495a7190265a7188055a7190264935a72a5cf5a72a5cf5a71894e5a7189495a7190265a7188055a7190265ab30483667190265ad69ca973d69ca973d69c6252569c640995b4e54b9eb4e54b9eb4e3129cb4e31292b4e3204cb4e3100ab4e3204cb5060906cce3204c85ad3952e7ad3952e7ad38c4a4ad38c8132838c4a73d38c4a73d3940219103952e5096bdc9508675c9610265c9610265c9280435ca494025ee5258419d5086409914219026549280435c87c9a728043204cb8487c9a728043204cb84832d4928043231f26c8304831287c9a72a832d421a87b12a12e43e2d39402190265c243e2d39402190265c24196a494021918f8b64182418943e2d3954196a10d43d895097308132e0b08132e08312a5990b083100ab1250086bd0e934e5008640997090e934e500864099709065a9250086463a4d9060906250e934e55065a84350e625425e8745a728043204cb848745a728043204cb84832d4928043231d16c830483128745a72a832d421a87312a12f610265c1610265c106254b32161062015624a010d7106252e0906252e0a54219daa54219da810265a84b20c204c87c16a100a76cc204c87c16a100a76cc20c4a5ac4a96642c4a96642c4a8433ac4940252c20c402ac4a9707ac494021b34a8433b54a8433b520c4a5c14a9707a1204cb50963081321d05a84029db3081321d05a84029db30831296b12a5990b12a5990b12a10ceb1250094b083100ab12a5c1cb1250086cd2a10ced52a10ced52a5c1c84831297048132d4258b508676ab508676a0b508054ab3048312b525841ab524a0130690676c6490676c64a54b8390906252e090265a84b16609189280433b63296609189280433b632816a100a95660906256a494026128b46252d8b4672804a4b0813228b4672804a4b0813228b4672a58b4640998b4e50098b4620158b464099934640996b4640990b4640990b4620152b4e3204cb4672804b4e3100ab4e3204cc5a7190265a71902642719026427280432235496106756832d4219d32d421913048312932d4961142e1269ca010c81321f2e1269ca010c81321f2cc8524a010c8c849b2cc120c4ae1269caacc85086ae0c4a84b9708b4e5008640990f9708b4e5008640990f96642925008646422d966090625708b4e556642843570625425cc204c87ac204c87a0c4a9065ac20c402ac494021b05ba4d394021902643e5ba4d394021902643e5990a494021918e936598241895ba4d3955990a10d5b98950982dd169ca010c81321f2dd169ca010c81321f2cc8524a010c8c745b2cc120c4add169caacc85086adcc4a84c1840990f5840990f4189520cb58418805589280435c4189487a4189487a9508676a9508676a040990a12c7b08132e0f4284029db308132e0f4284029db312a4196b0831290b12a4196b12a10ceb12a43e0b083100ab1250094b1250086cd2a10ced52a10ced4831290f52a43e0b4813214258c204cb73d0a100a76cc204cb73d0a100a76cc4a9065ac20c4a42c4a9065ac4a8433ac4a90f72c20c402ac4940252c494021b34a8433b54a8433b54a90f72d20c4a43d204c85096214219daa14219da821420152a0c120c4a1496106a1492804bda419db192419db1929521ee5a4189487a40990a12c41824624a010ced8ca41824624a010ced8ca0428402a541824189429250097ca2d19ca01292c204cba2d1894862d19ca01292c204cba2d19ca962d1902662d3940262d1880562d1902664d190265ad1902642d190265ad188054ad38c8132d19ca012d38c402ad38c8133169c6409969c6409909c6409969ca010c88d5a92c20cea0c8508674c8508644c120c4a4c852584569280433a92804322020152c22a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_0 :
    (verifyStream doneEmpty 25 14 0x8000000210000000400000020400001420000000400000202800000902000002810000100a00000094000004090000005000000024 0x28000000000000009800000028000000b0000000000000000000000000000000000000000000000000000000000 bsB_0).isSome = true := by
  decide +kernel

private def bsB_1 : ℕ := 0x14219db054219db054219daf54219daf54219026542190265c950ced82950ced82950ced7a950ced7a950c8132950c8132e100a76c1100a76c1100a76bd100a76bd043610264436102645428c1895068c19daf68c19daf68c19ca968c190264c12306250c20c4a82c20ced7ac20ced7ac19ca952c189506ac188054ac188053a30672804b083100a945b0625415b0676bd5b0676bd5b0831295b0833b55b0672a55982419d598241895b062015a216609183129253b61216609183129253b5f216609183129253b5f216c1894a16c19daa166090676c142015320c120cea0c120c4a16c19caa1660918d16c1895056c19daf56c19daf56c19ca95660906250c20c4a82c20ced7ac20ced7ac188054ac19ca0122d0c1895050c19daf50c19daf50c20c4a50c20ced50c19ca9506090675060906250c1880568b4182460c4a494ed84b4182460c4a494ed7cb4182460c4a494ed7cb4306252b430676ab4182419db0508054cb304833ab3048312b430672ab4182463443062541430676bd430676bd430672a5418241895b08312a0b0833b5eb0833b5eb06201528c19ca012819ca9541189506bd189506bd0641a7189495a7280435a719026469c6201569c6409983d253b5f15253b5f154219db054219026542190265c929daf8a929daf8a950ced82950c8132950c8132e10ced7c510ced7c5100a76c1043610264436102645462b3048c1894929db0a2b3048c1894929db0a2f69ca962b3048362f834e54a84361026a2f69c6262f834e562f834e54a84361026a2b3048c6718a0c123062524a76c28a0c123062524a76c28bda72a58a0c120d8be0d3952a10d8409a8bda71898be0d3958be0d3952a10d8409a8a0c12319c5f069ca95f069c6447b4e50097b4e31291ed3940262d38c4a4ad394021ad38c8132f69ca012d38c402ad38c813307d1833b60d183129ed1833b60d1833952d183204c982460c4a18419db05841894f58419db0583129ed5833952a583100a9583100a7460ce50096106201528b60ced82b60c4a7ab60ced82b610676ab6106252b60ce54ab304833ab3048312b60c402b442cc123062524a76c242cc123062524a76be42cc123062524a76c242d833b542d8312942cc120ced7a8402a64182419d4182418942d8339542cc1231a2d833b60ad83129ead833b60ad833952acc120c4a18419db05841894f58419db0583100a95833940245a1833b60a183129ea1833b60a18419daa1841894a1833952a0c120cea0c120c4a183100ad1683048c1894929db09683048c1894929daf9683048c1894929db096860ced56860c4a568304833b5ea100a9966090675660906256860ce55683048c68860ced82860c4a7a860ced82860ce54a83048312b610676c16106253d610676c160c402a518339402503129ed8233952a7a3129ed820c83da72804a5a7189495a7280435a7190265a7188055a7190266034e31292b4e50086b4e3204c8d38c402ad38c8132f6b925009525250095252a10daf52a10daf412a100a75d2508676bd508676bd524a71b5524a010d508640995086d3955086409993da72a5cbda72a5cc1ed38c8bda3204cbda3100abda3204cc60f69ca972f69ca972f69c6462f68c8132f68c402af68c813317b4e54b97b4e54b907b4640997b4620157b4640998392a10daf52a10daf52a1902652a190265c929c6d7a929c6d7a21b4e54a21b0813221b0813229ed188054ad38c8132d19ca012d38c402ad38c8132f69c6201529c6c204c9c6201529c6c204c8d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_1 :
    (verifyStream doneEmpty 25 15 0x2000000008000000018000000400000020400004420000000400000202800000902000002810000100a00001094000004090000005000000024 0x100000001000000066000000028000001000000019800000028000000b0000000000000000000000000000000000000000000000000000000000 bsB_1).isSome = true := by
  decide +kernel

private def bsB_2 : ℕ := 0xd3048c434e3100a954a3048c434e3100a954a3048c434672804a4ba3048c434672804a4ba321a3231304833b53048c43558c8132188d394025493940254938c4a4b938c4a4b90e32310641b2928433b593d840990d38c4a4ba93d840990d38c4a4ba92843231928402a593d8409993d8418993d8409924a4940266d69c6254969ca012968ce54b968ce54b969c6254968c402a568c8132169c6409968ce500969c6201569c64099a0c4a93d8b4e5009524e31292e4e31292e4e5009524e32310641b2620cba4949280433b6620cba49a7188054ba620cba49a7188054ba620c120c4a494ed95261062015188304835f269ca973269ca973250864632508054b2508053a1269ca01325086463269ca01346c9ec41824188054ba6c9ec41824188054ba69c625256c94219169c6409969c6201569c640996c9ec20d9a84029da9238c4a4b938c4a4b99284323138c8c41992843231929250096982419da982463da7188054aa5182463da72804a925d182463da72804a925d182419da86431ed3ab6b4e312a4b506090672804a925d3506090672804a925d35060918b4e3204cb4e3100ab4e3204cb5060906d1a7189499271894972718949721c64620c872a64a12d4a8432314940219d928402a5ca8402a5c8292538c8a843204c8a10c8132a494021b2304833b5304833b53048c7c9a7188054ba3048c7c9a7188054ba166090676a6090676af620c120ce50094974f620c120ce50094974f620c122b06106a4b96106a4b9184188055ef610676af610676af620c120ce50094974f620c120ce50094974f6106a4af430833af4308132f610672af620c1234430833b5430833b56106a4b96106a4b9610620157b0813216bcc120ced4c120ced4c1231f369c620152e8c1231f369c620152e90c7cda756c204c85af304833b5304833b53048c7c9a7188054ba3048c7c9a7188054ba431f269d5b4e3231e8d38d4972d38d4972d38c4a4ad38c8132d38c402b2430833b5430833b5783083525cb083525cb083100a8f304833b5304833b56106a4b96106a4b9043566090676ac20d4972c20d49726090676a85990c7b55982463da7188054ba5982463da7188054ba5a0c12315a0c1231ed38c402a65982419d598241a95a18f69d9acc120ced4c1231ed38d420152e8c1231ed38d420152e8c120ced43218f69d5b5ec20ced92c20ced92c20d4972c20d49723083100a8f934e3525cb4e3525cb5060918b4e31292b4e3204cb4e3100ab4e3204cc9af610676c9610676c96106a4b96106a4b91841880547c9ec4182419ca01292e9ec4182419ca01292e9f269ca95f269c6447b0833957b1060919b4e3231eca4d3952e64d3952e64d190265841880564d190265ed19ca972d19ca97234620152b4640990b4e3204cb4e3100ab4e3204cca0e4a84029da3204cba0e4a84029da3204cb9c950c8c5c9508645c950c8c60e494026307412a100a768c8132e7412a100a768c8132e725432317254219172543231741250098b925009436a18409973925009436a18409970e4a86462e4a84322392a1918b9250094c1660918869c6a100a97460918869c6a100a974643464626090676a6091886ab190264311a71894972718949721c64620c8352538c8c525008674432310652538c8c4538c1231ed38c402a5d18c1231ed38c402a5d18c120c4a507190265a72a5421918f4196e8c72a5421918f4196e8c71918f4196e49402547190264272a5cb3235883048339402525cb98832dd158832dd14184188054620c120d79ca010c813218f5ba31ca010c813218f5ba31ca972dec4182418951c6409969ca972cc9ca01292e5bd8830493542014ed7b08132dd1942014ed7b08132dd19421918f54929c64542014ed7b0813216e9421902654928043607191887a72a5421918f4196e8c72a5421918f4196e8c71918f4196e494025472a5cb323506090675ec4196e8ac4196e8ac42dc9523083100a8c418241af6106b7456106b74518832c67584188055e71acc87a72a5421918f4196e8c72a5421918f4196e8c71adc95235841add15841add150c20c4a50609067584188055ec20d6e8ac20d6e8a60906252196e494ea1c92804a47254219d05c4640990c5a72a5d19272a5d19271918832e2e49402541c64620c9ca972cc8d9308132e2e4940219db31065c64b106090672a550945d3083100ab083394025425172cd31060906bce54ba324e500950945cb3048c8e3231064e54b9664e500950945cb321849a45660918c56e494ec5cb3048c5c92804c5660918c5c95086c5c92804ca328a5cb30483394025528a542014e3204c86528b9253b28b9664328b92a100a7191883528a5cb3328a5421b28a4a01339452e5982419ca012a920c12319218419d921840999452e5999452a10d945250099ca292804a62e5990c6295086762e5982448a4a010d8b925009945c92804a5cb3048c5c9508675c95086441cb3048c5c9280435cb3218462e494e32314940219d494e32314b9660915182419da982463e6d38c4a4ba1182463e6d38c4a4ba131f369ca972843204d30833952a0c120ced4c120ced4cb7b08339402525d08cb7b08339402525d098419ca9508610676a8610676af0620c120ce500949742620c120ce50094974218419ca9584188054620c120d7b5a72a5d05a72a5d05a71894e5a72a5ca10c8132d0c9a7189495af610625a7188055a7190265af621660906253925a66090676a60918f69c620152e8460918f69c620152e846090676a64308312190c7b4eadad3952e82d3952e82d38c4a72d4182462d38c4a4ad38c8132d4308312d38c402ad38c8132d418241b369c6253a09c6253a08719188327188054a1ca97284b610724a76b0724a76b05990f610672804a4d0728433b07284323072542014e3231e835059824630725421b0724a0133610265c1620cb83949280433b6620cb83949280433b6620c120ce500949742610672a561062015188304835ee508676ae508676b069c620152a7416609191c64620c9c6201529c620152a7416609191ca97284b5ca10c8c5c9508675c950864472843231724a010d7292500982843204cb92a10c8c52500867412a10c8c52a100a75cc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_2 :
    (verifyStream doneEmpty 25 15 0x2000000008000000110000000400000020400004420000010400000202800000902000002810000100a00000094000004090000005000000024 0x100000001000000066080000028000001000000019800000028000000b0000000000000000000000000000001000000000000000000000000000 bsB_2).isSome = true := by
  decide +kernel

private def bsB_3 : ℕ := 0x34c12316d38c402a5528c12316d38c402a5528c12316d19ca01292e8c12316d19ca01292e8cb68c8c4c120ced4c12316d503204cb6234e5009524e5009524e31292e4e31292e40e32316646ca4a10ced64f610265b4e31292ea4f610265b4e31292ea4a10c8c64a100a964f6102664f6106264f610264929250099b5a7189525a72804a5a33952e5a33952e5a7189525a3100a95a3204cb5a7190265a3394025a7188055a71902668312a4f62d3940254938c4a4b938c4a4b9394025490e32316646c98b32292524a010ced98b3229269c620152e98b3229269c620152e86106201562cc120c4a494ed95262cc120d7c9a72a5cc9a72a5cc9421918c9420152c942014e925086463269ca01249a72804d1b27b166090620152e9b27b166090620152e9a7189495b2508645a7190265a7188055a7190265b27b08366a100a76a48e31292e4e31292e64a10c8c64a10c8c4e32316664a494025a6090676a60918f69c620152a9460918f69ca012a497460918f69ca012a49746090676a196c7b4ea1ad38c4a92d5982419ca012a4974d5982419ca012a4974d5982462d38c8132d38c402ad38c8132d598241b469c6252649c62525c9c62525c81c6462cc9ca99284b52a10c8c5250086764a100a972a100a9720a494e322a10c81322843204ca9250086c8c120ced4c120ced4c1231f269c620152e8c1231f269c620152e84182419da982419dabd8b3048339402525d3d8b3048339402525d3d8b3048a01841a92e5841a92e5841880547bd8419dabd8419dabd8b3048339402525d3d8b3048339402525d3d841a92bd6c20cebd8419cabd6c204cbd8b3048d16c20ced56c20ced5841a92e5841a92e584188055ec204cb42f304833b5304833b53048c7cda7188054ba3048c7cda7188054ba5b1f369d4308132d0bcc120ced4c120ced4c1231f269c620152e8c1231f269c620152e96c7c9a750d38c8c7a34e3525cb4e3525cb4e31292b4e3100ab4e3204cc96c20ced56c20ced5e0c20d4972c20d49723083100abcc120ced4c120ced5841a92e5841a92e416d304833b56106a4b96106a4b9304833b55a1065b1ed5060918f69c620152e9060918f69c620152e90b3048c50b3048c7b4e3100a9906090675060906a50b63da7668304833b53048c7b4e3508054ba3048c7b4e3508054ba304833b50cb63da750d7b1660906a100a76ca7b1660906a100a76ca7b08132da7188054ba7b08132da7188054ba7b166091430833b64b0833b64b083525cb083525c8c20c402a3e4d38d4972d38d4972d5982462d38c4a4ad38c8132d38c402ad38c81332698241b6498241b64bd8b3048339402525d3d8b3048339402525d3d8b3048a18419db258419db25841a92e5841a92e4610620151f27b166090672804a4ba7b166090672804a4ba7c9a72a57c9a71917b0833951ec5982466d38c8c7b2934e54b9934e54b99346409961062015934640997b4672a5cb4672a5c8d188054ad190265ad38c8132d38c402ad38c813328392a100a768c813228392a100a768c81322725432317254219172543231839250098c1d04a84029da3204c89d04a84029da3204c89c950c8c5c9508645c950c8c5d04940262e4940250dab6102644e4940250dab6102644392a1918b92a10c8b92a19188e494025304182462da71a8402a5d182462da71a8402a5d196d1918982419da982462daa0640996c469c62525c9c62525c81c6462cc8d494e32314940219d494e323110c8c59914e304833b5304833b532d8f9b4e3100a974232d8f9b4e3100a974230483129c929db37b232d8418910b610676ab610676af304833b5304833b57b166090672804a7427b166090672804a74232d841897b166091403166090672804a4ba13166090672804a4ba10c20ce54ac20c402a31660906bdad3952e82d3952e82d38c4a72d3952e508640990b64d38c4a4ad38c8132d7b08312d38c402ad7b16830483129c92d3304833b53048c7b4e3100a97423048c7b4e3100a9742304833b50cb610624cb63da750d69ca974169ca974169c625396acc123169c6252569c640996ad8418969c6201569c640996acc120d9b4e3129d04e3129d040e3100a94e3231664e54b9425b0839253b5839253b5820cb7b083394025268394219d83942191820c12318392a100a71918f59a8392a10d839250099b0813220b166441ca4940219db3166441ca4940219db0c20ce54ac20c402ac5982419ca01292e84c598241af728433b5728433b5834e3100a953a083048c8e3100a953a083048c8e3100a94e3231664e54b9425ae5086462e4a8433ae4a84322e508646239250086b9492804c1cc7b4e5008640990e8cc7b4e5008640990e8c60906252b38c813213952a10c8c7acc87463952a10c8c7acc874638c8c7acc8724a012a38c8132d3952e4191ac5982419ca01292e44c5990e8ac5990e8a03083100ab1660906bce5008640996c7a1d18e5008640996c7a1d18e54b90f62cc120c4a8e3204c84e54b9064e500949721ec598249aa100a76bd840990e8ca100a76bd840990e8ca10c8c7aa494e322a10c8132a100a76bd840996874a494021b038c8c5bd3952a10c8c7acc87463952a10c8c7acc874638c8c7acc8724a012a3952e4191ab304833af62cc874562cc874562d0e4a906106201562cc120d7b08343a2b08343a28c599033ac20c402af38d065bd3952a10c8c7acc87463952a10c8c7acc874638d0e4a91ac20d0e8ac20d0e8ab6106252b304833ac20c402af6106874561068745304831290c8724a756e4940252392a10ce822328a5c830483394025528a542014e3204cb6528b9253b28b9065b28a5c83328b92a100a71918b3528a5421b28a4a01339452e4182419ca012a92cc123192d8419d9452e41992d840999452a10d945250099ca292804a62e4196c6295086762e4182448a4a010d8b925009944640996c5a72a5d19272a5d19271918b3222e49402541ca9720c9c6462cc8d930813222e4940219db31664464b0833940254251720d3083100ab166090672a550945d31660906bce54ba324e500950945c83048c8e54b9064e3231664e500950945c832d849a45060918c50e494ec5c83048c5060918c5c92804c5c95086c5c92804ca2e4940252e4182462e4a8433ae4a84322e41824620e494021ae4196c231724a7191888640990a4a010cea4a71918a5c83048a92a10c8c5250086752a10c8c412a100a75cc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_3 :
    (verifyStream doneEmpty 25 15 0x2000000008000000810000010400000020400004420000000400000202800000902000002810000100a00000094000004090000005000000024 0x100000001000000067080000028000001000000019800000128000000b0000000000000000000000000000001000000000000000000000000000 bsB_3).isSome = true := by
  decide +kernel

private def bsB_4 : ℕ := 0x20c20c4a5af6106252d189527b1394025496a92e4196a92e4196a8402a5c829250086a92538c8a84369caa843204cc8e3204cb4e3204cb438c4a4b9038c4a4b91ab724a0129a1c6409969ca9745664518418951c6409969ca010c8132e2e45191ca010c8132e2e45191ca01292e8acc8a3093506090672804a4ba2b84197172542014e32324197172542014e3232106090674439250094392a10d43925009a1c6409969ca9745664418418951c6409969c6409909ca010c8132e2e44191ca01292e8acc8830934e3204cb4e54ba2b321ec20c4a8e3204cb4e50086409971721ec8e3204c84e5009497456643d849ae49402520e4a8433ae8acc12285a84029daa92e4196a8402a5ca92e4196a84029daa92538c88a10c8132a494021b26a8432320a92e4196a8402a5c8a494e322a10da72aa10c813326106d39402525c832e5990e4a9610264395990e4a84029da32326106201581c6409969c64641664392500951c62525c9c64099687189497235905c5c858409971724a768c4a9840990e5841b4e500949720cb984188055e719026427191905990e49402547190265a7190265a728043204c8745706435c92804a5c95080538c8132e0c9c9508675d159824502d42014ed549720cb5420152e542014ed549720cb54929c64450864099524a010d935421918f549720cb5420152e4524a71915086d395508640999308369ca01292e41972cc87254b081321cacc872542014ed19193083100abce3204cb4e3231eb321c92804a8e31292e438c8132d38c4a4b91ac7ae2e42c204cb8b9253b46254c204c872c20da72804a4b9065cc20c402b038c8132138c8c7acc8724a012a38c8132d394021902643a2b7b238c8132d1ae4940252e4a84029c640996f64e4a8433ae8acc1228167190265a1c64099748b92500951c62525d1a2d0609191c62525d1a2d0609191c6409969ca01292e8d16830493438c8132d38c8132e71724a012a38c4a4ba335a0c123238c4a4ba335a0c123238c8132d39402525d19ad060926ad06090672804a4ba32d06090672804a4ba32cc87254ad060918acc120ceb083100aad060906c1683048339402525d19683048339402525d19664392a5683048c5660906758418805568304835e00b8a8402a62a84369ca98b9060919284369ca98b9060919292538c8a84369caa843204cc8e3129314e3204cb43a292804a8e3100a98b90b3048c8e3100a98b90b3048c8e3204cb46c542014ed190265a1d19421b4e54ba283048c9421b4e54ba283048c94929c645421b4e5542190266472a5c88a7190265a22e49402547188054ba2859824647188054ba2859824647190265a362e4940252e4182462e4182462e4a8433ae42cc1220e494021ae42cc12313048312900c8724a74321c950959c6409909c6409969ca9720c120c4a5ce31ca0129738b90609191ca0129738b90609190d38c813213952e418241894b94638c8132d3940252e51720c12323940252e51720c12321a7190264272804a5c1840990e8c72804a5c1840990e8c7190265a72a5c830483129706434e3204c84e50094b7b081321d18e50094b7b081321d18e54b9060906252dec8e3204cb4680190e494eac640996a100a97220c9a7190265a72804a598246410e8c72804a598246410e8c719026420d3220c20ce5009497463220c20ce500949746525c8831321c929d58c8132d420152e43d934e3204cb4e50094b3048c7a1d18e50094b3048c7a1d1838c813211a643d8419ca01292e8c643d8419ca01292e8ca4b90f626439253ab07254219d724a012932d4929d44651724a71894b3048ca51724a71894b3048ca51724a76514b9065a84029c64a514b9066514a9666514a843651494026714b9065a84029c646514b9065a84029c646514a8433b1720c123149402531494021b1724a01328cc251439250094b3048ca51439250094b3048ca51724a7651418246514392a651720cb6514196a65143925651725426725a8433b55a8433b5934e50094b945c83048c8e50094b945c83048c8e54b9064e3129664e50094972232598249b14182463141824631439253b1720c12245c92804c5c95086c5c92804ca2e4182462e4182462e4a8433ae4a84322e49402520e494021ae4196a131494e3231494e32314940219d12e418245483048312e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_4 :
    (verifyStream doneEmpty 25 17 0x100000001000000003000000008000018010000000400000020400004420000040400000202800000902000002810000100a00000094000004090000005000000024 0x4000000040000001b0080000500000006f080000128000001000000019800000128000000b0000000000000000000000000000005000000000000000000000000000 bsB_4).isSome = true := by
  decide +kernel

private def bsB_5 : ℕ := 0x1a72a5d15a72a5d160d3952e5a7189495a71902660d394025a7188055a71902668d3952e8ad3952e8ad38c4a72d38c8c7ad38c4a4ad38c8132d8308312d38c402ad38c8132d83d841b41a72a5d15a72a5d1469c64099610672a56106201569c6409961062015835a72a5d15a72a5d15ed3952e5a7189495a7190265ed394025a7188055a71902668d3952e8ad3952e8ad38c4a72d38c8c82d38c4a4ad38c8132d7b08312d38c402ad38c8132d7c1841b41a72a5d15a72a5d1469c64099610672a56106201569c64099610620157b48b925008676acc12328b925008676acc12328b9421918b9253b58b92aa34e50086409a8b92a10d8b925009934e54ba2b4e54ba2b4e3129cb5660918b5660918b4e312928d38c813234e3100ab4e3204cb5660906d20c204cb69c62525d1a0c204cb69c62525d1a0d3952e60c20c4a60c204cb60d5982460d3940260c20ce54834e5009a34e54ba2b4e54ba2b5660918b4e3204cb0833952b083100ab4e3204cb5660906c1ec204cb69c62525d19ec204cb69c62525d19ed3952e5ec20c4a5ec204cb5ed598245ed394025ec20ce547b4e5009a34e54ba2b4e54ba2b5660918b4e3204cb0833952b083100ab4e3204cb5660906bc1a45c9280433b506091945c9280433b506091945ca10c8c5c9551a728043204d45c929dac5c95086c5c92804c9a72a5d15a72a5d15a71894e5a83048c5a83048c5a718949469c640991a7188055a7190265a83048369061026434e31292e8d061026434e31292e8d069ca973061062530610264306a0c12241a72804c18419cac1a72804d1a72a5d15a72a5d15a83048c5a71902658419ca9584188055a7190265a83048360f61026434e31292e8cf61026434e31292e8cf69ca972f6106252f6102642f6a0c1223da72804bd8419cabda72804d1a72a5d15a72a5d15a83048c5a71902658419ca9584188055a7190265a8304835e0d38c4a74538c4a74500e3100a943952e5096c58409971724a010ced98409971724a010ced984099714610672a56106201563d71729250086409a61062015820cb8b92a100a719193d8409971724a010ced98409971724a010ced98409971418419ca9584188054610620157b5a72a5d15a71894e5a83048c5a83048c5a7189495a7188054a9d1598249a7190265a832e2e5a7188055a7190265a83048366d38c4a74538c402a54e8acc123238c402a54e8acc123238c4a74538c402a50e54b9425b15991172542014e32327b0813222e4940219db30813222e4940219db308132228c7a22e524a010c8134c20ce54ac20c402ac20c402b061026445c9280433b661026445c9280433b6610264450610672a561062015184188055ed69ca974569c625396acc12316acc123169c6252569c620152a7450609269c640996acc88b969c6201569c640996acc120d9b4e3129d14e3100a953a283048c8e3100a953a283048c838c402a538c4a7453952e5096c5ca10c8c5ca10c8c5c9508675c95086441c9280435ca4940262a10c8132e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_5 :
    (verifyStream doneEmpty 25 17 0x100000001000000006000000008000018010000000400000420400004420000000400000202800000902000002810000100a00000094000004090000005000000024 0x4000000040000001b1080000500000006f080000128000001000000019800000528000000b0000000000000000000000000000005000000000000000000000000000 bsB_5).isSome = true := by
  decide +kernel

private def bsB_6 : ℕ := 0x20c20c4a5af6106252d189527b1394025496a92e5990a92e5990a8402a5c829250086a92538c8a843204ca84369cac8e3204c84e3204c8438c4a4b9038c4a4b91a8724a0129a1c6409909ca9745065d18418951c6409909ca010c813222e5d191ca010c813222e5d191ca01292e8a0cba3093566090672804a4ba2885991172542014e32325991172542014e32321660906745b9250095b92a10d5b925009a1c6409909ca9745065c18418951c6409909c6409969ca010c813222e5c191ca01292e8a0cb830934e3204c84e54ba2832dec20c4a8e3204c84e5008640991172dec8e3204cb4e500949745065bd849ae49402520e4a8433ae8a0c122b4284029daa92e5990a8402a5ca92e5990a84029daa92538c8a843204c8a494021b26a8432320a92e5990a8402a5c8a494e322a10c8132a10da72b26106d39402525cb3224196e4a9610265b94196e4a84029da32326106201581c6409909c64641065b92500951c62525c9c6409908718949723590445cb58409911724a768c4a9840996e5841b4e50094972cc8984188055e7190265a7191904196e49402547190264271902642728043204cb745106435c92804a5c95080538c813220c9c9508675d141824562142014ed54972cc85420152e542014ed54972cc854929c64542190264524a010d935421918f54972cc85420152e4524a7191508640995086d3959308369ca01292e599120cb7254b08132dca0cb72542014ed19193083100abce3204c84e3231e832dc92804a8e31292e438c8132138c4a4b91ac7a22e5ac204c88b9253b46254c204cb72c20da72804a4b96644c20c402b038c8132d38c8c7a0cb724a012a38c8132139402190265ba287b238c813211ae4940252e4a84029c640990f64e4a8433ae8a0c122b10719026421c64099148b92500951c620152e8d10609191c620152e8d10609191c6409909ca01292e8d10b30493438c8132138c8132271724a012a38c402a5d19a0c123238c402a5d19a0c123238c8132139402525d19a1660926a166090672804a4ba32166090672804a4ba320cb7254a1660918a0c120ceb083100aa1660906c10b3048339402525d190b3048339402525d19065b92a50b3048c506090675841880550b304835e0088a84029da3204c85ba3284369ca972d060919284369ca972d060919292538c8a843204ca84369cac8e54b9714e3204c85c5c92804a8e3100a9745683048c8e3100a9745683048c8e3204c846c542015315421b4e54b9683048c9421b4e54b9683048c94929c64542190265421b4e5647189498a71902642dd149402547188054c5cb41824647188054c5cb418246471902642362e4940252e5982462e5982462e4a8433ae5a0c1220e494021ae5a0c12313048312900cb724a7432dc950941c6409969c6409909ca972cc120c4a44e31c620152e8cd0609191c620152e8cd0609190d38c8132d3952e598241894894638c8132138c402a5d1920c123238c402a5d1920c12321a7190265a72804a441840996e8c72804a441840996e8c7190264272a5cb30483129106434e3204cb4e5009487b08132dd18e5009487b08132dd18e54b96609062521ec8e3204c84680196e494ea0640990a100a972e0c9a7190264272804a418246416e8c72804a418246416e8c7190265a0d32e0c20ce50094974632e0c20ce500949746525cb83132dc929d40c81321420152e5bd934e3204c84e5009483048c7add18e5009483048c7add1838c8132d1a65bd8419ca01292e8c65bd8419ca01292e8ca4b96f6265b9253a803214219d724a01293214929d5c66128adc92804a418246528adc92804a418246528b9253b28acc12328b9664328acc85328adc95328adc92b28b92a1339214219daa14219dac9a71894972e32418246471894972e3241824647189483272a5cb3272804a4b971920c124d8acc12318acc12318adc929d8b9660918b92500922e4a84362e49402651945c929c62520c1232945c929c62520c1232945c929d9452e5990a100a71929452a4199452e5999452a10d945250099c52e5990a100a71919452e5990a100a71919452a10cec5cb3048c5250094c5250086c5c92804ca2e5982462e5982462e4a8433ae4a843220e4940252e494021ae5990a131494e3231494e32314940219d12e5982454e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_6 :
    (verifyStream doneEmpty 25 17 0x10000000100000000a000000008000018010000040400000020400004420000000400000202800000902000002810000100a00000094000004090000005000000024 0x4000000040000001b5080000500000006f080000128000005000000019800000528000000b0000000000000000000000000000005000000000000000000000000000 bsB_6).isSome = true := by
  decide +kernel

private def bsB_7 : ℕ := 0x5982419d7a0c120cebd84189535909a92e5909a92e5841895341841880546426a10d7cd6609067608304833b06106254d63e6a4b963e6a4b96106254d06106201518f9a84361364166090672804a9b66426a4b96426a4b9610620151909a8435ec820c120ce5009536cc84d4972c84d49723083100ab2135086be6d3952e66d3952e66a10c8c420c7acc120ce5009536cc7cd4972c7cd4972c20c402a31f35086c18f4182419ca012a6d98f9a92e58f9a92e46106201563e6a10d84da72a5ccda72a5ccd42191883d42014ed427369ca973369ca97335086463350864633508054b3508053b36acc123369ca0124da72804d1ab3048c5ab3048c67369ca973369ca97335086463350864633508054b3508053b36a0c1224da72804cda72804d1a83048c5a83048c667189497271894973350864633508646213524a012d6996d83083394025267196d8308339402525d196d8308339402525d182419da86090676a65b60c22832daf610672804a4ce32daf610672804a4ba32daf610672804a4ba0c120ced4c120ced4cb6bd84500d321b0610672804a4ce321b0610672804a4ba321b0610672804a4ba304833b50c120ced4c86c184566435ec20ce5009499c6435ec20ce500949746435ec20ce50094974182419da982419da990d7b08ac1a7189499a71894972718949720072a66a12d4a8432314a8432314940219d9a8402a5ca8402a5c80a494e322a10c81322843204ca9250086ccc120ced4cb99db0610620152e8cb99db0610620152e8c120ced442d4219daacc12320d38c402a5d2cc12320d38c402a5d2d421918ad421918ad4201528b30483122d492804cda6090676a65cced7b083100a97465cced7b083100a974182419daa16a10ced5660918f69c620152e9660918f69c620152e96a10c8c56a10c8c56a100a945982418916a4940266d32d421b53048369ca0129738ba0cb9c5c95080538c8c8cb9c5c95080538c8c8cb524a750832d421b53048c9ad421b4e54ba3048c9ad421b4e54ba032d4929d42cc120da82d421918ad421918ad4201528b3048312b524a013359824641a7188054ba59824641a7188054ba5a8432315a8432315a8402a55a8436c1598241895a9250099acc1231ed38c402a5d2cc1231ed38c402a5d2d421918ad421918ad420152ad421b5eacc120c4ad492804cc1a7190265a7189497271894972071894b323584099709392a10ced984099709392a10ced9905a92e584188055909392a100a7190269905a8435ec204cb845c9508676cc204cb845c9508676cc82d4972c20c402ac845c95080538c8134c82d421af5a8433b55a8433b505a843231610620158360c20ced60b3048c7b4e31292ea0b3048c7b4e31292ea0b3048c7b4e3100a9a0b5086760b5086460c20c4a60b50805482cc120d82d4929da2d4219daacc1231ed38c402a5d2cc1231ed38c402a5d2d421918b083100ac1ad19ca972d19ca972d190265ad1902642d188054ad1894b82d38c8132d19ca012d38c402b332d421b53048c82d421b4e54ba3048c82d421b4e54ba0cb524a75031297062d38c4a4b938c4a4b938c8132d0e31296646b08132df27254219db308132df27254219db31eb525cb083100ab1f272542014e3204d31eb5086c1840996f8b92a10ced9840996f8b92a10ced98f5a92e5841880558f8b92a100a71902698f5a84360b508676ab508676a0b5086462c20c402af6bd8419dabd660919069c62525d3d660919069c62525d3d660919069c6201533d6a10cebd6a10c8bd841894bd6a100a8f598241af5a9253b45a8433b559824641a7188054ba59824641a7188054ba5a843231610620157b5a33952e5a33952e5a3204c85a3204cb5a3100a95a31296f5a7190265a3394025a7188056665a8436a60918f5a84369ca97460918f5a84369ca974196a494ea06252dec5a71894972718949721c6409969c6252cc8d724a76cd74a6d3940252cc123274a6d3940252cc12327254219174a6d39574a6d599724a010d7254b69d8b9253b66ba3369ca01296609193a3369ca0129660919392a10c8ba3369caba336accb9250086b92a5b4ec81ab3048c5ab3048c5a7189495ab508645a7190265a7188055a7190265ab30483667189497271894972b5086462b5086462b524a012d508054b9508054b9014219026566090676a644ced83083100a974644ced83083100a9746090676a2d0a10ced5060919069c620152e9060919069c620152e90a10c8c50a10c8c50a100a944182418910a4940266d304833b5322676bd84188054ba322676bd84188054ba0c120ced568508676a83048c7b4e3100a97483048c7b4e3100a97485086462850864628508054a20c120c488524a01336990a10da98241b4e5009489c5d0644e2e4a84029c6464644e2e4a84029c64646429253ab5990a10da982464d0a10da72a5d182464d0a10da72a5d0190a494ead060906d410a10c8c50a10c8c50a100a9441824189429250099a0c12320d38c402a5d20c12320d38c402a5d21421918a1421918a1420152a1421b60a0c120c4a1492804cd060918f69c620152e9060918f69c620152e90a10c8c50a10c8c50a100a950a10daf5060906250a49402660d38c8132138c4a4b938c4a4b9038c4a4191ac204c8849c9508676cc204c8849c9508676cc8214972c849c95080538c8134c20c402ac821421af610264422e4a8433b6610264422e4a8433b66410a4b96422e4a84029c6409a610620156410a10d7a14219daa14219da821421918b083100ac1b0610676b04182463da7189497504182463da7189497504182463da7188054d0428433b04284322410a100ac1841894c1060906c10a494ed10a10ced5060918f69c620152e9060918f69c620152e90a10c8c5841880560d68ce54b968ce54b968c8132168c8132d68c402a568c4a44168ce500969c6201569c640999990a10da98246410a10da72a5d18246410a10da72a5d06429253ab1894883169c62525c9c62525c9c64099087189483235840990f9392a10ced9840990f9392a10ced98f4292e58f9392a100a7190269841880558f4284360c204c87c5c9508676cc204c87c5c9508676cc7a14972c7c5c95080538c8134c20c402ac7a1421b0428433b5428433b5042843231610620157b5ec20ced5e83048c834e31292e9e83048c834e31292e9e83048c834e3100a99e8508675e85086447a1420157b0831297a0c120d7a14929da214219daa0c12320d38c402a5d20c12320d38c402a5d21421918b083100abdad19ca972d19ca972d190265ad1902642d188054ad189487ad19ca012d38c402ad38c81333321421b53048c7a1421b4e54ba3048c7a1421b4e54ba0c8524a75631290f62d38c4a4b938c4a4b90e3204c84e31290646b9253b66ba5369ca01290609193a5369ca0129060919392a10c8ba536a0cba5369cab9250086b92a434ec5c929db35d19b4e5009483048c9d19b4e5009483048c9c9508645d19b5065d19b4e55c9280435c9521a7640d4182462d4182462d38c4a4ad4284322d38c8132d38c402ad38c8132d418241b338c4a4b938c4a4b94284323142843231429250096a8402a5ca8402a5c80a10c813285982419d820c120cec1841a92e5841a92e418418805483cc1231f34c1231f34c1231f069c620152e8c1231f043048c7ce4e4a84029e43083525c8f9c9c95080538c8134c20c402af9c9c95080538c813509982463e6982463e0d38c402a5d182463e6982463e0860918f9c5c9508053c86106a4b91f38b92a100a719026984188055f38b92a100a719026a133048c7cd3048c7c1a7188054ba3048c7c1a7188054ba3048c7c10c1231f350c20d4972c20d49723e63204cb083100abe63204cc0620152e4620152e660f6106a4af830833af8308132f610672af83081324df17254219daf610265c2724a76bd1c9508675c9508645c92804a19daf610268724a0128676bd8409a724a01298c22e4a8433b5ec204c884e494ed7a392a10ceb92a10c8b925009433b5ec204d0e4940250ced7b08134e4940253183083525cb083525c8c20c402a41a71a92e5a71a92e5a7191905a7189495a7190265a7188055a7190266683048c8283048c7b4e3100a97483048c7b4e3100a97460918f6ab4182463e09824641ed38c402a5d1824641ed38c402a5d060918f6a87b4e54b97b4e54b97b464099610620157b46409981c62525c9c62525cbe0c204cbe0c204c8d1f1724a76c17254219db0610265be1c9508675c9508645c92804a19db0610268724a0128676c18409a724a01298c22e4940250c8c7acc884e4940250c8c820cb7c392a10ceb92a10c8b92500943204c8831f0e4940250c8132dec84e494025314182419d83083525cb083525c8c20c402a40e3204c84e3204c84e31292e4e31292e60f598245af6102642f6102642c20d4972c20d49723083100ac108831eb30483100a9748831eb30483100a97483048c7a8831eb30483508054c8304833a83048352832dec233421a72a5ca1a72a5ca1a71918a1a71918a1a71a92a0c120cea1a72a542190265be121a71894a1a72804cda71918f5065be0c20ce5009497465be0c20ce5009497406091907a65be0c228166090675f1724a76c17254219db06102643e1c9508675c9508645c92804a19db0610268724a0128676c18409a724a01298c22e4940250c8c7a0cb84e4940250c8c82cc87c392a10ceb92a10c8b92500943204c87b210e4940250c8132e0c7ce494025315982419d83083525cb083525c83083100ac0e3204cb4e3204cb4e31292e4e31292e60f418245af610265af610265ac20d4972c20d49723083100ac1687b20b30483100a97487b20b30483100a97483048c8287b20b30483508054c8304833a83048352832e0c2337b20b30483508054ba7b20b30483508054ba7c18419d7c16609142da72a5cada72a5cada71918ada71918ada71a92acc120ceada72a5421902643e12da71894ada72804cda71918f56643e0c20ce50094974643e0c20ce5009497406091907a643e0c22b106090675ec20d4972c20d497203083100a8f494e3231494e32314940219d014e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_7 :
    (verifyStream doneEmpty 25 18 0x40000000100000001000000202000000008000018010000000400000020400004420000000400000202800000902000002810000100a00000094000004090000005000000024 0x4000000040000001bd080000500000006f080000528000005000000019800000528000000b0000000000000000000000000000005000000000000000000000000000 bsB_7).isSome = true := by
  decide +kernel

private def bsB_8 : ℕ := 0x1824625c982418949824625c98241894982460ce8b434672804a4672804a5a7190265a71902642719189721c64625c8350b1b12e50658c4a50b1b12e50658c4a50b19ca9506090675060906250b1880566609189726090625260918972609062528304833a2d0b42d03625cacc81894ad03625cacc81894ad033952acc120ceacc120c4ad03100acd6640d897260906252640d8972609062526091833a2cc12312e4c120c4a4c12312e4c120c4a4c12306741096106252e10ce54b9525841894a4a010cea583204ca583204cb94219daf62d38d8972d38c4a8af508676bd5086409950864099728433b5ea84029daa8433952a9c960cea843204ca843204cc44029daf54d38c8c4ad38c8132d38d8972d38c402ad38c8132f38c402a538d8409938d840993952e5096821b1253a21b0813221b0813220152c22a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_8 :
    (verifyStream doneEmpty 25 15 0x2000000008000000218000000400000000400005020000000400000202800000902000002810000100a00001094000004090000005000000024 0x10000000100000006400000002800000120000000d800000028000000b0000000000000000000000000000000000000000000000000000000000 bsB_8).isSome = true := by
  decide +kernel

private def bsB_9 : ℕ := 0xe3204cb4e3204cb4e32312e4e32312e50c20c4a50c20c4a50c494025a6091897260918972c4940252c494025221633940252d38c4a84d38c8c4b938c8c4b90e3100a9610265ce0a8e3204cb46cc672804a5a71894f9a71918972719189727188054b08132e6f541c6409968d9acc8625cacc8625c82cc12312acc120ceacc120c4ad060918ad060906ad0c494ecd6609189726091897260906252609062526430833a190c494eadc72a5cb92719189727190264272a5cb93106090625472a5cb931060906254364b3048c42b72588304833940254b72588304833940254b304833a2dc92804acc86106adc92804c92c204cb52c204c85ce4940252e49402526430833a6431253ab624a0129624a012932dc929d3048c4b9425841894a5841894a4a010ce89620c122e521841894b4e3204cb4e3204cb4e3129d04e3129d040e54b9425ab508053b55080538c81321897425080538c8132189742508672a5508640995392c20d79c6253a09c6253a09ca010c8132d0c4b951c6409969ca97284b4c8625d04c8625d04c120c4a4c86106743218929d5c1c9610675c9610265c9610625ca10ce55c9610265c9280435ca100a760961062529280433aa10c8132e534f34196b4f34196a8402a5ca8402a5ca8433cd0b4e3100abd0c204cb50c204cb506090676bd420152e906090676bd420152e90c20c4a5060918944312500910c49402667190265a719026427190265aa100a972a100a9723566091897260918972c4940252c49402528534e3100a9610265ca534e3100a9610265ca508054b9508054b914219ca954d38c8c542190265f25990c4b95990c4b95a0c123125008676aa598246255982419d598241895a0c12315a0c120d5a18929d92cc12312e4c12312e4c120c4a4c86106743218929d5b9c92804a69c64099719cb30483129a72a5889c92804a5c9610675c9610265c9610625cb3048c5c9610265c9280435cb321846696102642e598246215b92c4182419ca012a598246255982419d5b9250094d38c813225b9250095990c20d5b9250098b9250094990c20ce990c494ead892804a4cb724a74c12312e50961062529280433a24a76a84b9a71918954021918832219ca96220152c22a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_9 :
    (verifyStream doneEmpty 25 15 0x2000000008000000310000000400000000400005020000010400000202800000902000002810000100a00000094000004090000005000000024 0x10000000100000006408000002800000120000000d800000028000000b0000000000000000000000000000001000000000000000000000000000 bsB_9).isSome = true := by
  decide +kernel

private def bsB_10 : ℕ := 0xb6106252b610625271918972719189727190264271902642b624a012d624a0129624a01293048c4b93048c4b916a508054b9508054b969e8b32169e8b3216a8402a56a8402a569c62015508640999ad841894acc120ced9a8402a5d2cc120ced9a8402a5d2d840990ad840990acc123128b624a0122d892804d0e3204cb4508054b9508054b938c8132138c813216b12500949824625c9824625cb1250094ad4219ca972219ca972219026422190264208672a5888054b08a9cb6106252d38c4a74938c4a7490e3204c84e3204c843952e5096c9c962cc85c962cc85c9610675c9610265c9610625ca10ce55c9610265c9280435ca100a76496106252e10c8132110c813217258419d72584099100a9611525840990a5840990a4a010ce8962cc122e41ca9721e9ca9721ec5982418951ca9721ec5982418951c64625c9c6409968d7a1c962cc120ce5009521c962cc120ce5009520c12316a0c120ce88725841a8724a012f521c962cc120ce5009520c120ced508054ba33c402a5d144029c640996c4b90f94e49402534e3204c87ce418241894d3952c5ce4b0833ae4b08132e4182462e4b08132e494021ae4196c2314182462d4182419d439250094d38c8132e4392c20d43925009788672a5c8864099688640990820152c22a4b08132d4b0813214940219d418241894b1660917190e494eb12538c4ad033940252d38c402a5840990f8aa38c8c4b938c8c4b90e312a2f4e3204c846a8672804a5a7188054b081321f05471918972719189727189507a1c6409908d528402a5ca8402a5ca9a7188054b081321f29a7188054b081321f29a7188054b08132d1284339528a10ce54aa10c8132a69c6462a10c8133469c620152c204cb43e69c620152c204cb43e508672a5c88672a5c802190264220152c22a7258419daa5841894a58419dab8e5008640990b625ca9ae4b16830483100a76ce4b1687ae4b1687ae4b0813220152c22a394025392c204cb43e394025392c204cb43e38c8132138c8c4b93952e5096a58b321ea58b321ea4a010ce8962cc122e7a0c12312a0c120cea0c120c4a1660918a1660906a16c494ebd660918950196c20ce865b0831265b1253a8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_10 :
    (verifyStream doneEmpty 25 15 0x2000000008000000a10000010400000000400005020000000400000202800000902000002810000100a00000094000004090000005000000024 0x10000000100000006508000002800000120000000d800000128000000b0000000000000000000000000000001000000000000000000000000000 bsB_10).isSome = true := by
  decide +kernel

private def bsB_11 : ℕ := 0x39253ce4a1a7189525a71918950b3048c4940219e6a94b3048c4ab304833a80c120cf3928402a58f8c120cf3928402a58f8042843231ea843231ec9421918c9420152c942014ec9420152a843204cc94219caa843204c9394d421918f5421918f5420152c54219ca955269c645421902645086409926d394025325086463d5086463d508054b1508672a514219026542190265524b08366961062529280433b2724a794d434e312a6b4e32312a16609189280433c953966091895660906750182419e53508054b1f182419e53508054b1f0089ce42843231ea843231eaa471918a84339528a10ce54aa10c8132a91c6462a10c813331421918f5421918f5420152c54219ca94508672a550864099142190264928e50095264a7258f64a7258f4e54b1f09b942190268e54b1f09b942190268e54b9425ae494ed920e5086462e4b0833ae4b08132e4b08312e508672ae4b08132e494021ae508053b392843231ea843231ea8402a588a10ce54aa10c8132a10c8132a725841b24b0831295086463d5086463d4940219d508640995086409972a4a10c8c7aa10c8c7a7188054aa10c8132a10c8132d32272534e50086463e32272534e50086463e32272534e50086462630483129322725095990e4b083100a76aa5190e4b1e990e4b1e990e494e990e4b08ad0609189280433b55290b3048c4940219daa9060918f5060918f50b3048c506091895060906750b304833b64a100a99060906250b3048c50b3048350b3048c49402549a7a8b3048c4940219daa94b3048c4a849402549494ed928434182463e494ed928434182463e4940219d494ed5097190312a49903231e9903231e99033952982418948b0c120ced928402a58f8c120ced928402a58f8304831290449421918f5421918f54d38c8c54219ca94508672a550864099534e323150864099934e32312a8c123125008676ad528c123125008676ad528c120ced5a8402a58f8c120ced5a8402a58f8cb69ca9442843231ea843231ea84339528a10c8132b939253b64a0304833b64a100a963e304833b64a100a963e0cb508674cb549a75125086463d5086463d508672a5508640995a843231ea843231ea9660918a84339528a10ce54aa10c8132a5982462a10c8132a598241b2598246255982419d51824624a010ced42a51824624a010ced42a5182419da8508054b1f182419da8508054b1f190d39528b5086463d5086463d508672a514219026512724a76c9586090676c9420152c7c6090676c9420152c7c190a10ce990a934eae4a10c8c7aa10c8c7aa10ce54aa10c813285086463d5086463d520c1231508672a514219ca9542190265483048c54219026548304836483048c4a8304833aa100a963d100a963d00100a961153e4a10c8c7aa100a962a10ce54aa10c8c7aa10ce54aa10c81322843204c928982419da98241894982463da72804a9467182463e138c9420153060918929daf84e2a1487b08312938c4a8cd38c402a53952c7c2715086409a3952c7c2715086409a7b12500969150864631508054b1928433b192843231508054b1ed38c81351928402b1508054b1ed38c81351928402b1508053b38ca2a10ce54aa10c8c7aa100a962a10ce54aa10c8c7aa10c8132a10c8132a8a5841b29464a89daf64a10c8c64a100a965150867651508646513b5ec4940219026a51508056513b5ec4940219026a721421918f55138c8c54219ca95421918f54219ca95421902655138c8c54219026642843231ea8402a58a8433952a843231ea8433952a843204c8a10c813245530724a76bd728432317258419d72584099725841897284339572584099724a010d7284029d9c5421918f5250086754219026542190265ca10c8c7aa100a962a10ce54aa10c8c7aa10ce54aa10c8132a10c8132a725841b1524a012a2a5840996a4a012a2a58419da8963e0d3ae3940254538c8132d394025450e3100a94e3129665ec494025b15086463d508672a55086463d508640995a843231ea9660918a8433952a843231ea8433952a843204ca9660918a843204ca9660906c566091895492804a9292804a92961026429610676a258f834eb8e5009524e5009524e3204c8438c402a538c4a4197b1250096c9421918f5483048c54219ca95421918f54219ca9542190265483048c5421902654830483642190264283048c4aa5086463d508672a55086463d50864099408054b1e820152c7a020152c22a79824625c9824625c9824189498241894865c1ec2287b08132da7188054ba7b08132da7188054ba7b0831297b0831297ada71917b0833b51eb304835ec494026060918972609189726090625260906252b304833ab7b1253a83048c4b93048c4b9304831293048312901ec4940256e3048c4b930483129304831293048c7c26e4940219e1039250094b9250094b92c20ceb92c204cb9250086bd892804c0e3204c84e32312e4e3204c85bd892804a8e3204c85bd892804a8e32312e469824625c9824189498241894acc120ceadec494ea0c12312e4c120c4a4c120c4a4c12312e5f0724a747b1250095b92c204c852c204c85c8304831293048312932dc963d32dc929d3048c4b932dc961140c8132deb4e32312e4e3204cb4e3231eb321c92804a8e3231eb321c92804a838c8c4b91a9610265a83048c7ae3048312930483129321c963d321c929d3048c4b97b1250095b4e3231ea0c12312e4c120c4a4c120c4a40c12312e5060918f8260918972609062526090625219707b08a1660906e5ec20c4a5ec20c4a566090675ec4940260719026427280437271902642dec494025471902642dec494025471b92c7a35660906e4c120c4a4c120c4a5660906756f624a7506091897260906252609062523d8970ce8f624a012b190265bd19ca963d1918f599725841894a584189489280433a039465b4e500864625ca8c6091897265b4e500864625ca8c6091897284029dab7c6090676a21a7189514c12312e5a7189515a71918f5a7190265072804a8a7191897272804a8a01ca97284b62a10c8c7a9280433aa10c8132a10c8132e5086463d508054b1508672a55392c7acc120c4029e508672a550864099508640995392c20d8a8c123125008679b5518c123125008679b5518c120cf36a8402a58f8cb7b0833cdaa100a98c120cf36a8402a58f90d38c4a8ad38c4a8ad38c8c7ad5086462d508054ad508054ad38c813234e3100ab4e3204c938a843231e9c620152a843204ca843204cb525009515253b62a10c8132df09253b62a10c8132df092500867449402545a71918f59a494ed509734e3100a9610265be134e3100a9610265be1460f5982419db1508054cf6106252f5982419db1508054cf624a012a2d38c8134f624a012a2d38c8134f598241af624a01305086463d534e3231508672a514219ca95421902654d38c8c5421902662d38c8c4aa190265bd69c6409909ca012a29ca012a287188054a7189483235eb321515eb321515eb304833b50a100a99ec204c85eb304833b50a100a99ec49402521a7190269eb304835ec4940260a10c8c7aa10ce54a2843204ca22f610676af6102643038c8132138c8c7c138c402a538c4a4198a9060916982463e0a8433952a843204ca1eb304833b62a100a99eb321515eb304833b62a100a99ec49402545a7190269ec20c4a5eb304835ec4940260a10c8c7aa4182462a10ce54a28433952a843204ca9060918a843204ca9060906c50609189506090675420152c7a020152c7a08054b08a966090675e6091897260918972609062526090625219107b08adec204c869c620152e9ec204c869c620152e9ec20c4a5ec20c4a5e869c6447b0833b57a0c120d7b12500981824625c9824625c9824189498241894a0c120cea1ec494eacc12312e4c12312e4c120c4a4c120c4a407b125009438c12312e4c120c4a4c120c4a4c1231f09b92500867858e4940252e4940252e4b0833ae4b08132e494021af624a013038c8132d38c8c4b938c8132d0f624a012a38c8132d0f624a012a38c8c4b91a6091897260906252609062528304833a87b1253ab3048c4b930483129304831293048c4b97c1c929d1ec4940250e1902643d69c64625c9c6409909c6463d065b92500951c6463d065b9250095071918972352c204c85660918f5c609062526090625265b92c7a65b9253a60918972f624a01284b08132d4b08132d72cc120c4a4c120c4a4c87258f4c8724a74c12312e4c87258456d38c8c7ab3048c4b9304831293048312903048c4b95982463e09824625c982418949824189486441ec22b418241b97b0831297b0831294182419d7b12500981c6409969ca010dc9c64099687b12500951c64099687b12500951c6e4b1e8d418241b930483129304831294182419d43d8929d59824625c98241894982418948f625c33a3d892804a0640990f46463d064672a58f5c961062529610625224a010ce80e534e312a29824625cb4e312a2b4e3231eb4e3204cacc869ca010c8c4b9518c12312e4c869ca010c8c4b9518c12312e508053b50f8c120ced459ca012a29c64625c9ca012a28072a5ca12d8a843231ea4a010cea843204ca843204cb9421918f5420152c54219ca954e4b1e830483100a794219ca9542190265421902654e4b08362a3048c4940219e6d5463048c4940219e6d546304833cdaa100a963e321ec20cf36a8402a6304833cdaa100a963e5b4e312a2b4e312a2b4e3231eb5421918b5420152b5420152b4e3204c8d38c402ad38c81324e2a10c8c7a7188054aa10c8132a10c8132d49402545494ed8a843204c87c2494ed8a843204c87c24940219d49402545a71918f41a1253b5425cd38c402a5840990f84d38c402a5840990f85183d06090676c54201533d841894bd06090676c54201533d892804a8b4e3204d3d892804a8b4e3204d3d060906bd892804c1421918f54d38c8c54219ca94508672a550864099534e3231508640998b4e32312a8640990f5a7190265a72804a8a72804a8a1c6201529c6252cc8d7a0cb5457a0cb5457a0c120ced5a8402a67b08132d7a0c120ced5a8402a67b1250094b69c6409a7a0c120d7b12500982843231ea84339528a10c8132b8bd8419dabd840996c0e3204cb4e3231f04e3100a94e31296662a598245a60918f82a10ce54aa10c8132b7a0c120ced8a8402a67a0cb5457a0c120ced8a8402a67b0831297b1250095169c6409a7a0c120d7b12500982843231ea9660918a84339528a10ce54aa10c8132a5982462a10c8132a598241b1598246255982419d508054b1e8020152c7a20152c22a4182419d78312538c4b083100a8c494021af
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_11 :
    (verifyStream doneEmpty 25 16 0x1000000002000000008000008210000000400000000400005020000000400000202800000902000002810000100a00000094000004090000005000000024 0x10000000100000006d08000012800000120000000d800000128000000b0000000000000000000000000000001000000000000000000000000000 bsB_11).isSome = true := by
  decide +kernel

private def bsB_12 : ℕ := 0xd38c8c93393083129930833b5930833b5930672a5930672a594d4219d930640999306201593064099a12610676b2610676b260ce54b260ce54a4983204c9260c402b260c813339498419dac98419dac9833952c9833952c983204cca2d38c4c983100ac983204cce52610676b2610676b260ce54b260ce54b260c81332834e313260c402b260c81333934e364968d38c8132e54508054cd38c8132e54508054cd38d92a2d38c402ad38c81330930833b5930833b5930672a5930672a524c1902649306201593064099a34e39ae4b632610265cc6201533632610265cc620153363260c4b4e3100ab4e3204cc17260ced566091928b4e3100a9966091928b4e3100a9966090675660906257260ce549b4e39ae4b612610265cc6201533612610265cc620153361260c4b4e3100ab4e3204cc57260ced56609192834e3100a996609192834e3100a9966090675660906257260ce549b0640996848c120ced4c120ced64c19ca964c19ca94c12306264c1902656d38d924234e3204c895142015334e3204c895142015334e3204cb4e364a8b4e3100ac24c20ced64c20ced64c19ca964c19ca949306409924c1880564c1902668d38e6892d8c98409913188054cd8c98409913188054cd38c8132d8c98312d38c402b0449833b54182464a2d38c402a64182464a2d38c402a64182419d418241894498339526d38e6892d8498409913188054cd8498409913188054cd38c8132d8498312d38c402b1449833b54182464a0d38c402a64182464a0d38c402a64182419d418241894498339526c190264212304833b5304833b5930672a5930672a5930640993048c1894030620152b0620152b062014e8c19ca012c20c402a49097a0cb9297a0cb9297a0676a97a0676a9280434225e83048b92e4197252e4197252e40ced52e40ced5250086844b9060917820c1231724c1231724c120ced4c120ced40cb6106244496c20ced56c20ced56c19ca956c19ca9566090675660906256c1880564a49402545a71902644a49402545a71902644a494e312912538c4a52f545a75c92804a834e3204c89492804a834e3204c89424a71894a4a71894a5ea834eb81492804a8b4e3204c89492804a8b4e3204c894929c6252a100a76aa10ce54ae49402541a71902644a49402541a71902644a508053b5494e3129508672a570292f5080538d840991292f5080538d840991292f50ced52f50ced52538c4a47286c5a24a86c5a24a84029daa84029daa8620152b862014ed462014ed41421b1689221b16892002a4d3940252d3952f9234e500943610265a2534e500943204c893d334e3100ac1421b1689220152f92166090676c20152f92166090676c21b168922014e3610265a24f4c2a4d3940252d3952e9234e500943204c8939334e500943610265a2534e3100ac1421b1689220152e92166090676c20152e92166090676c2014e3610265a24e4c21b168922a485b0676a85b0676a08304833a8304831285b0672a859824632304833b5304833b55b0672a55b0672a5598241894182419da982419dab0620152b0620152b06728048b5a5eb3224a5eb3224a5eb19daa5eb19daa4a010d6897acc122e4b9664494b9664494b9633b54b9633b5494021ad12e598245e0b3048c4493048c449304833b5304833b5032184189172430833b5430833b5430672a5430672a54182419d4182418943062015929250095169c64099729250095169c640997292538c4a4494e31294bd5169d724a012a0d38c8132e524a012a0d38c8132e50929c6252929c625297aa0d3ae0524a012a2d38c8132e524a012a2d38c8132e524a71894a84029daa8433952b9250095069c64099729250095069c6409972942014ed52538c4a54219ca95c0a4bd42014e3610265ca4bd42014e3610265ca4bd433b54bd433b5494e31291ca1b10b92a1b10b92a100a76aa100a76aa188054ae188053b5188053b505086c42e4886c42e4800a934e50094b4e54be48d3940250d840990b94d3940250c8132e4f4cd38c402b05086c42e488054be4b4182419db08054be4b4182419db086c42e4880538d840990b93d30a934e50094b4e54ba48d3940250c8132e4e4cd3940250d840990b94d38c402b05086c42e488054ba4b4182419db08054ba4b4182419db080538d840990b9393086c42e48a92d0c19daad0c19da82cc120ceacc120c4ad0c19caad060918c8c120ced4c120ced50c19ca950c19ca950609062566090676a6090676ac188054ac188054a30672804a062014ed462014ed418d5b06254d5b0676c15b0676c15b0672a55b0672a54308312a6b0833b60b0833b60b0620152b06201528b4306254d430676c1430676c1430672a5430672a55b08312a6b0833b60b0833b60b0620152b06201528820ced54d20c4a6c120c4a6c1064e93494ed833494ed833508676b3494021a4d2538c4cd4219ca93508053b44940219d9a8433b60a8433b60a8433952a84339528a100a71aa10c81322843204cce6b30483129e929db0a6b30483129e929db0a6f494ed66b3048c19daa100a9a6b3048c19daa100a9a6f5086766b3048366f49402534e361026a6f49402534e361026a6f494026939a0c120c4a7a4a76c29a0c120c4a7a4a76c29bd253b59a0c1230676a8402a69a0c1230676a8402a69bd4219d9a0c120d9bd250094d38d8409a9bd250094d38d8409a9bd25009a4de929db05e929db05ea10ced5e92804347a4a71897a8433951ea100a766a10ced82a10ced82a10ce54aa10c8132a10c8132f9acc120c4a724a76c29acc120c4a724a76c29b9253b59acc1230676a8402a69acc1230676a8402a69b94219d9acc120d9b9250094d38d8409a9b9250094d38d8409a9b925009a4e6830483129c929db0a6830483129c929db0a6e494ed6683048c19daa100a9a683048c19daa100a9a6e508676683048366e49402534e361026a6e49402534e361026a6e49402693724a76c1724a76c1728433b5724a010d1c929c625ca10ce547284029d9a8433b60a8433b60a8433952a843204ca843204cb81a7190265a7190265503228c20c4029daa8463228c20c4029daa8463228c20ced828402a63228c20ced828402a63048c1893048365116c189508ac189508ac20c4a82c20ced52c188054ac188054ac188053a30672804b083100a945982460c4029daa8465982460c4029daa8465b0625415b0831295b0672a55b0672a55982419d598241895b062015a216609183394025423216609183394025423216609183100a76aa1216c1894a166091833b54201532166091833b542015320c120cea0c120c4a16c19caa1660918d16609183100a76aa1196609183100a76aa1196c19ca956c19ca95660906250c189508ac189508ac188054ac188054ac19ca0122d0609183100a76aa1190609183100a76aa1190c1895050c20c4a50c19ca950c19ca9506090675060906250c1880568b4182460ce5009508cb4182460ce5009508cb4182460c4029daa84b4306252b4182460ced508054cb4182460ced508054cb304833ab3048312b430672ab418246344182460c4029daa8464182460c4029daa846430672a5430672a5418241895b0625422b0625422b0620152b06201528c19ca012820c4a84520c4a84506452538d935253b6114494ed845494ed8456644d8418a494e364d494ed50974d8409971583204cb58419daa583100a9583100a9583100a758312a11583394025841880549a0c123062014ed542321840996a1841894a1833952a1833952a0c120cea0c120c4a183100acd8409971583100a9583100a958312a1158339402503204cb8a4189508a322929c6c9a929db08a24a71b26a4a76c22832e6c20c524a76c22a4a76a84ba6c204c88ac1902642c20ced52c188054ac188054ac188053a30672804b083100ab0625422cd6609183100a76aa1196c204c856c20c4a56c19ca956c19ca9566090675660906256c1880566c204c88ac188054ac188054ac19ca012c189508ab1902644508312a11591828402a5828402a58354219120d508054834e50098c1aa100a95aa100a95a7280435a719026469c6201569c640998354219db054219db0542014ed54219ca954219ca9542014e3542190265421b4e55421902666a10ced82a10ced82a100a76aa188054aa188054aa10c8132a10da72aa10c81333508053b6088053b60886d3952886d3952886c204c886c204c8a834620152b4620152b4e3204cb4672804b4e3100ab4e3204cc1a7188054a7188054a71b081321c6c204c8d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_12 :
    (verifyStream doneEmpty 25 16 0x20000000200000000800000001800000040000000040000c020000000400000202800000902000002810000100a00001094000004090000005000000024 0x100000001000000010000000e600000002800000120000001d800000028000000b0000000000000000000000000000000000000000000000000000000000 bsB_12).isSome = true := by
  decide +kernel

private def bsB_13 : ℕ := 0x45a71918c5a33952c5a33952ca2d38c8c5a3204cc5a72804c5a3100ac5a3204cce5169c6463169c6463168ce54b168ce54b168c8133169ca013168c402b168c8133322d38c8c62d19ca962d19ca948b4640998b4e50098b4620158b4640999462d38c8c62d19ca962d19ca962d1902662d3940262d1880562d1902666d38c8c831610672a5610672a58b4640998b4e5009610620158b46409980d188054ad188054ad1902642d38c8132d19ca012d38c402ad38c81331821840996a1840996c18868c4a58868c4a418419ca958419ca958418805482943204cb543204cb5421b50c543100a9543100a9543204c8542190265421b4e55421902666a10c8132d10c8132d10ced43110da72a510da72a5100a71b514b321a3231321a72a5321a72a532184189304833b53048c43558c8132188d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_13 :
    (verifyStream doneEmpty 25 17 0x10000000020000000200000000880001011000000040000000040000c020000010400000202800000902000002810000100a00002094000004090000005000000024 0x3000000030000000d8000000e608000022800000120000001d800000028000000b0000000000000000000000000000001000000000000000000000000000 bsB_13).isSome = true := by
  decide +kernel

private def bsB_14 : ℕ := 0x69c646416a1909ad6a1909acc120c402a66a1909acc120c402a66a18418969c6201569c640996a0c120d8b50c8496b4e32320b50c84966090620153350c84966090620153350c20c4b4e3100ab4e3204cb5060906c60c204cb60c204cb60c20ced60869ca960869ca9608610266086106260c20ce56083048360c41824688610265a8610265b0061026435610672a5610672a5621a7189610620151883048360b830833b582e516a0c120c402a682e516a0c120c402a68308132182e516a18310d8c982e516a0c120ce500a8308339582cc120d8310609198b83081321a7188054cb83081321a7188054cb304833ab3048312b321a72ab321841ab8310d3b282cc86c582cc86c55c1840990d38c402a65c1840990d38c402a65982419d598241898308339582cc120d83106091945a7191905a86424b30483100a99a86424b30483100a99a8610625a7188055a7190265a830483623081321ab0833952b0833952acc120c4b083100ab1060906c16b3048c82b3048c82b191886ab188054ab188054ab304833ab1902642b19ca012b321a72a4a0b19188832430835c982c64621aac620152ac620152ac672804acc869caacc88308c98869c6b5840990d58419ca958419ca958869c6258418805480c813218acc120ced4321a72a5321a72a532184189304833b51683048312d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_14 :
    (verifyStream doneEmpty 25 17 0x10000000020000000200000001800001011000000040000000040000c020000030400000202800000902000002810000100a00000094000004090000005000000024 0x3000000030000000d8080000e608000022800000120000001d800000028000000b0000000000000000000000000000003000000000000000000000000000 bsB_14).isSome = true := by
  decide +kernel

private def bsB_15 : ℕ := 0x83048c8283048c8283048c8a9a7188054c83048c8a9a7188054c8304833a20c120c4a18419caa1915086a1916a84c889ca010c8c5a7191905a7191905a7191885aa100a95aa100a9469c640991a71880548c16609188570620c120ce50094d970620c120c4a69ca9970620c120c4a69ca99660906756609062570620c120ced508059664308349935c18830483100a76d382cc120ced508054d382cc120ced508054d3830833b38308313383106090676a8402d383081333598241b382cc123483081321830833b583106090676a8402a683106090676a8402a65982419d598241898308339582cc120d83106091990304833b583106090676a8402a683106090676a8402a632184189831060915b4e312a0c54219db15421902660d38c8c42d508054ad508054ad38c4a82d38c8132d38c8c82d38c402ad541841b161062535610672a5610672a5061062015620c120d84c9418830483394025362504182419daa100a9a504182419daa100a9a50610676506102665061062650620c120ced50805a504308365041824672830833b583106090676a8402a683106090676a8402a68218419d821840998218418983083395820c120d831060919218419dab0833952b0833952a0c120c4b083100ab1060906c1c929daa10c81321909c929daa10c81321909cf494ed5cf494ed508640990c9c92804a5c929c645cf49402534e3231069cf494025cf49402534e3204cb9c9280435cf4940268e4b9686414b968641494025351253b5425ed38c8c82d38c8c82d508054ad38c402a5ee5a0c124d38c8132d38c8c4196e7a4a014d38c402ad508054bdcb418241d11c97284029c640990c8497284029c640990c8492804a6a24a76a84bd4219ca9542190265c92804a69c640990c8492804a69c640990c8492804a6a024a76a84ba0b4182464142014ed8cb4320a6ab4182462b3048c829a7188054cb3048c829a7188054cb304833ab3048312b418246414d38c402cb418241ab4320a1334320a6c5418246414d38c402a6418246414d38c402a641824189321905095b5420152b5420152b4e312a0b4e3204cb4e32320b4e3100ab5506106c6506216609062014eda504182419daa100a9a504182419daa100a9a50610676506102665061062650620c120ced50805a504308365041824670610676b0620c120ced508054d0620c120ced508054d0430833b043083130610672b0418241b0620c12324182418983083129ab0833952b08339528c20c402a31060906c0c120ced4610672a5610672a50c120ced50b3048c8493048c8490321841893219069d5c90c834e5008640997290c204cb50c204cb941aa100a990c204cb941aa100a99060906744182418943083395419728354320d5098c1840996ca5069ca965069ca94c8610624c8641a757061026430620c120ced508054d0620c120ced508054d0610625306a8432241aa100ac1a72804c92f5991152f59911525008676aa0c204cb92f5990c20c4029db09253b5425c972cc88a972cc88a9280433b550610265c972cc861062014ed84929daa12f3048c4453048c445032184189321905095c62c204cb62c204cb6283048c834e3100a9a283048c834e3100a9a2861067628610266286106262c20ce562c8284362c83542688610265a8610265b159911610676c14201531911610676c1420153190c20c4990c8284ad0609190534e3100a990609190534e3100a990609067441824189430833954320a10d4320d5098b5420152b5420152b4e3204c8c20c402ac418241b0534e5008640990c846534e5008640990c84650864641508672a5508672a550864641508676c1508640991421902668929db08a929db08a929c625297a84029db06102644929daa12e494ed845494ed845494e31294b942014ed83081322494ed50978864642288646422834e3204caa30620c120ced508054d0620c120ced508054d0610625306a843230610264306a8402b069ca0131724a76c142190265c6724a76c142190265c6724a7189494ed5097b92e534e5008640997192e534e5008640997192538c4a5253b5425e92804a834e3204cb8c92804a834e3204cb8c0929daa12e8ad060918acc12320a69c6201532cc12320a69c6201532cc120ceacc120c4ad0609190534e3100b2d060906ad0c8284c50609190534e3100a990609190534e3100a99060906250c8354256d508054ad508054a3083100ab1060906c0c120ced58419ca958419ca94641a718940d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_15 :
    (verifyStream doneEmpty 25 17 0x10000000020000000200000004800001011000000040000020040000c020000010400000202800000902000002810000100a00000094000004090000005000000024 0x3000000030000000d9080000e608000022800000120000001d800000228000000b0000000000000000000000000000003000000000000000000000000000 bsB_15).isSome = true := by
  decide +kernel

private def bsB_16 : ℕ := 0x25ea100a76c184099725ea100a76c184099725ea100a76c18409910929c6462929c625297a84029db0620c124e4b942014ed8308132e4b942014ed8308132e4b942014ed8308132212538c8c52538c4a52e508053b60c418249ed3940250e48610265cd3940250e48610265cc448676ac20ce54ac20ce54ad394021ac20c402b04308132d4308132d430833b541824641a71a8402a641824641a71a8402a64182419d10c20ce5490864099688640996886409908864641a802963100a76c1840996f4ca100a76c110c8132d10c8132110c8c83510c8132d0508640996886409908864641a8864099688053b630610265bd308054bd66091908b4f29b0620cb5a7191885a72804a5b0620cb5a7190264320a100a99a7188055b05080562d3952f5a30833952b08339528c20c402ac418241b058c4029db0610265b93284029db0443204cb443204c84432320d410c8132d142190265a219026422191906a2014ed8c1840996e4c2190265a20152e598246422d3ca6c18832d69c6462169ca012969c640990c828402a66c18832d69c620156c1420158b4e54b968c20ce54ac20ce54a3083100ab1060906c166090676a6090676a06430831264320d3ab100a76c60c204c85ca100a76c60c204c85ca10c8c83510c8132d0c845a72a610c8132d0c845a72a614d8310b92d8310b92d3940252d38c8132190508054cd38c8132190508054cd38c402ad828402b1610265c9610265c918419ca958419ca9461062015620c120d84a4b4320d64b3048c64b3219064b41824649280433b60c204c8a4929c6264b41824641a718805a492804364b418246725990c8355a0c12315a0c12320d38c402a65a0c12320d38c402a65982419d5982418916830483568641a76420152f9220152f922191906a08053b60c204c85bd308054bd683048c834f2a4f5a1906af5982462f5990c82f5a0c122f4940219db06102644f494e312f5a0c12320d38c402cf494021af5a0c12325990c8355a0c12315a0c12320d38c402a6598241895a19069d788054ba488054ba48864641a82014ed830813216e4c20152e5a0c12320d3ca93968641ab9660918b9664320b9683048b925008676c1840991392538c4b9683048c834e3100b39250086b9683048c9664320d5683048c5683048c834e3100a996609062568641a75c6090676a08304831264320d3ab304833b5304833b5610672a5610672a519069c6250d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_16 :
    (verifyStream doneEmpty 25 17 0x30000000020000000200000100800001011000000040000000040000c020000010400000202800000902000002810000100a00000094000004090000005000000024 0x3000000030000000dd080000e608000022800000320000001d800000228000000b0000000000000000000000000000003000000000000000000000000000 bsB_16).isSome = true := by
  decide +kernel

private def bsB_17 : ℕ := 0x864099088054be905982419db08054be905982419db08646428880538c8c41970a3d30a10c81321100a97520b304833b6100a97520b304833b6100a71918832e1472610c8c85115061026430610676b0610676a0b304833ab30483130610672b0598241b0620c12344308132d430833b5430833b5418246424d38c402a6418246424d38c402a64182419d1060906250c20ce55065c24d5065c184668610265a8610676a8610676a83048c845a7188054c83048c845a7188054c8304833a20c120c4a18419caa0cb845aa0cb8308cc0610672a5610672a55982418961062015620c120d82d8419ca9662190265a21cd0c204cb7a4a76c21cd0c204cb7a4a76c2014e39b92f59824642190265a2014e39a20152e9aa268610265a8610676a8610676a8610265a20c120ce8830483128610672a832de92a4d060919050c20ced50c20ced50c204cb50c82de950609067441824189430833954196f495419706119ade929daade929dab0833952b0833952ade92804b1060906c05b0833952cc43204cb4439a1840996e494ed8439a1840996e494ed84029c737a5cb3048c84029c73443204cb4402a5f3544d0c204cb50c20ced50c20ced44308132d4182419d1060906250c20ce55065b92549a0c12320a18419daa18419daa1905b92a1840996a0c120ce8830483128610672a832dc92a832e0c2335b9253b55b9253b5610672a5610672a55b925009620c120d80b41824641430833b5430833b5418246424d38c402a6418246424d38c402a64182419d1060906250c20ce550c849a767041824641430833b5430833b5418246422d38c402a6418246422d38c402a64182419d1060906250c20ce550c845a76700610672a5610672a5620c120d620cb189610620158182419da982419da80643083122c402a5f34402a5f3820c120ced8402a5f3820c120ced8432321344029c640990c84de984323106454c402a5d34402a5d3820c120ced8402a5d3820c120ced84029c640990c84dc98432321344323106454e0c20ced60c20ced420861067608610266086106260c20ce56083048360c41824668610676a8610676ac20ce54ac20ce54a83048312c20c402ac418241b069c646416ca0c42d69c646416ca0c42cc120c402a66ca0c42cc120c402a61b28310b30483394029a7188055b28308363069c646416c60c42d69c646416c60c42cc120c402a66c60c42cc120c402a61b18310b30483394029a7188055b183083650934e5009506102642e89c640996c5a71895041a7190264320a100a99a7190264320a100a99a7189505a7191905a71880548a84029daa84029dac043204cb4402a5d4820c120ced8402a5d4820c120ced84029c6409968851c9843232144541840996c18419dac18419da8410c20cec10c20c4c18419cac1060906c1883048d10c20ced50c20ced5060906260c204c85a0c20ce54ac20ce54a3083100a8c418241b010ced8b92f5982464210ced8b92f59824642100a7190265bd2e8b610ce54b910c8132d100a76c5c97ad06092508672a5cf5a0c1232108672a5cf5a0c1232108054b9eb4182419db08054b9eb4182419db086409968a508053b5508053b5508672a5725eb4320a5eb43208025eb3048ba0a100a76aa100a76aa10ce54b9eb4182464a10ce54aa830833aa10c8132a8310b7aa10c8132a8308132dee494021d3494e31294bd683048c828433b64bd683048c828433b612f598245d0610676b0610676a2190265b06216f4b0620c122a830833b5830833b58308132d820cb7a58218419d8218418983083395820c120d831060919a0c120c4c1840990b7a4a010ced9840990b7a4a010ced98419ca958419ca94610620151883048360219db17a5cb3048c84219db17a5cb3048c842014e3204cb725f16c219ca97a2190265a2014ed8bd2e5a0c124a10ce54bdcb4182464210ce54bdcb41824642100a97b968304833b6100a97b968304833b610c8132d14a100a76aa100a76aa10ce54af4b9686414b968641004b9660917c142014ed542014ed54219ca97b9683048c94219ca955061067542190265506216e542190265506102642dc928043a6929c6252972d0609190508676c972d0609190508676c25cb3048be0c20ced60c20ced60c42dc9443204cb60c41824550610676b0610676b04196e4b0610265b0430833b043083130610672b0418241b0620c123341824189830813216e4940219db30813216e4940219db30833952b08339528c20c402a31060906c1ee494ed63169ca010d683048c85169ca010d683048c8445a72804c5a72804bdcf494ed63169ca010d683048c85169ca010d683048c8445a72804c5a72804b942014ed54219ca954219ca962d38c8c82d38c8c82034e359908d38c402b1808054be688054be704182419db08054be704182419db086b4426880538c8132d109bd30a988054ba688054ba704182419db08054ba704182419db080538c8132d109b93086b44268a9c18419dac18419da8410c20cec10c20c4c18419cac1883048ce0c42c676ac42c676ac20ce54ac20ce54ac4196312c20c402a40c120ced4c120ced41060906245cd4219dacd4219dacd421918cd42014ecd48304893494e3133508672b3494021b3520c12349a84029daa84029daa9060918a8433952a8433952a90c20cea843204c8a10c8132a418241b34bd42014e3231065ce4be6b3048c428433b64be6b3048c428433b6494e323112f521845d37a8433b57a8433b57a8432317a84029d7a9060911e929c625ea10ce55e9280435ea4182466a100a76aa100a76aa4182462a10ce54aa10c8132f4b942014e3231065ce4ba6b3048c428433b64ba6b3048c428433b6494e323112e521845f3728433b5728433b5728432317284029d729060911c929c625ca10ce55c9280435ca4182466a100a76aa100a76aa4182462a10ce54aa10c8132e4be2d38c4a418246424be2d38c4a418246421253b65152f8c9a72804a1902692f8c9a75c463269ca01290609190a3269ca01290609190a3269ca963269ca010d4861026a2d394025c45a7191905a7191904069c6252169c6409969c620158c20c20ced60c20ced60c204cb60832de9608508676085080560c41824670610676b0610676b04196e4b0610265b0428433b0428402b0620c12333048c441304833b5304833b50304831293048c4295c18850ced58850ced58419ca958419ca95841a9065841880548218419daa18419da80a304833b5304833b518419ca958419ca9410d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_17 :
    (verifyStream doneEmpty 25 18 0x2000000010000000020000000200000200800001011000000040000000040000c020000010400000202800000902000002810000100a00000094000004090000005000000024 0x200000003000000030000001dd080000e608000022800000320000001d800000228000000b0000000000000000000000000000003000000000000000000000000000 bsB_17).isSome = true := by
  decide +kernel

private def bsB_18 : ℕ := 0x45a71918c5a33952c5a33952ca2d38c8c5a3204cc5a72804c5a3100ac5a3204cce5169c6463169c6463168ce54b168ce54b168c8133169ca013168c402b168c8133322d38c8c62d19ca962d19ca948b4640998b4e50098b4620158b4640999462d38c8c62d19ca962d19ca962d1902662d3940262d1880562d1902666d38c8c831610672a5610672a58b4640998b4e5009610620158b46409980d188054ad188054ad190265ad38c8132d19ca012d38c402ad38c8133182d840990ad840990c18b68c4a58b68c4a418419ca958419ca946106201582943204c8543204c85421b56c543100a9543100a9543204cb542190265421b4e55421902666a10c8132110c8132110ced5b110da72a510da72a5100a71b514832da323132da72a532da72a5304833b532d841893048c5b540c8132d88d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_18 :
    (verifyStream doneEmpty 25 17 0x10000000020000000200000000880001081000001040000000040000c020000000400000202800000902000002810000100a00002094000004090000005000000024 0x3000000030000000d1000000e708000002800000120000001d800000328000000b0000000000000000000000000000001000000000000000000000000000 bsB_18).isSome = true := by
  decide +kernel

private def bsB_19 : ℕ := 0xb3048c82b3048c82b3048c8a9a7188054cb3048c8a9a7188054cb304833a2cc120c4ad8419caad915086ad916a84c889ca010c8c5a7191905a7191905a71918b5aa100a95aa100a941a7188055a71902648c1a71895062a10ced8b069c6462d6a8402a56a8402a569c6254169c6464169c6201569c640996aa0c20d8a0c12316a20c5982419ca0129b220c598241894d3953220c598241894d395320c120cea0c120c4a20c5982419daa100b20cb6106932688316609062014eda704182419daa100a9a704182419daa100a9a7061067670610266706106267062cc120ced50805a683048367041824690610265b0610676b062cc120ced508054d062cc120ced508054c8304833a830483130610672b0418241b062cc123310609062606090676b062cc120ced508054d062cc120ced508054c65b08313062cc122861062535610672a5610672a518418805462cc120d84c9418b30483394025362505982419daa100a9a505982419daa100a9a50610676506106265062cc120ced50805a50610266505b08365059824672830833b583166090676a8402a683166090676a8402a682d8419d82d841898308339582d8409982cc120d8316609192d8419dab0833952b0833952acc120c4b083100ab1660906c1c929daa10c8132d909c929daa10c8132d909cf494ed5cf494ed508640996c9c92804a5c929c645cf49402534e3204c89cf494025cf49402534e3231669c9280435cf4940268e4b942014e3204cb6424b942014e3204cb642494025351253b5425ea10ce54ae4b90b6414b90b641494025351253b5425ed38c8c82d38c8c82d508054ad38c402a5ee42cc124d38c8c5990e7a4a014d38c402ad38c8132d508054bdc8598241d1106090625c92804a69c640996c8492804a69c640996c8492804a6a024a76a84ba128316830483100a76d282cc120ced508054d282cc120ced508054d2830833b28308313282d06090676a8402d28308133282d841b282cc1233830833b582d06090676a8402a682d06090676a8402a682d8419d82d841898308339582cc120d82d060919410b3048c8284029db190b6414d50b3048c50609190534e3100a990609190534e3100a9906090675060906250b3048c829a71880590b3048350b6414266b6414d8ab3048c829a7188054cb3048c829a7188054cb304831265b20a1286a8402a56a8402a569c6254169c6464169c6201569c640996aa0c20d8b083129ab0833952b083395283083100ab1660906c0c120ced4610672a5610672a5304833b51683048c8493048c849032d8418932d9069d4496c834e5008640991296c204c856c204c8941aa100a996c204c8941aa100a9966090674598241895b083395599128355b20d5098c1840990ca5069ca965069ca94cb610624cb641a7510610265b062cc120ced508054d062cc120ced508054d0610625306a8432306a8402a41a72804c92f4197152f41971525008676aa0c204c892f4196c20c4029db09253b5425c9720cb8a9720cb8a9280433b55061026449720cb61062014ed84929daa12f3048c5c53048c5c5032d8418932d905094462c204c862c204c862b3048c834e3100a9a2b3048c834e3100a9a2b6106762b6106262c20ce562b6102662c8284362c8354268b6102642b6102643141971610676c14201531971610676c1420153196c20c4996c8284a16609190534e3100a996609190534e3100a9966090674598241895b0833955b20a10d5b20d5098b5420152b54201528c20c402ad38c8132c598241b04196c8454196c8454182464142cc123142cc12320d38c402a642cc12320d38c402a64182419d4182418910b3048350b641a768929db08a929db08a9280433b60c204cb4497a1660919069ca014929daa12e494ed845494ed8454940219db0610265a24b90b3048c834e500a494ed5097982464229824642282cc120c4ad906a84a23062cc120ced508054d062cc120ced508054d0610625306a8432306a8402b0610265b069ca0131724a76c14219026446724a76c14219026446724a7189494ed5097b92e534e5008640991192e534e5008640991192538c4a5253b5425e92804a834e3204c88c92804a834e3204c88c0929daa12e8a1660918a0c12320a69c62015320c12320a69c62015320c120cea0c120c4a16609190534e3100b21660906a16c8284c56609190534e3100a996609190534e3100a99660906256c8354250d508054ad508054a3083100ab1660906c0c120ced58419ca958419ca959069c62458a10c8132d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_19 :
    (verifyStream doneEmpty 25 17 0x10000000020000000200000004800001081000001040000020040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 0x3000000030000000d1080000e708000002800000120000001d800000328000000b0000000000000000000000000000003000000000000000000000000000 bsB_19).isSome = true := by
  decide +kernel

private def bsB_20 : ℕ := 0x69c646416ad909a16ad909a0c120c402a66ad909a0c120c402a669c640996ad8418969c620156acc120d8b56c8490b4e32320b56c84906090620153356c8490609062015334e3204cb56c20c4b4e3100ab5660906c60c204c860c204c860c20ced60b69ca960b69ca960b6106260c20ce560b6102660b3048360c5982468b6102642b610264300610265b5610672a5610672a518b69c625841880558b30483608830833b5822516acc120c402a6822516acc120c402a68308132d822516ad822516acc120ce500a830833958316d8c9820c120d831660919888308132da7188054c88308132da7188054c8304833a83048312832da72a832d841a88316d3b2820cb6c5820cb6c5441840996d38c402a6441840996d38c402a64182419d4182418983083395820c120d83166091945a7191905ab6424830483100a99ab6424830483100a99a7190265ab610625a7188055ab3048362308132dab0833952b0833952a0c120c4b083100ab1660906c1083048c8283048c8281918b6a8188054a8188054a8304833a8190265a819ca012832da72a4a081918b8325b0834498206462daa0620152a0620152a0672804a0cb69caa0cb8308c98b69c685840996d58419ca958419ca9462da71896106201580c8132d8a0c120ced432da72a532da72a5304833b532d8418910d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_20 :
    (verifyStream doneEmpty 25 17 0x10000000020000000200000008800001081000003040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 0x3000000030000000d5080000e708000002800000320000001d800000328000000b0000000000000000000000000000003000000000000000000000000000 bsB_20).isSome = true := by
  decide +kernel

private def bsB_21 : ℕ := 0x25ea100a76c184099125ea100a76c184099125ea100a76c18409970929c6462929c625297a84029db062cc124e4b942014ed830813224b942014ed830813224b942014ed8308132e12538c8c52538c4a52e508053b60c598249ed3940250e4b6102644d3940250e4b6102644c5c8676ac20ce54ac20ce54ad394021ac20c402b05b0813215b0813215b0833b559824641a71a8402a659824641a71a8402a65982419d16c20ce5490864099088640990886409968864641a802903100a76c1840990f4ca100a76c110c8132110c8132d10c8c83510c813210508640990886409968864641a8864099088053b6306102643d308054bd06091908b4f29b062cc85a71918b5a72804a5b062cc85a7190265b20a100a99a7188055b05080562d3952f4230833952b08339528c20c402ac598241b040c4029db0610264393284029db0443204c8443204cb4432320d410c8132114219026422190265a2191906a2014ed8c1840990e4c2190264220152e418246422d3ca6c18b32169c6462d69ca012969c640996c828402a66c18b32169c620156c1420158b4e54b908c20ce54ac20ce54a3083100ab1660906c106090676a6090676a065b0831265b20d3a8100a76c60c204cb44a100a76c60c204cb44a10c8c83510c813216c845a72a610c813216c845a72a614d8316892d8316892d3940252d38c8132d90508054cd38c8132d90508054cd38c402ad828402b1610264496102644918419ca958419ca946106201562cc120d84a485b20d6483048c64832d906485982464929c6264859824641a718805a49280433b60c204cba4928043648598246724196c83542cc123142cc12320d38c402a642cc12320d38c402a64182419d4182418910b3048350b641a76420152f9220152f922191906a08053b60c204cb43d308054bd0b3048c834f2a4f42d906af4182462f4196c82f42cc122f494e312f42cc12320d38c402cf4940219db0610265cf494021af42cc12324196c83542cc123142cc12320d38c402a64182418942d9069d788054ba488054ba48864641a82014ed8308132d0e4c20152e42cc12320d3ca9390b641ab9060918b9065b20b90b3048b92538c4b90b3048c834e3100b3925008676c184099739250086b90b3048c9065b20d50b3048c50b3048c834e3100a99060906250b641a75c6090676a0b304831265b20d3a8304833b5304833b5610672a5610672a5641a718916d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_21 :
    (verifyStream doneEmpty 25 17 0x30000000020000000200000100800001081000001040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 0x3000000030000000dd080000e708000022800000320000001d800000328000000b0000000000000000000000000000003000000000000000000000000000 bsB_21).isSome = true := by
  decide +kernel

private def bsB_22 : ℕ := 0x864099688054be904182419db08054be904182419db08646428880538c8c59910a3d30a10c8132d100a975208304833b6100a975208304833b6100a71918b3221472610c8c851150610265b0610676b0610676a08304833a830483130610672b0418241b062cc12345b0813215b0833b55b0833b5598246424d38c402a6598246424d38c402a65982419d1660906256c20ce55664424d5664418466b6102642b610676ab610676ab3048c845a7188054cb3048c845a7188054cb304833a2cc120c4ad8419caacc8845aacc88308cc0610672a5610672a5418241896106201562cc120d8218419ca9662190264221cd6c204c87a4a76c21cd6c204c87a4a76c2014e39b92f4182464219026422014e39a20152e9aa26b6102642b610676ab610676ab61026422cc120ce8b3048312b610672ab321e92a4d660919056c20ced56c20ced56c204c856c821e9566090674598241895b0833955990f495599106119a1e929daa1e929dab0833952b0833952a1e92804b1660906c0430833952cc43204c84439ad840990e494ed8439ad840990e494ed84029c737a5c83048c84029c73443204c84402a5f3544d6c204c856c20ced56c20ced45b0813215982419d1660906256c20ce55664392549acc12320ad8419daad8419daad904392ad840990acc120ce8b3048312b610672ab321c92ab3220c233439253b5439253b5610672a5610672a54392500962cc120d808598246415b0833b55b0833b5598246424d38c402a6598246424d38c402a65982419d1660906256c20ce556c849a7670598246415b0833b55b0833b5598246422d38c402a6598246422d38c402a65982419d1660906256c20ce556c845a76700610672a5610672a562cc81896106201562cc120d8182419da982419da8065b0831220c1232134c120ced4c120ced4c1232134cb84de94cb61062444cc1232134c120ced4c120ced4cb84dc94c1232134cb61062444e0c20ced60c20ced420b6106760b6106260c20ce560b6102660b3048360c5982466b610676ab610676ac20ce54ac20ce54ab3048312c20c402ac598241b09a8433b59a8433b59a8432319a84029d9a9660919a4a71899a8433952692804366a59824693508053b5508053b552cc1231508672a5508672a552d8419d508640991421902654b304836697a84029c6462cc89c97cd060918b508676c97cd060918b508676c929c646225ea5b08ba6f508676af508676af5086462f508053af52cc122f494e312f508672a3d250086bd4b3048cd42014ed542014ed54b3048c54219ca9542190265e97284029c6462cc89c974d060918b508676c974d060918b508676c929c646225ca5b08be6e508676ae508676ae5086462e508053ae52cc122e494e312e508672a39250086b94b3048cd42014ed542014ed54b3048c54219ca9542190265c97c5a71894b3048c8497c5a71894b3048c8424a76ca2a5f1934e500943204d25f1934eb88c64d3940252cc12321464d3940252cc12321464d3952c64d394021a96c204d45a72804b88b4e32320b4e3232080d38c4a5ad38c402ad38c813318418419dac18419dac1840990c16643d2c16a10cec16a100ac18b3048ce0c20ced60c20ced60b321c960c204c860b5086760b5080560c598246660918b826090676a6090676a060918b5288316a19dab16a19dab0833952b08339528c20c402ac20d4b3305b0833b55b0833b5014d38c8c82d9418b42d38c8c82d9418b41824188054cd9418b41824188054c365062d0609067280534e3100ab6506106c60d38c8c82d8c18b42d38c8c82d8c18b41824188054cd8c18b41824188054c363062d0609067280534e3100ab6306106ca02190264220152ea4166090676c20152ea4166090676c2014e3204c85c28e4c219190a2219026422a0c204c860c20ced60c20ced420b6106760b6106260c20ce560b3048360b4182468b610676ab610676b0934e500950610265a289c640990c5a71895041a7190265b20a100a99a7190265b20a100a99a7189505a7191905a71880548a84029daa84029daa843204cc18409968418419ca958419ca941841880558b3048360219db1725e83048c84219db1725e83048c842014e3204c87a5d16c219ca97221902642219026422014ed8b92f42cc124a10ce54b9e85982464210ce54b9e859824642100a973d0b304833b6100a973d0b304833b610c8132110c8132114a100a76aa100a76aa10ce54ae4bd0b6414bd0b641004bd060917420c20ced60c20ced60c204c860b321e960b6106760b6106260c20ce560b3048360b41824670508053b5508053b5508672a5cf42cc12325418b3215418419d508640995418b43d50864099541840990f724a010e9a4a71894a5e8598246414219db25e8598246414219db097a0c122e830833b5830833b510c81321831687a5831660915308132d0f4940219db308132d0f4940219db308132d0b083395283083100ab1660906c0433b62f4b906091908433b62f4b9060919084029c640990e4be2d8433952f443204c8443204c844029db17a5c85982494219ca97b90b3048c84219ca97b90b3048c8420152f72166090676c20152f72166090676c21902642219026422942014ed542014ed54219ca95e97216c8297216c82009720c122f8418419dac18419dac1664392c1840990c16c20cec16c20c4c18419cac1660906c1683048ce0a100a76aa100a76aa10ce54bdc85982464a8316642a830833aa10c8132a8316872a10c8132a8308132d0e494021d3494e31294b90b3048c828433b64b90b3048c828433b612e418245f0610676b0610676b062d0e4a21902643062cc122a610265a1c9280433b6610265a1c9280433b6610672a5610265a106106201562cc120d83dc929dac62d394021a16609190a2d394021a1660919088b4e50098b4e50097b9e929dac62d394021a16609190a2d394021a1660919088b4e50098b4e50097284029daa8433952a8433952c5a7191905a7191904069c6832d1a718805630100a97cd100a97ce0b304833b6100a97ce0b304833b610d0b84d100a71902642e137a6100a71a1153100a974d100a974e0b304833b6100a974e0b304833b6100a71902642e1372610d0b84d100a71a1153830833b5830833b5082d8419d82d841898308339582d060919c18b40ced58b40ced58419ca958419ca9462cc8189610620158182419da982419da82cc120c488304833b5304833b518419ca958419ca9416d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_22 :
    (verifyStream doneEmpty 25 18 0x2000000010000000020000000200000200800001081000001040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 0x200000003000000030000001dd080000e708000022800000320000001d800000328000000b0000000000000000000000000000003000000000000000000000000000 bsB_22).isSome = true := by
  decide +kernel

private def bsB_23 : ℕ := 0xa32d421b93048c8a84029c6e4be3048c8a84029c6e4be304831290cb508674c120c4a4cb545845065a843726091905080538dc97c6091905080538dc97c18241894996a10ce98241894996a8308a014642843726091915080538dc97c6091915080538dc97c60906252190a10ce98241894990a8b08acc85086e4c12320a100a71b92f8c12320a100a71b92f8304831293214219d3048312932150611582a833952ea2d3940250c8132e8e4be3940250c8132e8e4be38d420152ea2cc123238d420152ea2cc12320e375166468ce54ba8b4e500943204c8a392f8e500943204c8a392f8e3508054ba883048c8e3508054ba883048c8e37510641ae19ca97ae19ca97a0e188053ae494e322386a100a8e49402534100a71b910ce54bd10ce54bd010dc929d0142190264221902642219ca97a2014e3725f341824642014e3725f3418246421b9253a2014e37229021902642219ca97a219026422014e3725f241824642014e3725f2418246421b9253a2014e372290832dc97a832dc97a859824628598246220c120cea0cb70c8a0c120c4a16e19caa16e494ed04372d134433952f44029c6e4be683048c84029c6e4be683048c843724a7443204c84520cb725ea1660918a1660918a0c120cebd2538c8a0c120c4a16e19caa16e494ecc4372d124433952f44029c6e4be483048c84029c6e4be483048c843724a7443204c84520cb725ea1660918a1660918a0c120cebd2538c8a0c120c4a16e19caa16e494ec810832dc97a832dc97a85086462850864628508054a8304833a832dc322830483128508672a8508053b4508054bd508054bd5086409940196e1918996e1918996e494e8196e494ea0c120c4a4c12322a100a71b92f8c12322a100a71b92f8c120c4a4c870c8c4c8724a74321c929d5a8c120c4a4c12320a100a71b92f8c12320a100a71b92f8c870c8c4c120c4a4c8724a74321c929d5a9664392f5664392f56a10c8c56a10c8c56a100a956609067566438645660906256a10ce556a100a768a100a97aa100a97a64386462643864626439253aa10c8132b10c81321100a71b92f92cc1232100a71b92f92cc1232528402a5ea8402a5eac0c870c8c4c870c8c4c8724a74321c929d598246450e1a8402a5f18246450e1a8402a5f190e1918990e494e99116106990e494eacc12320870d420152f8c12320870d420152f8c870c8c4c8724a74c8830834c8724a756d19ca97ad19ca97ad38d420152e4182464d38d420152e4182464d188054ad38d420152e42cc124d38c8132d38c402ad38c8133469ca01286409968725f1ca01286409968725f1c6a100a97216609191c6a100a97216609191ca9720c8d70ce54bd70ce54bd070c4029d1c92804a50219ca97a219ca97a021b9253a080538dc8a073d433940252d38dc97c938dc97c938dcf4940252cc123238dcf4940252cc12320e312966468ce50094b4e3725f24e3725f24e373d25009483048c8e373d25009483048c8e31290641a20152f9220152f92021b9253a020152f72a908676ca6886e494ed94d660919086e494ed94d660919086e494e88676ca6820152f72a988676ca6886e494ed94d060919086e494ed94d060919086e494e8219db29a20152f72a9c9a71918c9a71918c9a71b92c9e970cec9e970c89269ca01249a72804ce4f4b86462f4b864623d2538c8bdc3204cbdc92804bdc3204cc9ea10c8132832dc97c932dc97c932dc323132dc323132dc929d032dc929d421c92804acc8725f24c8725f24c870c8c4c870c8c4c8724a740c8724a75633952f9233952f920e908640990bd2e1918bd2e1918be4b3048a9a72a5f25a7188054be4b3048c9a7188054be4b3048c9a7280435a7190265a71b92f5071b92f92728043725f25982464728043725f2598246471b92f9272a5c3121ca97a84b64d3940252d3952f92d38c402a5f24182464d38c402a5f24182464d394021ad38c8132b7a5c32317a5c32317a5c33b57c90609151c6e4be49ca010dc97c90609191ca010dc97c9060919072a5c31271b92f9272a5ea12d93d421918bd421918bd42014ebd2538c88f494e312f508672a3d42014ec942014e35e929c6462929c646224a010cea5c3204c8970c8132f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_23 :
    (verifyStream doneEmpty 25 18 0x1000000010000000020000000208000000800003001000000040000000040000c020000000400000202800000902000002810000100a00004094000004090000005000000024 0x4000000040000000100000033000000050000000ef08000012800000120000001d800000128000000b0000000000000000000000000000001000000000000000000000000000 bsB_23).isSome = true := by
  decide +kernel

private def bsB_24 : ℕ := 0x518246454d38c402a5f18246454d38c402a5f18246454d38c402a5d1824189486439253a609191534e3100a9746439253ab3048c829a7188054be3048c829a7188054be3048c829a7188054ba0c120c4a4c8724a74c12320a69c620152e8c8724a7560a5990e4bd5990e4bd610264396454219d610620155aa2c20d828402a5ea8402a5ea8402a5c982418948a8b0833aa10c8132b508054bd508054bd61026439508054b9065c58419e61062015508640996456a10d828402a5ea8402a5ea8402a5c860906252a830833aa10c8132b05982419d54542014e3204c8725f4542014e3204c8725f3081321cb22a10cec543204cb083100ac543204cc1420152f5420152f5840990e450c4029d5086409961062015508640998c142014e3204c8725f4142014e3204c8725f3081321cb20a10cec143204cb083100ac143204cc5420152f5420152f5840990e450c4029d50864099610620155086409981c6252e2c204c8725f1c6252e2c204c8725f1ca010d4b8b081321d1c6409969c6a5c589c6252cc8d38c4a5c1840990e4be38c4a5c1840990e4be394021a9706102643a38d4b83138c8132d38c4a5991aa100a97aa100a97aa100a9720a188053aa10c8132b014219ca97a219ca97a219ca97200219ca97229e33940252d38c8c8a939402545840990e4be39402545840996f4ba0e312a2c4e54b9064e54bd6646a8672804a5a7191905272804a83081321c97c72804a8308132de974718950621ca9720c9ca97acc8d54862534e54620152e64e4940252e4182419daa100a97ce4182462e4182462e4940252e494e322e4182419daa100a97c0e494021a49c8304833b5420152f9c92804a5c83048c5c92804a5c929c645c9280433b551610269c83048c8a9a7188059c9280433b551610269c9280435c97acc12322a100a7a4e4182419daa100a97ce4182462e4940252e4940252e494e322e4940219daa8308134e418246414d38c402ce4940219daa8308134e494021ae4bd6609190508053d2051c625520c204c8725f1ca010d5483081321d1c6aa4189ca012a89ca9720c9ca97acc8d39402551840990e4be39402551840996f4ba38c4aa3138c4aa313952e4193952f5991a71aa897a71aa89727280435512e41824647280435512e418246472a5c83272a5eb3272a68a12d508054bd508054b9050c402a550c8132150c4029d14219026450864099a34672a5eb4672a5cb4e50094b4625458b4620152b4640990b4e312a2b4e3204cb4e3100ab4e3204cd1a72804a8b081321c97c72804a8b08132de974728043527189516272a5c83272a5eb3235a33952f5a33952e5a312a0c5a72804a5a3100a95a3204c85a7189505a7190265a7188055a71902668d39402541840990e4be39402541840996f4ba38c4a831394021a93952e4193952f5991a0a10ce54bd10ce54b900433952f4433952e453cc8725f34c8725f34c874a6f5080538c8c8c874a6f5080538c8c8c8724a74c874a6f4321c929d5cdc97a9a728043204cb9c83048c5c83048c5c929c645c830483129a72a5f39c929c625c832e6f5c97cd665c9280435c97a9a7647190265cdea100a97472a5c832e6f508646472a5c832e6f508646472a5c8321c64099737a8402a5d1ca97a84b4c8725f34c89392f5080538c8c8c89392f5080538c8c8c8724a74c89392f43226f5095b92f5080538c81322739060918b9060918b9250094f9a0c120cf392538c8b92f9a0cb92538c4839250086b9137a84ca63d421918bd421918bd42014ebd2538c88f494e312f508672a3d250086bd42014ecd42190265e929c6462929c64629280433a09720c122f59ca973e49ca973e49c6409969ca9720c120c4a5c591c6409969c6252cc9ca97b906091915a8534e54b9f24e54b9f24e54b9060906252e0c8e3204cb4e3204cb4e3129664e54bdc83048c82d429a0b100a97c9100a97c910da72a5ee42cc123210da72a5ee42cc123210c8132110c8132d1472a5cf9272a5cf927188054bdc859824647188054bdc859824641c6409968d321c97c9321c97c90321c929d0321c929d5c8c120c4a4c8725f24c8725f24c873d250094d38c8c8c8724a74321c929d5a8c120c4a4c8725f24c8725f24c120d420152e7ca2c8c8724a74321c929d5a8402a5f24402a5f244029c640990e7ca2c8100a71919193d2e41a10ce54b915230483129321c97c9321cf49402534e3232321c97c9321c929d0c8724a756a30483129321c97c930483508054b9f2832321c97c9321c929d0c8724a756a100a97c9100a719026439f2832100a97c904029c646424f4b9068433952e454a4d38c8c64d38c8c64d3952e64f724a764d38c402a5ee41824a4f4b90664d3940264d3952e64d3940266d38c402a5ee4182464d38c402a5ee4182465210c81321100a719026439f29b2100a719026439f29b2100a9720cb94d8419e100a97c914e4be5362e4be536260919393dc9280433c60919392e7a4a012e7a4a012830483129322727b92500943232322727b92500943232321c929d93d250095a8433952e7ca683048c8433952e7ca683048c8402a5cf94d06090678402a5f24433952e4549660918c9660918c9664392c9ee494e927a5c83327a4a01249660906c9e92804cd420152f54219ca973e4b3048c94219ca973e4b3048c94219ca954219ca95420152e7c96609067942014e3204c873e5194219026542014e3232325990e942190265420152e419728b083a66090625260906a100a97ca2c8464392f9328b0833b28b0813327a4a012b188054b9f2598246425308132e4b08132e4f724a010cf32327b92500943204d3083100ab2327a5cc0402a5f244029c640990e7ca2c8402a5c832e51610678402a5f24433952e4528402a5ea8433952e7c966091928433952e7c966091928433952a8433952a8402a5cf92cc120cf284029c640990e7ca12843204ca84029c646424b321d2843204ca8402a5c832e5061074cc120c4a4c120d420152f941918c8725f2650610676506102664f49402563100a973e4b3048c8ca610265c9610265c9ee4940219e6424f724a01286409a610620156424f4b98880538c81321cf941908054be488054b9065ca0c20cf08054be488672a5c8a05982419d900f720c1223dc92804bd250086bdc92804c8672804a5a719191527190265a719026421c6254588d50ce50094b4e32320a4e3204cb4e3204c84e312a0c41aa4392f5982419ca012a439e929daa10c8132e4196f724a76a8432324196f724a76a843232106090675065bdc92804a69c649065bd2550e4940264d38c402a5ee4182464d38c402a5ee4182464a68c8132d68c8132169c6a100a9720c123269c6a100a9720c123268c402a568c8132169c6a100a97b90609269c6409969c6201569c64099a34e3204cb4e3204c84e3508054bdc83048c8e3508054bdc83048c8688640996886409908028e32322b321c92804a8e32322b321c92804a8e3204c84e3204cb4e5008640990e7ae2c86a943204c8543204cb5421b4e54bdc83048c943100a9543204c8542014e3204c873d71942190265421b4e5542190266672804352719026427190265a71a8402a5ee4182464354219026422190265a2014e3204c873d716420152f720cb8b0833c28e32320b321c92804a8e32320b321c92804a8e3204c84e5008640990e7ae0c8e3204cb46a943204c85421b4e54bdc83048c943204cb543100a9543204c8542014e3204c873d70942190265421b4e55421902666728043527190264271a8402a5ee41824647190265a354219026422014e3204c873d70642190265a20152f720cb830833c280c8724a75ee494025ee49402567191914196f49402547191914196f49402547190265a71902642728043204cb7b91164354a190265aa1902642a10da72a5ee4182464a188054aa1902642a100a7190265bdc88ca10c8132a10da72aa10c81333394021a938c8132d38c8132138d420152f720c12321aa10c8132d10c81321100a7190265bdc88b2100a973d664458419e14f4b911626439253af724a012f724a012b38c8c820cb7a4a012a38c8c820cb7a4a012a38c8132d39402190265bdc883238c813211aa50c8132d5086d3952f720c123250c8132150c402a550c813215080538c8132dee442508640995086d3955086409999ca010d49c6409969c6a100a97b90609191c6409908d508640996880538c8132dee44190864099088054b9eb3220c20cf0a7a5c8831321c929d7b9250097b92500958196f494eb9e92804b9e92804a1c83048c5c83048c525008674724a71894b9060917883048312e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_24 :
    (verifyStream doneEmpty 25 18 0x1000000010000000020000000300000000800003001000000040000000040000c020000040400000202800000902000002810000100a00000094000004090000005000000024 0x4000000040000000100000033008000050000000ef08000012800000120000001d800000128000000b0000000000000000000000000000005000000000000000000000000000 bsB_24).isSome = true := by
  decide +kernel

private def bsB_25 : ℕ := 0xd3048c8b4e3100a974a3048c8b4e3100a974a304833b50cb69ca94c120ced4cb69c624cb6c5845060919069c620152e9460919069c620152e94182419da996d3952982419da996d38c4996d8308a01b06454e9306454e9306454e4b0645aa724a010c81346090676b0645aa128645aa749645aa749610672a5184188054645aa10d834e54ba4b4e54ba4b5421918b5420152b4e3204c8c20c402ad38c8132c20c402b18b20a7498b20a7498b20a7258b20d539250086409a304833b58b20d5094320d53a4b20d53a4b08339528c20c402a320d5086c5a72a5d25a72a5d25aa10c8c5aa100a95a71902646106201569c6409961062015802843204cb4c12322d38c402a5d28c12322d38c402a5d28c120ced4321a72a5321a7189304833b5321b161159824641a7188054ba51824641a7188054ba506090676a6434e54a6434e3126090676a64360c22b04182418969c6253a49c6253a481c6201528072a5ca12d949660918c9660918c9660919169c62015349660919169c62015349ca10c8c9c9280433b62c204d49c9280433b62c204d49660906c9c92804ce4b3048c64b3048c64b3048c834e3100a9a4b3048c834e3100a9a4e5086464e4940219db061026a4e4940219db061026a4b3048364e494026665c9c97a65bd2e9265bd2e534e5008646465bd2e534e50086464182419da99727284a1f259824632598246325990f4b272843232725e83325982419daa100a97d2598241b2724a01334b94d39402190265ca494e3231494e32310494ed50978864099088054ba4b321a7191908054ba4b321a7191908640990ba4b3048a9250094869c640997292538c8c52538c8c5253b50652e521a75ed3952e92d38c402a5d25982464d38c402a5d25982464d38c8132e4e508054cd38c813220e3129d240e3100a94e3129d240e54b9425b2920c1231920c1231920c12322d38c402a6920c12322d38c402a69394219193925008676c58409a93925008676c58409a920c120d939250099c9060918c9060918c9060919069c62015349060919069c62015349ca10c8c9c9280433b60c204d49c9280433b60c204d49060906c9c92804cc449ca100a76acc1232449ca100a76acc1232449ca10c8132da72a64182419d449c9280433b566092418241894196d395449ca10d449c929da34e50094b4e3100a974906091934e3100a974906091919139392add29a0cb69ca010c8c9d29a0cb69ca010c8c8402a5d29a0c120ced9d2418245449c9280433b566091949c9280433b5660919196d3952982419dac9c92804a2483048c6483048c64832de964e50864648304833b5420152fa4e4bd666483048364e49402666449c97a643d2e92643d2e534e50086464643d2e534e50086464643d253a6090676a19127284ade9729a728043204c894929c6462929c64620929daa12f38c4a749038c402a5038c4a7493952e5096c9ca10c8c5ca10c8c5ca100a75c929c644724a7189728433951c9280435ca100a764a10ce54aa10c8132e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_25 :
    (verifyStream doneEmpty 25 18 0x1000000010000000020000000600000000800003001000000040000040040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 0x4000000040000000100000033108000050000000ef08000012800000120000001d800000528000000b0000000000000000000000000000005000000000000000000000000000 bsB_25).isSome = true := by
  decide +kernel

private def bsB_26 : ℕ := 0x14609191534e3100a97c609191534e3100a97c609191534e3100a97460906252196e494e98246454d38c402a5d196e494ea0c12320a69c620152f8c12320a69c620152f8c12320a69c620152e83048312932dc929d3048c829a7188054ba32dc929d4029065b92f5065b92f5840996e50a10c8c5060906750609062584188055841880562832dc97a832dc97ac204cb72850864628304833a83048312c20c402ac20c402b0508054bd508054bd508054b9032dc929d5086409944542014e3204cb725f4542014e3204cb725f308132dcb22a10cec543204cb083100ac543204cc1420152f5420152f5420152e450c4029d5086409961062015508640998c142014e3204cb725f4142014e3204cb725f308132dcb20a10cec143204cb083100ac143204cc5420152f5420152f5420152e450c4029d50864099610620155086409981c625222c204cb725f1c625222c204cb725f1ca010d488b08132dd1c6409909c6a44589c62520c8d38c4a441840996e4be38c4a441840996e4be394021a910610265ba38d4883138c8132138c4a4191aa100a97aa100a97aa100a9720a188053aa10c81328014219ca97a219ca97a219ca972008672a5c829e65b92f9a65b92f9a65ba537a84029c646465ba537a84029c646465b9253a196e94de996e494ea2665b92f9a65ba497a84029c646465ba497a84029c646465b9253a196e925e99737a84a1c97a84029c64099739cb3048c5cb3048c5c92804a7cd66090679c929c644724a71891c97cd665c9280435cb9bd42653725ea69ca010c8132272cc123172cc1231724a7191725f3419724a718972cc89bd72cc120c4a69ca97ce724a010d725ea69d91c64099137a8402a5d1ca972cc89bd4219191ca972cc89bd4219191c64099137a8402a5d072a5cb3272a5ea12d1ea10c8c5ea10c8c5ea100a75e929c6447a4a71897a8433951e9280435ea100a766f19ca012969c6464549ca012a2c204cb725f1ca012a2c204c87a5d07189516272a5e83272a5cb3235433940252d38c8c82939402541840996e4be39402541840990f4ba38c4a8310e54bd064e54b96646aa43100a9723129a72b2724a0129724a0129a71902643e72cc123172cc1231724a0129724a7191072cc120ced508054be724a010d24e49402534e3204c87ce4940252e5982462e4940252e494e322e4940219daa8b08134e598246454d38c402ce4940219daa8b08134e494021ae4bd0609191508053d2724a0129a71902643e72cc1231724a0129724a0129724a7191724a010ced5418409a72cc12320a69c62016724a010ced5418409a724a010d725e83048c8284029e9028e50086aa41840990f8e312a906102643d2e8e35520c4e5009544e54bd064e54b966469ca012a8c204cb725f1ca012a8c204c87a5d1c6255189c6255189ca97a0c9ca972cc8d38d544bd38d544b9394021aa897a0c1232394021aa897a0c12323952f4193952e599395345096a8402a5ea8402a5c828640990a8620152a862014e8a10c81322843204cd1a33952f5a33952e5a72804a5a312a2c5a3204c85a3100a95a7189515a7190265a7188055a71902668d39402545840996e4be39402545840990f4ba394021a938c4a8b13952f4193952e5991ad19ca97ad19ca972d1895062d3940252d1902642d188054ad38c4a82d38c8132d38c402ad38c8133469ca012a0c204cb725f1ca012a0c204c87a5d1c6254189ca010d49ca97a0c9ca972cc8d0508672a5e88672a5c80219ca972219ca97a2906090625e929c6462929c64629280433a0972cc122f408054be488054be4886d3952f72d060919086d3952f72d060919086409908a3952e7c93952e7c938c402a5ee5a0c123238c402a5ee5a0c123238c81321069ca973e49ca973e49c6409909ca972cc120c4a44591c62520c9c6409909ca97b96609191428534e54b9f24e54b9f24e54b966090625220c8e3204c84e3129064e3204c84e54bdcb3048c821429a0a10c8132832dc97c932dc97c9032dc929d032dc929d448402a5f24402a5f2443204c84402a5ee59910610678433952e4402a5cf945904182494a10c81321100a97c9100a97c9100a7190265b9f28b2043204c8452dcf9458a0cb725f24cb725f2432dc929d0cb725f28b083394028cb724a7512100a97c910c81321100a97c9100a97b9664458419e10ce54b9100a973e506450609252843204c84402a5f244029c640996e7ca0c8402a5f2410c8132114b73e5062832dc97c90cb725f24cb724a7432dc97ca0c20ce500a32dc929d44a4d38c8c64d38c8c64d3952e64f724a764d38c402a5ee59824a4d3952e64d3940264f4b96664d3940266d38c402a5ee5982464d38c402a5ee5982465210c8132d100a7190265b9f29b2100a7190265b9f29b2100a972cc894d8419e100a97c914e4be5362e4be536260919393dc9280433ce7a4a01260919392e7a4a012b10c813215197393dc92804a1919197393dc92804a1919196e494ec9e92804a0433952e5ce483048c8433952e5ce483048c8402a5cb9c906090678433952e4402a5f24549060918c9060918c9065b92c9ee494e849e92804c9e972ccc9060906c9e92804cd420152f54219ca973e483048c94219ca973e483048c94219ca954219ca95420152e7c90609067942014e3204cb73e5194219026542014e3232324196e942190265420152e599128b083a6219026423100a973e483048c84a30483508054be5164232dc97c99458419d9458409993d25009430813224b0813224f724a010cf32327a5cb083100ab2327b92500943204d40402a5f244029c640996e7ca2c8402a5cb32251610678433952e4402a5f24528402a5ea8433952e7c906091928433952e7c906091928433952a8433952a8402a5cf920c120cf284029c640996e7ca12843204ca84029c646424832dd2843204ca8402a5cb3225061074c43204c84620152e7c906091919460906a100a97ca0c8c65b92f932830833b2830813327a4a01286102644961026449ee4940219e6424f4b9610620156424f724a01286409a8880538c8132dcf941908054be488054b96644a0c20cf08672a5c88054be48a04182419d900f72cc122f724a0123d250086bdc92804c8672804a5a719191527190265a719026421c6254588d50ce50094b4e32320a4e3204cb4e3204c84e312a0c41aa43d2e5982419ca012a43dc929daa10c8132e4196e7a4a76a8432324196e7a4a76a843232106090675065b9e92804a69c649065b92550f4940264d38c402a5cf4182464d38c402a5cf4182464a68c8132d68c8132169c6a100a97a0c123269c6a100a97a0c123268c8132168c402a569c6a100a973d0609269c6409969c6201569c64099a34e3204cb4e3204c84e3508054b9e83048c8e3508054b9e83048c8688640996886409908028e32322b321e92804a8e32322b321e92804a8e3204c84e3204cb4e5008640990f72e2c86a943204c8543204cb5421b4e54b9e83048c943204c8543100a9542014e3204c87b971942190265421b4e5542190266672804352719026427190265a71a8402a5cf4182464354219026422190265a2014e3204c87b9716420152e7a0cb8b0833c28e32320b321e92804a8e32320b321e92804a8e3204c84e5008640990f72e0c8e3204cb46a943204c85421b4e54b9e83048c943204cb543204c8543100a9542014e3204c87b970942190265421b4e55421902666728043527190264271a8402a5cf41824647190265a354219026422014e3204c87b970642190265a20152e7a0cb830833c280c87a4a75cf494025cf49402567191914196e49402547191914196e49402547190265a71902642728043204cb73d1164354a190265aa1902642a10da72a5cf4182464a1902642a188054aa100a7190265b9e88ca10c8132a10da72aa10c81333394021a938c8132d38c8132138d420152e7a0c12321aa10c8132d10c81321100a7190265b9e88b2100a97b9664458419e14e4bd1162643d253ae7a4a012e7a4a012b38c8c820cb724a012a38c8c820cb724a012a38c8132d39402190265b9e883238c813211aa50c8132d5086d3952e7a0c123250c8132150c8132150c402a55080538c8132dcf442508640995086d3955086409999ca010d49c6409969c6a100a973d0609191c6409908d508640996880538c8132dcf44190864099088054bdcb3220c20cf0a725e8831321e929d73d2500973d2500958196e494ebdc92804bdc92804a1cb3048c5cb3048c525008675c929c6244b96609178e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_26 :
    (verifyStream doneEmpty 25 18 0x1000000010000000020000000a00000000800003001000004040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 0x4000000040000000100000033508000050000000ef08000012800000520000001d800000528000000b0000000000000000000000000000005000000000000000000000000000 bsB_26).isSome = true := by
  decide +kernel

private def bsB_27 : ℕ := 0x106464e7ad3048c8c93048c829a7188054be304833b5420152f74a304831290c12323273d253b5429020152e92219ca97a20152e9234e3204cb4e3204ca8c1232324c12320d38c402a5cf8c12320d38c402a5d28c120ced4304836c1919392500a3048c83540c402a5e8d3952f7490e54bdd2438c402a5ee9458409a0e3100a97ba516102686ca2c849cf5a60919092609191534e3100a97c609062526090676a8402a5ee9418246424e7a4a76a8520402a5d24433952f4100a974969c6409969c640995182464249824645a7188054b9f182419da9824645a7188054ba5060906d8b212724a0146091916a8188054bd1a72a5ee92072a5ee927188054bdd283081341c620152f74a0c204d0d908672a5e88672a5ee93506091908672a5ee93506091908676a0c88054ba545982419db0a39402190265d24e4be38c402a5d2a2cc123238c402a5d2a2cc12329392500924e494025a219ca97a219ca97ba544182464219ca97ba54418246420152e95106090676c219dab3228e500864099149392f8e3100a974a883048c8e3100a974a883048c893925009939250096c9a72a5ec9a71918c9a71918c9a72a5ec9cf494e849a728049269ca013430483100a973e6d94630483100a97cdb28b23048c8c90c12323273e6d394028c12323273e6d3940291269c6463273d253b2725f369ca010c8135269ca0132725f369ca010c813517a4a76c97a5d28b11e929c645e9280433b651610269ee494025e9280433b651610269e9280435ee49402666090620152e7cdb2846090620152f9b650646091909218246424e7cda7280518246424e7cda72805224d38c8c64e7a4a764e4be6d3940219026a4d3940264e4be6d3940219026a0f4ba5062f494ed923d2538c8bd25008676ca0c204d3dc92804bd25008676ca0c204d3d250086bdc92804cc246090676a8402a5ee9465c9c97a65c9cf494ed508646465c9cf494ed50864646090676a8402a5ee946090676a21a72a5d24cb9392f5a7188054ba4b3048c9a7188054ba4b3048c9a7190265a7190265c9cf4940290d3952e92d19ca97ad38c402a5d25982464d38c402a5d25982464d38c8132d19ca0128188054bd1a72a5ee921c620152f7496609191c620152f7496609191ca97ba480d6464e4bd610265c9610264464e4940219e64506090620152f74a610264464e7a4a718a6106201561062015808672a5e88054ba48864099088054ba4b3220c20cf08054ba488054bdd28b208304928e312906091919392f8e54bdd24e3100a97ba4b3048c8e3129064e3204c84e54bdd28b081321429a65c9c97a0609191939e9280433c6091919219728b08a0433952f443204c84402a5d24402a5d259911610678402a5d24402a5ee941914182494c849c97ac204cb92c204c8849c9280433cc820c120c402a5ee94c204c8849cf494e314c20c402ac20c402b138c4a418246424e4be38c402a5ee92cc12323952f74938c4a41938c813213952f74a0c204c850a69972725e818246424e7a4a010cf18246424865ca0c22805982419d908054ba488672a5e88054ba4832da7191908054ba4832da7191908054bdd24182419db08676acc8a100a974910ce54bd69c620152e920c123269c620152e920c123269c6409969c64099508054ba488672a5e886d3952f749060919086d3952f749060919080538da88676acc8a188054bd1a72a5ee921c620152f7490609191c620152f74906091901ca97ba48d6464e4bd61026449610265c64e4940219e610265c64e7a4a718a6106201564566090620152f74a61062015808672a5e88054ba48864099688054ba4832e0c20cf08054ba488054bdd28b20b304928e312966091919392f8e54bdd24e3100a97ba483048c8e3204cb4e3129664e54bdd28b08132d429a6449c97a0609191939e9280433c1824646499128b08ac433952f443204cb4402a5d24402a5d241971610678402a5d24402a5ee941915982494c849c97ac204c892c204cb849c9280433cc204cb849cf494e314c20c402ac82cc120c402a5ee94c20c402b138c4a598246424e4be38c402a5ee920c12323952f74938c8132d38c4a5993952f74a0c204cb50a69912725e818246424e7a4a010cf060919092644a0c22b04182419d900e494e32239e928048e494021ae7a4a0132408054ba488054ba4886d3952e7ad060919086d3952e7ad060919086409908a3952f7493952f74938c402a5cf5a0c123238c402a5cf5a0c123238c81321069ca97ba49ca97ba49c6409909ca97acc120c4a44591c62520c9c6409909ca973d6609191428534e54bdd24e54bdd24e54bd66090625220c8e3204c84e3129064e3204c84e54b9eb3048c821429a0a10c8132832de974932de9749032de929d032de929d448402a5d24402a5d2443204c84402a5cf59910610678433952f4402a5ee945904182494a10c81321100a9749100a9749100a7190265bdd28b2043204c8452dee9458a0cb7a5d24cb7a5d2432de929d0cb7a5d28b083394028cb7a4a7512100a974910c81321100a9749100a973d664458419e10ce54bd100a97ba506450609252843204c84402a5d244029c640996f74a0c8402a5d2410c8132114b7ba5062832de97490cb7a5d24cb7a4a7432de974a0c20ce500a32de929d44a4d38c8c64d38c8c64d3952f64e7a4a764d38c402a5cf59824a4d3952f64d3940264e4bd6664d3940266d38c402a5cf5982464d38c402a5cf5982465210c8132d100a7190265bdd29b2100a7190265bdd29b2100a97acc894d8419e100a974914f4ba5362f4ba5362609193939e9280433cf724a01260919392f724a012b10c8132151973939e92804a19191973939e92804a1919196f494ec9c92804a0433952f5ce483048c8433952f5ce483048c8402a5eb9c906090678433952f4402a5d24549060918c9060918c9065bd2c9cf494e849c92804c9c97accc9060906c9c92804cd420152e54219ca97ba483048c94219ca97ba483048c94219ca954219ca95420152f7490609067942014e3204cb7ba5194219026542014e3232324196f942190265420152f599128b083a6219026423100a97ba483048c84a30483508054ba5164232de97499458419d9458409993925009430813224b2324196f724a010cf3232725eb083100ab23273d2500943204d40402a5d244029c640996f74a2c8402a5eb32251610678433952f4402a5d24528402a5ca8433952f74906091928433952f74906091928433952a8433952a8402a5ee920c120cf284029c640996f74a12843204ca84029c646424832df2843204ca8402a5eb3225061074c43204c84620152f74906091919460906a100a974a0c8c65bd2e932830833b283081332724a0128610264496424832dee4940219e6424e4bd610620156424e7a4a01286409a8880538c8132dee941908054ba488054bd6644a0c20cf08672a5e88054ba48a04182419d900e7acc122e7a4a01239250086b9e92804c9672a5ee9272a5ee927190265a72a5e83048312971647190265a71894b3272a5cf418246456a14d3952f7493952f7493952f418241894b83238c8132d38c8132d38c4a5993952e7a0c12320b50a682c402a5d24402a5d244369ca973d0b3048c84369ca973d0b3048c843204c8443204cb451ca97ba49ca97ba49c620152e7a16609191c620152e7a166091907190265a34c87a5d24c87a5d240c87a4a740c87a4a757230483129321e9749321e9749321ee49402534e3232321e929d0c87a4a756a30483129321e9749321e974930483508054bdd28b2321e929d0c87a4a756a100a9749100a9749100a71902643dd28b204029c646464e4bd068433952f4548c120c4a4c87a5d24c87b9250094d38c8c8c87a5d24c87a4a74321e929d5a8c120c4a4c87a5d24c120d420152f74a0c8c87a5d24c87a4a74321e929d5a8402a5d244029c640990f74a0c8402a5d24100a7191909392f41a10ce54bd152934e3231934e3231934e54bd939e929d934e3100a973d060929392f419934e5009934e54bd934e50099b4e3100a973d06091934e3100a973d0609194843204c844029c640990f74a6c84029c640990f74a6c8402a5e832e53610678402a5d2453d2e94d8bd2e94d8982464e4e7a4a010cf182464e4bdc92804bdc92804a0c120c4a4c89c9cf4940250c8c8c89c9cf4940250c8c8c87a4a764e4940256a10ce54bdd29a0c123210ce54bdd29a0c1232100a97ba534182419e100a974910ce54bd15259824632598246325990f4b273d253a49c97a0cc9c9280492598241b2724a0133508054b9508672a5ee92cc1232508672a5ee92cc1232508672a5508672a5508054bdd25982419e5080538c81321ee946508640995080538c8c8c96643e50864099508054bd065ca2c20e99824189498241a8402a5d28b21190f4ba4ca2c20ceca2c204cc9c92804ac620152f749660919094c204cb92c8c96643dc9280433cc8c9cf4940250c8134c20c402ac8c9c97b0100a9749100a71902643dd28b2100a97a0cb9458419e100a974910ce54bd14a100a972a10ce54bdd25982464a10ce54bdd25982464a10ce54aa10ce54aa100a97ba4b304833ca100a71902643dd284a10c8132a100a71919092cc87ca10c8132a100a97a0cb941841d33048312930483508054ba50646321e97499418419d941840999392500958c402a5ee92cc1232329840997259092cc87b92500867990939e92804a19026984188055909392f622014e3204c87ba506420152e9220152f41972830833c20152e92219ca97a281660906764039e830488e7a4a012e494021ae7a4a013250ce50094b4e37a5d24e37a5d24e37b9250094b3048c8e37b9250094b3048c838c4a5991a33940252d38de974938de974938dee49402520c123238dee49402520c123238c4a4190688054ba488054ba48086f494e808054b9eaa4219db29a21bd253b653598246421bd253b653598246421bd253a219db29a08054b9eaa6219db29a21bd253b653418246421bd253b653418246421bd253a08676ca688054b9eaa7269c6463269c6463269c6f4b2725e33b2725e32249a728049269ca01339392f1918b92f19188e494e322e78c8132e7a4a012e78c81332494e3231494e32314940219d1c929c6241ee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_27 :
    (verifyStream doneEmpty 25 18 0x1000000010000000420000008200000000800003001000000040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 0x4000000040000000100000033d08000050000000ef08000052800000520000001d800000528000000b0000000000000000000000000000005000000000000000000000000000 bsB_27).isSome = true := by
  decide +kernel

private def bsB_28 : ℕ := 0xa3048c8a9a7188054be3048c8a9a7188054ba3048c8a9a7188054ba304831290cb7a4a74c12322a69c620152f8cb7a4a750609190534e3100a97c609190534e3100a974609190534e3100a97418241894996f494e98246414d38c402a5f196f494ea014c204cb7a832de972832de972850864628304833a83048312c20c402ac20c402b1610265bd4196f4b94196f4b9428432314182419d418241896106201561062015828402a5ea8402a5ca8402a5c8196f494ea843204ca1840996f62a100a7190265bd2ea2a100a7190265bd2e9915086762a190265841880562a1902660a100a97aa100a972a100a9722862014ea843204cb083100aa843204cc5840996f60a100a7190265bd2ea0a100a7190265bd2e9905086760a190265841880560a1902662a100a97aa100a972a100a9722862014ea843204cb083100aa843204cc0e50086a445840996f8e312911610265bd2e8e312911610265bd2e8e3204c84e35222c4e312906469ca010d488308132df1c625220c204cb7a5d1c625220c204cb7a5d1c6a44189c6409909c62520c8d508054bd508054b9508054b9050c4029d50864099400a10ce54bd10ce54b910ce54b900433952f414fa1c6253e89c64099747a8402a5d1c620152e9d16609191c620152e9d16609191c6253e89ca010c8132e93725f072a5ea12d38c8132e8f508054ba38c4a7d138c402a5d2a2cc123238c402a5d2a2cc123238c4a7d139402190265d24e4be0e54bd425a1438c4a7d138c813228f508054ba38c402a5d3a20c123238c402a5d3a20c12320e500864099149b92f8e3129f44e54bd425a719026451ea100a97471894fa27188054ba5441824647188054ba5441824641ca010c8132292725f1c6253e89ca97a84b4280f5086462f5086462f508053af494e3223d2538c4bd4219ca8f494021af508053b4508640997a8c12322a69c620152f8c12322a69c620152e8c12322a69c620152e8c120c4a4321e929d3048c8a9a7188054be321e929d598246414d38c402a5f18246414d38c402a5d18246414d38c402a5d060906252643d253a609190534e3100a97c643d253ab053081321eacc87a5cacc87a5cb22a10ceb083100aad516106c1420152f5420152e5420152e4c120c4a45458419d508640995b081321ea8402a5ca8402a5ca8402a5e832e2c20cf3083100aa843204cb22b5086c1420152f5420152e5420152e4304831295418419d50864099582cc120cea9840990f62a100a71902643d2ea2a100a71902643d2e9915086762a190265841880562a1902660c204c87aa100a972a100a9722862014ea843204cb083100aa843204cc5840990f60a100a71902643d2ea0a100a71902643d2e9905086760a190265841880560a1902662c204c87aa100a972a100a9722862014ea843204cb083100aa843204cc0e50086a5c5840990f8e3129716102643d2e8e3129716102643d2e8e3204cb4e352e2c4e312966469ca010d4b83081321f1c6252e0c204c87a5d1c6252e0c204c87a5d1c6a5c189c6409969c6252cc8d508054bd508054b9508054b9050c4029d50864099580a10ce54bd10ce54b910ce54b90010ce54bd1483048312f5196a10de982464542014e37a5d182464542014e37a5d18241894865a8433a6090625265aa2c22832d421bd3048c8284029c6f4ba3048c8284029c6f4ba0c120c4a4cb508674c120c4a4cb54184500a321421bd3048c8a84029c6f4ba3048c8a84029c6f4ba304831290c8508674c120c4a4c854584566428437a6091905080538de9746091905080538de97418241894990a10ce98241894990a8308ac15419ca97d169ca012864099747a5d1ca012864099747a5d1c6a100a97d16609191c6a100a97d1660919071be8b3234672a5f45a72804a19026451e97472804a19026451e97471a8402a5f4418246471a8402a5f4418246471be88320d78ce54b978ce54b9078c4029d7a4a71911e35080547a4a0129a080538de88672a5c88672a5c8086f494e80a10c8132110c8132110ce54b9100a71bd2e9a0c1232100a71bd2e9a0c123210de929d100a71bd14810c8132110ce54b910c81321100a71bd2e920c1232100a71bd2e920c123210de929d100a71bd1484196f4b94196f4b942cc123142cc1231106090675065bc645060906250b78ce550b7a4a76821bd689a219ca9722014e37a5d341824642014e37a5d3418246421bd253a2190264229065bd2e50b3048c50b3048c506090675c929c645060906250b78ce550b7a4a76621bd6892219ca9722014e37a5d241824642014e37a5d2418246421bd253a2190264229065bd2e50b3048c50b3048c506090675c929c645060906250b78ce550b7a4a764084196f4b94196f4b94284323142843231428402a54182419d4196f19141824189428433954284029da28402a5ca8402a5ca843204ca00cb78c8c4cb78c8c4cb7a4a740cb7a4a750609062526091915080538de9746091915080538de97460906252643c6462643d253a190f494ead4609062526091905080538de9746091905080538de974643c646260906252643d253a190f494ead4b321e972b321e972b5086462b5086462b508054ab304833ab321e322b3048312b508672ab508053b4508054b9508054b9321e3231321e3231321e929d50864099588640990880538de9749660919080538de974966091929420152e5420152e560643c6462643c6462643d253a190f494eacc12322878d420152e8c12322878d420152e8c878c8c4c87a4a74c88b0834c87a4a75660919043c6a100a97460919043c6a100a974643c6462643d253a6441841a643d253ab68ce54b968ce54b969c6a100a97a0c123269c6a100a97a0c123268c402a569c6a100a97a16609269c6409969c6201569c64099a34e500943204cb43d2e8e500943204cb43d2e8e3508054bd0b3048c8e3508054bd0b3048c8e54bd0646bc672a5cbc672a5c83c62014e8f4940252810ce54b910ce54b9010de929d04029c6f4503d2538c8c52538c8c52500867401ee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunkB_28 :
    (verifyStream doneEmpty 25 19 0x400000001000000010000000020000040200000000800003001000000040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 0x400000004000000050000003bd08000050000000ef08000052800000520000001d800000528000000b0000000000000000000000000000005000000000000000000000000000 bsB_28).isSome = true := by
  decide +kernel

private def doneB (n adj forb : ℕ) : Bool :=
  (n == 14 && adj == 0x8000000210000000400000020400001420000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x28000000000000009800000028000000b0000000000000000000000000000000000000000000000000000000000) || (
  (n == 15 && adj == 0x2000000008000000018000000400000020400004420000000400000202800000902000002810000100a00001094000004090000005000000024 && forb == 0x100000001000000066000000028000001000000019800000028000000b0000000000000000000000000000000000000000000000000000000000) || (
  (n == 15 && adj == 0x2000000008000000110000000400000020400004420000010400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x100000001000000066080000028000001000000019800000028000000b0000000000000000000000000000001000000000000000000000000000) || (
  (n == 15 && adj == 0x2000000008000000810000010400000020400004420000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x100000001000000067080000028000001000000019800000128000000b0000000000000000000000000000001000000000000000000000000000) || (
  (n == 17 && adj == 0x100000001000000003000000008000018010000000400000020400004420000040400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x4000000040000001b0080000500000006f080000128000001000000019800000128000000b0000000000000000000000000000005000000000000000000000000000) || (
  (n == 17 && adj == 0x100000001000000006000000008000018010000000400000420400004420000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x4000000040000001b1080000500000006f080000128000001000000019800000528000000b0000000000000000000000000000005000000000000000000000000000) || (
  (n == 17 && adj == 0x10000000100000000a000000008000018010000040400000020400004420000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x4000000040000001b5080000500000006f080000128000005000000019800000528000000b0000000000000000000000000000005000000000000000000000000000) || (
  (n == 18 && adj == 0x40000000100000001000000202000000008000018010000000400000020400004420000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x4000000040000001bd080000500000006f080000528000005000000019800000528000000b0000000000000000000000000000005000000000000000000000000000) || (
  (n == 15 && adj == 0x2000000008000000218000000400000000400005020000000400000202800000902000002810000100a00001094000004090000005000000024 && forb == 0x10000000100000006400000002800000120000000d800000028000000b0000000000000000000000000000000000000000000000000000000000) || (
  (n == 15 && adj == 0x2000000008000000310000000400000000400005020000010400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x10000000100000006408000002800000120000000d800000028000000b0000000000000000000000000000001000000000000000000000000000) || (
  (n == 15 && adj == 0x2000000008000000a10000010400000000400005020000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x10000000100000006508000002800000120000000d800000128000000b0000000000000000000000000000001000000000000000000000000000) || (
  (n == 16 && adj == 0x1000000002000000008000008210000000400000000400005020000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x10000000100000006d08000012800000120000000d800000128000000b0000000000000000000000000000001000000000000000000000000000) || (
  (n == 16 && adj == 0x20000000200000000800000001800000040000000040000c020000000400000202800000902000002810000100a00001094000004090000005000000024 && forb == 0x100000001000000010000000e600000002800000120000001d800000028000000b0000000000000000000000000000000000000000000000000000000000) || (
  (n == 17 && adj == 0x10000000020000000200000000880001011000000040000000040000c020000010400000202800000902000002810000100a00002094000004090000005000000024 && forb == 0x3000000030000000d8000000e608000022800000120000001d800000028000000b0000000000000000000000000000001000000000000000000000000000) || (
  (n == 17 && adj == 0x10000000020000000200000001800001011000000040000000040000c020000030400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x3000000030000000d8080000e608000022800000120000001d800000028000000b0000000000000000000000000000003000000000000000000000000000) || (
  (n == 17 && adj == 0x10000000020000000200000004800001011000000040000020040000c020000010400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x3000000030000000d9080000e608000022800000120000001d800000228000000b0000000000000000000000000000003000000000000000000000000000) || (
  (n == 17 && adj == 0x30000000020000000200000100800001011000000040000000040000c020000010400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x3000000030000000dd080000e608000022800000320000001d800000228000000b0000000000000000000000000000003000000000000000000000000000) || (
  (n == 18 && adj == 0x2000000010000000020000000200000200800001011000000040000000040000c020000010400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x200000003000000030000001dd080000e608000022800000320000001d800000228000000b0000000000000000000000000000003000000000000000000000000000) || (
  (n == 17 && adj == 0x10000000020000000200000000880001081000001040000000040000c020000000400000202800000902000002810000100a00002094000004090000005000000024 && forb == 0x3000000030000000d1000000e708000002800000120000001d800000328000000b0000000000000000000000000000001000000000000000000000000000) || (
  (n == 17 && adj == 0x10000000020000000200000004800001081000001040000020040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x3000000030000000d1080000e708000002800000120000001d800000328000000b0000000000000000000000000000003000000000000000000000000000) || (
  (n == 17 && adj == 0x10000000020000000200000008800001081000003040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x3000000030000000d5080000e708000002800000320000001d800000328000000b0000000000000000000000000000003000000000000000000000000000) || (
  (n == 17 && adj == 0x30000000020000000200000100800001081000001040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x3000000030000000dd080000e708000022800000320000001d800000328000000b0000000000000000000000000000003000000000000000000000000000) || (
  (n == 18 && adj == 0x2000000010000000020000000200000200800001081000001040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x200000003000000030000001dd080000e708000022800000320000001d800000328000000b0000000000000000000000000000003000000000000000000000000000) || (
  (n == 18 && adj == 0x1000000010000000020000000208000000800003001000000040000000040000c020000000400000202800000902000002810000100a00004094000004090000005000000024 && forb == 0x4000000040000000100000033000000050000000ef08000012800000120000001d800000128000000b0000000000000000000000000000001000000000000000000000000000) || (
  (n == 18 && adj == 0x1000000010000000020000000300000000800003001000000040000000040000c020000040400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x4000000040000000100000033008000050000000ef08000012800000120000001d800000128000000b0000000000000000000000000000005000000000000000000000000000) || (
  (n == 18 && adj == 0x1000000010000000020000000600000000800003001000000040000040040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x4000000040000000100000033108000050000000ef08000012800000120000001d800000528000000b0000000000000000000000000000005000000000000000000000000000) || (
  (n == 18 && adj == 0x1000000010000000020000000a00000000800003001000004040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x4000000040000000100000033508000050000000ef08000012800000520000001d800000528000000b0000000000000000000000000000005000000000000000000000000000) || (
  (n == 18 && adj == 0x1000000010000000420000008200000000800003001000000040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x4000000040000000100000033d08000050000000ef08000052800000520000001d800000528000000b0000000000000000000000000000005000000000000000000000000000) || (
  (n == 19 && adj == 0x400000001000000010000000020000040200000000800003001000000040000000040000c020000000400000202800000902000002810000100a00000094000004090000005000000024 && forb == 0x400000004000000050000003bd08000050000000ef08000052800000520000001d800000528000000b0000000000000000000000000000005000000000000000000000000000)))))))))))))))))))))))))))))

private theorem doneB_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) {n adj forb : ℕ} (hd : doneB n adj forb = true) :
    ¬ ValidState G a b n adj forb := by
  unfold doneB at hd
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_0
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_1
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_2
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_3
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_4
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_5
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_6
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_7
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_8
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_9
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_10
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_11
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_12
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_13
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_14
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_15
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_16
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_17
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_18
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_19
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_20
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_21
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_22
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_23
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_24
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_25
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_26
  rcases Bool.or_eq_true _ _ |>.mp hd with h | hd
  · rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using h) with ⟨⟨rfl, rfl⟩, rfl⟩
    exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_27
  rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hd) with ⟨⟨rfl, rfl⟩, rfl⟩
  exact verifyStream_sound ctx (fun _ _ _ h => by cases h) chunkB_28

private def topBsB : ℕ := 0x24a71918a4a7191889280433a00e607188054a7188054a071918b323581c6201529c6201529c64620c80d610620152906201529062014e8419ca0120c490620152a4a010ce8419ca0120c4a5421918a5421918a4a010ce809508053ae6106201529062014e8419ca0120c1214e3204c8538c81329

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem topB_ok :
    (verifyStream doneB 25 14 adjB forbB topBsB).isSome = true := by
  decide +kernel

private theorem caseB_refuted {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ctx : Ctx G a b) : ¬ ValidState G a b 14 adjB forbB :=
  verifyStream_sound ctx (fun _ _ _ hd => doneB_sound ctx hd) topB_ok

/- ### Root reduction (symmetry 8 <-> 11 on vertex 7's third neighbor) -/

private def swap811 (i : ℕ) : ℕ :=
  if i = 8 then 11 else if i = 11 then 8 else i

private theorem main_proof {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V)
    (hcard : Fintype.card V ≤ 21)
    (hdeg2 : ∀ v, 2 ≤ G.degree v)
    (hdeg3 : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (hdega : G.degree a ≤ 2) (hdegb : G.degree b ≤ 2)
    (hdegnb : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (hno44 : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (habsent : ¬ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a, b] ∧
      ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(9,7),(10,2),(11,6),(12,4)] : List (ℕ × ℕ)),
        G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)))
    (hfound : ∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a, b] ∧
      ∀ e ∈ initEdges, G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  by_contra hno
  let ctx : Ctx G a b := {
    card_le := hcard
    deg_min := hdeg2
    deg_ord := hdeg3
    deg_a := hdega
    deg_b := hdegb
    deg_nb := hdegnb
    no_44 := hno44
    no_dyadic := hno
  }
  obtain ⟨xs, hlen, hnodup, htake, hedges⟩ := hfound
  let f : ℕ → V := fun i => (xs[i]?).getD a
  have hf0 : f 0 = a := by
    cases xs with
    | nil => simp at hlen
    | cons x0 rest =>
      cases rest with
      | nil => simp at hlen
      | cons x1 tail =>
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        simp [f, htake.1]
  have hf1 : f 1 = b := by
    cases xs with
    | nil => simp at hlen
    | cons x0 rest =>
      cases rest with
      | nil => simp at hlen
      | cons x1 tail =>
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at htake
        simp [f, htake.2.1]
  have hfinj : ∀ i < 13, ∀ j < 13, f i = f j → i = j := by
    intro i hi j hj hij
    have hi' : i < xs.length := by omega
    have hj' : j < xs.length := by omega
    simp only [f, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.getD_some] at hij
    exact (hnodup.getElem_inj_iff (i := i) (j := j) (hi := hi') (hj := hj')).mp hij
  have hinit_iff : ∀ i : Fin 13, ∀ j : Fin 13,
      hasEdge initAdj i.1 j.1 = true → (i.1, j.1) ∈ initEdges ∨ (j.1, i.1) ∈ initEdges := by
    decide
  have hf_adj : ∀ i < 13, ∀ j < 13, hasEdge initAdj i j = true → G.Adj (f i) (f j) := by
    intro i hi j hj he
    rcases hinit_iff ⟨i, hi⟩ ⟨j, hj⟩ he with hm | hm
    · exact hedges (i, j) hm
    · exact (hedges (j, i) hm).symm
  have hno79 : ¬ G.Adj (f 7) (f 9) := by
    intro h79
    apply habsent
    refine ⟨xs, hlen, hnodup, htake, ?_⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hedges (2, 0) (by decide)
    · exact hedges (3, 2) (by decide)
    · exact hedges (4, 1) (by decide)
    · exact hedges (4, 3) (by decide)
    · exact hedges (5, 0) (by decide)
    · exact hedges (6, 1) (by decide)
    · exact hedges (7, 5) (by decide)
    · exact hedges (8, 6) (by decide)
    · exact hedges (9, 5) (by decide)
    · exact h79.symm
    · exact hedges (10, 2) (by decide)
    · exact hedges (11, 6) (by decide)
    · exact hedges (12, 4) (by decide)
  have hforb_iff : ∀ i : Fin 13, ∀ j : Fin 13,
      hasEdge initForb i.1 j.1 = true → (i.1 = 7 ∧ j.1 = 9) ∨ (i.1 = 9 ∧ j.1 = 7) := by
    decide
  have hf_forb : ∀ i < 13, ∀ j < 13, hasEdge initForb i j = true → ¬ G.Adj (f i) (f j) := by
    intro i hi j hj he
    rcases hforb_iff ⟨i, hi⟩ ⟨j, hj⟩ he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hno79
    · exact fun h => hno79 h.symm
  have hf_emb : Emb G a b 13 initAdj initForb f := ⟨hf0, hf1, hfinj, hf_adj, hf_forb⟩
  have hinit_symm : ∀ i : Fin 21, ∀ j : Fin 21, hasEdge initAdj i.1 j.1 = hasEdge initAdj j.1 i.1 := by
    decide
  have hinit_irrefl : ∀ i : Fin 21, hasEdge initAdj i.1 i.1 = false := by decide
  have hinit_lt : ∀ i : Fin 21, ∀ j : Fin 21, hasEdge initAdj i.1 j.1 = true → i.1 < 13 ∧ j.1 < 13 := by
    decide
  have hforb_lt : ∀ i : Fin 21, ∀ j : Fin 21, hasEdge initForb i.1 j.1 = true → i.1 < 13 ∧ j.1 < 13 := by
    decide
  have hs0 : ValidState G a b 13 initAdj initForb := {
    hn_lo := le_rfl
    hn_hi := by decide
    adj_symm := fun i hi j hj => hinit_symm ⟨i, hi⟩ ⟨j, hj⟩
    adj_irrefl := fun i hi => hinit_irrefl ⟨i, hi⟩
    adj_lt := fun i hi j hj he => hinit_lt ⟨i, hi⟩ ⟨j, hj⟩ he
    forb_lt := fun i hi j hj he => hforb_lt ⟨i, hi⟩ ⟨j, hj⟩ he
    init_sub := fun _ _ _ _ h => h
    exists_emb := ⟨f, hf_emb⟩
  }
  by_cases h78 : G.Adj (f 7) (f 8)
  · have ⟨hsA, _⟩ := state_addEdge_adj hs0 hf_emb (by decide : 7 < 13) (by decide : 8 < 13) h78
    have h_a : addEdge initAdj 7 8 = adjA := by decide
    have h_f : initForb = forbA := by decide
    rw [h_a, h_f] at hsA
    exact caseA_refuted ctx hsA
  · by_cases h711 : G.Adj (f 7) (f 11)
    · let f' : ℕ → V := fun i => f (swap811 i)
      have hsw_lt : ∀ i : Fin 13, swap811 i.1 < 13 := by decide
      have hsw_inj : ∀ i : Fin 13, ∀ j : Fin 13, swap811 i.1 = swap811 j.1 → i.1 = j.1 := by decide
      have hsw_adj : ∀ i : Fin 13, ∀ j : Fin 13,
          hasEdge initAdj i.1 j.1 = hasEdge initAdj (swap811 i.1) (swap811 j.1) := by decide
      have hsw_forb : ∀ i : Fin 13, ∀ j : Fin 13,
          hasEdge initForb i.1 j.1 = hasEdge initForb (swap811 i.1) (swap811 j.1) := by decide
      have hf'_emb : Emb G a b 13 initAdj initForb f' := {
        f0 := by simpa [f', swap811] using hf0
        f1 := by simpa [f', swap811] using hf1
        inj := fun i hi j hj hij =>
          hsw_inj ⟨i, hi⟩ ⟨j, hj⟩ (hfinj _ (hsw_lt ⟨i, hi⟩) _ (hsw_lt ⟨j, hj⟩) hij)
        adj_ok := fun i hi j hj he => by
          rw [hsw_adj ⟨i, hi⟩ ⟨j, hj⟩] at he
          exact hf_adj _ (hsw_lt ⟨i, hi⟩) _ (hsw_lt ⟨j, hj⟩) he
        forb_ok := fun i hi j hj he => by
          rw [hsw_forb ⟨i, hi⟩ ⟨j, hj⟩] at he
          exact hf_forb _ (hsw_lt ⟨i, hi⟩) _ (hsw_lt ⟨j, hj⟩) he
      }
      have hf'78 : G.Adj (f' 7) (f' 8) := by simpa [f', swap811] using h711
      have ⟨hsA, _⟩ := state_addEdge_adj hs0 hf'_emb (by decide : 7 < 13) (by decide : 8 < 13) hf'78
      have h_a : addEdge initAdj 7 8 = adjA := by decide
      have h_f : initForb = forbA := by decide
      rw [h_a, h_f] at hsA
      exact caseA_refuted ctx hsA
    · have ⟨hs1, hf1'⟩ := state_addEdge_forb hs0 hf_emb (by decide : 7 < 13) (by decide : 8 < 13) h78
      have ⟨hs2, hf2'⟩ := state_addEdge_forb hs1 hf1' (by decide : 7 < 13) (by decide : 11 < 13) h711
      have h7_auto : ∀ j : Fin 13, hasEdge initAdj 7 j.1 = false →
          autoBlocked initAdj (addEdge (addEdge initForb 7 8) 7 11) 13 7 j.1 = true := by
        decide
      have hdeg7 : 3 ≤ G.degree (f 7) :=
        deg_ge_three_of_not_sat ctx hs2 hf2' (by decide : 7 < 13) (by decide)
      let N := G.neighborFinset (f 7)
      let Img := (Finset.range 13).image f
      let AdjSet := (Finset.range 13).filter (fun j => hasEdge initAdj 7 j)
      have hsub : N ∩ Img ⊆ AdjSet.image f := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxN, hxImg⟩
        rcases Finset.mem_image.mp hxImg with ⟨w, hwn, rfl⟩
        have hw13 : w < 13 := Finset.mem_range.mp hwn
        have hadj : G.Adj (f 7) (f w) := (SimpleGraph.mem_neighborFinset G (f 7) (f w)).mp hxN
        by_cases he : hasEdge initAdj 7 w = true
        · exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwn, he⟩, rfl⟩
        · exfalso
          have hfalse : hasEdge initAdj 7 w = false := Bool.eq_false_iff.mpr he
          exact autoBlocked_sound ctx hs2 hf2' (by decide : 7 < 13) hw13 hfalse
            (h7_auto ⟨w, hw13⟩ hfalse) hadj
      have hin : (N ∩ Img).card ≤ 2 := by
        calc (N ∩ Img).card
            ≤ (AdjSet.image f).card := Finset.card_le_card hsub
          _ ≤ AdjSet.card := Finset.card_image_le
          _ = rowDeg initAdj 7 := (rowDeg_eq_range_n hs2 7 (by decide)).symm
          _ = 2 := by decide
      have hne_sdiff : (N \ Img).Nonempty := by
        have hsplit := Finset.card_sdiff_add_card_inter N Img
        have : G.degree (f 7) = N.card := rfl
        exact Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne_sdiff
      rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxNotImg⟩
      have hx_adj : G.Adj (f 7) x := (SimpleGraph.mem_neighborFinset G (f 7) x).mp hxN
      have hx_fresh : ∀ i < 13, f i ≠ x := fun i hi heq =>
        hxNotImg (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq⟩)
      have hsB := state_addFresh hs2 hf2' (by decide : 7 < 13) (by decide : 13 < 21) hx_fresh hx_adj
      have h_a : addEdge initAdj 7 13 = adjB := by decide
      have h_f : addEdge (addEdge initForb 7 8) 7 11 = forbB := by decide
      rw [h_a, h_f] at hsB
      exact caseB_refuted ctx hsB

end Erdos64R3H3H2H1

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  classical
  intro V _ G _ a b _ _ hcard hdeg2 hdeg3 hdega hdegb hdegnb hno44 habsent hfound
  exact Erdos64R3H3H2H1.main_proof G a b hcard hdeg2 hdeg3 hdega hdegb hdegnb hno44 habsent hfound
