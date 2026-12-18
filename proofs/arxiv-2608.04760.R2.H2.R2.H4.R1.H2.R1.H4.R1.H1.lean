import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H4_R1
import Mathlib



-- Local copy of the restricted sumset in the A ×ˢ A form these proofs were written for. It is definitionally equal to
-- OMA.S_arxiv_2608_04760.restrictedSumset (A ×ˢ A unfolds to A.product A); OMA.solution below meets the
-- hypothesis of this problem through that definitional equality.
namespace OMA.S_arxiv_2402_01471
def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)
end OMA.S_arxiv_2402_01471

namespace FreimanLevFastRup

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Step := Clause × List Nat

def scl (xs : List Int) : Clause :=
  xs.map fun z => (z.natAbs, decide (0 < z))

def Lit.flip (l : Lit) : Lit := (l.1, !l.2)

def Lit.key (l : Lit) : Nat := 2*l.1 + (if l.2 then 1 else 0)

theorem key_inj : Function.Injective Lit.key := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [Lit.key] at h ⊢ <;> omega

def TrueLit (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2

def SatClause (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, TrueLit v l

def Dead (v : Nat → Bool) (b : Nat) : Prop :=
  ∀ l, b.testBit l.key = true → ¬ TrueLit v l

def block (b : Nat) (l : Lit) : Nat := b ||| (1 <<< l.key)

theorem block_sound {v : Nat → Bool} {b : Nat} {l : Lit}
    (hb : Dead v b) (hl : ¬ TrueLit v l) : Dead v (block b l) := by
  intro m hm ht
  rw [block, Nat.testBit_lor, Bool.or_eq_true] at hm
  rcases hm with hm | hm
  · exact hb m hm ht
  · have he : m.key = l.key := by
      rw [Nat.testBit_shiftLeft] at hm
      have hge : decide (l.key ≤ m.key) = true := by grind
      have hh : Nat.testBit 1 (m.key-l.key) = true := by grind
      have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh
      simp only [decide_eq_true_eq] at hge
      omega
    exact hl (key_inj he ▸ ht)

def rupGo (blocked : Nat) : List Clause → Bool
  | [] => false
  | c :: rest =>
    match c.filter (fun l => !blocked.testBit l.key) with
    | [] => true
    | [l] => rupGo (block blocked l.flip) rest
    | _ => false

theorem dead_flip {v : Nat → Bool} {l : Lit} (h : TrueLit v l) : ¬ TrueLit v l.flip := by
  rcases l with ⟨i,b⟩
  cases b <;> simp_all [TrueLit, Lit.flip]

theorem rupGo_sound (v : Nat → Bool) (db : List Clause) (blocked : Nat)
    (hb : Dead v blocked) (hd : ∀ c ∈ db, SatClause v c) (h : rupGo blocked db = true) :
    False := by
  induction db generalizing blocked with
  | nil => simp [rupGo] at h
  | cons c db ih =>
    obtain ⟨l,hl,ht⟩ := hd c (by simp)
    have hmem : l ∈ c.filter (fun x => !blocked.testBit x.key) :=
      List.mem_filter.mpr ⟨hl, by
        have hn : blocked.testBit l.key ≠ true := fun k => hb l k ht
        simp [Bool.eq_false_iff.mpr hn]⟩
    cases he : c.filter (fun x => !blocked.testBit x.key) with
    | nil => rw [he] at hmem; simp at hmem
    | cons x xs =>
      cases xs with
      | nil =>
        have hlx : l = x := by rw [he] at hmem; simpa using hmem
        have ht' : TrueLit v x := hlx ▸ ht
        exact ih (block blocked x.flip) (block_sound hb (dead_flip ht'))
          (fun y hy => hd y (List.mem_cons_of_mem _ hy)) (by simpa only [rupGo, he] using h)
      | cons y ys => simp only [rupGo, he, Bool.false_eq_true] at h

def blockedOf (c : Clause) : Nat := c.foldl block 0

theorem foldl_block_sound (v : Nat → Bool) (c : Clause) (b : Nat) (hb : Dead v b)
    (hc : ∀ l ∈ c, ¬ TrueLit v l) : Dead v (c.foldl block b) := by
  induction c generalizing b with
  | nil => exact hb
  | cons l c ih =>
    exact ih _ (block_sound hb (hc l (by simp))) (fun x hx => hc x (by simp [hx]))

def fallback : Clause := [(0,true),(0,false)]

theorem fallback_sat (v : Nat → Bool) : SatClause v fallback := by
  cases h : v 0 with
  | false => exact ⟨(0,false),by decide,h⟩
  | true => exact ⟨(0,true),by decide,h⟩

inductive Trie where
  | empty
  | node (c : Clause) (left right : Trie)

def Trie.get : Trie → Nat → Clause
  | .empty, _ => fallback
  | .node c left right, i =>
    if i = 0 then c
    else if i % 2 = 1 then left.get (i/2) else right.get ((i-1)/2)

def Trie.put : Nat → Trie → Nat → Clause → Trie
  | 0, db, _, _ => db
  | fuel+1, db, i, c =>
    let (old,l,r) := match db with
      | .empty => (fallback,.empty,.empty)
      | .node old l r => (old,l,r)
    if i = 0 then .node c l r
    else if i % 2 = 1 then .node old (l.put fuel (i/2) c) r
    else .node old l (r.put fuel ((i-1)/2) c)

def Trie.Sound (v : Nat → Bool) : Trie → Prop
  | .empty => True
  | .node c l r => SatClause v c ∧ l.Sound v ∧ r.Sound v

theorem Trie.get_sound (v : Nat → Bool) (db : Trie) (h : db.Sound v) (i : Nat) :
    SatClause v (db.get i) := by
  induction db generalizing i with
  | empty => exact fallback_sat v
  | node c l r ihl ihr =>
    obtain ⟨hc,hl,hr⟩ := h
    simp only [Trie.get]
    split_ifs
    · exact hc
    · exact ihl hl _
    · exact ihr hr _

theorem Trie.put_sound (v : Nat → Bool) (fuel : Nat) (db : Trie)
    (h : db.Sound v) (i : Nat) (c : Clause) (hc : SatClause v c) :
    (db.put fuel i c).Sound v := by
  induction fuel generalizing db i with
  | zero => exact h
  | succ fuel ih =>
    cases db <;> simp only [Trie.put] <;> split_ifs
    · exact ⟨hc,trivial,trivial⟩
    · exact ⟨fallback_sat v,ih Trie.empty trivial _,trivial⟩
    · exact ⟨fallback_sat v,trivial,ih Trie.empty trivial _⟩
    · exact ⟨hc,h.2.1,h.2.2⟩
    · exact ⟨h.1,ih _ h.2.1 _,h.2.2⟩
    · exact ⟨h.1,h.2.1,ih _ h.2.2 _⟩

def initial (db : Trie) (i : Nat) : List Clause → Trie
  | [] => db
  | c::cs => initial (db.put 20 i c) (i+1) cs

theorem initial_sound (v : Nat → Bool) (db : Trie) (i : Nat) (cs : List Clause)
    (hd : db.Sound v) (hc : ∀ c ∈ cs, SatClause v c) :
    (initial db i cs).Sound v := by
  induction cs generalizing db i with
  | nil => exact hd
  | cons c cs ih =>
    exact ih _ _ (Trie.put_sound v _ db hd i c (hc c (by simp)))
      (fun d hd => hc d (by simp [hd]))

def replay (db : Trie) (i : Nat) : List Step → Bool
  | [] => false
  | (c,hints) :: rest =>
    if rupGo (blockedOf c) (hints.map db.get) then
      if c.isEmpty then true else replay (db.put 20 i c) (i+1) rest
    else false

theorem replay_sound (v : Nat → Bool) (db : Trie) (i : Nat) (steps : List Step)
    (hd : db.Sound v) (h : replay db i steps = true) : False := by
  classical
  induction steps generalizing db i with
  | nil => simp [replay] at h
  | cons next rest ih =>
    obtain ⟨c,hints⟩ := next
    simp only [replay] at h
    split at h
    next hr =>
      have hc : SatClause v c := by
        by_contra hn
        apply rupGo_sound v (hints.map db.get) (blockedOf c)
        · apply foldl_block_sound
          · intro l hl; simp at hl
          · intro l hl ht; exact hn ⟨l,hl,ht⟩
        · intro e he
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
          exact db.get_sound v hd j
        · exact hr
      cases c with
      | nil => simp [SatClause] at hc
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, if_false] at h
        exact ih _ _ (db.put_sound v _ hd _ _ hc) h
    next => contradiction

end FreimanLevFastRup

namespace FreimanLevLinear

open scoped BigOperators

abbrev Row (n : ℕ) := Fin n → ℤ

def dot {n : ℕ} (r x : Row n) : ℤ := ∑ i, r i * x i

def linComb {n : ℕ} (rows : ℕ → Row n) : List (ℕ × ℤ) → Row n
  | [] => fun _ => 0
  | (i,c) :: rest => fun j => c * rows i j + linComb rows rest j

theorem linComb_zero {n : ℕ} (rows : ℕ → Row n) (terms : List (ℕ × ℤ)) (x : Row n)
    (ht : ∀ t ∈ terms, dot (rows t.1) x = 0) : dot (linComb rows terms) x = 0 := by
  induction terms with
  | nil => simp [dot, linComb]
  | cons t terms ih =>
    obtain ⟨i,c⟩ := t
    have hhead : dot (rows i) x = 0 := ht (i,c) (by simp)
    have htail : dot (linComb rows terms) x = 0 := ih (fun t h => ht t (by simp [h]))
    simp only [dot,linComb,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at *
    simp [hhead,htail]

structure Conflict where
  target : ℕ
  scale : ℤ
  terms : List (ℕ × ℤ)

def valid {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict) : Prop :=
  (∀ t ∈ w.terms, (t.1,true) ∈ core) ∧
  if w.target = 0 then
    (∀ j : Fin n, 0 ≤ linComb rows w.terms j) ∧ ∃ j : Fin n, 0 < linComb rows w.terms j
  else
    (w.target,false) ∈ core ∧ w.scale ≠ 0 ∧
      ∀ j : Fin n, linComb rows w.terms j = w.scale * rows w.target j

instance {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict) :
    Decidable (valid rows core w) := by unfold valid; infer_instance

theorem valid_conflict {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict)
    (x : Row n) (hx : ∀ j, 0 < x j) (h : valid rows core w)
    (hc : ∀ l ∈ core, decide (dot (rows l.1) x = 0) = l.2) : False := by
  obtain ⟨hterms,hcert⟩ := h
  have hz := linComb_zero rows w.terms x (fun t ht => by
    simpa using hc (t.1,true) (hterms t ht))
  split at hcert
  · obtain ⟨hn,j,hj⟩ := hcert
    have hp : 0 < dot (linComb rows w.terms) x := by
      unfold dot
      apply Finset.sum_pos'
      · intro i _
        exact mul_nonneg (hn i) (hx i).le
      · exact ⟨j, Finset.mem_univ _, mul_pos hj (hx j)⟩
    omega
  · obtain ⟨hmem,hs,he⟩ := hcert
    have hrow : linComb rows w.terms = fun j => w.scale * rows w.target j := funext he
    rw [hrow] at hz
    simp only [dot,mul_assoc,← Finset.mul_sum] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_left hs
    have hn : dot (rows w.target) x ≠ 0 := by simpa using hc (w.target,false) hmem
    exact hn hzero

end FreimanLevLinear

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear

def certifyRow {n : ℕ} (rows : ℕ → Row n) (limit : ℕ)
    (row : Clause × Conflict) : Prop :=
  valid rows row.1 row.2 ∧ ∀ l ∈ row.1, l.1 ≤ limit

instance {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict) :
    Decidable (certifyRow rows limit row) := by unfold certifyRow; infer_instance

def assignment {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (external : ℕ → Bool) (i : ℕ) : Bool :=
  if i ≤ limit then decide (dot (rows i) x = 0) else external i

theorem certifiedClause {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (row : Clause × Conflict)
    (hrow : certifyRow rows limit row) :
    SatClause (assignment rows limit x external) (row.1.map Lit.flip) := by
  classical
  by_contra hn
  refine valid_conflict rows row.1 row.2 x hx hrow.1 ?_
  intro l hl
  have nh : ¬ TrueLit (assignment rows limit x external) (Lit.flip l) := fun h =>
    hn ⟨Lit.flip l,List.mem_map.mpr ⟨l,hl,rfl⟩,h⟩
  have he : assignment rows limit x external l.1 = l.2 := by
    rcases l with ⟨i,b⟩
    cases b <;> simpa [TrueLit,Lit.flip] using nh
  simpa [assignment, hrow.2 l hl] using he

def clauses (base : List Clause) (data : List (Clause × Conflict)) : List Clause :=
  base ++ data.map fun row => row.1.map Lit.flip

theorem no_model {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (base : List Clause)
    (data : List (Clause × Conflict)) (trace : List Step)
    (hbase : ∀ c ∈ base, SatClause (assignment rows limit x external) c)
    (hdata : ∀ row ∈ data, certifyRow rows limit row)
    (hcheck : replay (initial .empty 1 (clauses base data)) ((clauses base data).length+1) trace = true) :
    False := by
  refine replay_sound (assignment rows limit x external) _ _
    trace (initial_sound _ .empty 1 _ trivial ?_) hcheck
  intro c hc
  rcases List.mem_append.mp hc with hh | hh
  · exact hbase c hh
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hh
    exact certifiedClause rows limit x hx external row (hdata row hr)


def checkRow {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict) : Bool :=
  let (core,w) := row
  let comb := linComb rows w.terms
  w.terms.all (fun t => core.contains (t.1,true)) &&
    core.all (fun l => decide (l.1 ≤ limit)) &&
    (if w.target = 0 then
      (List.finRange n).all (fun j => decide (0 ≤ comb j)) &&
        (List.finRange n).any (fun j => decide (0 < comb j))
    else
      core.contains (w.target,false) && decide (w.scale ≠ 0) &&
        (List.finRange n).all fun j => decide (comb j = w.scale * rows w.target j))

theorem checkRow_sound {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict)
    (h : checkRow rows limit row = true) : certifyRow rows limit row := by
  obtain ⟨core,w⟩ := row
  unfold checkRow at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    ] at h
  refine ⟨⟨h.1.1,?_⟩,h.1.2⟩
  have hb := h.2
  by_cases ht : w.target = 0
  · rw [if_pos ht] at hb ⊢
    simpa [List.all_eq_true, List.any_eq_true] using hb
  · rw [if_neg ht] at hb ⊢
    simpa [List.all_eq_true, and_assoc] using hb

end FreimanLevCertified

namespace FreimanLevFastRup

def afterBatch (db : Trie) (i : ℕ) : List Step → Trie
  | [] => db
  | (c,_) :: rest => afterBatch (db.put 20 i c) (i+1) rest

def replayBatch (db : Trie) (i : ℕ) : List Step → Bool
  | [] => true
  | (c,hints) :: rest =>
    rupGo (blockedOf c) (hints.map db.get) && replayBatch (db.put 20 i c) (i+1) rest

theorem rup_sound (v : ℕ → Bool) (db : Trie) (c : Clause) (hints : List ℕ)
    (hd : db.Sound v) (h : rupGo (blockedOf c) (hints.map db.get) = true) :
    SatClause v c := by
  classical
  by_contra hn
  apply rupGo_sound v (hints.map db.get) (blockedOf c)
  · apply foldl_block_sound
    · intro l hl
      simp at hl
    · intro l hl ht
      exact hn ⟨l,hl,ht⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact db.get_sound v hd j
  · exact h

theorem replayBatch_sound (v : ℕ → Bool) (db : Trie) (i : ℕ) (steps : List Step)
    (hd : db.Sound v) (h : replayBatch db i steps = true) :
    (afterBatch db i steps).Sound v ∧ ∀ s ∈ steps, SatClause v s.1 := by
  induction steps generalizing db i with
  | nil => exact ⟨hd,by simp⟩
  | cons step steps ih =>
    obtain ⟨c,hints⟩ := step
    simp only [replayBatch, Bool.and_eq_true] at h
    have hc := rup_sound v db c hints hd h.1
    obtain ⟨hd',hrest⟩ := ih (db.put 20 i c) (i+1) (db.put_sound v _ hd _ _ hc) h.2
    refine ⟨hd',?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hh
    · exact hc
    · exact hrest s hh

end FreimanLevFastRup

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear

theorem model_initial_sound {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (b : ℕ → Bool) (base : List Clause)
    (data : List (Clause × Conflict))
    (hbase : ∀ c ∈ base, SatClause (assignment rows limit x b) c)
    (hdata : ∀ row ∈ data, certifyRow rows limit row) :
    (initial .empty 1 (clauses base data)).Sound (assignment rows limit x b) := by
  apply initial_sound _ .empty 1 _ trivial
  intro c hc
  rcases List.mem_append.mp hc with hh | hh
  · exact hbase c hh
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hh
    exact certifiedClause rows limit x hx b row (hdata row hr)

end FreimanLevCertified

/-!
Bridge from a normalized finset to explicit index pairs (for the Freiman–Lev base certificate).
Self-contained; the restricted sumset is the site's definition, copied verbatim.
Indices are natural numbers; `a` is strictly increasing on `[0, k)`.
-/

namespace OMA.FLBridge

open Finset

/-- The site's restricted sumset (same as `OMA.S_arxiv_2402_01471.restrictedSumset`). -/
def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A.product A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)

/-- Index pairs `i < j < k`. -/
def idxPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range k) ×ˢ (range k)).filter (fun p => p.1 < p.2)

/-- Sums over index pairs. -/
def pairSums (a : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (idxPairs k).image (fun p => a p.1 + a p.2)

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

lemma inj_lt {i j : ℕ} (hi : i < k) (hj : j < k) (h : a i = a j) : i = j :=
  ha.injOn (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h

/-- (2) All pairs `i < j` cover the restricted sumset of the image. -/
theorem pairs_cover : restrictedSumset ((range k).image a) = pairSums a k := by
  ext s
  simp only [restrictedSumset, pairSums, idxPairs, Finset.product_eq_sprod, mem_image, mem_filter,
    Finset.mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hne⟩, rfl⟩
    rcases lt_trichotomy i j with h | h | h
    · exact ⟨i, j, ⟨⟨hi, hj⟩, h⟩, rfl⟩
    · exact absurd (by rw [h]) hne
    · exact ⟨j, i, ⟨⟨hj, hi⟩, h⟩, add_comm _ _⟩
  · rintro ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    refine ⟨a i, a j, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, ?_⟩, rfl⟩
    intro h
    exact absurd (inj_lt ha hi hj h) (ne_of_lt hij)

/-- (3) Equal sums of two different pairs force strict nesting. -/
theorem nesting {i j x y : ℕ} (hij : i < j) (hxy : x < y) (hj : j < k) (hy : y < k)
    (hne : (i, j) ≠ (x, y)) (hsum : a i + a j = a x + a y) :
    (i < x ∧ y < j) ∨ (x < i ∧ j < y) := by
  have hi : i < k := lt_trans hij hj
  have hx : x < k := lt_trans hxy hy
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  rcases lt_trichotomy i x with h | h | h
  · left; refine ⟨h, ?_⟩
    have : a y < a j := by have := mono hi hx h; omega
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have := mono hj hy hc; omega
    · subst hc; omega
  · subst h
    have : a j = a y := by omega
    exact absurd (by rw [inj_lt ha hj hy this]) hne
  · right; refine ⟨h, ?_⟩
    have : a j < a y := by have := mono hx hi h; omega
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have := mono hy hj hc; omega
    · subst hc; omega

end

/-- The endpoint pairs `(0,j)` for `j = 1..k-1`, then `(i,k-1)` for `i = 1..k-2`. -/
def endpointPairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 1)).map (fun j => (0, j)) ++
    (List.range' 1 (k - 2)).map (fun i => (i, k - 1))

/-- Their sums, in list order. -/
def endpointSums (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (endpointPairs k).map (fun p => a p.1 + a p.2)

lemma endpointPairs_length (k : ℕ) (hk : 2 ≤ k) : (endpointPairs k).length = 2 * k - 3 := by
  simp [endpointPairs]; omega

lemma endpointSums_length (a : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k) :
    (endpointSums a k).length = 2 * k - 3 := by
  simp [endpointSums, endpointPairs_length k hk]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

/-- (1) The endpoint sums are strictly increasing along the list. -/
theorem endpointSums_sorted : (endpointSums a k).Pairwise (· < ·) := by
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  simp only [endpointSums, endpointPairs, List.map_append, List.map_map]
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 1) 1 (by norm_num))
    intro j j' hj hj' hlt
    simp only [List.mem_range'] at hj hj'
    simp only [Function.comp]
    have := mono (by omega) (by omega) hlt
    omega
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 2) 1 (by norm_num))
    intro i i' hi hi' hlt
    simp only [List.mem_range'] at hi hi'
    simp only [Function.comp]
    have := mono (by omega) (by omega) hlt
    omega
  · intro s hs t ht
    simp only [List.mem_map, List.mem_range', Function.comp] at hs ht
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hs
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := ht
    -- a 0 + a j ≤ a 0 + a (k-1) < a i + a (k-1)
    have h1 : a j ≤ a (k - 1) := by
      rcases Nat.lt_or_ge j (k - 1) with h | h
      · exact le_of_lt (mono (by omega) (by omega) h)
      · have : j = k - 1 := by omega
        rw [this]
    have h2 : a 0 < a i := mono (by omega) (by omega) (by omega)
    omega

/-- (1') Hence the `2k-3` endpoint sums are distinct. -/
theorem endpointSums_nodup : (endpointSums a k).Nodup :=
  (endpointSums_sorted ha).imp ne_of_lt

/-- Every endpoint pair is an index pair `i < j < k`. -/
lemma endpointPairs_sub (hk : 2 ≤ k) : ∀ p ∈ endpointPairs k, p ∈ idxPairs k := by
  intro p hp
  simp only [endpointPairs, List.mem_append, List.mem_map, List.mem_range'] at hp
  simp only [idxPairs, mem_filter, Finset.mem_product, mem_range]
  rcases hp with ⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩ <;> simp <;> omega

/-- Consequence: the restricted sumset has at least `2k-3` elements. -/
theorem card_ge_two_mul_sub_three (hk : 2 ≤ k) :
    2 * k - 3 ≤ (restrictedSumset ((range k).image a)).card := by
  rw [pairs_cover ha]
  have hsub : (endpointSums a k).toFinset ⊆ pairSums a k := by
    intro s hs
    rw [List.mem_toFinset] at hs
    simp only [endpointSums, List.mem_map] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    exact mem_image_of_mem _ (endpointPairs_sub ha hk p hp)
  calc 2 * k - 3 = (endpointSums a k).toFinset.card := by
        rw [List.toFinset_card_of_nodup (endpointSums_nodup ha), endpointSums_length a k hk]
    _ ≤ _ := card_le_card hsub

end

/-! ## Transport from the site's finset -/

/-- The sorted enumeration of a finset, as a function `ℕ → ℕ` (junk value 0 off range). -/
noncomputable def sortedFn (A : Finset ℕ) : ℕ → ℕ := fun i =>
  if h : i < A.card then A.orderEmbOfFin rfl ⟨i, h⟩ else 0

lemma sortedFn_strictMonoOn (A : Finset ℕ) : StrictMonoOn (sortedFn A) (Set.Iio A.card) := by
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  simp only [sortedFn, hi, hj, dif_pos]
  exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)

lemma image_sortedFn (A : Finset ℕ) : (range A.card).image (sortedFn A) = A := by
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [sortedFn, hi, dif_pos]
    exact A.orderEmbOfFin_mem rfl _
  · intro hx
    have : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    exact ⟨i, hi, by simp [sortedFn, hi]⟩

/-- Normalization: `0 ∈ A` makes the first entry `0`. -/
lemma sortedFn_zero (A : Finset ℕ) (h0 : 0 ∈ A) (hk : 0 < A.card) : sortedFn A 0 = 0 := by
  simp only [sortedFn, hk, dif_pos]
  have := A.orderEmbOfFin_zero rfl hk
  rw [show (⟨0, hk⟩ : Fin A.card) = ⟨0, hk⟩ from rfl] at *
  rw [this]
  exact Nat.eq_zero_of_le_zero (Finset.min'_le A 0 h0)

/-- Normalization: `l ∈ A` with `A ⊆ [0,l]` makes the last entry `l`. -/
lemma sortedFn_last (A : Finset ℕ) (l : ℕ) (hl : l ∈ A) (hle : ∀ x ∈ A, x ≤ l)
    (hk : 0 < A.card) : sortedFn A (A.card - 1) = l := by
  have hlt : A.card - 1 < A.card := by omega
  simp only [sortedFn, hlt, dif_pos]
  have := A.orderEmbOfFin_last rfl hk
  rw [this]
  exact le_antisymm (hle _ (Finset.max'_mem _ _)) (Finset.le_max' A l hl)

/-- The bridge: the site's restricted sumset of `A` is the pair-sum set of its sorted
enumeration, and its size is at least `2|A| - 3`. -/
theorem site_bridge (A : Finset ℕ) :
    restrictedSumset A = pairSums (sortedFn A) A.card := by
  conv_lhs => rw [← image_sortedFn A]
  exact pairs_cover (sortedFn_strictMonoOn A)

theorem site_card_ge (A : Finset ℕ) (hk : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (restrictedSumset A).card := by
  have := card_ge_two_mul_sub_three (sortedFn_strictMonoOn A) hk
  rwa [image_sortedFn] at this

/-- gcd transport: the gcd of the sorted entries is the gcd of `A`. -/
lemma sortedFn_gcd (A : Finset ℕ) : ((range A.card).image (sortedFn A)).gcd id = A.gcd id := by
  rw [image_sortedFn]

/-- Every sorted entry lies in `A`, hence in `[0, l]` when `A ⊆ [0, l]`. -/
lemma sortedFn_mem (A : Finset ℕ) {i : ℕ} (hi : i < A.card) : sortedFn A i ∈ A := by
  simp only [sortedFn, hi, dif_pos]
  exact A.orderEmbOfFin_mem rfl _

lemma sortedFn_le (A : Finset ℕ) (l : ℕ) (hle : ∀ x ∈ A, x ≤ l) {i : ℕ} (hi : i < A.card) :
    sortedFn A i ≤ l :=
  hle _ (sortedFn_mem A hi)

/-! ## Ordered slots, fresh flags, novelty budget, nested witnesses -/

/-- Interior pairs `(i,j)` with `1 ≤ i < j ≤ k-2`, in lexicographic order. -/
def interiorPairsOrdered (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 3)).flatMap (fun i => (List.range' (i + 1) (k - 2 - i)).map (fun j => (i, j)))

/-- All slots: the endpoint pairs, then the interior pairs. -/
def orderedSlots (k : ℕ) : List (ℕ × ℕ) := endpointPairs k ++ interiorPairsOrdered k

lemma mem_endpointPairs {k : ℕ} {p : ℕ × ℕ} :
    p ∈ endpointPairs k ↔ (p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ k - 1) ∨
      (1 ≤ p.1 ∧ p.1 ≤ k - 2 ∧ p.2 = k - 1 ∧ 2 ≤ k) := by
  obtain ⟨x, y⟩ := p
  simp only [endpointPairs, List.mem_append, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) <;> omega
  · rintro (⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl, h3⟩)
    · left; exact ⟨y, by omega, rfl, rfl⟩
    · right; exact ⟨x, by omega, rfl, rfl⟩

lemma mem_interiorPairsOrdered {k : ℕ} {p : ℕ × ℕ} :
    p ∈ interiorPairsOrdered k ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ k - 2 ∧ 3 ≤ k := by
  obtain ⟨x, y⟩ := p
  simp only [interiorPairsOrdered, List.mem_flatMap, List.mem_map, List.mem_range'_1,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x, by omega, y, by omega, rfl, rfl⟩

/-- The slots cover exactly the index pairs `i < j < k` (for `k ≥ 2`). -/
theorem mem_orderedSlots {k : ℕ} (hk : 2 ≤ k) {p : ℕ × ℕ} :
    p ∈ orderedSlots k ↔ p ∈ idxPairs k := by
  obtain ⟨x, y⟩ := p
  simp only [orderedSlots, List.mem_append, mem_endpointPairs, mem_interiorPairsOrdered, idxPairs,
    mem_filter, Finset.mem_product, mem_range]
  omega

lemma endpointPairs_nodup (k : ℕ) : (endpointPairs k).Nodup := by
  rw [endpointPairs, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h)
  · exact (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h)
  · intro p hp q hq
    simp only [List.mem_map, List.mem_range'_1] at hp hq
    obtain ⟨j, hj, rfl⟩ := hp
    obtain ⟨i, hi, rfl⟩ := hq
    intro h; simp only [Prod.mk.injEq] at h; omega

lemma interiorPairsOrdered_nodup (k : ℕ) : (interiorPairsOrdered k).Nodup := by
  rw [interiorPairsOrdered, List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 3) 1 (by norm_num))
  intro i i' _ _ hlt
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, h⟩ := hp'
  simp only [Prod.mk.injEq] at h
  omega

/-- The slots are pairwise distinct (so they are an exact enumeration of `idxPairs k`). -/
theorem orderedSlots_nodup (k : ℕ) : (orderedSlots k).Nodup := by
  rw [orderedSlots, List.nodup_append]
  refine ⟨endpointPairs_nodup k, interiorPairsOrdered_nodup k, ?_⟩
  intro p hp q hq hpq
  subst hpq
  rw [mem_endpointPairs] at hp
  rw [mem_interiorPairsOrdered] at hq
  omega

/-- Fresh flags: one per element of `rest`, true iff it is not among the earlier values. -/
def fresh (prior : List ℕ) : List ℕ → List Bool
  | [] => []
  | x :: rest => (!prior.contains x) :: fresh (x :: prior) rest

theorem novel_card (prior rest : List ℕ) :
    (prior ++ rest).toFinset.card = prior.toFinset.card + (fresh prior rest).count true := by
  classical
  induction rest generalizing prior with
  | nil => simp [fresh]
  | cons x rest ih =>
    have he : (prior ++ (x :: rest)).toFinset = ((x :: prior) ++ rest).toFinset := by
      ext y
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
      tauto
    rw [he, ih]
    by_cases h : x ∈ prior
    · have hi : insert x prior.toFinset = prior.toFinset :=
        Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)
      simp [fresh, h, hi]
    · have hi : x ∉ prior.toFinset := by simpa using h
      simp [fresh, h, Finset.card_insert_of_notMem hi]
      omega

lemma fresh_length (prior rest : List ℕ) : (fresh prior rest).length = rest.length := by
  induction rest generalizing prior with
  | nil => rfl
  | cons x rest ih => simp [fresh, ih]

/-- A false flag at position `t` means the value already occurred earlier. -/
theorem fresh_false_mem (prior rest : List ℕ) (t : ℕ) (ht : t < rest.length)
    (hf : (fresh prior rest)[t]'(by rw [fresh_length]; exact ht) = false) :
    rest[t] ∈ prior ++ rest.take t := by
  induction rest generalizing prior t with
  | nil => simp at ht
  | cons x rest ih =>
    cases t with
    | zero =>
      simp only [fresh, List.getElem_cons_zero, Bool.not_eq_false', List.contains_iff_mem] at hf
      simpa using hf
    | succ t =>
      have ht' : t < rest.length := by simpa using ht
      have := ih (x :: prior) t ht' (by simpa [fresh] using hf)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.mem_append,
        List.mem_cons] at this ⊢
      tauto

/-- Sums of the interior slots, and their fresh flags relative to all earlier slots. -/
def interiorSums (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (interiorPairsOrdered k).map (fun p => a p.1 + a p.2)

def freshFlags (a : ℕ → ℕ) (k : ℕ) : List Bool := fresh (endpointSums a k) (interiorSums a k)

lemma freshFlags_length (a : ℕ → ℕ) (k : ℕ) :
    (freshFlags a k).length = (interiorPairsOrdered k).length := by
  simp [freshFlags, fresh_length, interiorSums]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

/-- Novelty budget: if `|R| < 3k-7` then at most `k-5` interior slots are fresh. -/
theorem fresh_budget (hk : 5 ≤ k)
    (hsmall : (restrictedSumset ((range k).image a)).card < 3 * k - 7) :
    (freshFlags a k).count true ≤ k - 5 := by
  have hsub : (endpointSums a k ++ interiorSums a k).toFinset ⊆
      restrictedSumset ((range k).image a) := by
    rw [pairs_cover ha]
    intro s hs
    rw [List.mem_toFinset, List.mem_append] at hs
    have key : ∀ p ∈ orderedSlots k, a p.1 + a p.2 ∈ pairSums a k := fun p hp =>
      mem_image_of_mem _ ((mem_orderedSlots (by omega)).mp hp)
    rcases hs with hs | hs
    · simp only [endpointSums, List.mem_map] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      exact key p (List.mem_append_left _ hp)
    · simp only [interiorSums, List.mem_map] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      exact key p (List.mem_append_right _ hp)
  have hc := card_le_card hsub
  rw [novel_card, List.toFinset_card_of_nodup (endpointSums_nodup ha),
    endpointSums_length a k (by omega)] at hc
  unfold freshFlags
  omega

/-- A false flag exposes an earlier slot with the same sum, strictly nested with the current one. -/
theorem false_flag_witness (t : ℕ) (ht : t < (interiorPairsOrdered k).length)
    (hf : (freshFlags a k)[t]'(by rw [freshFlags_length]; exact ht) = false) :
    ∃ q ∈ endpointPairs k ++ (interiorPairsOrdered k).take t,
      a q.1 + a q.2 = a (interiorPairsOrdered k)[t].1 + a (interiorPairsOrdered k)[t].2 ∧
      (((interiorPairsOrdered k)[t].1 < q.1 ∧ q.2 < (interiorPairsOrdered k)[t].2) ∨
       (q.1 < (interiorPairsOrdered k)[t].1 ∧ (interiorPairsOrdered k)[t].2 < q.2)) := by
  set P := interiorPairsOrdered k with hP
  set p := P[t] with hp
  have htl : t < (interiorSums a k).length := by simpa [interiorSums] using ht
  have hmem := fresh_false_mem (endpointSums a k) (interiorSums a k) t htl hf
  have hval : (interiorSums a k)[t] = a p.1 + a p.2 := by simp [interiorSums, hp, hP]
  rw [hval] at hmem
  -- locate an earlier slot q with the same sum
  obtain ⟨q, hq, hqs⟩ : ∃ q ∈ endpointPairs k ++ P.take t, a q.1 + a q.2 = a p.1 + a p.2 := by
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · simp only [endpointSums, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_left _ hq, hqs⟩
    · rw [interiorSums, ← List.map_take, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_right _ hq, hqs⟩
  refine ⟨q, hq, hqs, ?_⟩
  have hpP : p ∈ P := List.getElem_mem ht
  have hpi := mem_interiorPairsOrdered.mp hpP
  -- q is a genuine index pair distinct from p
  have hqslot : q ∈ orderedSlots k := by
    rw [List.mem_append] at hq
    rcases hq with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
  have hqi := (mem_orderedSlots (k := k) (by omega)).mp hqslot
  simp only [idxPairs, mem_filter, Finset.mem_product, mem_range] at hqi
  have hne : q ≠ p := by
    rintro rfl
    rw [List.mem_append] at hq
    rcases hq with h | h
    · have := mem_endpointPairs.mp h; omega
    · -- p = P[t] cannot occur in P.take t, by nodup
      obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem h
      have hit : i < t := by
        have := hi
        simp only [List.length_take] at this
        omega
      have hi' : i < P.length := by omega
      rw [List.getElem_take] at hiq
      have := (interiorPairsOrdered_nodup k).getElem_inj_iff.mp hiq
      omega
  rcases nesting ha hqi.2 hpi.2.1 hqi.1.2 (by omega) (by
      intro h; apply hne; exact Prod.ext (by simpa using congrArg Prod.fst h)
        (by simpa using congrArg Prod.snd h)) hqs with h | h
  · right; exact h
  · left; exact h

end

/-- Base case `k ≤ 4`: the elementary bound already gives `3k-7`. -/
theorem base_le_four (A : Finset ℕ) (hk : A.card ≤ 4) :
    3 * A.card - 7 ≤ (restrictedSumset A).card := by
  rcases Nat.lt_or_ge A.card 2 with h | h
  · omega
  · have := site_card_ge A h; omega

/-! ## Pigeonhole on flags, and gap coordinates -/

/-- The number of `true` entries equals the number of in-range positions holding `true`. -/
lemma count_true_eq_card (l : List Bool) :
    l.count true = ((range l.length).filter (fun t => l.getD t false = true)).card := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [card_filter, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← card_filter, ← ih]
    cases x <;> simp [List.count_cons]

/-- (1) Pigeonhole: with at most `b` true flags, any `b+1` in-range positions contain a false one. -/
theorem exists_false_of_count_le (flags : List Bool) (b : ℕ) (hb : flags.count true ≤ b)
    (S : Finset ℕ) (hS : ∀ t ∈ S, t < flags.length) (hcard : S.card = b + 1) :
    ∃ t ∈ S, ∃ h : t < flags.length, flags[t] = false := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ (range flags.length).filter (fun t => flags.getD t false = true) := by
    intro t ht
    have hlt := hS t ht
    rw [mem_filter, mem_range]
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    have := hcon t ht hlt
    cases h : flags[t] <;> simp_all
  have := card_le_card hsub
  rw [← count_true_eq_card] at this
  omega

/-- (2) Gaps `G j = a (j+1) - a j`, taken in `ℤ`. -/
def gap (a : ℕ → ℕ) (j : ℕ) : ℤ := (a (j + 1) : ℤ) - a j

/-- With `a 0 = 0`, each entry is the sum of the gaps below it. -/
theorem entry_eq_sum_gaps (a : ℕ → ℕ) (h0 : a 0 = 0) (i : ℕ) :
    (a i : ℤ) = ∑ j ∈ range i, gap a j := by
  induction i with
  | zero => simp [h0]
  | succ i ih => rw [sum_range_succ, ← ih, gap]; ring

/-- Any linear form in the entries is the corresponding form in the gaps, with tail-sum
coefficients: `Σ_{i<k} c i * a i = Σ_{j<k} (Σ_{j<i<k} c i) * G j`. -/
theorem linear_form_gaps (a : ℕ → ℕ) (h0 : a 0 = 0) (c : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range k, c i * (a i : ℤ) = ∑ j ∈ range k, (∑ i ∈ Ico (j + 1) k, c i) * gap a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, Ico_self, sum_empty, zero_mul, add_zero,
      entry_eq_sum_gaps a h0 k, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [sum_Ico_succ_top (by omega)]
    ring

/-- Gaps are positive below the top index. -/
lemma gap_pos {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k)) {j : ℕ} (hj : j + 1 < k) :
    0 < gap a j := by
  have := ha (Set.mem_Iio.mpr (by omega : j < k)) (Set.mem_Iio.mpr hj) (Nat.lt_succ_self j)
  unfold gap; omega

/-- A collision `a i + a j = a x + a y` (all indices below `k`) is a vanishing gap row:
the tail sums of the coefficient vector `e_i + e_j - e_x - e_y` pair to zero with the gaps. -/
theorem collision_gap_row (a : ℕ → ℕ) (h0 : a 0 = 0) {k i j x y : ℕ}
    (hi : i < k) (hj : j < k) (hx : x < k) (hy : y < k) (hsum : a i + a j = a x + a y) :
    ∑ m ∈ range k, (∑ n ∈ Ico (m + 1) k,
      ((if n = i then 1 else 0) + (if n = j then 1 else 0) -
        (if n = x then 1 else 0) - (if n = y then 1 else 0) : ℤ)) * gap a m = 0 := by
  rw [← linear_form_gaps a h0]
  simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_add_distrib,
    sum_ite_eq', mem_range, hi, hj, hx, hy, if_true]
  have : ((a i + a j : ℕ) : ℤ) = ((a x + a y : ℕ) : ℤ) := by rw [hsum]
  push_cast at this
  linarith

end OMA.FLBridge

namespace FreimanLevBaseClause

open FreimanLevFastRup FreimanLevLinear FreimanLevCertified
open OMA.FLBridge
open scoped BigOperators
open Finset (range Ico)

abbrev Raw := List (ℕ × ℤ)

def coeff : Raw → ℕ → ℤ
  | [], _ => 0
  | (i,c)::rest, j => (if i = j then c else 0) + coeff rest j

def evalRaw (a : ℕ → ℕ) : Raw → ℤ
  | [] => 0
  | (i,c)::rest => c * a i + evalRaw a rest

def gapRow (k : ℕ) (raw : Raw) : Row (k-1) :=
  fun j => ∑ i ∈ Ico (j.val+1) k, coeff raw i

theorem evalRaw_eq (a : ℕ → ℕ) (k : ℕ) (raw : Raw)
    (h : ∀ t ∈ raw, t.1 < k) :
    (∑ i ∈ range k, coeff raw i * (a i : ℤ)) = evalRaw a raw := by
  induction raw with
  | nil => simp [coeff,evalRaw]
  | cons t rest ih =>
    obtain ⟨p,c⟩ := t
    have hpk : p < k := h (p,c) (by simp)
    simp only [coeff, evalRaw, add_mul, Finset.sum_add_distrib]
    rw [ih (fun t ht => h t (by simp [ht]))]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hpk)]

theorem dot_gapRow (k : ℕ) (hk : 0 < k) (raw : Raw) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (h : ∀ t ∈ raw, t.1 < k) :
    dot (gapRow k raw) (fun i => gap a i) = evalRaw a raw := by
  rw [← evalRaw_eq a k raw h, linear_form_gaps a h0 (coeff raw) k]
  unfold dot gapRow
  rw [Fin.sum_univ_eq_sum_range (fun j => (∑ i ∈ Ico (j+1) k, coeff raw i) * gap a j)]
  have he := Finset.sum_range_succ (fun j => (∑ i ∈ Ico (j+1) k, coeff raw i) * gap a j) (k-1)
  rw [show k-1+1 = k by omega] at he
  simpa [show k-1+1 = k by omega] using he.symm

structure AtomMatch where
  index : ℕ
  scale : ℤ
deriving DecidableEq

def MatchOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (raw : Raw) (m : AtomMatch) : Prop :=
  m.index ≤ limit ∧ m.scale ≠ 0 ∧ ∀ j, gapRow k raw j = m.scale * rows m.index j

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (raw : Raw) (m : AtomMatch) :
    Decidable (MatchOK rows limit raw m) := by unfold MatchOK; infer_instance

theorem atom_iff {k : ℕ} (hk : 0 < k) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (a : ℕ → ℕ) (h0 : a 0 = 0) (flags : ℕ → Bool) (raw : Raw)
    (hraw : ∀ t ∈ raw, t.1 < k) (m : AtomMatch) (hm : MatchOK rows limit raw m) :
    assignment rows limit (fun j => gap a j) flags m.index = true ↔ evalRaw a raw = 0 := by
  obtain ⟨hi,hn,he⟩ := hm
  rw [← dot_gapRow k hk raw a h0 hraw, show gapRow k raw = _ by exact funext he]
  simp only [assignment, if_pos hi, decide_eq_true_eq, dot, mul_assoc, ← Finset.mul_sum]
  exact ⟨fun h => by rw [h,mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hn⟩

def rawCollision (p q : ℕ × ℕ) : Raw := [(p.1,1),(p.2,1),(q.1,-1),(q.2,-1)]

def flagAssign (a : ℕ → ℕ) (k limit : ℕ) (i : ℕ) : Bool :=
  (freshFlags a k)[i-(limit+1)]?.getD false

theorem assignedFlag {k : ℕ} (a : ℕ → ℕ) (rows : ℕ → Row (k-1)) (limit t : ℕ)
    (ht : t < (freshFlags a k).length) :
    assignment rows limit (fun j => gap a j) (flagAssign a k limit) (limit+1+t) =
      (freshFlags a k)[t] := by
  simp [assignment, flagAssign, show ¬ limit+1+t ≤ limit by omega, List.getElem?_eq_getElem ht]

def nested (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2)

instance (p q : ℕ × ℕ) : Decidable (nested p q) := by unfold nested; infer_instance

def Slot (k t : ℕ) : ℕ × ℕ := (interiorPairsOrdered k)[t]?.getD (0,0)

def FreshOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit t : ℕ) (matchesList : List AtomMatch) : Prop :=
  t < (interiorPairsOrdered k).length ∧
    ∀ q ∈ endpointPairs k ++ (interiorPairsOrdered k).take t, nested (Slot k t) q →
      ∃ m ∈ matchesList, MatchOK rows limit (rawCollision (Slot k t) q) m

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit t : ℕ) (matchesList : List AtomMatch) :
    Decidable (FreshOK rows limit t matchesList) := by unfold FreshOK; infer_instance

def freshClause (limit t : ℕ) (matchesList : List AtomMatch) : Clause :=
  (limit+1+t,true) :: matchesList.map fun m => (m.index,true)

theorem freshClause_sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (rows : ℕ → Row (k-1)) (limit t : ℕ) (ms : List AtomMatch)
    (h : FreshOK rows limit t ms) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit))
      (freshClause limit t ms) := by
  have ht : t < (freshFlags a k).length := by simpa only [freshFlags_length] using h.1
  cases hf : (freshFlags a k)[t] with
  | true =>
    exact ⟨(limit+1+t,true),by simp [freshClause], (assignedFlag a rows limit t ht).trans hf⟩
  | false =>
    obtain ⟨q,hq,hEq,hn⟩ := false_flag_witness ha t h.1 hf
    have hp : Slot k t = (interiorPairsOrdered k)[t]'h.1 := by
      exact congrArg (fun o : Option (ℕ × ℕ) => o.getD (0,0)) (List.getElem?_eq_getElem h.1)
    obtain ⟨m,hm,hm'⟩ := h.2 q hq (by simpa only [nested,hp] using hn)
    have hpb : (Slot k t).2 < k := by
      rw [hp]
      have hh := mem_interiorPairsOrdered.mp (List.getElem_mem h.1)
      omega
    have hpa : (Slot k t).1 < k := by
      rw [hp]
      have hh := mem_interiorPairsOrdered.mp (List.getElem_mem h.1)
      omega
    have hq' : q ∈ orderedSlots k := by
      unfold orderedSlots; rw [List.mem_append] at hq ⊢
      rcases hq with hqa | hqa
      · exact Or.inl hqa
      · exact Or.inr (List.mem_of_mem_take hqa)
    have hqBounds := (mem_orderedSlots (by omega)).mp hq'
    simp only [idxPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hqBounds
    have hr : ∀ z ∈ rawCollision (Slot k t) q, z.1 < k := by
      intro z hz
      simp [rawCollision] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hpa
      · exact hpb
      · exact hqBounds.1.1
      · exact hqBounds.1.2
    refine ⟨(m.index,true), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,hm,rfl⟩), ?_⟩
    apply (atom_iff (by omega) rows limit a h0 _ _ hr m hm').mpr
    simp [evalRaw,rawCollision,hp]
    omega

def capacityClause (limit : ℕ) (ts : List ℕ) : Clause :=
  ts.map fun t => (limit+1+t,false)

theorem capacityClause_sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ)
    (hb : (freshFlags a k).count true ≤ k-5) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (ts : List ℕ) (hn : ts.Nodup) (ht : ∀ t ∈ ts, t < (freshFlags a k).length)
    (hc : ts.length = k-4) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit))
      (capacityClause limit ts) := by
  have hcard : ts.toFinset.card = (k-5)+1 := by
    rw [List.toFinset_card_of_nodup hn,hc]
    omega
  obtain ⟨t,hm,hlt,hff⟩ := exists_false_of_count_le (freshFlags a k) (k-5) hb ts.toFinset
    (by simpa using ht) hcard
  exact ⟨(limit+1+t,false), List.mem_map.mpr ⟨t,List.mem_toFinset.mp hm,rfl⟩,
    (assignedFlag a rows limit t hlt).trans hff⟩


def PatternOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (pattern : List Raw)
    (ms : List AtomMatch) : Prop :=
  ∀ raw ∈ pattern, (∀ z ∈ raw, z.1 < k) ∧ ∃ m ∈ ms, MatchOK rows limit raw m

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (pattern : List Raw)
    (ms : List AtomMatch) : Decidable (PatternOK rows limit pattern ms) := by
  unfold PatternOK
  infer_instance

def excludeClause (ms : List AtomMatch) : Clause := ms.map fun m => (m.index,false)

theorem excludeClause_sat {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (rows : ℕ → Row (k-1)) (limit : ℕ) (flags : ℕ → Bool)
    (pattern : List Raw) (ms : List AtomMatch) (hs : PatternOK rows limit pattern ms)
    (hNot : ¬ ∀ raw ∈ pattern, evalRaw a raw = 0) :
    SatClause (assignment rows limit (fun j => gap a j) flags) (excludeClause ms) := by
  classical
  by_contra h
  apply hNot
  intro raw hr
  obtain ⟨hi,m,hm,hm'⟩ := hs raw hr
  have hmB : assignment rows limit (fun j => gap a j) flags m.index = true := by
    cases he : assignment rows limit (fun j => gap a j) flags m.index
    · exact False.elim (h ⟨(m.index,false),List.mem_map.mpr ⟨m,hm,rfl⟩,he⟩)
    · rfl
  exact (atom_iff hk rows limit a h0 flags raw hi m hm').mp hmB

def rayCoord (v : List ℕ) (i : ℕ) : ℕ := v[i]?.getD 0

def rayPattern (k : ℕ) (v : List ℕ) : List Raw :=
  (List.range' 2 (k-2)).map fun i => [(i,rayCoord v 1),(1,-(rayCoord v i : ℤ))]

theorem scaled_gcd {ι : Type*} (s : Finset ι) (x y : ι → ℕ) (c d : ℕ)
    (hx : s.gcd x = 1) (hy : s.gcd y = 1) (h : ∀ i ∈ s, c*x i = d*y i) : c = d := by
  calc
    c = (s.gcd fun i => c*x i) := by rw [Finset.gcd_mul_left,hx,mul_one]; simp
    _ = (s.gcd fun i => d*y i) := Finset.gcd_congr rfl h
    _ = d := by rw [Finset.gcd_mul_left,hy,mul_one]; simp

def SmallRay (k : ℕ) (v : List ℕ) : Prop :=
  rayCoord v 0 = 0 ∧ 0 < rayCoord v 1 ∧ (range k).gcd (rayCoord v) = 1 ∧
    rayCoord v (k-1) ≤ 2*k-3

instance (k : ℕ) (v : List ℕ) : Decidable (SmallRay k v) := by unfold SmallRay; infer_instance

theorem no_smallRay {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (ha : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (v : List ℕ) (hv : SmallRay k v) :
    ¬ ∀ raw ∈ rayPattern k v, evalRaw a raw = 0 := by
  intro H
  have hb : ∀ i ∈ range k, rayCoord v 1 * a i = a 1 * rayCoord v i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega with rfl | rfl | ht
    · simp [h0,hv.1]
    · exact Nat.mul_comm ..
    · have hr : i ∈ List.range' 2 (k-2) := by
        rw [List.mem_range'_1]
        omega
      have HH := H _ (List.mem_map.mpr ⟨i,hr,rfl⟩)
      simp only [evalRaw,neg_mul,add_zero] at HH
      have hh : (rayCoord v 1 : ℤ) * a i = (a 1 : ℤ) * rayCoord v i := by
        linear_combination HH
      exact_mod_cast hh
  have hscalar := scaled_gcd (range k) a (rayCoord v) (rayCoord v 1) (a 1) ha hv.2.2.1 hb
  have hmax := hb (k-1) (Finset.mem_range.mpr (by omega))
  rw [← hscalar] at hmax
  have he := Nat.mul_left_cancel hv.2.1 hmax
  have hl := hv.2.2.2
  omega

def sevenPattern : List Raw :=
  [[(3,1),(1,-1),(2,-1)],[(4,1),(1,-2),(2,-1)],
   [(5,1),(1,-1),(2,-2)],[(6,1),(1,-2),(2,-2)]]

def SevenShape (a : ℕ → ℕ) : Prop :=
  a 3 = a 1 + a 2 ∧ a 4 = 2*a 1 + a 2 ∧ a 5 = a 1 + 2*a 2 ∧ a 6 = 2*a 1 + 2*a 2

theorem no_seven_pattern (a : ℕ → ℕ) (h : ¬ SevenShape a) :
    ¬ ∀ raw ∈ sevenPattern, evalRaw a raw = 0 := by
  intro H
  have h1 := H [(3,1),(1,-1),(2,-1)] (by decide)
  have h2 := H [(4,1),(1,-2),(2,-1)] (by decide)
  have h3 := H [(5,1),(1,-1),(2,-2)] (by decide)
  have h4 := H [(6,1),(1,-2),(2,-2)] (by decide)
  norm_num [evalRaw] at h1 h2 h3 h4
  apply h
  unfold SevenShape
  omega


inductive Source where
  | fresh (t : ℕ) (ms : List AtomMatch)
  | capacity (ts : List ℕ)
  | ray (v : List ℕ) (ms : List AtomMatch)
  | seven (ms : List AtomMatch)
deriving DecidableEq

def Source.clause (limit : ℕ) : Source → Clause
  | .fresh t ms => freshClause limit t ms
  | .capacity ts => capacityClause limit ts
  | .ray _ ms => excludeClause ms
  | .seven ms => excludeClause ms

def Source.good {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) : Source → Prop
  | .fresh t ms => FreshOK rows limit t ms
  | .capacity ts =>
      ts.Nodup ∧ (∀ t ∈ ts, t < (interiorPairsOrdered k).length) ∧ ts.length = k-4
  | .ray v ms => SmallRay k v ∧ PatternOK rows limit (rayPattern k v) ms
  | .seven ms => k = 7 ∧ PatternOK rows limit sevenPattern ms

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (s : Source) :
    Decidable (s.good rows limit) := by cases s <;> unfold Source.good <;> infer_instance

theorem Source.sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (hg : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (hsmall : (restrictedSumset ((range k).image a)).card < 3*k-7)
    (hseven : k = 7 → ¬ SevenShape a) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (s : Source) (hs : s.good rows limit) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit)) (s.clause limit) := by
  cases s with
  | fresh t ms => exact freshClause_sat hk a ha h0 rows limit t ms hs
  | capacity ts =>
    obtain ⟨hn,ht,hc⟩ := hs
    exact capacityClause_sat hk a (fresh_budget ha hk hsmall) rows limit ts hn
      (by simpa only [freshFlags_length] using ht) hc
  | ray v ms =>
    exact excludeClause_sat (by omega) a h0 rows limit _ _ _ hs.2
      (no_smallRay hk a h0 hg hlarge v hs.1)
  | seven ms =>
    exact excludeClause_sat (by omega) a h0 rows limit _ _ _ hs.2
      (no_seven_pattern a (hseven hs.1))

end FreimanLevBaseClause
namespace FLTrial.K9L1100
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0,0],
  [1,0,-1,-1,0,0,0,0],
  [1,0,-1,-1,-1,0,0,0],
  [1,0,-1,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0,0],
  [1,0,0,-1,-1,0,0,0],
  [1,0,0,-1,-1,-1,0,0],
  [1,0,0,-1,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0,0],
  [1,0,0,0,-1,-1,0,0],
  [1,0,0,0,-1,-1,-1,0],
  [1,0,0,0,-1,-1,-1,-1],
  [1,0,0,0,0,-1,0,0],
  [1,0,0,0,0,-1,-1,0],
  [1,0,0,0,0,-1,-1,-1],
  [1,0,0,0,0,0,-1,0],
  [1,0,0,0,0,0,-1,-1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [1,0,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0,0],
  [1,1,0,-1,-1,0,0,0],
  [1,1,0,-1,-1,-1,0,0],
  [1,1,0,-1,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1,1],
  [0,-1,0,1,0,0,0,0],
  [0,-1,0,1,1,0,0,0],
  [0,-1,0,1,1,1,0,0],
  [0,-1,0,1,1,1,1,0],
  [1,1,0,0,-1,0,0,0],
  [1,1,0,0,-1,-1,0,0],
  [1,1,0,0,-1,-1,-1,0],
  [1,1,0,0,-1,-1,-1,-1],
  [0,-1,0,0,1,1,1,1],
  [0,-1,0,0,1,0,0,0],
  [0,-1,0,0,1,1,0,0],
  [0,-1,0,0,1,1,1,0],
  [1,1,0,0,0,-1,0,0]
]
noncomputable def rowTableC2 : List (List Int) := [
  [1,1,0,0,0,-1,-1,0],
  [1,1,0,0,0,-1,-1,-1],
  [0,-1,0,0,0,1,1,1],
  [0,-1,0,0,0,1,0,0],
  [0,-1,0,0,0,1,1,0],
  [1,1,0,0,0,0,-1,0],
  [1,1,0,0,0,0,-1,-1],
  [0,-1,0,0,0,0,1,1],
  [0,-1,0,0,0,0,1,0],
  [1,1,0,0,0,0,0,-1],
  [0,-1,0,0,0,0,0,1],
  [1,1,1,0,-1,0,0,0],
  [1,1,1,0,-1,-1,0,0],
  [1,1,1,0,-1,-1,-1,0],
  [1,1,1,0,-1,-1,-1,-1],
  [0,-1,-1,0,1,1,1,1],
  [0,0,-1,0,1,1,1,1],
  [0,-1,-1,0,1,0,0,0],
  [0,-1,-1,0,1,1,0,0],
  [0,-1,-1,0,1,1,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,-1,0,1,0,0,0],
  [0,0,-1,0,1,1,0,0],
  [0,0,-1,0,1,1,1,0],
  [1,1,1,0,0,-1,0,0],
  [1,1,1,0,0,-1,-1,0],
  [1,1,1,0,0,-1,-1,-1],
  [0,-1,-1,0,0,1,1,1],
  [0,0,-1,0,0,1,1,1],
  [0,-1,-1,0,0,1,0,0],
  [0,-1,-1,0,0,1,1,0],
  [0,0,-1,0,0,1,0,0],
  [0,0,-1,0,0,1,1,0],
  [1,1,1,0,0,0,-1,0],
  [1,1,1,0,0,0,-1,-1],
  [0,-1,-1,0,0,0,1,1],
  [0,0,-1,0,0,0,1,1],
  [0,-1,-1,0,0,0,1,0],
  [0,0,-1,0,0,0,1,0],
  [1,1,1,0,0,0,0,-1],
  [0,-1,-1,0,0,0,0,1]
]
noncomputable def rowTableC4 : List (List Int) := [
  [0,0,-1,0,0,0,0,1],
  [1,1,1,1,0,-1,0,0],
  [1,1,1,1,0,-1,-1,0],
  [1,1,1,1,0,-1,-1,-1],
  [0,-1,-1,-1,0,1,1,1],
  [0,0,-1,-1,0,1,1,1],
  [0,0,0,-1,0,1,1,1],
  [0,-1,-1,-1,0,1,0,0],
  [0,-1,-1,-1,0,1,1,0],
  [0,0,-1,-1,0,1,0,0],
  [0,0,-1,-1,0,1,1,0],
  [0,0,0,-1,0,1,0,0],
  [0,0,0,-1,0,1,1,0],
  [1,1,1,1,0,0,-1,0],
  [1,1,1,1,0,0,-1,-1],
  [0,-1,-1,-1,0,0,1,1],
  [0,0,-1,-1,0,0,1,1],
  [0,0,0,-1,0,0,1,1],
  [0,-1,-1,-1,0,0,1,0],
  [0,0,-1,-1,0,0,1,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [0,0,0,-1,0,0,1,0],
  [1,1,1,1,0,0,0,-1],
  [0,-1,-1,-1,0,0,0,1],
  [0,0,-1,-1,0,0,0,1],
  [0,0,0,-1,0,0,0,1],
  [1,1,1,1,1,0,-1,0],
  [1,1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,-1,0,1,1],
  [0,0,-1,-1,-1,0,1,1],
  [0,0,0,-1,-1,0,1,1],
  [0,0,0,0,-1,0,1,1],
  [0,-1,-1,-1,-1,0,1,0],
  [0,0,-1,-1,-1,0,1,0],
  [0,0,0,-1,-1,0,1,0],
  [0,0,0,0,-1,0,1,0],
  [1,1,1,1,1,0,0,-1],
  [0,-1,-1,-1,-1,0,0,1],
  [0,0,-1,-1,-1,0,0,1],
  [0,0,0,-1,-1,0,0,1],
  [0,0,0,0,-1,0,0,1]
]
noncomputable def rowTableC6 : List (List Int) := [
  [1,1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,-1,0,1],
  [0,0,0,-1,-1,-1,0,1],
  [0,0,0,0,-1,-1,0,1],
  [0,0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0,0],
  [2,-1,-1,0,0,0,0,0],
  [3,-1,-1,-1,0,0,0,0],
  [4,-1,-1,-1,-1,0,0,0],
  [5,-1,-1,-1,-1,-1,0,0],
  [6,-1,-1,-1,-1,-1,-1,0],
  [7,-1,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,0,0,0,0],
  [3,-1,-1,0,0,0,0,0],
  [2,-1,0,0,0,0,0,0]
]
noncomputable def rowTableC7 : List (List Int) := [
  [1,-2,0,0,0,0,0,0],
  [1,-1,-1,0,0,0,0,0],
  [3,-2,-2,-2,0,0,0,0],
  [2,-1,-1,-1,-1,0,0,0],
  [5,-2,-2,-2,-2,-2,0,0],
  [3,-1,-1,-1,-1,-1,-1,0],
  [7,-2,-2,-2,-2,-2,-2,-2],
  [9,-1,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1,0],
  [7,-1,-1,-1,-1,-1,0,0],
  [6,-1,-1,-1,-1,0,0,0],
  [5,-1,-1,-1,0,0,0,0],
  [4,-1,-1,0,0,0,0,0],
  [3,-1,0,0,0,0,0,0],
  [4,-1,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,0,0,0,0],
  [3,-2,-2,0,0,0,0,0]
]
noncomputable def rowTableC8 : List (List Int) := [
  [1,-3,0,0,0,0,0,0],
  [2,-3,-3,0,0,0,0,0],
  [1,-1,-1,-1,0,0,0,0],
  [4,-3,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,-3,0,0],
  [2,-1,-1,-1,-1,-1,-1,0],
  [7,-3,-3,-3,-3,-3,-3,-3],
  [10,-1,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1,0],
  [8,-1,-1,-1,-1,-1,0,0],
  [5,-1,-1,0,0,0,0,0],
  [6,-1,-1,-1,0,0,0,0],
  [7,-1,-1,-1,-1,0,0,0],
  [4,-1,0,0,0,0,0,0],
  [9,-2,-2,-2,-2,-2,-2,-2],
  [4,-1,-1,-1,-1,-1,-1,0],
  [7,-2,-2,-2,-2,-2,0,0],
  [3,-1,-1,-1,-1,0,0,0],
  [5,-2,-2,-2,0,0,0,0],
  [3,-2,0,0,0,0,0,0]
]
noncomputable def rowTableC9 : List (List Int) := [
  [8,-3,-3,-3,-3,-3,-3,-3],
  [7,-3,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,0,0],
  [5,-3,-3,-3,-3,0,0,0],
  [4,-3,-3,-3,0,0,0,0],
  [2,-3,0,0,0,0,0,0],
  [1,-4,0,0,0,0,0,0],
  [1,-2,-2,0,0,0,0,0],
  [3,-4,-4,-4,0,0,0,0],
  [1,-1,-1,-1,-1,0,0,0],
  [5,-4,-4,-4,-4,-4,0,0],
  [3,-2,-2,-2,-2,-2,-2,0],
  [7,-4,-4,-4,-4,-4,-4,-4],
  [11,-1,-1,-1,-1,-1,-1,-1],
  [10,-1,-1,-1,-1,-1,-1,0],
  [5,-1,0,0,0,0,0,0],
  [6,-1,-1,0,0,0,0,0],
  [7,-1,-1,-1,0,0,0,0],
  [8,-1,-1,-1,-1,0,0,0],
  [9,-1,-1,-1,-1,-1,0,0]
]
noncomputable def rowTableC10 : List (List Int) := [
  [5,-1,-1,-1,-1,-1,-1,-1],
  [9,-2,-2,-2,-2,-2,-2,0],
  [7,-2,-2,-2,-2,0,0,0],
  [4,-1,-1,-1,-1,-1,0,0],
  [5,-2,-2,0,0,0,0,0],
  [3,-1,-1,-1,-1,-1,-1,-1],
  [8,-3,-3,-3,-3,-3,-3,0],
  [7,-3,-3,-3,-3,-3,0,0],
  [4,-3,-3,0,0,0,0,0],
  [5,-3,-3,-3,0,0,0,0],
  [2,-1,-1,-1,-1,-1,-1,-1],
  [7,-4,-4,-4,-4,-4,-4,0],
  [5,-4,-4,-4,-4,0,0,0],
  [3,-2,-2,-2,-2,-2,0,0],
  [3,-4,-4,0,0,0,0,0],
  [1,-5,0,0,0,0,0,0],
  [2,-5,-5,0,0,0,0,0],
  [3,-5,-5,-5,0,0,0,0],
  [4,-5,-5,-5,-5,0,0,0],
  [1,-1,-1,-1,-1,-1,0,0]
]
noncomputable def rowTableC11 : List (List Int) := [
  [6,-5,-5,-5,-5,-5,-5,0],
  [7,-5,-5,-5,-5,-5,-5,-5]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6,rowTableC7,rowTableC8,rowTableC9,rowTableC10,rowTableC11].flatten
noncomputable def rows (i : ℕ) : Row 8 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [-127,-128,-129,-137,-136,-149,-148],
  scl [-127,-128,-129,-137,-136,-149,-168],
  scl [-127,-128,-129,-137,-136,-169,-168],
  scl [-127,-128,-129,-151,-150,-169,-168],
  scl [-140,-139,-138,-151,-150,-169,-168],
  scl [-141,-160,-179,-178,-177,-176,-175],
  scl [-127,-128,-129,-137,-136,-149,-194],
  scl [-127,-128,-129,-137,-150,-169,-194],
  scl [-141,-160,-179,-178,-177,-176,-201],
  scl [-127,-128,-129,-203,-204,-202,-201],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63]
]
noncomputable def baseTableC1 : List Clause := [
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-225,-226,-227,-228,-229],
  scl [-225,-226,-227,-228,-230],
  scl [-225,-226,-227,-228,-231],
  scl [-225,-226,-227,-228,-232],
  scl [-225,-226,-227,-228,-233],
  scl [-225,-226,-227,-228,-234],
  scl [-225,-226,-227,-228,-235],
  scl [-225,-226,-227,-228,-236],
  scl [-225,-226,-227,-228,-237],
  scl [-225,-226,-227,-228,-239],
  scl [-225,-226,-227,-228,-240],
  scl [-225,-226,-227,-228,-242]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-225,-226,-227,-228,-243],
  scl [-225,-226,-227,-229,-233],
  scl [-225,-226,-227,-230,-233],
  scl [-225,-226,-227,-230,-237],
  scl [-225,-226,-227,-230,-242],
  scl [-225,-226,-227,-231,-233],
  scl [-225,-226,-227,-231,-237],
  scl [-225,-226,-227,-231,-242],
  scl [-225,-226,-227,-232,-233],
  scl [-225,-226,-227,-232,-242],
  scl [-225,-226,-227,-233,-235],
  scl [-225,-226,-227,-233,-236],
  scl [-225,-226,-227,-233,-237],
  scl [-225,-226,-227,-233,-242],
  scl [-225,-226,-227,-233,-243],
  scl [-225,-226,-227,-242,-243],
  scl [-225,-226,-228,-233,-237],
  scl [-225,-226,-228,-233,-240],
  scl [-225,-226,-228,-237,-240],
  scl [-225,-227,-228,-229,-236]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-225,-227,-228,-229,-237],
  scl [-225,-227,-228,-230,-232],
  scl [-225,-227,-228,-230,-233],
  scl [-225,-227,-228,-230,-234],
  scl [-225,-227,-228,-230,-236],
  scl [-225,-227,-228,-230,-237],
  scl [-225,-227,-228,-230,-243],
  scl [-225,-227,-228,-231,-232],
  scl [-225,-227,-228,-231,-233],
  scl [-225,-227,-228,-231,-236],
  scl [-225,-227,-228,-231,-237],
  scl [-225,-227,-228,-231,-239],
  scl [-225,-227,-228,-231,-243],
  scl [-225,-227,-228,-232,-233],
  scl [-225,-227,-228,-232,-236],
  scl [-225,-227,-228,-232,-237],
  scl [-225,-227,-228,-232,-240],
  scl [-225,-227,-228,-232,-242],
  scl [-225,-227,-228,-232,-243],
  scl [-225,-227,-228,-233,-236]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-225,-227,-228,-233,-237],
  scl [-225,-227,-228,-233,-243],
  scl [-225,-227,-228,-234,-237],
  scl [-225,-227,-228,-236,-237],
  scl [-225,-227,-228,-236,-239],
  scl [-225,-227,-228,-236,-240],
  scl [-225,-227,-228,-236,-242],
  scl [-225,-227,-228,-237,-239],
  scl [-225,-227,-228,-237,-240],
  scl [-225,-227,-228,-237,-242],
  scl [-225,-227,-228,-237,-243],
  scl [-225,-227,-229,-230,-233],
  scl [-225,-227,-229,-231,-233],
  scl [-225,-227,-229,-232,-233],
  scl [-225,-227,-229,-233,-236],
  scl [-225,-227,-229,-233,-237],
  scl [-225,-227,-229,-233,-239],
  scl [-225,-227,-229,-233,-242],
  scl [-225,-227,-230,-231,-233],
  scl [-225,-227,-230,-232,-237]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-225,-227,-230,-232,-242],
  scl [-225,-227,-230,-233,-234],
  scl [-225,-227,-230,-233,-236],
  scl [-225,-227,-230,-233,-237],
  scl [-225,-227,-230,-234,-242],
  scl [-225,-227,-230,-242,-243],
  scl [-225,-227,-231,-232,-233],
  scl [-225,-227,-231,-233,-234],
  scl [-225,-227,-231,-233,-236],
  scl [-225,-227,-231,-233,-237],
  scl [-225,-227,-231,-233,-239],
  scl [-225,-227,-231,-233,-242],
  scl [-225,-227,-232,-233,-236],
  scl [-225,-227,-232,-233,-237],
  scl [-225,-227,-232,-233,-239],
  scl [-225,-227,-232,-233,-242],
  scl [-225,-227,-232,-236,-242],
  scl [-225,-227,-232,-242,-243],
  scl [-225,-227,-233,-234,-236],
  scl [-225,-227,-233,-234,-239]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-225,-227,-233,-236,-237],
  scl [-225,-227,-233,-236,-239],
  scl [-225,-227,-233,-236,-242],
  scl [-225,-227,-233,-237,-242],
  scl [-225,-227,-233,-239,-242],
  scl [-225,-227,-240,-242,-243],
  scl [-225,-228,-229,-237,-240],
  scl [-225,-228,-230,-237,-240],
  scl [-225,-228,-231,-233,-237],
  scl [-225,-228,-232,-233,-237],
  scl [-225,-228,-232,-237,-240],
  scl [-225,-228,-233,-236,-240],
  scl [-225,-228,-233,-236,-243],
  scl [-225,-228,-233,-237,-240],
  scl [-225,-228,-233,-237,-243],
  scl [-225,-228,-237,-240,-243],
  scl [-226,-227,-228,-229,-231],
  scl [-226,-227,-228,-229,-232],
  scl [-226,-227,-228,-229,-233],
  scl [-226,-227,-228,-229,-235]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-226,-227,-228,-229,-236],
  scl [-226,-227,-228,-229,-237],
  scl [-226,-227,-228,-229,-243],
  scl [-226,-227,-228,-230,-232],
  scl [-226,-227,-228,-230,-233],
  scl [-226,-227,-228,-230,-237],
  scl [-226,-227,-228,-230,-239],
  scl [-226,-227,-228,-230,-242],
  scl [-226,-227,-228,-231,-232],
  scl [-226,-227,-228,-231,-233],
  scl [-226,-227,-228,-231,-235],
  scl [-226,-227,-228,-231,-236],
  scl [-226,-227,-228,-231,-237],
  scl [-226,-227,-228,-231,-239],
  scl [-226,-227,-228,-231,-240],
  scl [-226,-227,-228,-231,-242],
  scl [-226,-227,-228,-231,-243],
  scl [-226,-227,-228,-232,-233],
  scl [-226,-227,-228,-232,-235],
  scl [-226,-227,-228,-232,-236]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-226,-227,-228,-232,-237],
  scl [-226,-227,-228,-232,-238],
  scl [-226,-227,-228,-232,-239],
  scl [-226,-227,-228,-232,-240],
  scl [-226,-227,-228,-232,-242],
  scl [-226,-227,-228,-232,-243],
  scl [-226,-227,-228,-233,-235],
  scl [-226,-227,-228,-233,-236],
  scl [-226,-227,-228,-233,-237],
  scl [-226,-227,-228,-233,-240],
  scl [-226,-227,-228,-233,-242],
  scl [-226,-227,-228,-233,-243],
  scl [-226,-227,-228,-234,-237],
  scl [-226,-227,-228,-235,-236],
  scl [-226,-227,-228,-235,-237],
  scl [-226,-227,-228,-235,-239],
  scl [-226,-227,-228,-235,-240],
  scl [-226,-227,-228,-236,-237],
  scl [-226,-227,-228,-236,-240],
  scl [-226,-227,-228,-236,-242]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-226,-227,-228,-236,-243],
  scl [-226,-227,-228,-237,-239],
  scl [-226,-227,-228,-237,-240],
  scl [-226,-227,-228,-237,-242],
  scl [-226,-227,-228,-239,-240],
  scl [-226,-227,-228,-240,-243],
  scl [-226,-227,-229,-231,-233],
  scl [-226,-227,-229,-232,-233],
  scl [-226,-227,-229,-233,-235],
  scl [-226,-227,-229,-233,-236],
  scl [-226,-227,-229,-233,-242],
  scl [-226,-227,-229,-233,-243],
  scl [-226,-227,-230,-231,-233],
  scl [-226,-227,-230,-232,-233],
  scl [-226,-227,-230,-233,-237],
  scl [-226,-227,-231,-232,-233],
  scl [-226,-227,-231,-232,-242],
  scl [-226,-227,-231,-233,-235],
  scl [-226,-227,-231,-233,-236],
  scl [-226,-227,-231,-233,-237]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-226,-227,-231,-233,-242],
  scl [-226,-227,-231,-233,-243],
  scl [-226,-227,-231,-235,-242],
  scl [-226,-227,-231,-242,-243],
  scl [-226,-227,-232,-233,-235],
  scl [-226,-227,-232,-233,-236],
  scl [-226,-227,-232,-233,-237],
  scl [-226,-227,-232,-233,-239],
  scl [-226,-227,-232,-233,-242],
  scl [-226,-227,-232,-233,-243],
  scl [-226,-227,-232,-236,-242],
  scl [-226,-227,-232,-242,-243],
  scl [-226,-227,-233,-235,-237],
  scl [-226,-227,-233,-235,-242],
  scl [-226,-227,-233,-236,-237],
  scl [-226,-227,-233,-236,-242],
  scl [-226,-227,-233,-239,-242],
  scl [-226,-228,-229,-233,-237],
  scl [-226,-228,-230,-233,-237],
  scl [-226,-228,-231,-233,-237]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-226,-228,-231,-237,-240],
  scl [-226,-228,-232,-233,-236],
  scl [-226,-228,-232,-233,-237],
  scl [-226,-228,-232,-237,-240],
  scl [-226,-228,-233,-236,-240],
  scl [-226,-228,-233,-237,-238],
  scl [-226,-228,-233,-237,-240],
  scl [-226,-228,-233,-240,-243],
  scl [-227,-228,-229,-231,-236],
  scl [-227,-228,-229,-232,-237],
  scl [-227,-228,-229,-233,-237],
  scl [-227,-228,-229,-236,-237],
  scl [-227,-228,-229,-236,-240],
  scl [-227,-228,-230,-232,-236],
  scl [-227,-228,-230,-232,-237],
  scl [-227,-228,-231,-232,-236],
  scl [-227,-228,-231,-232,-237],
  scl [-227,-228,-231,-233,-236],
  scl [-227,-228,-231,-233,-237],
  scl [-227,-228,-231,-233,-242]
]
noncomputable def baseTableC12 : List Clause := [
  scl [-227,-228,-231,-236,-237],
  scl [-227,-228,-231,-236,-239],
  scl [-227,-228,-231,-236,-240],
  scl [-227,-228,-232,-233,-236],
  scl [-227,-228,-232,-233,-237],
  scl [-227,-228,-232,-233,-239],
  scl [-227,-228,-232,-236,-237],
  scl [-227,-228,-232,-236,-239],
  scl [-227,-228,-232,-236,-240],
  scl [-227,-228,-232,-236,-242],
  scl [-227,-228,-232,-237,-240],
  scl [-227,-228,-232,-237,-242],
  scl [-227,-228,-233,-236,-237],
  scl [-227,-228,-233,-236,-239],
  scl [-227,-228,-233,-236,-240],
  scl [-227,-228,-233,-236,-242],
  scl [-227,-228,-233,-237,-239],
  scl [-227,-228,-233,-237,-240],
  scl [-227,-228,-233,-237,-242],
  scl [-227,-228,-233,-240,-243]
]
noncomputable def baseTableC13 : List Clause := [
  scl [-227,-228,-236,-237,-240],
  scl [-227,-228,-236,-237,-242],
  scl [-227,-228,-236,-240,-243],
  scl [-227,-229,-231,-233,-243],
  scl [-227,-229,-233,-239,-243],
  scl [-227,-231,-233,-236,-239],
  scl [-227,-231,-233,-236,-243],
  scl [-227,-231,-233,-239,-242],
  scl [-227,-232,-233,-236,-242],
  scl [-227,-232,-236,-239,-242],
  scl [-227,-232,-236,-242,-243],
  scl [-228,-229,-232,-237,-240],
  scl [-228,-229,-233,-237,-240],
  scl [-228,-229,-237,-240,-242],
  scl [-228,-231,-232,-233,-237],
  scl [-228,-231,-232,-237,-240],
  scl [-228,-231,-233,-236,-240],
  scl [-228,-231,-233,-237,-240],
  scl [-228,-232,-233,-236,-240],
  scl [-228,-232,-233,-237,-240]
]
noncomputable def baseTableC14 : List Clause := [
  scl [-228,-233,-237,-240,-242],
  scl [-228,-233,-237,-242,-243],
  scl [1],
  scl [7],
  scl [-12],
  scl [-19]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12,baseTableC13,baseTableC14].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [152,138], ⟨0, 0, [(138,-1),(152,1)]⟩),
  (scl [21,15], ⟨0, 0, [(15,-1),(21,1)]⟩),
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [22,7], ⟨0, 0, [(7,-1),(22,1)]⟩),
  (scl [34,31,7], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [1,28,7,-128], ⟨128, 1, [(1,1),(7,1),(28,1)]⟩),
  (scl [1,28,7,-129], ⟨129, 1, [(1,1),(7,2),(28,1)]⟩),
  (scl [28,7,-127], ⟨127, 1, [(7,1),(28,1)]⟩),
  (scl [128,1,7,-28], ⟨28, 1, [(1,-1),(7,-1),(128,1)]⟩),
  (scl [129,1,7,-28], ⟨28, 1, [(1,-1),(7,-2),(129,1)]⟩),
  (scl [51,21,7,-28], ⟨28, 1, [(7,-1),(21,1),(51,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [-60,1,34], ⟨60, 1, [(1,1),(34,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [-55,1,34,21], ⟨55, 1, [(1,-1),(21,1),(34,1)]⟩),
  (scl [16,7,-92], ⟨92, 1, [(7,1),(16,-1)]⟩),
  (scl [-59,1,37,16], ⟨59, 1, [(1,1),(16,-1),(37,1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩),
  (scl [38,7,-24], ⟨24, 1, [(7,1),(38,-1)]⟩),
  (scl [-75,47,1], ⟨75, 1, [(1,1),(47,-1)]⟩),
  (scl [128,130,1,-23], ⟨23, 1, [(1,1),(128,-2),(130,1)]⟩),
  (scl [-69,40,1], ⟨69, 1, [(1,1),(40,-1)]⟩),
  (scl [-58,1,32], ⟨58, 1, [(1,1),(32,-1)]⟩),
  (scl [128,1,32,16,7,-136], ⟨136, 1, [(1,-1),(7,1),(16,1),(32,1),(128,2)]⟩),
  (scl [-71,1,16], ⟨71, 1, [(1,1),(16,-1)]⟩),
  (scl [-44,128,1,16], ⟨44, 1, [(1,-1),(16,-1),(128,1)]⟩),
  (scl [128,1,32,7,-137], ⟨137, 1, [(1,-1),(7,1),(32,1),(128,2)]⟩),
  (scl [-12,128,1,37], ⟨12, 1, [(1,-1),(37,-1),(128,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [16,14], ⟨0, 0, [(14,-1),(16,1)]⟩),
  (scl [75,-47,1], ⟨47, 1, [(1,1),(75,-1)]⟩),
  (scl [-65,46,1,16], ⟨65, 1, [(1,-1),(16,1),(46,1)]⟩),
  (scl [-77,46,1], ⟨77, 1, [(1,1),(46,-1)]⟩),
  (scl [94,47,1,21,7], ⟨0, 0, [(47,-1),(94,1)]⟩),
  (scl [95,47,1,7], ⟨0, 0, [(47,-1),(95,1)]⟩),
  (scl [-78,47,44,1,21,16], ⟨78, 1, [(1,1),(16,-1),(21,1),(44,-1),(47,-1)]⟩),
  (scl [-70,47,1,21,16], ⟨70, 1, [(1,1),(16,-1),(21,1),(47,-1)]⟩),
  (scl [-85,47,1,16,7], ⟨85, 1, [(1,1),(7,1),(16,-1),(47,-1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [39,30,17,7], ⟨0, 0, [(7,1),(17,-1),(30,1),(39,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [34,30,17,7], ⟨0, 0, [(7,1),(17,-2),(30,1),(34,1)]⟩),
  (scl [127,49,17], ⟨0, 0, [(17,-1),(49,-1),(127,1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [17,14], ⟨0, 0, [(14,-1),(17,1)]⟩),
  (scl [47,27,13], ⟨0, 0, [(27,1),(47,1)]⟩),
  (scl [47,26,13], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [51,27,17,7], ⟨0, 0, [(7,1),(17,-1),(27,1),(51,-1)]⟩),
  (scl [37,30,7], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [49,24,17,13,7], ⟨0, 0, [(7,1),(13,1),(17,-1),(24,-1),(49,-1)]⟩),
  (scl [37,24,7], ⟨0, 0, [(7,1),(24,-1),(37,-1)]⟩),
  (scl [45,29,17,7], ⟨0, 0, [(7,1),(17,-1),(29,1),(45,-1)]⟩),
  (scl [44,29,13,7], ⟨0, 0, [(7,1),(13,-1),(29,1),(44,-1)]⟩),
  (scl [45,26,7], ⟨0, 0, [(7,1),(26,-1),(45,-1)]⟩),
  (scl [17,15], ⟨0, 0, [(15,-1),(17,1)]⟩),
  (scl [51,127,20], ⟨0, 0, [(20,-1),(51,-1),(127,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [49,29,17,13], ⟨0, 0, [(13,1),(17,-1),(29,1),(49,-1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [81,1,18], ⟨0, 0, [(1,1),(18,-1),(81,-1)]⟩),
  (scl [102,50,1,7], ⟨0, 0, [(50,-1),(102,1)]⟩),
  (scl [-67,48,1,16], ⟨67, 1, [(1,1),(16,-1),(48,1)]⟩),
  (scl [104,140,50,1,7], ⟨0, 0, [(1,-1),(7,-1),(50,1),(104,1),(140,1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [94,41,1,16,7], ⟨0, 0, [(41,-1),(94,1)]⟩),
  (scl [97,140,47,1,7], ⟨0, 0, [(1,-1),(7,-1),(47,1),(97,1),(140,1)]⟩),
  (scl [-70,41,1], ⟨70, 1, [(1,1),(41,-1)]⟩),
  (scl [-66,47,1,16], ⟨66, 1, [(1,-1),(16,1),(47,1)]⟩),
  (scl [74,105,41,1,16,7], ⟨0, 0, [(1,1),(7,-1),(41,-1),(74,1),(105,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [21,16,-126], ⟨126, 1, [(16,1),(21,-1)]⟩),
  (scl [140,42,21,16,7,-101], ⟨101, 1, [(7,1),(16,1),(21,1),(42,-1),(140,-1)]⟩),
  (scl [75,95,7], ⟨0, 0, [(75,1),(95,1)]⟩),
  (scl [95,41,21,16,7], ⟨0, 0, [(7,1),(21,-1),(41,-1),(95,1)]⟩),
  (scl [99,41,16,7], ⟨0, 0, [(16,1),(41,-1),(99,-1)]⟩),
  (scl [138,7,-139], ⟨139, 1, [(7,-1),(138,1)]⟩),
  (scl [80,103,7], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [80,102,7], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,104,140,7], ⟨0, 0, [(7,-1),(80,-1),(104,1),(140,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [105,20,7], ⟨0, 0, [(7,1),(20,-1),(105,-1)]⟩),
  (scl [75,96,7], ⟨0, 0, [(75,1),(96,-1)]⟩),
  (scl [66,-85,7], ⟨85, 1, [(7,1),(66,-1)]⟩),
  (scl [58,29,7], ⟨0, 0, [(29,1),(58,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [53,29,16,7], ⟨0, 0, [(16,-1),(29,1),(53,1)]⟩),
  (scl [59,29,16,7], ⟨0, 0, [(7,1),(16,-1),(29,1),(59,-1)]⟩),
  (scl [58,30,16,7], ⟨0, 0, [(30,1),(58,-1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [53,24,7], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [59,24,7], ⟨0, 0, [(7,1),(24,-1),(59,-1)]⟩),
  (scl [58,24,7], ⟨0, 0, [(7,1),(24,-1),(58,-1)]⟩),
  (scl [54,24,17,7], ⟨0, 0, [(7,1),(17,-1),(24,-1),(54,1)]⟩),
  (scl [60,25,7], ⟨0, 0, [(7,1),(25,-1),(60,-1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (scl [37,25,7], ⟨0, 0, [(7,1),(25,-1),(37,-1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [77,16,7,-89], ⟨89, 1, [(7,1),(16,-1),(77,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [127,49,7,-101], ⟨101, 1, [(7,1),(49,1),(127,-1)]⟩),
  (scl [80,127,84,-49,16,7], ⟨49, 1, [(7,-1),(16,1),(80,-1),(84,-1),(127,1)]⟩),
  (scl [80,127,96,-49,7], ⟨49, 1, [(7,-1),(80,-1),(96,1),(127,1)]⟩),
  (scl [74,95,7], ⟨0, 0, [(74,-1),(95,1)]⟩),
  (scl [74,127,94,50,7], ⟨0, 0, [(50,1),(74,-1),(94,1)]⟩),
  (scl [74,100,50,7], ⟨0, 0, [(50,1),(74,-1),(100,-1)]⟩),
  (scl [74,127,99,50,7], ⟨0, 0, [(50,1),(74,-1),(99,-1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [74,-84,16,7], ⟨84, 1, [(7,-1),(16,1),(74,1)]⟩),
  (scl [-74,96,7], ⟨74, 1, [(7,1),(96,-1)]⟩),
  (scl [45,25,7], ⟨0, 0, [(7,1),(25,-1),(45,-1)]⟩),
  (scl [52,23,7], ⟨0, 0, [(23,-1),(52,1)]⟩),
  (scl [58,23,7], ⟨0, 0, [(7,1),(23,-1),(58,-1)]⟩),
  (scl [60,73,13], ⟨0, 0, [(13,-1),(60,1),(73,1)]⟩),
  (scl [60,77,13], ⟨0, 0, [(60,1),(77,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [63,68,50,23,7], ⟨0, 0, [(23,-1),(50,1),(63,-1),(68,1)]⟩),
  (scl [44,24,7], ⟨0, 0, [(7,1),(24,-1),(44,-1)]⟩),
  (scl [50,27,17,7], ⟨0, 0, [(7,1),(17,-2),(27,1),(50,1)]⟩),
  (scl [52,24,7], ⟨0, 0, [(24,-1),(52,1)]⟩),
  (scl [64,24,7], ⟨0, 0, [(24,-1),(64,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [74,62,50,17,13], ⟨0, 0, [(13,1),(17,-1),(50,-1),(62,1),(74,1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [45,30,17,13], ⟨0, 0, [(13,1),(17,-1),(30,1),(45,-1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [34,29,17], ⟨0, 0, [(17,-1),(29,1),(34,1)]⟩),
  (scl [52,29], ⟨0, 0, [(29,1),(52,1)]⟩),
  (scl [60,72,29], ⟨0, 0, [(29,1),(60,-1),(72,1)]⟩),
  (scl [72,51,56], ⟨0, 0, [(51,-1),(56,1),(72,-1)]⟩),
  (scl [51,35,13], ⟨0, 0, [(13,1),(35,-1),(51,-1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [51,141,34,13,-20], ⟨20, 1, [(13,-1),(34,1),(51,-1),(141,1)]⟩),
  (scl [51,55,-61,17], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [60,39], ⟨0, 0, [(39,1),(60,-1)]⟩),
  (scl [51,26,17,7], ⟨0, 0, [(7,1),(26,-1),(51,-1)]⟩),
  (scl [51,30,18,13,7], ⟨0, 0, [(7,1),(18,-1),(30,1),(51,-1)]⟩),
  (scl [51,23,18,13,7], ⟨0, 0, [(7,1),(13,1),(18,-1),(23,-1),(51,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [51,29,18,13], ⟨0, 0, [(13,1),(18,-1),(29,1),(51,-1)]⟩),
  (scl [63,1,17], ⟨0, 0, [(1,-1),(17,1),(63,1)]⟩),
  (scl [51,26,13], ⟨0, 0, [(13,1),(26,-1),(51,-1)]⟩),
  (scl [76,50,1,34,13], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩),
  (scl [76,50,44,1,17], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩),
  (scl [60,1,24,17,7], ⟨0, 0, [(1,1),(7,1),(17,-1),(24,-1),(60,-1)]⟩),
  (scl [18,15], ⟨0, 0, [(15,-1),(18,1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [51,26,14], ⟨0, 0, [(14,1),(26,-1),(51,-1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [34,14], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [33,14], ⟨0, 0, [(14,-1),(33,1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [16,15], ⟨0, 0, [(15,-1),(16,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [51,18,14,-37], ⟨37, 1, [(14,-1),(18,1),(51,1)]⟩),
  (scl [76,1,18], ⟨0, 0, [(1,1),(18,-1),(76,-1)]⟩),
  (scl [73,128,14], ⟨0, 0, [(14,-3),(73,1),(128,1)]⟩),
  (scl [40,14], ⟨0, 0, [(14,-1),(40,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [8,7], ⟨0, 0, [(7,1),(8,-1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [60,45,1,13], ⟨0, 0, [(1,1),(13,-1),(45,1),(60,-1)]⟩),
  (scl [80,1,18], ⟨0, 0, [(1,1),(18,-1),(80,-1)]⟩),
  (scl [89,49,44,1,23,14,7], ⟨0, 0, [(1,1),(7,1),(14,-2),(89,-1)]⟩),
  (scl [90,49,44,1,23,14,7], ⟨0, 0, [(14,-1),(23,1),(44,2),(49,-1),(90,-3)]⟩),
  (scl [83,49,44,1,23,14,7], ⟨0, 0, [(1,1),(7,1),(14,-3),(83,1)]⟩),
  (scl [94,49,1,7], ⟨0, 0, [(49,1),(94,1)]⟩),
  (scl [99,49,1,7], ⟨0, 0, [(49,1),(99,-1)]⟩),
  (scl [-63,1,14], ⟨63, 1, [(1,1),(14,-1)]⟩),
  (scl [49,25,7], ⟨0, 0, [(7,1),(25,-1),(49,-1)]⟩),
  (scl [44,26,7], ⟨0, 0, [(7,1),(26,-1),(44,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [79,1,35,13], ⟨0, 0, [(1,1),(13,-1),(35,-1),(79,1)]⟩),
  (scl [79,1,18], ⟨0, 0, [(1,1),(18,-2),(79,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [70,1,14], ⟨0, 0, [(1,1),(14,-1),(70,-1)]⟩),
  (scl [20,15], ⟨0, 0, [(15,-1),(20,1)]⟩),
  (scl [42,39,21], ⟨0, 0, [(21,-1),(39,1),(42,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [32,30], ⟨0, 0, [(30,1),(32,1)]⟩),
  (scl [47,45,21], ⟨0, 0, [(21,-1),(45,1),(47,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [41,36,21], ⟨0, 0, [(36,1),(41,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩),
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [44,35,20], ⟨0, 0, [(20,1),(35,-1),(44,-1)]⟩),
  (scl [51,126,49,20,16], ⟨0, 0, [(16,1),(20,-1),(126,-1)]⟩),
  (scl [51,125,37,16], ⟨0, 0, [(37,-1),(51,1),(125,-1)]⟩),
  (scl [54,-61,47,21,16], ⟨61, 1, [(16,1),(21,-1),(47,1),(54,-1)]⟩),
  (scl [51,38,21,16], ⟨0, 0, [(16,1),(21,-1),(38,1),(51,-1)]⟩),
  (scl [47,34,21,16], ⟨0, 0, [(16,1),(21,-1),(34,-1),(47,1)]⟩),
  (scl [51,-12,33,21,16], ⟨12, 1, [(16,-1),(21,1),(33,1),(51,1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [46,36,21,16], ⟨0, 0, [(36,1),(46,1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [51,49,35,16], ⟨0, 0, [(16,1),(35,-1),(49,-1)]⟩),
  (scl [51,59,33,23,16,123], ⟨0, 0, [(23,1),(51,1),(123,-1)]⟩),
  (scl [51,124,23,16], ⟨0, 0, [(23,1),(51,1),(124,-1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [60,81,41,21], ⟨0, 0, [(21,-1),(41,1),(60,1),(81,-1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [92,49,44,37,23,14], ⟨0, 0, [(14,-1),(23,1),(92,-1)]⟩),
  (scl [49,44,37,14,-161], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [105,37,18,14,-28], ⟨28, 1, [(14,1),(18,-1),(37,1),(105,-1)]⟩),
  (scl [32,14], ⟨0, 0, [(14,-1),(32,1)]⟩),
  (scl [41,14], ⟨0, 0, [(14,-1),(41,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [46,14], ⟨0, 0, [(14,-1),(46,1)]⟩),
  (scl [51,44,21,13], ⟨0, 0, [(13,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [-8,44,28,13], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩),
  (scl [24,13,-28], ⟨28, 1, [(13,1),(24,-1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [76,103,44,37,23,17], ⟨0, 0, [(17,-1),(23,1),(37,1),(76,1),(103,-1)]⟩),
  (scl [51,49,1,20,-160], ⟨160, 1, [(1,2),(20,1),(49,1),(51,1)]⟩),
  (scl [-62,1,13], ⟨62, 1, [(1,1),(13,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [159,1,7], ⟨0, 0, [(1,1),(7,1),(159,-1)]⟩),
  (scl [76,97,7], ⟨0, 0, [(76,1),(97,-1)]⟩),
  (scl [76,105,42,1,37,17,13,7], ⟨0, 0, [(1,-1),(7,1),(76,1),(105,-1)]⟩),
  (scl [76,104,42,1,37,17,13,7], ⟨0, 0, [(1,-1),(7,1),(76,2),(104,-1)]⟩),
  (scl [76,102,141,37,17,13,7], ⟨0, 0, [(7,1),(17,-2),(76,1),(102,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [141,1,7,-179], ⟨179, 1, [(1,2),(7,2),(141,1)]⟩),
  (scl [141,1,20,13,7,-175], ⟨175, 1, [(1,2),(7,2),(13,2),(20,2),(141,1)]⟩),
  (scl [141,1,13,7,-177], ⟨177, 1, [(1,2),(7,2),(13,2),(141,1)]⟩),
  (scl [141,1,37,7,-178], ⟨178, 1, [(1,1),(7,1),(37,-1),(141,1)]⟩),
  (scl [141,1,37,17,7,-176], ⟨176, 1, [(1,1),(7,1),(17,1),(37,-1),(141,1)]⟩),
  (scl [102,1,37,20,17,13,7], ⟨0, 0, [(1,1),(7,1),(20,-3),(102,1)]⟩),
  (scl [76,51,1,37,17,13,-160], ⟨160, 1, [(1,3),(13,1),(17,-1),(37,1),(51,1),(76,-1)]⟩),
  (scl [76,51,1,17,13,7,-178], ⟨178, 1, [(1,2),(7,1),(13,1),(17,-1),(51,1),(76,-1)]⟩),
  (scl [76,51,1,37,17,13,7,-177], ⟨177, 1, [(1,3),(7,2),(13,3),(17,-1),(37,1),(51,1),(76,-1)]⟩),
  (scl [76,51,1,13,7,-176], ⟨176, 1, [(1,2),(7,1),(13,1),(51,1),(76,-1)]⟩),
  (scl [76,51,1,37,17,13,7,-175], ⟨175, 1, [(1,5),(7,2),(13,3),(17,-1),(37,1),(51,1),(76,-3)]⟩),
  (scl [76,51,1,37,17,13,-141], ⟨141, 1, [(1,1),(13,1),(17,-1),(37,1),(51,1),(76,-1)]⟩),
  (scl [51,104,1,37,13,7], ⟨0, 0, [(1,1),(7,1),(13,-2),(37,-1),(51,1),(104,-1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [38,17,13,-45], ⟨45, 1, [(13,1),(17,-1),(38,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [105,97,1,17], ⟨0, 0, [(1,1),(17,-1),(97,-1),(105,1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (scl [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (scl [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩),
  (scl [127,94,1,28,17], ⟨0, 0, [(1,1),(17,-4),(28,-1),(94,1),(127,2)]⟩),
  (scl [127,99,1,28,17], ⟨0, 0, [(1,1),(17,-3),(28,-1),(99,-1),(127,2)]⟩),
  (scl [51,103,1], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [127,1,-128], ⟨128, 1, [(1,1),(127,1)]⟩),
  (scl [51,127,120,13], ⟨0, 0, [(13,-1),(51,-1),(120,1),(127,1)]⟩),
  (scl [116,51,127,129], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [51,127,117,129], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [51,127,118,129], ⟨0, 0, [(51,2),(118,-2),(127,-3),(129,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [51,105,30,13], ⟨0, 0, [(30,1),(51,-1),(105,1)]⟩),
  (scl [127,81,95,28,17], ⟨0, 0, [(17,-3),(28,-1),(81,1),(95,1),(127,2)]⟩),
  (scl [71,57,51,127], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [94,37,23,17,13], ⟨0, 0, [(17,-2),(23,1),(37,1),(94,1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [51,105,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(105,-1)]⟩),
  (scl [103,42,37,23,17], ⟨0, 0, [(23,1),(37,1),(42,-1),(103,-1)]⟩),
  (scl [102,42,17,7], ⟨0, 0, [(7,1),(17,-1),(42,-1),(102,1)]⟩),
  (scl [70,17,7,-159], ⟨159, 1, [(7,1),(17,1),(70,1)]⟩),
  (scl [75,-61,42,13], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩),
  (scl [76,62,141,37,13,-42], ⟨42, 1, [(13,2),(37,1),(62,1),(76,-1),(141,-1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [44,27,20], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [-72,1,17], ⟨72, 1, [(1,1),(17,-1)]⟩),
  (scl [72,77,37,13], ⟨0, 0, [(72,1),(77,-1)]⟩),
  (scl [-55,47,1,13], ⟨55, 1, [(1,-1),(13,1),(47,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [104,20,7], ⟨0, 0, [(7,1),(20,-1),(104,-1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [46,25,13], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [70,51,-55,44,13], ⟨55, 1, [(13,1),(44,1),(51,-1),(70,-1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [51,27,13], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [66,47,1,13], ⟨0, 0, [(1,1),(13,-1),(47,-1),(66,1)]⟩),
  (scl [70,47,1,21,13], ⟨0, 0, [(1,1),(13,-1),(21,1),(47,-1),(70,-1)]⟩),
  (scl [127,69,1,13], ⟨0, 0, [(1,1),(13,-2),(69,-1),(127,1)]⟩),
  (scl [51,69,1,21,13], ⟨0, 0, [(1,1),(13,-2),(21,1),(51,1),(69,-1)]⟩),
  (scl [65,46,1,13], ⟨0, 0, [(1,1),(13,-1),(46,-1),(65,1)]⟩),
  (scl [66,46,1,21], ⟨0, 0, [(1,-1),(21,1),(46,1),(66,-1)]⟩),
  (scl [70,46,1], ⟨0, 0, [(1,-1),(46,1),(70,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [44,36,21], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [68,1,21], ⟨0, 0, [(1,-1),(21,1),(68,1)]⟩),
  (scl [77,41,1], ⟨0, 0, [(1,1),(41,-1),(77,-1)]⟩),
  (scl [74,45,1,21], ⟨0, 0, [(21,-1),(45,1),(74,1)]⟩),
  (scl [73,45,1], ⟨0, 0, [(45,1),(73,1)]⟩),
  (scl [73,42,1,21], ⟨0, 0, [(42,-1),(73,1)]⟩),
  (scl [74,41,1,21], ⟨0, 0, [(1,1),(21,-1),(41,-1),(74,1)]⟩),
  (scl [73,41,1], ⟨0, 0, [(41,-1),(73,1)]⟩),
  (scl [66,50,46,1,37,13], ⟨0, 0, [(1,-1),(46,1),(50,1),(66,-1)]⟩),
  (scl [46,36,13], ⟨0, 0, [(13,-1),(36,1),(46,1)]⟩),
  (scl [72,74,50,49,44,1], ⟨0, 0, [(50,-1),(72,1),(74,1)]⟩),
  (scl [68,50,49,44,1], ⟨0, 0, [(1,-1),(50,1),(68,1)]⟩),
  (scl [76,127,50,1,17,13], ⟨0, 0, [(1,-1),(13,-1),(50,1),(76,1),(127,1)]⟩),
  (scl [80,48,1], ⟨0, 0, [(48,1),(80,-1)]⟩),
  (scl [79,48,1], ⟨0, 0, [(48,1),(79,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [77,1,17], ⟨0, 0, [(1,1),(17,-1),(77,-1)]⟩),
  (scl [80,42,1,17], ⟨0, 0, [(1,1),(42,-1),(80,-1)]⟩),
  (scl [79,42,1,17], ⟨0, 0, [(1,1),(17,-1),(42,-1),(79,1)]⟩),
  (scl [85,100,44,21], ⟨0, 0, [(44,-1),(85,1),(100,-1)]⟩),
  (scl [88,44,1], ⟨0, 0, [(44,1),(88,-1)]⟩),
  (scl [82,44,1], ⟨0, 0, [(44,1),(82,1)]⟩),
  (scl [100,47,1,23,21,13], ⟨0, 0, [(1,1),(13,-2),(21,1),(23,1),(47,-1),(100,-1)]⟩),
  (scl [80,47,1,17,13], ⟨0, 0, [(1,1),(47,-1),(80,-1)]⟩),
  (scl [103,47,1,7], ⟨0, 0, [(1,1),(47,-1),(103,-1)]⟩),
  (scl [96,47,1], ⟨0, 0, [(1,1),(47,-1),(96,-1)]⟩),
  (scl [141,1,-160], ⟨160, 1, [(1,2),(141,1)]⟩),
  (scl [47,44,1,21,17,-160], ⟨160, 1, [(1,2),(17,1),(21,1),(44,1),(47,-1)]⟩),
  (scl [92,13,7], ⟨0, 0, [(7,1),(13,-1),(92,-1)]⟩),
  (scl [100,1,17,7], ⟨0, 0, [(1,1),(7,1),(17,-2),(100,-1)]⟩),
  (scl [98,47,7], ⟨0, 0, [(7,-1),(47,1),(98,1)]⟩),
  (scl [116,1,21,7], ⟨0, 0, [(21,-1),(116,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [117,1,21,7], ⟨0, 0, [(1,1),(21,-1),(117,-1)]⟩),
  (scl [118,1,21,7], ⟨0, 0, [(7,1),(21,-1),(118,-1)]⟩),
  (scl [120,21,13], ⟨0, 0, [(13,-1),(21,1),(120,1)]⟩),
  (scl [80,43,1,17], ⟨0, 0, [(1,1),(17,-1),(43,1),(80,-1)]⟩),
  (scl [74,43,1], ⟨0, 0, [(43,1),(74,1)]⟩),
  (scl [48,42,13], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  (scl [-56,48,1,13], ⟨56, 1, [(1,1),(13,-1),(48,1)]⟩),
  (scl [95,48,1], ⟨0, 0, [(48,1),(95,1)]⟩),
  (scl [122,141,50,13,179], ⟨0, 0, [(50,-2),(122,-2),(141,-3),(179,1)]⟩),
  (scl [141,50,13,123,179], ⟨0, 0, [(13,-1),(50,-2),(123,-2),(141,-2),(179,1)]⟩),
  (scl [95,50,1,17,7], ⟨0, 0, [(1,1),(7,1),(17,-2),(50,-1),(95,1)]⟩),
  (scl [98,50,23,17,13,7], ⟨0, 0, [(7,-1),(50,1),(98,1)]⟩),
  (scl [104,97,50,1,23,17,13], ⟨0, 0, [(97,1),(104,-1)]⟩),
  (scl [79,176,97,1,13,7], ⟨0, 0, [(1,-1),(7,-2),(13,-2),(79,1),(97,1),(176,1)]⟩),
  (scl [79,176,98,13,7], ⟨0, 0, [(7,-1),(79,1),(98,1)]⟩),
  (scl [79,176,95,141,1,13,7], ⟨0, 0, [(1,2),(7,4),(13,1),(79,-2),(95,2),(141,1),(176,-2)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [74,116,176,1,23,13,7], ⟨0, 0, [(7,1),(13,-1),(74,-1),(116,1)]⟩),
  (scl [74,176,117,1,23,13,7], ⟨0, 0, [(7,1),(74,-1),(117,-1)]⟩),
  (scl [74,176,118,141,1,23,13,7], ⟨0, 0, [(23,1),(74,-1),(118,-1)]⟩),
  (scl [74,176,119,141,1,23,13,7], ⟨0, 0, [(1,2),(74,1),(119,1),(141,1),(176,-1)]⟩),
  (scl [74,176,120,141,1,23,13,7], ⟨0, 0, [(1,2),(7,1),(74,1),(120,1),(176,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [74,80,17], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  (scl [87,20,7], ⟨0, 0, [(7,-1),(20,1),(87,1)]⟩),
  (scl [90,1,13,7], ⟨0, 0, [(1,1),(7,1),(13,-2),(90,-1)]⟩),
  (scl [102,1,35,17,7], ⟨0, 0, [(1,1),(7,1),(17,-2),(35,-1),(102,1)]⟩),
  (scl [105,35,28,13], ⟨0, 0, [(13,1),(28,-1),(35,-1),(105,-1)]⟩),
  (scl [48,26,13], ⟨0, 0, [(13,1),(26,-1),(48,-1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [127,103,129,48], ⟨0, 0, [(48,3),(103,-1),(127,-3),(129,1)]⟩),
  (scl [127,129,48,13,-201], ⟨201, 1, [(13,1),(48,-1),(127,1),(129,1)]⟩),
  (scl [127,120,129,48,17,13,-203], ⟨203, 1, [(13,1),(17,-1),(48,-1),(120,1),(127,1),(129,2)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [127,120,129,48,17,13,-202], ⟨202, 1, [(13,1),(17,1),(48,-1),(120,1),(127,1),(129,2)]⟩),
  (scl [129,13,-204], ⟨204, 1, [(13,1),(129,1)]⟩),
  (scl [127,118,129,48,17,13], ⟨0, 0, [(17,-1),(48,1),(118,-1),(127,-2),(129,1)]⟩),
  (scl [127,128,119,129,48,17,13], ⟨0, 0, [(48,1),(119,-1),(127,-1),(128,-1),(129,1)]⟩),
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [116,127,20,7], ⟨0, 0, [(7,1),(20,-3),(116,1),(127,1)]⟩),
  (scl [127,117,20,7], ⟨0, 0, [(7,1),(20,-2),(117,-1),(127,1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [80,55,13], ⟨0, 0, [(13,1),(55,-1),(80,-1)]⟩),
  (scl [98,21,7], ⟨0, 0, [(7,-1),(21,1),(98,1)]⟩),
  (scl [127,98,50,7], ⟨0, 0, [(7,-2),(50,1),(98,2),(127,1)]⟩),
  (scl [127,128,97,50,7], ⟨0, 0, [(7,-1),(50,1),(97,1),(127,2),(128,-1)]⟩),
  (scl [50,26,17], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [80,104,141,7], ⟨0, 0, [(7,1),(80,1),(104,-1),(141,-1)]⟩),
  (scl [124,141,50,13,7], ⟨0, 0, [(7,2),(13,1),(50,-2),(124,-2),(141,-1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [126,141,50,23,13,7], ⟨0, 0, [(13,-1),(50,1),(126,1)]⟩),
  (scl [65,55,50,23,7], ⟨0, 0, [(50,1),(55,-1),(65,1)]⟩),
  (scl [125,13,-21], ⟨21, 1, [(13,1),(125,-1)]⟩),
  (scl [71,55,47], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [35,20,13,-127], ⟨127, 1, [(13,1),(20,1),(35,-1)]⟩),
  (scl [51,-78,55,13], ⟨78, 1, [(13,1),(51,-1),(55,-1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [63,66,50], ⟨0, 0, [(50,-1),(63,1),(66,1)]⟩),
  (scl [60,75,50,13], ⟨0, 0, [(13,-1),(50,1),(60,-1),(75,1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [51,42,34,30,7], ⟨0, 0, [(30,1),(34,1),(42,-1),(51,-1)]⟩),
  (scl [55,20,13,7,-159], ⟨159, 1, [(7,1),(13,1),(20,1),(55,-1)]⟩),
  (scl [51,34,20,13,-141], ⟨141, 1, [(13,1),(20,1),(34,-1),(51,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [48,45,20,14], ⟨0, 0, [(14,-1),(20,1),(45,-1),(48,1)]⟩),
  (scl [93,49,42,23,20,14,7], ⟨0, 0, [(7,1),(14,-1),(93,-1)]⟩),
  (scl [41,26,7], ⟨0, 0, [(26,-1),(41,1)]⟩),
  (scl [127,102,20,7], ⟨0, 0, [(7,1),(20,-3),(102,1),(127,1)]⟩),
  (scl [42,24,20,7], ⟨0, 0, [(7,1),(20,-1),(24,-1),(42,1)]⟩),
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [62,65,49], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  (scl [72,62,49,24,7], ⟨0, 0, [(7,1),(24,-1),(49,-1),(62,-1),(72,1)]⟩),
  (scl [49,29,14,7], ⟨0, 0, [(7,1),(14,-1),(29,1),(49,-1)]⟩),
  (scl [49,31,7], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [49,29,20,7], ⟨0, 0, [(7,1),(20,-1),(29,1),(49,-1)]⟩),
  (scl [49,30,20,7], ⟨0, 0, [(7,1),(20,-1),(30,1),(49,-1)]⟩),
  (scl [51,102,7], ⟨0, 0, [(51,1),(102,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [121,51,49,23,20,16], ⟨0, 0, [(16,1),(20,-3),(23,1),(121,1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (scl [60,1,33], ⟨0, 0, [(1,-1),(33,1),(60,1)]⟩),
  (scl [44,36,20], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [102,43,1,17,7], ⟨0, 0, [(1,1),(7,1),(17,-3),(43,1),(102,1)]⟩),
  (scl [127,38,-13], ⟨13, 1, [(38,-1),(127,1)]⟩),
  (scl [160,1,-141], ⟨141, 1, [(1,-2),(160,1)]⟩),
  (scl [94,45,1,7], ⟨0, 0, [(45,1),(94,1)]⟩),
  (scl [102,45,1,20,17,7], ⟨0, 0, [(1,1),(7,1),(20,-3),(45,1),(102,1)]⟩),
  (scl [53,30], ⟨0, 0, [(30,1),(53,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (scl [64,1,39], ⟨0, 0, [(39,1),(64,1)]⟩),
  (scl [69,1,39], ⟨0, 0, [(39,1),(69,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [48,26,7], ⟨0, 0, [(7,1),(26,-1),(48,-1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [141,49,42,20,-17], ⟨17, 1, [(20,-1),(42,1),(49,-1),(141,1)]⟩),
  (scl [51,44,20,14], ⟨0, 0, [(14,-1),(20,1),(44,-1),(51,1)]⟩),
  (scl [69,45,1], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [84,44,1,20,7], ⟨0, 0, [(1,1),(7,1),(20,-3),(44,1),(84,1)]⟩),
  (scl [80,1,34,20,13], ⟨0, 0, [(1,1),(20,-1),(80,-1)]⟩),
  (scl [51,128,1,20], ⟨0, 0, [(1,-1),(20,-1),(51,-1),(128,1)]⟩),
  (scl [77,1,20], ⟨0, 0, [(1,1),(20,-1),(77,-1)]⟩),
  (scl [73,1,20], ⟨0, 0, [(1,1),(20,-2),(73,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [81,1,20], ⟨0, 0, [(1,1),(20,-1),(81,-1)]⟩),
  (scl [28,14,-25], ⟨25, 1, [(14,1),(28,-1)]⟩),
  (scl [60,100,24], ⟨0, 0, [(24,1),(60,1),(100,-1)]⟩),
  (scl [63,91,161,37,7], ⟨0, 0, [(7,1),(63,1),(91,-1),(161,-1)]⟩),
  (scl [63,86,161,44,20,14,7], ⟨0, 0, [(7,1),(14,1),(20,-1),(44,1),(63,1),(86,-1),(161,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [51,125,49,20,16], ⟨0, 0, [(16,1),(20,-1),(49,-1),(51,1),(125,-2)]⟩),
  (scl [51,122,49,20,16,178], ⟨0, 0, [(16,1),(20,-1),(122,-1)]⟩),
  (scl [104,1,20], ⟨0, 0, [(1,1),(20,-1),(104,-1)]⟩),
  (scl [102,44,1,20,16,7], ⟨0, 0, [(1,1),(7,1),(16,1),(20,-4),(44,1),(102,1)]⟩),
  (scl [102,41,1,20,16,7], ⟨0, 0, [(1,1),(7,1),(20,-3),(102,1)]⟩),
  (scl [103,1,20,7], ⟨0, 0, [(1,1),(7,1),(20,-2),(103,-1)]⟩),
  (scl [102,141,1,20], ⟨0, 0, [(1,1),(20,-2),(102,1)]⟩),
  (scl [67,1,35], ⟨0, 0, [(1,1),(35,-1),(67,-1)]⟩),
  (scl [57,127,65,21], ⟨0, 0, [(57,1),(65,1)]⟩),
  (scl [68,50,45,1], ⟨0, 0, [(1,-1),(45,1),(50,1),(68,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [72,45,1,23,13,7], ⟨0, 0, [(1,1),(7,-1),(13,-1),(23,1),(45,1),(72,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [83,41,1,7], ⟨0, 0, [(41,-1),(83,1)]⟩),
  (scl [89,41,1,7], ⟨0, 0, [(1,1),(41,-1),(89,-1)]⟩),
  (scl [74,82,50,41,1,7], ⟨0, 0, [(41,-1),(82,1)]⟩),
  (scl [74,87,1,23,13], ⟨0, 0, [(1,1),(13,-1),(23,-1),(74,1),(87,1)]⟩),
  (scl [74,93,50,41,1,23,13,7], ⟨0, 0, [(7,-1),(41,1),(93,1)]⟩),
  (scl [74,86,23,13], ⟨0, 0, [(23,-1),(74,1),(86,1)]⟩),
  (scl [74,88,50,41,1,7], ⟨0, 0, [(1,1),(41,-1),(88,-1)]⟩),
  (scl [74,85,50,41,1,23,13,7], ⟨0, 0, [(7,-1),(74,1),(85,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [104,50,44,1,23,13,7], ⟨0, 0, [(1,1),(7,1),(13,-1),(44,-1),(50,-1),(104,-1)]⟩),
  (scl [51,104,1,23,13], ⟨0, 0, [(1,1),(13,-2),(23,1),(51,1),(104,-1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [68,46,1,23,13,7], ⟨0, 0, [(1,-1),(46,1),(68,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [79,66,46,23,13,7], ⟨0, 0, [(46,1),(66,-1),(79,1)]⟩),
  (scl [74,80,49,23,13,7], ⟨0, 0, [(7,-1),(13,-1),(23,1),(49,1),(74,1),(80,1)]⟩),
  (scl [75,99,7], ⟨0, 0, [(75,1),(99,-1)]⟩),
  (scl [44,25,7], ⟨0, 0, [(7,1),(25,-1),(44,-1)]⟩),
  (scl [81,50,1], ⟨0, 0, [(1,-1),(50,1),(81,1)]⟩),
  (scl [74,50,1,34,30], ⟨0, 0, [(1,-1),(30,1),(34,1),(50,1),(74,-1)]⟩),
  (scl [50,26,13], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [67,1,-42], ⟨42, 1, [(1,1),(67,-1)]⟩),
  (scl [72,51,1,-42], ⟨42, 1, [(1,1),(51,-1),(72,-1)]⟩),
  (scl [72,127,128,46], ⟨0, 0, [(46,1),(72,2),(127,3),(128,-2)]⟩),
  (scl [127,66,128,50,46], ⟨0, 0, [(46,1),(50,1),(66,-1),(127,1),(128,-1)]⟩),
  (scl [127,68,128,50,46], ⟨0, 0, [(46,1),(50,1),(68,1),(128,-1)]⟩),
  (scl [60,94,13,7], ⟨0, 0, [(7,1),(13,-2),(60,1),(94,1)]⟩),
  (scl [70,75,21,13], ⟨0, 0, [(13,-1),(21,1),(70,-1),(75,1)]⟩),
  (scl [75,66,13], ⟨0, 0, [(13,-1),(66,1),(75,1)]⟩),
  (scl [89,34,7], ⟨0, 0, [(7,1),(34,-1),(89,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [60,99,13], ⟨0, 0, [(60,1),(99,-1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [97,55,34,17,7], ⟨0, 0, [(7,1),(17,-1),(34,1),(55,-1),(97,-1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [121,85,17,13], ⟨0, 0, [(13,-1),(85,1),(121,1)]⟩),
  (scl [60,141,44,1,13,-17], ⟨17, 1, [(1,1),(13,-1),(44,-1),(60,-1),(141,1)]⟩),
  (scl [60,71,47,21], ⟨0, 0, [(21,-1),(47,1),(60,1),(71,-1)]⟩),
  (scl [70,1,31,7], ⟨0, 0, [(31,1),(70,-1)]⟩),
  (scl [65,1,31,7], ⟨0, 0, [(31,1),(65,1)]⟩),
  (scl [54,65], ⟨0, 0, [(54,-1),(65,1)]⟩),
  (scl [71,54,46], ⟨0, 0, [(46,1),(54,-1),(71,-1)]⟩),
  (scl [73,1,17], ⟨0, 0, [(1,1),(17,-2),(73,1)]⟩),
  (scl [70,42,21], ⟨0, 0, [(21,1),(42,-1),(70,-1)]⟩),
  (scl [85,42,1,7], ⟨0, 0, [(1,1),(42,-1),(85,-1)]⟩),
  (scl [42,25,21,7], ⟨0, 0, [(7,1),(21,-1),(25,-1),(42,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [43,31,21,7], ⟨0, 0, [(7,1),(21,-1),(31,1),(43,-1)]⟩),
  (scl [43,27,7], ⟨0, 0, [(27,1),(43,-1)]⟩),
  (scl [43,26,7], ⟨0, 0, [(7,1),(26,-1),(43,-1)]⟩),
  (scl [66,1,26,7], ⟨0, 0, [(26,-1),(66,1)]⟩),
  (scl [66,43,1], ⟨0, 0, [(43,1),(66,1)]⟩),
  (scl [48,31,21,7], ⟨0, 0, [(7,1),(21,-1),(31,1),(48,-1)]⟩),
  (scl [-12,152,48,42,1,30,7], ⟨12, 1, [(1,-1),(7,-2),(30,-1),(42,-1),(48,-1),(152,1)]⟩),
  (scl [61,-12,1], ⟨12, 1, [(1,1),(61,-1)]⟩),
  (scl [52,1,30,7], ⟨0, 0, [(30,1),(52,1)]⟩),
  (scl [-81,1,21], ⟨81, 1, [(1,1),(21,-1)]⟩),
  (scl [-12,139,1,29,7], ⟨12, 1, [(1,-1),(7,-1),(29,-1),(139,1)]⟩),
  (scl [126,104,1,16,7], ⟨0, 0, [(7,1),(16,-1),(104,-1),(126,1)]⟩),
  (scl [-12,55,48,1,16], ⟨12, 1, [(1,1),(16,-1),(48,1),(55,1)]⟩),
  (scl [140,1,23,16,-150], ⟨150, 1, [(1,1),(16,1),(23,1),(140,2)]⟩),
  (scl [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (scl [71,1,-16], ⟨16, 1, [(1,1),(71,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [127,104,-80,7], ⟨80, 1, [(7,-1),(104,1),(127,1)]⟩),
  (scl [74,127,136,1,-148], ⟨148, 1, [(1,1),(74,1),(127,1),(136,1)]⟩),
  (scl [53,128,7,-136], ⟨136, 1, [(7,1),(53,1),(128,2)]⟩),
  (scl [51,104,1,7,-139], ⟨139, 1, [(1,2),(7,1),(51,1),(104,-1)]⟩),
  (scl [97,1,21,-101], ⟨101, 1, [(1,-1),(21,1),(97,1)]⟩),
  (scl [121,1,33,21,7], ⟨0, 0, [(21,-1),(121,1)]⟩),
  (scl [125,33,21], ⟨0, 0, [(21,-1),(33,1),(125,-1)]⟩),
  (scl [122,1,33,21,7], ⟨0, 0, [(1,1),(21,-1),(122,-1)]⟩),
  (scl [124,33,21,7], ⟨0, 0, [(7,1),(21,-1),(124,-1)]⟩),
  (scl [1,33,21,7,123], ⟨0, 0, [(7,1),(21,-1),(123,-1)]⟩),
  (scl [70,43,1,21], ⟨0, 0, [(43,1),(70,-1)]⟩),
  (scl [62,40,1,23,7], ⟨0, 0, [(1,-1),(40,1),(62,1)]⟩),
  (scl [59,40,1], ⟨0, 0, [(1,-1),(40,1),(59,1)]⟩),
  (scl [-67,45,1,21], ⟨67, 1, [(1,1),(21,-1),(45,1)]⟩),
  (scl [36,21,7,-31], ⟨31, 1, [(7,-1),(21,1),(36,1)]⟩),
  (scl [56,1,21,7,-25], ⟨25, 1, [(1,1),(7,1),(21,-1),(56,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [35,21,7,-25], ⟨25, 1, [(7,1),(21,-1),(35,1)]⟩),
  (scl [59,1,-33], ⟨33, 1, [(1,1),(59,-1)]⟩),
  (scl [-51,129,1,21,7], ⟨51, 1, [(1,-1),(7,-1),(21,-1),(129,1)]⟩),
  (scl [136,129,-58,16,7], ⟨58, 1, [(7,-1),(16,1),(129,2),(136,-1)]⟩),
  (scl [58,1,-32], ⟨32, 1, [(1,1),(58,-1)]⟩),
  (scl [75,1,21,16,-41], ⟨41, 1, [(1,1),(16,1),(21,-1),(75,-1)]⟩),
  (scl [44,1,16,-128], ⟨128, 1, [(1,1),(16,1),(44,1)]⟩),
  (scl [54,120,42,1], ⟨0, 0, [(42,-1),(54,1),(120,-1)]⟩),
  (scl [119,21,7], ⟨0, 0, [(7,1),(21,-1),(119,-1)]⟩),
  (scl [78,1,-19], ⟨19, 1, [(1,1),(78,-1)]⟩),
  (scl [-74,46,1,21], ⟨74, 1, [(1,-1),(21,1),(46,1)]⟩),
  (scl [-91,1,34,29], ⟨91, 1, [(1,1),(29,-1),(34,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [25,7,-39], ⟨39, 1, [(7,1),(25,-1)]⟩),
  (scl [51,1,21,-128], ⟨128, 1, [(1,1),(21,1),(51,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [77,1,-46], ⟨46, 1, [(1,1),(77,-1)]⟩),
  (scl [-70,49,1,16], ⟨70, 1, [(1,1),(16,-1),(49,1)]⟩),
  (scl [51,-78,49,1,21], ⟨78, 1, [(1,1),(21,-1),(49,1),(51,-1)]⟩),
  (scl [169,21,-168], ⟨168, 1, [(21,1),(169,1)]⟩),
  (scl [51,99,-73,129,1,21], ⟨73, 1, [(1,-1),(21,-1),(51,-1),(99,-1),(129,1)]⟩),
  (scl [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩),
  (scl [139,1,-140], ⟨140, 1, [(1,-1),(139,1)]⟩),
  (scl [100,45,1,16,7,-152], ⟨152, 1, [(1,2),(7,2),(16,1),(45,1),(100,-1)]⟩),
  (scl [101,7,-19], ⟨19, 1, [(7,1),(101,-1)]⟩),
  (scl [92,38,28], ⟨0, 0, [(28,-1),(38,1),(92,-1)]⟩),
  (scl [92,-61,1,37,28,16], ⟨61, 1, [(1,1),(16,-1),(28,-1),(37,1),(92,-1)]⟩),
  (scl [91,41,1,-28], ⟨28, 1, [(1,1),(41,-1),(91,-1)]⟩),
  (scl [100,92,120,41,1,37,21,16], ⟨0, 0, [(16,2),(21,-1),(37,-1),(41,-1),(92,1),(100,-1),(120,-1)]⟩),
  (scl [73,43,1,21,16], ⟨0, 0, [(43,1),(73,1)]⟩),
  (scl [57,46,1,29,21,16,7], ⟨0, 0, [(1,-1),(29,1),(46,1),(57,1)]⟩),
  (scl [120,1,23,21,7,-128], ⟨128, 1, [(1,1),(7,1),(21,1),(23,-1),(120,1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [100,41,1,16,7,-138], ⟨138, 1, [(1,2),(7,2),(16,1),(41,-1),(100,-1)]⟩),
  (scl [100,41,1,33,21,16,7,-168], ⟨168, 1, [(1,4),(7,4),(16,2),(21,1),(33,1),(41,-2),(100,-3)]⟩),
  (scl [100,41,1,33,16,7,-169], ⟨169, 1, [(1,4),(7,4),(16,2),(33,1),(41,-2),(100,-3)]⟩),
  (scl [100,120,41,1,32,21,16,7], ⟨0, 0, [(16,1),(21,-1),(32,1),(41,-1),(100,-1),(120,-1)]⟩),
  (scl [138,178], ⟨0, 0, [(138,1),(178,-1)]⟩),
  (scl [73,1,34,16], ⟨0, 0, [(34,-1),(73,1)]⟩),
  (scl [55,46,1,21,16], ⟨0, 0, [(1,-1),(21,1),(46,1),(55,-1)]⟩),
  (scl [128,120,1,21,16,-33], ⟨33, 1, [(1,1),(16,1),(21,1),(120,1),(128,-1)]⟩),
  (scl [52,128,46,1,21,16,7,-168], ⟨168, 1, [(1,-1),(7,1),(16,1),(21,1),(46,1),(52,1),(128,3)]⟩),
  (scl [52,128,46,1,16,7,-169], ⟨169, 1, [(1,-1),(7,1),(16,1),(46,1),(52,1),(128,3)]⟩),
  (scl [52,128,16,7,-150], ⟨150, 1, [(7,1),(16,1),(52,1),(128,2)]⟩),
  (scl [73,58,128,16,7,-169], ⟨169, 1, [(7,1),(16,1),(58,-1),(73,1),(128,3)]⟩),
  (scl [99,47,21,7], ⟨0, 0, [(21,1),(47,-1),(99,-1)]⟩),
  (scl [127,47,21,7,-101], ⟨101, 1, [(7,1),(21,1),(47,-1),(127,-1)]⟩),
  (scl [60,67,24,21,16,7,-140], ⟨140, 1, [(7,1),(16,1),(21,1),(24,-1),(60,-1),(67,1)]⟩),
  (scl [41,27,21], ⟨0, 0, [(27,1),(41,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [46,25,16], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [47,25,21,16], ⟨0, 0, [(16,1),(21,-1),(25,-1),(47,1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [139,7,-138], ⟨138, 1, [(7,1),(139,1)]⟩),
  (scl [72,62,46,23,7], ⟨0, 0, [(23,-1),(46,1),(62,-1),(72,1)]⟩),
  (scl [44,16,7,-28], ⟨28, 1, [(7,-1),(16,1),(44,1)]⟩),
  (scl [70,62,41,16], ⟨0, 0, [(16,1),(41,-1),(62,1),(70,-1)]⟩),
  (scl [176,21,-201], ⟨201, 1, [(21,1),(176,1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [128,120,21,7,-130], ⟨130, 1, [(7,1),(21,1),(120,1),(128,1)]⟩),
  (scl [-71,47,41,1,21], ⟨71, 1, [(1,1),(21,-1),(41,-1),(47,1)]⟩),
  (scl [44,29,14,7], ⟨0, 0, [(7,1),(14,-1),(29,1),(44,-1)]⟩),
  (scl [48,44,21,14], ⟨0, 0, [(14,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,47,14], ⟨0, 0, [(14,-1),(47,1),(51,1)]⟩),
  (scl [121,127,137,40,21], ⟨0, 0, [(21,-1),(40,1),(121,1),(127,1),(137,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [125,127,40,21], ⟨0, 0, [(21,-2),(40,1),(125,-2),(127,1)]⟩),
  (scl [127,69,122,40,21,7], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (scl [161,140], ⟨0, 0, [(140,3),(161,-1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [24,7,-38], ⟨38, 1, [(7,1),(24,-1)]⟩),
  (scl [92,48,21,7,-45], ⟨45, 1, [(7,-1),(21,1),(48,1),(92,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [49,36,21], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [124,69,137,21], ⟨0, 0, [(21,-5),(69,-5),(124,-5),(137,1)]⟩),
  (scl [128,7,-129], ⟨129, 1, [(7,1),(128,1)]⟩),
  (scl [128,40,21,7,123], ⟨0, 0, [(21,-1),(40,1),(123,-1)]⟩),
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [75,-49,1,21], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  (scl [37,26,21], ⟨0, 0, [(21,1),(26,-1),(37,-1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [128,44,1,33,-37], ⟨37, 1, [(1,-1),(33,-1),(44,-1),(128,1)]⟩),
  (scl [40,25], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,31], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [94,48,1,21,7], ⟨0, 0, [(48,1),(94,1)]⟩),
  (scl [99,48,1,21,7], ⟨0, 0, [(48,1),(99,-1)]⟩),
  (scl [127,44,1,32,7,-136], ⟨136, 1, [(1,1),(7,1),(32,1),(44,-1),(127,3)]⟩),
  (scl [32,26,21,7], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [126,-70,49,1,21], ⟨70, 1, [(1,1),(21,-1),(49,1),(126,-1)]⟩),
  (scl [74,1,21,-46], ⟨46, 1, [(1,1),(21,-1),(74,1)]⟩),
  (scl [-44,126,128,1,21], ⟨44, 1, [(1,-1),(21,-1),(126,-1),(128,1)]⟩),
  (scl [81,1,-21], ⟨21, 1, [(1,1),(81,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [126,127,50,16], ⟨0, 0, [(16,-1),(50,1),(126,1)]⟩),
  (scl [75,105,-70,16,7], ⟨70, 1, [(7,1),(16,-1),(75,1),(105,-1)]⟩),
  (scl [103,50,7], ⟨0, 0, [(7,1),(50,-1),(103,-1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [99,46,7], ⟨0, 0, [(7,1),(46,-1),(99,-1)]⟩),
  (scl [94,46,7], ⟨0, 0, [(46,-1),(94,1)]⟩),
  (scl [51,91,-66,7], ⟨66, 1, [(7,1),(51,-1),(91,-1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [59,44,33,23,7,-129], ⟨129, 1, [(7,2),(23,-1),(33,2),(44,1),(59,1)]⟩),
  (scl [23,7,-37], ⟨37, 1, [(7,1),(23,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [104,50,1,29], ⟨0, 0, [(1,-1),(29,1),(50,1),(104,1)]⟩),
  (scl [80,127,128,151,16,123], ⟨0, 0, [(80,1),(123,-1),(127,-1),(128,-1),(151,1)]⟩),
  (scl [80,124,128,151,16], ⟨0, 0, [(80,1),(124,-1),(128,-2),(151,1)]⟩),
  (scl [80,122,128,151,16], ⟨0, 0, [(80,1),(122,-1),(128,-1),(151,1)]⟩),
  (scl [80,121,128,151,16], ⟨0, 0, [(80,1),(121,1),(128,-1),(151,1)]⟩),
  (scl [80,125,128,151,129,16], ⟨0, 0, [(80,1),(125,-1),(128,-1),(129,-1),(151,1)]⟩),
  (scl [80,125,127,128,32,16], ⟨0, 0, [(16,1),(32,1),(80,1),(125,-1),(128,-1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [80,105,1,7], ⟨0, 0, [(1,1),(7,-1),(80,-1),(105,1)]⟩),
  (scl [-91,84,50], ⟨91, 1, [(50,1),(84,-1)]⟩),
  (scl [128,1,-127], ⟨127, 1, [(1,-1),(128,1)]⟩),
  (scl [80,127,136,1,123], ⟨0, 0, [(1,-1),(80,4),(123,-4),(127,-5),(136,1)]⟩),
  (scl [80,127,122,136,1], ⟨0, 0, [(80,1),(122,-1)]⟩),
  (scl [80,121,127,136,1], ⟨0, 0, [(1,-1),(80,1),(121,1),(127,-1),(136,1)]⟩),
  (scl [140,1,23,-151], ⟨151, 1, [(1,1),(23,1),(140,2)]⟩),
  (scl [140,44,1,7,-90], ⟨90, 1, [(1,1),(7,1),(44,1),(140,-1)]⟩),
  (scl [53,104,50,44,37,7], ⟨0, 0, [(7,-1),(37,1),(44,1),(50,1),(53,1),(104,1)]⟩),
  (scl [127,69,137,1,-150], ⟨150, 1, [(1,1),(69,-1),(127,1),(137,1)]⟩),
  (scl [70,54,-12], ⟨12, 1, [(54,1),(70,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [50,15], ⟨0, 0, [(15,-1),(50,1)]⟩),
  (scl [49,30,14,7], ⟨0, 0, [(7,1),(14,-1),(30,1),(49,-1)]⟩),
  (scl [-44,127,65,46,1], ⟨44, 1, [(1,-1),(46,1),(65,-1),(127,1)]⟩),
  (scl [127,136,46,-149], ⟨149, 1, [(46,1),(127,1),(136,1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [127,136,50,46,-168], ⟨168, 1, [(46,1),(50,1),(127,2),(136,1)]⟩),
  (scl [46,15], ⟨0, 0, [(15,-1),(46,1)]⟩),
  (scl [47,15], ⟨0, 0, [(15,-1),(47,1)]⟩),
  (scl [75,62,51,49,37], ⟨0, 0, [(37,-1),(49,1),(51,1),(62,1),(75,-1)]⟩),
  (scl [66,37,15], ⟨0, 0, [(15,-1),(66,1)]⟩),
  (scl [51,49,32,15], ⟨0, 0, [(15,-1),(32,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [74,51,14], ⟨0, 0, [(14,-1),(51,1),(74,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [75,36], ⟨0, 0, [(36,1),(75,-1)]⟩),
  (scl [46,36,16], ⟨0, 0, [(36,1),(46,1)]⟩),
  (scl [100,46,1,7,-127], ⟨127, 1, [(1,1),(7,1),(46,-1),(100,-1)]⟩),
  (scl [98,50,46,7], ⟨0, 0, [(7,-1),(46,1),(50,1),(98,1)]⟩),
  (scl [95,50,46,1,7,-128], ⟨128, 1, [(1,2),(7,1),(46,-1),(50,-1),(95,1)]⟩),
  (scl [97,50,46,1,7], ⟨0, 0, [(1,-1),(7,-1),(46,1),(50,1),(97,1)]⟩),
  (scl [74,50,46,1], ⟨0, 0, [(1,-1),(46,1),(50,1),(74,-1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  (scl [80,127,-50,128], ⟨50, 1, [(80,-1),(127,-1),(128,1)]⟩),
  (scl [48,45,21,17], ⟨0, 0, [(17,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [48,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [40,34], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [51,44,33,21,7,-23], ⟨23, 1, [(7,1),(21,-1),(33,1),(44,1),(51,-1)]⟩),
  (scl [63,66,161,37,21], ⟨0, 0, [(21,-1),(63,1),(66,1)]⟩),
  (scl [25,14,-28], ⟨28, 1, [(14,1),(25,-1)]⟩),
  (scl [34,24,7,-19], ⟨19, 1, [(7,1),(24,-1),(34,1)]⟩),
  (scl [126,33,29,21,7], ⟨0, 0, [(21,-1),(29,1),(33,1),(126,-1)]⟩),
  (scl [73,48,21], ⟨0, 0, [(48,1),(73,1)]⟩),
  (scl [48,42,14], ⟨0, 0, [(14,-1),(42,1),(48,1)]⟩),
  (scl [35,15], ⟨0, 0, [(15,-1),(35,1)]⟩),
  (scl [42,15], ⟨0, 0, [(15,-1),(42,1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [41,15], ⟨0, 0, [(15,-1),(41,1)]⟩),
  (scl [34,15], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [74,141,50,49,1], ⟨0, 0, [(1,1),(49,1),(50,-1),(74,1),(141,-1)]⟩),
  (scl [76,141,50,49,1], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [51,42,14], ⟨0, 0, [(14,-1),(42,1),(51,1)]⟩),
  (scl [74,50,41,1,16,-128], ⟨128, 1, [(1,2),(16,1),(41,-1),(50,-1),(74,1)]⟩),
  (scl [66,47,1,17], ⟨0, 0, [(1,1),(17,-1),(47,-1),(66,1)]⟩),
  (scl [33,15], ⟨0, 0, [(15,-1),(33,1)]⟩),
  (scl [46,27,16], ⟨0, 0, [(27,1),(46,1)]⟩),
  (scl [49,26,16], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [46,26,16], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [128,137,129,-53,16], ⟨53, 1, [(16,1),(128,-1),(129,-1),(137,1)]⟩),
  (scl [70,74,80,1,16,-127], ⟨127, 1, [(1,-1),(16,1),(70,1),(74,1),(80,1)]⟩),
  (scl [74,1,15], ⟨0, 0, [(1,1),(15,-2),(74,1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  (scl [74,80,14], ⟨0, 0, [(14,-1),(74,1),(80,1)]⟩),
  (scl [79,127,149,1,-194], ⟨194, 1, [(1,1),(79,1),(127,1),(149,1)]⟩),
  (scl [127,102,129,47], ⟨0, 0, [(47,-1),(102,1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [104,97,50,41,1,16,7], ⟨0, 0, [(97,1),(104,-1)]⟩),
  (scl [104,95,41,16], ⟨0, 0, [(41,-1),(95,1),(104,1)]⟩),
  (scl [98,50,41,16,7], ⟨0, 0, [(7,-1),(50,1),(98,1)]⟩),
  (scl [57,127,50,46,1,16], ⟨0, 0, [(1,-1),(46,1),(50,1),(57,1)]⟩),
  (scl [127,55,50,46,1,16], ⟨0, 0, [(1,-1),(46,1),(50,1),(55,-1)]⟩),
  (scl [51,105,1,7,178], ⟨0, 0, [(1,1),(7,2),(51,1),(105,-1),(178,-1)]⟩),
  (scl [105,50,7], ⟨0, 0, [(7,-1),(50,1),(105,1)]⟩),
  (scl [76,51,105,49,1,7], ⟨0, 0, [(1,-1),(7,1),(76,1),(105,-1)]⟩),
  (scl [51,122,140,1,33,7], ⟨0, 0, [(33,1),(51,1),(122,-1),(140,1)]⟩),
  (scl [121,51,140,1,33,7], ⟨0, 0, [(33,1),(51,1),(121,1),(140,1)]⟩),
  (scl [56,50,49,40,1,23,7], ⟨0, 0, [(1,-1),(40,1),(50,1),(56,1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  (scl [57,50,49,40,1,23,7], ⟨0, 0, [(1,-1),(40,1),(50,1),(57,1)]⟩),
  (scl [60,49,40,1,23,7], ⟨0, 0, [(1,-1),(40,1),(60,1)]⟩),
  (scl [63,49,40,1,23,7], ⟨0, 0, [(1,-1),(40,1),(63,1)]⟩),
  (scl [74,54,50,49,40,1,23,7], ⟨0, 0, [(40,1),(50,-1),(54,-1),(74,1)]⟩),
  (scl [55,50,49,40,1,23,7], ⟨0, 0, [(1,-1),(40,1),(50,1),(55,-1)]⟩),
  (scl [53,124,50,1,7], ⟨0, 0, [(50,-1),(53,1),(124,-1)]⟩),
  (scl [53,40,1,23,7,-129], ⟨129, 1, [(1,2),(7,2),(23,-1),(40,-1),(53,1)]⟩),
  (scl [50,49,40,26,7], ⟨0, 0, [(26,-1),(40,1),(50,1)]⟩),
  (scl [57,50,49,44,1], ⟨0, 0, [(1,-1),(50,1),(57,1)]⟩),
  (scl [70,55,50,49,44,1,23,7], ⟨0, 0, [(50,1),(55,-1),(70,-1)]⟩),
  (scl [127,137,50,46,40,-194], ⟨194, 1, [(40,1),(46,1),(50,1),(127,3),(137,1)]⟩),
  (scl [127,137,46,40,-169], ⟨169, 1, [(40,1),(46,1),(127,2),(137,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,1)]⟩),
  (scl [51,40,15], ⟨0, 0, [(15,-1),(40,1)]⟩),
  (scl [51,53,49,15], ⟨0, 0, [(15,-1),(53,1)]⟩),
  (scl [51,56,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(56,-1)]⟩)
]
noncomputable def conflictTableC49 : List (Clause × Conflict) := [
  (scl [51,65,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-2),(65,1)]⟩),
  (scl [63,51,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(63,-1)]⟩),
  (scl [51,54,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-2),(54,1)]⟩),
  (scl [62,51,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(62,-1)]⟩),
  (scl [60,51,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(60,-1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [65,14], ⟨0, 0, [(14,-1),(65,1)]⟩),
  (scl [50,26,14], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩),
  (scl [99,45,1,16,7], ⟨0, 0, [(45,1),(99,-1)]⟩),
  (scl [74,104,45,16,7], ⟨0, 0, [(7,-1),(45,1),(74,1),(104,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48,conflictTableC49].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-22],[284,292]),
  (scl [-34,-31],[284,293]),
  (scl [-28,128],[283,284,294]),
  (scl [-28,129],[283,284,295]),
  (scl [-28,127],[284,296]),
  (scl [-128,28],[283,284,297]),
  (scl [-129,28],[283,284,298]),
  (scl [-51,-21,28],[284,299]),
  (scl [60,-34],[283,302]),
  (scl [55,-34,-21],[283,303]),
  (scl [-16,92],[284,304]),
  (scl [59,-37,-16],[283,305]),
  (scl [-38,24],[284,308]),
  (scl [75,-47],[283,309]),
  (scl [-128,-130,23],[283,310]),
  (scl [69,-40],[283,311]),
  (scl [58,-32],[283,312]),
  (scl [-128,-32,-16,136],[283,284,313]),
  (scl [71,-16],[283,314]),
  (scl [44,-128,-16],[283,315]),
  (scl [-128,-32,137],[283,284,316]),
  (scl [-128,-37],[285,283,317]),
  (scl [-75,47],[283,325]),
  (scl [65,-46,-16],[283,326]),
  (scl [77,-46],[283,327]),
  (scl [-94,-47,-21],[283,284,328]),
  (scl [-95,-47],[283,284,329]),
  (scl [78,-47,-44,-21,-16],[283,330])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [70,-47,-21,-16],[283,331]),
  (scl [85,-47,-16],[283,284,332]),
  (scl [-39,-30,-17],[284,334]),
  (scl [-34,-30,-17],[284,335]),
  (scl [-51,-27,-17],[284,342]),
  (scl [-37,-30],[284,343]),
  (scl [-49,-24,-17,-13],[284,344]),
  (scl [-37,-24],[284,345]),
  (scl [-45,-29,-17],[284,346]),
  (scl [-44,-29,-13],[284,347]),
  (scl [-45,-26],[284,348]),
  (scl [-81,-18],[283,354]),
  (scl [-102,-50],[283,284,355]),
  (scl [67,-48,-16],[283,356]),
  (scl [-104,-140,-50],[283,284,357]),
  (scl [-94,-41,-16],[283,284,362]),
  (scl [-97,-140,-47],[283,284,363]),
  (scl [70,-41],[283,364]),
  (scl [66,-47,-16],[283,365]),
  (scl [-74,-105,-41,-16],[283,284,366]),
  (scl [-140,-42,-21,-16,101],[284,370]),
  (scl [-75,-95],[284,371]),
  (scl [-95,-41,-21,-16],[284,372]),
  (scl [-99,-41,-16],[284,373]),
  (scl [-138,139],[284,374]),
  (scl [-80,-103],[284,375]),
  (scl [-80,-102],[284,376]),
  (scl [-80,-104,-140],[284,377])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-105,-20],[284,379]),
  (scl [-75,-96],[284,380]),
  (scl [-66,85],[284,381]),
  (scl [-58,-29],[284,382]),
  (scl [-53,-29,-16],[284,383]),
  (scl [-59,-29,-16],[284,384]),
  (scl [-58,-30,-16],[284,385]),
  (scl [-53,-24],[284,387]),
  (scl [-59,-24],[284,388]),
  (scl [-58,-24],[284,389]),
  (scl [-54,-24,-17],[284,390]),
  (scl [-60,-25],[284,391]),
  (scl [-37,-25],[284,396]),
  (scl [-77,-16,89],[284,398]),
  (scl [-127,-49,101],[284,399]),
  (scl [-80,-127,-84,49,-16],[284,400]),
  (scl [-80,-127,-96,49],[284,401]),
  (scl [-74,-95],[284,402]),
  (scl [-74,-127,-94,-50],[284,403]),
  (scl [-74,-100,-50],[284,404]),
  (scl [-74,-127,-99,-50],[284,405]),
  (scl [-74,84,-16],[284,408]),
  (scl [74,-96],[284,409]),
  (scl [-45,-25],[284,410]),
  (scl [-52,-23],[284,411]),
  (scl [-58,-23],[284,412]),
  (scl [-63,-68,-50,-23],[284,415]),
  (scl [-44,-24],[284,416])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-50,-27,-17],[284,417]),
  (scl [-52,-24],[284,418]),
  (scl [-64,-24],[284,419]),
  (scl [-51,-26,-17],[284,443]),
  (scl [-51,-30,-18,-13],[284,444]),
  (scl [-51,-23,-18,-13],[284,445]),
  (scl [-63,-17],[283,450]),
  (scl [-76,-50,-34,-13],[283,452]),
  (scl [-76,-50,-44,-17],[283,453]),
  (scl [-60,-24,-17],[283,284,454]),
  (scl [-76,-18],[283,470]),
  (scl [-8],[284,479]),
  (scl [-60,-45,-13],[283,481]),
  (scl [-80,-18],[283,482]),
  (scl [-89,-49,-44,-23,-14],[283,284,483]),
  (scl [-90,-49,-44,-23,-14],[283,284,484]),
  (scl [-83,-49,-44,-23,-14],[283,284,485]),
  (scl [-94,-49],[283,284,486]),
  (scl [-99,-49],[283,284,487]),
  (scl [63,-14],[283,488]),
  (scl [-49,-25],[284,489]),
  (scl [-44,-26],[284,490]),
  (scl [-79,-35,-13],[283,493]),
  (scl [-79,-18],[283,494]),
  (scl [-70,-14],[283,496]),
  (scl [-51,-33,-21,-16],[285,525]),
  (scl [-44,-28,-13],[1178,547]),
  (scl [-51,-49,-20,160],[283,551])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [62,-13],[283,552]),
  (scl [-159],[283,284,554]),
  (scl [-76,-97],[284,555]),
  (scl [-76,-105,-42,-37,-17,-13],[283,284,556]),
  (scl [-76,-104,-42,-37,-17,-13],[283,284,557]),
  (scl [-76,-102,-141,-37,-17,-13],[284,558]),
  (scl [-141,179],[283,284,559]),
  (scl [-141,-20,-13,175],[283,284,560]),
  (scl [-141,-13,177],[283,284,561]),
  (scl [-141,-37,178],[283,284,562]),
  (scl [-141,-37,-17,176],[283,284,563]),
  (scl [-102,-37,-20,-17,-13],[283,284,564]),
  (scl [-76,-51,-37,-17,-13,160],[283,565]),
  (scl [-76,-51,-17,-13,178],[283,284,566]),
  (scl [-76,-51,-37,-17,-13,177],[283,284,567]),
  (scl [-76,-51,-13,176],[283,284,568]),
  (scl [-76,-51,-37,-17,-13,175],[283,284,569]),
  (scl [-76,-51,-37,-17,-13,141],[283,570]),
  (scl [-51,-104,-37,-13],[283,284,571]),
  (scl [-105,-97,-17],[283,576]),
  (scl [-127,-94,-28,-17],[283,583]),
  (scl [-127,-99,-28,-17],[283,584]),
  (scl [-51,-103],[283,585]),
  (scl [-127,128],[283,586]),
  (scl [-102,-42,-17],[284,598]),
  (scl [-70,-17],[284,1196,599]),
  (scl [72,-17],[283,604]),
  (scl [55,-47,-13],[283,606])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-104,-20],[284,607]),
  (scl [-66,-47,-13],[283,615]),
  (scl [-70,-47,-21,-13],[283,616]),
  (scl [-127,-69,-13],[283,617]),
  (scl [-51,-69,-21,-13],[283,618]),
  (scl [-65,-46,-13],[283,619]),
  (scl [-66,-46,-21],[283,620]),
  (scl [-70,-46],[283,621]),
  (scl [-68,-21],[283,625]),
  (scl [-77,-41],[283,626]),
  (scl [-74,-45,-21],[283,627]),
  (scl [-73,-45],[283,628]),
  (scl [-73,-42,-21],[283,629]),
  (scl [-74,-41,-21],[283,630]),
  (scl [-73,-41],[283,631]),
  (scl [-66,-50,-46,-37,-13],[283,632]),
  (scl [-72,-74,-50,-49,-44],[283,634]),
  (scl [-68,-50,-49,-44],[283,635]),
  (scl [-76,-127,-50,-17,-13],[283,636]),
  (scl [-80,-48],[283,637]),
  (scl [-79,-48],[283,638]),
  (scl [-77,-17],[283,639]),
  (scl [-80,-42,-17],[283,640]),
  (scl [-79,-42,-17],[283,641]),
  (scl [-88,-44],[283,643]),
  (scl [-82,-44],[283,644]),
  (scl [-100,-47,-23,-21,-13],[283,645]),
  (scl [-80,-47,-17,-13],[283,646])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-103,-47],[283,284,647]),
  (scl [-96,-47],[283,648]),
  (scl [-141,160],[283,649]),
  (scl [-47,-44,-21,-17,160],[283,650]),
  (scl [-92,-13],[284,651]),
  (scl [-100,-17],[283,284,652]),
  (scl [-98,-47],[284,653]),
  (scl [-116,-21],[283,284,654]),
  (scl [-117,-21],[283,284,655]),
  (scl [-118,-21],[283,284,656]),
  (scl [-80,-43,-17],[283,658]),
  (scl [-74,-43],[283,659]),
  (scl [56,-48,-13],[283,661]),
  (scl [-95,-48],[283,662]),
  (scl [-95,-50,-17],[283,284,665]),
  (scl [-98,-50,-23,-17,-13],[284,666]),
  (scl [-104,-97,-50,-23,-17,-13],[283,667]),
  (scl [-79,-176,-97,-13],[283,284,668]),
  (scl [-79,-176,-98,-13],[284,669]),
  (scl [-79,-176,-95,-141,-13],[283,284,670]),
  (scl [-74,-116,-176,-23,-13],[283,284,671]),
  (scl [-74,-176,-117,-23,-13],[283,284,672]),
  (scl [-74,-176,-118,-141,-23,-13],[283,284,673]),
  (scl [-74,-176,-119,-141,-23,-13],[283,284,674]),
  (scl [-74,-176,-120,-141,-23,-13],[283,284,675]),
  (scl [-87,-20],[284,678]),
  (scl [-90,-13],[283,284,679]),
  (scl [-102,-35,-17],[283,284,680])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-116,-127,-20],[284,692]),
  (scl [-127,-117,-20],[284,693]),
  (scl [-98,-21],[284,697]),
  (scl [-127,-98,-50],[284,698]),
  (scl [-127,-128,-97,-50],[284,699]),
  (scl [-80,-104,-141],[284,701]),
  (scl [-124,-141,-50,-13],[284,702]),
  (scl [-126,-141,-50,-23,-13],[284,703]),
  (scl [-65,-55,-50,-23],[284,704]),
  (scl [-51,-42,-34,-30],[284,716]),
  (scl [-55,-20,-13],[284,1196,717]),
  (scl [-93,-49,-42,-23,-20,-14],[284,723]),
  (scl [-41,-26],[284,724]),
  (scl [-127,-102,-20],[284,725]),
  (scl [-42,-24,-20],[284,726]),
  (scl [-72,-62,-49,-24],[284,729]),
  (scl [-49,-29,-14],[284,730]),
  (scl [-49,-31],[284,731]),
  (scl [-49,-29,-20],[284,732]),
  (scl [-49,-30,-20],[284,733]),
  (scl [-51,-102],[284,734]),
  (scl [-60,-33],[283,738]),
  (scl [-102,-43,-17],[283,284,740]),
  (scl [-160,141],[283,742]),
  (scl [-94,-45],[283,284,743]),
  (scl [-102,-45,-20,-17],[283,284,744]),
  (scl [-64,-39],[283,748]),
  (scl [-69,-39],[283,749])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-48,-26],[284,755]),
  (scl [-69,-45],[283,761]),
  (scl [-84,-44,-20],[283,284,762]),
  (scl [-80,-34,-20,-13],[283,763]),
  (scl [-51,-128,-20],[283,764]),
  (scl [-77,-20],[283,765]),
  (scl [-73,-20],[283,766]),
  (scl [-81,-20],[283,767]),
  (scl [-63,-91,-161,-37],[284,770]),
  (scl [-63,-86,-161,-44,-20,-14],[284,771]),
  (scl [-104,-20],[283,775]),
  (scl [-102,-44,-20,-16],[283,284,776]),
  (scl [-102,-41,-20,-16],[283,284,777]),
  (scl [-103,-20],[283,284,778]),
  (scl [-102,-141,-20],[283,779]),
  (scl [-67,-35],[283,780]),
  (scl [-68,-50,-45],[283,782]),
  (scl [-72,-45,-23,-13],[283,284,783]),
  (scl [-83,-41],[283,284,785]),
  (scl [-89,-41],[283,284,786]),
  (scl [-74,-82,-50,-41],[283,284,787]),
  (scl [-74,-87,-23,-13],[283,788]),
  (scl [-74,-93,-50,-41,-23,-13],[283,284,789]),
  (scl [-74,-88,-50,-41],[283,284,791]),
  (scl [-74,-85,-50,-41,-23,-13],[283,284,792]),
  (scl [-104,-50,-44,-23,-13],[283,284,794]),
  (scl [-51,-104,-23,-13],[283,795]),
  (scl [-68,-46,-23,-13],[283,284,798])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-79,-66,-46,-23,-13],[284,799]),
  (scl [-74,-80,-49,-23,-13],[284,800]),
  (scl [-75,-99],[284,801]),
  (scl [-44,-25],[284,802]),
  (scl [-81,-50],[283,803]),
  (scl [-74,-50,-34,-30],[283,804]),
  (scl [-67,42],[283,806]),
  (scl [-72,-51,42],[283,807]),
  (scl [-60,-94,-13],[284,811]),
  (scl [-89,-34],[284,814]),
  (scl [-97,-55,-34,-17],[284,818]),
  (scl [-60,-141,-44,-13,17],[283,821]),
  (scl [-70,-31],[283,284,823]),
  (scl [-65,-31],[283,284,824]),
  (scl [-73,-17],[283,827]),
  (scl [-85,-42],[283,284,829]),
  (scl [-42,-25,-21],[284,830]),
  (scl [-43,-31,-21],[284,831]),
  (scl [-43,-27],[284,832]),
  (scl [-43,-26],[284,833]),
  (scl [-66,-26],[283,284,834]),
  (scl [-66,-43],[283,835]),
  (scl [-48,-31,-21],[284,836]),
  (scl [-152,-48,-42,-30],[285,283,284,837]),
  (scl [-61],[285,283,838]),
  (scl [-52,-30],[283,284,839]),
  (scl [81,-21],[283,840]),
  (scl [-139,-29],[285,283,284,841])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-126,-104,-16],[283,284,842]),
  (scl [-55,-48,-16],[285,283,843]),
  (scl [-140,-23,-16,150],[283,844]),
  (scl [-71,16],[283,846]),
  (scl [-127,-104,80],[284,847]),
  (scl [-74,-127,-136,148],[283,848]),
  (scl [-53,-128,136],[284,849]),
  (scl [-51,-104,139],[283,284,850]),
  (scl [-97,-21,101],[283,851]),
  (scl [-121,-33,-21],[283,284,852]),
  (scl [-122,-33,-21],[283,284,854]),
  (scl [-124,-33,-21],[284,855]),
  (scl [-33,-21,-123],[283,284,856]),
  (scl [-70,-43,-21],[283,857]),
  (scl [-62,-40,-23],[283,284,858]),
  (scl [-59,-40],[283,859]),
  (scl [67,-45,-21],[283,860]),
  (scl [-36,-21,31],[284,861]),
  (scl [-56,-21,25],[283,284,862]),
  (scl [-35,-21,25],[284,863]),
  (scl [-59,33],[283,864]),
  (scl [51,-129,-21],[283,284,865]),
  (scl [-136,-129,58,-16],[284,866]),
  (scl [-58,32],[283,867]),
  (scl [-75,-21,-16,41],[283,868]),
  (scl [-44,-16,128],[283,869]),
  (scl [-54,-120,-42],[283,870]),
  (scl [-119,-21],[284,871])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-78],[283,286,872]),
  (scl [74,-46,-21],[283,873]),
  (scl [91,-34,-29],[283,874]),
  (scl [-54,-49,-16],[1359,876]),
  (scl [-25,39],[284,877]),
  (scl [-51,-21,128],[283,878]),
  (scl [-77,46],[283,879]),
  (scl [70,-49,-16],[283,880]),
  (scl [-51,-49,-21],[1391,283,881]),
  (scl [-51,-99,73,-129,-21],[283,883]),
  (scl [-139,140],[283,885]),
  (scl [-100,-45,-16,152],[283,284,886]),
  (scl [-101],[284,286,887]),
  (scl [-92,-37,-28,-16],[1359,283,889]),
  (scl [-91,-41,28],[283,890]),
  (scl [-100,-92,-120,-41,-37,-21,-16],[283,891]),
  (scl [-73,-43,-21,-16],[283,892]),
  (scl [-57,-46,-29,-21,-16],[283,284,893]),
  (scl [-120,-23,-21,128],[283,284,894]),
  (scl [-100,-41,-16,138],[283,284,895]),
  (scl [-100,-41,-33,-21,-16,168],[283,284,896]),
  (scl [-100,-41,-33,-16,169],[283,284,897]),
  (scl [-100,-120,-41,-32,-21,-16],[283,284,898]),
  (scl [-73,-34,-16],[283,900]),
  (scl [-55,-46,-21,-16],[283,901]),
  (scl [-128,-120,-21,-16,33],[283,902]),
  (scl [-52,-128,-46,-21,-16,168],[283,284,903]),
  (scl [-52,-128,-46,-16,169],[283,284,904])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-52,-128,-16,150],[284,905]),
  (scl [-73,-58,-128,-16,169],[284,906]),
  (scl [-99,-47,-21],[284,907]),
  (scl [-127,-47,-21],[284,1403,908]),
  (scl [-60,-67,-24,-21,-16,140],[284,909]),
  (scl [-139,138],[284,915]),
  (scl [-72,-62,-46,-23],[284,916]),
  (scl [-44,-16,28],[284,917]),
  (scl [-128,-120,-21,130],[284,921]),
  (scl [71,-47,-41,-21],[283,922]),
  (scl [-44,-29,-14],[284,923]),
  (scl [-127,-69,-122,-40,-21],[284,928]),
  (scl [-24,38],[284,931]),
  (scl [-92,-48,-21,45],[284,932]),
  (scl [-128,129],[284,936]),
  (scl [-128,-40,-21,-123],[284,937]),
  (scl [-75,49,-21],[283,941]),
  (scl [-128,-44,-33,37],[283,943]),
  (scl [-94,-48,-21],[283,284,947]),
  (scl [-99,-48,-21],[283,284,948]),
  (scl [-127,-44,-32,136],[283,284,949]),
  (scl [-32,-26,-21],[284,950]),
  (scl [-126,70,-49,-21],[283,951]),
  (scl [-74,-21,46],[283,952]),
  (scl [44,-126,-128,-21],[283,953]),
  (scl [-81,21],[283,954]),
  (scl [-75,-105,70,-16],[284,957]),
  (scl [-103,-50],[284,958])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-99,-46],[284,961]),
  (scl [-94,-46],[284,962]),
  (scl [-51,-91,66],[284,963]),
  (scl [-59,-44,-33,-23,129],[284,965]),
  (scl [-23,37],[284,966]),
  (scl [-104,-50,-29],[283,968]),
  (scl [-80,-105],[283,284,975]),
  (scl [-128,127],[283,977]),
  (scl [-80,-127,-136,-123],[283,978]),
  (scl [-80,-127,-122,-136],[283,979]),
  (scl [-80,-121,-127,-136],[283,980]),
  (scl [-140,-23,151],[283,981]),
  (scl [-140,-44,90],[283,284,982]),
  (scl [-53,-104,-50,-44,-37],[284,983]),
  (scl [-127,-69,-137,150],[283,984]),
  (scl [-70,-54],[285,985]),
  (scl [-49,-30,-14],[284,988]),
  (scl [44,-127,-65,-46],[283,989]),
  (scl [-100,-46,127],[283,284,1002]),
  (scl [-98,-50,-46],[284,1003]),
  (scl [-95,-50,-46,128],[283,284,1004]),
  (scl [-97,-50,-46],[283,284,1005]),
  (scl [-74,-50,-46],[283,1006]),
  (scl [-51,-44,-33,-21,23],[284,1013]),
  (scl [-34,-24],[284,286,1016]),
  (scl [-126,-33,-29,-21],[284,1017]),
  (scl [-74,-141,-50,-49],[283,1026]),
  (scl [-76,-141,-50,-49],[283,1027])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-74,-50,-41,-16,128],[283,1030]),
  (scl [-66,-47,-17],[283,1031]),
  (scl [-70,-74,-80,-16,127],[283,1037]),
  (scl [-74,-15],[283,1038]),
  (scl [-79,-127,-149,194],[283,1040]),
  (scl [-104,-97,-50,-41,-16],[283,284,1044]),
  (scl [-98,-50,-41,-16],[284,1046]),
  (scl [-57,-127,-50,-46,-16],[283,1047]),
  (scl [-127,-55,-50,-46,-16],[283,1048]),
  (scl [-51,-105,-178],[283,284,1049]),
  (scl [-105,-50],[284,1050]),
  (scl [-76,-51,-105,-49],[283,284,1051]),
  (scl [-51,-122,-140,-33],[283,284,1052]),
  (scl [-121,-51,-140,-33],[283,284,1053]),
  (scl [-56,-50,-49,-40,-23],[283,284,1054]),
  (scl [-57,-50,-49,-40,-23],[283,284,1055]),
  (scl [-60,-49,-40,-23],[283,284,1056]),
  (scl [-63,-49,-40,-23],[283,284,1057]),
  (scl [-74,-54,-50,-49,-40,-23],[283,284,1058]),
  (scl [-55,-50,-49,-40,-23],[283,284,1059]),
  (scl [-53,-124,-50],[283,284,1060]),
  (scl [-53,-40,-23,129],[283,284,1061]),
  (scl [-50,-49,-40,-26],[284,1062]),
  (scl [-57,-50,-49,-44],[283,1063]),
  (scl [-70,-55,-50,-49,-44,-23],[283,284,1064]),
  (scl [-51,-56,-49,-44,-37,-15],[283,1070]),
  (scl [-51,-65,-49,-44,-37,-15],[283,1071]),
  (scl [-63,-51,-49,-44,-37,-15],[283,1072])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-51,-54,-49,-44,-37,-15],[283,1073]),
  (scl [-62,-51,-49,-44,-37,-15],[283,1074]),
  (scl [-60,-51,-49,-44,-37,-15],[283,1075]),
  (scl [-99,-45,-16],[283,284,1081]),
  (scl [-74,-104,-45,-16],[284,1082]),
  (scl [-16,225,15],[285,291,324,11]),
  (scl [-17,-160,-49,225,-20],[285,1302,1201,497,338,11,553,1203,1202,515,1204,1205,6]),
  (scl [-40,225,15],[285,323,472,11]),
  (scl [44,45,231,40,16,-51,-20,-228],[1320,1223,1139,1299,26,1314,719,386,23,622,359,721,518,495,758,17,736,756,12,18,224]),
  (scl [-44,25,27,26,-13,16,229,-240,-237,28,48,-20,-228],[1083,548,721,518,495,1120,476,757,911,15,1451,545,1204,1201,1253,1203,1202,6,1205,12,759,224,18]),
  (scl [44,40,16,-51,-20,-228],[1320,1223,1139,1299,26,1314,719,386,23,359,721,518,495,758,736,12,224,221,18,1511,480]),
  (scl [-51,-20,-228,-242,-243],[285,1320,1314,719,1223,497,1139,350,359,386,1299,1087,23,26,274,136,1508,1510,1513,1188,603,760,1338,11,1512]),
  (scl [-20,-228,-242,-243],[1391,351,1139,495,497,518,1223,719,720,721,1312,1313,1314,1320,1105,1514,19,282,23,1137,1242,676,26,22,228,132,277,279,1508,1510,18,12,480,492,756,1245,17,757]),
  (scl [-51,236,226,16,237],[1391,378,386,23,1122,407,1444,12,1399,1244,1349,393,1435,22]),
  (scl [-240,16,237,-227,-228,-243],[1391,186,260,263,1516,19,360,395,406,1339,1105,12,23,1244,1349,676,677,22]),
  (scl [-17,-104,-80,51,15,225,-227,-228,-242],[285,1391,1083,1403,1284,676,1242,1510,333,338,353,1244,1256,1349,1245,1261,819,677,11,1224,813,1355,1161,22,250,256,18,19,336,480,1184,1185,1187,1296,352,1117,553,1167,1265,1087,1114,515,545,17,242,229,15,1266,1267,25]),
  (scl [77,-50,236,232,231,229,-104,-80,15,225],[1403,1391,285,1083,360,1105,1452,793,784,676,1242,1510,1508,1107,18,1153,480,1187,512,1296,756,1087,17,22,1166,476,1188,1039,11,553,1332,427,15]),
  (scl [-80,51,240,15,225,-228,-242,-243],[286,285,1510,1508,1515,13,1136,1137,1180,1453,1011,26,1284,1518,12,143,157,166,172,181,148,19,784,793,1022,1519,1232,747,1397,964,543,946,17,11,460,319,577,545,16]),
  (scl [-79,51,16,-227,-228,-242],[1391,367,406,1190,715,1080,1105,19,256,171,12,1244,1349,22]),
  (scl [51,15,225,237,-228,-242,-243],[286,285,1391,1359,1515,13,1508,1517,1510,1520,1521,23,1122,407,1339,1444,19,256,171,240,12,333,338,353,1244,1349,11,1442,22,1105,465,466,600,1435,17,553,1254,515,1302,1204,1205,1201,1203,919,9]),
  (scl [226,-51,16,237,-227,-228,-242],[386,378,23,1444,1090,1087,1422,1399,1122,359,12,1516,353,250,18]),
  (scl [15,225,237,-228,-242,-243],[286,285,1515,13,1508,1510,1522,359,378,386,622,23,1444,1090,1399,1087,1422,1523,157,166,18,543,612,613,797,11,17,544]),
  (scl [-15,237,-227,-228,-243],[288,349,455,467,987,1444,12,172,19,378,386,23]),
  (scl [16,236,233,226,237,-227,-228,-242],[1391,1523,1521,19,360,395,1339,1105,12,23,1244,1349,677,676,22]),
  (scl [77,76,-50,-16,236,232],[1403,1391,360,1105,361,1107,18,1153,512,920,1454,22,1475]),
  (scl [-50,-16,240,236,231,232,230,237],[300,1123,406,784,793,1339,1446,1022,1023,1485,23,26,676,1452,537,1095,1527,1232,747,1397,964,946,17,1388,1104,1433,1454,532,16,1100,1103,990,991,2]),
  (scl [237,-228,-242,-243],[286,1515,13,1525,1524,56,106,118,73,82,87,126,1526,1093,1528,19,359,378,386,1010,23,1444,1090,1396,1399,523,1192,1086,1087,1404,1102,1422,473,623,18,1392,946,16,1100,1103,990,1368,1]),
  (scl [-16,225],[467,1508])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-46,16,226],[353,709,12]),
  (scl [-17,-51,15,46,236,232,225,20],[285,1359,1391,359,1397,338,736,1349,393,572,11,600,22,18,553,515,439,1212]),
  (scl [-18,77,236],[1391,394,1177,478,1042,22,1105]),
  (scl [15,-17,46,236,232,225,233,20],[285,1391,1349,338,1397,1532,11,19,1195,360,361,425,1105,18,22,553,1174]),
  (scl [-17,20,46,236,232,225,233],[1534,349]),
  (scl [-228,-242,-243],[286,1515,13,1529,282,90,184,252,262,1530,1531,1397,1533,12,1535]),
  (scl [-75,-17,96,-21,-242],[286,1403,285,1256,338,337,333,290,13,1371,1361,1281,341,288,1105,1132,465,466,1337,1435,1108,503,572,25,19,125,268,11,17,553,1254,515,1302,1204,1205,1201,1203,919,9]),
  (scl [-13,232,75,-17,46,-21],[286,1391,1403,1349,1442,1397,1361,407,22,1096,1256,337,333,1161,290,13,1371,1281,341,437,1092,553,18,359,491,660,1264,1437,1438,1008,1009,19,25,17,266]),
  (scl [-17,46,-242,-243],[286,1391,285,1536,14,1442,1161,1397,1361,407,290,13,341,288,338,1349,1537,1096,22,271,1538,11,123,19,359,1399,18]),
  (scl [-225,-236,46,-242,-243],[286,1391,1536,14,290,13,271,1539,341,289,56,123,12,19,369,359,1396,1399,1443,18,1110]),
  (scl [-236,46,-242,-243],[286,1539,1536,14,290,13,341,289,271,1540,1530,12,216,19,359,1090,1399,1087,18,1422]),
  (scl [-51,232,46,-21],[359,1090,1399,1087,18,1422]),
  (scl [-70,-47,225,-21],[285,288,1191,1225,11]),
  (scl [-14,70,66,69,64,67,235,71,68],[1186,1078,421,21]),
  (scl [-47,28,235,229,239,231,225,96,-21],[1403,285,1083,1530,1366,288,1510,1371,1281,1231,1096,318,1108,1109,502,503,504,1421,1428,392,1435,25,17,1395,1296,938,939,642,1166,431,458,476,1141,1543,1544,11,1249,1120,15]),
  (scl [225,46,-242,-243],[286,1391,1541,1539,1536,14,1442,1161,1397,1361,407,290,13,341,289,1530,12,204,212,1542,19,1384,217,191,214,1086,1545,1105,22,512,1018,18]),
  (scl [47,-16,232,236,46,-21],[1391,1442,1397,1361,407,1105,536,22,920,1018,18]),
  (scl [-23,-100,-41,-16,-21],[1410,1135,1401,1365,1451,1458,526,1411,1412,5]),
  (scl [46,-242,-243],[286,1403,1083,1536,14,290,13,1371,1281,341,289,1442,1161,1539,1541,1546,56,106,118,12,1542,19,1384,125,98,1086,1547,1096,1108,1109,1111,1129,504,505,524,1421,913,986,1387,25,1347,1355,910,1410,1135,1362,537,1095,1548,15,301,1116,501,16]),
  (scl [28,-16,42,43,45,41,-21,-242],[286,288,1508,300,290,13,341,1090,1426,19,17,112]),
  (scl [-16,-242,-243],[286,1536,14,1549,1392,1028,999,946,797,796,613,612,290,13,288,1093,1508,527,106,1550,1085,1086,1087,888,1404,532,16,1100,1103,990,1368,1]),
  (scl [-242,-243],[1083,285,286,1536,14,288,290,341,1231,13,1549,543,612,613,1230,796,797,999,1229,1341,1395,1551,1366,1531,56,204,1510,11,17,1195,573,1228,1120,1166,458,476,1188,911,1193,544,914,19,191,214,15,21,1425]),
  (scl [-44,-14,229,23,28,-21],[1083,1015,1166,476,1188,911,914,1429,15]),
  (scl [-43,46,232],[318,491,492,18]),
  (scl [42,43,44,40,231,41,-21],[1341,17,1379]),
  (scl [28,41,-226,-21,-243],[286,285,1258,1390,1260,1552,1259,27,657,290,13,341,288,1088,1090,1409,19,55,192,202,210,1510,11,543,1553,1554,1555,503,1019,509,18]),
  (scl [-128,-120,-21],[1104,1427,1451,1097]),
  (scl [-226,-21,-243],[286,285,341,1258,1390,1260,1552,1259,27,1557,1396,19,1085,657,290,13,288,1556,542,55,11])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [29,229,37,-225,63,54,62,56,57,-16,60,55,27,35,26,25,34,36,31,39,-233,23,28,-227],[1083,1359,532,1383,537,15,1095,1145,501,745,1360,16,20,102]),
  (scl [-29,59,95,96,-225,-16,60,55,-41,-233,-227,97,98],[1359,1403,1134,1126,1128,1076,1462,918,754,707,1142,1143,433,1362,20,1135,120,1410,25]),
  (scl [37,-41,-21,-243],[286,285,1403,1558,289,333,12,1134,1133,1126,1236,1161,288,1258,1390,1260,1552,1259,27,657,542,11,1128,1076,1462,918,754,707,1361,534,533,910,772,1291,609,508,507,499,447,341,1557,1396,19,1409,1085,290,13,1371,1281,532,1383,1560,537,1559,1095,265,92,25,16,1413]),
  (scl [-41,-21,-243],[286,1083,1403,1558,341,1258,1390,1260,1552,1259,27,1557,1396,19,1409,1085,290,13,1371,1281,289,333,499,609,1236,1291,910,12,1161,1093,1126,1133,1134,1561,306,307,1116,1406,15,25,265]),
  (scl [-16,231,-229,41,128,-21],[286,341,1396,19,290,13,288,300,1508,1388,1387,94,95,1096,1547,796,797,1555]),
  (scl [-37,-21,-243],[286,1083,285,1391,1562,1558,341,1258,1390,1260,1552,1259,27,1557,1396,19,1409,1085,657,1361,407,290,13,289,288,306,1116,1118,1151,477,608,942,15,264,1563,1531,12,1397,1442,338,1349,517,11,1435,95,22]),
  (scl [-229,-21,-243],[286,285,1391,1403,1562,1558,341,1258,1390,1260,1552,1259,27,1557,1396,19,657,1361,407,290,13,1371,1281,289,288,264,265,1563,1531,12,1397,1442,338,1256,1349,1161,11,95,22,1105,1132,1337,1108,25]),
  (scl [-75,231,-17,229,41,23,28,-21],[1083,337,1361,1105,465,466,1435,503,1187,1296,938,939,17,581,1166,476,15]),
  (scl [24,36,31,26,27,35,29,230,-17,229,37,23,28],[1083,582,515,1095,15,301,1113,501,16]),
  (scl [-42,232,47,-17,46,-21],[737,509,18]),
  (scl [29,27,26,36,31,24,230,-17,229,37,23,28,-21],[582,1382,1567]),
  (scl [231,-225,-17,46,229,37,41,-233,23,28,-21],[286,1391,1349,337,1442,1397,1361,407,290,13,1566,1096,22,103,113,1554,1568,1555,1166,911,624,1188,914,1569,1338,581]),
  (scl [16,-21,-243],[286,285,1391,1403,1565,1564,1562,1558,341,1258,1390,1260,1552,1259,27,1557,1396,19,1409,1085,657,1361,407,290,13,1371,1281,289,288,1531,12,1397,1442,338,1256,1349,1161,11,1570,267,111,22,1105,1132,1337,1108,25]),
  (scl [-29,-46,234,59,-16,-21],[1359,1106,753,683,1101,826,1415,424,420,1142,1143,433,1408,20]),
  (scl [-231,236,47,-16,229,37,-233,23,28,-21],[286,1083,532,1383,288,1508,290,13,107,108,99,1547,946,999,1028,1106,527,912,1033,1035,1348,1572,537,1095,15,16,501]),
  (scl [-46,231,44,40,41],[613,796,797,17]),
  (scl [236,44,-16,229,37,41,-233,23,28,-21],[1391,1387,1096,300,1361,407,1573,1574,1397,1442,22,1234,1235,1407,17]),
  (scl [29,30,25,27,31,26,-16,229,23,28],[1083,537,15]),
  (scl [-21,-243],[286,1403,1359,1552,288,290,341,1258,1259,1260,1281,1371,1390,13,27,1557,1085,1396,1409,19,1562,1564,1565,1571,300,1093,1101,1508,1388,920,1387,532,420,424,1096,1383,1575,119,122,267,113,1574,1442,1554,18,1161,1555,1124,1264,1307,1357,1364,1432,1437,1438,578,1131,1351,1389,423,602,25,1402,1358,1576,1142,1143,433,875,20,1423]),
  (scl [-42,44,-16,-243],[286,467,1508,1577,14,358,758,793,19,13,82]),
  (scl [-233,-225,-243],[286,1391,1577,1444,14,135,82,133,13,518,719,720,1312,1313,1105,23,22,676]),
  (scl [-20,-225,-243],[1579,1577,1444,14,351,1139,1223,719,1320,19,386,1299,23,26,136]),
  (scl [-79,233],[378,406,19]),
  (scl [-77,44,231,40],[1232,1397,1574]),
  (scl [28,-16,-243],[286,1403,467,1508,1577,14,1580,13,91,1444,1579,1581,23,397,1129,386,19,1453,676,1137,1136,79,73,300,1088,1426,1578,368,1582,1107,1527,18,263,85,1184,1185,920,26,1475,1481,1045,1480,1138,1161,25,1401,1410,1135]),
  (scl [-16,-243],[286,1403,1577,1444,14,1093,467,1508,1579,1580,13,91,67,79,1581,23,386,1011,397,19,1129,1022,1583,1242,1085,1086,1087,888,1404,1102,1153,532,473,18,946,16,1100,1103,990,991,2]),
  (scl [-225,-243],[286,1391,1083,1584,1577,1444,14,1579,1580,1581,13,41,91,73,79,1531,1517,23,1397,1554,1136,1137,386,1180,1242,676,1453,19,12,26,360,793,1167,700,333,337,1349,677,1452,1105,18,22,582,336,480,1296,60,1087,17,1166,476,15,1451,1332,517]),
  (scl [-14,235,68,-44,-50,71],[458,431,793,1341,1186,1191,1078,421,713,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [225,41,-49,77,-226,44,-50],[286,1403,1391,285,1083,1153,1087,1296,512,1187,480,360,1105,351,13,341,14,1485,987,1446,1339,793,784,406,1123,1510,17,152,153,155,137,23,26,676,1452,22,1039,11,805,553,548,1336,427,1340,15]),
  (scl [-27,34,33,38,230,39,-50],[1023,1022,608,1067,16]),
  (scl [-49,77,-226,44,16,-50],[286,1403,1391,1083,1359,360,1105,351,13,341,14,1485,1446,1339,793,784,406,1123,1153,480,1187,512,1296,750,756,1087,1089,1587,29,30,31,34,36,37,39,17,23,26,456,468,506,513,1378,1012,1497,676,1452,22,1588,15,1163,1164,1377,1496,1491,1492,1489,1490,1494,1493,20]),
  (scl [-45,-80,235,236,77,-23,225,-50],[1391,285,676,1530,1366,793,1341,360,1105,987,462,463,1234,1308,967,1323,22,817,1039,21,11,1324]),
  (scl [46,44,-23,28,49,225,-226,-50],[286,285,1391,987,1510,360,1105,351,13,341,14,1339,793,784,406,361,1397,18,160,161,149,159,162,23,676,1590,17,542,1237,1325,1326,1405,11,22,976,1255,1277,1328,790,1327,1329,1330,1331,24]),
  (scl [44,-23,28,49,225,-226,-50],[286,1403,1088,1218,987,1510,351,13,341,14,1591,1107,1447,1448,1466,1468,1469,1467,1465,1582,1161,154,25]),
  (scl [-46,-44,-23,225,-226,-50],[286,285,1403,458,431,1451,1104,1218,1530,1366,793,1341,351,13,341,14,987,1107,543,1230,1447,1448,1466,1468,1469,1467,1465,11,1161,1228,605,1334,1238,25,21,176]),
  (scl [-76,-49,-44,-37,225,-226,-50],[286,285,1240,1530,1366,351,13,341,14,987,1339,406,676,1474,23,545,175,11,1586]),
  (scl [-49,74,-44,-23,225,-226,-50],[286,1391,285,1593,1397,1451,1530,1366,360,1105,351,13,341,14,1485,987,1446,1123,512,1240,1594,22,179,174,26,1586,1332,11]),
  (scl [-232,-44,-23,225,-226,-50],[286,285,1530,1366,351,13,341,14,1485,987,1446,1123,159,164,26,1332,11,1186,1586,1165]),
  (scl [-44,-23,225,-226,-50],[286,285,1451,1530,1366,351,13,341,14,987,1339,406,361,360,1593,1596,18,1240,1595,1473,545,11,1039,1586,23,175]),
  (scl [-23,225,-226,-50],[1530,1451,1104,1085,1597,1592,514,1589]),
  (scl [-49,44,16,-226,-50],[514,1589]),
  (scl [-26,231,44,40,-50],[793,784,1121,1291,17]),
  (scl [-45,28,26,29,-80,230,229,236,77,49,23,225,-50],[1391,285,1083,1088,1218,676,360,1105,1023,1022,987,1162,429,579,1234,1043,22,1039,11,319,577,438,575,548,16,15,474]),
  (scl [28,29,-80,231,230,229,236,77,49,44,23,225,-50],[285,1083,987,1510,1600,1023,1022,793,784,1088,1218,1601,17,447,499,508,542,609,11,319,577,575,548,1588,16,15,474]),
  (scl [-74,96,239,-28,-50],[1403,1085,1087,1283,1282,1156,1157,1158,1159,25]),
  (scl [-232,-28,49,44,40,-226,-50],[286,1391,1087,360,1105,351,13,341,14,1339,793,784,406,160,161,149,163,23,1582,676,1155,1603,22,1234,1237,17]),
  (scl [-28,44,225,-226,-50],[286,285,1530,1599,1366,987,1510,793,1341,351,13,341,14,361,360,1085,1087,1604,18,1107,543,1230,808,810,809,1464,1582,11,151,573,1226,21]),
  (scl [-46,128,-226,-50],[286,1403,285,1218,351,13,341,14,1485,1023,1022,987,1446,1339,406,1123,1107,543,946,1447,1448,999,1466,1468,1469,1467,1465,1161,25,182,147,185,38,154,23,26,1510,11,1582,1284,319,577,575,545,16]),
  (scl [-13,225,-49,28,-226,-50],[286,1083,1391,1530,1599,1240,1188,476,458,431,1166,1366,1598,1296,512,1187,1088,1606,1397,793,1341,360,1105,351,13,341,14,1195,553,1120,727,728,427,1174,15,140,141,22,1239,817,21]),
  (scl [225,232,28,-226,-50],[286,285,361,360,1088,1606,18,1397,351,13,341,14,1485,987,1446,1339,406,1123,1530,1366,1599,1240,1607,11,1586,174,175,177,140,23,26,1519,151]),
  (scl [-27,34,38,230,39,-50],[475,1588]),
  (scl [-59,-23,-44,129],[1383,1450]),
  (scl [-54,66,72,68,69,64,71,235,67],[825,1462,21]),
  (scl [-56,66,72,235,71,68,69,64,67],[753,754,21]),
  (scl [-60,66,72,235,71,68,69,64,67],[595,683,21]),
  (scl [-55,-23,66,72,235,-44,-49,-50],[1403,1153,1454,1388,1366,1240,458,431,793,1341,1287,1499,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [63,62,-44,-49,-226,-50],[286,1403,285,1391,1083,1359,1195,1153,1454,1388,1366,1498,1240,1188,476,460,458,431,1166,1087,1089,750,1296,514,512,1187,793,1341,360,1105,351,13,341,14,1485,987,1446,1339,406,1123,1186,11,29,30,34,35,36,37,39,23,26,676,1452,22,1239,817,1611,1612,1613,1091,1609,15,1163,1164,1451,1460,1614,1610,20]),
  (scl [-13,29,141,-80,77,231,230,229,236,28,34,23,225,-50],[1088,1218,1023,1022,319,577,553,575,1602,473,545,16]),
  (scl [-14,64,69,66,68,235,71,67],[1191,1544]),
  (scl [-50,-70,-13,225],[286,754,1263,1230,1397,595,1091,1195,727,1220,323,1530,341,351,1123,360,395,406,1339,1446,1485,14,13,18,12,160,161,138,144,149,164,1598,23,26,1284,1452,1616,1193,1604]),
  (scl [-232,-28,-228,-227,-226,50,-13],[1087,1086,158,165,19,587,712,589,590,588,27]),
  (scl [-28,-228,-227,-226,50,48,49,46,-13],[1085,1087,1007,1619,18,367,1422,1444,955,23,19,169]),
  (scl [-47,-228,-227,-226,-70,-13,225],[1391,1618,367,1543,1222,1444,696,711,23,19,169]),
  (scl [-228,-227,-226,-70,-13,225],[754,1263,1618,1195,727,1230,1620,1621,18,158,161,1581,19,386,1090,23,1444]),
  (scl [-227,-226,-70,-13,225],[1391,754,1263,1230,1397,1618,1195,727,323,1622,14,1258,1259,1260,1361,1390,657,1225,812,1376,1442,828,407,27,18,209,211,197,19,22,544,1237,1555]),
  (scl [-51,-20,-70,-13,16],[290,14,1289,323,611,1513]),
  (scl [-226,-70,-13,225],[286,1391,754,1263,1230,1397,1618,1195,727,1530,1623,13,290,518,719,720,1313,1314,14,1105,18,1624,19,222,223,22,23,676]),
  (scl [-70,-13,225],[286,1195,1530,1220,1230,754,727,1397,1263,1625,12,289,1122,478,1180,1190,495,1533,14,18,23,13,247]),
  (scl [-45,96,-17,-50,36,230,239,34,-13],[1403,516,1265,1256,1022,577,319,429,1303,16,1095,575,548,1218,1282,1283,1216,25]),
  (scl [-236,81,34,-232,226,-228,-227,41,-13,16],[577,323,319,244,248,247,236,234,1581,23,386,1180,1011,19,12,784,793,1022,677,516,1161,1627,574,17,16,473]),
  (scl [-80,75,-17,236,77],[1391,1349,676,677,22]),
  (scl [-50,230,240,231,229,-76,37,-17,-13],[1451,333,323,1123,784,793,1446,1022,1023,1485,805,1167,1175,1241,26,17,1087,1452,579,548,1567]),
  (scl [-76,81,37,80,-17,-232,-228,-227,-13],[715,23,245,230,237,251,235,1630,19,1217,1299,1208,899,1484,1424,26,1370]),
  (scl [81,37,74,80,-17,236,-232,77,-228,-227,-13],[1391,1349,1631,22,1105,360,367,572,23,19,245]),
  (scl [34,74,80,-17,236,-232,77,-228,-227,-13],[1391,1349,553,516,1632,407,1444,22,1435]),
  (scl [-75,-34,96,-17,-232,-228,-227,-13],[1403,1091,815,1343,515,438,1256,1195,1105,1132,994,714,1257,1222,19,1345,246,25]),
  (scl [-34,74,-17,236,-232,77,-228,-227,-13],[1391,1161,1349,438,515,1634,1629,22,407,715,1174,23,245,251,19,1217,1299,1486,1213,26]),
  (scl [-80,-17,236,77,-13],[819,1629,813]),
  (scl [74,-17,236,-232,77,-228,-227,-13],[1636,1635,1633]),
  (scl [236,-232,226,-228,-227,-13],[291,1531,1397,1195,1533,12,1636,1637,393,1442,1080,425,1444,19,23,245]),
  (scl [-74,-17,233,-13],[1195,393,425,19]),
  (scl [-21,242,-13],[1258,1259,1260,1390,657,27]),
  (scl [-17,141,-80,-34,41,231,-13],[1091,1179,323,515,1245,1261,17,545]),
  (scl [-236,-232,-228,-227,-13],[291,250,160,75,244,247,249,236,1626,1581,1128,1640,1444,1628,23,1136,1137,1180,1453,26,1284,1641,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-34,-50,225,-226,-13],[438,1471,1607,546]),
  (scl [-28,-50,225,-226,-13],[1193,1605]),
  (scl [236,-232,-13,-228,-227],[1638,158,161,165,32,138,144,149,164,1581,1640,1444,23,1136,1137,386,1453,19,26,1598,1452,1284,1643,1644,1088,1616,1606,1397]),
  (scl [-232,-228,-13,-227],[1642,1645]),
  (scl [-50,225,-226,232,-13],[1644,1608]),
  (scl [34,240,229,230,231,28,-51,41,232,-13],[1391,1083,548,1095,711,1222,436,614,451,1010,1299,1217,359,577,323,319,553,18,999,610,1574,16,476,911,1120,1213,15,26,596]),
  (scl [-105,-34,229,28,-51,236,-13],[1391,1083,1091,414,413,438,321,1084,548,711,1222,1105,614,451,1486,596,591,22,15,817,1393,1449]),
  (scl [28,-51,41,79,-226,236,-228,-227,-13],[1083,614,451,1299,622,1217,386,1646,1277,323,548,1090,1444,23,153,146,142,183,1648,1084,1091,321,1179,1649,26,1333,1370,1362,1401,15,1459,1288,17]),
  (scl [225,233,-226,236,-228,-227,-13],[1403,1581,1646,323,1626,1128,1647,19,359,1650,1087,1193,1153,955,1620,1640,1574,156]),
  (scl [-28,231,48,47,232,-13],[1403,323,1087,1193,1153,1582,18,1107]),
  (scl [-50,-226,-228,-227,-13],[1391,1646,291,1366,573,1195,360,361,406,793,1339,1647,1105,1341,31,35,36,37,23,676,1652,1088,1606,1397,18,512,1599,727,728,22,458,1240,817,1239,21]),
  (scl [-225,41,28,-226,-228,-227,-13],[1653,33,36,1581,19,1650]),
  (scl [-80,231,229,236,-49,28,-13],[1391,1083,553,430,427,291,756,1296,514,512,492,1187,480,548,323,676,696,1222,1105,22,959,1336,17,476,1120,15]),
  (scl [236,-49,28,-226,-228,-227,-13],[1391,291,756,1654,514,512,1651,171,139,169,150,1640,1444,1655,23,367,715,1080,1105,22]),
  (scl [-236,-226,-228,-227,-13],[1653,168,178,180,1581,19,1640,386,1444,23]),
  (scl [233,79,28,-226,-228,-227,-13],[1657,1653,1651,19,37,386,1090,23,1444]),
  (scl [79,28,-226,-228,-227,-13],[1657,1656,438,548,1095,1646,577,323,319,1658,171,33,145,169,150,170,1640,1626,1444,1128,23,1136,1137,1242,1453,1011,696,26,1222,1284,18,999,1028,1574,16,545]),
  (scl [28,-226,-228,-227,-13],[1083,1657,1646,291,1366,577,573,323,319,548,1095,1656,438,1659,367,1243,1581,1189,18,139,145,167,150,1107,612,1230,797,999,610,1228,633,1574,1341,16,458,476,1188,911,1120,608,605,15,1334,1335,21]),
  (scl [-79,-226,-228,-227,-13],[1660,1646,367,1243,1581,1652,150]),
  (scl [-233,-226,-228,-227,-13],[1661,1660,1085,1653,1087,1007,171,169,1640,23,1444]),
  (scl [-226,-228,-13,-227],[1653,1657,1660,1087,1662,1651,19,40,955,1640]),
  (scl [-21,233,46,232],[341,1542,19]),
  (scl [236,-34,73,-51,233,226,-13],[1391,711,1222,1105,291,1531,1397,1533,12,1639,515,22,1208,1210,1212,1207,1209,1211,1201,6]),
  (scl [-17,240,229,-34,31,25,28,-51,-13],[1083,548,614,451,1299,1217,1114,432,515,15,1213,596,26]),
  (scl [-51,233,-228,-227,-13],[1391,1083,1646,291,1663,1531,1664,1444,1581,359,386,451,614,711,955,23,1222,1087,18,548,1187,512,1296,553,1665,232,261,1666,12,1172,449,1171,15]),
  (scl [-237,233,-228,-227,-13],[1403,1391,1083,1667,19,361,1646,291,1663,1531,360,18,512,1397,1105,395,12,1639,553,1174,22,1153,1087,432,1114,1167,1117,756,1296,1187,480,805,1485,1446,793,1123,1554,323,232,241,261,15,17,26,1332]),
  (scl [-104,-23,233,-228,-227,-13],[1391,1403,291,1663,1667,19,395,12,1266,1646,1531,1664,1444,1581,1668,23,361,360,18,512,1397,1105,1639,553,1174,22,1161,1265,1256,756,1185,1184,1284,1267,1641,25,242]),
  (scl [-23,233,-228,-227,-13],[1391,291,1663,1667,19,395,12,1646,1531,1664,1444,1581,1668,23,819,1141,820,361,360,18,512,1397,1105,1639,553,1174,22,756,1485,1446,1123,705,1669,26,263,243,1641,1201,663,664,1285,1286,28])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [233,-228,-227,-13],[1403,1391,1083,291,1663,1531,1397,1646,1581,1664,1444,1667,19,1123,360,361,395,1446,1485,805,1105,18,12,1153,1187,512,1296,756,553,1117,1639,1167,1114,432,1087,1174,22,1668,23,1670,15,229,233,1641,26,1284]),
  (scl [-80,-34,-17,-104,41,231,-13],[1641,1284]),
  (scl [-34,-17,-104,81,41,231,237,239,43,-13],[1403,1256,323,1091,515,1179,1343,815,1672,23,1080,1246,1161,17,545,1205,1268,1269,1270,25]),
  (scl [-79,49,46,232],[367,1243,18]),
  (scl [-17,-104,81,41,231,237,239,46,232,-13],[1554,1673,553,1674,23,1242,1250,18]),
  (scl [-18,81,237],[1180,1190,23]),
  (scl [-79,-17,41,231,239,46,232,-13],[1403,1256,1554,323,1080,1246,1674,1161,480,1184,1185,553,17,515,545,1205,1268,1269,1270,25]),
  (scl [-236,-228,-227,-13],[1671,291,1663,1531,1646,80,254,255,253,238,256,1626,1640,1128,1444,1676,12,1675,1677,23,1136,1137,1453,26]),
  (scl [-21,-17,46,232,-13],[1442,1640,1538,1161,1537]),
  (scl [-79,73,236,77],[1391,367,715,1080,1105,22]),
  (scl [-102,-76,47,231,-17,46,232,-13],[333,1554,323,1219,1278,691,18,480,553,17,515,545,1200]),
  (scl [-34,-103,-76,229,231,-17,43,-13],[1083,333,323,1084,1091,321,427,430,1471,1114,432,515,1179,546,15,550,597,17]),
  (scl [28,30,31,25,29,27,26,23,229,-13],[1083,548,15]),
  (scl [-28,-48,-103],[1086,1087,684]),
  (scl [-30,42,231,-17,43,-13],[333,323,428,476,17]),
  (scl [-31,42,231,41,43,40],[579,911,17]),
  (scl [29,31,30,24,28,27,26,23,229,-17],[1083,582,15]),
  (scl [-103,-76,47,229,231,-17,46,232,-13],[333,1554,323,1682,553,516,18,1451,660,682,691,320,1684,548,1685,1686,1687,1119,1120,17]),
  (scl [-29,47,231,-17,46,232,-13],[333,1554,323,1119,1120,352,17,18,660]),
  (scl [-48,23,28,29,229,231,-17,43,-13],[548,333,323,660,682,691,1685,1686,320,1687]),
  (scl [23,28,47,229,231,-17,46,232,-13],[1689,582,1554,1690,18,1296,553,427,430,1114,1683]),
  (scl [-23,-105,-76,231,-17,43,-13],[1221,333,1195,323,1451,1324,1198,601,17,545]),
  (scl [-105,-76,47,229,231,-17,46,232,-13],[1554,1692,1691,1652,681,691]),
  (scl [75,74,229,240,231,-17,236,46,232,-13],[1391,1397,1636,1349,1221,333,1554,1195,323,1096,22,1681,1688,1693,26,1367,1087,1691,1451,1324,1199,17,601,545]),
  (scl [-23,-55,98,99,95,96,239,-17,-13],[1403,1256,1451,594,516,25,1345]),
  (scl [-29,42,231,-17,43,-13],[333,323,1119,1120,17]),
  (scl [74,229,239,240,231,-17,236,46,232,-13],[1359,1403,1397,1636,1256,333,1554,323,1161,1694,1105,1132,1337,600,1251,1257,339,340,1222,1685,1686,1695,1696,582,1683,1086,1087,1367,1215,1041,26,25,1214]),
  (scl [-228,-227,-13],[323,291,1646,1663,1531,1397,1554,1671,1678,1533,12,333,1349,1636,1679,1444,1680,23,259,239,258,257,231,1697,511,930,959,18,1652,480,553,1691,17,515,545,1205,1272,1273,1274,1275,1271,27])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-17,-227,-13],[1391,1403,1698,14,1361,407,1640,1371,1281,341,353,1244,1256,1349,1442,1679,1161,1537,22,269,270,19,1090,1086,1087,1400,592,1215,25]),
  (scl [46,233,-227,-13],[1391,1698,14,341,19,1399,1435,544,622,291,289,1699,12,1361,407,1640,323,1397,1442,1664,50,211,197,1626,22,1128,1235,1555]),
  (scl [233,-227,-13],[291,1698,14,289,1699,12,1640,1231,341,1366,573,323,19,1090,1396,544,1227,1087,1700,1107,1230,797,1229,808,1464,1582,1341,21,203]),
  (scl [-46,-227,-13],[1698,14,1640,291,289,1699,12,1701,54,1626,1128,201,214,191,1231,1366,573,1195,323,796,797,1229,610,1228,1574,1341,1686,458,476,1188,1193,1120,914,21,1683,1425]),
  (scl [-227,-13],[1391,291,1698,14,289,1361,1640,407,1699,12,1701,209,216,217,191,214,201,54,1702,1397,1442,1542,1161,1384,1086,1545,1105,22,512,1018,18]),
  (scl [-80,-232,-233,-20],[1391,518,1105,290,14,1320,1313,1312,720,1223,1139,1137,676,26,22,279]),
  (scl [-232,-233,231,-13],[286,1703,13,290,14,1320,1314,719,1223,495,1139,323,291,1704,23,130,223,280,1626,12,26,1128,1219,1301,1304,17,757]),
  (scl [44,41,45,43,231,-13],[286,1703,13,323,758,17]),
  (scl [232,229,28,231,-13],[286,1083,1703,13,1088,1218,710,691,548,290,14,1320,1314,721,719,1223,518,1139,291,1554,18,480,1187,1296,756,553,1297,1298,427,430,1310,15,23,1451,1706,545,1512,1321,26]),
  (scl [229,28,231,-13],[286,1703,13,1088,1218,710,691,290,14,1320,1314,719,1223,1139,351,323,291,1707,1705,19,386,1299,451,614,1513,23,26,1338,1512]),
  (scl [-232,-229,231,-13],[286,1703,13,290,14,1320,1314,719,1223,1139,351,1705,19,386,1299,23,26,272]),
  (scl [-51,-44,-49,-229,-13],[286,1703,13,1314,719,553,1310,23,1091,290,14,1320,1223,1139,1299,1194,718,26,1346,127,1509]),
  (scl [28,231,-13],[286,1703,13,290,14,1320,1314,721,719,1223,518,495,1139,351,291,1088,1218,710,691,1708,1709,1554,18,480,756,553,1706,1310,23,1710,19,218,273,12,26,515,1206]),
  (scl [231,-13],[286,1403,1703,13,290,14,1320,1314,721,719,1223,518,495,1139,351,291,1711,1085,1086,1087,1311,688,1153,1007,1292,1279,1280,19,23,26,1705,281,227,18,12,685,689,690,27,686,687,10]),
  (scl [-237,-233,232,-13],[286,1712,1703,13,290,14,1320,721,1223,518,495,1139,291,220,278,12,26,1278,1206,691,515,18,553]),
  (scl [-80,232,-13],[286,1703,13,721,518,1242,1310,18,553]),
  (scl [232,-13],[286,1703,13,290,14,1320,1314,721,719,1223,518,1139,351,323,291,1714,23,1713,19,359,1299,451,614,955,1513,18,26,1087,1338,1710,1512]),
  (scl [-237,-13],[286,1715,1712,1703,13,290,14,1320,1223,1139,351,276,275,26,19,1299]),
  (scl [-13],[286,1703,13,351,719,1314,1715,1716,23,386,1704,19]),
  (scl [-50,-240,-228,-232],[286,1717,285,351,395,987,13,164,77,1530,11,12,338]),
  (scl [-240,-228,233,237,-232],[286,1581,1718,19,386,23,1314,13,164,77,249,1530,1516]),
  (scl [-51,-228,79,237,-232],[286,386,23,1314,1444,13,1258,1259,1260,1390,1396,1557,27,165,78,1523,1530]),
  (scl [-32,-128,126,-16,-80,-50],[1454,1433,1584,1100,1103,974,1455,1456,1457,1036,28,1495]),
  (scl [-128,38,230,236,126,-16,-80,-50],[1403,1391,676,360,1105,1023,1022,1104,1454,1102,532,1153,1154,473,1160,1721,16,1344,1414,1152,22]),
  (scl [-74,128,231,-16,-104,-50],[1388,300,793,784,1475,1507,17]),
  (scl [-16,-104,-80,-50,-228,-232],[286,1391,1452,676,360,1105,351,13,987,793,784,300,1508,537,1363,75,62,68,1095,1722,1388,1582,1723,22,1234,1237,17]),
  (scl [-225,16,-80,75,-227,18,-228,-232],[32,75,1531,12,1397,1629]),
  (scl [28,23,231,230,229,236,225,29,-80,-50],[285,1717,1391,1083,360,1105,987,11,543,1397,676,1039,22,512,1510,784,542,793,1686,1079,459,1015,1602,1166,460,473,476,1609,15])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-228,233,237,-232],[286,1717,285,1391,1581,1719,1720,19,351,1123,360,395,1339,1446,987,1485,13,1105,23,26,676,1452,1724,1725,11,338,543,1039,12,1397,160,138,144,149,1598,22,1726,471,1085]),
  (scl [-14,16,-242,75,-128,76,-51,-227,18,-232],[1391,338,543,998,471,12,1397,22,211]),
  (scl [16,233,237,-232],[286,1717,285,1727,14,1258,1260,1259,1390,341,19,1396,1557,27,1399,1435,1361,407,290,13,289,288,1728,11,50,117,1516]),
  (scl [-73,230,33,-16,-127,-129,-128,36,-21],[1717,1102,623,473,741,1104,1414,16,1099,1100,1103,1420,882,3]),
  (scl [77,73,236,75,-21],[1391,1361,407,1107,22,1442]),
  (scl [233,237,-232],[1717,286,1727,14,288,290,341,1258,1259,1260,1390,13,19,1010,1090,1396,1399,1086,1087,1104,1557,1435,741,27,1729,1508,1192,1102,117,101,473,623,1730,1731,1397,946,1392,16,1100,1103,990,1368,1]),
  (scl [75,44,-21,236,231,-16],[300,1582,1361,535,1731,1234,1235,1407,17]),
  (scl [-227,-16,-233,-232],[1359,1403,1101,424,420,467,1508,1093,300,74,94,107,116,115,113,14,1258,1259,1260,1281,1371,1390,27,1557,1409,1085,1388,1582,1107,1442,1161,1733,1105,1132,464,1337,1387,1000,1111,505,524,522,913,706,822,1108,504,25,499,1291,910,707,1410,1406,1135,1559,1362]),
  (scl [-20,237,-232],[1732,719,1314,1704,23]),
  (scl [81,237,-232],[286,1717,285,1732,1735,13,1734,1361,1676,14,74,158,12,338,349,11]),
  (scl [-38,66,67,235,-14,68,71],[1095,752,1169,1617]),
  (scl [-37,24,26,27,31,25,28,23,229],[1083,306,1116,15]),
  (scl [225,237,-232],[286,1717,285,1736,1444,1390,1260,1259,1258,1231,288,1122,1732,1735,13,1734,1366,11,1510,338,459,461,1191,541,542,543,12,1397,1442,209,206,208,194,196,205,188,1161,27,1557,1409,1085,1553,1015,1545,1382,1105,1731,1235,1341,1555,446,1352,1353,1354,1356,1737,1431,1738,16,1305,1306,1544]),
  (scl [237,-232],[286,1732,1735,13,1734,1736,1122,1444,1258,1259,1260,1390,1739,94,107,116,49,113,27,1531,12,1557,1409,1397,333,1349,1085,1566,1731]),
  (scl [-233,-227,-237,-232],[285,1717,245,207,1734,114,14,288,289,11,12,338]),
  (scl [16,226,-21,-227,-232],[1717,285,1258,1260,1259,1390,1740,1741,341,19,1396,1557,27,1399,1435,1361,407,289,288,1728,1531,12,11,1397,1349,117,1731]),
  (scl [-16,-21,-227,-232],[1717,1258,1260,1259,1390,1740,1741,341,19,1396,1557,27,1090,1087,741,1399,1435,1104,1086,1010,288,1508,1192,1102,100,117,1730,473,623,1731,1397,946,1392,16,1100,1103,990,1368,1]),
  (scl [-21,-227,-232],[1717,285,1740,1741,288,289,341,1258,1259,1260,1361,1390,19,407,1396,1399,1557,1435,27,1743,1728,1742,11,50]),
  (scl [-228,-227,-237,-232],[285,1717,161,76,247,1530,1531,1397,1533,12,338,349,11]),
  (scl [-227,-232],[1740,1744,14,1745]),
  (scl [-225,-232],[286,1746,13,290,14,1320,1223,1139,351,1740,131,130,26,19,1299]),
  (scl [-232],[286,1717,285,1740,1746,13,290,351,1139,495,497,1223,1320,14,1747,1530,11,338,12,223,224,19,26,1299]),
  (scl [-105,-51,-14,16,-228,-237],[1748,286,1391,925,543,359,18,512,1105,1542,955,1087,998,1397,338,1139,1486,13,22,178,12,469,540]),
  (scl [-227,-240,-14,16,-228,-237],[543,1397,338,183,261,12,1533]),
  (scl [-20,-51,40,-14,16,-228],[1513,760]),
  (scl [-44,-227,-51,-14,16,-228,-237],[1748,1083,1299,1749,1217,1750,26,1370,1401,929,925,543,359,18,1295,1463,750,1296,1187,1542,955,1087,457,1010,541,461,459,338,1166,460,1459,539,1182,469,12,146,142,16,15,320]),
  (scl [-51,40,-14,16,-228,-237],[1748,286,543,1554,1397,542,338,359,1029,925,18,480,1751,13,1752,17,153,241,12,1533]),
  (scl [-18,-227,51,77,-228,-237],[395,1533,19,253])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-227,15,225,-228,-237],[285,1717,1748,1530,11,1510,1753,543,1397,338,1754,12,169,19,1608,1605,768,1338]),
  (scl [-44,28,229,230,238,-20,-14],[1083,1748,1015,1276,518,543,541,1186,461,459,1166,460,473,476,1188,1247,1248,911,757,519,603,739,1309,1429,16,1350,1019,15,18,1181,1183,1182,538,1290,539,1315,1316,24]),
  (scl [15,225,-228,-237],[1717,285,286,1748,1530,11,1510,338,542,543,1554,1753,1755,13,351,1139,495,518,1223,1320,19,12,220,226,219,227,218,26,1292,1087,1756,758,17,480,722,18]),
  (scl [225,-228,-237],[286,1748,1391,1359,1530,1366,1757,349,455,497,987,992,993,1020,1021,1024,1025,1032,1478,12,13,1397,1554,1105,1341,1383,146,173,178,175,169,153,19,359,1010,1342,1068,18,480,512,750,996,1069,17,22,1386,431,458,460,940,16,441,995,1504,1505,1503,1501,1500,1502,20,422,707,21]),
  (scl [-15,226],[349,455,467,12]),
  (scl [-27,-17,233],[1115,1167,19]),
  (scl [-50,49,46],[1748,360,361,18]),
  (scl [49,-17,46,233],[1748,1761,19,359,572,18]),
  (scl [-51,-49,27,-17,234,230,229],[1403,1717,1359,517,1451,1187,581,1153,1087,1296,1221,694,1173,1010,736,440,1170,435,500,1567,1146,1147,1148,1168,1294,1149,1176,20]),
  (scl [16,234,236,230,226,229,231,233],[1748,1403,1717,1531,1397,1554,1533,12,333,337,1760,1762,1153,480,1187,1296,517,1087,581,1451,1763,19,793,1022,1023,700,17,1567,1166]),
  (scl [46,-104,-50,-16,239,236],[1748,1403,1125,1401,1135,1397,1761,1527,1153,1184,1185,920,1197,1454,1475,1481,1045,1410,1161,25]),
  (scl [-50,-16,240,239,236,230,231],[300,1123,1446,1485,26,1452,1363,537,1095,1765,1107,1582,1388,1454,1722,1367]),
  (scl [-44,-51,-16,242],[1388,1426,1104,1433,1454,1436,712,955,589,590,588,1416,27]),
  (scl [47,-105,77,-51,-16,236],[1748,1391,1107,359,1105,18,512,920,1486,1130,22]),
  (scl [-105,44,-51,-16,236,231],[1102,1085,300,1582,358,622,1768,1096,1112,1445,549,462,1405,17]),
  (scl [41,152,-140,44,42,43,48,-16,239,231],[1748,1403,300,1582,1107,920,17,18,1303,1506,1402,1109,1252,1257,1127,25]),
  (scl [37,35,26,25,34,31,39,29,28,36,-16,230,229],[537,1095,1451,532,16,501,1067,1576]),
  (scl [-227,-228,-237],[1758,1585,81,71,61,90,37,66,84,83,88,89,1764,1766,19,359,1217,622,1299,1010,358,1767,1102,1085,1769,26,1370,1363,1362,1401,1424,537,287,1770,447,499,508,609,1291,772,1771,608,1094,526,521,1738,530,1487,1488,531,28]),
  (scl [14,15,225],[285,1717,11]),
  (scl [227,20],[286,13]),
  (scl [30,27,229,31,29,28,23,24,25,26],[1083,15]),
  (scl [49,48,47,46],[1748,18]),
  (scl [53,55,58,54,52,56,62,59,60,63,234,57],[1359,20]),
  (scl [76,236,73,74,75,77],[1391,22]),
  (scl [100,94,97,99,96,95,239,98],[1403,25]),
  (scl [-127,-49],[1403,1153]),
  (scl [-37,-49,-17],[1717,517]),
  (scl [-38,-127],[1717,741])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-97,-21],[1403,1371]),
  (scl [-21,46,-51],[1748,1542]),
  (scl [47,46,236,-21,-16],[1748,1547]),
  (scl [-43,46],[1748,1554]),
  (scl [-50,28,225,-226],[1748,1608]),
  (scl [-21,46,233],[1748,1664]),
  (scl [-79,49,46],[1748,1674]),
  (scl [-51,-16,-228,-237],[1772,1774,1320,721,1223,518,1139,1758,1585,359,1299,1010,350,1776,26,1087,1187,1296,750,529,528,1034,773,520,1297,1194,128,127,1771,537,1302,608,1094,526,1738,1204,530,531,735,774,28]),
  (scl [-16,-228,-237],[1772,1774,1320,721,1223,518,1139,351,1758,1790,19,134,26,1319,1318,920,758,1776,368]),
  (scl [-233,-17,-228,-237],[337,333,1772,1774,721,1786,1320,1223,1139,1758,134,129,26,1304,1219,757,17]),
  (scl [-17,-228,-237],[1772,1774,1320,721,1223,1139,351,1758,1792,19,1760,1762,1299,736,1170,350,1296,1781,1298,1297,26,1293,1087,1451,1687,127]),
  (scl [-228,-237],[1758,1772,1774,351,1139,495,1223,1320,1791,1793,12,57,59,19,26,1299]),
  (scl [-44,230,-46,-51,-21],[1396,1104,1451,1090,1087,1782,1086,1392,1028,999,946,1010,1470,16,1103,1439,990,1368,1]),
  (scl [233,16,-237],[1794,14,290,1774,1577,341,288,19,1788,1010,1090,1396,1107,543,946,999,1028,1531,1087,1104,1773,44,1782,47,1795,1582,1443,1098,506,1434,927,1430,16,1103,926,935,28]),
  (scl [-225,16,-237],[1796,1794,14,1361,407,290,1774,1390,1260,1259,1258,289,53,96,110,124,121,12,1531,27,333,1244,1349,1442,1557,1409,1778,1085,1566]),
  (scl [-42,236,77,-21],[503,1235,1105,1731]),
  (scl [16,-237],[1794,14,290,1774,1231,289,288,1366,1796,1797,1773,1510,338,459,461,1186,1191,541,542,543,12,1397,1786,1784,200,195,213,215,1384,1086,1015,1382,1798,1341,1555,431,458,460,473,924,624,1544,16,695,1014,1776,539]),
  (scl [-37,27,26,31,25,28,23,229],[1118,1738]),
  (scl [-233,-237],[1799,1530,1101,1794,14,290,1774,1390,1783,1281,1260,1259,1258,96,104,110,124,121,27,1557,1409,1085,1388,1733,1105,1132,1140,1000,1387,505,524,913,706,822,504,499,1291,910,1800,532,1771,1383,1560]),
  (scl [-52,-237],[1794,14,341,1801,19,1090,1087,1086,1396,1788,1799,1417,1418,1419,845,4]),
  (scl [58,-237],[1802,1794,14,341,1801,19,1799,1396,1102,1767,290,1774,1530,1788,1795,105,1090,1087,1106,781,753,683,1192,1383,1086,1415,1101,826,424,420,1385,1777,1369]),
  (scl [-237],[1794,14,341,1799,1801,19,1788,1090,1396,1392,1086,1087,1803,1386,1100,1103,990,1368,1]),
  (scl [-21,-137,-136,-128],[1454,1433,1384,1784,1392,990,1368,1]),
  (scl [-46,-137,-136,-128],[1804,1805,1444,1454,1433,990,2,7,991,1479,1007,23]),
  (scl [-32,-128,-16],[1804,1454,1780,1100,1103,1805,1444,1806,1761,1789,1007,23]),
  (scl [46,-128],[1804,1454,1780,1433,1761,1789,1007,23,1444,1384,1784]),
  (scl [-52,-230,-128,-16],[1804,1808,721,1774,1454,1433,1584,1530,1419,845,1418,4,882,14,1444,955,63,1581,19,23,956,970,971,972,973,969,28]),
  (scl [-57,-230,-128,-16],[1808,721,1774,1106,1454,1530,1101,593,781,1482,14,19,63])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [-234,-230,-128,-16],[1808,721,1774,1102,1530,64,105,102,14,1767,19,341]),
  (scl [60,-128,-16],[1808,1106,753,1101,826,721,1774,1001,1028,1433,1807,1386,1385,1369,1104,532,1383,1102,473,1093,1088,888,1454,424,420,1530,1091,16,1809,1810,1811,1777,1415,1483,14,955,19,63]),
  (scl [-128,-16],[1808,1106,1812,683]),
  (scl [-80,-60,-16],[683,1106,1101,1077,1242,397,1776,1129]),
  (scl [-60,-16],[1804,1813,1085,1530,1101,1150,442,595,683,1300,1077,1106,526,1789,1814,23,1314,1444,1774,1281,1783,1382,1788,1442,1111,1161,1785,1776,95,122,103,1264,1307,933,1357,1364,1437,1438,1779,1092,769,1771,875]),
  (scl [49,-81,46,-16],[1444,1788,1390,1260,1259,1258,1314,1774,1815,1091,1813,1085,1101,424,420,1530,1435,1096,1785,1776,123,95,119,1307,933,1124,368,1357,1364,27,423,602,1322,578,498,1351,1389,1409,1800,1559,1142,433,1143,1144,1777]),
  (scl [37,55,57,54,-41,26,27,36,35,39,31,25,99,94,96,-233,-227,-21,-16],[1381,884,1390,1783,1281,1260,1259,1258,1815,1091,1813,1085,1101,424,420,1530,1451,532,1383,1560,537,1559,1095,98,92,97,16,27,1779,1413]),
  (scl [-229,-37,-41,99,94,96,-233,-227,-21,-16],[884,1390,1783,1281,1260,1259,1258,1530,1093,98,97,27,1779,1406]),
  (scl [-81,46,-16],[1813,1085,1530,1314,1444,1774,1258,1259,1260,1281,1783,1390,369,1788,1442,1161,1816,1184,1185,1187,1296,750,510,934,1441,938,939,920,1394,884,707,533,1817,306,1116,1818,1576,1409,1548,27,1779,125]),
  (scl [-79,-228,46,-225],[1397,367,715,719,1080,1581,1789,1105,1774,512,1778,80]),
  (scl [-233,-236,105,102,103,-228,-225],[80,132,1774,26,1317]),
  (scl [46,-16],[1804,1813,1218,1530,1397,1819,1361,14,1820,23,1136,1137,386,1242,676,1453,397,1129,1105,1776,1184,1185,512,920,1398,1477,1161,1778,1821,19,351,1481,1774,85,86,26,1125,1045,1480,1401,1779,1135,1410]),
  (scl [21,-16],[1804,1822,721,1774,1813,1388,300,1107,1582,1218,1465,1448,1447,1530,14,1444,72,69,1581,23,386,19,1466,1468,1469,1467,1161,1779]),
  (scl [-16],[300,1530,1813,1085,1388,1822,1107,612,613,721,796,797,1106,912,1033,1035,1582,1774,1348,1823,341,1258,1259,1260,1390,1396,1550,27,19,1409,93,109,1800,1575]),
  (scl [-71],[1824,1366]),
  (scl [-24,231,45,41,42,43],[1166,513,17]),
  (scl [-30,36,37,38,230,35,39,34],[301,501,16]),
  (scl [-29,36,37,38,230,35,39,34,-21],[1577,322,16,1372,853,1373,1374,1375,1472,28]),
  (scl [-27,36,37,38,230,35,39,34],[475,1067,16]),
  (scl [-31,231,41,42,43],[945,1686]),
  (scl [36,37,31,24,28,23,229,230,35,39,34,-21],[1095,1395,1827,1828,1829,1775,960,1440,16]),
  (scl [-74,-225,-233,-21],[1824,290,1774,1390,1260,1259,1258,1262,959,1236,1442,1233,946,999,1028,1531,1395,54,43,46,42,27,1557,1409,1085,1826,1830,1380,1831,608,942,1800]),
  (scl [-34,41,42,231,235,24,23,27,31,26,229,25,46,-21],[1825,1341,1808,1085,1786,1361,1231,1091,708,1012,816,595,1555,431,458,476,21,1775,434]),
  (scl [41,42,231,230,235,24,23,27,31,26,229,25,46,-21],[1341,1379,1808,1085,1800,1380,1382,1786,1833,1831,473,746,17]),
  (scl [-226,24,23,27,31,26,229,25,-225,-233,-21],[1832,1392,1808,1085,1800,1380,1382,1397,290,1774,51,43,52,46,1798,1834,447,508,1831]),
  (scl [24,23,27,31,26,229,25,-225,-233,-21],[1824,1832,1392,1808,1085,1800,1380,290,1774,289,1835,12,333,581,1570,1569,99]),
  (scl [-17,37,23,229,-225,-233,-21],[1832,1392,1808,1085,1397,1161,1361,407,290,1774,1783,1281,333,1256,1349,1570,109,111,1778,1105,1132,1337,1108,1779]),
  (scl [23,27,31,26,229,25,-225,-233,-21],[1824,1832,1392,1808,1085,1786,1397,1361,407,290,1774,289,1800,1836,1166,513,1837,12,52,46,1798,1555,1237,756,1778,1435])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC27 : List Step := [
  (scl [-242,-225,-233,-21],[1824,1832,1392,1397,1161,1361,407,290,1774,289,54,123,12,1349,1537,1778]),
  (scl [31,26,229,25,-225,-233,-21],[1824,1382,1832,1392,1808,1390,1260,1258,1259,1839,27,1409,290,1774,289,1380,1838,426,427,448,475,608,1067,16,1837,43,12]),
  (scl [-31,229,-225,-233,-21],[1824,1832,1392,1808,1390,1260,1258,1259,1839,27,1409,1786,290,1774,289,477,499,580,1830,1837,46,12]),
  (scl [-26,46,-21],[1307,939,1776,1435,1096]),
  (scl [229,25,-225,-233,-21],[1832,1392,1842,1841,1840]),
  (scl [-229,-225,-233,-21],[1824,1832,1392,1397,1161,1361,407,290,1774,1783,1281,289,95,97,42,12,1256,1349,1778,1105,1132,1337,1108,1779]),
  (scl [-225,-233,-21],[1824,290,1774,1390,1260,1259,1258,289,1832,1392,1786,1808,1839,27,1409,1844,1843,1151,1162,609,1338,944,1351,1837,17,12,46]),
  (scl [75,236,46,-21],[1442,1397,1361,407,1096,1778,512,1018,1776]),
  (scl [-231,37,-233,-21],[1824,1825,288,1845,1773,543,1808,1085,1015,1382,1397,289,338,12,541,1186,461,459,290,1774,1231,193,199,198,1798,1341,1846,1105,1000,695,504,1737,16]),
  (scl [-42,-14,-21],[543,503,1019,509,1776]),
  (scl [23,229,-233,-21],[288,1845,1773,1848,543,1808,1085,1015,1842,1786,542,1510,1553,1555,1847,477,608,1800]),
  (scl [229,-233,-21],[1824,288,1845,1773,543,1442,1161,1808,1085,289,338,12,290,1774,1390,1260,1259,1258,1849,1409,27,216,217,201,214,1846,1545,1105]),
  (scl [-233,-21],[1824,1825,290,1774,1231,289,288,1845,1773,1510,338,1186,1191,542,543,1078,12,421,1786,1848,1341,1850,187,190,189,1555,1846,431,458,1105,21,695]),
  (scl [-21],[1824,288,290,341,1258,1259,1260,1390,1577,1774,1851,1788,19,1107,543,946,999,1028,1531,1010,1090,1396,1773,1087,1104,1557,1782,27,45,48,1795,1582,1443,1098,506,1434,927,1430,16,1103,926,935,28]),
  (scl [228],[1852,14]),
  (scl [-81],[1852,1444]),
  (scl [-18],[1854,1804,1676]),
  (scl [-46,-229,-50],[1824,1853,351,1774,987,543,1531,1773,29]),
  (scl [-225,-229,233],[1804,1854,1853,1855,1824,1581,23,386,19,1856,1397,360,1105,351,1774,29,60,12,1629]),
  (scl [-229,233],[1804,1854,1855,1824,1581,23,386,19,987,1856,1808,1085,1857,1773,1787,338,12]),
  (scl [225,-50],[1855,1824,987,1773,338,543,12,1808,1787,1085]),
  (scl [-63,72,66,68,69,64,235,67],[1825,751,1076,21]),
  (scl [46,-226,233],[1853,1804,1854,1824,1825,1581,23,386,19,351,1774,1859,36,35,793,1341,360,1105,676,1242,1397,1776,512,1599,1778,431,458,1240,817,1239,1860,1615,727,728,21]),
  (scl [-44,38,-128,-46,230,233],[1804,1854,1454,1104,999,946,1581,23,386,19,1022,1011,1436,16,1103,1439,1806]),
  (scl [-226,233,231],[1804,1854,1853,1581,23,386,19,1859,351,1774,1022,793,784,1011,30,1861,612,613,946,999,1606,1826,1104,1433,1454,1095,1862,1574,1098,506,16,1103,1066,1461,1065,8]),
  (scl [233,231],[1854,1804,1855,1824,1853,1581,23,386,1011,19,351,360,784,793,1022,1774,1105,1858,1859,1863,12,1531,333,1244,1760,1762,700,1781,1808,1830,1629,480,1187,1451,1085,65,1826,581,1567]),
  (scl [226,-233],[1855,1824,1854,1804,1853,1759,12,1531,338,1244,1773,1820,23,1136,1137,1453,819,1821,1476,1629,1105]),
  (scl [-225,46,-233],[1853,1854,1804,1865,33,1820,58,1774,23,1139,1223,1320,1137,26])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC28 : List Step := [
  (scl [-20,-80,77,-233],[1853,1453,676,1137,1136,1865,518,1223,720,1313,1105,26,1778,225]),
  (scl [-74,-80,225],[1478,1039,1773]),
  (scl [75,74,236,76,48,46],[1397,1096,1778,1776,512]),
  (scl [-44,66,-14,68,67,235],[1825,431,458,1617]),
  (scl [-80,46,231],[1853,1825,1864,1866,1786,1397,1865,1242,676,1867,1774,168,167,1868,1869,1105,392,997,503,993,1773,1510,1186,542,695,1870,17,463,1308,1617]),
  (scl [46,231],[1854,1804,1853,1864,1865,1871,23,367,1243,715,719,1080,1105,1774,1869,168]),
  (scl [231],[1853,1864,1865,1872,543,721,992,1774,1773,33]),
  (scl [-226,-233],[1804,1854,1853,1873,150,1774,719,1312,1867,23]),
  (scl [-233],[1865,1874]),
  (scl [-79],[1875,1581]),
  (scl [80],[1876,1804,1854,23]),
  (scl [-51],[1877,386]),
  (scl [50],[1878,1875,19]),
  (scl [-20],[1879,351]),
  (scl [-47],[1879,360]),
  (scl [225],[1879,1859]),
  (scl [227],[1880,1774]),
  (scl [-75],[1881,1105]),
  (scl [-226],[1882,1853,1873,1883,31]),
  (scl [-236],[1882,1853,1883,1873,70]),
  (scl [17],[1885,1824,1855,12]),
  (scl [-77],[1887,1244]),
  ([],[1887,1888,1884,1877,1886,1629])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24,traceTableC25,traceTableC26,traceTableC27,traceTableC28].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC2 : conflictTableC2.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC3 : conflictTableC3.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC4 : conflictTableC4.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC5 : conflictTableC5.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC6 : conflictTableC6.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC7 : conflictTableC7.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC8 : conflictTableC8.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC9 : conflictTableC9.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC10 : conflictTableC10.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC11 : conflictTableC11.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC12 : conflictTableC12.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC13 : conflictTableC13.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC14 : conflictTableC14.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC15 : conflictTableC15.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC16 : conflictTableC16.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC17 : conflictTableC17.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC18 : conflictTableC18.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC19 : conflictTableC19.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC20 : conflictTableC20.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC21 : conflictTableC21.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC22 : conflictTableC22.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC23 : conflictTableC23.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC24 : conflictTableC24.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC25 : conflictTableC25.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC26 : conflictTableC26.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC27 : conflictTableC27.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC28 : conflictTableC28.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC29 : conflictTableC29.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC30 : conflictTableC30.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC31 : conflictTableC31.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC32 : conflictTableC32.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC33 : conflictTableC33.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC34 : conflictTableC34.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC35 : conflictTableC35.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC36 : conflictTableC36.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC37 : conflictTableC37.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC38 : conflictTableC38.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC39 : conflictTableC39.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC40 : conflictTableC40.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC41 : conflictTableC41.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC42 : conflictTableC42.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC43 : conflictTableC43.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC44 : conflictTableC44.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC45 : conflictTableC45.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC46 : conflictTableC46.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC47 : conflictTableC47.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC48 : conflictTableC48.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC49 : conflictTableC49.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC2 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC3 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC4 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC5 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC6 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC7 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC8 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC9 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC10 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC11 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC12 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC13 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC14 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC15 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC16 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC17 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC18 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC19 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC20 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC21 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC22 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC23 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC24 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC25 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC26 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC27 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC28 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC29 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC30 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC31 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC32 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC33 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC34 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC35 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC36 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC37 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC38 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC39 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC40 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC41 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC42 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC43 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC44 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC45 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC46 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC47 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC48 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC49 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L1100
namespace FLTrial.K9L1100
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,3,4,6,7,9,10] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,4,6,7,9,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,6,7,10,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,7,8,10,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,4,5,7,8,10,11] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,2,3,5,7,8,9,10,11] [⟨141,-1⟩,⟨160,-1⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,1,2,3,4,6,7,9,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨194,-1⟩],
  .ray [0,1,2,3,4,6,8,10,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨194,-1⟩],
  .ray [0,2,3,5,7,8,9,10,12] [⟨141,-1⟩,⟨160,-1⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨201,-2⟩],
  .ray [0,2,4,6,8,9,10,11,12] [⟨127,-2⟩,⟨128,-2⟩,⟨129,-2⟩,⟨203,-1⟩,⟨204,-2⟩,⟨202,-1⟩,⟨201,-2⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [2,3,4,5,6],
  .capacity [2,3,4,5,7],
  .capacity [2,3,4,5,8],
  .capacity [2,3,4,5,9]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [2,3,4,5,10],
  .capacity [2,3,4,5,11],
  .capacity [2,3,4,5,12],
  .capacity [2,3,4,5,13],
  .capacity [2,3,4,5,14],
  .capacity [2,3,4,5,16],
  .capacity [2,3,4,5,17],
  .capacity [2,3,4,5,19],
  .capacity [2,3,4,5,20],
  .capacity [2,3,4,6,10],
  .capacity [2,3,4,7,10],
  .capacity [2,3,4,7,14],
  .capacity [2,3,4,7,19],
  .capacity [2,3,4,8,10],
  .capacity [2,3,4,8,14],
  .capacity [2,3,4,8,19]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [2,3,4,9,10],
  .capacity [2,3,4,9,19],
  .capacity [2,3,4,10,12],
  .capacity [2,3,4,10,13],
  .capacity [2,3,4,10,14],
  .capacity [2,3,4,10,19],
  .capacity [2,3,4,10,20],
  .capacity [2,3,4,19,20],
  .capacity [2,3,5,10,14],
  .capacity [2,3,5,10,17],
  .capacity [2,3,5,14,17],
  .capacity [2,4,5,6,13],
  .capacity [2,4,5,6,14],
  .capacity [2,4,5,7,9],
  .capacity [2,4,5,7,10],
  .capacity [2,4,5,7,11]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [2,4,5,7,13],
  .capacity [2,4,5,7,14],
  .capacity [2,4,5,7,20],
  .capacity [2,4,5,8,9],
  .capacity [2,4,5,8,10],
  .capacity [2,4,5,8,13],
  .capacity [2,4,5,8,14],
  .capacity [2,4,5,8,16],
  .capacity [2,4,5,8,20],
  .capacity [2,4,5,9,10],
  .capacity [2,4,5,9,13],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,9,17],
  .capacity [2,4,5,9,19],
  .capacity [2,4,5,9,20],
  .capacity [2,4,5,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [2,4,5,10,14],
  .capacity [2,4,5,10,20],
  .capacity [2,4,5,11,14],
  .capacity [2,4,5,13,14],
  .capacity [2,4,5,13,16],
  .capacity [2,4,5,13,17],
  .capacity [2,4,5,13,19],
  .capacity [2,4,5,14,16],
  .capacity [2,4,5,14,17],
  .capacity [2,4,5,14,19],
  .capacity [2,4,5,14,20],
  .capacity [2,4,6,7,10],
  .capacity [2,4,6,8,10],
  .capacity [2,4,6,9,10],
  .capacity [2,4,6,10,13],
  .capacity [2,4,6,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [2,4,6,10,16],
  .capacity [2,4,6,10,19],
  .capacity [2,4,7,8,10],
  .capacity [2,4,7,9,14],
  .capacity [2,4,7,9,19],
  .capacity [2,4,7,10,11],
  .capacity [2,4,7,10,13],
  .capacity [2,4,7,10,14],
  .capacity [2,4,7,11,19],
  .capacity [2,4,7,19,20],
  .capacity [2,4,8,9,10],
  .capacity [2,4,8,10,11],
  .capacity [2,4,8,10,13],
  .capacity [2,4,8,10,14],
  .capacity [2,4,8,10,16],
  .capacity [2,4,8,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [2,4,9,10,13],
  .capacity [2,4,9,10,14],
  .capacity [2,4,9,10,16],
  .capacity [2,4,9,10,19],
  .capacity [2,4,9,13,19],
  .capacity [2,4,9,19,20],
  .capacity [2,4,10,11,13],
  .capacity [2,4,10,11,16],
  .capacity [2,4,10,13,14],
  .capacity [2,4,10,13,16],
  .capacity [2,4,10,13,19],
  .capacity [2,4,10,14,19],
  .capacity [2,4,10,16,19],
  .capacity [2,4,17,19,20],
  .capacity [2,5,6,14,17],
  .capacity [2,5,7,14,17]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [2,5,8,10,14],
  .capacity [2,5,9,10,14],
  .capacity [2,5,9,14,17],
  .capacity [2,5,10,13,17],
  .capacity [2,5,10,13,20],
  .capacity [2,5,10,14,17],
  .capacity [2,5,10,14,20],
  .capacity [2,5,14,17,20],
  .capacity [3,4,5,6,8],
  .capacity [3,4,5,6,9],
  .capacity [3,4,5,6,10],
  .capacity [3,4,5,6,12],
  .capacity [3,4,5,6,13],
  .capacity [3,4,5,6,14],
  .capacity [3,4,5,6,20],
  .capacity [3,4,5,7,9]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [3,4,5,7,10],
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,7,16],
  .capacity [3,4,5,7,19],
  .capacity [3,4,5,8,9],
  .capacity [3,4,5,8,10],
  .capacity [3,4,5,8,12],
  .capacity [3,4,5,8,13],
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,16],
  .capacity [3,4,5,8,17],
  .capacity [3,4,5,8,19],
  .capacity [3,4,5,8,20],
  .capacity [3,4,5,9,10],
  .capacity [3,4,5,9,12],
  .capacity [3,4,5,9,13]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,15],
  .capacity [3,4,5,9,16],
  .capacity [3,4,5,9,17],
  .capacity [3,4,5,9,19],
  .capacity [3,4,5,9,20],
  .capacity [3,4,5,10,12],
  .capacity [3,4,5,10,13],
  .capacity [3,4,5,10,14],
  .capacity [3,4,5,10,17],
  .capacity [3,4,5,10,19],
  .capacity [3,4,5,10,20],
  .capacity [3,4,5,11,14],
  .capacity [3,4,5,12,13],
  .capacity [3,4,5,12,14],
  .capacity [3,4,5,12,16]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [3,4,5,12,17],
  .capacity [3,4,5,13,14],
  .capacity [3,4,5,13,17],
  .capacity [3,4,5,13,19],
  .capacity [3,4,5,13,20],
  .capacity [3,4,5,14,16],
  .capacity [3,4,5,14,17],
  .capacity [3,4,5,14,19],
  .capacity [3,4,5,16,17],
  .capacity [3,4,5,17,20],
  .capacity [3,4,6,8,10],
  .capacity [3,4,6,9,10],
  .capacity [3,4,6,10,12],
  .capacity [3,4,6,10,13],
  .capacity [3,4,6,10,19],
  .capacity [3,4,6,10,20]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [3,4,7,8,10],
  .capacity [3,4,7,9,10],
  .capacity [3,4,7,10,14],
  .capacity [3,4,8,9,10],
  .capacity [3,4,8,9,19],
  .capacity [3,4,8,10,12],
  .capacity [3,4,8,10,13],
  .capacity [3,4,8,10,14],
  .capacity [3,4,8,10,19],
  .capacity [3,4,8,10,20],
  .capacity [3,4,8,12,19],
  .capacity [3,4,8,19,20],
  .capacity [3,4,9,10,12],
  .capacity [3,4,9,10,13],
  .capacity [3,4,9,10,14],
  .capacity [3,4,9,10,16]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [3,4,9,10,19],
  .capacity [3,4,9,10,20],
  .capacity [3,4,9,13,19],
  .capacity [3,4,9,19,20],
  .capacity [3,4,10,12,14],
  .capacity [3,4,10,12,19],
  .capacity [3,4,10,13,14],
  .capacity [3,4,10,13,19],
  .capacity [3,4,10,16,19],
  .capacity [3,5,6,10,14],
  .capacity [3,5,7,10,14],
  .capacity [3,5,8,10,14],
  .capacity [3,5,8,14,17],
  .capacity [3,5,9,10,13],
  .capacity [3,5,9,10,14],
  .capacity [3,5,9,14,17]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [3,5,10,13,17],
  .capacity [3,5,10,14,15],
  .capacity [3,5,10,14,17],
  .capacity [3,5,10,17,20],
  .capacity [4,5,6,8,13],
  .capacity [4,5,6,9,14],
  .capacity [4,5,6,10,14],
  .capacity [4,5,6,13,14],
  .capacity [4,5,6,13,17],
  .capacity [4,5,7,9,13],
  .capacity [4,5,7,9,14],
  .capacity [4,5,8,9,13],
  .capacity [4,5,8,9,14],
  .capacity [4,5,8,10,13],
  .capacity [4,5,8,10,14],
  .capacity [4,5,8,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [4,5,8,13,14],
  .capacity [4,5,8,13,16],
  .capacity [4,5,8,13,17],
  .capacity [4,5,9,10,13],
  .capacity [4,5,9,10,14],
  .capacity [4,5,9,10,16],
  .capacity [4,5,9,13,14],
  .capacity [4,5,9,13,16],
  .capacity [4,5,9,13,17],
  .capacity [4,5,9,13,19],
  .capacity [4,5,9,14,17],
  .capacity [4,5,9,14,19],
  .capacity [4,5,10,13,14],
  .capacity [4,5,10,13,16],
  .capacity [4,5,10,13,17],
  .capacity [4,5,10,13,19]
]
set_option maxHeartbeats 0 in
theorem oksource15 : source15.all checkSource = true := by decide +kernel
noncomputable def source16 : List Source := [
  .capacity [4,5,10,14,16],
  .capacity [4,5,10,14,17],
  .capacity [4,5,10,14,19],
  .capacity [4,5,10,17,20],
  .capacity [4,5,13,14,17],
  .capacity [4,5,13,14,19],
  .capacity [4,5,13,17,20],
  .capacity [4,6,8,10,20],
  .capacity [4,6,10,16,20],
  .capacity [4,8,10,13,16],
  .capacity [4,8,10,13,20],
  .capacity [4,8,10,16,19],
  .capacity [4,9,10,13,19],
  .capacity [4,9,13,16,19],
  .capacity [4,9,13,19,20],
  .capacity [5,6,9,14,17]
]
set_option maxHeartbeats 0 in
theorem oksource16 : source16.all checkSource = true := by decide +kernel
noncomputable def source17 : List Source := [
  .capacity [5,6,10,14,17],
  .capacity [5,6,14,17,19],
  .capacity [5,8,9,10,14],
  .capacity [5,8,9,14,17],
  .capacity [5,8,10,13,17],
  .capacity [5,8,10,14,17],
  .capacity [5,9,10,13,17],
  .capacity [5,9,10,14,17],
  .capacity [5,10,14,17,19],
  .capacity [5,10,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource17 : source17.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14,source15,source16,source17].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource5 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource6 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource7 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource8 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource9 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource10 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource11 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource12 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource13 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource14 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource15 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource16 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource17 s hm)
noncomputable def units : List Lit := scl [1,7,-12,-19]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 222) ++ units.map (fun l => [l]) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 9))
    (h0 : a 0 = 0) (hg : (range 9).gcd a = 1) (hl : 16 ≤ a 8)
    (hseven : 9 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 222 (fun j => gap a j) (flagAssign a 9 222)) l) :
    20 ≤ (restrictedSumset ((range 9).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 9 222) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 222 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K9L1100

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L1100_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1100_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1100_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1100_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L1100 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3⟩ := hb
  apply FLTrial.K9L1100.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,true), (7,true), (12,false), (19,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact (br_K9L1100_1 a h0).2 c0
  · exact (br_K9L1100_7 a h0).2 c1
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9L1100_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9L1100_19 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H4_R1.H1 := FLTrial.Step.S9_K9L1100
