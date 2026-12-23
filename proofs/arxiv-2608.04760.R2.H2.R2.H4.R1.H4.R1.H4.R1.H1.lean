import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1_H4_R1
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
namespace FLTrial.K9RefinedL10000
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
  scl [-127,-128,-179,-178,-177,-176,-175],
  scl [-127,-128,-179,-178,-177,-176,-201],
  scl [-180,-205,-129,-203,-204,-202,-201],
  scl [-161,-209,-210,-144,-208,-207,-206],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [239,94,95,96,97,98,99,100,101]
]
noncomputable def baseTableC1 : List Clause := [
  scl [240,102,103,104,105],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-224,-225,-226,-227,-228],
  scl [-224,-225,-226,-227,-230],
  scl [-224,-225,-226,-227,-231],
  scl [-224,-225,-226,-227,-232],
  scl [-224,-225,-226,-227,-233],
  scl [-224,-225,-226,-227,-240],
  scl [-224,-225,-226,-227,-242],
  scl [-224,-225,-227,-228,-229],
  scl [-224,-225,-227,-228,-230],
  scl [-224,-225,-227,-228,-231],
  scl [-224,-225,-227,-228,-232],
  scl [-224,-225,-227,-228,-233],
  scl [-224,-225,-227,-228,-236],
  scl [-224,-225,-227,-228,-237],
  scl [-224,-225,-227,-228,-243],
  scl [-224,-225,-227,-229,-233],
  scl [-224,-225,-227,-229,-240]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-224,-225,-227,-229,-242],
  scl [-224,-225,-227,-230,-233],
  scl [-224,-225,-227,-230,-240],
  scl [-224,-225,-227,-230,-242],
  scl [-224,-225,-227,-231,-233],
  scl [-224,-225,-227,-232,-233],
  scl [-224,-225,-227,-232,-236],
  scl [-224,-225,-227,-232,-240],
  scl [-224,-225,-227,-232,-242],
  scl [-224,-225,-227,-233,-234],
  scl [-224,-225,-227,-233,-236],
  scl [-224,-225,-227,-233,-239],
  scl [-224,-225,-227,-233,-240],
  scl [-224,-225,-227,-233,-242],
  scl [-224,-225,-227,-240,-242],
  scl [-224,-225,-228,-232,-233],
  scl [-224,-225,-228,-232,-237],
  scl [-224,-225,-228,-233,-236],
  scl [-224,-225,-228,-233,-237],
  scl [-224,-226,-227,-228,-230]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-224,-226,-227,-228,-231],
  scl [-224,-226,-227,-228,-232],
  scl [-224,-226,-227,-228,-233],
  scl [-224,-226,-227,-228,-235],
  scl [-224,-226,-227,-228,-236],
  scl [-224,-226,-227,-228,-237],
  scl [-224,-226,-227,-228,-240],
  scl [-224,-226,-227,-229,-233],
  scl [-224,-226,-227,-230,-232],
  scl [-224,-226,-227,-230,-233],
  scl [-224,-226,-227,-231,-232],
  scl [-224,-226,-227,-231,-233],
  scl [-224,-226,-227,-231,-235],
  scl [-224,-226,-227,-232,-233],
  scl [-224,-226,-227,-232,-236],
  scl [-224,-226,-227,-233,-235],
  scl [-224,-226,-227,-233,-236],
  scl [-224,-226,-227,-233,-238],
  scl [-224,-226,-227,-233,-242],
  scl [-224,-226,-228,-232,-237]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-224,-226,-228,-233,-236],
  scl [-224,-226,-228,-233,-237],
  scl [-224,-227,-228,-230,-232],
  scl [-224,-227,-228,-231,-236],
  scl [-224,-227,-228,-232,-236],
  scl [-224,-227,-228,-232,-237],
  scl [-224,-227,-228,-233,-236],
  scl [-224,-227,-228,-233,-237],
  scl [-224,-227,-228,-236,-237],
  scl [-224,-227,-229,-231,-233],
  scl [-224,-227,-229,-232,-236],
  scl [-224,-227,-231,-232,-233],
  scl [-224,-227,-231,-233,-236],
  scl [-224,-227,-231,-233,-238],
  scl [-224,-227,-231,-233,-239],
  scl [-224,-227,-231,-233,-240],
  scl [-224,-227,-232,-233,-236],
  scl [-224,-227,-232,-236,-240],
  scl [-224,-228,-229,-233,-237],
  scl [-224,-228,-230,-232,-237]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-224,-228,-231,-233,-237],
  scl [-224,-228,-232,-233,-236],
  scl [-224,-228,-232,-233,-237],
  scl [-224,-228,-233,-237,-239],
  scl [-225,-226,-227,-228,-229],
  scl [-225,-226,-227,-228,-230],
  scl [-225,-226,-227,-228,-231],
  scl [-225,-226,-227,-228,-232],
  scl [-225,-226,-227,-228,-233],
  scl [-225,-226,-227,-228,-234],
  scl [-225,-226,-227,-228,-235],
  scl [-225,-226,-227,-228,-236],
  scl [-225,-226,-227,-228,-237],
  scl [-225,-226,-227,-228,-240],
  scl [-225,-226,-227,-229,-233],
  scl [-225,-226,-227,-230,-231],
  scl [-225,-226,-227,-230,-232],
  scl [-225,-226,-227,-230,-233],
  scl [-225,-226,-227,-230,-240],
  scl [-225,-226,-227,-231,-232]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-225,-226,-227,-231,-233],
  scl [-225,-226,-227,-231,-240],
  scl [-225,-226,-227,-232,-233],
  scl [-225,-226,-227,-232,-236],
  scl [-225,-226,-227,-232,-240],
  scl [-225,-226,-227,-233,-234],
  scl [-225,-226,-227,-233,-235],
  scl [-225,-226,-227,-233,-236],
  scl [-225,-226,-227,-233,-240],
  scl [-225,-226,-228,-232,-237],
  scl [-225,-226,-228,-233,-236],
  scl [-225,-226,-228,-233,-237],
  scl [-225,-227,-228,-229,-231],
  scl [-225,-227,-228,-229,-232],
  scl [-225,-227,-228,-229,-233],
  scl [-225,-227,-228,-229,-236],
  scl [-225,-227,-228,-229,-237],
  scl [-225,-227,-228,-229,-240],
  scl [-225,-227,-228,-230,-231],
  scl [-225,-227,-228,-230,-232]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-225,-227,-228,-230,-233],
  scl [-225,-227,-228,-230,-234],
  scl [-225,-227,-228,-230,-236],
  scl [-225,-227,-228,-230,-237],
  scl [-225,-227,-228,-230,-240],
  scl [-225,-227,-228,-231,-232],
  scl [-225,-227,-228,-231,-233],
  scl [-225,-227,-228,-231,-236],
  scl [-225,-227,-228,-231,-237],
  scl [-225,-227,-228,-232,-233],
  scl [-225,-227,-228,-232,-236],
  scl [-225,-227,-228,-232,-237],
  scl [-225,-227,-228,-232,-240],
  scl [-225,-227,-228,-233,-234],
  scl [-225,-227,-228,-233,-236],
  scl [-225,-227,-228,-233,-237],
  scl [-225,-227,-228,-234,-237],
  scl [-225,-227,-228,-236,-237],
  scl [-225,-227,-229,-230,-233],
  scl [-225,-227,-229,-231,-233]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-225,-227,-229,-233,-234],
  scl [-225,-227,-229,-233,-240],
  scl [-225,-227,-230,-231,-233],
  scl [-225,-227,-230,-232,-236],
  scl [-225,-227,-230,-232,-240],
  scl [-225,-227,-230,-233,-234],
  scl [-225,-227,-230,-233,-236],
  scl [-225,-227,-230,-233,-240],
  scl [-225,-227,-230,-234,-240],
  scl [-225,-227,-231,-232,-233],
  scl [-225,-227,-231,-233,-234],
  scl [-225,-227,-231,-233,-236],
  scl [-225,-227,-231,-233,-240],
  scl [-225,-227,-232,-233,-236],
  scl [-225,-227,-232,-233,-240],
  scl [-225,-227,-232,-236,-240],
  scl [-225,-227,-233,-234,-236],
  scl [-225,-227,-233,-236,-240],
  scl [-225,-228,-229,-232,-237],
  scl [-225,-228,-229,-233,-236]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-225,-228,-229,-233,-237],
  scl [-225,-228,-230,-232,-237],
  scl [-225,-228,-230,-233,-237],
  scl [-225,-228,-231,-232,-233],
  scl [-225,-228,-231,-232,-237],
  scl [-225,-228,-231,-233,-236],
  scl [-225,-228,-231,-233,-237],
  scl [-225,-228,-232,-233,-236],
  scl [-225,-228,-232,-233,-237],
  scl [-225,-228,-232,-237,-239],
  scl [-225,-228,-232,-237,-240],
  scl [-225,-228,-233,-234,-237],
  scl [-225,-228,-233,-236,-237],
  scl [-225,-228,-233,-236,-240],
  scl [-225,-228,-233,-237,-240],
  scl [-225,-228,-233,-237,-243],
  scl [-226,-227,-228,-229,-231],
  scl [-226,-227,-228,-229,-232],
  scl [-226,-227,-228,-229,-237],
  scl [-226,-227,-228,-230,-231]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-226,-227,-228,-230,-232],
  scl [-226,-227,-228,-230,-233],
  scl [-226,-227,-228,-230,-235],
  scl [-226,-227,-228,-230,-237],
  scl [-226,-227,-228,-230,-240],
  scl [-226,-227,-228,-231,-232],
  scl [-226,-227,-228,-231,-233],
  scl [-226,-227,-228,-231,-236],
  scl [-226,-227,-228,-231,-237],
  scl [-226,-227,-228,-231,-240],
  scl [-226,-227,-228,-232,-233],
  scl [-226,-227,-228,-232,-235],
  scl [-226,-227,-228,-232,-236],
  scl [-226,-227,-228,-232,-237],
  scl [-226,-227,-228,-232,-240],
  scl [-226,-227,-228,-233,-235],
  scl [-226,-227,-228,-233,-236],
  scl [-226,-227,-228,-233,-237],
  scl [-226,-227,-228,-234,-237],
  scl [-226,-227,-228,-235,-236]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-226,-227,-228,-235,-237],
  scl [-226,-227,-228,-235,-240],
  scl [-226,-227,-228,-236,-237],
  scl [-226,-227,-228,-236,-240],
  scl [-226,-227,-228,-236,-242],
  scl [-226,-227,-229,-231,-233],
  scl [-226,-227,-229,-232,-233],
  scl [-226,-227,-229,-233,-235],
  scl [-226,-227,-230,-231,-233],
  scl [-226,-227,-230,-232,-233],
  scl [-226,-227,-230,-232,-240],
  scl [-226,-227,-230,-233,-235],
  scl [-226,-227,-230,-233,-236],
  scl [-226,-227,-231,-232,-233],
  scl [-226,-227,-231,-232,-236],
  scl [-226,-227,-231,-232,-240],
  scl [-226,-227,-231,-233,-235],
  scl [-226,-227,-231,-233,-236],
  scl [-226,-227,-231,-233,-240],
  scl [-226,-227,-231,-235,-240]
]
noncomputable def baseTableC12 : List Clause := [
  scl [-226,-227,-232,-233,-235],
  scl [-226,-227,-232,-233,-236],
  scl [-226,-227,-232,-233,-240],
  scl [-226,-227,-232,-236,-240],
  scl [-226,-227,-233,-235,-236],
  scl [-226,-227,-233,-235,-240],
  scl [-226,-227,-233,-236,-240],
  scl [-226,-228,-229,-232,-237],
  scl [-226,-228,-229,-233,-237],
  scl [-226,-228,-230,-232,-237],
  scl [-226,-228,-230,-233,-236],
  scl [-226,-228,-230,-233,-237],
  scl [-226,-228,-231,-232,-237],
  scl [-226,-228,-231,-233,-236],
  scl [-226,-228,-231,-233,-237],
  scl [-226,-228,-232,-233,-236],
  scl [-226,-228,-232,-233,-237],
  scl [-226,-228,-232,-235,-237],
  scl [-226,-228,-233,-236,-237],
  scl [-226,-228,-233,-237,-239]
]
noncomputable def baseTableC13 : List Clause := [
  scl [-226,-228,-233,-237,-240],
  scl [-226,-228,-233,-237,-242],
  scl [-227,-228,-229,-231,-236],
  scl [-227,-228,-229,-232,-236],
  scl [-227,-228,-229,-232,-237],
  scl [-227,-228,-229,-233,-237],
  scl [-227,-228,-229,-236,-237],
  scl [-227,-228,-230,-232,-236],
  scl [-227,-228,-230,-232,-237],
  scl [-227,-228,-230,-232,-240],
  scl [-227,-228,-230,-233,-237],
  scl [-227,-228,-231,-232,-236],
  scl [-227,-228,-231,-232,-237],
  scl [-227,-228,-231,-233,-236],
  scl [-227,-228,-231,-233,-237],
  scl [-227,-228,-231,-236,-237],
  scl [-227,-228,-232,-233,-236],
  scl [-227,-228,-232,-233,-237],
  scl [-227,-228,-232,-236,-237],
  scl [-227,-228,-232,-236,-240]
]
noncomputable def baseTableC14 : List Clause := [
  scl [-227,-228,-233,-236,-237],
  scl [-227,-228,-233,-237,-239],
  scl [-227,-228,-233,-237,-242],
  scl [-227,-228,-236,-237,-240],
  scl [-227,-228,-236,-237,-242],
  scl [-227,-229,-231,-233,-236],
  scl [-227,-229,-231,-233,-240],
  scl [-227,-229,-232,-233,-236],
  scl [-227,-230,-231,-233,-236],
  scl [-227,-230,-232,-233,-236],
  scl [-227,-231,-232,-233,-236],
  scl [-227,-231,-233,-236,-240],
  scl [-227,-232,-233,-236,-239],
  scl [-227,-232,-233,-236,-240],
  scl [-227,-232,-236,-239,-240],
  scl [-227,-232,-236,-239,-242],
  scl [-228,-229,-231,-233,-237],
  scl [-228,-230,-231,-233,-237],
  scl [-228,-230,-232,-233,-236],
  scl [-228,-230,-232,-233,-237]
]
noncomputable def baseTableC15 : List Clause := [
  scl [-228,-230,-232,-237,-239],
  scl [-228,-231,-232,-233,-236],
  scl [-228,-231,-232,-233,-237],
  scl [-228,-232,-233,-236,-240],
  scl [-228,-232,-233,-237,-239],
  scl [-228,-233,-237,-239,-242],
  scl [1],
  scl [-7],
  scl [-12],
  scl [-19],
  scl [-141]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12,baseTableC13,baseTableC14,baseTableC15].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [49,46], ⟨0, 0, [(46,1),(49,1)]⟩),
  (scl [2,1], ⟨0, 0, [(1,1),(2,-1)]⟩),
  (scl [21,11], ⟨0, 0, [(11,-1),(21,1)]⟩),
  (scl [21,15], ⟨0, 0, [(15,-1),(21,1)]⟩),
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [-59,1,33], ⟨59, 1, [(1,1),(33,-1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,29,16], ⟨0, 0, [(16,-1),(29,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [-60,1,34], ⟨60, 1, [(1,1),(34,-1)]⟩),
  (scl [-55,1,34,21], ⟨55, 1, [(1,-1),(21,1),(34,1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [-75,47,1], ⟨75, 1, [(1,1),(47,-1)]⟩),
  (scl [128,120,1,32,21], ⟨0, 0, [(21,-1),(32,1),(120,-1)]⟩),
  (scl [-71,1,16], ⟨71, 1, [(1,1),(16,-1)]⟩),
  (scl [-44,128,1,16], ⟨44, 1, [(1,-1),(16,-1),(128,1)]⟩),
  (scl [-12,128,1,37], ⟨12, 1, [(1,-1),(37,-1),(128,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [23,8], ⟨0, 0, [(8,-1),(23,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [22,8], ⟨0, 0, [(8,-1),(22,1)]⟩),
  (scl [36,27], ⟨0, 0, [(27,1),(36,-1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [39,25,8], ⟨0, 0, [(8,-1),(25,1),(39,1)]⟩),
  (scl [35,25,21,8], ⟨0, 0, [(8,-1),(21,1),(25,1),(35,-1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [36,26,8], ⟨0, 0, [(8,-1),(26,1),(36,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [39,26,21], ⟨0, 0, [(21,1),(26,-1),(39,-1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [36,31,21,8], ⟨0, 0, [(8,-1),(21,1),(31,-1),(36,1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [35,31,21], ⟨0, 0, [(21,-1),(31,1),(35,1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩),
  (scl [38,24,8], ⟨0, 0, [(8,-1),(24,1),(38,1)]⟩),
  (scl [38,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(38,1)]⟩),
  (scl [16,9], ⟨0, 0, [(9,-1),(16,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [16,14], ⟨0, 0, [(14,-1),(16,1)]⟩),
  (scl [48,44,21,16], ⟨0, 0, [(16,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [75,-47,1], ⟨47, 1, [(1,1),(75,-1)]⟩),
  (scl [-65,46,1,16], ⟨65, 1, [(1,-1),(16,1),(46,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [-77,46,1], ⟨77, 1, [(1,1),(46,-1)]⟩),
  (scl [-78,47,44,1,21,16], ⟨78, 1, [(1,1),(16,-1),(21,1),(44,-1),(47,-1)]⟩),
  (scl [-70,47,1,21,16], ⟨70, 1, [(1,1),(16,-1),(21,1),(47,-1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [127,44,17], ⟨0, 0, [(17,-1),(44,-1),(127,1)]⟩),
  (scl [127,48,21], ⟨0, 0, [(21,1),(48,1),(127,-1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [17,14], ⟨0, 0, [(14,-1),(17,1)]⟩),
  (scl [17,10], ⟨0, 0, [(10,-1),(17,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [51,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [17,15], ⟨0, 0, [(15,-1),(17,1)]⟩),
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [20,11], ⟨0, 0, [(11,-1),(20,1)]⟩),
  (scl [49,25,13], ⟨0, 0, [(13,1),(25,-1),(49,-1)]⟩),
  (scl [46,25,8], ⟨0, 0, [(25,-1),(46,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [49,29,17,13], ⟨0, 0, [(13,1),(17,-1),(29,1),(49,-1)]⟩),
  (scl [49,26,8], ⟨0, 0, [(8,1),(26,-1),(49,-1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [37,31,17], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [36,28,20,8], ⟨0, 0, [(8,-1),(20,1),(28,-1),(36,1)]⟩),
  (scl [81,1,18], ⟨0, 0, [(1,1),(18,-1),(81,-1)]⟩),
  (scl [-67,48,1,16], ⟨67, 1, [(1,1),(16,-1),(48,1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [67,41,1], ⟨0, 0, [(1,-1),(41,1),(67,1)]⟩),
  (scl [-70,41,1], ⟨70, 1, [(1,1),(41,-1)]⟩),
  (scl [-66,47,1,16], ⟨66, 1, [(1,-1),(16,1),(47,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (scl [51,127,18], ⟨0, 0, [(18,-1),(51,-1),(127,1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [72,56,50], ⟨0, 0, [(50,1),(56,1),(72,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [74,62,50,17,13], ⟨0, 0, [(13,1),(17,-1),(50,-1),(62,1),(74,1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [37,27,17], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [45,30,17,13], ⟨0, 0, [(13,1),(17,-1),(30,1),(45,-1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [44,36,17,13], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [52,29], ⟨0, 0, [(29,1),(52,1)]⟩),
  (scl [54,29,17], ⟨0, 0, [(17,-1),(29,1),(54,1)]⟩),
  (scl [60,72,29], ⟨0, 0, [(29,1),(60,-1),(72,1)]⟩),
  (scl [63,51,67], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [51,35,13], ⟨0, 0, [(13,1),(35,-1),(51,-1)]⟩),
  (scl [13,8,-92], ⟨92, 1, [(8,1),(13,-1)]⟩),
  (scl [44,13,8,-28], ⟨28, 1, [(8,-1),(13,1),(44,1)]⟩),
  (scl [-85,55,8], ⟨85, 1, [(8,1),(55,-1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [51,55,-61,17], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩),
  (scl [70,25,8], ⟨0, 0, [(8,1),(25,-1),(70,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [54,25], ⟨0, 0, [(25,-1),(54,1)]⟩),
  (scl [52,25,17], ⟨0, 0, [(25,-1),(52,1)]⟩),
  (scl [60,72,25,17], ⟨0, 0, [(17,1),(25,-1),(60,-1),(72,1)]⟩),
  (scl [57,81,17], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [13,10], ⟨0, 0, [(10,-1),(13,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [34,30,18,13,8], ⟨0, 0, [(18,-1),(30,1),(34,1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [63,1,17], ⟨0, 0, [(1,-1),(17,1),(63,1)]⟩),
  (scl [60,1,29,17], ⟨0, 0, [(1,1),(17,-1),(29,1),(60,-1)]⟩),
  (scl [51,26,13], ⟨0, 0, [(13,1),(26,-1),(51,-1)]⟩),
  (scl [37,25,17], ⟨0, 0, [(17,1),(25,-1),(37,-1)]⟩),
  (scl [65,25,8], ⟨0, 0, [(25,-1),(65,1)]⟩),
  (scl [76,50,1,34,13], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩),
  (scl [76,50,44,1,17], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩),
  (scl [14,10], ⟨0, 0, [(10,-1),(14,1)]⟩),
  (scl [18,15], ⟨0, 0, [(15,-1),(18,1)]⟩),
  (scl [16,10], ⟨0, 0, [(10,-1),(16,1)]⟩),
  (scl [22,9], ⟨0, 0, [(9,-1),(22,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [23,9], ⟨0, 0, [(9,-1),(23,1)]⟩),
  (scl [51,26,14], ⟨0, 0, [(14,1),(26,-1),(51,-1)]⟩),
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [-49,25,9], ⟨49, 1, [(9,1),(25,-1)]⟩),
  (scl [59,9,-163], ⟨163, 1, [(9,1),(59,1)]⟩),
  (scl [24,9], ⟨0, 0, [(9,-1),(24,1)]⟩),
  (scl [34,14], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [14,11], ⟨0, 0, [(11,-1),(14,1)]⟩),
  (scl [49,25,8], ⟨0, 0, [(8,1),(25,-1),(49,-1)]⟩),
  (scl [72,62,37,25,8], ⟨0, 0, [(8,1),(25,-1),(37,-1),(62,1),(72,-1)]⟩),
  (scl [69,25,8], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩),
  (scl [33,14], ⟨0, 0, [(14,-1),(33,1)]⟩),
  (scl [75,81,25,8], ⟨0, 0, [(8,1),(25,-1),(75,-1),(81,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [81,102,37,8], ⟨0, 0, [(8,-1),(81,1),(102,1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [16,15], ⟨0, 0, [(15,-1),(16,1)]⟩),
  (scl [51,98,28], ⟨0, 0, [(28,1),(51,-1),(98,1)]⟩),
  (scl [55,36], ⟨0, 0, [(36,1),(55,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [44,37,28,9,-161], ⟨161, 1, [(9,1),(28,1),(37,1),(44,1)]⟩),
  (scl [51,18,14,-37], ⟨37, 1, [(14,-1),(18,1),(51,1)]⟩),
  (scl [76,1,18], ⟨0, 0, [(1,1),(18,-1),(76,-1)]⟩),
  (scl [127,44,14], ⟨0, 0, [(14,-1),(44,-1),(127,1)]⟩),
  (scl [73,128,14], ⟨0, 0, [(14,-3),(73,1),(128,1)]⟩),
  (scl [73,1,26,8], ⟨0, 0, [(1,1),(8,-1),(26,-1),(73,1)]⟩),
  (scl [77,1,18], ⟨0, 0, [(1,1),(18,-1),(77,-1)]⟩),
  (scl [40,14], ⟨0, 0, [(14,-1),(40,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [39,24,8], ⟨0, 0, [(8,-1),(24,1),(39,1)]⟩),
  (scl [101,14,8], ⟨0, 0, [(8,1),(14,-1),(101,-1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [51,26,8], ⟨0, 0, [(8,1),(26,-1),(51,-1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [77,31,8], ⟨0, 0, [(31,1),(77,-1)]⟩),
  (scl [25,10], ⟨0, 0, [(10,-1),(25,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [51,35,10], ⟨0, 0, [(10,-1),(35,1),(51,1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [80,1,18], ⟨0, 0, [(1,1),(18,-1),(80,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [104,49,44,1,37,18,14,8], ⟨0, 0, [(1,1),(8,1),(14,-1),(18,-1),(104,-1)]⟩),
  (scl [102,49,44,1,37,18,14,8], ⟨0, 0, [(1,1),(8,1),(14,-2),(18,-1),(102,1)]⟩),
  (scl [-63,1,14], ⟨63, 1, [(1,1),(14,-1)]⟩),
  (scl [49,44,1,37,14,9,-208], ⟨208, 1, [(1,3),(9,3),(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [44,1,9,-144], ⟨144, 1, [(1,1),(9,1),(44,1)]⟩),
  (scl [49,44,1,37,14,9,-207], ⟨207, 1, [(1,3),(9,3),(14,2),(37,2),(44,2),(49,-1)]⟩),
  (scl [49,44,1,37,14,9,-210], ⟨210, 1, [(1,3),(9,3),(14,-1),(37,2),(44,2),(49,-1)]⟩),
  (scl [49,44,1,37,14,-209], ⟨209, 1, [(1,3),(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [44,1,18,9,-206], ⟨206, 1, [(1,1),(9,1),(18,1),(44,1)]⟩),
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [26,24], ⟨0, 0, [(24,1),(26,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [43,26,9], ⟨0, 0, [(9,-1),(26,1),(43,1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [79,1,35,13], ⟨0, 0, [(1,1),(13,-1),(35,-1),(79,1)]⟩),
  (scl [79,1,18], ⟨0, 0, [(1,1),(18,-2),(79,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [116,51,1,8], ⟨0, 0, [(1,1),(8,-2),(51,1),(116,1)]⟩),
  (scl [51,117,1,8], ⟨0, 0, [(1,1),(8,-1),(51,1),(117,-1)]⟩),
  (scl [51,118,1,34,28,18,8], ⟨0, 0, [(1,1),(8,-1),(28,-1),(51,1),(118,-1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [49,28,17,9], ⟨0, 0, [(9,-1),(17,1),(28,-1),(49,1)]⟩),
  (scl [80,161,49,1,20], ⟨0, 0, [(1,1),(20,-1),(80,-1)]⟩),
  (scl [105,161,49,28,20], ⟨0, 0, [(20,1),(28,1),(49,1),(105,1),(161,-1)]⟩),
  (scl [102,161,49,1,28,20], ⟨0, 0, [(1,1),(20,-1),(49,-1),(102,1),(161,-1)]⟩),
  (scl [103,161,49,1,28,20], ⟨0, 0, [(1,1),(20,-1),(49,-1),(103,-1)]⟩),
  (scl [70,1,14], ⟨0, 0, [(1,1),(14,-1),(70,-1)]⟩),
  (scl [68,1,20], ⟨0, 0, [(1,-1),(20,1),(68,1)]⟩),
  (scl [20,15], ⟨0, 0, [(15,-1),(20,1)]⟩),
  (scl [53,144,1,37,9], ⟨0, 0, [(1,1),(9,-2),(53,1)]⟩),
  (scl [62,1,9], ⟨0, 0, [(1,1),(9,-1),(62,-1)]⟩),
  (scl [163,1], ⟨0, 0, [(1,1),(163,-1)]⟩),
  (scl [42,39,21], ⟨0, 0, [(21,-1),(39,1),(42,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [32,30], ⟨0, 0, [(30,1),(32,1)]⟩),
  (scl [45,35,21], ⟨0, 0, [(21,1),(35,-1),(45,-1)]⟩),
  (scl [47,45,21], ⟨0, 0, [(21,-1),(45,1),(47,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [32,23], ⟨0, 0, [(23,-1),(32,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [77,47,21], ⟨0, 0, [(21,1),(47,-1),(77,-1)]⟩),
  (scl [72,54,37], ⟨0, 0, [(37,1),(54,1),(72,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [127,105,22,21], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (scl [92,44,22], ⟨0, 0, [(22,1),(44,1),(92,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (scl [59,-61,42,20], ⟨61, 1, [(20,-1),(42,1),(59,1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩),
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [44,35,20], ⟨0, 0, [(20,1),(35,-1),(44,-1)]⟩),
  (scl [49,44,20,16], ⟨0, 0, [(16,1),(20,-1),(44,1),(49,-1)]⟩),
  (scl [54,-61,47,21,16], ⟨61, 1, [(16,1),(21,-1),(47,1),(54,-1)]⟩),
  (scl [47,34,21,16], ⟨0, 0, [(16,1),(21,-1),(34,-1),(47,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [46,36,21,16], ⟨0, 0, [(36,1),(46,1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [59,81,24,21], ⟨0, 0, [(21,1),(24,-1),(59,-1),(81,1)]⟩),
  (scl [52,81,23,21], ⟨0, 0, [(23,-1),(52,1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [49,44,37,14,-161], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [32,14], ⟨0, 0, [(14,-1),(32,1)]⟩),
  (scl [41,14], ⟨0, 0, [(14,-1),(41,1)]⟩),
  (scl [46,14], ⟨0, 0, [(14,-1),(46,1)]⟩),
  (scl [51,44,21,13], ⟨0, 0, [(13,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [51,120,44,34,18,13], ⟨0, 0, [(13,1),(18,-1),(120,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [-8,44,28,13], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩),
  (scl [24,13,-28], ⟨28, 1, [(13,1),(24,-1)]⟩),
  (scl [49,31,13], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [51,49,1,20,-160], ⟨160, 1, [(1,2),(20,1),(49,1),(51,1)]⟩),
  (scl [49,1,17,8,-157], ⟨157, 1, [(1,1),(8,1),(17,1),(49,1)]⟩),
  (scl [-62,1,13], ⟨62, 1, [(1,1),(13,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [94,49,1], ⟨0, 0, [(49,1),(94,1)]⟩),
  (scl [76,51,1,37,17,13,-160], ⟨160, 1, [(1,3),(13,1),(17,-1),(37,1),(51,1),(76,-1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [51,39,21,17], ⟨0, 0, [(17,1),(21,-1),(39,1),(51,-1)]⟩),
  (scl [38,17,13,-45], ⟨45, 1, [(13,1),(17,-1),(38,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [91,1,17], ⟨0, 0, [(1,1),(17,-1),(91,-1)]⟩),
  (scl [94,1,38,17,13,8], ⟨0, 0, [(1,1),(13,-1),(17,-1),(38,1),(94,1)]⟩),
  (scl [127,99,1,17,13,8], ⟨0, 0, [(1,1),(17,-2),(99,-1),(127,1)]⟩),
  (scl [100,1,17,13,8], ⟨0, 0, [(1,1),(17,-1),(100,-1)]⟩),
  (scl [98,21,17,13,8], ⟨0, 0, [(8,-1),(21,1),(98,1)]⟩),
  (scl [127,102,1,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [105,21,8], ⟨0, 0, [(8,-1),(21,1),(105,1)]⟩),
  (scl [105,97,1,17], ⟨0, 0, [(1,1),(17,-1),(97,-1),(105,1)]⟩),
  (scl [51,39,20,13], ⟨0, 0, [(13,1),(20,-1),(39,1),(51,-1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (scl [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (scl [127,-8,29], ⟨8, 1, [(29,-1),(127,1)]⟩),
  (scl [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [73,127,1,17], ⟨0, 0, [(1,1),(17,-3),(73,1),(127,1)]⟩),
  (scl [51,103,1], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [127,1,-128], ⟨128, 1, [(1,1),(127,1)]⟩),
  (scl [127,101,1,17,13,8,-179], ⟨179, 1, [(1,2),(8,1),(13,-1),(17,1),(101,1),(127,2)]⟩),
  (scl [127,1,17,8,-176], ⟨176, 1, [(1,1),(8,1),(17,1),(127,1)]⟩),
  (scl [127,1,8,-178], ⟨178, 1, [(1,1),(8,1),(127,1)]⟩),
  (scl [51,127,1,17,8,-201], ⟨201, 1, [(1,1),(8,1),(17,1),(51,-1),(127,2)]⟩),
  (scl [127,101,1,17,13,8,-177], ⟨177, 1, [(1,2),(8,1),(13,1),(17,1),(101,1),(127,2)]⟩),
  (scl [51,127,119,129,1], ⟨0, 0, [(1,-1),(51,1),(119,-1),(127,-2),(129,1)]⟩),
  (scl [116,51,127,129], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [51,127,117,129], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [51,127,118,129], ⟨0, 0, [(51,2),(118,-2),(127,-3),(129,1)]⟩),
  (scl [60,17,8,-159], ⟨159, 1, [(8,1),(17,1),(60,1)]⟩),
  (scl [29,8,-127], ⟨127, 1, [(8,1),(29,1)]⟩),
  (scl [127,13,-38], ⟨38, 1, [(13,-1),(127,1)]⟩),
  (scl [127,81,95,17,13,8], ⟨0, 0, [(13,-1),(17,-1),(81,1),(95,1),(127,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [71,57,51,127], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [76,51,1,30,17,8], ⟨0, 0, [(1,-1),(8,1),(30,1),(51,-1),(76,1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [51,105,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(105,-1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [44,27,20], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [42,30,20], ⟨0, 0, [(20,-1),(30,1),(42,1)]⟩),
  (scl [72,58,17,8], ⟨0, 0, [(8,-1),(17,1),(58,-1),(72,1)]⟩),
  (scl [72,52,17,8], ⟨0, 0, [(8,-1),(52,1)]⟩),
  (scl [72,54,8], ⟨0, 0, [(8,-1),(54,1),(72,1)]⟩),
  (scl [94,1,28,17,13,8], ⟨0, 0, [(1,1),(8,-1),(17,-1),(94,1)]⟩),
  (scl [95,1,28,20], ⟨0, 0, [(1,1),(20,-2),(95,1)]⟩),
  (scl [-72,1,17], ⟨72, 1, [(1,1),(17,-1)]⟩),
  (scl [101,28,17,13,8,-141], ⟨141, 1, [(8,1),(13,-1),(17,1),(28,2),(101,1)]⟩),
  (scl [76,57,13], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [37,28,8,-141], ⟨141, 1, [(8,1),(28,1),(37,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [71,70,51,47,37,28,8], ⟨0, 0, [(8,-1),(37,-1),(47,1),(51,1),(70,1),(71,-1)]⟩),
  (scl [-55,47,1,13], ⟨55, 1, [(1,-1),(13,1),(47,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [46,25,13], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [51,47,44,34], ⟨0, 0, [(34,-1),(44,-1),(47,1),(51,1)]⟩),
  (scl [51,66,44,1,34,13], ⟨0, 0, [(1,1),(13,-1),(34,-1),(44,-1),(51,1),(66,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [51,27,13], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [65,47,1,21,13], ⟨0, 0, [(1,1),(13,-2),(21,1),(47,-1),(65,1)]⟩),
  (scl [66,47,1,13], ⟨0, 0, [(1,1),(13,-1),(47,-1),(66,1)]⟩),
  (scl [70,47,1,21,13], ⟨0, 0, [(1,1),(13,-1),(21,1),(47,-1),(70,-1)]⟩),
  (scl [68,47,1], ⟨0, 0, [(1,-1),(47,1),(68,1)]⟩),
  (scl [51,69,1,21,13], ⟨0, 0, [(1,1),(13,-2),(21,1),(51,1),(69,-1)]⟩),
  (scl [65,46,1,13], ⟨0, 0, [(1,1),(13,-1),(46,-1),(65,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [66,46,1,21], ⟨0, 0, [(1,-1),(21,1),(46,1),(66,-1)]⟩),
  (scl [70,46,1], ⟨0, 0, [(1,-1),(46,1),(70,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [44,36,21], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [43,35,13], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩),
  (scl [68,1,21], ⟨0, 0, [(1,-1),(21,1),(68,1)]⟩),
  (scl [77,41,1], ⟨0, 0, [(1,1),(41,-1),(77,-1)]⟩),
  (scl [73,45,1], ⟨0, 0, [(45,1),(73,1)]⟩),
  (scl [73,42,1,21], ⟨0, 0, [(42,-1),(73,1)]⟩),
  (scl [74,41,1,21], ⟨0, 0, [(1,1),(21,-1),(41,-1),(74,1)]⟩),
  (scl [73,41,1], ⟨0, 0, [(41,-1),(73,1)]⟩),
  (scl [46,36,13], ⟨0, 0, [(13,-1),(36,1),(46,1)]⟩),
  (scl [72,74,50,49,44,1], ⟨0, 0, [(50,-1),(72,1),(74,1)]⟩),
  (scl [68,50,49,44,1], ⟨0, 0, [(1,-1),(50,1),(68,1)]⟩),
  (scl [76,127,50,1,17,13], ⟨0, 0, [(1,-1),(13,-1),(50,1),(76,1),(127,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [80,48,1], ⟨0, 0, [(48,1),(80,-1)]⟩),
  (scl [79,48,1], ⟨0, 0, [(48,1),(79,1)]⟩),
  (scl [77,1,17], ⟨0, 0, [(1,1),(17,-1),(77,-1)]⟩),
  (scl [80,42,1,17], ⟨0, 0, [(1,1),(42,-1),(80,-1)]⟩),
  (scl [79,42,1,17], ⟨0, 0, [(1,1),(17,-1),(42,-1),(79,1)]⟩),
  (scl [99,47,1,37,23,21], ⟨0, 0, [(21,1),(47,-1),(99,-1)]⟩),
  (scl [72,91,47,44,1,22,21], ⟨0, 0, [(22,2),(44,1),(47,-1),(72,1),(91,-2)]⟩),
  (scl [72,102,85,1], ⟨0, 0, [(1,-1),(72,1),(85,1),(102,1)]⟩),
  (scl [88,44,1], ⟨0, 0, [(44,1),(88,-1)]⟩),
  (scl [72,89,47,44,1,21], ⟨0, 0, [(72,1),(89,-1)]⟩),
  (scl [82,44,1], ⟨0, 0, [(44,1),(82,1)]⟩),
  (scl [72,84,47,44,1,21], ⟨0, 0, [(21,-1),(72,1),(84,1)]⟩),
  (scl [72,90,47,44,1,21], ⟨0, 0, [(21,-1),(44,1),(47,1),(72,1),(90,-2)]⟩),
  (scl [72,116,47,44,1,23], ⟨0, 0, [(1,-1),(23,1),(47,-1),(72,2),(116,1)]⟩),
  (scl [72,117,47,44,1,23], ⟨0, 0, [(23,1),(47,-1),(72,1),(117,-1)]⟩),
  (scl [72,118,47,44,1,23,21], ⟨0, 0, [(21,-1),(23,1),(72,1),(118,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [100,47,1,23,21,13], ⟨0, 0, [(1,1),(13,-2),(21,1),(23,1),(47,-1),(100,-1)]⟩),
  (scl [101,47,23,21,13], ⟨0, 0, [(13,-1),(21,1),(23,1),(47,-1),(101,-1)]⟩),
  (scl [72,83,22], ⟨0, 0, [(22,1),(72,1),(83,1)]⟩),
  (scl [72,88,47,22,21], ⟨0, 0, [(72,1),(88,-1)]⟩),
  (scl [72,85,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(85,-1)]⟩),
  (scl [72,89,22], ⟨0, 0, [(22,1),(72,1),(89,-1)]⟩),
  (scl [72,82,47,22,21], ⟨0, 0, [(22,1),(72,1),(82,1)]⟩),
  (scl [72,84,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(84,1)]⟩),
  (scl [72,93,1,22], ⟨0, 0, [(1,-1),(22,1),(72,1),(93,-1)]⟩),
  (scl [72,86,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(86,-1)]⟩),
  (scl [87,47,22], ⟨0, 0, [(22,-1),(47,1),(87,1)]⟩),
  (scl [90,1,37,22,13], ⟨0, 0, [(1,1),(13,-2),(22,1),(90,-1)]⟩),
  (scl [92,37,22,13], ⟨0, 0, [(13,-1),(22,1),(92,-1)]⟩),
  (scl [80,47,1,17,13], ⟨0, 0, [(1,1),(47,-1),(80,-1)]⟩),
  (scl [17,11], ⟨0, 0, [(11,-1),(17,1)]⟩),
  (scl [127,97,47,178], ⟨0, 0, [(47,1),(97,1),(127,2),(178,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [96,47,1], ⟨0, 0, [(1,1),(47,-1),(96,-1)]⟩),
  (scl [116,127,47,17,13,178,179], ⟨0, 0, [(17,-3),(47,-2),(116,2),(127,-2),(179,1)]⟩),
  (scl [127,117,47,17,13,178,179], ⟨0, 0, [(17,-1),(47,-2),(117,-2),(127,-2),(179,1)]⟩),
  (scl [127,118,47,17,13,178,179], ⟨0, 0, [(47,-1),(118,-1),(127,-2),(178,1)]⟩),
  (scl [127,119,47,1,17,13,178,179], ⟨0, 0, [(1,1),(17,-1),(47,1),(119,1),(127,2),(178,-1)]⟩),
  (scl [127,120,47,17,13,178,179], ⟨0, 0, [(13,-1),(17,-1),(47,1),(120,1),(127,1)]⟩),
  (scl [95,47,1], ⟨0, 0, [(47,-1),(95,1)]⟩),
  (scl [47,44,1,21,17,-160], ⟨160, 1, [(1,2),(17,1),(21,1),(44,1),(47,-1)]⟩),
  (scl [-60,47,1,21,13], ⟨60, 1, [(1,1),(13,-1),(21,1),(47,-1)]⟩),
  (scl [119,23,21], ⟨0, 0, [(21,-1),(23,1),(119,-1)]⟩),
  (scl [120,21,13], ⟨0, 0, [(13,-1),(21,1),(120,1)]⟩),
  (scl [102,1,30,21,13], ⟨0, 0, [(1,1),(13,-1),(21,-1),(30,1),(102,1)]⟩),
  (scl [103,1,21], ⟨0, 0, [(1,1),(21,-1),(103,-1)]⟩),
  (scl [80,43,1,17], ⟨0, 0, [(1,1),(17,-1),(43,1),(80,-1)]⟩),
  (scl [48,42,13], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  (scl [-56,48,1,13], ⟨56, 1, [(1,1),(13,-1),(48,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [96,48,1], ⟨0, 0, [(48,1),(96,-1)]⟩),
  (scl [95,48,1], ⟨0, 0, [(48,1),(95,1)]⟩),
  (scl [76,1,35,28,13,8], ⟨0, 0, [(1,1),(8,-1),(13,1),(28,-1),(35,-1),(76,-1)]⟩),
  (scl [80,105,1,28], ⟨0, 0, [(28,1),(80,-1),(105,1)]⟩),
  (scl [80,116,8], ⟨0, 0, [(8,-1),(80,1),(116,1)]⟩),
  (scl [80,117,8], ⟨0, 0, [(80,1),(117,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [74,80,17], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  (scl [98,20,8], ⟨0, 0, [(8,-1),(20,1),(98,1)]⟩),
  (scl [97,1,20], ⟨0, 0, [(1,1),(20,-1),(97,-1)]⟩),
  (scl [101,1,35,20,17,13,8,-175], ⟨175, 1, [(1,2),(8,1),(13,3),(17,1),(20,4),(35,-2),(101,1)]⟩),
  (scl [20,8,-110], ⟨110, 1, [(8,1),(20,-1)]⟩),
  (scl [100,1,35,23,20,17], ⟨0, 0, [(1,1),(20,-1),(100,-1)]⟩),
  (scl [94,1,35,23,20,17,13], ⟨0, 0, [(1,1),(13,-1),(23,1),(35,-2),(94,1)]⟩),
  (scl [80,127,20], ⟨0, 0, [(20,-1),(80,-1),(127,1)]⟩),
  (scl [127,98,23,20,13], ⟨0, 0, [(13,-1),(20,-1),(23,1),(98,-1),(127,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [127,101,23,17,13], ⟨0, 0, [(13,-1),(17,-1),(23,1),(101,-1),(127,1)]⟩),
  (scl [48,26,13], ⟨0, 0, [(13,1),(26,-1),(48,-1)]⟩),
  (scl [127,103,20], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [116,127,48,17,13,178], ⟨0, 0, [(17,-3),(48,1),(116,1),(127,-1),(178,1)]⟩),
  (scl [127,118,48,17,13,178], ⟨0, 0, [(13,-1),(48,1),(118,-1),(127,-2),(178,1)]⟩),
  (scl [127,120,48,17,13,178,-175], ⟨175, 1, [(13,1),(17,1),(48,-1),(120,-1),(127,1),(178,2)]⟩),
  (scl [127,120,48,17,13,178,-177], ⟨177, 1, [(13,1),(17,1),(48,1),(120,-1),(127,-1),(178,2)]⟩),
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [127,120,48,17,13,178,-179], ⟨179, 1, [(13,-1),(17,1),(48,1),(120,-1),(127,-1),(178,2)]⟩),
  (scl [127,119,48,17,13,8], ⟨0, 0, [(8,1),(48,1),(119,-1),(127,-1)]⟩),
  (scl [128,95,20], ⟨0, 0, [(20,-3),(95,1),(128,1)]⟩),
  (scl [128,96,20], ⟨0, 0, [(20,-2),(96,-2),(128,1)]⟩),
  (scl [127,20,13,-35], ⟨35, 1, [(13,1),(20,1),(127,-1)]⟩),
  (scl [56,20,17,13,8,-176], ⟨176, 1, [(8,1),(13,1),(17,1),(20,1),(56,1)]⟩),
  (scl [-86,56,127,8], ⟨86, 1, [(8,1),(56,1),(127,-1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [75,35,13], ⟨0, 0, [(13,1),(35,-1),(75,-1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [80,55,13], ⟨0, 0, [(13,1),(55,-1),(80,-1)]⟩),
  (scl [127,26,21,17], ⟨0, 0, [(17,1),(21,1),(26,-1),(127,-1)]⟩),
  (scl [50,26,17], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [128,8,-178], ⟨178, 1, [(8,1),(128,1)]⟩),
  (scl [52,13], ⟨0, 0, [(13,-1),(52,1)]⟩),
  (scl [71,55,47], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [35,20,13,-127], ⟨127, 1, [(13,1),(20,1),(35,-1)]⟩),
  (scl [51,-78,55,13], ⟨78, 1, [(13,1),(51,-1),(55,-1)]⟩),
  (scl [74,51,34,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(34,-1),(51,1),(74,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [110,55,-59,8], ⟨59, 1, [(8,1),(55,-1),(110,-1)]⟩),
  (scl [63,66,50], ⟨0, 0, [(50,-1),(63,1),(66,1)]⟩),
  (scl [60,74,50,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(50,-1),(60,1),(74,1)]⟩),
  (scl [28,20,13,8,-42], ⟨42, 1, [(8,-1),(13,1),(20,1),(28,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [34,30,20], ⟨0, 0, [(20,-1),(30,1),(34,1)]⟩),
  (scl [70,127,55,50], ⟨0, 0, [(50,1),(55,-1),(70,-1)]⟩),
  (scl [105,159,42,34,8,-160], ⟨160, 1, [(8,-1),(34,1),(42,-1),(105,-1),(159,2)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩),
  (scl [60,-2,45,8], ⟨2, 1, [(8,1),(45,-1),(60,1)]⟩),
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [48,45,20,14], ⟨0, 0, [(14,-1),(20,1),(45,-1),(48,1)]⟩),
  (scl [48,44,20,17], ⟨0, 0, [(17,-1),(20,1),(44,-1),(48,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [62,65,49], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [35,31,20], ⟨0, 0, [(20,-1),(31,1),(35,1)]⟩),
  (scl [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (scl [60,1,33], ⟨0, 0, [(1,-1),(33,1),(60,1)]⟩),
  (scl [71,1,17], ⟨0, 0, [(1,1),(17,-1),(71,-1)]⟩),
  (scl [100,42,1,37,28,20,17,9], ⟨0, 0, [(1,1),(17,-1),(100,-1)]⟩),
  (scl [94,1,37,17,9], ⟨0, 0, [(1,1),(9,-1),(17,-1),(94,1)]⟩),
  (scl [99,1,37,17,9], ⟨0, 0, [(1,1),(17,-1),(99,-1)]⟩),
  (scl [42,20,8,-24], ⟨24, 1, [(8,1),(20,-1),(42,1)]⟩),
  (scl [45,28,20,17,9], ⟨0, 0, [(9,-1),(17,1),(28,-1),(45,1)]⟩),
  (scl [44,36,20], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [49,31,9], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩),
  (scl [49,30,17,8], ⟨0, 0, [(8,1),(17,-1),(30,1),(49,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [49,31,8], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [1,39,20,17,13,8,-201], ⟨201, 1, [(1,1),(8,1),(13,1),(17,1),(20,1),(39,1)]⟩),
  (scl [1,39,17,13,8,-204], ⟨204, 1, [(1,1),(8,1),(13,1),(17,1),(39,1)]⟩),
  (scl [1,39,17,8,-129], ⟨129, 1, [(1,1),(8,1),(17,1),(39,1)]⟩),
  (scl [43,1,39,20,17,13,8,-203], ⟨203, 1, [(1,2),(8,2),(13,1),(17,1),(20,1),(39,1),(43,1)]⟩),
  (scl [43,1,39,20,17,13,8,-202], ⟨202, 1, [(1,2),(8,2),(13,1),(17,3),(20,1),(39,1),(43,1)]⟩),
  (scl [43,1,39,20,17,13,-205], ⟨205, 1, [(1,2),(13,1),(17,1),(20,1),(39,1),(43,1)]⟩),
  (scl [43,8,-26], ⟨26, 1, [(8,1),(43,-1)]⟩),
  (scl [43,39,20,17,13,-180], ⟨180, 1, [(13,1),(17,1),(20,1),(39,1),(43,1)]⟩),
  (scl [127,38,-13], ⟨13, 1, [(38,-1),(127,1)]⟩),
  (scl [127,86,1,20,8,-38], ⟨38, 1, [(1,-1),(8,-1),(20,1),(86,1),(127,1)]⟩),
  (scl [62,127,1,-38], ⟨38, 1, [(1,-1),(62,1),(127,1)]⟩),
  (scl [160,1,-141], ⟨141, 1, [(1,-2),(160,1)]⟩),
  (scl [102,159,20], ⟨0, 0, [(20,-1),(102,1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [53,30], ⟨0, 0, [(30,1),(53,1)]⟩),
  (scl [45,27,20,17], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [44,26,20], ⟨0, 0, [(20,1),(26,-1),(44,-1)]⟩),
  (scl [53,24], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩),
  (scl [45,38,17,9], ⟨0, 0, [(9,-1),(17,1),(38,-1),(45,1)]⟩),
  (scl [69,1,39], ⟨0, 0, [(39,1),(69,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [37,26,20], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  (scl [48,29,20,9], ⟨0, 0, [(9,-1),(20,1),(29,-1),(48,1)]⟩),
  (scl [69,1,29,9], ⟨0, 0, [(1,1),(9,-1),(29,1),(69,-1)]⟩),
  (scl [64,9], ⟨0, 0, [(9,-1),(64,1)]⟩),
  (scl [63,51,69,20], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [51,66,14], ⟨0, 0, [(14,-1),(51,1),(66,1)]⟩),
  (scl [49,34,9], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [72,62,49,38], ⟨0, 0, [(38,1),(49,-1),(62,-1),(72,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [34,10], ⟨0, 0, [(10,-1),(34,1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [119,20,8], ⟨0, 0, [(8,1),(20,-1),(119,-1)]⟩),
  (scl [127,25,8,-17], ⟨17, 1, [(8,-1),(25,1),(127,1)]⟩),
  (scl [49,23,10], ⟨0, 0, [(10,-1),(23,1)]⟩),
  (scl [127,31,9], ⟨0, 0, [(9,1),(31,1),(127,-1)]⟩),
  (scl [51,44,20,14], ⟨0, 0, [(14,-1),(20,1),(44,-1),(51,1)]⟩),
  (scl [51,30,20,8], ⟨0, 0, [(8,1),(20,-1),(30,1),(51,-1)]⟩),
  (scl [51,66,1,37,25,20,13,8], ⟨0, 0, [(1,1),(13,-1),(20,-1),(66,1)]⟩),
  (scl [69,45,1], ⟨0, 0, [(45,1),(69,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [80,1,34,20,13], ⟨0, 0, [(1,1),(20,-1),(80,-1)]⟩),
  (scl [99,44,1,20,13,8], ⟨0, 0, [(1,1),(20,-1),(99,-1)]⟩),
  (scl [103,44,1,34,20,13,8], ⟨0, 0, [(1,1),(20,-1),(103,-1)]⟩),
  (scl [105,44,1,34,20,13,8,-160], ⟨160, 1, [(1,2),(8,-1),(13,2),(20,1),(34,-1),(44,1),(105,1)]⟩),
  (scl [102,44,1,34,20,13,8], ⟨0, 0, [(1,1),(20,-2),(102,1)]⟩),
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [77,1,20], ⟨0, 0, [(1,1),(20,-1),(77,-1)]⟩),
  (scl [73,1,20], ⟨0, 0, [(1,1),(20,-2),(73,1)]⟩),
  (scl [127,128,94,22,20], ⟨0, 0, [(20,-5),(22,1),(94,1),(127,1),(128,1)]⟩),
  (scl [128,100,22,20], ⟨0, 0, [(20,-3),(22,1),(100,-1),(128,1)]⟩),
  (scl [127,101,22,20], ⟨0, 0, [(20,-2),(22,1),(101,-1),(127,1)]⟩),
  (scl [81,1,20], ⟨0, 0, [(1,1),(20,-1),(81,-1)]⟩),
  (scl [100,161,1,24,14], ⟨0, 0, [(1,1),(14,-1),(100,-1)]⟩),
  (scl [95,1,37,20,8], ⟨0, 0, [(1,1),(20,-2),(95,1)]⟩),
  (scl [99,161,1,24,14], ⟨0, 0, [(1,1),(14,-1),(24,1),(99,-1),(161,-1)]⟩),
  (scl [28,14,-25], ⟨25, 1, [(14,1),(28,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [41,38,20], ⟨0, 0, [(20,-1),(38,1),(41,1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [51,45,20,16], ⟨0, 0, [(16,1),(20,-1),(45,1),(51,-1)]⟩),
  (scl [128,99,20], ⟨0, 0, [(20,-2),(99,-2),(128,1)]⟩),
  (scl [126,127,105,128,34,20,16,178], ⟨0, 0, [(16,1),(20,-1),(126,-1)]⟩),
  (scl [127,128,102,34,20,16,178], ⟨0, 0, [(20,-3),(102,1),(128,1)]⟩),
  (scl [104,1,20], ⟨0, 0, [(1,1),(20,-1),(104,-1)]⟩),
  (scl [121,127,105,1,34,20,16,178], ⟨0, 0, [(1,1),(16,1),(20,-4),(121,1),(127,1)]⟩),
  (scl [124,105,1,34,20,16,178], ⟨0, 0, [(16,1),(20,-1),(124,-1)]⟩),
  (scl [105,1,34,20,16,123,178], ⟨0, 0, [(1,1),(16,1),(20,-2),(123,-1)]⟩),
  (scl [127,105,122,1,34,20,16,178], ⟨0, 0, [(1,1),(16,1),(20,-3),(122,-1),(127,1)]⟩),
  (scl [125,127,34,20], ⟨0, 0, [(20,-2),(34,1),(125,-2),(127,1)]⟩),
  (scl [41,30,20,8], ⟨0, 0, [(20,-1),(30,1),(41,1)]⟩),
  (scl [41,27,8], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [24,10], ⟨0, 0, [(10,-1),(24,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [35,11], ⟨0, 0, [(11,-1),(35,1)]⟩),
  (scl [74,35,13], ⟨0, 0, [(35,-1),(74,1)]⟩),
  (scl [117,45,35,178], ⟨0, 0, [(35,-3),(45,-1),(117,-3),(178,1)]⟩),
  (scl [67,1,35], ⟨0, 0, [(1,1),(35,-1),(67,-1)]⟩),
  (scl [68,50,45,1], ⟨0, 0, [(1,-1),(45,1),(50,1),(68,1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [74,81,34,13], ⟨0, 0, [(34,-1),(74,1),(81,1)]⟩),
  (scl [42,11], ⟨0, 0, [(11,-1),(42,1)]⟩),
  (scl [34,11], ⟨0, 0, [(11,-1),(34,1)]⟩),
  (scl [74,68,13,8], ⟨0, 0, [(8,-1),(68,1),(74,1)]⟩),
  (scl [13,11], ⟨0, 0, [(11,-1),(13,1)]⟩),
  (scl [73,35,13], ⟨0, 0, [(35,-1),(73,1)]⟩),
  (scl [66,120,1,34], ⟨0, 0, [(34,-1),(66,1),(120,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [66,118,50,1,34,28,8], ⟨0, 0, [(1,1),(28,-1),(50,-1),(118,-1)]⟩),
  (scl [66,119,50,1,34,28,8], ⟨0, 0, [(1,1),(8,-1),(34,-1),(66,1),(119,1)]⟩),
  (scl [72,46,1,28,13,8], ⟨0, 0, [(1,-1),(46,1),(72,1)]⟩),
  (scl [81,50,1], ⟨0, 0, [(1,-1),(50,1),(81,1)]⟩),
  (scl [74,50,1,34,30], ⟨0, 0, [(1,-1),(30,1),(34,1),(50,1),(74,-1)]⟩),
  (scl [50,26,13], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [-67,42,1], ⟨67, 1, [(1,1),(42,-1)]⟩),
  (scl [51,42,1,34,28,8,-160], ⟨160, 1, [(1,2),(8,1),(28,1),(34,-1),(42,1),(51,1)]⟩),
  (scl [67,1,-42], ⟨42, 1, [(1,1),(67,-1)]⟩),
  (scl [72,51,1,-42], ⟨42, 1, [(1,1),(51,-1),(72,-1)]⟩),
  (scl [72,127,128,46], ⟨0, 0, [(46,1),(72,2),(127,3),(128,-2)]⟩),
  (scl [51,30,21,13], ⟨0, 0, [(13,1),(21,-1),(30,1),(51,-1)]⟩),
  (scl [1,34,24,21,-97], ⟨97, 1, [(1,1),(21,-1),(24,1),(34,-1)]⟩),
  (scl [72,1,34,24,13,8,-160], ⟨160, 1, [(1,3),(8,1),(13,1),(24,-1),(34,-1),(72,-1)]⟩),
  (scl [102,1,24,21,13], ⟨0, 0, [(1,1),(13,-1),(21,-1),(102,1)]⟩),
  (scl [104,1,21], ⟨0, 0, [(1,1),(21,-1),(104,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [60,67,21,8], ⟨0, 0, [(8,-1),(21,1),(60,-1),(67,1)]⟩),
  (scl [60,99,13], ⟨0, 0, [(60,1),(99,-1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [96,42,1], ⟨0, 0, [(1,1),(42,-1),(96,-1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [159,1,28,-141], ⟨141, 1, [(1,-1),(28,1),(159,1)]⟩),
  (scl [127,98,47,8], ⟨0, 0, [(8,-2),(47,1),(98,1),(127,1)]⟩),
  (scl [60,71,47,21], ⟨0, 0, [(21,-1),(47,1),(60,1),(71,-1)]⟩),
  (scl [54,65], ⟨0, 0, [(54,-1),(65,1)]⟩),
  (scl [71,54,46], ⟨0, 0, [(46,1),(54,-1),(71,-1)]⟩),
  (scl [73,1,17], ⟨0, 0, [(1,1),(17,-2),(73,1)]⟩),
  (scl [99,1,25,13,8], ⟨0, 0, [(1,1),(25,-1),(99,-1)]⟩),
  (scl [66,1,26,8], ⟨0, 0, [(1,1),(8,-1),(26,-1),(66,1)]⟩),
  (scl [66,43,1], ⟨0, 0, [(43,1),(66,1)]⟩),
  (scl [61,-12,1], ⟨12, 1, [(1,1),(61,-1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [-81,1,21], ⟨81, 1, [(1,1),(21,-1)]⟩),
  (scl [-12,55,48,1,16], ⟨12, 1, [(1,1),(16,-1),(48,1),(55,1)]⟩),
  (scl [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (scl [71,1,-16], ⟨16, 1, [(1,1),(71,-1)]⟩),
  (scl [51,127,105,1,-129], ⟨129, 1, [(1,1),(51,-1),(105,1),(127,2)]⟩),
  (scl [98,48,22], ⟨0, 0, [(22,1),(48,1),(98,-1)]⟩),
  (scl [102,1,28,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [97,1,21,-101], ⟨101, 1, [(1,-1),(21,1),(97,1)]⟩),
  (scl [59,1,-33], ⟨33, 1, [(1,1),(59,-1)]⟩),
  (scl [58,1,-32], ⟨32, 1, [(1,1),(58,-1)]⟩),
  (scl [75,1,21,16,-41], ⟨41, 1, [(1,1),(16,1),(21,-1),(75,-1)]⟩),
  (scl [44,1,16,-128], ⟨128, 1, [(1,1),(16,1),(44,1)]⟩),
  (scl [53,1,25], ⟨0, 0, [(25,-1),(53,1)]⟩),
  (scl [52,1,30,16], ⟨0, 0, [(30,1),(52,1)]⟩),
  (scl [78,1,-19], ⟨19, 1, [(1,1),(78,-1)]⟩),
  (scl [92,22,16], ⟨0, 0, [(16,-1),(22,1),(92,-1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [-78,92,1,34,29], ⟨78, 1, [(1,1),(29,-1),(34,-1),(92,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [105,21,16,-92], ⟨92, 1, [(16,-1),(21,1),(105,1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [51,1,21,-128], ⟨128, 1, [(1,1),(21,1),(51,1)]⟩),
  (scl [77,1,-46], ⟨46, 1, [(1,1),(77,-1)]⟩),
  (scl [-70,49,1,16], ⟨70, 1, [(1,1),(16,-1),(49,1)]⟩),
  (scl [51,-78,49,1,21], ⟨78, 1, [(1,1),(21,-1),(49,1),(51,-1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [102,1,22,21], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩),
  (scl [99,92,41,1,16], ⟨0, 0, [(1,1),(41,-1),(99,-1)]⟩),
  (scl [128,92,1,25,16], ⟨0, 0, [(1,1),(16,2),(25,-1),(92,1),(128,-1)]⟩),
  (scl [117,92,1,32,28,21,16], ⟨0, 0, [(21,-1),(32,1),(117,-1)]⟩),
  (scl [92,118,1,32,28,21,16], ⟨0, 0, [(21,-1),(32,1),(118,-1)]⟩),
  (scl [116,92,1,32,28,21,16], ⟨0, 0, [(21,-1),(32,1),(116,1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [92,119,32,28,21,16], ⟨0, 0, [(21,-1),(32,1),(119,-1)]⟩),
  (scl [92,120,32,28,21,16], ⟨0, 0, [(21,-1),(32,1),(120,-1)]⟩),
  (scl [92,-61,1,37,28,16], ⟨61, 1, [(1,1),(16,-1),(28,-1),(37,1),(92,-1)]⟩),
  (scl [101,41,16,-28], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  (scl [100,92,120,41,1,37,21,16], ⟨0, 0, [(16,2),(21,-1),(37,-1),(41,-1),(92,1),(100,-1),(120,-1)]⟩),
  (scl [117,100,92,41,1,37,21,16], ⟨0, 0, [(1,3),(21,-1),(37,-1),(41,-2),(100,-2),(117,-1)]⟩),
  (scl [100,92,118,41,1,37,21,16], ⟨0, 0, [(16,2),(21,-1),(37,-1),(41,-1),(92,1),(100,-1),(118,-1)]⟩),
  (scl [116,100,92,41,1,37,21,16], ⟨0, 0, [(16,2),(21,-1),(37,-1),(41,-2),(100,-2),(116,1)]⟩),
  (scl [98,37,23,21], ⟨0, 0, [(21,1),(23,-1),(37,-1),(98,1)]⟩),
  (scl [102,100,41,1,37,23,21,16], ⟨0, 0, [(1,1),(21,-1),(41,-1),(100,-1),(102,1)]⟩),
  (scl [41,26,21], ⟨0, 0, [(26,-1),(41,1)]⟩),
  (scl [73,43,1,21,16], ⟨0, 0, [(43,1),(73,1)]⟩),
  (scl [52,1,38,16], ⟨0, 0, [(38,1),(52,1)]⟩),
  (scl [73,1,34,16], ⟨0, 0, [(34,-1),(73,1)]⟩),
  (scl [55,46,1,21,16], ⟨0, 0, [(1,-1),(21,1),(46,1),(55,-1)]⟩),
  (scl [52,128,178], ⟨0, 0, [(52,1),(128,4),(178,-3)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [53,128,16,178], ⟨0, 0, [(16,-1),(53,1),(128,3),(178,-2)]⟩),
  (scl [128,102,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [128,120,1,21,16,-33], ⟨33, 1, [(1,1),(16,1),(21,1),(120,1),(128,-1)]⟩),
  (scl [128,-7,1,28], ⟨7, 1, [(1,-1),(28,-1),(128,1)]⟩),
  (scl [128,117,1,32,21], ⟨0, 0, [(21,-1),(32,1),(117,-1)]⟩),
  (scl [128,118,1,32,22,21], ⟨0, 0, [(21,-1),(22,1),(32,1),(118,-1)]⟩),
  (scl [116,128,1,32,22,21], ⟨0, 0, [(21,-1),(22,1),(32,1),(116,1)]⟩),
  (scl [128,119,1,32,22,21], ⟨0, 0, [(21,-1),(22,1),(32,1),(119,-1)]⟩),
  (scl [127,138,32,16,-150], ⟨150, 1, [(16,1),(32,1),(127,1),(138,1)]⟩),
  (scl [49,25,16], ⟨0, 0, [(16,1),(25,-1),(49,-1)]⟩),
  (scl [49,31,16], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [42,34,21,8], ⟨0, 0, [(8,-1),(21,1),(34,1),(42,-1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [46,25,16], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [47,25,21,16], ⟨0, 0, [(16,1),(21,-1),(25,-1),(47,1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [44,26,21], ⟨0, 0, [(21,1),(26,-1),(44,-1)]⟩),
  (scl [42,33,21,8], ⟨0, 0, [(8,-1),(21,1),(33,1),(42,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [51,44,21,9], ⟨0, 0, [(9,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [60,75,21,9], ⟨0, 0, [(9,-1),(21,1),(60,-1),(75,1)]⟩),
  (scl [-71,47,41,1,21], ⟨71, 1, [(1,1),(21,-1),(41,-1),(47,1)]⟩),
  (scl [48,44,21,14], ⟨0, 0, [(14,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,47,14], ⟨0, 0, [(14,-1),(47,1),(51,1)]⟩),
  (scl [51,45,21,14], ⟨0, 0, [(14,-1),(21,1),(45,-1),(51,1)]⟩),
  (scl [-44,51,65,46,1,21], ⟨44, 1, [(1,-1),(21,1),(46,1),(51,1),(65,-1)]⟩),
  (scl [70,54,8], ⟨0, 0, [(8,-1),(54,1),(70,1)]⟩),
  (scl [45,26,21], ⟨0, 0, [(21,1),(26,-1),(45,-1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [49,36,21], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [54,67,21,8], ⟨0, 0, [(8,-2),(21,1),(54,1),(67,1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [38,26,21], ⟨0, 0, [(21,1),(26,-1),(38,-1)]⟩),
  (scl [75,-49,1,21], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  (scl [128,44,1,33,-37], ⟨37, 1, [(1,-1),(33,-1),(44,-1),(128,1)]⟩),
  (scl [40,25], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,31], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [40,10], ⟨0, 0, [(10,-1),(40,1)]⟩),
  (scl [33,10], ⟨0, 0, [(10,-1),(33,1)]⟩),
  (scl [55,1,29,21,17], ⟨0, 0, [(1,1),(17,-1),(21,-1),(29,1),(55,1)]⟩),
  (scl [74,1,21,-46], ⟨46, 1, [(1,1),(21,-1),(74,1)]⟩),
  (scl [69,49,1,37,14], ⟨0, 0, [(1,1),(14,-1),(69,-1)]⟩),
  (scl [66,161,1,37,21,14], ⟨0, 0, [(1,1),(14,-1),(21,-1),(66,1)]⟩),
  (scl [105,161,49,21,14,9], ⟨0, 0, [(9,-1),(21,1),(105,1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  (scl [57,1,37,21], ⟨0, 0, [(1,-1),(21,1),(57,1)]⟩),
  (scl [53,49,44,1,37,28,10], ⟨0, 0, [(10,-1),(28,-1),(37,3),(44,3),(49,-1),(53,4)]⟩),
  (scl [62,49,44,1,37,28,10], ⟨0, 0, [(1,1),(10,-1),(62,-1)]⟩),
  (scl [60,49,44,1,37,28,10], ⟨0, 0, [(1,1),(10,-1),(49,1),(60,-1)]⟩),
  (scl [55,49,44,1,37,28,21,10], ⟨0, 0, [(1,1),(10,-1),(21,-1),(55,1)]⟩),
  (scl [55,144,49,44,1,21], ⟨0, 0, [(1,2),(21,-1),(44,1),(49,1),(55,1),(144,-1)]⟩),
  (scl [54,49,44,1,37,28,10], ⟨0, 0, [(1,1),(10,-2),(54,1)]⟩),
  (scl [63,49,44,1,37,28,10], ⟨0, 0, [(1,1),(10,-1),(63,-1)]⟩),
  (scl [56,161,46,44,1,37,21], ⟨0, 0, [(1,-1),(21,1),(46,1),(56,1),(161,-1)]⟩),
  (scl [55,161,46,44,1,37,21], ⟨0, 0, [(1,-1),(21,1),(46,1),(55,-1)]⟩),
  (scl [81,1,-21], ⟨21, 1, [(1,1),(81,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [126,127,50,16], ⟨0, 0, [(16,-1),(50,1),(126,1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [66,48,17], ⟨0, 0, [(17,-1),(48,1),(66,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  (scl [51,47,38,25], ⟨0, 0, [(25,-1),(38,-1),(47,1),(51,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [104,50,1,29], ⟨0, 0, [(1,-1),(29,1),(50,1),(104,1)]⟩),
  (scl [105,50,29], ⟨0, 0, [(29,1),(50,1),(105,1)]⟩),
  (scl [80,127,128,151,16,123], ⟨0, 0, [(80,1),(123,-1),(127,-1),(128,-1),(151,1)]⟩),
  (scl [80,124,128,151,16], ⟨0, 0, [(80,1),(124,-1),(128,-2),(151,1)]⟩),
  (scl [80,122,128,151,16], ⟨0, 0, [(80,1),(122,-1),(128,-1),(151,1)]⟩),
  (scl [80,121,128,151,16], ⟨0, 0, [(80,1),(121,1),(128,-1),(151,1)]⟩),
  (scl [80,125,127,128,32,16], ⟨0, 0, [(16,1),(32,1),(80,1),(125,-1),(128,-1)]⟩),
  (scl [128,1,22,-138], ⟨138, 1, [(1,-1),(22,1),(128,2)]⟩),
  (scl [128,1,-127], ⟨127, 1, [(1,-1),(128,1)]⟩),
  (scl [80,102], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩),
  (scl [77,63,44,37], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [60,77,44,37], ⟨0, 0, [(60,1),(77,-1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [63,68,50,37], ⟨0, 0, [(37,1),(50,1),(63,-1),(68,1)]⟩),
  (scl [50,26,10], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [49,22,10], ⟨0, 0, [(10,-1),(22,1)]⟩),
  (scl [50,15], ⟨0, 0, [(15,-1),(50,1)]⟩),
  (scl [64,49,1,14], ⟨0, 0, [(1,1),(14,-2),(64,1)]⟩),
  (scl [46,10], ⟨0, 0, [(10,-1),(46,1)]⟩),
  (scl [46,15], ⟨0, 0, [(15,-1),(46,1)]⟩),
  (scl [47,15], ⟨0, 0, [(15,-1),(47,1)]⟩),
  (scl [49,26,9], ⟨0, 0, [(9,1),(26,-1),(49,-1)]⟩),
  (scl [66,37,15], ⟨0, 0, [(15,-1),(66,1)]⟩),
  (scl [51,49,32,15], ⟨0, 0, [(15,-1),(32,1)]⟩),
  (scl [74,51,14], ⟨0, 0, [(14,-1),(51,1),(74,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [49,28,9,-14], ⟨14, 1, [(9,1),(28,1),(49,-1)]⟩),
  (scl [16,11], ⟨0, 0, [(11,-1),(16,1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  (scl [36,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(36,1)]⟩),
  (scl [46,36,16], ⟨0, 0, [(36,1),(46,1)]⟩),
  (scl [50,26,16,8], ⟨0, 0, [(8,-1),(16,1),(26,-1),(50,1)]⟩),
  (scl [80,127,-50,128], ⟨50, 1, [(80,-1),(127,-1),(128,1)]⟩),
  (scl [59,-2,44,8], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  (scl [48,45,21,17], ⟨0, 0, [(17,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [48,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [40,34], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [75,80,161,49], ⟨0, 0, [(75,1),(80,-1)]⟩),
  (scl [25,14,-28], ⟨28, 1, [(14,1),(25,-1)]⟩),
  (scl [73,48,21], ⟨0, 0, [(48,1),(73,1)]⟩),
  (scl [48,45,21,14], ⟨0, 0, [(14,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [48,42,14], ⟨0, 0, [(14,-1),(42,1),(48,1)]⟩),
  (scl [37,18,-35], ⟨35, 1, [(18,1),(37,-1)]⟩)
]
noncomputable def conflictTableC49 : List (Clause × Conflict) := [
  (scl [35,15], ⟨0, 0, [(15,-1),(35,1)]⟩),
  (scl [42,15], ⟨0, 0, [(15,-1),(42,1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [55,50,49,44,1,37,28,10], ⟨0, 0, [(1,1),(10,-1),(50,-1),(55,1)]⟩),
  (scl [51,10,-26], ⟨26, 1, [(10,1),(51,-1)]⟩),
  (scl [48,35,14], ⟨0, 0, [(14,-1),(35,1),(48,1)]⟩),
  (scl [80,35,14], ⟨0, 0, [(14,1),(35,-1),(80,-1)]⟩),
  (scl [34,15], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [76,157,42,1,33,28,8], ⟨0, 0, [(1,1),(8,-1),(33,1),(42,-1),(76,-1)]⟩),
  (scl [157,159,38,28], ⟨0, 0, [(28,-1),(38,2),(157,2),(159,-3)]⟩),
  (scl [51,47,41,38], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [54,161,144,46,44,1,28], ⟨0, 0, [(1,2),(44,1),(46,-1),(54,1),(144,-1)]⟩),
  (scl [55,144,50,46,44,1,28], ⟨0, 0, [(1,-1),(46,1),(50,1),(55,-1)]⟩),
  (scl [56,144,50,46,44,1,28], ⟨0, 0, [(46,1),(50,1),(56,1),(144,-1)]⟩)
]
noncomputable def conflictTableC50 : List (Clause × Conflict) := [
  (scl [57,161,144,50,46,44,1,28], ⟨0, 0, [(1,-1),(46,1),(50,1),(57,1),(161,-1)]⟩),
  (scl [76,51,144,1,14,9], ⟨0, 0, [(1,2),(9,1),(14,-1),(51,1),(76,-1),(144,-1)]⟩),
  (scl [51,42,14], ⟨0, 0, [(14,-1),(42,1),(51,1)]⟩),
  (scl [50,28,11], ⟨0, 0, [(11,-1),(50,1)]⟩),
  (scl [74,50,41,1,16,-128], ⟨128, 1, [(1,2),(16,1),(41,-1),(50,-1),(74,1)]⟩),
  (scl [66,47,1,17], ⟨0, 0, [(1,1),(17,-1),(47,-1),(66,1)]⟩),
  (scl [33,15], ⟨0, 0, [(15,-1),(33,1)]⟩),
  (scl [32,24], ⟨0, 0, [(24,-1),(32,1)]⟩),
  (scl [50,49,27,16], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [46,27,16], ⟨0, 0, [(27,1),(46,1)]⟩),
  (scl [49,26,16], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [46,26,16], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [32,26,16], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [70,74,80,1,16,-127], ⟨127, 1, [(1,-1),(16,1),(70,1),(74,1),(80,1)]⟩),
  (scl [74,1,15], ⟨0, 0, [(1,1),(15,-2),(74,1)]⟩),
  (scl [74,80,14], ⟨0, 0, [(14,-1),(74,1),(80,1)]⟩)
]
noncomputable def conflictTableC51 : List (Clause × Conflict) := [
  (scl [49,48], ⟨0, 0, [(48,1),(49,-1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [105,35,24], ⟨0, 0, [(24,1),(35,-1),(105,-1)]⟩),
  (scl [48,35,9], ⟨0, 0, [(9,-1),(35,1),(48,1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [101,17,9], ⟨0, 0, [(9,-1),(17,1),(101,1)]⟩),
  (scl [57,50,49,44,1], ⟨0, 0, [(1,-1),(50,1),(57,1)]⟩),
  (scl [40,26,8], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [46,26,9], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [47,44,26], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [33,11], ⟨0, 0, [(11,-1),(33,1)]⟩),
  (scl [24,11], ⟨0, 0, [(11,-1),(24,1)]⟩),
  (scl [72,62,46,37], ⟨0, 0, [(37,1),(46,1),(62,-1),(72,1)]⟩),
  (scl [62,65,46,1,37,24,8], ⟨0, 0, [(46,-1),(62,1),(65,1)]⟩),
  (scl [68,50,46,1,24,8], ⟨0, 0, [(1,-1),(8,-1),(46,1),(50,1),(68,1)]⟩),
  (scl [66,50,46,1,24,8], ⟨0, 0, [(1,-1),(46,1),(50,1),(66,-1)]⟩)
]
noncomputable def conflictTableC52 : List (Clause × Conflict) := [
  (scl [57,50,46,1,37,24,8], ⟨0, 0, [(1,-1),(8,-1),(46,1),(50,1),(57,1)]⟩),
  (scl [55,50,46,1,37,24,8], ⟨0, 0, [(1,-1),(46,1),(50,1),(55,-1)]⟩),
  (scl [50,46,37,11], ⟨0, 0, [(11,-1),(46,1),(50,1)]⟩),
  (scl [50,46,32,11], ⟨0, 0, [(11,-1),(32,1),(46,1),(50,1)]⟩),
  (scl [26,11], ⟨0, 0, [(11,-1),(26,1)]⟩),
  (scl [50,49,37,11], ⟨0, 0, [(11,-1),(50,1)]⟩),
  (scl [50,49,32,11], ⟨0, 0, [(11,-1),(32,1),(50,1)]⟩),
  (scl [51,49,42,30,8], ⟨0, 0, [(8,1),(30,1),(42,-1),(49,-1),(51,-1)]⟩),
  (scl [65,55,50,49,1,37,24,8], ⟨0, 0, [(1,-1),(50,2),(55,-2),(65,1)]⟩),
  (scl [70,55,50,49,1,37,24,8], ⟨0, 0, [(1,1),(24,-1),(37,-1),(49,1),(70,-1)]⟩),
  (scl [74,50,44,1,37,25,9], ⟨0, 0, [(1,1),(25,-1),(44,-1),(50,-1),(74,1)]⟩),
  (scl [44,32,10], ⟨0, 0, [(10,-1),(32,1)]⟩),
  (scl [51,40,15], ⟨0, 0, [(15,-1),(40,1)]⟩),
  (scl [51,53,49,15], ⟨0, 0, [(15,-1),(53,1)]⟩),
  (scl [51,56,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(56,-1)]⟩),
  (scl [51,65,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-2),(65,1)]⟩)
]
noncomputable def conflictTableC53 : List (Clause × Conflict) := [
  (scl [63,51,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(63,-1)]⟩),
  (scl [51,54,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-2),(54,1)]⟩),
  (scl [62,51,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(62,-1)]⟩),
  (scl [60,51,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(60,-1)]⟩),
  (scl [51,55,49,44,37,15], ⟨0, 0, [(15,-1),(55,1)]⟩),
  (scl [102,97,49], ⟨0, 0, [(97,1),(102,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [51,161,49,44,-18], ⟨18, 1, [(44,-1),(49,-1),(51,-1),(161,1)]⟩),
  (scl [49,27,9], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [76,51,68,49,1,24,8], ⟨0, 0, [(68,1),(76,-1)]⟩),
  (scl [65,14], ⟨0, 0, [(14,-1),(65,1)]⟩),
  (scl [30,9,-127], ⟨127, 1, [(9,1),(30,1)]⟩),
  (scl [50,26,14], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩),
  (scl [74,80,45,38,8], ⟨0, 0, [(8,-1),(38,-1),(45,1),(74,1),(80,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48,conflictTableC49,conflictTableC50,conflictTableC51,conflictTableC52,conflictTableC53].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-2],[307,313]),
  (scl [59,-33],[307,320]),
  (scl [60,-34],[307,324]),
  (scl [55,-34,-21],[307,325]),
  (scl [75,-47],[307,328]),
  (scl [-128,-120,-32,-21],[307,329]),
  (scl [71,-16],[307,330]),
  (scl [44,-128,-16],[307,331]),
  (scl [-128,-37],[309,307,332]),
  (scl [-75,47],[307,358]),
  (scl [65,-46,-16],[307,359]),
  (scl [77,-46],[307,360]),
  (scl [78,-47,-44,-21,-16],[307,361]),
  (scl [70,-47,-21,-16],[307,362]),
  (scl [-81,-18],[307,381]),
  (scl [67,-48,-16],[307,382]),
  (scl [-67,-41],[307,387]),
  (scl [70,-41],[307,388]),
  (scl [66,-47,-16],[307,389]),
  (scl [-63,-17],[307,445]),
  (scl [-60,-29,-17],[307,446]),
  (scl [-76,-50,-34,-13],[307,450]),
  (scl [-76,-50,-44,-17],[307,451]),
  (scl [-76,-18],[307,482]),
  (scl [-73,-26,-8],[307,485]),
  (scl [-77,-18],[307,486]),
  (scl [-80,-18],[307,503]),
  (scl [-104,-49,-44,-37,-18,-14,-8],[307,504])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-102,-49,-44,-37,-18,-14,-8],[307,505]),
  (scl [63,-14],[307,506]),
  (scl [-49,-44,-37,-14,-9,208],[307,507]),
  (scl [-44,-9,144],[307,508]),
  (scl [-49,-44,-37,-14,-9,207],[307,509]),
  (scl [-49,-44,-37,-14,-9,210],[307,510]),
  (scl [-49,-44,-37,-14,209],[307,511]),
  (scl [-44,-18,-9,206],[307,512]),
  (scl [-79,-35,-13],[307,518]),
  (scl [-79,-18],[307,519]),
  (scl [-116,-51,-8],[307,520]),
  (scl [-51,-117,-8],[307,521]),
  (scl [-51,-118,-34,-28,-18,-8],[307,522]),
  (scl [-80,-161,-49,-20],[307,525]),
  (scl [-102,-161,-49,-28,-20],[307,527]),
  (scl [-103,-161,-49,-28,-20],[307,528]),
  (scl [-70,-14],[307,529]),
  (scl [-68,-20],[307,530]),
  (scl [-53,-144,-37,-9],[307,532]),
  (scl [-62,-9],[307,533]),
  (scl [-163],[307,534]),
  (scl [-49,-42,-20,-17],[311,558]),
  (scl [-44,-37,-13],[311,584]),
  (scl [-51,-49,-20,160],[307,589]),
  (scl [-49,-17,-8,157],[307,590]),
  (scl [62,-13],[307,591]),
  (scl [-94,-49],[307,593]),
  (scl [-76,-51,-37,-17,-13,160],[307,594])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-91,-17],[307,600]),
  (scl [-94,-38,-17,-13,-8],[307,601]),
  (scl [-127,-99,-17,-13,-8],[307,602]),
  (scl [-100,-17,-13,-8],[307,603]),
  (scl [-127,-102,-21],[307,605]),
  (scl [-105,-97,-17],[307,607]),
  (scl [-73,-127,-17],[307,616]),
  (scl [-51,-103],[307,617]),
  (scl [-127,128],[307,618]),
  (scl [-127,-101,-17,-13,-8,179],[307,619]),
  (scl [-127,-17,-8,176],[307,620]),
  (scl [-127,-8,178],[307,621]),
  (scl [-51,-127,-17,-8,201],[307,622]),
  (scl [-127,-101,-17,-13,-8,177],[307,623]),
  (scl [-51,-127,-119,-129],[307,624]),
  (scl [-76,-51,-30,-17,-8],[307,633]),
  (scl [-94,-28,-17,-13,-8],[307,642]),
  (scl [-95,-28,-20],[307,643]),
  (scl [72,-17],[307,644]),
  (scl [-101,-28,-17,-13,-8],[311,645]),
  (scl [-37,-28,-8],[311,647]),
  (scl [55,-47,-13],[307,649]),
  (scl [-51,-66,-44,-34,-13],[307,654]),
  (scl [-65,-47,-21,-13],[307,658]),
  (scl [-66,-47,-13],[307,659]),
  (scl [-70,-47,-21,-13],[307,660]),
  (scl [-68,-47],[307,661]),
  (scl [-51,-69,-21,-13],[307,662])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-65,-46,-13],[307,663]),
  (scl [-66,-46,-21],[307,664]),
  (scl [-70,-46],[307,665]),
  (scl [-68,-21],[307,670]),
  (scl [-77,-41],[307,671]),
  (scl [-73,-45],[307,672]),
  (scl [-73,-42,-21],[307,673]),
  (scl [-74,-41,-21],[307,674]),
  (scl [-73,-41],[307,675]),
  (scl [-72,-74,-50,-49,-44],[307,677]),
  (scl [-68,-50,-49,-44],[307,678]),
  (scl [-76,-127,-50,-17,-13],[307,679]),
  (scl [-80,-48],[307,680]),
  (scl [-79,-48],[307,681]),
  (scl [-77,-17],[307,682]),
  (scl [-80,-42,-17],[307,683]),
  (scl [-79,-42,-17],[307,684]),
  (scl [-99,-47,-37,-23,-21],[307,685]),
  (scl [-72,-91,-47,-44,-22,-21],[307,686]),
  (scl [-72,-102,-85],[307,687]),
  (scl [-88,-44],[307,688]),
  (scl [-72,-89,-47,-44,-21],[307,689]),
  (scl [-82,-44],[307,690]),
  (scl [-72,-84,-47,-44,-21],[307,691]),
  (scl [-72,-90,-47,-44,-21],[307,692]),
  (scl [-72,-116,-47,-44,-23],[307,693]),
  (scl [-72,-117,-47,-44,-23],[307,694]),
  (scl [-72,-118,-47,-44,-23,-21],[307,695])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-100,-47,-23,-21,-13],[307,696]),
  (scl [-72,-93,-22],[307,704]),
  (scl [-90,-37,-22,-13],[307,707]),
  (scl [-80,-47,-17,-13],[307,709]),
  (scl [-96,-47],[307,712]),
  (scl [-127,-119,-47,-17,-13,-178,-179],[307,716]),
  (scl [-95,-47],[307,718]),
  (scl [-47,-44,-21,-17,160],[307,719]),
  (scl [60,-47,-21,-13],[307,720]),
  (scl [-102,-30,-21,-13],[307,723]),
  (scl [-103,-21],[307,724]),
  (scl [-80,-43,-17],[307,725]),
  (scl [56,-48,-13],[307,727]),
  (scl [-96,-48],[307,728]),
  (scl [-95,-48],[307,729]),
  (scl [-76,-35,-28,-13,-8],[307,730]),
  (scl [-80,-105,-28],[307,731]),
  (scl [-97,-20],[307,737]),
  (scl [-101,-35,-20,-17,-13,-8,175],[307,738]),
  (scl [-100,-35,-23,-20,-17],[307,740]),
  (scl [-94,-35,-23,-20,-17,-13],[307,741]),
  (scl [-60,-45,-8],[1176,786]),
  (scl [-60,-33],[307,797]),
  (scl [-71,-17],[307,798]),
  (scl [-100,-42,-37,-28,-20,-17,-9],[307,799]),
  (scl [-94,-37,-17,-9],[307,800]),
  (scl [-99,-37,-17,-9],[307,801]),
  (scl [-39,-20,-17,-13,-8,201],[307,809])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-39,-17,-13,-8,204],[307,810]),
  (scl [-39,-17,-8,129],[307,811]),
  (scl [-43,-39,-20,-17,-13,-8,203],[307,812]),
  (scl [-43,-39,-20,-17,-13,-8,202],[307,813]),
  (scl [-43,-39,-20,-17,-13,205],[307,814]),
  (scl [-127,-86,-20,-8,38],[307,818]),
  (scl [-62,-127,38],[307,819]),
  (scl [-160],[307,311,820]),
  (scl [-69,-39],[307,830]),
  (scl [-69,-29,-9],[307,834]),
  (scl [-51,-66,-37,-25,-20,-13,-8],[307,854]),
  (scl [-69,-45],[307,855]),
  (scl [-80,-34,-20,-13],[307,856]),
  (scl [-99,-44,-20,-13,-8],[307,857]),
  (scl [-103,-44,-34,-20,-13,-8],[307,858]),
  (scl [-105,-44,-34,-20,-13,-8],[307,1323,859]),
  (scl [-102,-44,-34,-20,-13,-8],[307,860]),
  (scl [-77,-20],[307,862]),
  (scl [-73,-20],[307,863]),
  (scl [-81,-20],[307,867]),
  (scl [-100,-161,-24,-14],[307,868]),
  (scl [-95,-37,-20,-8],[307,869]),
  (scl [-99,-161,-24,-14],[307,870]),
  (scl [-104,-20],[307,879]),
  (scl [-121,-127,-105,-34,-20,-16,-178],[307,880]),
  (scl [-124,-105,-34,-20,-16,-178],[307,881]),
  (scl [-105,-34,-20,-16,-123,-178],[307,882]),
  (scl [-127,-105,-122,-34,-20,-16,-178],[307,883])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-67,-35],[307,891]),
  (scl [-68,-50,-45],[307,892]),
  (scl [-66,-120,-34],[307,903]),
  (scl [-66,-118,-50,-34,-28,-8],[307,904]),
  (scl [-66,-119,-50,-34,-28,-8],[307,905]),
  (scl [-72,-46,-28,-13,-8],[307,906]),
  (scl [-81,-50],[307,907]),
  (scl [-74,-50,-34,-30],[307,908]),
  (scl [67,-42],[307,910]),
  (scl [-51,-42,-34,-28,-8],[307,1323,911]),
  (scl [-67,42],[307,912]),
  (scl [-72,-51,42],[307,913]),
  (scl [-34,-24,-21,97],[307,916]),
  (scl [-72,-34,-24,-13,-8],[307,1323,917]),
  (scl [-102,-24,-21,-13],[307,918]),
  (scl [-104,-21],[307,919]),
  (scl [-96,-42],[307,924]),
  (scl [-159,-28],[307,311,926]),
  (scl [-73,-17],[307,931]),
  (scl [-99,-25,-13,-8],[307,932]),
  (scl [-66,-26,-8],[307,933]),
  (scl [-66,-43],[307,934]),
  (scl [-61],[309,307,935]),
  (scl [81,-21],[307,936]),
  (scl [-55,-48,-16],[309,307,937]),
  (scl [-71,16],[307,939]),
  (scl [-51,-127,-105,129],[307,940]),
  (scl [-102,-28,-21],[307,942])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-97,-21,101],[307,943]),
  (scl [-59,33],[307,944]),
  (scl [-58,32],[307,945]),
  (scl [-75,-21,-16,41],[307,946]),
  (scl [-44,-16,128],[307,947]),
  (scl [-53,-25],[307,948]),
  (scl [-52,-30,-16],[307,949]),
  (scl [-78],[307,310,950]),
  (scl [-92,-34,-29],[1379,307,952]),
  (scl [-54,-49,-16],[1366,956]),
  (scl [-51,-21,128],[307,957]),
  (scl [-77,46],[307,958]),
  (scl [70,-49,-16],[307,959]),
  (scl [-51,-49,-21],[1379,307,960]),
  (scl [-102,-22,-21],[307,962]),
  (scl [-99,-92,-41,-16],[307,963]),
  (scl [-128,-92,-25,-16],[307,964]),
  (scl [-117,-92,-32,-28,-21,-16],[307,965]),
  (scl [-92,-118,-32,-28,-21,-16],[307,966]),
  (scl [-116,-92,-32,-28,-21,-16],[307,967]),
  (scl [-92,-37,-28,-16],[1366,307,970]),
  (scl [-100,-92,-120,-41,-37,-21,-16],[307,972]),
  (scl [-117,-100,-92,-41,-37,-21,-16],[307,973]),
  (scl [-100,-92,-118,-41,-37,-21,-16],[307,974]),
  (scl [-116,-100,-92,-41,-37,-21,-16],[307,975]),
  (scl [-102,-100,-41,-37,-23,-21,-16],[307,977]),
  (scl [-73,-43,-21,-16],[307,979]),
  (scl [-52,-38,-16],[307,980])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-73,-34,-16],[307,981]),
  (scl [-55,-46,-21,-16],[307,982]),
  (scl [-128,-120,-21,-16,33],[307,986]),
  (scl [-128,-28],[308,307,987]),
  (scl [-128,-117,-32,-21],[307,988]),
  (scl [-128,-118,-32,-22,-21],[307,989]),
  (scl [-116,-128,-32,-22,-21],[307,990]),
  (scl [-128,-119,-32,-22,-21],[307,991]),
  (scl [71,-47,-41,-21],[307,1006]),
  (scl [44,-51,-65,-46,-21],[307,1010]),
  (scl [-75,49,-21],[307,1020]),
  (scl [-128,-44,-33,37],[307,1021]),
  (scl [-55,-29,-21,-17],[307,1027]),
  (scl [-74,-21,46],[307,1028]),
  (scl [-69,-49,-37,-14],[307,1029]),
  (scl [-66,-161,-37,-21,-14],[307,1030]),
  (scl [-57,-37,-21],[307,1032]),
  (scl [-53,-49,-44,-37,-28,-10],[307,1033]),
  (scl [-62,-49,-44,-37,-28,-10],[307,1034]),
  (scl [-60,-49,-44,-37,-28,-10],[307,1035]),
  (scl [-55,-49,-44,-37,-28,-21,-10],[307,1036]),
  (scl [-55,-144,-49,-44,-21],[307,1037]),
  (scl [-54,-49,-44,-37,-28,-10],[307,1038]),
  (scl [-63,-49,-44,-37,-28,-10],[307,1039]),
  (scl [-56,-161,-46,-44,-37,-21],[307,1040]),
  (scl [-55,-161,-46,-44,-37,-21],[307,1041]),
  (scl [-81,21],[307,1042]),
  (scl [-104,-50,-29],[307,1050])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-128,-22,138],[307,1057]),
  (scl [-128,127],[307,1058]),
  (scl [-64,-49,-14],[307,1069]),
  (scl [-59,-44,-8],[1176,1084]),
  (scl [-55,-50,-49,-44,-37,-28,-10],[307,1100]),
  (scl [-76,-157,-42,-33,-28,-8],[307,1105]),
  (scl [-54,-161,-144,-46,-44,-28],[307,1109]),
  (scl [-55,-144,-50,-46,-44,-28],[307,1110]),
  (scl [-56,-144,-50,-46,-44,-28],[307,1111]),
  (scl [-57,-161,-144,-50,-46,-44,-28],[307,1112]),
  (scl [-76,-51,-144,-14,-9],[307,1113]),
  (scl [-74,-50,-41,-16,128],[307,1116]),
  (scl [-66,-47,-17],[307,1117]),
  (scl [-70,-74,-80,-16,127],[307,1125]),
  (scl [-74,-15],[307,1126]),
  (scl [-57,-50,-49,-44],[307,1134]),
  (scl [-62,-65,-46,-37,-24,-8],[307,1141]),
  (scl [-68,-50,-46,-24,-8],[307,1142]),
  (scl [-66,-50,-46,-24,-8],[307,1143]),
  (scl [-57,-50,-46,-37,-24,-8],[307,1144]),
  (scl [-55,-50,-46,-37,-24,-8],[307,1145]),
  (scl [-65,-55,-50,-49,-37,-24,-8],[307,1152]),
  (scl [-70,-55,-50,-49,-37,-24,-8],[307,1153]),
  (scl [-74,-50,-44,-37,-25,-9],[307,1154]),
  (scl [-51,-56,-49,-44,-37,-15],[307,1158]),
  (scl [-51,-65,-49,-44,-37,-15],[307,1159]),
  (scl [-63,-51,-49,-44,-37,-15],[307,1160]),
  (scl [-51,-54,-49,-44,-37,-15],[307,1161])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-62,-51,-49,-44,-37,-15],[307,1162]),
  (scl [-60,-51,-49,-44,-37,-15],[307,1163]),
  (scl [-76,-51,-68,-49,-24,-8],[307,1170]),
  (scl [-16,225,15],[309,318,356,6]),
  (scl [-80,-13,-17,236],[1379,1362,1274,1291,734,735,1185,17]),
  (scl [-79,-17,236],[1379,1362,1274,390,781,1174,1185,17]),
  (scl [-16,225],[476,1459]),
  (scl [-18,237],[1190,1202,1213,18]),
  (scl [-79,233],[393,403,14]),
  (scl [-81,-8,240,233],[1350,1426,14,1298,1359,606,1382,21,985]),
  (scl [77,127,-80,236,232,-16],[1379,402,1194,1185,734,1272,1187,13,549,1384,17,1441]),
  (scl [44,42,43,-80,236,232,231,-16],[319,995,1466,1264,1049,12]),
  (scl [-46,-8,-44,35,15,36,230,225],[309,1431,1177,439,488,465,581,1024,6,11,1226]),
  (scl [-8,-44,-50,-80,236,232,230,225],[1379,309,385,1185,1098,1068,1088,734,1272,1468,1383,13,549,17,1127,6,426,592,779,1178]),
  (scl [-13,8,224],[308,334,438,901,5]),
  (scl [-44,-50,-80,235,236,232,230,224,225,71],[309,894,1354,1098,1068,1088,419,460,465,488,1469,1470,6,464,470,1205,1220,579,1171,11,406,778,1065,16]),
  (scl [-14,44,75,42,43,-80,236,231],[1379,734,487,580,581,1127,12,1383,17,1265]),
  (scl [-49,40,44,42,43,231,16],[502,845,12]),
  (scl [-80,235,236,233,232,231,230,224,225,16],[309,1369,394,1272,14,385,893,894,1068,1185,1471,1472,6,355,1473,13,655,656,12]),
  (scl [-80,236,226,225,233],[309,1462,394,1202,14,7,1068,367,1460,6]),
  (scl [-17,13,225],[309,367,371,6]),
  (scl [-18,236],[1379,399,1199,1201,501,1129,17,1185]),
  (scl [-47,-17,233],[385,595,14]),
  (scl [-51,47,-13,-17,236,232],[1379,1323,1185,1362,1274,378,384,398,13,17,592,1231,557]),
  (scl [-46,41,44,40,231],[656,895,896,12]),
  (scl [47,44,-16,236,231,232,-21],[1379,319,1367,404,1185,575,1003,1480,1383,1413,13,17,1092]),
  (scl [-40,225,15],[309,355,487,6]),
  (scl [-14,69,64,-47,235,71,68],[1180,396,1205,1220,1171,406,762,16])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-47,235,231,225,224,-21],[309,315,1482,1462,1369,1263,1180,333,542,1408,541,396,1410,12,419,460,1483,6,1470,1255,1256,1257,592,1061,16,1357]),
  (scl [-13,-44,75,230,-21],[668,667,488,465,336,609,428,1226,1179,11]),
  (scl [-44,47,230,236,232,225,-21],[309,1379,1185,1367,404,315,1485,6,581,1007,1383,1413,13,17,549]),
  (scl [46,47,236,232,-21],[1379,1185,1367,404,1383,1413,17,549,1092,13]),
  (scl [101,94,95,99,98,100,239,96,-21],[1372,20]),
  (scl [-8,-13,239,-17,-51,-21],[1382,1429,630,794,1360,1367,1235,604,767,1242,1244,1234,631,1233,1488,1241,1245,2]),
  (scl [-13,239,-17,-51,-21],[310,1379,1367,404,1274,1362,1385,1410,398,17,794,612,610,384,1180,378,13,1382,1429,764,1403,985,317,8,1359,1298,915,587,1489,1470,614,91,98,615,21,555,635,10]),
  (scl [-39,231,44,40,43,-21],[416,443,535,12]),
  (scl [-35,231,44,40,43,-21],[538,540,872,12]),
  (scl [-41,236,75,-21],[1379,1367,404,1264,1267,1268,17]),
  (scl [-44,230,225,-51,-21],[309,1385,1410,1382,1429,315,1485,483,6]),
  (scl [-32,-240,120,25,-225,9,26,27,31,30,10,-128,-21,242],[310,308,1403,317,8,314,351,439,551,1119,1404,5,40,10,1405,1406,1407,22]),
  (scl [-240,56,60,54,57,25,55,-16,-225,33,9,26,27,31,30,38,35,39,10,34,-128,36,-21,242],[310,308,1366,1182,405,1402,1373,1429,1322,1184,317,8,314,1495,1374,11,169,43,5,767,983,984,15]),
  (scl [-16,-44,-46,-51,-21,242],[309,315,581,582,6,1382,1184,1411,1004,1001,1000,997,498,465,1108,1077,1070,1024,1429,985,1087,1359,1298,1182,1186,1401,998,1402,632,930,747,842,1496,21,1370,1246,626,627,625,22]),
  (scl [-51,44,-46,-240,-225,-21],[310,308,1108,1077,1070,1024,896,895,656,655,378,317,8,316,314,1087,1382,1184,1183,7,119,122,29,12,479,545,874,11,5,439]),
  (scl [44,232,-46,-240,-225,-21],[310,1187,552,378,317,8,369,316,1498,14,173,129,178,7,1481]),
  (scl [51,-44,17,-240,-225,-21],[310,317,8,369,316,14,961,129,1429,7,1376]),
  (scl [-16,-44,-46,-240,-225,-21],[310,308,1366,378,1500,1382,1184,1411,1373,465,1429,1322,1004,668,1108,1077,1070,1024,317,8,314,1182,1186,1401,1497,405,632,930,747,842,55,5,439,767,1374,11,983,984,169,15]),
  (scl [-44,-46,-240,-225,-21],[310,308,1108,1077,1070,1024,378,317,8,316,314,465,668,1500,1382,1004,1184,1411,1501,7,119,29,11,5,439]),
  (scl [-46,-240,-225,-21],[310,317,8,369,1502,1498,1499,14,175]),
  (scl [16,-49,42,43,226,231,44,18],[7,1473,366]),
  (scl [-38,24,29,-8,31,25,-16,27,26,229],[337,335,346,353,10]),
  (scl [33,38,32,34,-16,39,36,35,230],[568,11]),
  (scl [51,44,-240,-225,-21],[310,308,1503,317,8,369,316,314,14,961,53,168,175,173,162,129,178,1487,1180,333,542,544,1064,543,1410,1017,1016,1504,354,454,567,999,994,5,335,337,439,629,822,1505,1506,321,571,10,1252]),
  (scl [44,-240,-225,-21],[310,1379,1503,1413,1383,1367,404,317,8,316,1507,384,1382,1385,1429,1183,1410,1180,13,176,125,17,7,1238]),
  (scl [-17,-240,-225,-21],[310,1323,1379,1367,1508,472,1352,1503,1413,1383,404,317,8,369,1362,794,1295,14,1185,178,17]),
  (scl [-240,-225,-21],[310,1379,308,1367,404,317,8,316,314,1503,1383,1413,1508,465,488,667,668,1001,1509,1500,384,1382,1385,1004,1101,1184,1410,1411,1180,13,176,125,48,165,17,7,5,1400,439,11]),
  (scl [-16,-44,-225,-21],[310,1379,308,1001,1000,997,668,667,498,488,465,1510,317,8,1359,1298,314,354,454,1376,357,1188,1184,985,1403,1429,575,1411,21,961,1003,1402,555,606,1370,954,614,5,1246,626,627,625,1388,576,22,41,44,49,10,13,551,1024,1506])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-51,47,-44,-225,-21],[310,308,1511,1001,668,667,488,465,1510,317,8,1359,1298,316,314,384,1382,1385,1004,370,1101,1184,985,1429,7,1411,21,606,1370,5,1246,626,627,625,27,30,25,13,22,1024,1181,11]),
  (scl [-9,33,230,229,234,-46,49,-44,-21],[1366,1373,1024,1187,1001,1000,997,668,667,498,488,465,455,457,459,463,1223,461,1207,1374,11,1222,326,433,1416,1063,1062,10,480,1424,1425,1434,15]),
  (scl [33,230,229,234,224,-46,49,-44,240,-21],[308,1070,1024,668,667,488,465,1367,1359,1298,314,1513,5,439,606,11,21,473]),
  (scl [-46,49,-233,-44,-225,-21],[310,308,1511,1510,317,8,316,314,378,1070,7,28,126,115,118,1514,1177,828,1431,5]),
  (scl [-224,46,-233,47,-225,-21],[310,317,8,46,51,1487]),
  (scl [-226,46,-233,47,-225,-21],[310,317,8,123,128,1487]),
  (scl [49,-44,-225,-21],[310,1379,1511,1367,404,317,8,369,316,1410,1180,1512,14,1515,1383,1413,1517,7,1362,1086,17,13,174]),
  (scl [-9,34,37,230,36,35,39,38],[459,828,11]),
  (scl [47,-44,-225,-21],[310,1379,308,369,1518,1385,14,955,554,549,312,1511,668,667,488,465,1367,404,317,8,316,314,1185,1516,1517,17,7,167,368,1485,562,557,1519,5,439,1061,11,323]),
  (scl [-8,230,-49,-44,240,-21],[668,667,488,465,1367,1359,1298,439,606,1061,21,323,473,1165,11,1356]),
  (scl [-34,8,224,-49,11],[308,838,844,5]),
  (scl [-10,33,34,230,229,234,56,-49,-44,-21],[1366,1373,1001,1000,997,668,667,498,488,465,497,887,1155,850,1067,1374,11,326,433,1416,10,1418,1423,1417,1420,1419,1422,15]),
  (scl [-63,235,-47,71,67,69,64,68],[406,762,839,1166,16]),
  (scl [59,63,8,14,230,229,234,224,-75,-49,-44,-21],[308,1366,314,1522,475,1001,1000,997,668,667,498,488,465,1177,1523,5,455,457,459,463,1223,1078,1005,1207,1519,1374,1222,1421,326,433,1416,15,10,434]),
  (scl [-44,-225,-21],[310,1323,1224,308,1510,317,8,1367,1263,369,316,314,419,460,472,1511,1369,1518,1385,14,1520,1180,1295,7,28,126,127,115,118,1483,1521,1524,1525,462,1373,5,1026]),
  (scl [-59,229,224,240,-21],[1224,308,1367,1359,1298,314,462,572,1373,321,492,493,495,1026,1047,5,335,337,606,21,1236,1371,629,10]),
  (scl [-47,-30,43,37,32,33,231,230,44,-21],[456,1492,1491,346,1180,542,1064,1410,11,1473,570]),
  (scl [-30,43,-8,-226,-233,-225,-21],[310,1367,1298,1359,1510,606,21,473,439,317,8,28,115,1527,1177,128,121,118,1526,456,1528,1185,1517,1493,1480]),
  (scl [-25,-8,-226,-233,-225,-21],[1367,375,471,1517,1180]),
  (scl [-27,37,32,33,230],[338,339,412,413,444,11]),
  (scl [-31,37,-8,33,230,-21],[439,347,348,349,350,440,11]),
  (scl [26,-8,-226,-233,-225,-21],[310,317,8,118,1510,28,115,1527,1177,1367,1298,1359,606,21,473,1532,439,1531,1530,1236,629,1371,1526,822,337,335,815,10,1529]),
  (scl [-8,-226,-233,-225,-21],[310,1510,317,8,28,115,1527,1177,118,1367,1359,1298,439,606,21,473,1533,343,344,345,417,1019,11]),
  (scl [47,-226,-233,-225,-21],[310,308,1534,317,8,128,121,28,1526,314,1185,1517,1493,1070,1480,5,874]),
  (scl [-9,-49,42,43,231,44],[354,874,1473]),
  (scl [-226,-233,-225,-21],[310,308,1526,317,8,314,28,121,1534,1535,1180,333,542,1410,1536,5,454,1025,1473]),
  (scl [32,33,234,230,57,60,55,54,34,-16,56,39,36,35],[1366,568,1373,1182,410,405,1374,11,806,1399,15]),
  (scl [-102,-32,229,25,31,-49,-21],[1119,551,539,351,1016,1017,1371,1386,10])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-32,229,242,25,-16,-49,240,-21],[994,1016,1017,1359,1298,351,539,551,1119,1539,21,954,951,10,969,1390,1391,968,1389,22]),
  (scl [-92,-37,29,24,30,239,229,242,-16,-47,-21],[999,1180,1375,1410,994,1016,1017,1230,1294,1292,951,1387,1392,10,971,721,976,1372,20,1393,1394,1395,1396,22]),
  (scl [-224,-16,-47,-233,-225,-21],[310,1366,1189,770,1182,928,769,999,1180,1375,566,567,1410,994,1016,1017,1230,475,543,1064,1294,1292,544,1510,317,8,1359,1298,54,39,42,50,52,1540,1538,321,323,322,571,1541,954,21,1371,1386,1165,10,971,976,1277,1397,20]),
  (scl [-30,37,32,231,-47,-233,-225,-21],[310,1366,316,1526,333,1180,1410,542,1537,1504,571,1373,1374,1189,770,1182,928,769,410,405,566,475,317,8,824,1528,1378,166,15]),
  (scl [231,9,-47,-233,-225,-21],[310,1366,308,1180,1410,1385,961,1016,1017,475,543,1064,544,542,333,1537,1526,1510,317,8,1367,1359,1298,316,314,1504,1182,454,994,1189,567,566,999,769,928,770,1542,5,335,337,439,606,822,629,21,473,1371,571,1543,10,159,161,1538]),
  (scl [-16,-47,-233,-225,-21],[310,1366,308,1180,475,543,1064,544,1510,317,8,314,1182,354,454,1189,567,566,1542,769,928,1544,5,770,160,163,171,439,1538,1527,1177]),
  (scl [-52,-38,224,229,-17,-49,-21],[308,440,346,1250,368,1016,1017,1367,314,420,435,573,640,5,455,463,524,10]),
  (scl [-54,-38,224,229,-17,27,26,-49,11],[308,440,346,1250,368,421,434,641,5,455,457,463,524,10]),
  (scl [55,32,59,234,224,230,229,-17,-47,44,-21],[1366,308,1374,1177,1367,437,1250,1195,368,1180,1410,1016,1017,475,543,1064,544,314,1253,1179,562,11,346,440,806,840,1546,1547,15,436,1196,1005,5,335,337,822,1228,628,10,1106]),
  (scl [-60,29,-75,224,229,-17,44,-21],[308,615,1410,1016,1017,368,314,1005,5,335,337,822,808,807,628,10,1361]),
  (scl [-8,-55,-72,240,-21],[1359,1298,606,427,21,1279]),
  (scl [32,-75,-47,234,224,230,229,33,-17,-225,-21],[308,1410,1016,1017,543,1064,544,1373,1250,368,1526,1510,314,1548,1412,615,1549,1178,561,11,346,440,1550,5,455,457,463,524,10]),
  (scl [-231,229,33,-17,-233,-225,-21],[310,1379,308,378,1413,1362,1274,368,1367,404,317,8,314,170,172,163,45,171,1487,17,1551,439,459,5]),
  (scl [-27,230,32,-17,33],[414,1531]),
  (scl [-21,-31,-9,32,230,-17,229],[851,1429,997,611,440,379,350,348,334,1476,828,366,363,369,349,612,1382,11,14,441,1552,12]),
  (scl [-36,-228,44,49,45,-225,-17],[378,366,363,441,537,1013,1064,1087,1099,12,13,14,184]),
  (scl [-31,-9,32,230,-17,229],[310,334,1476,378,348,350,379,440,611,805,997,1554,9,1555,1519,538,544,795,1098,1131,794,8,13,14,150]),
  (scl [-232,-35,21,-225,-17],[1098,538,794,14,766,925,1426,9,189,188,18,1461]),
  (scl [-231,-35,21,-225,-17],[1098,538,794,14,766,925,1426,9,186,187,1461,18]),
  (scl [-80,236,-17],[1379,1362,1274,734,735,925,17,1440,1185]),
  (scl [-66,-20,232,231,-17],[563,1311,1182,378,366,392,1365,1046,846,13,1473]),
  (scl [-49,42,44,231,226,18,16],[517,1504]),
  (scl [37,38,33,32,39,36,230,35,-17],[557,11]),
  (scl [-9,-45,-48,49,-20,230,229,35,-17],[825,611,416,1013,455,457,459,463,828,461,833,803,829,1562,491,832,10]),
  (scl [44,-20,232,231,230,229,226,224,18,35,-17],[308,563,1311,1182,710,378,368,366,363,847,1561,13,515,752,1013,12,416,1563,5,439,1309,785,1178,448,495,615,11,629,817]),
  (scl [236,-233,-225,35,21,-17],[310,1426,9,378,1461,1477,1559,18,156,59,132,181,183,187,189,8,563,1564,791,846,13,1225]),
  (scl [-233,-225,35,21,-17],[310,1426,9,1565,155,186,188,193,8,787,1560,18,925]),
  (scl [-20,233,237],[1464,372,1335,14,18,394])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-37,-44,-49,-17],[562,1226]),
  (scl [-80,231,35,47,-17,-228,-227,-225,18],[308,1311,1182,710,378,368,1272,1088,1275,1299,1559,112,143,36,151,13,831,1504,465,1568,557,1519,5,439,1061,11,323]),
  (scl [-81,-17,-228,-227,233,-225],[1379,1478,1185,1362,1274,378,404,1350,1426,14,1413,384,1385,17,13,151]),
  (scl [-17,-228,233,-225,237],[310,1567,8,1464,1463,1478,1570,18,925,1559,148,766,1569]),
  (scl [-46,-8,-16,230,231,35,36],[439,319,655,1024,1077,1480,465,1061,1506,323]),
  (scl [-44,34,39,-8,-16,230,35,36],[439,465,1061,1506,323]),
  (scl [-236,-225,-50,36,48,-228,-227,18,47,17],[308,1098,112,148,136,143,36,151,7,354,454,1079,5,335,337,439,1082,1572,13,831,994,1120,570,993,1573,995,822,629,1505,1506,321,571,10,1252]),
  (scl [-16,44,-74,-50,-49],[1003,1183,1439]),
  (scl [-37,10,31,25,24,30,9,229,224,-50,-49],[308,326,650,1149,5,335,337,377,1252,10]),
  (scl [44,230,-74,-50,-49,35,-227,-228,-225,-80,17],[308,894,831,517,502,1088,1202,1575,7,845,24,107,105,12,1536,456,479,545,550,1022,1023,1025,1089,1576,11,439,1150,5]),
  (scl [-32,224,-44,-50,-49],[308,439,459,1150,1155,5]),
  (scl [-11,32,230,38,-50,-49],[1099,1098,831,899,1138,1149,11]),
  (scl [8,9,72,66,230,229,235,234,224,-44,-50,-49],[308,1366,465,1578,1579,1374,1443,1270,997,498,460,419,894,1354,1099,1098,831,5,1522,454,497,887,1026,1066,850,1067,1369,1373,11,326,433,650,10,1418,1423,1417,1432,1419,1422,15,842,843,16]),
  (scl [-56,71,72,66,235,68,69,64,67],[842,843,16]),
  (scl [-65,55,60,56,52,53,59,58,234,57,-49],[1366,793,839,929,15]),
  (scl [55,60,52,71,53,59,-8,58,72,66,235,234,57,68,69,64,67,-49],[1366,1581,1582,16,792,1011,1166,15]),
  (scl [-55,71,-37,-8,72,66,235,-44,-50,-49],[1061,1270,460,419,894,1354,1449,1450,16]),
  (scl [55,52,-49,71,53,59,-8,58,72,66,235,234,57,68,69,64,67],[1583,634,747,16]),
  (scl [34,-8,32,72,66,230,235,234,-44,-50,-49],[1061,827,323,1431,1374,1443,1270,465,460,419,894,1354,1099,1098,831,1573,11,1369,433,1584,1585]),
  (scl [-34,72,66,235,68,69,64,67,-49],[1178,771,634,1167,16]),
  (scl [-225,-226,-44,-50,-49],[310,1379,1270,997,498,465,460,419,894,1354,385,1185,372,8,369,9,1099,1098,1350,403,831,554,549,24,112,113,110,111,105,106,18,734,17,923,1127,1269,1578,1587,1586,1580,455,457,463,1073,1169,1078,1519,326,1451,10]),
  (scl [235,72,66,225,-44,-50,-49],[309,1462,1369,1270,460,419,894,1354,1068,1587,592,6,1220,1171,16]),
  (scl [-235,-226,-44,-50,-49],[310,1379,309,1588,385,1185,372,8,369,9,1068,1350,403,554,549,220,221,64,212,203,18,1469,734,1470,17,6,1127]),
  (scl [-72,-226,-44,-50,-49],[310,309,1379,1588,385,1185,372,8,369,9,1068,554,549,406,1269,1205,6,592,1197,17,65,1470,1061,1357]),
  (scl [-226,-44,-50,-49],[310,309,1379,385,1185,372,8,369,9,1068,1350,403,554,549,1588,1590,1591,1589,778,923,1205,6,592,1346,1197,17,65,223,225,1470,18,732,733,426,1347,1348,22]),
  (scl [225,226,-44,18,-49],[1462,7,1568,1476,557,592]),
  (scl [-34,226,-44,18,-49],[570,7,1568,557]),
  (scl [-17,-44,-50,-49],[310,1379,400,1592,1593,385,1185,372,8,369,9,1098,554,549,1250,1566,1198,1269,1571,17,158])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-237,37,-44,-50,-49],[310,400,1592,1595,7,571,1594,1593,465,372,8,369,9,1099,1098,831,37,144,1578,11]),
  (scl [224,37,-44,-50,-49],[310,308,1366,400,1592,1595,7,571,1373,1384,1376,1429,783,843,1182,1167,410,405,1381,1079,454,354,1594,1593,1443,465,372,8,369,9,1099,1098,831,1578,5,1374,11,1061,767,142,827,983,15]),
  (scl [37,-44,-50,-49],[310,400,1592,1595,7,1376,1429,1044,1403,993,1120,1122,1594,1593,997,498,465,372,8,369,9,1099,1098,1350,403,831,571,1596,18,1597,38,31,32,11,351,551,1119,1056,10,1428,992,938,1053,1054,1055,1052,23]),
  (scl [-44,-50,-49],[400,1592,1595,7,1376,1598,1184]),
  (scl [-16,-37,-50,-49],[310,1379,500,491,1599,385,1185,372,8,369,9,1099,1350,403,400,1128,554,549,318,354,454,1462,993,1575,327,562,1574,17,734,18,37,137,1576]),
  (scl [-225,-226,17,-50,-49],[310,1379,1599,385,1185,372,8,369,9,1099,1098,1350,403,400,1128,554,549,1574,113,106,18,1577,734,17]),
  (scl [17,-37,-50,-49],[310,1379,309,1600,845,500,491,1599,385,1185,372,8,369,9,1068,1350,894,403,400,554,549,517,502,7,1601,1482,12,209,61,197,208,18,734,17,1127,6,334,438,374,1470,1576,822]),
  (scl [-37,-50,-49],[310,1379,308,1599,385,1185,372,8,369,9,894,554,549,517,502,491,500,1149,1600,845,1602,366,368,562,561,448,12,334,1229,1197,411,17,263,84,5,1576,822]),
  (scl [-17,41,-50,-49],[310,1603,1599,372,8,369,9,1098,894,517,502,366,557,12,592,1476,1566,149,1571]),
  (scl [16,-50,-49],[310,1379,309,1603,1599,385,1185,372,8,369,9,1068,1350,894,403,400,554,549,517,502,845,1604,7,1601,1482,12,209,61,197,200,208,18,734,17,1127,6,336,609,588,592,374,909,1470,1531,1178,1351,335,337,822,425,779,1380,10]),
  (scl [-50,-49],[310,1379,308,1128,831,554,549,369,372,385,400,403,1350,1098,1099,9,8,1185,1599,1603,1605,1182,354,454,1079,1462,570,1381,1384,1575,571,1311,1167,1574,770,843,17,734,1018,18,37,144,157,5,1538,439]),
  (scl [-237,37,-227,-228,-16,44,-49],[308,571,1003,872,995,993,570,994,1122,1462,1079,454,354,1606,831,156,37,137,144,14,5,1087,439,822,629,886,11,1505]),
  (scl [-229,-8,237,-227,-228,42,-16,44,43],[1462,133,135,136,138,134,1467,1464,1465,18]),
  (scl [-36,229,27,29,24,-8,59,-227,-228,56,57,60,25,54,31,26,-16,50],[1366,439,1374,337,335,1182,410,405,1462,478,1080,1087,10,14,824,1378,154,15]),
  (scl [-8,37,-227,-228,-16,44,-49],[1607,571,1373,1003,1192,1352,1384,843,770,872,1182,1167,995,993,1381,570,994,1122,1462,1606,831,554,517,439,822,629,886,1608,1505,1609,11,141,145,143,140,1464,1465,1466,18]),
  (scl [37,-227,-228,-16,44,-49],[308,995,1183,1462,1079,454,354,1606,554,1607,1610,5,35,34,36,1464,14,1466,18,1382,1426]),
  (scl [-224,237,-227,-228,127,128,-16,-49],[1462,1606,554,35,34,36,1464,14,1466,18,1382,1426]),
  (scl [237,-227,-228,-16,44,-49],[308,1611,327,650,491,326,1003,1192,1352,995,1183,993,994,1122,1079,454,354,517,1612,5,335,337,1252,1608,10]),
  (scl [-227,-228,-16,44,-49],[308,993,994,1122,1462,1079,454,354,1611,326,491,650,327,1613,37,137,5,335,337,1252,10]),
  (scl [-237,-233,-20,-228,25,34,31,-41,26,-16,44,39],[308,873,872,995,1462,1079,454,354,59,181,183,5,335,337,439,822,629,886,885,10,380,1252,11,571]),
  (scl [-228,-16,44,-49],[310,1323,1379,308,995,993,570,994,1003,1122,1462,1079,454,354,1606,831,554,549,1614,8,563,787,788,1335,1339,1227,1185,14,1615,18,734,1059,1060,17,194,58,180,21,5,1304,335,337,822,629,886,885,10]),
  (scl [-16,44,-49],[1606,1462,1003,1616,9,1385,575,14,1545]),
  (scl [-225,-21,44,-49],[310,1606,1385,14,317,8,547,316,1617,517,1510,1537,1504,7,160,45,1552,1527,1177]),
  (scl [-17,240,224,225,-21,-49],[1250,1476,592,1470,1179,1550]),
  (scl [-8,-75,230,33,240,229,-21,44,-49],[309,1618,1385,961,1014,548,1016,1017,1367,1359,1298,315,831,335,337,439,471,808,822,629,606,21,473,1371,10,346,1297,11,6,464]),
  (scl [240,229,224,-21,44,-49],[310,1379,309,308,517,1617,845,547,502,315,1618,1482,12,1606,1385,14,1367,404,317,8,1014,548,312,1413,1263,316,314,1369,831,554,549,1527,1177,1619,7,234,229,237,238,1487,17,1620,1470,1522,6,452,1430,5,1483,841,1414,1519]),
  (scl [229,224,-21,44,-49],[310,1379,517,1617,845,547,502,315,1618,1482,12,1606,1385,14,1367,404,317,8,312,1413,316,554,549,1621,292,239,17,7,1185,1476,376,1296,1549]),
  (scl [224,-21,44,-49],[310,517,1617,845,547,502,315,1618,1482,12,1606,1385,14,317,8,316,1622,226,287,7,1619])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-22,-37,-13,-72,91,-47,238,-21],[698,700,701,703,1289,705,706,699,702,1290,708,19]),
  (scl [-23,-37,-13,-47,239,-21,94],[1296,921,1294,1292,1288,697,976,1488]),
  (scl [24,23,22,30,29,25,31,-13,229,27,26],[585,10]),
  (scl [-21,44,-49],[310,1617,845,1606,1230,517,502,312,315,316,317,1298,1359,547,1017,1016,1385,8,14,1618,1482,12,1623,96,72,92,94,95,93,90,7,1487,1232,1250,1476,588,592,374,376,557,491,1624,1625,1626,1358,1356,21,1237]),
  (scl [-231,-227,-233,81,-228,16],[207,274,275,1477,7,1559,1461,18]),
  (scl [-17,229,-227,-233,225,44,-49],[1617,1627,9,1426,1628,845,517,502,366,1476,12,588,592,374,376,610,1275,1276,823,557,18,491,88,1470,335,337,822,1626]),
  (scl [-237,17,-227,-233,-228,16],[281,218,1477,7]),
  (scl [-79,236,-49],[1379,554,549,390,781,1174,1185,17]),
  (scl [-74,231,225,44,-49],[1617,517,1045,1442,1473,1482]),
  (scl [-47,231,225,44,-49],[1617,517,542,1072,1473,1482]),
  (scl [-40,75,74,-227,-233,44,-49],[1379,1627,1426,9,1617,554,549,366,513,1630,7,217,1631,17,18,734]),
  (scl [-237,-227,-233,225,44,-49],[1627,9,1617,266,1630,1629]),
  (scl [-79,-42,-227,-233,44,-49],[395,1627,9,1617,1276,1631,7,217]),
  (scl [-227,-233,225,44,-49],[1379,1627,1426,9,1617,845,554,549,517,502,1628,1632,1633,1185,1634,12,395,1635,1636,18,734,1275,17,7,217]),
  (scl [-80,-233,225,44,-49],[310,1379,517,1617,845,1637,8,847,502,531,1482,12,563,1185,788,523,1627,9,554,549,734,17,254,7,1476,592,1328]),
  (scl [-233,225,44,-49],[310,1627,1426,9,1617,845,517,502,1637,8,523,531,787,847,1482,12,1638,18,101,297,255,298,7,1476,336,609,588,592,374,376,1470,780,1553,417,782,335,337,822,10]),
  (scl [-17,225,44,-49],[310,1323,1379,1606,1639,14,1227,8,1464,1627,1426,394,18,9,554,549,1478,1476,398,1185,588,592,374,376,447,657,557,491,1231,17,89,267,1470,335,337,822,1626]),
  (scl [-8,229,-13,225,44,-49],[1323,310,1606,1639,14,657,447,374,592,588,355,1640,1227,8,1464,1627,1426,394,18,1043,9,1617,845,517,502,335,337,822,629,1626,442,1151,7,12,209]),
  (scl [-224,17,-227,-237,-228,16],[66,89,7,1477]),
  (scl [-229,17,-227,-237,-228,16],[199,267,7,1477]),
  (scl [-13,225,44,-49],[1323,310,1617,1627,9,1639,1464,1426,1606,14,394,18,1227,8,1640,1643,1642,1470,1641]),
  (scl [-18,233,44,-49],[1323,310,1606,14,1227,8,1464,1627,1426,394,18,9,1617,845,517,502,395,513,1477,12,276]),
  (scl [-40,-51,225],[1482,1156]),
  (scl [225,44,-49],[1323,310,309,1627,1426,9,1617,1606,517,1639,1464,14,394,1227,18,8,1640,1644,1645,7,209,1646,1473,1097,1114,6]),
  (scl [-8,233,-42,44,-49],[1379,310,1366,395,1617,1647,1627,9,847,8,1464,1426,1606,14,394,18,113,7,158,152,542,1479,562,430,1250,1045,554,1185,549,17,157,144,137,1352,423,1043,636,409,823,610,538,537,831,335,337,439,808,467,822,1228,807,629,641,639,640,10,1361,1433,628,1373,1562,806,840,15]),
  (scl [29,30,28,31,24,23,22,-17,229,-42],[823,610,615,10]),
  (scl [233,-42,44,-49],[310,308,1224,1366,1352,636,409,847,8,898,823,610,542,538,537,395,1647,1627,1426,9,1617,1606,831,1464,14,394,1043,1101,423,18,37,152,158,137,144,157,113,7,430,1479,562,557,1648,5,455,457,459,462,463,1223,1556,524,1172,1519,1374,806,1547,1649,420,1196,15]),
  (scl [-42,44,-49],[310,1647,1627,9,1617,395,538,847,8,1650,1566,109,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-227,-226,44,-49],[1647,1627,1426,9,1606,112,109,113,1631,14,18,394]),
  (scl [-226,44,-49],[310,1323,1379,1647,1627,1426,9,1606,554,549,1652,8,563,787,788,1227,1185,14,132,131,18,17,734]),
  (scl [-18,44,-49],[310,1647,1627,9,523,1463,1645,8,156]),
  (scl [44,-49],[1606,517,1617,1627,1647,1651,1653,1654,1504,7,1558,1566,794,14]),
  (scl [233,-17,-49],[1323,310,308,1655,1568,557,592,1476,1526,9,710,368,465,1606,831,14,1571,1227,1087,794,8,538,37,144,1519,5,439,1061,11,323]),
  (scl [-17,-44,-49],[310,1568,557,592,1476,1526,9,1426,1656,1566,766,564,925,8,155,156,1631,18]),
  (scl [-227,-233,-225,-49],[1655,1526,1426,9,1657,1606,554,109,155,156,150,1477,1631,7,18,1376,1466,1083]),
  (scl [-233,-225,-49],[310,1379,1655,1526,1426,9,1657,554,549,1658,8,523,563,787,788,565,1185,7,132,131,18,17,734]),
  (scl [-225,-49],[1323,310,1655,1657,1606,1526,9,1426,1659,1464,14,394,1227,1043,18,8,1429,158,113,1376,1477,7]),
  (scl [-42,13,-51,225],[309,1097,1114,6]),
  (scl [-14,34,37,35,230,36,-49],[1655,465,831,470,579,11]),
  (scl [34,37,35,230,-51,-49],[309,1087,1660,1655,465,831,592,1662,6,1118,1075,11]),
  (scl [-34,-76,-226,233,-49],[1323,310,309,1606,14,1227,8,1464,394,1385,1426,18,9,221,219,1660,1462,1655,1657,1642,1369,460,419,1178,464,861,899,1104,1522,1310,6,439,1061,1431,426,1018,768,646,1254,1374,1357,1458,1353,1585,1354]),
  (scl [-37,13,235,234,161,-51,-49],[309,1366,1660,1661,1355,1354,1462,1369,1655,460,419,432,433,577,6,1118,1157,1456,1074,1457,1454,1452,1453,1455,1164,1373,15,407,770,16]),
  (scl [-24,-68,10,11,-76,233,-49],[1323,310,308,1660,1462,1606,14,1385,9,1227,8,1655,1657,1464,394,1426,18,1642,463,1458,5]),
  (scl [-76,18,233,-49],[1323,310,309,308,1464,1606,14,394,1385,1426,18,1227,8,9,1660,1655,1593,204,221,219,1168,1462,1657,1642,1369,460,419,1664,592,1661,1354,1355,1665,1663,766,888,1096,499,6,1220,1171,16,1666,1061,5,1207,1438]),
  (scl [-47,-51,-49],[309,1660,1655,1072,653,1008,6,592]),
  (scl [-8,-37,-18,240,-14,103,-49],[1095,1655,1061,1203,1204,1130,21]),
  (scl [-236,-14,233,-49],[1323,310,308,466,452,1660,1462,1606,14,1385,9,1227,8,1655,1657,1464,394,1426,18,1642,1239,223,284,1593,481,577,1210,1669,5,1207,1211,1206,1208,1209,4]),
  (scl [-14,233,-49],[1379,1606,14,1668,1185,554,549,1076,1670,1477,17,1667]),
  (scl [-15,233,-49],[1323,310,1379,1606,14,1668,1185,1464,394,1385,1426,18,9,1227,8,1660,1655,554,549,453,1442,1593,1667,223,17]),
  (scl [236,233,-49],[1323,310,309,1379,1671,1660,1672,6,592,1462,1606,14,1385,9,1227,8,1655,1657,1464,394,1426,18,1642,1470,426,775,1668,1185,554,549,1477,17,1667]),
  (scl [233,-49],[1323,310,309,1660,1462,1655,1657,1606,1464,14,394,1227,1385,8,9,1426,18,1642,1671,1672,6,592,1470,426,1214,1215,776,1673,223,285,1593,583,1216,22]),
  (scl [-18,-236,-233],[310,316,523,1463,9,8,281]),
  (scl [-13,-80,-20,-49],[592,1328]),
  (scl [-228,-236,-49],[310,309,1660,1655,1674,1675,1593,217,259,251,8,531,787,1335,564,804,18,1217,1676,6,464,1662,577]),
  (scl [-236,-49],[310,309,1674,1660,1462,1369,1655,460,419,1675,1593,1677,9,314,315,317,1263,1367,548,1014,8,472,245,77,233,247,1521,1470,1522,6,1205,1220,1171,1662,406,577,16,1415]),
  (scl [-81,34,13,-227,-49],[309,1379,308,1660,1655,1678,1477,1593,1674,1462,1369,997,498,460,419,554,549,312,404,1426,314,315,1263,1298,1359,1413,1017,1016,548,1014,6,17,452,1185,1483,76,246,228,232,1521,1662,5,326,577,455,457,463,1031,21,1371,1091,10])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-14,-80,230,34,-49],[1379,1088,734,1678,1655,554,549,1103,1127,1662,17,577,1090]),
  (scl [34,13,-227,-49],[309,1379,1660,1655,1678,1477,1593,1631,1674,1462,1657,554,549,1679,1367,9,202,1630,18,734,1680,6,1072,1442,1185,17]),
  (scl [13,-227,-49],[309,1660,1681,464,1104,6]),
  (scl [81,-227,-49],[1379,1682,592,901,1660,1655,1678,1477,1593,1631,1674,1462,1657,460,419,554,549,1367,9,216,1630,63,18,1522,734,763,1061,1253,1357,1185,17,397,923,900,1587]),
  (scl [-8,-227,-49],[1683,1426,1359,1298,1263,1682,592,922,1655,472,1660,1678,1477,1593,1674,460,419,1061,606,1358,1357,21,1587,246]),
  (scl [-22,92,85,-72,238,-47,-21,-44],[1284,1283,1281,1282,1280,698,1289,705,706,1278,19]),
  (scl [-23,-72,242,-47,120,-21,-44],[721,1285,1286,1287,22]),
  (scl [-227,-49],[1379,1660,1655,1678,1477,1593,1674,997,498,460,419,554,549,1682,592,374,1178,413,417,1683,404,1426,472,897,922,1263,722,17,1185,1684,1470,586,79,76,78,68,587,1587,422,1686,1626,700,556,1685]),
  (scl [-13,-49],[1379,310,1674,1687,8,317,9,1660,1655,1678,1477,1593,1631,1335,554,788,549,563,1185,17,734,18,82,261,1339,592,1470,1332,1330,1331,21]),
  (scl [-8,-49],[1379,309,310,1687,8,531,1660,1688,6,1655,804,1678,1477,1593,1674,317,9,1631,1335,554,788,549,563,1185,17,734,18,252,564,464,1662,577,260,846,1360,1305,1230,1061,736,490,1337,1336,1338,20]),
  (scl [28,-49],[308,1379,309,310,1687,8,373,531,1660,1688,6,452,1674,317,9,1655,1678,1477,1593,1631,1335,554,788,549,563,1185,17,734,18,82,1689,5,463,457,455,804,252,564,464,1662,326,249,826,637,997,498,1091,10]),
  (scl [-49],[310,1379,309,549,554,1655,1660,1674,1678,1477,1631,1593,1687,8,317,531,563,788,1335,1339,564,804,9,1185,17,734,18,261,252,1688,6,464,1662,577,1690,1218,1219,21,526]),
  (scl [-233,-224,-226,-20],[1379,563,1185,317,9,1335,1334,1333,788,787,81,82,17,18,734]),
  (scl [-224,-226,-20],[1691,317,9,789,563,372,1692,14,1567,384,80,13]),
  (scl [233,69,43,44,-14,-20],[1691,847,1354,1205,406,367,523,356,7,1369,1171,580,1220,487,317,9,789,563,1221,372,14,1567,384,837,13,253,258,12,16,474]),
  (scl [-237,-233,43,44,-14,-20],[1691,847,367,523,356,7,580,487,317,9,789,563,255,257,12,13,790]),
  (scl [-22,224,10,11],[308,337,455,5]),
  (scl [-23,224,10,11],[308,335,457,5]),
  (scl [-80,-233,-226,-20],[1691,1379,563,1185,317,9,1334,1333,789,788,1272,734,13,17,256]),
  (scl [8,9,224,10,11],[308,5]),
  (scl [14,13,225,15],[309,6]),
  (scl [227,20],[310,8]),
  (scl [232,48,47,46],[1691,13]),
  (scl [62,52,58,60,57,63,56,54,53,55,59,234],[1366,15]),
  (scl [76,236,73,74,77,75],[1379,17]),
  (scl [-34,-13],[1691,429]),
  (scl [-25,-9],[1691,461]),
  (scl [-59,-42,-20],[1366,559])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-55,-51,-13],[1379,774]),
  (scl [-159,-105,-34,-42,-8],[1323,784]),
  (scl [-75,-21],[1691,1410]),
  (scl [-48,44,-14,-20],[1335,787,372,384,515,1272,14,1695,18]),
  (scl [-233,-232,-226,-20],[317,9,1335,787,1698,257,18]),
  (scl [233,-14,-20],[1205,372,14,666,836,852,1694]),
  (scl [-14,-20],[789,563,523,356,367,7,1713,1712,1702,1094,1711,846]),
  (scl [-226,-48,-20],[787,1335,1272,18,372,384,14,515,1714,317,9,531,1693,132,255,262,1482,1700,752,1300,1470,726,872,564,773,848,12,1240,1243,890,785,849,758,748,749,22,750,751,753,1]),
  (scl [-120,-13,-176,-178,-127,-17,-48],[1240,750,751,753,1]),
  (scl [-13,-8,-45,-17,-48,-20],[785,615,629,1240,876,1242,1243,848,736,787,1335,1272,18,372,384,14,1302,1301,317,9,1305,752,1235,630,748,749,890,1233,1716,22,306,20,1241,1245,1306,1]),
  (scl [-8,-45,-17,-48,-20],[1250,761,1195,787,1335,1272,18,372,384,14,317,9,739,641,639,640,1309,785,495,1377,615,1373,629,777,1717,1476,817,192,1322,1321,1703,759]),
  (scl [-225,8,-17,-48,-20],[368,787,1335,1272,18,372,384,14,317,9,373,59,1566,1699,1131]),
  (scl [-22,-127,239,-48,-20],[1240,876,1302,1301,1305,941,864,866,865,20]),
  (scl [-127,-45,-17,-48,24,-20],[787,1335,1272,18,372,384,14,317,9,1718,531,1714,1719,1700,1470,104,99,415,745,752,1132,611,1302,1301,1305,1240,614,1403,876,615,1720,10,743,744,1308,1307,20]),
  (scl [-45,-17,-48,24,-20],[1714,531,1718,1719,1700,752,1721,773]),
  (scl [44,-48,24,-20],[1715,787,1335,1272,18,372,384,14,515,1714,317,9,531,523,847,391,7,363,366,1722,12,187,1700,752,598,773,630]),
  (scl [-48,24,-20],[317,9,1335,787,523,373,372,384,1272,14,18,1715,1723,791,1061,7,354,454,1462,1699,59]),
  (scl [-44,-16,24,-20],[1462,454,354,789,563,1724,1702,317,9,373,372,846,1061,383,1699,14,56]),
  (scl [-233,-225,-232,-20],[563,1185,317,9,1335,1334,1333,788,787,189,188,18,1704,734]),
  (scl [-16,24,-20],[789,563,1724,1702,317,9,373,372,319,354,454,1462,953,1725,847,1726,14,1567,666,1087,875,57,182,185,179,12,1696,1697,1699,443,536,546,651,872,873,439,494,886,885,1506,10,571,1252]),
  (scl [-225,-17,24,-20],[368,789,563,1724,1702,317,9,1305,373,372,1726,1557,14,1571,1087,794,57,182,190,179,610,823,1360,578,847,1707,560,638,802,1696,1697,997,1177,1699,459,1706,1133,1562,613,10,1313,1312,1314,1249,477,20]),
  (scl [233,-17,24,-20],[531,1714,1728,1700,1705,561,609,336,789,563,1724,1702,317,9,372,14,1567,1087,1043,794,424,608,599,802,1562,1470,100]),
  (scl [35,42,44,-8,231,230,-13,-17,-20],[1705,561,609,336,366,363,757,599,629,615,785,12,441,1562,1315,1316,1317,1318,1319,1320,816,3]),
  (scl [-237,-17,24,-20],[1729,531,1714,1728,1700,789,563,1724,1702,317,9,1305,103,300,303,305,1470,1061,736,802,1235,1730,773,1240,1243,1242,630,1234,755,756,1233,20,1241,1245,1306,1]),
  (scl [-17,24,-20],[789,563,1724,1702,1714,317,9,1335,787,531,1728,1700,1729,1731,18,1275,742,1559,846,773,102,299,302,1730,1470]),
  (scl [24,-20],[1714,317,9,789,563,531,1221,523,373,372,1724,1702,1727,1369,1732,7,1693,1712,14,1567,1087,1043,250,130,258,248,1700,336,438,596,609,1705,585,1470,424,608,447,657,599,1696,1697,802,629,853,11,1354,1355,500,10,431,449,1326,469,16]),
  (scl [-226,233,-232,-20],[372,14,1087,1567,1733,1119,887,463,323,1714,317,9,531,373,1693,250,130,1699,1700,822,352,489,1705,424,1226,11]),
  (scl [-37,-8,-42,-17,103,-237,-232,-20],[847,317,9,1339,1226,561,1476,1178,191,628,821,1709,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-8,-42,-17,36,103,-237,-232,-20],[560,847,578,1360,538,1733,1119,323,1714,317,9,1305,531,736,1735,1562,182,301,1700,587,1329,1235,1248,1249,1251,20]),
  (scl [233,16,-232,-20],[1733,1119,887,463,323,1714,317,9,531,523,373,372,14,1567,1239,1087,1734,7,794,538,578,847,560,1736,1699,100,57,1562,1700,1226]),
  (scl [-237,16,-232,-20],[531,1714,1737,1726,1700,1733,587,1403,1240,599,773,523,1712,7,1705,561,1119,887,463,323,317,9,373,103,300,1699,380,489,1562]),
  (scl [16,-232,-20],[1733,1714,317,9,1339,1335,787,531,523,1737,1712,1726,7,1700,587,1738,18,1059,1060,1559,1304,304,21]),
  (scl [-232,-20],[1733,887,463,317,9,373,372,1739,1462,576,1726,14,1567,1043,57,629,1699]),
  (scl [-16,-20],[787,1335,789,563,1740,1702,1272,18,372,384,14,1013,1733,1119,887,463,323,317,9,1339,373,1462,576,1191,391,195,196,59,183,1344,578,847,560,1699,1506,1376,629,884,767,746,878,21,1342,877,1340,1341,1343,23]),
  (scl [-20],[523,531,563,789,1714,1733,1740,1702,1715,1741,7,791,822,1719,1700,587,752,1403,773,1240]),
  (scl [227],[1742,1701]),
  (scl [-24,-8,-13,-17,230,236],[1705,561,609,336,1362,1274,587,822,352,489,418,11,1303,889,760,1704]),
  (scl [-35,44,-8,-13,-17,242,231,232],[378,366,363,538,544,669,12,1702,785,615,629,1243,1242,754,748,749,890,1716,22]),
  (scl [-237,-228,-233],[1743,278,156,218,281,88,271,275,283,282,1462,1477,7,363,366,378,1476,336,609,1705,1470,561,1235,1744,1061,1745,752,1702,333,542,1292,1294,1064,12,416,785,11,1363,599,1233,927,1243,711,20,1241,713,714,1293,715,717,22]),
  (scl [-47,81,-13,-17,237],[390,1291,18]),
  (scl [81,48,-13,-17,-228,-233],[1743,378,1746,1747,1702,277,1559,1461,18]),
  (scl [-17,35,225,-228,-233],[1743,378,1274,1362,1476,752,1748,404,1426,1710,1413,1180,1704,1702,277]),
  (scl [-46,40,231,44],[655,1480]),
  (scl [-13,235,232,231,35,224,44,225,237],[355,752,1750,1702,390,1253,1484,763,1426,18]),
  (scl [-47,13,235,231,44,225,71],[333,542,1258,1072,1482,1700,580,12,474,1327,1483]),
  (scl [-46,13,225],[581,1071,1700]),
  (scl [35,224,44,225,16,-228,-233],[1743,1369,1746,1463,1749,7,217,207,211,216,1751,1752,1753,1487,1702,1426,1272,1273,18]),
  (scl [13,-35,225,16,-228,-233],[1743,1108,1096,544,1746,1463,1476,1700,7,1102,211,1702]),
  (scl [-81,74,73,40,43,-35,44,-228,-233],[1743,1108,1383,544,1185,404,1426,1704,1492,274]),
  (scl [-35,44,-8,225,16,-228,-233],[1743,1746,1463,345,544,766,1096,1108,815,1482,1755,1212,902,889,1756,18,1272,925,1702,7,211]),
  (scl [-8,225,24,16,-228,-233],[1743,1746,1463,1061,1757,1749,1754,7,63]),
  (scl [35,44,225,16,-228,-233],[1743,1746,1463,1749,1754,7,63]),
  (scl [44,8,225,16,-228,-233],[1743,1746,1463,1759,1096,1755,1482,1212,1470,669,902,889,63,87,1756,7,1559,18]),
  (scl [-35,8,225,16,-228,-233],[1743,1760,1746,1463,766,667,1755,1426,1212,1470,18,63,925,7]),
  (scl [-47,13,235,69,64,225,71],[1258,1072,1483,1700]),
  (scl [225,24,16,-228,-233],[1743,1369,1746,1463,1758,1760,419,460,1761,1749,7,217,211,63,202,216,1470,1753,1762,1702,1272,1273,18,1486,1426])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-225,16,-228,-233],[1743,1746,1463,150,109,155,7,1559,1461,378,18,1426,1710,1487,1180]),
  (scl [-17,16,-228,-233],[1764,1763,1746,1476,1749,1212,766,1761,925,822,18,667,1426]),
  (scl [-21,-44,235,230,224,232,231,236,225],[1484,1486]),
  (scl [-46,-44,-8,230,225],[1071,1108,1753,1468,676]),
  (scl [-48,81,237],[1272,1273,18]),
  (scl [16,-228,-233],[1743,1746,1463,1369,1764,1763,463,887,1139,1765,7,217,207,211,63,202,216,1699,822,419,460,1766,1426,1767,1768,1702,390,1762,18,1253,763]),
  (scl [-47,-228,-233],[1769,1462,1746,390,1545,1194,1426,402,18]),
  (scl [-46,-8,230,231,-16],[319,1024,1077,1108,1750,1081,1573]),
  (scl [-228,-233],[1743,1746,1769,354,454,1079,1462,150,155,147,141,35,1699,1770,1771,1487,1702,1426,1768]),
  (scl [46,232,-16,-225,-233],[1743,454,354,319,1772,9,1526,1710,1180,314,1487,1702,1516,167,177,172,515,1013,1191,391,1368,1699,1492,1491,409,636,1015,920,1002,996,439,1538]),
  (scl [-46,-16,-225,-233],[1743,1772,9,1526,995,454,354,319,1510,314,1187,1024,1077,1108,998,1121,1123,1750,569,163,45,160,1699,1527,439,822,629,496,1177,1505,1506]),
  (scl [-16,-225,-233],[1743,1772,9,1526,1367,404,1710,319,574,1774,1383,1413,1773,174,170,1704,1265,1266,1398,12]),
  (scl [-225,-233],[1743,1772,9,1710,1180,1367,404,316,1526,1537,1775,7,363,366,378,1274,1362,1413,1704,174,172,1702,515,796,1085,12]),
  (scl [44,231,-48,-233],[515,1772,9,315,1776,1482,1492,752,1700,580,1094,1093,12]),
  (scl [-44,-48,-233],[1776,1772,9,315,667,1007,752,1700]),
  (scl [46,232,-233],[1743,1776,1462,1772,9,1710,1180,1359,1298,316,314,1487,1702,365,1778,1777,289,238,292,286,93,7,1527,368,1476,1177,1696,1697,609,752,1470,745,1553,341,349,606,822,629,21,1626,1297]),
  (scl [-231,-46,-233],[1743,1776,1753,676,609,336,1462,1772,9,316,378,7,1108,1077,1024,1367,1359,1298,72,229,239,1470,606,21,473,1236,11,599]),
  (scl [-46,-233],[1743,1776,1462,1369,1772,9,315,1482,1710,1263,316,378,1262,896,1753,1261,7,1354,596,1260,1780,1750,460,1485,70,232,1470,16,426,1349]),
  (scl [-226,-13,231,-233],[1743,1781,1779,1772,9,1413,1383,315,1776,1482,1367,404,1710,242,74,230,1493,1704,1470,1485,1265,1266,1200,12,815]),
  (scl [-13,231,-233],[1743,1781,1779,1772,9,1413,1383,1776,1462,1367,404,1710,1359,1298,316,314,336,438,609,1705,1782,7,1362,561,1704,290,293,294,288,97,1485,1553,1490,1696,1697,1470,961,606,822,1532,599,629,21,585,615,1297,10,345,344,343,1562]),
  (scl [-8,231,-233],[1743,1772,9,1781,1413,1710,1383,1367,404,1779,1776,1462,316,1783,1476,7,242,1704,1266,1265,243,230,315,1700,580,579,470,464,1482,1359,1298,606,1200,21,815,473,12,465,488,667,668,11]),
  (scl [-44,28,30,-9,23,22,229,230,34,-21],[1706,463,465,488,997,667,668,1000,1001,1519,10,326]),
  (scl [-37,29,26,28,30,25,24,23,22,229],[500,650,10]),
  (scl [231,-233],[1743,1781,1779,1772,9,1413,1383,1776,1462,1369,315,1482,1367,404,1710,1263,316,314,1783,1476,1700,7,452,464,470,1205,1220,579,580,1171,242,74,230,227,241,406,1704,1696,1697,1265,484,1266,1240,1354,1784,1699,463,835,1706,1172,871,1785,12,441,1365,516,16,1324,841,1325,1786,1519,1531,349,10]),
  (scl [-233],[1743,1772,9,316,1367,1710,404,1776,1462,1781,1383,1413,1779,1787,234,291,7,1704,1362]),
  (scl [-79],[1788,1464]),
  (scl [21,226,-35],[1788,1789,1743,544,1108,1098,14,384,1702,538,794,394,9,1426,18,279,152,1477,1462,7]),
  (scl [226,-35],[1788,538,1098,14,794,1790,316,667,1382,7,1183])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-225,-21,-35],[1743,1788,667,1367,1791,544,1108,1098,14,384,1702,499,666,888,1510,120,27,1465,1492,1699,874]),
  (scl [-21,-35],[1788,1743,1791,544,1108,1098,14,384,1702,424,666,1383,1185,1096,1367,667,1413,1382,404,1792,1482,1700,1492,484,235,1704]),
  (scl [-35],[1788,1743,1789,544,1098,1108,14,384,394,1702,1791,1793,9,1426,214,18]),
  (scl [-29,-50,103,102,240],[1427,1051,21]),
  (scl [25,29,23,22,-8,-13,40,42,43,36,231,229,44,26,230],[1794,822,1705,609,336,785,12,443,536,886,1626,346,491,11]),
  (scl [-232,44,21,-226,26,230],[1743,1789,1788,1794,1426,9,214,108,213,62,198,206,215,212,18,1462,394,734,1059,1060,1088,1559,1369,14,385,893,894,1068,1185,1354,1472,1482,1700,1750,336,438,1229,596,609,901,1705,1470,1383,1696,1697,1795,1796,651,431,449,340,849,469,12,599,1265,1345,11,1704,468,923,16]),
  (scl [-25,-46,44,-228,-226],[1743,1022,652,1750,1753,107]),
  (scl [-8,22,23,24,33,38,30,229,25,39,34,29,36,26,230],[1794,439,11,1252,1786]),
  (scl [22,23,31,9,24,33,38,30,229,224,25,-46,29,-50,36,26,230],[1077,1070,1024,1799,1699,1115,1146,1147,10,1531]),
  (scl [-11,-40,-46,-50,36,230],[1794,545,479,1077,1024,1146,1147,11]),
  (scl [-225,-46,29,-50,36,44,-228,-226,26,230],[1743,1798,1077,1070,1024,24,107,105,1750,456,479,545,550,874,1801,1696,1697,1699,1799]),
  (scl [38,24,-8,23,22,229,32,33,25,39,34,29,36,26,230],[1794,11,1799,491]),
  (scl [-80,240,232,44,-228,-226,26,230],[1788,1743,394,1272,1059,1060,1088,14,385,1068,1795,1702,1187,1024,1070,1077,1798,1802,1482,1753,1750,334,336,609,901,61,197,1696,1697,1699,496,822,1803,346,444,1626]),
  (scl [-46,225,231,44],[1071,1750,1482]),
  (scl [-40,225],[1788,1482,1646,1068,14]),
  (scl [-51,225,235,231,232,44],[1805,1462,1369,384,1702,1752,1253,1708]),
  (scl [-237,232,44,-228,-226],[1743,1788,209,221,113,1805,1807,14,385,386,1702]),
  (scl [-80,232,230,44,-228,-226,26],[1788,1743,1804,114,67,210,224,222,1462,1474]),
  (scl [44,21,-226,26,230],[1789,1426,9,1797,1808,18,1809]),
  (scl [-13,34,36,-44,230],[1794,488,465,336,609,1226,11]),
  (scl [-9,25,55,23,22,-37,58,59,29,229,234,-46,-50,-44,26],[1187,1062,1063,433,498,463,1223,1207,1786,1222,1436,480,1434,1437,1703]),
  (scl [-54,68,66,71,-37,235,70,67,-44],[460,419,929,553,16]),
  (scl [-56,68,66,71,235,-50,-44],[894,1354,460,419,408,1581]),
  (scl [25,55,32,33,29,229,235,234,224,-46,-50,36,-44,26,230],[1794,1070,488,1024,465,11,1146,1697,1696,1506,1369,1187,1062,1063,433,1374,1373,1262,894,1354,997,498,460,419,1812,1699,1800,827,1446,1445,1447,1813,1814,1703,1444,1140,16]),
  (scl [-25,11,224,-46],[1070,1706,375,1699]),
  (scl [-9,-55,25,23,22,-37,29,229,-46,-50,-44,26],[498,463,1207,1786,1435]),
  (scl [32,33,29,229,235,234,224,-46,-50,36,-44,26,230],[1794,1070,1024,997,498,488,465,11,1146,1696,1697,1816,1815,1817,1699,1800,1448]),
  (scl [-32,224,-46,-50],[1070,439,459,1147,1699])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-80,232,21,-226,26,230],[1788,1743,1810,9,394,1272,1059,1060,1088,14,385,1702,1024,1070,1811,1753,114,24,110,111,105,1795,1819,1818,1177,828,1138,1431,1699]),
  (scl [-46,225,-44,230],[1024,1753,676,1811]),
  (scl [-48],[1788,384,386,14]),
  (scl [-237,13,-228,46,225,-44,-226],[1743,1822,1462,1369,460,419,221,214,1762,1702]),
  (scl [34,21,36,-228,225,-44,-226,26,230],[1789,1788,1743,1794,1426,1462,1369,1821,488,465,460,419,1811,1823,18,394,1820,14,212,894,1068,1354,1700,470,1205,1220,579,1171,11,406,778,1065,16]),
  (scl [-34,225],[1705,464,1104,1700]),
  (scl [-21,225,-44,230],[1788,369,1494,14]),
  (scl [-36],[1788,1087,1099,14]),
  (scl [225,-44,-226,26,230],[1827,1825,1826,9,1824]),
  (scl [-44,-226,230,26],[1789,1743,1828,1526,9,1426,108,113,1820,18]),
  (scl [224,-46,8,-127,37,10,11,230],[1827,1794,1077,1024,1470,1699,817,1519]),
  (scl [-46,-225,10,-21,44,-226,230],[1788,1743,1794,1827,369,14,1382,1429,1359,1298,985,1510,21,1370,625,627,626,1246,1367,1465,1184,314,1024,1077,1830,30,26,22,1750,1181,479,545,11]),
  (scl [-225,10,-21,44,-226,230],[1788,1822,1743,369,14,666,1710,1180,1367,404,314,1510,1465,1831,1383,1702,1413,124,120,27,1704,1493,1699,1265,1266,874,12]),
  (scl [13,46,-232,225,-21,44,-226],[1788,1743,1413,1383,1806,369,14,1382,666,1367,404,1710,315,1700,1661,580,1009,484,12,1704,235]),
  (scl [-224,46,-232,40,-21,44,-226],[1788,1743,1413,1383,369,14,666,1367,404,1710,71,75,1493,1704,1265,1266,12]),
  (scl [46,-232,225,-21,44,-226],[1788,1743,1806,369,14,666,1367,404,1710,1383,1413,1833,1834,1470,1465,236,244,1493,1704,1265,1266,12]),
  (scl [-232,225,-21,44,-226],[1743,1788,1367,1835,1753,1805,236,71,1465,1470]),
  (scl [44,-226,230,26],[1788,1743,1822,1810,369,1263,1367,1710,14,1180,1101,1382,1429,1183,1369,1832,1836,1702,1262,896,1261,1753,1409,914,1805,1354,596,1259,16,73,240,1470,1465]),
  (scl [-226,26,230],[1829,1837]),
  (scl [-240,-17,-21],[1822,1788,1743,1710,1274,369,14,398,1367,404,1362,1704,1180,378,1702,1510,295,1476,1490]),
  (scl [-13,-17,-21],[1822,1788,1743,369,14,1382,1429,1359,1298,985,1839,21,1370,625,627,626,1246,1710,1274,398,1367,404,1362,1704,1180,378,1702,722,1490,22,296]),
  (scl [-21,44,26,230],[1822,1788,1743,1827,1794,1838,314,316,369,1367,1710,14,404,1180,1101,1382,1184,1429,1183,7,378,1274,1362,398,557,597,1702,1704,1839,1465,1840,1476,817,47,1519,1699]),
  (scl [-74,-8,-16,-80,231,44,230],[1788,1794,1827,439,394,14,894,893,1183,319,1439,12,416,1309,785,1175,1178,495,1506]),
  (scl [-225,-232,81,-228,44,226,230],[1743,1789,1788,151,152,34,146,1477,18,1571,394,734,7,14,319,354,454,1079,385,893,894,1750,1699,1185,1383,1842,1704,1265,1268,12]),
  (scl [-50,43,231,-17,236,225,44,230],[1788,1794,1827,1476,609,1229,336,1478,1185,1825,561,1362,1274,363,1806,894,411,12,1704,416,1271,11,599]),
  (scl [236,-232,44,26,230],[1789,1743,1788,1827,1794,1838,1841,9,1426,1843,1825,1462,1477,1475,7,18,368,1274,710,1362,561,1478,1476,273,265,86,1696,1697,1185,336,609,1470,1531,815,822,1844,14,1043,398,599,629,1704,1562,615,1247,348,1626]),
  (scl [-232,44,26,230],[1743,1789,1788,1827,1841,1426,9,1838,1843,1462,1806,1845,280,272,279,85,264,1463,18,7,394,1059,1060,368,710,1275,1299,1476,14,1795,1696,1697,1470,1796,615]),
  (scl [-17,232],[1788,1822,378,1478,1702])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-18,232],[1822,501,772,1702]),
  (scl [-46,44,26,230],[1743,1794,1827,1846,1847,1838,1848,7,995,1462,1079,454,354,319,1841,9,1187,1024,1077,1750,998,1121,33,133,1696,1697,1699,439,496,822,629,1505,1506,321,571,10,1252]),
  (scl [25,44,26,230],[1788,1822,1789,1743,1794,1827,1846,1847,1838,1848,7,995,1079,354,454,1841,9,1462,1426,1849,1702,1194,402,18,37,1699,629,822,439,1697,1696,137,149,385,14,542,333,1182,319,785,12,1193,443,536,546,886,1107,1506,321,571,10,648]),
  (scl [44,26,230],[1822,1788,1789,1743,1794,1827,1838,1841,9,1426,1846,1847,1848,7,354,454,1079,1462,1849,1702,385,1194,14,402,18,37,1699,439,1850,342,495,340,1048,1506]),
  (scl [-47,-44,226],[1788,1180,385,501,1478,1710,14,7,1043,1376,1429]),
  (scl [8,-16,26,230],[1788,1743,1789,1822,1794,1827,1851,1376,1429,1462,1526,1043,14,1044,1426,9,1184,1411,1403,1079,454,354,1838,1852,997,498,488,465,614,1699,576,38,37,34,31,18,1702,1024,998,1121,1506,551,1056,10,1428,992,938,1053,1054,1055,1052,23]),
  (scl [-16,26,230],[1788,1794,1827,1822,1743,1789,1838,1851,1852,488,1462,1376,1526,1429,9,1426,1043,14,1853,1573,1061,1024,576,1702,153,152,18,1059,1060,1795]),
  (scl [-127,16,-44,226],[1788,364,7,400,401,14]),
  (scl [-225,-17,-228],[1788,1743,1847,1571,152]),
  (scl [-50,26,230],[1827,1854,1851,1838,369,400,1068,9,7,367,1856,1825,1700,1811]),
  (scl [-17,26,230],[1788,1827,1838,1851,1854,1855,1429,1857,14,1382,9,367,371,1856,1825,1700,1811]),
  (scl [26,230],[1743,1789,1788,1838,1851,1854,1855,1429,1857,14,394,1382,9,1426,18,1858,7,1477,1848,279]),
  (scl [-18,-228],[1743,1463,1477,1848,279]),
  (scl [-232,-226,81,13,-228,-26],[1743,1789,1788,108,214,18,394,14,1068,1173,1700]),
  (scl [-226,81,8,13,47,-228,-26],[1822,1743,1148,1861,1702,1070,1753,1136,24,1699]),
  (scl [-44,-228,17,230],[1794,1827,1860,1859,1047,514,417,465,488,1137,1001,1811,1061,1426,1862,7,1124,1506]),
  (scl [81,226,-16,44,-228,230],[1822,1789,1743,1859,1123,1462,454,354,1148,1843,1702,1194,402,1364,18,1699,37]),
  (scl [-81,128],[1788,1350,1426,14,1382]),
  (scl [-16,44,-228,230],[1743,1789,1859,318,1462,1183,995,1123,1383,1865,1864,1861,112,113,1466,18]),
  (scl [232,81,-226,44,-228,-26],[1789,1788,1822,1743,823,1808,18,394,14,385,893,1068,909,1173,1702,1862,1700,655,656,1135,107,12]),
  (scl [-13,-26],[1788,447,909,14]),
  (scl [81,-226,44,-228,-26],[1868,1867,1861]),
  (scl [-228,17,230],[1788,1743,1822,1859,1868,1860,1863,1866,7,1869,1350,1426,14,315,1710,458,1180,1700,1832,108,1070,1702]),
  (scl [17,230],[1788,1822,1743,1859,1868,823,1870,9,315,316,369,1367,1710,978,1001,1012,14,1865,1180,666,458,1183,1700,7,1832,1025,1070,12,1702,120]),
  (scl [230],[1788,1859,823,1871,794,765,14]),
  (scl [-21,-51,-26],[1743,1872,1822,823,794,494,458,1868,1148,315,316,1710,1001,1382,1700,1180,1183,7,117,25,1702,1070,1136,1699]),
  (scl [-51,-26],[1789,1872,1743,823,394,794,1873,9,1426,1860,18,204,144,7,1462]),
  (scl [-26],[1788,1743,1872,1822,1868,1874,14,369,385,400,1068,765,1173,9,1700,140,106,1702,7,1123])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-16,-50],[1743,1872,1822,1789,369,9,1350,385,319,354,454,1079,1462,140,139,32,144,145,1702,1699,18,1750,1059,1060,1061,1795,576]),
  (scl [-225,-50],[1743,1872,1876,369,9,400,1856,106,7]),
  (scl [226,-50],[1872,1743,1789,1788,1877,1876,369,9,1350,400,7,1847,269,268,18,1475]),
  (scl [-50],[1743,1872,1822,369,385,894,9,1354,1876,1369,1877,1878,201,60,200,203,1702,1262,1753,1805,596,1260,1470,460,1061,426,1446,1445,1349,16]),
  (scl [51],[1879,1788,14]),
  (scl [-80],[1880,394]),
  (scl [-10],[1880,1875,1101]),
  (scl [-226,225,-228],[1743,1872,1789,1881,1788,1880,1882,201,60,204,200,205,203,18,1465,1807,1426,1004,314,1699]),
  (scl [225,16,-228],[1872,1743,1789,1881,1788,1860,1883,7,1847,1476,83,270,269,1470,18,1465]),
  (scl [16,-228],[1743,1872,1860,1884,1856,106,7]),
  (scl [-228],[1743,1872,1882,1789,1881,1788,1885,354,1079,1462,32,144,145,1699,18,1465]),
  (scl [21],[1886,9]),
  (scl [-11],[1887,314]),
  (scl [-18],[1887,316]),
  (scl [-68],[1887,1263]),
  (scl [81],[1887,1367]),
  (scl [-75],[1887,1710]),
  (scl [128],[1887,1880,1382]),
  (scl [-76],[1891,404]),
  (scl [-47],[1892,1180]),
  (scl [127],[1893,1429]),
  (scl [-17,-225],[1880,1872,1743,1892,1894,1274,1362,1847,398,164,1704]),
  (scl [-225],[1887,1891,1788,1893,1889,1872,1743,1822,1895,1888,1882,1510,1526,1465,1183,1897,7,117,25,116,1702,1699,1750,874]),
  (scl [-16],[1898,1462]),
  (scl [-71],[1899,1369]),
  (scl [-46,-226],[1896,1893,1880,1887,1890,1900,1898,1743,1888,1882,1891,1788,1262,896,1261,1753,914,1354,334,596,1260,582,1259,16,1805,73,240,1699,1465]),
  (scl [-232,-226],[1882,1888,1880,1887,1788,1891,1898,1743,1872,69,231,1836,1465,1004,1699]),
  (scl [-226],[1822,1895,1901,1702,1902])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [17],[1903,1889,1899,7]),
  (scl [13],[1904,1898,1476]),
  ([],[1905,1904,1887,1840])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24,traceTableC25,traceTableC26].flatten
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
theorem okconflictTableC50 : conflictTableC50.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC51 : conflictTableC51.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC52 : conflictTableC52.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC53 : conflictTableC53.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC50 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC51 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC52 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC53 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL10000
namespace FLTrial.K9RefinedL10000
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,4,6,7,8,9,10,11] [⟨127,-2⟩,⟨128,-2⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,4,6,7,8,9,10,12] [⟨127,-2⟩,⟨128,-2⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨201,-2⟩],
  .ray [0,2,5,7,8,9,10,11,12] [⟨180,-1⟩,⟨205,-1⟩,⟨129,-2⟩,⟨203,-1⟩,⟨204,-2⟩,⟨202,-1⟩,⟨201,-2⟩],
  .ray [0,3,4,7,8,9,10,11,12] [⟨161,-1⟩,⟨209,-1⟩,⟨210,-1⟩,⟨144,-3⟩,⟨208,-1⟩,⟨207,-1⟩,⟨206,-3⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [1,2,3,4,5],
  .capacity [1,2,3,4,7],
  .capacity [1,2,3,4,8],
  .capacity [1,2,3,4,9],
  .capacity [1,2,3,4,10],
  .capacity [1,2,3,4,17],
  .capacity [1,2,3,4,19],
  .capacity [1,2,4,5,6],
  .capacity [1,2,4,5,7]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [1,2,4,5,8],
  .capacity [1,2,4,5,9],
  .capacity [1,2,4,5,10],
  .capacity [1,2,4,5,13],
  .capacity [1,2,4,5,14],
  .capacity [1,2,4,5,20],
  .capacity [1,2,4,6,10],
  .capacity [1,2,4,6,17],
  .capacity [1,2,4,6,19],
  .capacity [1,2,4,7,10],
  .capacity [1,2,4,7,17],
  .capacity [1,2,4,7,19],
  .capacity [1,2,4,8,10],
  .capacity [1,2,4,9,10],
  .capacity [1,2,4,9,13],
  .capacity [1,2,4,9,17]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [1,2,4,9,19],
  .capacity [1,2,4,10,11],
  .capacity [1,2,4,10,13],
  .capacity [1,2,4,10,16],
  .capacity [1,2,4,10,17],
  .capacity [1,2,4,10,19],
  .capacity [1,2,4,17,19],
  .capacity [1,2,5,9,10],
  .capacity [1,2,5,9,14],
  .capacity [1,2,5,10,13],
  .capacity [1,2,5,10,14],
  .capacity [1,3,4,5,7],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,10],
  .capacity [1,3,4,5,12]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [1,3,4,5,13],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,17],
  .capacity [1,3,4,6,10],
  .capacity [1,3,4,7,9],
  .capacity [1,3,4,7,10],
  .capacity [1,3,4,8,9],
  .capacity [1,3,4,8,10],
  .capacity [1,3,4,8,12],
  .capacity [1,3,4,9,10],
  .capacity [1,3,4,9,13],
  .capacity [1,3,4,10,12],
  .capacity [1,3,4,10,13],
  .capacity [1,3,4,10,15],
  .capacity [1,3,4,10,19],
  .capacity [1,3,5,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [1,3,5,10,13],
  .capacity [1,3,5,10,14],
  .capacity [1,4,5,7,9],
  .capacity [1,4,5,8,13],
  .capacity [1,4,5,9,13],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,10,13],
  .capacity [1,4,5,10,14],
  .capacity [1,4,5,13,14],
  .capacity [1,4,6,8,10],
  .capacity [1,4,6,9,13],
  .capacity [1,4,8,9,10],
  .capacity [1,4,8,10,13],
  .capacity [1,4,8,10,15],
  .capacity [1,4,8,10,16],
  .capacity [1,4,8,10,17]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,4,9,10,13],
  .capacity [1,4,9,13,17],
  .capacity [1,5,6,10,14],
  .capacity [1,5,7,9,14],
  .capacity [1,5,8,10,14],
  .capacity [1,5,9,10,13],
  .capacity [1,5,9,10,14],
  .capacity [1,5,10,14,16],
  .capacity [2,3,4,5,6],
  .capacity [2,3,4,5,7],
  .capacity [2,3,4,5,8],
  .capacity [2,3,4,5,9],
  .capacity [2,3,4,5,10],
  .capacity [2,3,4,5,11],
  .capacity [2,3,4,5,12],
  .capacity [2,3,4,5,13]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [2,3,4,5,14],
  .capacity [2,3,4,5,17],
  .capacity [2,3,4,6,10],
  .capacity [2,3,4,7,8],
  .capacity [2,3,4,7,9],
  .capacity [2,3,4,7,10],
  .capacity [2,3,4,7,17],
  .capacity [2,3,4,8,9],
  .capacity [2,3,4,8,10],
  .capacity [2,3,4,8,17],
  .capacity [2,3,4,9,10],
  .capacity [2,3,4,9,13],
  .capacity [2,3,4,9,17],
  .capacity [2,3,4,10,11],
  .capacity [2,3,4,10,12],
  .capacity [2,3,4,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [2,3,4,10,17],
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,10,13],
  .capacity [2,3,5,10,14],
  .capacity [2,4,5,6,8],
  .capacity [2,4,5,6,9],
  .capacity [2,4,5,6,10],
  .capacity [2,4,5,6,13],
  .capacity [2,4,5,6,14],
  .capacity [2,4,5,6,17],
  .capacity [2,4,5,7,8],
  .capacity [2,4,5,7,9],
  .capacity [2,4,5,7,10],
  .capacity [2,4,5,7,11],
  .capacity [2,4,5,7,13],
  .capacity [2,4,5,7,14]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [2,4,5,7,17],
  .capacity [2,4,5,8,9],
  .capacity [2,4,5,8,10],
  .capacity [2,4,5,8,13],
  .capacity [2,4,5,8,14],
  .capacity [2,4,5,9,10],
  .capacity [2,4,5,9,13],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,9,17],
  .capacity [2,4,5,10,11],
  .capacity [2,4,5,10,13],
  .capacity [2,4,5,10,14],
  .capacity [2,4,5,11,14],
  .capacity [2,4,5,13,14],
  .capacity [2,4,6,7,10],
  .capacity [2,4,6,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [2,4,6,10,11],
  .capacity [2,4,6,10,17],
  .capacity [2,4,7,8,10],
  .capacity [2,4,7,9,13],
  .capacity [2,4,7,9,17],
  .capacity [2,4,7,10,11],
  .capacity [2,4,7,10,13],
  .capacity [2,4,7,10,17],
  .capacity [2,4,7,11,17],
  .capacity [2,4,8,9,10],
  .capacity [2,4,8,10,11],
  .capacity [2,4,8,10,13],
  .capacity [2,4,8,10,17],
  .capacity [2,4,9,10,13],
  .capacity [2,4,9,10,17],
  .capacity [2,4,9,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,4,10,11,13],
  .capacity [2,4,10,13,17],
  .capacity [2,5,6,9,14],
  .capacity [2,5,6,10,13],
  .capacity [2,5,6,10,14],
  .capacity [2,5,7,9,14],
  .capacity [2,5,7,10,14],
  .capacity [2,5,8,9,10],
  .capacity [2,5,8,9,14],
  .capacity [2,5,8,10,13],
  .capacity [2,5,8,10,14],
  .capacity [2,5,9,10,13],
  .capacity [2,5,9,10,14],
  .capacity [2,5,9,14,16],
  .capacity [2,5,9,14,17],
  .capacity [2,5,10,11,14]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,5,10,13,14],
  .capacity [2,5,10,13,17],
  .capacity [2,5,10,14,17],
  .capacity [2,5,10,14,20],
  .capacity [3,4,5,6,8],
  .capacity [3,4,5,6,9],
  .capacity [3,4,5,6,14],
  .capacity [3,4,5,7,8],
  .capacity [3,4,5,7,9],
  .capacity [3,4,5,7,10],
  .capacity [3,4,5,7,12],
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,7,17],
  .capacity [3,4,5,8,9],
  .capacity [3,4,5,8,10],
  .capacity [3,4,5,8,13]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,17],
  .capacity [3,4,5,9,10],
  .capacity [3,4,5,9,12],
  .capacity [3,4,5,9,13],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,17],
  .capacity [3,4,5,10,12],
  .capacity [3,4,5,10,13],
  .capacity [3,4,5,10,14],
  .capacity [3,4,5,11,14],
  .capacity [3,4,5,12,13],
  .capacity [3,4,5,12,14],
  .capacity [3,4,5,12,17],
  .capacity [3,4,5,13,14],
  .capacity [3,4,5,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [3,4,5,13,19],
  .capacity [3,4,6,8,10],
  .capacity [3,4,6,9,10],
  .capacity [3,4,6,10,12],
  .capacity [3,4,7,8,10],
  .capacity [3,4,7,9,10],
  .capacity [3,4,7,9,17],
  .capacity [3,4,7,10,12],
  .capacity [3,4,7,10,13],
  .capacity [3,4,8,9,10],
  .capacity [3,4,8,9,13],
  .capacity [3,4,8,9,17],
  .capacity [3,4,8,10,12],
  .capacity [3,4,8,10,13],
  .capacity [3,4,8,10,17],
  .capacity [3,4,8,12,17]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [3,4,9,10,12],
  .capacity [3,4,9,10,13],
  .capacity [3,4,9,10,17],
  .capacity [3,4,9,13,17],
  .capacity [3,4,10,12,13],
  .capacity [3,4,10,12,17],
  .capacity [3,4,10,13,17],
  .capacity [3,5,6,9,14],
  .capacity [3,5,6,10,14],
  .capacity [3,5,7,9,14],
  .capacity [3,5,7,10,13],
  .capacity [3,5,7,10,14],
  .capacity [3,5,8,9,14],
  .capacity [3,5,8,10,13],
  .capacity [3,5,8,10,14],
  .capacity [3,5,9,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource15 : source15.all checkSource = true := by decide +kernel
noncomputable def source16 : List Source := [
  .capacity [3,5,9,10,14],
  .capacity [3,5,9,12,14],
  .capacity [3,5,10,13,14],
  .capacity [3,5,10,14,16],
  .capacity [3,5,10,14,17],
  .capacity [3,5,10,14,19],
  .capacity [4,5,6,8,13],
  .capacity [4,5,6,9,13],
  .capacity [4,5,6,9,14],
  .capacity [4,5,6,10,14],
  .capacity [4,5,6,13,14],
  .capacity [4,5,7,9,13],
  .capacity [4,5,7,9,14],
  .capacity [4,5,7,9,17],
  .capacity [4,5,7,10,14],
  .capacity [4,5,8,9,13]
]
set_option maxHeartbeats 0 in
theorem oksource16 : source16.all checkSource = true := by decide +kernel
noncomputable def source17 : List Source := [
  .capacity [4,5,8,9,14],
  .capacity [4,5,8,10,13],
  .capacity [4,5,8,10,14],
  .capacity [4,5,8,13,14],
  .capacity [4,5,9,10,13],
  .capacity [4,5,9,10,14],
  .capacity [4,5,9,13,14],
  .capacity [4,5,9,13,17],
  .capacity [4,5,10,13,14],
  .capacity [4,5,10,14,16],
  .capacity [4,5,10,14,19],
  .capacity [4,5,13,14,17],
  .capacity [4,5,13,14,19],
  .capacity [4,6,8,10,13],
  .capacity [4,6,8,10,17],
  .capacity [4,6,9,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource17 : source17.all checkSource = true := by decide +kernel
noncomputable def source18 : List Source := [
  .capacity [4,7,8,10,13],
  .capacity [4,7,9,10,13],
  .capacity [4,8,9,10,13],
  .capacity [4,8,10,13,17],
  .capacity [4,9,10,13,16],
  .capacity [4,9,10,13,17],
  .capacity [4,9,13,16,17],
  .capacity [4,9,13,16,19],
  .capacity [5,6,8,10,14],
  .capacity [5,7,8,10,14],
  .capacity [5,7,9,10,13],
  .capacity [5,7,9,10,14],
  .capacity [5,7,9,14,16],
  .capacity [5,8,9,10,13],
  .capacity [5,8,9,10,14],
  .capacity [5,9,10,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource18 : source18.all checkSource = true := by decide +kernel
noncomputable def source19 : List Source := [
  .capacity [5,9,10,14,16],
  .capacity [5,10,14,16,19]
]
set_option maxHeartbeats 0 in
theorem oksource19 : source19.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14,source15,source16,source17,source18,source19].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact of_decide_eq_true (List.all_eq_true.mp oksource18 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource19 s hm)
noncomputable def units : List Lit := scl [1,-7,-12,-19,-141]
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

end FLTrial.K9RefinedL10000

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL10000_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10000_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10000_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10000_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10000_141 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 141 = true ↔ 3 * a 1 = 2 * a 2 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10000.rows 222 a h0
    (flagAssign a 9 222) [(1,3),(2,-2)] (by decide) ⟨141,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL10000 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (3 * a 1 = 2 * a 2))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hb
  apply FLTrial.K9RefinedL10000.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,true), (7,false), (12,false), (19,false), (141,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact (br_K9RefinedL10000_1 a h0).2 c0
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL10000_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL10000_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL10000_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL10000_141 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1_H4_R1.H1 := FLTrial.Step.S9_K9RefinedL10000
