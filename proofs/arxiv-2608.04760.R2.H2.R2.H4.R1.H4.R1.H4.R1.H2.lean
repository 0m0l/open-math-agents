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
namespace FLTrial.K9RefinedL00011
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
  scl [-141,-142,-143,-144,-145,-156,-155],
  scl [-141,-142,-143,-144,-145,-156,-175],
  scl [-141,-142,-143,-144,-157,-176,-175],
  scl [-141,-142,-143,-144,-145,-156,-201],
  scl [-141,-142,-143,-144,-157,-176,-201],
  scl [-161,-162,-163,-164,-165,-207,-206],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
  scl [228,21],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93]
]
noncomputable def baseTableC1 : List Clause := [
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-223,-224,-225,-226,-228],
  scl [-223,-224,-225,-226,-230],
  scl [-223,-224,-225,-226,-231],
  scl [-223,-224,-225,-226,-232],
  scl [-223,-224,-225,-226,-233],
  scl [-223,-224,-225,-226,-242],
  scl [-223,-224,-225,-226,-243],
  scl [-223,-224,-225,-228,-231],
  scl [-223,-224,-225,-228,-232],
  scl [-223,-224,-225,-228,-233],
  scl [-223,-224,-225,-228,-236],
  scl [-223,-224,-225,-228,-237],
  scl [-223,-224,-225,-228,-243],
  scl [-223,-224,-225,-231,-232],
  scl [-223,-224,-225,-232,-233],
  scl [-223,-224,-225,-233,-237]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-224,-226,-228,-230],
  scl [-223,-224,-226,-228,-231],
  scl [-223,-224,-226,-228,-232],
  scl [-223,-224,-226,-228,-233],
  scl [-223,-224,-226,-230,-232],
  scl [-223,-224,-226,-230,-233],
  scl [-223,-224,-226,-231,-232],
  scl [-223,-224,-226,-231,-233],
  scl [-223,-224,-226,-231,-234],
  scl [-223,-224,-226,-231,-235],
  scl [-223,-224,-226,-231,-236],
  scl [-223,-224,-226,-231,-237],
  scl [-223,-224,-226,-232,-233],
  scl [-223,-224,-226,-233,-235],
  scl [-223,-224,-226,-233,-237],
  scl [-223,-224,-226,-233,-243],
  scl [-223,-225,-226,-228,-230],
  scl [-223,-225,-226,-228,-231],
  scl [-223,-225,-226,-228,-232],
  scl [-223,-225,-226,-228,-233]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-225,-226,-228,-234],
  scl [-223,-225,-226,-228,-235],
  scl [-223,-225,-226,-228,-236],
  scl [-223,-225,-226,-228,-237],
  scl [-223,-225,-226,-228,-243],
  scl [-223,-225,-226,-230,-233],
  scl [-223,-225,-226,-231,-233],
  scl [-223,-225,-226,-232,-233],
  scl [-223,-225,-226,-233,-243],
  scl [-223,-225,-228,-230,-231],
  scl [-223,-225,-228,-230,-232],
  scl [-223,-225,-228,-230,-233],
  scl [-223,-225,-228,-230,-236],
  scl [-223,-225,-228,-230,-237],
  scl [-223,-225,-228,-231,-232],
  scl [-223,-225,-228,-231,-233],
  scl [-223,-225,-228,-231,-234],
  scl [-223,-225,-228,-231,-235],
  scl [-223,-225,-228,-231,-236],
  scl [-223,-225,-228,-231,-237]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-225,-228,-231,-243],
  scl [-223,-225,-228,-232,-233],
  scl [-223,-225,-228,-232,-243],
  scl [-223,-225,-228,-233,-243],
  scl [-223,-225,-228,-237,-243],
  scl [-223,-225,-230,-232,-233],
  scl [-223,-225,-231,-232,-233],
  scl [-223,-226,-228,-230,-232],
  scl [-223,-226,-228,-230,-233],
  scl [-223,-226,-228,-230,-234],
  scl [-223,-226,-228,-230,-235],
  scl [-223,-226,-228,-230,-236],
  scl [-223,-226,-228,-230,-237],
  scl [-223,-226,-228,-232,-233],
  scl [-223,-226,-228,-232,-234],
  scl [-223,-226,-228,-232,-235],
  scl [-223,-226,-228,-232,-236],
  scl [-223,-226,-228,-232,-237],
  scl [-223,-226,-228,-232,-239],
  scl [-223,-226,-228,-232,-243]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-226,-228,-233,-234],
  scl [-223,-226,-228,-233,-235],
  scl [-223,-226,-228,-233,-236],
  scl [-223,-226,-228,-233,-237],
  scl [-223,-226,-228,-233,-243],
  scl [-223,-226,-228,-234,-235],
  scl [-223,-226,-228,-234,-236],
  scl [-223,-226,-228,-234,-237],
  scl [-223,-226,-228,-235,-237],
  scl [-223,-226,-228,-236,-237],
  scl [-223,-226,-228,-237,-239],
  scl [-223,-226,-230,-232,-233],
  scl [-223,-226,-231,-237,-243],
  scl [-223,-226,-232,-233,-234],
  scl [-223,-226,-232,-233,-235],
  scl [-223,-226,-232,-233,-236],
  scl [-223,-226,-232,-233,-237],
  scl [-223,-226,-234,-237,-243],
  scl [-223,-226,-236,-237,-243],
  scl [-223,-232,-233,-237,-243]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-225,-226,-228,-230],
  scl [-224,-225,-226,-228,-231],
  scl [-224,-225,-226,-228,-232],
  scl [-224,-225,-226,-228,-233],
  scl [-224,-225,-226,-228,-234],
  scl [-224,-225,-226,-228,-235],
  scl [-224,-225,-226,-228,-236],
  scl [-224,-225,-226,-228,-237],
  scl [-224,-225,-226,-228,-242],
  scl [-224,-225,-226,-228,-243],
  scl [-224,-225,-226,-231,-232],
  scl [-224,-225,-226,-231,-233],
  scl [-224,-225,-226,-232,-233],
  scl [-224,-225,-226,-232,-236],
  scl [-224,-225,-226,-232,-237],
  scl [-224,-225,-226,-233,-243],
  scl [-224,-225,-228,-230,-231],
  scl [-224,-225,-228,-230,-232],
  scl [-224,-225,-228,-230,-233],
  scl [-224,-225,-228,-230,-236]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-224,-225,-228,-230,-237],
  scl [-224,-225,-228,-231,-232],
  scl [-224,-225,-228,-231,-233],
  scl [-224,-225,-228,-231,-234],
  scl [-224,-225,-228,-231,-236],
  scl [-224,-225,-228,-231,-237],
  scl [-224,-225,-228,-231,-243],
  scl [-224,-225,-228,-232,-233],
  scl [-224,-225,-228,-232,-243],
  scl [-224,-225,-228,-233,-236],
  scl [-224,-225,-228,-233,-237],
  scl [-224,-225,-228,-233,-243],
  scl [-224,-225,-228,-237,-243],
  scl [-224,-225,-230,-232,-233],
  scl [-224,-225,-231,-232,-233],
  scl [-224,-226,-228,-230,-231],
  scl [-224,-226,-228,-230,-232],
  scl [-224,-226,-228,-230,-233],
  scl [-224,-226,-228,-230,-236],
  scl [-224,-226,-228,-231,-232]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-224,-226,-228,-231,-233],
  scl [-224,-226,-228,-231,-236],
  scl [-224,-226,-228,-231,-237],
  scl [-224,-226,-228,-231,-243],
  scl [-224,-226,-228,-232,-233],
  scl [-224,-226,-228,-232,-237],
  scl [-224,-226,-228,-232,-243],
  scl [-224,-226,-228,-237,-243],
  scl [-224,-226,-230,-232,-233],
  scl [-224,-226,-230,-233,-243],
  scl [-224,-226,-231,-232,-233],
  scl [-224,-226,-231,-233,-243],
  scl [-224,-226,-232,-233,-235],
  scl [-224,-226,-232,-233,-243],
  scl [-225,-226,-228,-230,-231],
  scl [-225,-226,-228,-230,-232],
  scl [-225,-226,-228,-230,-233],
  scl [-225,-226,-228,-230,-234],
  scl [-225,-226,-228,-230,-235],
  scl [-225,-226,-228,-230,-236]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-225,-226,-228,-230,-237],
  scl [-225,-226,-228,-230,-243],
  scl [-225,-226,-228,-231,-232],
  scl [-225,-226,-228,-231,-233],
  scl [-225,-226,-228,-231,-234],
  scl [-225,-226,-228,-231,-235],
  scl [-225,-226,-228,-231,-236],
  scl [-225,-226,-228,-231,-237],
  scl [-225,-226,-228,-231,-238],
  scl [-225,-226,-228,-231,-243],
  scl [-225,-226,-228,-232,-233],
  scl [-225,-226,-228,-232,-236],
  scl [-225,-226,-228,-232,-237],
  scl [-225,-226,-228,-232,-243],
  scl [-225,-226,-228,-233,-235],
  scl [-225,-226,-228,-233,-236],
  scl [-225,-226,-228,-233,-237],
  scl [-225,-226,-228,-233,-243],
  scl [-225,-226,-228,-235,-237],
  scl [-225,-226,-228,-235,-243]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-225,-226,-228,-237,-243],
  scl [-225,-226,-230,-232,-233],
  scl [-225,-226,-231,-232,-233],
  scl [-225,-226,-232,-233,-235],
  scl [-225,-226,-232,-233,-237],
  scl [-225,-226,-232,-233,-243],
  scl [-225,-228,-230,-231,-232],
  scl [-225,-228,-230,-231,-233],
  scl [-225,-228,-230,-231,-237],
  scl [-225,-228,-230,-232,-233],
  scl [-225,-228,-230,-232,-237],
  scl [-225,-228,-231,-232,-233],
  scl [-225,-228,-231,-232,-237],
  scl [-225,-228,-231,-232,-243],
  scl [-225,-228,-231,-233,-243],
  scl [-225,-228,-231,-237,-243],
  scl [-225,-228,-232,-233,-243],
  scl [-225,-230,-231,-232,-233],
  scl [-225,-231,-232,-233,-237],
  scl [-226,-228,-230,-232,-233]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-226,-228,-230,-232,-237],
  scl [-226,-228,-230,-233,-237],
  scl [-226,-228,-230,-235,-237],
  scl [-226,-228,-230,-237,-242],
  scl [-226,-228,-230,-237,-243],
  scl [-226,-228,-232,-233,-237],
  scl [-226,-228,-232,-233,-240],
  scl [-226,-228,-232,-233,-243],
  scl [-226,-230,-232,-233,-235],
  scl [-226,-230,-232,-233,-243],
  scl [-226,-232,-233,-235,-243],
  scl [-1],
  scl [-7],
  scl [-12],
  scl [19],
  scl [28]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [19,17], ⟨0, 0, [(17,-1),(19,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [19,14], ⟨0, 0, [(14,-1),(19,1)]⟩),
  (scl [50,48,19], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [34,24,19,8], ⟨0, 0, [(8,-1),(19,1),(24,1),(34,-1)]⟩),
  (scl [49,28,19,8], ⟨0, 0, [(8,-1),(19,1),(28,-1),(49,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [38,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(38,1)]⟩),
  (scl [38,25,19], ⟨0, 0, [(19,1),(25,-1),(38,-1)]⟩),
  (scl [39,28,19,16,8], ⟨0, 0, [(8,-2),(16,1),(19,1),(28,-1),(39,1)]⟩),
  (scl [35,28,21,19,16,8], ⟨0, 0, [(8,-2),(16,1),(19,1),(21,1),(28,-1),(35,-1)]⟩),
  (scl [45,33,28,19,16,8], ⟨0, 0, [(8,-2),(16,1),(19,1),(28,-1),(45,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [34,28,19,16,8], ⟨0, 0, [(8,-1),(16,1),(19,1),(28,-1),(34,-1)]⟩),
  (scl [38,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(38,1)]⟩),
  (scl [16,9], ⟨0, 0, [(9,-1),(16,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [19,15], ⟨0, 0, [(15,-1),(19,1)]⟩),
  (scl [19,18], ⟨0, 0, [(18,-1),(19,1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [81,-1,48,45,16], ⟨1, 1, [(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [81,139,140,48,16,-45], ⟨45, 1, [(16,-1),(48,1),(81,-1),(139,1),(140,-1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [75,42,16], ⟨0, 0, [(16,1),(42,-1),(75,-1)]⟩),
  (scl [80,42,19,16], ⟨0, 0, [(16,1),(42,-1),(80,-1)]⟩),
  (scl [78,-71,19,16], ⟨71, 1, [(16,-1),(19,1),(78,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [72,75,51,16], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [74,56,13], ⟨0, 0, [(13,-1),(56,1),(74,1)]⟩),
  (scl [60,77,13], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [57,66,44,13], ⟨0, 0, [(13,-1),(57,1),(66,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [63,67,50,13], ⟨0, 0, [(13,-1),(50,1),(63,-1),(67,1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [54,34], ⟨0, 0, [(34,-1),(54,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [72,51,55,8], ⟨0, 0, [(8,-1),(51,1),(55,1),(72,1)]⟩),
  (scl [63,51,67], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩),
  (scl [77,63,13], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [63,78,13], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [13,8,-92], ⟨92, 1, [(8,1),(13,-1)]⟩),
  (scl [61,28,8,-144], ⟨144, 1, [(8,2),(28,1),(61,1)]⟩),
  (scl [61,-2,8], ⟨2, 1, [(8,1),(61,1)]⟩),
  (scl [61,28,8,-142], ⟨142, 1, [(8,1),(28,1),(61,1)]⟩),
  (scl [59,13,8,-144], ⟨144, 1, [(8,1),(13,1),(59,1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [75,63,51,13], ⟨0, 0, [(51,1),(63,1),(75,-1)]⟩),
  (scl [72,57,51,141], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [144,8,-142], ⟨142, 1, [(8,-1),(144,1)]⟩),
  (scl [144,37,28,13,8,-145], ⟨145, 1, [(8,-1),(13,2),(28,-1),(37,1),(144,2)]⟩),
  (scl [60,39], ⟨0, 0, [(39,1),(60,-1)]⟩),
  (scl [53,13], ⟨0, 0, [(13,-1),(53,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [62,69,28,8], ⟨0, 0, [(62,1),(69,-1)]⟩),
  (scl [69,28,13,8], ⟨0, 0, [(8,1),(13,-1),(28,1),(69,-1)]⟩),
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [59,9,-163], ⟨163, 1, [(9,1),(59,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [61,44,9,-163], ⟨163, 1, [(9,1),(44,1),(61,1)]⟩),
  (scl [24,9], ⟨0, 0, [(9,-1),(24,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [53,28,9], ⟨0, 0, [(9,-1),(53,1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [60,78,37], ⟨0, 0, [(37,-1),(60,1),(78,-1)]⟩),
  (scl [67,81,24,8], ⟨0, 0, [(8,-1),(24,1),(67,1),(81,-1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,57,37,24,8], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [3,8], ⟨0, 0, [(3,-1),(8,1)]⟩),
  (scl [4,8], ⟨0, 0, [(4,-1),(8,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [-61,2,8], ⟨61, 1, [(2,1),(8,-1)]⟩),
  (scl [78,-70,24,8], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩),
  (scl [71,2,24,-37], ⟨37, 1, [(2,1),(24,-1),(71,-1)]⟩),
  (scl [4,9], ⟨0, 0, [(4,-1),(9,1)]⟩),
  (scl [51,98,28], ⟨0, 0, [(28,1),(51,-1),(98,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [44,37,28,9,-161], ⟨161, 1, [(9,1),(28,1),(37,1),(44,1)]⟩),
  (scl [163,44,37,28,9,-165], ⟨165, 1, [(9,2),(28,2),(37,-1),(44,-1),(163,3)]⟩),
  (scl [163,44,37,28,9,-164], ⟨164, 1, [(9,1),(28,1),(37,-2),(44,1),(163,3)]⟩),
  (scl [163,44,37,28,9,-162], ⟨162, 1, [(9,-1),(28,2),(37,-1),(44,-1),(163,3)]⟩),
  (scl [163,3,-37], ⟨37, 1, [(3,-1),(163,1)]⟩),
  (scl [52,3,28], ⟨0, 0, [(3,-1),(52,1)]⟩),
  (scl [2,28,-142], ⟨142, 1, [(2,1),(28,1)]⟩),
  (scl [2,28,9,-183], ⟨183, 1, [(2,1),(9,1),(28,1)]⟩),
  (scl [62,3,9], ⟨0, 0, [(3,-1),(9,1),(62,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [39,24,8], ⟨0, 0, [(8,-1),(24,1),(39,1)]⟩),
  (scl [2,36,24], ⟨0, 0, [(2,-1),(24,1),(36,1)]⟩),
  (scl [4,23], ⟨0, 0, [(4,-1),(23,1)]⟩),
  (scl [4,77,-25], ⟨25, 1, [(4,1),(77,-1)]⟩),
  (scl [4,44,-190], ⟨190, 1, [(4,1),(44,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [45,35,21], ⟨0, 0, [(21,1),(35,-1),(45,-1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [40,34,19], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [40,35,21,19], ⟨0, 0, [(35,-1),(40,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [44,34,19], ⟨0, 0, [(19,1),(34,-1),(44,-1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [44,19,-41], ⟨41, 1, [(19,1),(44,-1)]⟩),
  (scl [-7,47,28,21,19], ⟨7, 1, [(19,1),(21,1),(28,-1),(47,-1)]⟩),
  (scl [110,-47,37,28,21,19], ⟨47, 2, [(19,1),(21,1),(28,-1),(37,-1),(110,-1)]⟩),
  (scl [49,37,28,21,19,-110], ⟨110, 1, [(19,1),(21,-1),(28,-1),(37,-1),(49,2)]⟩),
  (scl [49,44,19,-16], ⟨16, 1, [(19,1),(44,-1),(49,1)]⟩),
  (scl [-44,41,19], ⟨44, 1, [(19,1),(41,-1)]⟩),
  (scl [52,32], ⟨0, 0, [(32,-1),(52,1)]⟩),
  (scl [65,44,19], ⟨0, 0, [(19,-1),(44,1),(65,1)]⟩),
  (scl [66,-1,44,21,19], ⟨1, 1, [(19,1),(21,1),(44,-1),(66,-1)]⟩),
  (scl [72,53,37,19], ⟨0, 0, [(37,1),(53,1),(72,1)]⟩),
  (scl [64,40], ⟨0, 0, [(40,-1),(64,1)]⟩),
  (scl [62,68,47,37], ⟨0, 0, [(37,1),(47,1),(62,-1),(68,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [60,71,37,19], ⟨0, 0, [(37,-1),(60,1),(71,-1)]⟩),
  (scl [53,37,16], ⟨0, 0, [(16,-1),(37,1),(53,1)]⟩),
  (scl [68,55,37], ⟨0, 0, [(37,1),(55,1),(68,1)]⟩),
  (scl [51,125,37,16], ⟨0, 0, [(37,-1),(51,1),(125,-1)]⟩),
  (scl [51,54,-1,47,37,16], ⟨1, 1, [(16,1),(37,-1),(47,1),(51,1),(54,-1)]⟩),
  (scl [51,120,32], ⟨0, 0, [(32,1),(51,1),(120,-1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [51,69,21,16], ⟨0, 0, [(16,-1),(21,1),(51,1),(69,-1)]⟩),
  (scl [51,117,32,28,21], ⟨0, 0, [(21,-1),(32,1),(117,-1)]⟩),
  (scl [51,118,32,28,21], ⟨0, 0, [(21,-1),(32,1),(118,-1)]⟩),
  (scl [116,51,49,32,28,19], ⟨0, 0, [(32,1),(51,1),(116,1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [68,81,19,16], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [-7,41,28,19,16], ⟨7, 1, [(16,1),(19,1),(28,-1),(41,-1)]⟩),
  (scl [51,45,21,19,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(51,-1)]⟩),
  (scl [57,81,19,16], ⟨0, 0, [(57,1),(81,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [60,81,41,21], ⟨0, 0, [(21,-1),(41,1),(60,1),(81,-1)]⟩),
  (scl [81,42,21,19,16,-139], ⟨139, 1, [(16,1),(19,1),(21,2),(42,-1),(81,1)]⟩),
  (scl [42,21,19,16,-140], ⟨140, 1, [(16,1),(19,1),(21,1),(42,-1)]⟩),
  (scl [80,127,21], ⟨0, 0, [(21,-1),(80,-1),(127,1)]⟩),
  (scl [51,37,21,13], ⟨0, 0, [(13,-1),(21,1),(37,-1),(51,1)]⟩),
  (scl [51,44,21,13], ⟨0, 0, [(13,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [116,51,44,24], ⟨0, 0, [(24,-1),(44,-1),(51,1),(116,1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [59,44,37,28,13,-145], ⟨145, 1, [(13,5),(28,-2),(37,1),(44,1),(59,2)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [59,13,-142], ⟨142, 1, [(13,1),(59,1)]⟩),
  (scl [-8,44,28,13], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩),
  (scl [142,-59,13], ⟨59, 1, [(13,-1),(142,1)]⟩),
  (scl [61,44,13,-142], ⟨142, 1, [(13,1),(44,1),(61,1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [76,63,51,44,37,13], ⟨0, 0, [(37,-1),(51,1),(63,1),(76,-1)]⟩),
  (scl [76,56,44,37,13], ⟨0, 0, [(44,-1),(56,1),(76,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [4,13], ⟨0, 0, [(4,-1),(13,1)]⟩),
  (scl [51,3,28,21], ⟨0, 0, [(3,-1),(21,1),(28,-1),(51,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [81,2,21], ⟨0, 0, [(2,-1),(21,1),(81,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [142,39,13], ⟨0, 0, [(13,1),(39,1),(142,-1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [141,2,13,-145], ⟨145, 1, [(2,2),(13,2),(141,1)]⟩),
  (scl [-44,144,2,13], ⟨44, 1, [(2,-1),(13,-1),(144,1)]⟩),
  (scl [51,126,2,13,-144], ⟨144, 1, [(2,1),(13,1),(51,1),(126,-1)]⟩),
  (scl [3,39,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(39,1)]⟩),
  (scl [51,28,13,123], ⟨0, 0, [(28,-1),(51,1),(123,-1)]⟩),
  (scl [3,37,-163], ⟨163, 1, [(3,1),(37,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [51,124,28,13], ⟨0, 0, [(28,-1),(51,1),(124,-1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [60,75,51,37], ⟨0, 0, [(37,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [75,-61,42,13], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩),
  (scl [62,-1,13], ⟨1, 1, [(13,1),(62,1)]⟩),
  (scl [158,141,-62,37,28,13], ⟨62, 2, [(13,-2),(28,2),(37,2),(141,-3),(158,1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [76,57,13], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [51,141,142,28,19,13,-155], ⟨155, 1, [(13,1),(19,1),(28,-1),(51,-1),(141,1),(142,1)]⟩),
  (scl [45,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(45,1)]⟩),
  (scl [71,57,51,141,37,19], ⟨0, 0, [(19,1),(57,1),(71,-1),(141,-1)]⟩),
  (scl [54,19,13,-142], ⟨142, 1, [(13,1),(19,1),(54,-1)]⟩),
  (scl [60,51,81,141,13], ⟨0, 0, [(13,1),(51,1),(60,1),(81,-1),(141,-1)]⟩),
  (scl [37,28,8,-141], ⟨141, 1, [(8,1),(28,1),(37,1)]⟩),
  (scl [60,51,97,37,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-2),(51,1),(60,1),(97,-1)]⟩),
  (scl [60,51,96,28,13], ⟨0, 0, [(28,-1),(51,1),(60,1),(96,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [60,51,95,28,13], ⟨0, 0, [(13,-1),(28,-1),(51,1),(60,1),(95,1)]⟩),
  (scl [51,54,-61,47,28,13,8], ⟨61, 1, [(8,-1),(13,1),(28,-1),(47,1),(51,1),(54,-1)]⟩),
  (scl [63,51,81,47,37,28,13,8], ⟨0, 0, [(13,-1),(37,-1),(47,1),(51,2),(63,1),(81,-1)]⟩),
  (scl [51,56,81,47,37,28,13,8], ⟨0, 0, [(13,-1),(37,-1),(47,1),(51,1),(56,1),(81,-1)]⟩),
  (scl [57,51,81,47,13], ⟨0, 0, [(13,-1),(47,1),(51,1),(57,1),(81,-1)]⟩),
  (scl [72,77,37,13], ⟨0, 0, [(72,1),(77,-1)]⟩),
  (scl [77,51,47,8,-144], ⟨144, 1, [(8,1),(47,1),(51,1),(77,1)]⟩),
  (scl [142,47,37,13,8,-155], ⟨155, 1, [(8,1),(13,1),(37,1),(47,1),(142,1)]⟩),
  (scl [51,142,47,37,28,13,8,-156], ⟨156, 1, [(8,1),(13,2),(28,-1),(37,1),(47,2),(51,2),(142,2)]⟩),
  (scl [72,75,51,37,28,13,8], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [71,75,47,37,28,13,8], ⟨0, 0, [(13,-1),(47,1),(71,-1),(75,1)]⟩),
  (scl [51,65,55,28,8], ⟨0, 0, [(55,-1),(65,1)]⟩),
  (scl [55,47,37,28,13,8,-158], ⟨158, 1, [(8,3),(13,2),(28,1),(37,1),(47,2),(55,-2)]⟩),
  (scl [176,122,141,47], ⟨0, 0, [(47,-1),(122,-1),(141,-3),(176,1)]⟩),
  (scl [176,141,47,19,-175], ⟨175, 1, [(19,-2),(47,2),(141,1),(176,2)]⟩),
  (scl [176,19,-157], ⟨157, 1, [(19,-1),(176,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [51,42,19], ⟨0, 0, [(19,1),(42,-1),(51,-1)]⟩),
  (scl [43,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(43,1)]⟩),
  (scl [37,25,19], ⟨0, 0, [(19,1),(25,-1),(37,-1)]⟩),
  (scl [81,142,2,19,13,-155], ⟨155, 1, [(2,1),(13,1),(19,1),(81,-1),(142,1)]⟩),
  (scl [121,51,2,13], ⟨0, 0, [(2,-1),(51,1),(121,1)]⟩),
  (scl [51,122,2,13], ⟨0, 0, [(51,1),(122,-1)]⟩),
  (scl [70,51,-55,44,13], ⟨55, 1, [(13,1),(44,1),(51,-1),(70,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [43,35,13], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩),
  (scl [98,47,28], ⟨0, 0, [(28,1),(47,1),(98,1)]⟩),
  (scl [48,42,13], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  (scl [79,104,28], ⟨0, 0, [(28,1),(79,1),(104,1)]⟩),
  (scl [79,102,141,28], ⟨0, 0, [(79,-1),(102,1)]⟩),
  (scl [79,103,141,28], ⟨0, 0, [(28,1),(79,1),(103,1),(141,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [127,58,13], ⟨0, 0, [(13,-1),(58,-1),(127,1)]⟩),
  (scl [77,56,13], ⟨0, 0, [(56,1),(77,-1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [80,55,13], ⟨0, 0, [(13,1),(55,-1),(80,-1)]⟩),
  (scl [125,13,-21], ⟨21, 1, [(13,1),(125,-1)]⟩),
  (scl [57,65,28,8], ⟨0, 0, [(8,-1),(57,1),(65,1)]⟩),
  (scl [127,45,19], ⟨0, 0, [(19,1),(45,1),(127,-1)]⟩),
  (scl [52,13], ⟨0, 0, [(13,-1),(52,1)]⟩),
  (scl [72,51,58,47,24,13,8], ⟨0, 0, [(8,-1),(47,1),(51,1),(58,-1),(72,1)]⟩),
  (scl [155,47,2,13,-141], ⟨141, 1, [(2,-1),(13,-1),(47,-1),(155,1)]⟩),
  (scl [60,72,75,47,28,19,13,8], ⟨0, 0, [(19,1),(47,-1),(72,1),(75,-1)]⟩),
  (scl [60,66,47,28,19,8], ⟨0, 0, [(8,-1),(19,1),(28,-1),(47,-1),(60,1),(66,1)]⟩),
  (scl [71,75,58,47,28,13,8], ⟨0, 0, [(13,-1),(47,1),(71,-1),(75,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [60,69,19], ⟨0, 0, [(60,1),(69,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [71,55,47], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  (scl [71,57,47,28,8], ⟨0, 0, [(8,-1),(47,1),(57,1),(71,-1)]⟩),
  (scl [79,105,143,142], ⟨0, 0, [(79,2),(105,2),(142,1),(143,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [57,78,13], ⟨0, 0, [(57,1),(78,-1)]⟩),
  (scl [60,75,51,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [63,66,50], ⟨0, 0, [(50,-1),(63,1),(66,1)]⟩),
  (scl [60,75,50,13], ⟨0, 0, [(13,-1),(50,1),(60,-1),(75,1)]⟩),
  (scl [60,74,50,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(50,-1),(60,1),(74,1)]⟩),
  (scl [81,142,50], ⟨0, 0, [(50,1),(81,1),(142,-1)]⟩),
  (scl [76,56,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(56,1),(76,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [69,34,19], ⟨0, 0, [(19,1),(34,-1),(69,-1)]⟩),
  (scl [19,8,-114], ⟨114, 1, [(8,1),(19,-1)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩),
  (scl [78,2,19], ⟨0, 0, [(2,-1),(19,1),(78,1)]⟩),
  (scl [142,35,19,13], ⟨0, 0, [(13,1),(19,1),(35,-1),(142,-1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [121,51,16,8], ⟨0, 0, [(8,-2),(16,1),(51,1),(121,1)]⟩),
  (scl [157,2,33,-141], ⟨141, 1, [(2,-1),(33,-1),(157,1)]⟩),
  (scl [2,38,24], ⟨0, 0, [(2,-1),(24,1),(38,1)]⟩),
  (scl [3,44,33], ⟨0, 0, [(3,-1),(33,1),(44,1)]⟩),
  (scl [141,28,8,-37], ⟨37, 1, [(8,-1),(28,-1),(141,1)]⟩),
  (scl [144,142,43,35,28], ⟨0, 0, [(28,-1),(35,1),(43,2),(142,1),(144,-1)]⟩),
  (scl [43,8,-26], ⟨26, 1, [(8,1),(43,-1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [3,32], ⟨0, 0, [(3,-1),(32,1)]⟩),
  (scl [3,45,34], ⟨0, 0, [(3,-1),(34,1),(45,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [3,38,24], ⟨0, 0, [(3,-1),(24,1),(38,1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩),
  (scl [143,2,-141], ⟨141, 1, [(2,-2),(143,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [58,3,38,9], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [64,9], ⟨0, 0, [(9,-1),(64,1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [69,142,13], ⟨0, 0, [(13,-1),(69,-1),(142,1)]⟩),
  (scl [64,90,141,143,142], ⟨0, 0, [(64,2),(90,2),(141,1),(143,-1)]⟩),
  (scl [69,141,142,40], ⟨0, 0, [(40,1),(69,1),(142,-1)]⟩),
  (scl [141,144,143,142,-53,40], ⟨53, 2, [(40,2),(141,1),(142,-2),(143,-1),(144,2)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [141,144,40,-177], ⟨177, 1, [(40,2),(141,1),(144,2)]⟩),
  (scl [51,81,161,142], ⟨0, 0, [(51,1),(81,-1),(142,1),(161,-1)]⟩),
  (scl [51,81,142,2,37,183], ⟨0, 0, [(2,1),(37,-1),(51,1),(81,-1),(142,1),(183,-1)]⟩),
  (scl [51,81,144,142,2,-37], ⟨37, 1, [(2,1),(51,1),(81,-1),(142,1),(144,-1)]⟩),
  (scl [144,44,2,-13], ⟨13, 1, [(2,-1),(44,-1),(144,1)]⟩),
  (scl [-71,3,9], ⟨71, 1, [(3,1),(9,-1)]⟩),
  (scl [161,3,-164], ⟨164, 1, [(3,3),(161,1)]⟩),
  (scl [60,100,24], ⟨0, 0, [(24,1),(60,1),(100,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [51,122,142,40,8], ⟨0, 0, [(8,-1),(40,1),(51,1),(122,-1)]⟩),
  (scl [51,124,40,8], ⟨0, 0, [(8,-1),(40,1),(51,1),(124,-1)]⟩),
  (scl [121,51,142,40,8], ⟨0, 0, [(8,-2),(40,1),(51,1),(121,1)]⟩),
  (scl [59,142,16], ⟨0, 0, [(16,1),(59,1),(142,-1)]⟩),
  (scl [142,-69,16], ⟨69, 1, [(16,-1),(142,1)]⟩),
  (scl [157,142,-8,16], ⟨8, 1, [(16,-1),(142,-1),(157,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [53,69,32], ⟨0, 0, [(32,1),(53,-1),(69,-1)]⟩),
  (scl [81,16,8,123], ⟨0, 0, [(8,-1),(16,1),(81,1),(123,-1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [3,45,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(45,1)]⟩),
  (scl [58,45,19,13], ⟨0, 0, [(13,-1),(19,1),(45,1),(58,-1)]⟩),
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [74,68,13,8], ⟨0, 0, [(8,-1),(68,1),(74,1)]⟩),
  (scl [75,47,2], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  (scl [74,141,142,2,13,-175], ⟨175, 1, [(2,2),(13,2),(74,2),(141,1),(142,2)]⟩),
  (scl [71,81,50,44], ⟨0, 0, [(44,1),(50,1),(71,-1),(81,1)]⟩),
  (scl [60,66,21], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [63,68,21,13], ⟨0, 0, [(13,-1),(21,1),(63,-1),(68,1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [71,75,34,21,13], ⟨0, 0, [(13,-2),(21,1),(34,1),(71,-1),(75,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [70,75,21,13], ⟨0, 0, [(13,-1),(21,1),(70,-1),(75,1)]⟩),
  (scl [60,67,21,13], ⟨0, 0, [(13,-1),(21,1),(60,-1),(67,1)]⟩),
  (scl [58,34,19], ⟨0, 0, [(19,1),(34,-1),(58,-1)]⟩),
  (scl [75,66,13], ⟨0, 0, [(13,-1),(66,1),(75,1)]⟩),
  (scl [72,75,34,21,19,13], ⟨0, 0, [(13,1),(19,1),(21,-1),(34,-1),(72,1),(75,-1)]⟩),
  (scl [71,78,19,13], ⟨0, 0, [(13,-1),(19,1),(71,-1),(78,1)]⟩),
  (scl [68,78,21], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [67,78,34,21,19,13], ⟨0, 0, [(13,-1),(19,-1),(21,1),(34,1),(67,1),(78,-1)]⟩),
  (scl [75,61,51,19,13], ⟨0, 0, [(13,-1),(19,1),(51,-1),(61,-1),(75,1)]⟩),
  (scl [61,78,19,13], ⟨0, 0, [(13,-1),(19,1),(61,-1),(78,1)]⟩),
  (scl [101,19,8], ⟨0, 0, [(8,-1),(19,1),(101,1)]⟩),
  (scl [60,99,13], ⟨0, 0, [(60,1),(99,-1)]⟩),
  (scl [60,94,13], ⟨0, 0, [(13,-1),(60,1),(94,1)]⟩),
  (scl [70,78,34,19], ⟨0, 0, [(19,1),(34,-1),(70,-1),(78,1)]⟩),
  (scl [70,61,51,81,34,19,13], ⟨0, 0, [(19,1),(34,-1),(51,-1),(61,-1),(81,1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [80,66,19], ⟨0, 0, [(19,1),(66,-1),(80,-1)]⟩),
  (scl [3,34,28,19,13], ⟨0, 0, [(3,-1),(13,1),(19,1),(28,-1),(34,-1)]⟩),
  (scl [156,2,19,13,-141], ⟨141, 1, [(2,-2),(13,-2),(19,-2),(156,1)]⟩),
  (scl [120,144,47,2,19,13,-156], ⟨156, 1, [(2,1),(13,2),(19,3),(47,-1),(120,-1),(144,1)]⟩),
  (scl [117,144,142,47,19], ⟨0, 0, [(19,1),(47,-1),(117,-1)]⟩),
  (scl [66,118,142,2,19,13], ⟨0, 0, [(2,1),(19,1),(66,-1),(118,-1),(142,-1)]⟩),
  (scl [44,36,19], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [80,143,142,19,13,-175], ⟨175, 1, [(13,2),(19,2),(80,-2),(142,2),(143,1)]⟩),
  (scl [60,80,21,19,13], ⟨0, 0, [(19,1),(21,-1),(60,1),(80,-1)]⟩),
  (scl [60,74,21,13], ⟨0, 0, [(21,-1),(60,1),(74,1)]⟩),
  (scl [73,19], ⟨0, 0, [(19,-1),(73,1)]⟩),
  (scl [70,54,13], ⟨0, 0, [(13,-1),(54,1),(70,1)]⟩),
  (scl [65,42,21], ⟨0, 0, [(42,-1),(65,1)]⟩),
  (scl [51,39,21,19,13], ⟨0, 0, [(19,1),(21,-1),(39,1),(51,-1)]⟩),
  (scl [51,142,21], ⟨0, 0, [(21,1),(51,1),(142,-1)]⟩),
  (scl [42,37,21,19,13], ⟨0, 0, [(13,-1),(19,1),(21,1),(37,-1),(42,-1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [48,37,19,8], ⟨0, 0, [(8,-1),(19,1),(37,-1),(48,1)]⟩),
  (scl [19,10], ⟨0, 0, [(10,-1),(19,1)]⟩),
  (scl [127,-49,19], ⟨49, 1, [(19,-1),(127,1)]⟩),
  (scl [142,49,19], ⟨0, 0, [(19,1),(49,1),(142,-1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [2,34,24,19], ⟨0, 0, [(2,-1),(19,1),(24,1),(34,-1)]⟩),
  (scl [142,43,21,19,16], ⟨0, 0, [(16,1),(19,1),(21,1),(43,1),(142,-3)]⟩),
  (scl [59,34,19], ⟨0, 0, [(19,1),(34,-1),(59,-1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [59,67,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(59,-1),(67,1)]⟩),
  (scl [4,16], ⟨0, 0, [(4,-1),(16,1)]⟩),
  (scl [140,3,28], ⟨0, 0, [(3,-2),(28,-1),(140,1)]⟩),
  (scl [3,38,28,16], ⟨0, 0, [(3,-1),(16,1),(28,-1),(38,1)]⟩),
  (scl [3,34,28,19,16], ⟨0, 0, [(3,-1),(16,1),(19,1),(28,-1),(34,-1)]⟩),
  (scl [3,39,28,19,16], ⟨0, 0, [(3,-2),(16,1),(19,1),(28,-1),(39,1)]⟩),
  (scl [142,45,19,16], ⟨0, 0, [(16,1),(19,1),(45,1),(142,-2)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [142,-65,19,16], ⟨65, 1, [(16,1),(19,1),(142,-1)]⟩),
  (scl [144,21,19,16,-201], ⟨201, 1, [(16,1),(19,1),(21,1),(144,1)]⟩),
  (scl [144,19,16,-176], ⟨176, 1, [(16,1),(19,1),(144,1)]⟩),
  (scl [51,28,21,8], ⟨0, 0, [(8,-1),(21,1),(28,-1),(51,1)]⟩),
  (scl [69,42,21], ⟨0, 0, [(21,1),(42,-1),(69,-1)]⟩),
  (scl [67,55,8], ⟨0, 0, [(8,-1),(55,1),(67,1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩),
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [75,55,141,33], ⟨0, 0, [(33,1),(55,-1),(75,-1)]⟩),
  (scl [62,142,32,16], ⟨0, 0, [(16,1),(32,1),(62,1),(142,-2)]⟩),
  (scl [61,142,2,-144], ⟨144, 1, [(2,1),(61,-1),(142,1)]⟩),
  (scl [61,142,41,2,37,-156], ⟨156, 1, [(2,2),(37,1),(41,2),(61,-3),(142,3)]⟩),
  (scl [61,142,2,37,-143], ⟨143, 1, [(2,2),(37,1),(61,-1),(142,1)]⟩),
  (scl [67,41,2,21], ⟨0, 0, [(2,-2),(21,1),(41,1),(67,1)]⟩),
  (scl [42,33,21,8], ⟨0, 0, [(8,-1),(21,1),(33,1),(42,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [4,40,28], ⟨0, 0, [(4,-1),(40,1)]⟩),
  (scl [51,21,190], ⟨0, 0, [(21,1),(51,1),(190,-1)]⟩),
  (scl [142,48,21], ⟨0, 0, [(21,1),(48,1),(142,-1)]⟩),
  (scl [68,2,21,19], ⟨0, 0, [(2,-2),(19,1),(21,1),(68,1)]⟩),
  (scl [48,3,28,21,19], ⟨0, 0, [(3,-2),(19,1),(21,1),(28,-1),(48,1)]⟩),
  (scl [53,65,19,8], ⟨0, 0, [(8,-1),(19,1),(53,1),(65,-1)]⟩),
  (scl [53,69,8], ⟨0, 0, [(8,-1),(53,1),(69,1)]⟩),
  (scl [54,69,19], ⟨0, 0, [(19,1),(54,-1),(69,-1)]⟩),
  (scl [59,66,21,19,8], ⟨0, 0, [(8,-1),(19,1),(21,1),(59,-1),(66,-1)]⟩),
  (scl [65,59,19], ⟨0, 0, [(19,-1),(59,1),(65,1)]⟩),
  (scl [69,59], ⟨0, 0, [(59,1),(69,-1)]⟩),
  (scl [5,19], ⟨0, 0, [(5,-1),(19,1)]⟩),
  (scl [70,78,40], ⟨0, 0, [(40,1),(70,1),(78,-1)]⟩),
  (scl [78,3,19], ⟨0, 0, [(3,-1),(19,1),(78,1)]⟩),
  (scl [71,57,21,19], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [3,43,28,21,19], ⟨0, 0, [(3,-2),(19,1),(21,1),(28,-1),(43,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [142,43,21,19], ⟨0, 0, [(19,1),(21,1),(43,1),(142,-2)]⟩),
  (scl [45,28,19,9], ⟨0, 0, [(9,-1),(19,1),(28,-1),(45,1)]⟩),
  (scl [42,28,21,19,9], ⟨0, 0, [(9,-1),(19,1),(21,1),(28,-1),(42,-1)]⟩),
  (scl [43,37,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(37,-1),(43,1)]⟩),
  (scl [142,42,21,19], ⟨0, 0, [(19,1),(21,1),(42,-1),(142,-1)]⟩),
  (scl [-74,92,2,24,21,19,8], ⟨74, 1, [(2,-1),(8,-1),(19,1),(21,1),(24,1),(92,1)]⟩),
  (scl [163,45,19], ⟨0, 0, [(19,1),(45,1),(163,-1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [48,28,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(28,-1),(48,1)]⟩),
  (scl [4,48,28,21,19], ⟨0, 0, [(4,-2),(19,1),(21,1),(28,-1),(48,1)]⟩),
  (scl [48,37,21,19,9], ⟨0, 0, [(9,-2),(19,1),(21,1),(37,-1),(48,1)]⟩),
  (scl [54,38,19], ⟨0, 0, [(19,-1),(38,1),(54,1)]⟩),
  (scl [4,49,28,19], ⟨0, 0, [(4,-1),(19,1),(28,-1),(49,1)]⟩),
  (scl [88,-83,19], ⟨83, 1, [(19,1),(88,-1)]⟩),
  (scl [2,39,24], ⟨0, 0, [(2,-1),(24,1),(39,1)]⟩),
  (scl [74,51,19], ⟨0, 0, [(19,-1),(51,1),(74,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [51,126,40], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [142,42,19,16], ⟨0, 0, [(16,1),(19,1),(42,-1),(142,-1)]⟩),
  (scl [142,48,19], ⟨0, 0, [(19,1),(48,1),(142,-1)]⟩),
  (scl [81,142,47,33,28,19,-176], ⟨176, 1, [(19,2),(28,-1),(33,1),(47,-1),(81,-1),(142,2)]⟩),
  (scl [156,141,50,-201], ⟨201, 2, [(50,2),(141,1),(156,1)]⟩),
  (scl [51,124,141,33,28], ⟨0, 0, [(33,1),(51,1),(124,-1),(141,-1)]⟩),
  (scl [51,122,141,142,33,28], ⟨0, 0, [(33,1),(51,1),(122,-1),(141,-1)]⟩),
  (scl [60,75,51,33], ⟨0, 0, [(33,1),(51,1),(60,1),(75,-1)]⟩),
  (scl [59,-78,33,19], ⟨78, 1, [(19,-1),(33,1),(59,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [37,26,19], ⟨0, 0, [(19,1),(26,-1),(37,-1)]⟩),
  (scl [19,6], ⟨0, 0, [(6,-1),(19,1)]⟩),
  (scl [142,36,19], ⟨0, 0, [(19,1),(36,1),(142,-1)]⟩),
  (scl [4,33], ⟨0, 0, [(4,-1),(33,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [40,35,19], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [61,45,2,33,19], ⟨0, 0, [(2,-2),(19,1),(33,1),(45,1),(61,1)]⟩),
  (scl [61,45,2,34], ⟨0, 0, [(2,-1),(34,1),(45,1),(61,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [81,47,41,2,37,-24], ⟨24, 1, [(2,1),(37,-1),(41,1),(47,-1),(81,-1)]⟩),
  (scl [118,47,2,32,19], ⟨0, 0, [(2,-1),(19,1),(32,1),(47,-1),(118,-1)]⟩),
  (scl [77,116,53,47,41,2,32,19], ⟨0, 0, [(19,-1),(32,1),(47,-1),(77,-2),(116,1)]⟩),
  (scl [77,53,117,47,41,2,32,19], ⟨0, 0, [(19,1),(41,-1),(47,-1),(53,1),(77,-1),(117,-1)]⟩),
  (scl [77,54,41,32,19], ⟨0, 0, [(32,1),(54,-1),(77,-1)]⟩),
  (scl [77,59,41,32,19], ⟨0, 0, [(19,-1),(32,1),(59,1),(77,-1)]⟩),
  (scl [77,56,47,41,32,19], ⟨0, 0, [(19,-1),(32,1),(56,1),(77,-2)]⟩),
  (scl [77,58,32,19], ⟨0, 0, [(19,-1),(32,1),(58,1),(77,-1)]⟩),
  (scl [77,62,41,32,19], ⟨0, 0, [(19,-1),(32,1),(62,1),(77,-1)]⟩),
  (scl [60,77,41,32,19], ⟨0, 0, [(19,-1),(32,1),(60,1),(77,-2)]⟩),
  (scl [77,68,141,47,41,19], ⟨0, 0, [(68,1),(77,-1)]⟩),
  (scl [116,157,141,47,41,19], ⟨0, 0, [(19,2),(41,-1),(47,-1),(116,1),(141,-4),(157,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [118,157,141,47,41,19], ⟨0, 0, [(19,5),(41,-1),(47,-4),(118,-4),(141,-3),(157,1)]⟩),
  (scl [117,157,141,47,41,19], ⟨0, 0, [(19,2),(41,-1),(47,-1),(117,-1),(141,-3),(157,1)]⟩),
  (scl [120,157,141,47,41,2,19], ⟨0, 0, [(2,-3),(19,4),(41,-2),(47,-2),(120,-2),(141,-3),(157,2)]⟩),
  (scl [77,53,65,40,37,19], ⟨0, 0, [(40,1),(65,-1),(77,-1)]⟩),
  (scl [71,53,37], ⟨0, 0, [(37,1),(53,1),(71,1)]⟩),
  (scl [77,53,69,40,37,19], ⟨0, 0, [(19,-1),(40,1),(69,1),(77,-1)]⟩),
  (scl [53,66,47,37], ⟨0, 0, [(37,1),(47,1),(53,1),(66,-1)]⟩),
  (scl [53,67,47,37], ⟨0, 0, [(37,1),(47,1),(53,1),(67,1)]⟩),
  (scl [77,54,40,37], ⟨0, 0, [(40,1),(54,-1),(77,-1)]⟩),
  (scl [77,63,40], ⟨0, 0, [(40,1),(63,1),(77,-1)]⟩),
  (scl [77,59,40,19], ⟨0, 0, [(19,-1),(40,1),(59,1),(77,-1)]⟩),
  (scl [77,56,47,40,19], ⟨0, 0, [(19,-1),(40,1),(56,1),(77,-2)]⟩),
  (scl [77,57,47,40,19], ⟨0, 0, [(19,-1),(40,1),(57,1),(77,-2)]⟩),
  (scl [77,62,40,19], ⟨0, 0, [(19,-1),(40,1),(62,1),(77,-1)]⟩),
  (scl [60,77,40], ⟨0, 0, [(40,1),(60,1),(77,-1)]⟩),
  (scl [77,53,40,32,19], ⟨0, 0, [(19,-1),(32,1),(40,1),(53,-1),(77,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [77,54,40,32], ⟨0, 0, [(32,1),(40,1),(54,-1),(77,-1)]⟩),
  (scl [77,55,47,40,32,19], ⟨0, 0, [(19,-1),(32,1),(40,1),(55,-1),(77,-2)]⟩),
  (scl [77,55,47,40,37,19], ⟨0, 0, [(40,1),(55,-1),(77,-1)]⟩),
  (scl [77,3,28,19], ⟨0, 0, [(3,-1),(19,1),(28,-1),(77,1)]⟩),
  (scl [75,163,47,28], ⟨0, 0, [(47,1),(75,1),(163,-1)]⟩),
  (scl [75,47,28,190], ⟨0, 0, [(47,1),(75,1),(190,-1)]⟩),
  (scl [54,78,44,37,28,19,190], ⟨0, 0, [(19,1),(78,1),(190,-1)]⟩),
  (scl [63,44,37,28,19,190], ⟨0, 0, [(19,1),(63,1),(190,-1)]⟩),
  (scl [59,78,44,37,28,19,190], ⟨0, 0, [(19,1),(78,1),(190,-1)]⟩),
  (scl [56,47,44,37,28,190], ⟨0, 0, [(47,1),(56,1),(190,-1)]⟩),
  (scl [57,47,44,37,28,190], ⟨0, 0, [(47,1),(57,1),(190,-1)]⟩),
  (scl [62,66,47,44,37,28,190], ⟨0, 0, [(47,-1),(62,1),(66,1)]⟩),
  (scl [53,44,37,28,190], ⟨0, 0, [(44,1),(53,1),(190,-1)]⟩),
  (scl [61,78,37,28,19,190], ⟨0, 0, [(19,1),(78,1),(190,-1)]⟩),
  (scl [69,45,19], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [66,122,19,16,8], ⟨0, 0, [(8,-2),(16,2),(19,1),(66,-1),(122,-1)]⟩),
  (scl [51,35,19,16], ⟨0, 0, [(16,1),(35,-1),(51,-1)]⟩),
  (scl [51,55,142,32,19,16], ⟨0, 0, [(16,1),(19,1),(32,1),(55,-1),(142,-2)]⟩),
  (scl [51,126,141,16], ⟨0, 0, [(16,1),(51,1),(126,-1),(141,-1)]⟩),
  (scl [63,69,28,19,8], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [62,65,28,19,8], ⟨0, 0, [(19,-1),(62,1),(65,1)]⟩),
  (scl [75,62,51,141,28,19,16,8], ⟨0, 0, [(16,1),(19,-1),(51,1),(62,1),(75,-1)]⟩),
  (scl [114,45,37,28,19,16], ⟨0, 0, [(28,-1),(37,-1),(45,2),(114,-1)]⟩),
  (scl [57,51,69,141,28,19,8], ⟨0, 0, [(19,1),(57,1),(69,-1),(141,-1)]⟩),
  (scl [51,69,55,28,19,8], ⟨0, 0, [(19,1),(55,-1),(69,-1)]⟩),
  (scl [51,69,141,144,142,123], ⟨0, 0, [(51,1),(69,-1),(123,-1)]⟩),
  (scl [51,69,122,141,144,142], ⟨0, 0, [(51,1),(69,-1),(122,-1)]⟩),
  (scl [51,124,69,141,144], ⟨0, 0, [(51,1),(69,-1),(124,-1)]⟩),
  (scl [121,51,69,141,144,142], ⟨0, 0, [(51,1),(69,-1),(121,1),(141,-1)]⟩),
  (scl [51,125,69,141,144,143,142], ⟨0, 0, [(51,1),(69,-1),(125,-1)]⟩),
  (scl [51,126,69,141,142], ⟨0, 0, [(51,1),(69,-1),(126,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [69,2,9], ⟨0, 0, [(2,1),(9,-1),(69,-1)]⟩),
  (scl [51,141,123,177], ⟨0, 0, [(51,2),(123,-2),(141,-7),(177,1)]⟩),
  (scl [51,125,141,143,177], ⟨0, 0, [(51,2),(125,-2),(141,-4),(143,-1),(177,1)]⟩),
  (scl [51,53,68,141,28,19,8], ⟨0, 0, [(8,-1),(19,1),(53,1),(68,1),(141,-1)]⟩),
  (scl [75,51,59,141,40,28,19,8], ⟨0, 0, [(19,-1),(40,1),(51,1),(59,1),(75,-1)]⟩),
  (scl [75,51,54,141,40,28,8], ⟨0, 0, [(40,1),(51,1),(54,-1),(75,-1)]⟩),
  (scl [63,78,40,28,8], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [62,51,67,141,28,19,8], ⟨0, 0, [(8,-1),(19,1),(28,-1),(62,-1),(67,1)]⟩),
  (scl [62,51,66,141,28,19,8], ⟨0, 0, [(19,-1),(51,1),(62,1),(66,1)]⟩),
  (scl [54,78,141,40,28,8], ⟨0, 0, [(40,1),(54,-1),(78,-1)]⟩),
  (scl [51,56,78,40,28,8], ⟨0, 0, [(8,-1),(40,1),(56,1),(78,-1)]⟩),
  (scl [57,66,28,8], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [59,78,141,40,28,19,8], ⟨0, 0, [(19,-1),(40,1),(59,1),(78,-1)]⟩),
  (scl [70,75,51,40], ⟨0, 0, [(40,1),(51,1),(70,1),(75,-1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [51,78,81,161,19], ⟨0, 0, [(19,1),(51,1),(78,1),(81,-1),(161,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [75,81,161,19], ⟨0, 0, [(19,1),(75,1),(81,-1),(161,-1)]⟩),
  (scl [77,51,81,161,19], ⟨0, 0, [(19,1),(51,1),(77,1),(81,-1),(161,-1)]⟩),
  (scl [51,81,44,2,9], ⟨0, 0, [(2,1),(9,-1),(44,-1),(51,1),(81,-1)]⟩),
  (scl [57,51,81,142,44,19], ⟨0, 0, [(19,1),(57,1),(142,-1)]⟩),
  (scl [75,54,81,3,44,28,19,9], ⟨0, 0, [(3,-1),(19,1),(28,-1),(75,1)]⟩),
  (scl [75,58,81,3,44,28,19,9], ⟨0, 0, [(3,-1),(19,1),(58,-1),(75,1)]⟩),
  (scl [60,3,44,28,19,9], ⟨0, 0, [(3,-1),(19,1),(28,-1),(60,1)]⟩),
  (scl [162,19,9,-207], ⟨207, 1, [(9,3),(19,3),(162,1)]⟩),
  (scl [75,63,47,44,28,19,8], ⟨0, 0, [(19,1),(47,-1),(63,1),(75,-1)]⟩),
  (scl [72,62,141,28,19,8], ⟨0, 0, [(8,-1),(19,1),(62,-1),(72,1)]⟩),
  (scl [44,28,8,-13], ⟨13, 1, [(8,1),(28,1),(44,-1)]⟩),
  (scl [63,142,44,19], ⟨0, 0, [(19,1),(63,1),(142,-1)]⟩),
  (scl [70,62,81,47,44,37,19], ⟨0, 0, [(19,1),(37,-1),(47,-1),(62,1),(81,-1)]⟩),
  (scl [19,11], ⟨0, 0, [(11,-1),(19,1)]⟩),
  (scl [91,2,19], ⟨0, 0, [(2,-1),(19,1),(91,1)]⟩),
  (scl [66,141,144,142,47,2,-13], ⟨13, 1, [(2,-1),(47,-1),(66,1),(141,-1),(142,1),(144,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [126,65,141,142,47], ⟨0, 0, [(47,-1),(65,1),(126,-1)]⟩),
  (scl [65,141,144,142,47,123], ⟨0, 0, [(47,-1),(65,1),(123,-1)]⟩),
  (scl [65,122,141,144,142,47], ⟨0, 0, [(47,-1),(65,1),(122,-1)]⟩),
  (scl [124,65,141,144,47], ⟨0, 0, [(47,-1),(65,1),(124,-1)]⟩),
  (scl [121,65,141,144,142,47], ⟨0, 0, [(47,-1),(65,1),(121,1),(141,-1)]⟩),
  (scl [125,65,141,144,142,47,2], ⟨0, 0, [(47,-1),(65,1),(125,-1)]⟩),
  (scl [71,141,144,142,2,-13], ⟨13, 1, [(2,-1),(71,-1),(141,-1),(142,1),(144,1)]⟩),
  (scl [64,92,141,142,2], ⟨0, 0, [(2,-1),(64,1),(92,1)]⟩),
  (scl [64,84,142,47,2], ⟨0, 0, [(2,-1),(47,1),(64,1),(84,-1)]⟩),
  (scl [64,87,142,47,2], ⟨0, 0, [(2,-2),(47,1),(64,1),(87,1)]⟩),
  (scl [64,86,141,142,47,2], ⟨0, 0, [(2,-1),(47,1),(64,1),(86,1),(141,-1)]⟩),
  (scl [64,82,141,142,2], ⟨0, 0, [(64,-1),(82,1)]⟩),
  (scl [64,93,141,142,2,19], ⟨0, 0, [(2,-1),(19,1),(64,1),(93,1),(141,-1)]⟩),
  (scl [64,83,141,142,2,19], ⟨0, 0, [(2,-1),(19,1),(64,1),(83,-1)]⟩),
  (scl [64,89,141,142,2,19], ⟨0, 0, [(2,-1),(19,1),(64,1),(89,1),(141,-1)]⟩),
  (scl [70,142,19], ⟨0, 0, [(19,1),(70,1),(142,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [68,142,47], ⟨0, 0, [(47,1),(68,1),(142,-1)]⟩),
  (scl [65,142,2,38,19,183], ⟨0, 0, [(19,-1),(38,1),(65,1)]⟩),
  (scl [60,3,38,28,19,9], ⟨0, 0, [(3,-1),(19,1),(28,-1),(60,1)]⟩),
  (scl [57,47,3,9], ⟨0, 0, [(3,-1),(47,1),(57,1)]⟩),
  (scl [39,28,19,9], ⟨0, 0, [(9,-1),(19,1),(28,-1),(39,1)]⟩),
  (scl [60,3,34,28,19,9], ⟨0, 0, [(3,-1),(19,1),(28,-1),(60,1)]⟩),
  (scl [75,61,47,3,34,28,19,9], ⟨0, 0, [(9,-1),(19,1),(28,-1),(61,-1),(75,1)]⟩),
  (scl [49,3,28,19], ⟨0, 0, [(3,-1),(19,1),(28,-1),(49,1)]⟩),
  (scl [66,47,2,9], ⟨0, 0, [(2,1),(9,-1),(47,-1),(66,1)]⟩),
  (scl [72,2,19], ⟨0, 0, [(2,-1),(19,1),(72,1)]⟩),
  (scl [67,47,2], ⟨0, 0, [(2,-1),(47,1),(67,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [51,35,19], ⟨0, 0, [(19,1),(35,-1),(51,-1)]⟩),
  (scl [63,68,50,37], ⟨0, 0, [(37,1),(50,1),(63,-1),(68,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [49,28,9,-14], ⟨14, 1, [(9,1),(28,1),(49,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [4,32], ⟨0, 0, [(4,-1),(32,1)]⟩),
  (scl [36,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(36,1)]⟩),
  (scl [81,163,21], ⟨0, 0, [(21,1),(81,1),(163,-1)]⟩),
  (scl [59,-2,44,8], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  (scl [-61,44,2,24], ⟨61, 1, [(2,1),(24,-1),(44,-1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,163,21], ⟨0, 0, [(21,1),(80,1),(163,-1)]⟩),
  (scl [80,124,2,40,37,21,8], ⟨0, 0, [(8,1),(21,-1),(124,-1)]⟩),
  (scl [80,125,2,40,8], ⟨0, 0, [(2,-1),(40,1),(80,1),(125,-1)]⟩),
  (scl [80,126,2,40,37,21,8], ⟨0, 0, [(21,-1),(40,1),(126,-1)]⟩),
  (scl [80,122,2,40,37,21,8], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (scl [80,121,2,40,37,21,8], ⟨0, 0, [(2,-1),(21,-1),(40,1),(121,1)]⟩),
  (scl [80,40,8,123], ⟨0, 0, [(8,-1),(40,1),(80,1),(123,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [51,37,28,21,-23], ⟨23, 1, [(21,1),(28,-1),(37,-1),(51,1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [80,142,-21], ⟨21, 1, [(80,-1),(142,1)]⟩),
  (scl [165,161,47,-206], ⟨206, 3, [(47,3),(161,1),(165,1)]⟩),
  (scl [75,162,161,28,9,-35], ⟨35, 3, [(9,3),(28,3),(75,-3),(161,-2),(162,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [-56,2,26], ⟨56, 1, [(2,1),(26,-1)]⟩),
  (scl [71,-3,9], ⟨3, 1, [(9,1),(71,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [61,51,81,3,38,28,9], ⟨0, 0, [(38,1),(51,-1),(61,-1),(81,1)]⟩),
  (scl [51,28,21,9], ⟨0, 0, [(9,-1),(21,1),(28,-1),(51,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-17],[235,238]),
  (scl [-46],[235,240]),
  (scl [-14],[235,241]),
  (scl [-50,-48],[235,242]),
  (scl [-34,-24,-8],[235,245]),
  (scl [-49,-8],[236,235,246]),
  (scl [-38,-13,-8],[236,248]),
  (scl [-38,-25],[235,249]),
  (scl [-39,-16,-8],[236,235,250]),
  (scl [-35,-21,-16,-8],[236,235,251]),
  (scl [-45,-33,-16,-8],[236,235,252]),
  (scl [-34,-16,-8],[236,235,253]),
  (scl [-38,-16,-8],[236,254]),
  (scl [-15],[235,258]),
  (scl [-18],[235,259]),
  (scl [-81,-48,-45,-16],[232,265]),
  (scl [-80,-42,-16],[235,270]),
  (scl [-78,71,-16],[235,271]),
  (scl [-80,-50],[232,276]),
  (scl [-61,-8,144],[236,296]),
  (scl [-61,-8,142],[236,298]),
  (scl [-144,-37,-13,-8,145],[236,307]),
  (scl [-62,-69,-8],[236,312]),
  (scl [-69,-13,-8],[236,313]),
  (scl [-53,-9],[236,320]),
  (scl [-51,-98],[236,337]),
  (scl [-44,-37,-9,161],[236,339]),
  (scl [-163,-44,-37,-9,165],[236,340])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-163,-44,-37,-9,164],[236,341]),
  (scl [-163,-44,-37,-9,162],[236,342]),
  (scl [-52,-3],[236,344]),
  (scl [-2,142],[236,345]),
  (scl [-2,-9,183],[236,346]),
  (scl [-40,-34],[235,363]),
  (scl [-40,-35,-21],[235,364]),
  (scl [-44,-34],[235,366]),
  (scl [-44,41],[235,368]),
  (scl [-47,-21],[233,236,235,369]),
  (scl [-110,47,-37,-21],[236,235,370]),
  (scl [-49,-37,-21,110],[236,235,371]),
  (scl [-49,-44,16],[235,372]),
  (scl [44,-41],[235,373]),
  (scl [-65,-44],[235,375]),
  (scl [-66,-44,-21],[232,235,376]),
  (scl [-72,-53,-37],[235,377]),
  (scl [-60,-71,-37],[235,381]),
  (scl [-51,-54,-47,-37,-16],[232,385]),
  (scl [-51,-117,-32,-21],[236,389]),
  (scl [-51,-118,-32,-21],[236,390]),
  (scl [-116,-51,-49,-32],[236,235,391]),
  (scl [-68,-81,-16],[235,393]),
  (scl [-41,-16],[233,236,235,394]),
  (scl [-51,-45,-21,-16],[235,395]),
  (scl [-57,-81,-16],[235,396]),
  (scl [-81,-42,-21,-16,139],[235,399]),
  (scl [-42,-21,-16,140],[235,400])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-59,-44,-37,-13,145],[236,406]),
  (scl [-13,24],[236,407]),
  (scl [8,-44,-13],[236,409]),
  (scl [-51,-3,-21],[236,417]),
  (scl [-3,-39,-13],[236,426]),
  (scl [-51,-13,-123],[236,427]),
  (scl [-51,-124,-13],[236,429]),
  (scl [-62,-13],[232,433]),
  (scl [-158,-141,62,-37,-13],[236,434]),
  (scl [-51,-141,-142,-13,155],[236,235,437]),
  (scl [-45,-37,-13],[235,438]),
  (scl [-71,-57,-51,-141,-37],[235,439]),
  (scl [-54,-13,142],[235,440]),
  (scl [-37,-8,141],[236,442]),
  (scl [-60,-51,-97,-37,-13,-8],[236,443]),
  (scl [-60,-51,-96,-13],[236,444]),
  (scl [-60,-51,-95,-13],[236,445]),
  (scl [-51,-54,61,-47,-13,-8],[236,446]),
  (scl [-63,-51,-81,-47,-37,-13,-8],[236,447]),
  (scl [-51,-56,-81,-47,-37,-13,-8],[236,448]),
  (scl [-51,-142,-47,-37,-13,-8,156],[236,453]),
  (scl [-72,-75,-51,-37,-13,-8],[236,454]),
  (scl [-71,-75,-47,-37,-13,-8],[236,455]),
  (scl [-51,-65,-55,-8],[236,456]),
  (scl [-55,-47,-37,-13,-8,158],[236,457]),
  (scl [-176,-141,-47,175],[235,459]),
  (scl [-176,157],[235,460]),
  (scl [-51,-42],[235,461])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-43,-37,-13],[235,462]),
  (scl [-37,-25],[235,463]),
  (scl [-81,-142,-2,-13,155],[235,464]),
  (scl [-98,-47],[236,471]),
  (scl [-79,-104],[236,473]),
  (scl [-79,-102,-141],[236,474]),
  (scl [-79,-103,-141],[236,475]),
  (scl [-57,-65,-8],[236,485]),
  (scl [-127,-45],[235,486]),
  (scl [-60,-72,-75,-47,-13,-8],[236,235,490]),
  (scl [-60,-66,-47,-8],[236,235,491]),
  (scl [-71,-75,-58,-47,-13,-8],[236,492]),
  (scl [-60,-69],[235,493]),
  (scl [-71,-57,-47,-8],[236,496]),
  (scl [-60,-75,-51,-13,-8],[236,501]),
  (scl [-51,-119],[236,502]),
  (scl [-60,-74,-50,-13,-8],[236,505]),
  (scl [-76,-56,-13,-8],[236,507]),
  (scl [-69,-34],[235,509]),
  (scl [-8,114],[235,510]),
  (scl [-78,-2],[235,512]),
  (scl [-142,-35,-13],[235,513]),
  (scl [-141,-8,37],[236,519]),
  (scl [-144,-142,-43,-35],[236,520]),
  (scl [-3,-45,-13],[236,560]),
  (scl [-58,-45,-13],[235,561]),
  (scl [-58,-34],[235,575]),
  (scl [-72,-75,-34,-21,-13],[235,577])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-71,-78,-13],[235,578]),
  (scl [-67,-78,-34,-21,-13],[235,580]),
  (scl [-75,-61,-51,-13],[235,581]),
  (scl [-61,-78,-13],[235,582]),
  (scl [-101,-8],[235,583]),
  (scl [-70,-78,-34],[235,586]),
  (scl [-70,-61,-51,-81,-34,-13],[235,587]),
  (scl [-80,-66],[235,589]),
  (scl [-3,-34,-13],[236,235,590]),
  (scl [-156,-2,-13,141],[235,591]),
  (scl [-120,-144,-47,-2,-13,156],[235,592]),
  (scl [-117,-144,-142,-47],[235,593]),
  (scl [-66,-118,-142,-2,-13],[235,594]),
  (scl [-44,-36],[235,595]),
  (scl [-80,-143,-142,-13,175],[235,596]),
  (scl [-60,-80,-21,-13],[235,597]),
  (scl [-73],[235,599]),
  (scl [-51,-39,-21,-13],[235,602]),
  (scl [-42,-37,-21,-13],[235,604]),
  (scl [-48,-37,-8],[235,605]),
  (scl [-10],[235,606]),
  (scl [-127,49],[235,607]),
  (scl [-142,-49],[235,608]),
  (scl [-2,-34,-24],[235,610]),
  (scl [-142,-43,-21,-16],[235,611]),
  (scl [-59,-34],[235,612]),
  (scl [-71,-16],[232,613]),
  (scl [-59,-67,-21,-8],[235,614])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-140,-3],[236,616]),
  (scl [-3,-38,-16],[236,617]),
  (scl [-3,-34,-16],[236,235,618]),
  (scl [-3,-39,-16],[236,235,619]),
  (scl [-142,-45,-16],[235,620]),
  (scl [-142,65,-16],[235,621]),
  (scl [-144,-21,-16,201],[235,622]),
  (scl [-144,-16,176],[235,623]),
  (scl [-51,-21,-8],[236,624]),
  (scl [-4,-40],[236,637]),
  (scl [-68,-2,-21],[235,640]),
  (scl [-48,-3,-21],[236,235,641]),
  (scl [-53,-65,-8],[235,642]),
  (scl [-54,-69],[235,644]),
  (scl [-59,-66,-21,-8],[235,645]),
  (scl [-65,-59],[235,646]),
  (scl [-5],[235,648]),
  (scl [-78,-3],[235,650]),
  (scl [-71,-57,-21],[235,651]),
  (scl [-3,-43,-21],[236,235,652]),
  (scl [-142,-43,-21],[235,653]),
  (scl [-45,-9],[236,235,654]),
  (scl [-42,-21,-9],[236,235,655]),
  (scl [-43,-37,-21,-8],[235,656]),
  (scl [-142,-42,-21],[235,657]),
  (scl [74,-92,-2,-24,-21,-8],[235,658]),
  (scl [-163,-45],[235,659]),
  (scl [-48,-21,-8],[236,235,661])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-4,-48,-21],[236,235,662]),
  (scl [-48,-37,-21,-9],[235,663]),
  (scl [-54,-38],[235,664]),
  (scl [-4,-49],[236,235,665]),
  (scl [-88,83],[235,666]),
  (scl [-74,-51],[235,668]),
  (scl [-142,-42,-16],[235,672]),
  (scl [-142,-48],[235,673]),
  (scl [-81,-142,-47,-33,176],[236,235,674]),
  (scl [-51,-124,-141,-33],[236,676]),
  (scl [-51,-122,-141,-142,-33],[236,677]),
  (scl [-59,78,-33],[235,679]),
  (scl [-37,-26],[235,681]),
  (scl [-6],[235,682]),
  (scl [-142,-36],[235,683]),
  (scl [-40,-35],[235,685]),
  (scl [-61,-45,-2,-33],[235,686]),
  (scl [-118,-47,-2,-32],[235,690]),
  (scl [-77,-116,-53,-47,-41,-2,-32],[235,691]),
  (scl [-77,-53,-117,-47,-41,-2,-32],[235,692]),
  (scl [-77,-54,-41,-32],[235,693]),
  (scl [-77,-59,-41,-32],[235,694]),
  (scl [-77,-56,-47,-41,-32],[235,695]),
  (scl [-77,-58,-32],[235,696]),
  (scl [-77,-62,-41,-32],[235,697]),
  (scl [-60,-77,-41,-32],[235,698]),
  (scl [-77,-68,-141,-47,-41],[235,699]),
  (scl [-116,-157,-141,-47,-41],[235,700])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-118,-157,-141,-47,-41],[235,701]),
  (scl [-117,-157,-141,-47,-41],[235,702]),
  (scl [-120,-157,-141,-47,-41,-2],[235,703]),
  (scl [-77,-53,-65,-40,-37],[235,704]),
  (scl [-77,-53,-69,-40,-37],[235,706]),
  (scl [-77,-59,-40],[235,711]),
  (scl [-77,-56,-47,-40],[235,712]),
  (scl [-77,-57,-47,-40],[235,713]),
  (scl [-77,-62,-40],[235,714]),
  (scl [-77,-53,-40,-32],[235,716]),
  (scl [-77,-55,-47,-40,-32],[235,718]),
  (scl [-77,-55,-47,-40,-37],[235,719]),
  (scl [-77,-3],[236,235,720]),
  (scl [-75,-163,-47],[236,721]),
  (scl [-75,-47,-190],[236,722]),
  (scl [-54,-78,-44,-37,-190],[236,235,723]),
  (scl [-63,-44,-37,-190],[236,235,724]),
  (scl [-59,-78,-44,-37,-190],[236,235,725]),
  (scl [-56,-47,-44,-37,-190],[236,726]),
  (scl [-57,-47,-44,-37,-190],[236,727]),
  (scl [-62,-66,-47,-44,-37,-190],[236,728]),
  (scl [-53,-44,-37,-190],[236,729]),
  (scl [-61,-78,-37,-190],[236,235,730]),
  (scl [-69,-45],[235,731]),
  (scl [-66,-122,-16,-8],[235,733]),
  (scl [-51,-35,-16],[235,734]),
  (scl [-51,-55,-142,-32,-16],[235,735]),
  (scl [-63,-69,-8],[236,235,737])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-62,-65,-8],[236,235,738]),
  (scl [-75,-62,-51,-141,-16,-8],[236,235,739]),
  (scl [-114,-45,-37,-16],[236,235,740]),
  (scl [-57,-51,-69,-141,-8],[236,235,741]),
  (scl [-51,-69,-55,-8],[236,235,742]),
  (scl [-51,-53,-68,-141,-8],[236,235,752]),
  (scl [-75,-51,-59,-141,-40,-8],[236,235,753]),
  (scl [-75,-51,-54,-141,-40,-8],[236,754]),
  (scl [-63,-78,-40,-8],[236,755]),
  (scl [-62,-51,-67,-141,-8],[236,235,756]),
  (scl [-62,-51,-66,-141,-8],[236,235,757]),
  (scl [-54,-78,-141,-40,-8],[236,758]),
  (scl [-51,-56,-78,-40,-8],[236,759]),
  (scl [-57,-66,-8],[236,760]),
  (scl [-59,-78,-141,-40,-8],[236,235,761]),
  (scl [-51,-78,-81,-161],[235,764]),
  (scl [-75,-81,-161],[235,765]),
  (scl [-77,-51,-81,-161],[235,766]),
  (scl [-57,-51,-81,-142,-44],[235,768]),
  (scl [-75,-54,-81,-3,-44,-9],[236,235,769]),
  (scl [-75,-58,-81,-3,-44,-9],[236,235,770]),
  (scl [-60,-3,-44,-9],[236,235,771]),
  (scl [-162,-9,207],[235,772]),
  (scl [-75,-63,-47,-44,-8],[236,235,773]),
  (scl [-72,-62,-141,-8],[236,235,774]),
  (scl [-44,-8,13],[236,775]),
  (scl [-63,-142,-44],[235,776]),
  (scl [-70,-62,-81,-47,-44,-37],[235,777])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-11],[235,778]),
  (scl [-91,-2],[235,779]),
  (scl [-64,-93,-141,-142,-2],[235,793]),
  (scl [-64,-83,-141,-142,-2],[235,794]),
  (scl [-64,-89,-141,-142,-2],[235,795]),
  (scl [-70,-142],[235,796]),
  (scl [-65,-142,-2,-38,-183],[235,798]),
  (scl [-60,-3,-38,-9],[236,235,799]),
  (scl [-39,-9],[236,235,801]),
  (scl [-60,-3,-34,-9],[236,235,802]),
  (scl [-75,-61,-47,-3,-34,-9],[236,235,803]),
  (scl [-49,-3],[236,235,804]),
  (scl [-72,-2],[235,806]),
  (scl [-51,-35],[235,809]),
  (scl [-49,-9],[236,841,812]),
  (scl [-36,-16,-8],[236,814]),
  (scl [-51,-37,-21,23],[236,827]),
  (scl [-75,-162,-161,-9,35],[236,831]),
  (scl [-61,-51,-81,-3,-38,-9],[236,837]),
  (scl [-51,-21,-9],[236,838]),
  (scl [-236,142,-47,-81,-223,-51,-8,-228,-13,-226],[907,408,859,896,522,875,397,449,549,964,349,843,845,487,902,422,309,247,92,107,12,304,405,913,914,441,16]),
  (scl [-58,-75,70,67,-47,-223,-51,-8,-228,-13,-226],[811,576,896,522,875,549,964,881,349,843,862,845,422,418,247,304,934,488,12,17,91]),
  (scl [142,-47,-81,-223,-51,-8,-228,-13,-226],[967,896,522,875,397,467,334,324,449,278,1012,549,964,881,349,843,862,845,487,902,422,418,309,247,859,306,408,907,451,1111,18,327,576,1086,811,937,1112,16,106,90,12,916,917,17]),
  (scl [-81,-47,-2,-51,-8,-13],[333,858,870,925,544,489,860,633,915,1]),
  (scl [-47,-2,-51,-8,-228,-13,-226,-242],[333,858,870,273,272,896,522,875,549,964,349,843,845,422,247,1114,19,224,12,860,405,452,633,915,1]),
  (scl [-3,-21,232],[840,876,990,1102,14]),
  (scl [45,40,43,42,231,44],[13,880]),
  (scl [-9,-81,-51,42,43,-2,231],[550,1000,767,1117])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-2,237,233,232,231,224,13,-226,-243],[234,841,852,840,1091,971,233,9,870,1103,973,1014,1096,14,243,261,262,360,876,807,797,15,11,829,200,19,1118,8,1088,333,858,544,908,924,633,780,787,511,1117,378,539,540,17,991]),
  (scl [-40,2,223,224],[1091,971,233,1020,995,232,550,988,8,7,331]),
  (scl [-42,233],[922,564,15]),
  (scl [-43,232],[840,243,355,356,14]),
  (scl [-8,2,223],[1020,995,232,331,332,7]),
  (scl [-8,230,35,-45,-16],[562,288,310,942,850,851,849,1065,12]),
  (scl [-37,-201,-176,-2,-8],[921,333,858,870,908,633,5]),
  (scl [-8,-231,-232,-21,-225,-243],[853,839,257,310,987,15,206,87,218,10,1123,848,847,850,851,1106,333,858,986,985,1125,392,12]),
  (scl [-233,8,-231,-232,-225,-243],[853,839,1091,971,233,206,155,10,8,255]),
  (scl [-231,-232,-21,-225,-243],[1091,971,233,1020,995,232,853,839,257,1126,1127,15,898,603,1110,870,8,38,131,7,10,615]),
  (scl [233,-16,231,-21],[890,875,239,257,1121,15,468,891,1117]),
  (scl [-43,223,-16,-21],[1020,995,232,615,975,998,870,7]),
  (scl [-45,230,223,-16,-21],[1020,995,232,615,288,562,983,1005,359,870,7,523,980,981,428,392,12]),
  (scl [-16,8,231,-232,-21,-225],[1091,971,233,1020,995,232,239,255,890,615,8,875,1129,39,154,1130,1131,1117,1013,894,870,979,7]),
  (scl [8,-232,-21,-225,-243],[853,839,1091,971,233,1020,995,232,967,1128,571,257,1132,10,206,1121,15,273,898,468,603,638,1012,1110,870,8,134,135,31,19,7,278,353,988,1117,688,330,763,18]),
  (scl [-45,35,-16,-233,-8,-232,-225],[983,1124,870,86,1123]),
  (scl [-43,-16,-8,-232,-21,-225],[1106,851,850,847,848,257,987,15,310,521,1002,1130,680,12,86]),
  (scl [-232,-21,-225,-243],[853,839,257,1128,1133,310,987,15,206,10,237,239,848,847,850,851,1106,1088,1134,1135,1117,1013,635,870,387,1123,12,86]),
  (scl [-16,232,-21,-225],[840,1091,971,233,1020,995,232,1116,571,876,257,255,890,615,636,14,260,264,639,1006,15,855,894,870,8,7,40,19,893,854,266]),
  (scl [-9,223,232,-21],[1020,995,232,840,1116,876,336,1105,7,14,870,639]),
  (scl [-8,232,-21],[840,876,844,1006,14]),
  (scl [-9,-21,-225,-243],[839,853,1136,1137,10,257,1110,1138,15,69]),
  (scl [-21,-225,-243],[853,839,1091,971,233,840,1020,995,232,257,876,1136,1116,1137,10,1139,1140,8,31,136,15,260,603,14,870,1010,7]),
  (scl [-224,232,-225,-243],[853,839,840,1020,995,232,967,1122,1141,11,130,153,152,147,37,10,1121,239,890,977,615,264,875,636,856,1117,14,288,562,983,1005,688,261,262,361,367,870,15,7,273,523,980,981,428,19,392,12,278,330,140,18]),
  (scl [-9,232,-225,-243],[853,839,1020,995,232,840,1142,1122,1141,11,244,255,314,336,526,550,1000,1099,1105,10,65,182,190,198,201,1121,1119,1117,7,319,874,875,964,549,12,865,428,547,866,868,1085,6,830,14,842,260,15]),
  (scl [-226,-2,233,232,-225,-243],[840,233,971,1091,1142,1143,8,844,870,1014,14,261,15,262,1141,829,11,190,201,1119,19,1114]),
  (scl [-2,233,232,-225,-243],[233,971,1091,840,853,839,1121,1142,1143,8,844,1122,1141,11,870,333,1014,829,858,14,261,262,15,1144,10,237,239,983,986,1088,921,1117,216,19,544,908,633,920,3]),
  (scl [233,232,-225,-243],[233,971,1091,853,839,840,967,1142,1143,8,844,1122,1141,11,1121,1145,1123,65,85,81,10,237,239,977,264,1088,856,14,1117,261,262,361,367,688,1124,15,73,273,19,278,330,18])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [232,-225,-243],[1091,971,233,853,839,1141,11,1122,1142,1143,8,1146,198,215,84,10,1123,237,239,870,1088,1013,983,1117]),
  (scl [-232,-228,-243,-225],[233,971,1091,839,853,149,194,214,83,217,10,1121,239,255,890,8,875,1123,870,983,984,1117,535,521,833]),
  (scl [-225,-243],[1141,11,1147,1148]),
  (scl [-50,80,-2,-8,-228,-232,-13],[839,853,333,858,870,944,896,522,875,350,349,843,845,237,10,422,247,277,506,19,221,12,860,405,633,632,4,675]),
  (scl [-37,-51,-2,-8,-13],[333,858,896,522,875,870,860,405,633,632,1,904]),
  (scl [80,-2,-8,233,-228,-232,-13],[839,853,333,858,870,944,896,350,349,843,845,237,10,422,247,1150,15,272,1151,544,12,19,221]),
  (scl [-2,-8,-13,233,-228,-232],[1152,273,857,15]),
  (scl [-228,-232,-243],[234,841,852,839,853,1091,971,233,1149,9,237,10,244,167,228,100,8,1123,1153]),
  (scl [233,-21,-232,-13],[839,853,1091,971,233,1020,995,232,257,237,10,422,416,256,247,244,1121,15,898,468,603,987,1104,818,402,403,968,870,8,7,45,47,1117,354,931,301,420,12]),
  (scl [-75,56,-81,234,59,61,-37,-8,235,-21,-13],[896,522,875,398,397,325,410,907,304,882,881,862,487,902,418,309,573,811,328,16,283,284,17]),
  (scl [-77,56,60,55,67,234,59,61,-37,66,65,69,235,-21,-13],[410,907,304,487,902,418,309,293,450,16,286,498,997,17]),
  (scl [-78,56,60,55,234,59,61,58,-13],[410,907,487,902,309,294,500,16]),
  (scl [-57,68,67,66,65,69,235,-21,64],[481,498,997,17]),
  (scl [56,-81,236,234,59,61,-37,-8,235,-21,-13],[967,896,522,875,398,397,325,278,410,907,304,882,881,862,487,902,418,309,1156,1157,1158,18,565,1159,16,283,284,835,17]),
  (scl [-81,236,234,59,61,-37,-8,235,-21,-13],[967,896,278,1160,280,327,478,536,18,334]),
  (scl [-56,76,236,-8,-13],[967,896,280,327,478,536,18,334]),
  (scl [-75,70,56,60,55,234,59,61,-37,66,-8,235,-13],[410,907,304,896,522,881,862,487,902,418,309,274,811,328,16,283,284,17]),
  (scl [-77,56,60,55,234,59,61,-37,66,65,69,235,-21,-13],[410,907,304,487,902,309,293,1157,16,435]),
  (scl [-75,56,60,55,234,59,61,-37,-8,235,-21,-13],[896,522,882,573,1163]),
  (scl [2,-232,-243],[839,853,233,971,1091,234,841,852,967,1149,9,247,896,244,237,10,1154,11,1155,174,8,843,522,469,845,230,349,422,964,12,304,882,881,862,231,571,487,902,418,309,297,1123,816,120,114,116,410,907,1161,19,476,483,966,1162,1158,1164,1165,18,275,565,1159,16,283,284,835,17]),
  (scl [-232,-243],[234,841,852,839,853,1091,971,233,1149,9,237,10,422,896,247,244,1154,11,1155,174,230,8,295,845,522,843,349,875,964,469,12,405,1166,870,333,1004,423,632,858,633,567,2]),
  (scl [-37,-47,-2,-8,-13],[333,858,870,410,896,522,875,405,632,633,452,895,1]),
  (scl [-8,-233,-243],[234,841,852,839,853,1020,995,232,840,1167,1149,9,237,10,422,416,896,247,844,331,1139,845,522,843,349,11,875,964,105,549,7,480,870,14,829,262,1168,945,12,489,222,925,19]),
  (scl [-2,-233,-243],[233,971,1091,234,841,852,839,853,840,1149,9,237,10,244,1169,8,172,170,897,1167,1122,422,896,256,247,870,350,517,974,667,973,1014,944,12,14,905,360,1117]),
  (scl [-233,-243],[234,841,852,839,853,1091,971,233,1020,995,232,840,1167,1122,1149,9,237,10,416,256,244,1169,8,897,56,172,1170,7,947,1102,1117,360,472,14]),
  (scl [-48,233],[842,260,15]),
  (scl [49,44,-243],[839,853,233,234,841,852,971,1091,840,967,1149,9,244,896,522,8,1171,1172,1121,1167,1122,237,10,422,256,247,972,301,420,14,261,262,361,367,876,808,15,11,273,164,168,1117,19,288,905,688,763,278,330,12,18,159]),
  (scl [-75,66,235,-21,-34,-13],[941,499,418,274,573,950,811,572,17])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-223,44,-243],[233,971,1091,234,841,852,839,853,967,1171,1149,9,237,10,244,896,522,8,256,1167,1122,1121,1173,354,1117,164,11,257,15,273,609,571,415,941,499,380,418,50,113,51,19,278,588,1174,18,322,951,579,952,956,17]),
  (scl [44,-243],[234,841,852,1020,995,232,1149,9,416,1173,973,1102,1175,870,7]),
  (scl [-2,-243],[839,853,234,841,852,840,1171,1172,1167,1149,9,237,1176,879,14,261,15,273,897,1139,11,262,875,549,964,874,348,319,10,422,247,1168,1114,12,19,225]),
  (scl [-75,-243],[839,853,840,234,841,852,1149,9,1176,1171,1172,1167,237,879,14,261,15,247,874,875,549,319,964,348,422,897,1139,11,10,262,273,1177,1123,816,410,1113,19,225,12,902,405,903,919,467,109,881,315,418,274,576,811,917,916,17]),
  (scl [-243],[852,841,234,853,839,840,967,1149,9,237,247,309,896,422,902,487,10,1167,1171,1172,1176,319,348,874,875,879,897,964,549,14,955,1139,261,262,367,926,11,15,273,1177,297,1123,816,912,410,306,1113,451,19,225,111,118,119,12,304,405,903,919,467,334,1178,18,413,414,436,16,909,910,911,548,584,585,21]),
  (scl [-60,239,-8,-37,-51,98,-13],[955,896,909,910,911,548,584,585,21]),
  (scl [-57,235,70,-141,-44,69,-37,-51,-13],[881,418,282,286,303,435,906,17]),
  (scl [-63,236,77,78,-44,-37,-51,74,-13],[967,302,413,18]),
  (scl [-8,-37,-51,-47,-13],[839,853,304,273,876,11,926,367,262,237,10,487,902,896,309,862,522,908,1151,903,297,1123,816,919,912,410,467,306,1113,334,451,19,111,108,109,110,1180,1181,1182,16,414,1162]),
  (scl [-3,76,236,-37,-47],[967,367,996,1047,428,18,1048]),
  (scl [-37,-51,-47,-13],[839,853,1091,971,233,1020,995,232,1179,901,900,273,876,484,11,360,262,243,237,10,416,256,244,905,1183,8,897,1117,42,162,163,19,278,1184,7,424,465,466,425,24]),
  (scl [-2,-51,-47,-13],[839,853,1179,1185,876,670,420,901,900,938,273,484,11,808,361,262,237,10,422,418,896,247,870,1103,974,667,807,465,466,335,1096,410,537,797,12,24,994,425,424,962,544,897,404,19,945,1115,223,960,17,961,963,23]),
  (scl [223,-51,-47,-13],[839,853,1020,995,232,1091,971,233,1186,1185,876,670,420,11,808,361,360,243,237,10,422,416,256,247,244,1123,7,8,897,899,947,959,1117,12,156]),
  (scl [8,-51,-47,-13],[839,853,1091,971,233,1187,1185,876,670,420,11,808,361,360,243,237,10,422,256,247,244,8,897,41,42,1117,288,354,12,301]),
  (scl [-51,-47,-13],[839,853,876,11,808,361,262,237,10,422,896,247,273,670,420,1185,1186,1187,1188,522,843,349,816,12,410,93,1113,19]),
  (scl [-8,37,-47,-13],[839,853,261,1189,15,876,11,808,361,262,237,10,422,896,247,845,843,349,945,12,89,222,1123,870,489,829,925,19]),
  (scl [37,-47,-13],[839,853,1091,971,233,261,1189,15,876,11,808,361,360,243,237,10,422,256,247,244,1190,8,897,158,161,1117,288,354,931,301,420,12]),
  (scl [8,-47,-13],[839,853,1091,971,233,1191,905,261,1189,15,876,11,360,243,237,10,256,244,8,897,161,1117]),
  (scl [-68,78,76,236,-41,-141,-47],[967,367,1033,811,18]),
  (scl [-72,78,76,-47,-13],[839,853,967,1192,261,1189,15,237,10,876,11,1191,1168,1123,103,1162,896,522,816,410,907,101,902,908,903,919,297,304,367,487,309,284,450,481,16,18,932]),
  (scl [-71,56,-47,-13],[839,853,1192,896,522,1191,1168,816,410,907,261,1189,15,237,10,876,11,1123,101,902,908,903,919,297,304,487,309,283,884,936,16]),
  (scl [70,-80,-47,-13],[839,853,967,1192,261,1189,15,237,10,876,11,1191,1168,1123,103,476,1162,1195,958,896,522,816,410,907,102,101,902,908,903,919,297,881,875,862,304,367,487,418,309,334,1193,1194,17,274,435,18,281,293,16]),
  (scl [-80,-47,-13],[839,853,1192,896,522,1191,1168,816,410,907,261,1189,15,237,10,876,11,1123,103,101,902,908,903,919,297,304,487,309,476,1162,1196,430,498,835,16]),
  (scl [-70,-47,-13],[839,853,1192,261,1189,15,237,10,876,11,1191,1168,1123,103,262,104,1197,19,278,1162,896,522,816,410,907,101,902,908,903,919,297,304,487,309,430,498,835,16]),
  (scl [-47,-13],[839,853,237,10,487,902,418,896,309,261,262,876,11,1189,15,1191,304,1192,862,522,908,1168,875,881,903,1123,297,816,919,104,101,102,103,410,907,1197,19,278,325,1162,1195,1198,334,1193,1194,17,282,482,933,16]),
  (scl [235,-81,-223,-8,-57,70,-13],[839,853,840,1199,844,896,522,875,549,480,14,964,1076,930,349,843,862,845,481,435,286,237,10,422,418,247,1159,17,11,568,94,88,15,12,906,908]),
  (scl [-235,-232,-223,-13],[839,853,237,10,96,115,11,1155]),
  (scl [-79,233],[272,277,15])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-8,-57,2,70,-13],[839,853,840,435,286,1199,237,10,422,418,896,247,844,845,862,522,843,349,1123,930,1076,875,964,549,480,14,1201,1159,1200,11,94,88,98,12,908,1202,1181,19,15,857]),
  (scl [-223,233,-228,8,-13],[839,853,233,971,1091,840,1172,1121,897,244,8,1199,237,10,256,42,43,1122,14,1117,354]),
  (scl [233,-228,81,8,2,-13],[839,853,233,971,1091,1020,995,232,840,244,8,1199,237,10,416,1172,1202,1204,7,1102,14,166,19,273,857,15]),
  (scl [-228,81,8,2,-13],[839,853,233,971,1091,1020,995,232,840,897,244,8,1199,237,10,416,256,1205,44,165,161,7,1122,947,1102,1117,14,472]),
  (scl [-3,-233,-21,44,-224,-57,-13],[839,853,435,286,237,10,418,256,947,1116,998,171,173,1117,268,601,625,1159]),
  (scl [-42,232,-21,-13],[840,1199,472,365,14]),
  (scl [-233,-21,81,44,-224,-57,2,-13],[839,853,1020,995,232,571,237,10,422,416,256,247,1207,7,55,46,48,53,19,1122,826,401,420,1208,1117,288,354,905,359,301,12]),
  (scl [81,8,-57,2,-13],[839,853,233,971,1091,840,1020,995,232,897,244,8,1199,237,10,416,256,1206,11,257,571,1209,1121,1172,1155,15,14,1122,1116,273,354,7,19,1117,52]),
  (scl [233,-21,-81,44,-224,-57,2,-13],[839,853,840,1020,995,232,435,286,1199,237,10,418,416,256,1121,1172,1155,14,1122,1116,354,415,7,1117,499,941,588,50,1159]),
  (scl [-21,-57,2,70,-13],[839,853,233,971,1091,1020,995,232,1203,1210,897,244,8,481,435,286,237,10,418,416,256,997,1211,1207,7,48,53,54,1122,1208,1117,1058,732,263,17]),
  (scl [-233,-228,44,-224,2,-13],[839,853,1020,995,232,840,1199,237,10,416,256,44,165,161,7,1122,947,1102,1117,14,472]),
  (scl [-57,2,70,-13],[839,853,1091,971,233,1020,995,232,840,1199,237,10,422,416,896,256,247,244,1203,8,897,1212,11,1213,1121,1172,1204,7,899,947,959,1102,525,14,157,160,1117,311,923,470,12]),
  (scl [223,233,-228,-58,2,-13],[839,853,840,1020,995,232,1091,971,233,1199,949,415,1172,14,1121,477,420,948,304,237,10,422,416,256,247,244,1123,7,8,897,899,157,160,1117,311,470,12]),
  (scl [233,-228,-58,2,-13],[839,853,840,949,415,477,420,304,1199,237,10,422,896,247,1172,14,1215,1204,88,522,349,875,964,549,12]),
  (scl [-223,-233,-228,49,-13],[839,853,1091,971,233,840,1199,237,10,896,244,44,94,8,14,522,480,875,549]),
  (scl [-228,-58,2,-13],[1091,971,233,949,415,244,1216,1217,1123,8,897,1213]),
  (scl [223,-233,-58,2,-13],[839,853,1020,995,232,1091,971,233,1218,11,477,420,949,948,304,237,10,422,416,256,247,244,1123,7,8,897,899,1116,998,169,171,1117,357,358,12]),
  (scl [44,-223,-233,-21,45,-13],[839,853,1091,971,233,237,10,896,256,244,522,8,48,53,1122,1208,1117]),
  (scl [-233,-58,2,-13],[839,853,1218,11,477,420,949,948,304,237,10,422,247,1219,1220,348,897,964,469,1139,12,112]),
  (scl [-58,2,-13],[840,1199,949,415,1218,11,1221,1172,1155,14]),
  (scl [232,233,-63,78,2,-13],[839,853,840,1091,971,233,1020,995,232,967,1202,1172,1121,293,1199,237,10,416,256,244,1122,14,844,354,1102,879,8,1117,7,42,52,51,11,257,609,15,273,302,19,18,278]),
  (scl [-49,-228,233,2,-13],[1020,995,232,416,844,1102,1204,7]),
  (scl [223,38,34,-228,-232,42,2,-13],[839,853,1020,995,232,1091,971,233,237,10,422,416,256,247,244,1123,7,8,897,899,947,157,160,1117,311,923,470,12]),
  (scl [-51,-37,-44,236,-63,78,-13],[293,1012,1182]),
  (scl [233,-63,78,2,70,-13],[839,853,533,284,283,237,10,422,418,896,247,1121,1223,1155,11,1224,972,301,420,1225,1204,1201,88,97,862,522,349,875,964,549,12,1226,15,285,503,810,17]),
  (scl [-223,-228,-233,-13],[839,853,1091,971,233,237,10,244,44,1217,8,844]),
  (scl [-228,-233,2,-13],[1091,971,233,244,1228,1123,8,897,1213]),
  (scl [223,-233,2,-13],[839,853,1020,995,232,1091,971,233,1229,11,237,10,422,416,896,256,247,244,1123,7,8,897,899,947,959,525,1116,998,169,171,1117,357,358,969,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [8,-223,-21,-233,-13],[839,853,1091,971,233,840,1199,237,10,244,8,897,53,1220,354,359,14,480]),
  (scl [55,60,234,56,61,59,70,-13],[839,853,967,410,870,1222,1214,907,237,10,487,902,418,896,309,1158,16,283,284,293,533,1227,1229,11,571,570,1230,1231,862,522,1139,882,1201,117,116,17,274,275,324,18,19,476]),
  (scl [-233,-55,2,-13],[839,853,483,237,10,896,1229,1230,11,1231,571,522,1139,875,117,397,19]),
  (scl [-8,-223,233,-55,-13],[839,853,840,1202,300,514,483,1199,237,10,896,844,522,14,875,1155,397,11,19,98]),
  (scl [-223,233,42,-55,-13],[839,853,1091,971,233,840,300,514,329,494,1199,237,10,256,244,1234,8,897,1204,11,1155,14,354,415,1117,1174,50]),
  (scl [-55,61,2,-13],[839,853,1020,995,232,1091,971,233,840,1199,237,10,416,256,244,300,329,432,514,1233,1235,1123,7,8,897,947,1102,1117,14,1155,160,11]),
  (scl [223,233,2,-13],[1020,995,232,840,1172,1121,1199,416,896,7,959,1102,525,14,1155,1225,11]),
  (scl [-75,-8,233,-60,-13],[504,937,15]),
  (scl [-50,75,78,237,236,-8,79,-60,-13],[967,281,857,939,19,18,278]),
  (scl [-232,233,-60,2,70,-13],[839,853,1237,1202,308,237,10,422,896,247,1155,11,1224,1204,88,97,99,98,301,845,522,334,875,964,549,12,1238,1239,15,864,1180]),
  (scl [233,-60,2,70,-13],[839,853,840,1091,971,233,967,935,479,281,1199,237,10,418,256,244,1121,1172,1202,1237,1240,1122,14,844,354,879,415,1224,836,8,1117,11,50,52,51,569,574,966,598,1174,19,278,18,322,579,17]),
  (scl [-60,2,70,-13],[839,853,237,10,896,1241,1229,1230,11,571,1231,966,522,1139,875,117,398,19]),
  (scl [-233,-234,2,-13],[839,853,237,10,1229,1230,11,114,1231,1139]),
  (scl [-21,-223,233,-234,-13],[839,853,840,1091,971,233,1172,1121,1199,237,10,256,244,257,1155,15,1122,1139,14,403,8,354,1117,49]),
  (scl [-234,2,-13],[839,853,840,1199,237,10,1243,1172,1237,1244,11,1224,95,14]),
  (scl [-228,233,-56,2,70,-13],[839,853,840,967,1237,1172,478,327,280,1199,237,10,896,1224,1204,14,334,940,97,18]),
  (scl [233,-56,2,70,-13],[839,853,840,1091,971,233,1199,237,10,256,244,1121,1172,1202,1237,1246,11,257,1155,15,1122,1139,14,273,403,8,354,415,1117,559,52,19]),
  (scl [-56,2,70,-13],[839,853,237,10,1247,1229,1230,11,1231,1139,940,116,1162]),
  (scl [-233,59,70,-13],[410,870,1248,1245,1242,1229,1230,1233,11,1232,1231,297]),
  (scl [59,70,-13],[839,853,1091,971,233,840,967,1199,237,10,256,244,410,870,1242,1245,1248,1249,1121,1172,1202,1237,1235,1232,297,411,954,8,1204,11,257,1155,15,1122,14,273,1012,953,354,380,1117,52,51,19,18,278]),
  (scl [-8,233,-59,-13],[840,1199,408,1014,973,14,1155,11,896,522,1153,816]),
  (scl [233,-59,-13],[839,853,840,1091,971,233,1199,408,1014,973,14,944,421,1021,628,976,237,10,422,256,247,244,1121,1155,11,1251,8,897,160,157,12,905,923,1117]),
  (scl [-228,-59,-13],[839,853,840,1091,971,233,1252,1199,408,1014,973,14,944,421,1021,628,976,237,10,422,896,247,244,1229,227,226,165,220,8,12,522,299,333,908,633,895,875,632,1,2,925,965,19,927,928,929,497,22]),
  (scl [-37,-8,-59,-13],[295,896,1253,11,522,816,1004,817,875,299,408,908,633,895,632,567,2]),
  (scl [-8,70,-13],[839,853,840,1250,1253,11,1252,1199,408,1014,973,14,944,421,1021,647,994,628,976,237,10,422,418,896,247,522,978,993,816,1103,989,1254,12,335,229,17]),
  (scl [70,-13],[839,853,840,1091,971,233,1199,237,10,422,256,247,244,1250,408,976,628,973,1014,1021,421,944,14,1252,1253,11,1003,999,1255,8,897,169,171,12,1117,905]),
  (scl [-233,8,-13],[1256,1096,870,1229,1230,11,1231]),
  (scl [8,-13],[839,853,1091,971,233,840,1256,1096,870,1245,1222,408,835,600,536,498,430,326,1199,237,10,487,902,309,256,244,8,897,1257,1121,1172,1202,1237,1235,1204,16,11,257,1155,15,1122,14,273,1117,415,52,957,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-13],[309,902,487,1256,430,498,536,600,1096,835,870,408,1222,1245,1258,859,1236,16]),
  (scl [225],[1259,234,841,852,9]),
  (scl [-70,-40,76,-51,-47,236,-8],[967,367,649,1096,762,306,18,451]),
  (scl [-62,72,70,-37,64,-51,-47,235,-8],[908,287,861,379,1063,1072,1073,17]),
  (scl [-53,72,70,-37,64,-51,-47,235,-8],[908,991,643,705,707,708,1068,17]),
  (scl [-57,72,70,-141,64,-51,-47,235,-8],[286,435,936,1076,930,1066,17]),
  (scl [-78,61,70,-37,-40,-51,-47,235,234,-8],[908,305,304,378,322,323,1071,1074,1077,1075,1262,1263,1264,16,494,495,626,383,918,1067,17]),
  (scl [-53,70,-37,64,-51,-47,235,-8],[883,1263]),
  (scl [-62,70,-37,64,-51,-47,235,-8],[908,1087,1262]),
  (scl [-54,78,-37,-40,76,-51,74,236,-8],[967,908,709,1070,18]),
  (scl [-57,70,-141,64,-51,-47,235,-8],[481,1264]),
  (scl [-63,78,-40,76,-51,-47,235,236,-8],[967,1261,378,367,283,284,482,533,710,292,1062,17,18,811]),
  (scl [-55,70,-37,64,-51,-47,235,-8],[494,495,626,383,291,918,1067,17]),
  (scl [-60,78,-37,-40,76,-51,74,236],[967,715,431,18]),
  (scl [-56,78,-40,76,-47,236],[967,367,327,1041,18]),
  (scl [61,-37,-40,76,-51,-47,235,234,236,-8],[967,378,1261,1271,908,1269,1267,1266,305,304,367,1265,1268,1270,1272,1273,16,1040,1069,18]),
  (scl [-40,34,76,-51,-47,230,235,234,236,-8],[808,361,310,338,362,378,528,12,908,1261,1266,1274,297,859,631,633,540]),
  (scl [-45,-81,-51,74,236],[967,278,688,330,763,18]),
  (scl [-226,232,-223,-8],[1259,1260,840,1139,11,1122,1088,844,63,60,61,62,58,57,64,1121,1172,1202,14,261,367,15,273,19,278,1276,1117,872,1275]),
  (scl [-61,-176,-144,-81,-51,-47,-8],[921,306,297,544,908,633,920,3]),
  (scl [-37,61,56,55,63,54,53,60,62,59,57,234],[304,305,16]),
  (scl [37,230,35,36,38,34,39,-16,32],[392,12]),
  (scl [-231,76,236,-51,-47,232,-223,-8],[839,853,1260,1179,967,1277,10,515,273,367,361,262,977,856,1106,851,850,847,627,1139,11,310,77,78,70,80,19,558,889,892,1280,382,387,885,908,384,1018,1016,736,24,458,1017,1059,986,859,451,18,274,279,327,1064,678,629,1279,533,835,1062,17]),
  (scl [-45,236,-51,-47,232,-223,-8],[839,853,1260,273,367,361,262,1277,10,1139,11,1124,1276,74,19]),
  (scl [236,-51,-47,232,-223,-8],[1259,839,853,1260,273,360,262,1277,10,239,1139,11,1122,1088,1282,1117,80,1281,19,278]),
  (scl [-236,-47,232,-223,-8],[1259,839,853,1260,361,360,1277,10,239,1139,11,1122,1088,73,79,1124,1117]),
  (scl [-47,232,-223,-8],[1259,839,853,1260,1277,10,239,1139,11,1122,1088,261,360,361,1284,1283,15,72,76,1124,1117]),
  (scl [232,-223,-8],[853,839,840,1260,310,844,1139,11,1277,10,847,850,851,1106,1285,14,264,970,1172,358,1280,72])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [35,-16,42,231,230,-8],[1259,1106,851,850,847,239,1088,310,1124,1280,1117,1019,521]),
  (scl [-228,-223,-8],[1260,853,839,1286,82,59,71,75,1121,10,1287,1060,828,15]),
  (scl [-223,-8],[1260,853,839,310,1286,1288,11,257,987,15,68,86,87,10,847,850,851,1106,848,1280,1287,387,635]),
  (scl [-16,-21,-8],[1259,1260,257,987,15,1289,1123,870,999,1003,1139,333,631,1021,1088,310,239,847,850,851,848,1134,986,985,1117,1125,218,1280]),
  (scl [-33,-21,-8],[1259,839,853,1260,257,987,15,1139,1290,10,203,1289,1123,870,999,1003,333,1088,362,1023,1117]),
  (scl [-39,231,43,42,44],[288,528,1117]),
  (scl [-38,-21,-8],[1259,839,853,1260,257,987,15,1139,1290,10,203,1289,1123,870,999,1003,1088,846,338,511,1117]),
  (scl [-34,-21,-8],[1259,839,853,1260,257,987,15,1139,1290,10,203,1289,1123,870,999,1003,333,1088,872,687,1117]),
  (scl [-37,-21,-8],[1259,839,853,1260,1179,571,1289,1123,419,1139,257,987,15,1290,10,205,19,203,870,999,1003,1088,924,511,1117,825,820,821,822,823,824,24]),
  (scl [-21,-8],[1259,853,839,1260,1289,1123,870,1021,1088,310,257,987,1139,1003,999,15,1290,10,202,203,1291,1292,1293,1294,1295,12,359,873,1117]),
  (scl [-35,42,-8],[1259,840,1260,853,839,1296,11,1289,1123,870,333,631,1014,1088,844,361,1022,1104,828,946,14,15,191,212,10,1117,983]),
  (scl [-45,230,35,-8],[1289,1123,870,1021,333,310,288,511,687,1023,846,924,12]),
  (scl [-43,-226,-228],[1260,468,563,1122,15,191]),
  (scl [-51,-143,-141,-40,-8],[1179,1289,1123,870,333,631,541,669,552,553,551,750,751,24]),
  (scl [233,51,-226,-8],[840,1260,1289,1123,870,1296,829,11,1014,844,1202,15,261,506,14,19,193]),
  (scl [231,230,42,-8],[853,839,1260,840,1259,1297,1298,1296,11,1289,1123,870,333,631,1096,1021,1014,1103,1088,310,844,1287,10,1299,1292,1117,338,362,872,378,12,908,633,787,539,540,991,1300,1301,191,195,14,807,797,780,17]),
  (scl [-64,-47,238,-143,-141,85,-2],[1092,870,538,788,789,790,791,792,1093,1094,1095,1011,20]),
  (scl [-65,-47,-141,-8],[1179,1289,1123,870,333,631,783,781,784,786,782,785,24]),
  (scl [-69,-141,-51,-8],[1179,1289,1123,333,870,945,633,631,746,744,748,747,743,745,24]),
  (scl [-141,-51,-231,-8],[853,839,1260,840,1259,1289,1123,1092,412,1296,11,870,333,631,1096,1014,1103,844,945,787,633,1305,555,10,183,186,189,14,807,797,780,1303,1304,17]),
  (scl [-51,79,-231,230,35,-8],[1260,853,839,1289,1123,870,1296,829,11,333,631,1021,310,1306,908,544,19,188,10,847,850,851,1280]),
  (scl [233,-231,230,35,-8],[840,1260,1289,1123,870,1296,829,11,1014,844,1202,1307,15,261,506,14,19,213]),
  (scl [230,42,-8],[1260,840,853,839,1297,1296,11,1289,1123,870,1021,1014,310,844,1302,1308,212,184,14,10,847,850,851,984,1280,1304,908]),
  (scl [-231,-230,-8],[1260,853,839,840,1289,1123,870,1296,829,11,333,631,1014,844,175,207,208,209,10,14,1202,986,261,19,15,1278]),
  (scl [-16,43,42,-8],[1259,1309,1310,1289,1123,870,1088,239,983,1117]),
  (scl [232,233,42,-8],[1259,840,853,839,1260,1202,1309,1310,1289,1123,870,1296,829,11,333,631,1014,1088,844,1122,14,261,367,15,1311,10,181,180,19,1276,544,1117,908,633,1300]),
  (scl [233,42,-8],[1260,853,839,1309,1289,1123,870,1296,829,11,1202,1312,176,211,10,19,1311,506,468,15]),
  (scl [42,-8],[1260,853,839,1296,11,1309,1313,210,177,1122,10,1311])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-8],[840,853,839,1260,844,1289,1123,870,1014,1296,11,1314,360,1013,1121,14,10,191]),
  (scl [-226,-232,-42],[1260,1091,971,1315,233,1121,191,133,11,8,1001]),
  (scl [-232,-42],[853,839,1091,971,233,1260,1315,1121,1316,10,255,8,155,148,1132,11]),
  (scl [-16,-42],[1091,971,1315,233,840,1260,967,1317,1121,671,360,255,890,977,1137,267,269,855,8,636,856,11,151,14,150,19,832,278,18]),
  (scl [-228,-42],[839,853,1260,1091,971,1315,233,840,1020,995,232,967,1318,10,1317,1121,671,360,60,196,124,197,8,336,1105,14,514,1014,832,870,7,996,18,278,476,508,19]),
  (scl [-42],[853,839,840,1091,971,1315,233,1260,1020,995,232,360,1121,1317,1318,10,1319,11,1003,365,1001,1116,870,14,8,1007,29,7]),
  (scl [-4,-21,232],[840,876,1007,1010,14]),
  (scl [-142,47,232],[840,973,1014,14]),
  (scl [-233,-21,-226,232],[232,995,1020,1260,1091,971,1315,233,1320,840,1116,1321,876,1322,870,7,1122,67,29,66,8,314,526,550,1000,1099,1105,1117,14,319,874,964,469,1008,12]),
  (scl [-32,242,-49,-51,-21],[938,386,886,887,888,23]),
  (scl [-21,-226,232],[1020,995,232,840,1091,971,1315,233,1260,1320,1122,257,876,1137,1116,1321,1322,870,7,1323,1172,15,14,1104,818,1110,354,530,879,8,27,30,26,1117,338,362,872,1324,12,877,878]),
  (scl [-49,2,-228,-226],[1020,995,232,1091,971,1315,233,1260,1010,1102,1105,7,8,25]),
  (scl [47,-226,232],[840,1260,1091,971,1315,233,1020,995,232,967,1325,11,1322,870,1326,14,514,660,832,1172,60,196,124,197,8,336,7,996,18,278,476,508,19]),
  (scl [-233,-3,-9,-47,-228,-226,43],[1260,1320,1099,1000,550,526,314,808,361,262,177,184,196,197,1117,319,874,12,1184,278,476,19]),
  (scl [-237,-3,-9,-47,-228,-226,43],[1260,1320,1099,1000,550,526,314,808,361,181,188,1117,319,874,12,865,428,547,866,868,830,1085,6]),
  (scl [-37,-3,-9,-47,-228,-226,43],[1260,1320,262,261,1328,15,273,1329,19,278,1000,550,428,1184,187,1117,865,866,867,868,830,1085,6]),
  (scl [-44,230,37,-9,-47],[1099,526,314,808,361,319,874,12]),
  (scl [-38,56,234,59,-81,-51,55,57,-3,-9],[546,283,347,869,863,1009,531,1109,1098,16]),
  (scl [230,-3,-9,-47,-228,-226,43],[1320,1260,967,1330,343,316,262,261,1328,15,273,1329,19,278,546,495,283,800,1047,996,347,869,1099,1000,550,526,863,314,808,367,361,1331,1117,185,187,18,327,1332,12,289,949,1101,1100,16]),
  (scl [-3,-9,-47,-228,-226,43],[1260,1320,967,1000,550,863,367,262,261,869,347,546,996,1047,800,283,495,1328,15,273,1329,19,278,1330,343,316,1333,175,178,180,1117,18,1084,317,327,1082,1083,16]),
  (scl [-44,37,68,70,66,67,69,72,71,-9,-47,-228,-226],[1260,532,881,1331,17,179]),
  (scl [37,-2,-9,-47,-228,-226,43],[1320,1260,870,797,1096,805,807,749,871,1103,1334,834,1099,1000,550,532,526,314,808,361,1335,1117,175,186,17,499,1097,12]),
  (scl [-231,-37,80,-183,-2,79,50,-228,-226],[1260,870,184,188,15,19,543]),
  (scl [-9,223,-47,21,-226,43],[1020,995,232,1320,1260,262,261,11,318,336,532,550,1000,1334,7,834,870,1103,871,749,807,805,1096,829,797,1336,1337,1117,875,881,689,17,19,199]),
  (scl [-44,-2,-37,-81,-47],[1259,870,875,545,689,631,817]),
  (scl [-53,-40,-77,68,70,67,72,-37,235,-47],[378,1038,705,1039,707,17]),
  (scl [-2,-37,-81,-51,231,236,235,234,-47,43],[967,1320,305,304,367,1276,278,870,943,1103,807,566,1096,797,18,1339,1117,1273,1272,709,710,1040,1042,1043,1046,1340,16,631,633,527,540]),
  (scl [-37,3,-81,-51,231,236,235,234,223,-47,43],[1020,995,232,1320,967,367,1276,278,304,305,924,1341,7,988,352,1117,290,315,353,875,881,1056,325,1049,1051,1054,1053,397,18,321,322,1050,1052,1057,16,287,379,1055,1090,17])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-4,37,45,231,230,-47,43],[1320,808,361,988,684,813,1117,319,348,874,12]),
  (scl [-33,-41,-2,-81,119,242,-47],[870,1015,921,516,1035,1036,1034,1037,23]),
  (scl [-44,-77,-2,37,-81,-51,230,234,242,-47],[529,870,544,631,938,808,361,319,874,875,1089,1081,397,1344,12,374,386,1024,1027,1028,1030,1031,1029,1032,16,1025,1026,23]),
  (scl [3,-81,-51,231,236,235,230,234,242,223,-47,43],[1020,995,232,967,1320,367,1276,278,808,361,1342,1343,7,870,943,566,544,18,631,529,1345,1117,338,362,872,1273,710,1040,1042,1043,715,12,374,1030,1044,1045,717,16]),
  (scl [44,37,32,45,231,230,-47,43],[1320,808,361,1292,1117,338,362,872,12]),
  (scl [223,-47,21,-226,43],[1091,971,1315,233,1260,808,367,361,262,261,11,1338,8,129,125,121,126,124,127,122,128,15,273,19,278,1276,1346,523,1184,1347,319,348,874,518,12]),
  (scl [-226,232],[1260,1091,971,1315,233,1320,967,1122,1325,11,1327,261,262,367,1348,60,63,58,57,64,25,15,8,273,550,1000,19,1117,278,1331,865,1078,1080,1079,18]),
  (scl [-142,-81,-33,232],[840,839,853,1320,1315,1349,10,264,890,636,14,556,1015,921]),
  (scl [-231,-81,-37,232],[233,1315,971,1091,840,1320,839,853,1260,1020,995,232,1349,10,387,1350,870,278,264,890,636,14,1137,11,255,8,615,32,145,7,1184]),
  (scl [-81,-37,232],[233,1315,971,1091,840,839,853,1320,967,1020,995,232,1260,1349,10,387,264,890,636,14,367,1137,11,977,856,875,255,8,615,239,1122,278,1350,870,1351,1117,1005,688,330,428,18,7,35]),
  (scl [-223,81,232],[233,1315,971,1091,840,839,853,1320,1260,1349,10,264,890,636,14,262,261,1137,11,255,8,34,36,15,19,273]),
  (scl [-231,81,232],[233,1315,971,1091,840,839,853,1320,1260,1349,10,264,890,636,14,262,261,1137,11,255,8,143,146,15,19,273]),
  (scl [-37,232],[839,853,1320,1020,995,232,1349,10,890,875,615,239,1122,1352,1353,1354,1117,1005,983,428,870,7]),
  (scl [81,232],[233,1315,971,1091,840,839,853,1320,1020,995,232,1260,1355,1349,10,264,890,636,14,808,361,262,261,1137,11,875,255,8,615,239,1122,1353,1354,1117,1292,983,870,7,523,524,980,1280,139,141,15,19,273]),
  (scl [231,232],[233,1315,971,1091,840,839,853,1320,967,1260,1020,995,232,1356,278,1355,1349,10,264,890,636,14,808,367,361,1137,11,977,856,875,255,8,615,239,1122,1117,1292,688,983,330,870,18,35,140,7,523,524,980,1280]),
  (scl [-3,232],[840,1320,1260,839,853,233,1315,971,1091,1349,10,255,8,1137,11,1357,137,1355,264,890,636,14,808,361,523,980,981,982,1280]),
  (scl [232],[853,839,1320,1091,971,1315,233,840,1260,1020,995,232,967,1349,10,255,890,977,615,1137,264,8,636,856,11,14,261,361,367,808,1355,1356,278,892,1357,32,137,143,144,145,15,1358,7,870,566,544,554,555,984,18,631,935,941,534,992,533,535,529,1280,374,630,1061,1030,557,16]),
  (scl [231,45,-16],[233,971,1091,1315,1320,1359,1260,890,875,255,8,239,1132,1117,11,468,563,148,15]),
  (scl [-16,-142],[1091,971,1315,233,1260,1359,255,555,983,8,1360,155,142,11,257,388,15]),
  (scl [-231,-142],[839,853,1359,1260,1361,10,183,203,11,257,603,15]),
  (scl [-21,-142,37],[839,853,1359,1260,1091,971,1315,233,1320,1362,1361,10,1021,257,999,603,15,133,202,8,314,526,550,1000,1099,1117,319,874,469,12]),
  (scl [-2,37],[853,839,1359,1260,1091,971,1315,233,1320,870,1361,10,1362,1363,11,829,123,1299,191,193,8,1202,19,506,1118,15]),
  (scl [-226,-228,231,37],[1260,1359,1091,971,1315,233,1320,1364,59,176,123,1299,8,1120,314,526,1000,1099,1117,319,874,875,964,12,549]),
  (scl [-228,231,37],[853,839,1091,971,1315,233,1260,1359,1020,995,232,1364,1365,10,255,615,1360,8,288,562,148,33,138,7,523,524,980,1280,1104,828,15]),
  (scl [-224,-21,231,2],[1315,839,853,1260,1359,1020,995,232,1320,1132,10,571,257,28,133,135,134,15,273,898,468,638,1012,19,7,1276,988,353,1117]),
  (scl [231,37],[853,839,1091,971,1315,233,1359,1260,1020,995,232,1320,1364,1366,11,257,1132,10,1367,8,314,336,526,550,1000,1099,1110,15,202,68,7,998,1117,319,874,964,469,12]),
  (scl [-226,-21,-231],[1359,1260,1091,971,1315,233,257,131,203,8,15,1110]),
  (scl [-21,37],[853,839,1091,971,1315,233,1260,1359,1020,995,232,1368,1364,257,1369,10,255,615,8,38,155,7,15,898])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-228,-231],[839,853,233,1315,971,1091,1359,1260,142,183,8,10,255]),
  (scl [37],[1368,1370,11,1371]),
  (scl [-16,-228],[1091,971,1315,233,1359,1260,1372,1020,995,232,1371,255,615,1361,1360,8,870,1005,33,428,7]),
  (scl [-51,-3,-228],[1372,839,853,1359,1260,233,1315,971,1091,1320,967,1371,1373,10,123,8,550,1299,1000,1117,875,549,865,428,868,1108,1047,996,191,1202,193,192,273,1012,19,18,278]),
  (scl [-3,-228],[839,853,1359,1260,233,1315,971,1091,1320,1371,1373,10,123,8,550,1299,1000,1117,191,1202,193,546,1374,15,857,568,19]),
  (scl [-50,-228],[232,233,1315,971,1091,839,853,1260,1359,995,1020,1373,10,59,123,8,336,1375,7,870,191,1202,193,857,506,19]),
  (scl [-228],[853,839,1359,1260,1091,971,1315,233,1320,1372,1020,995,232,1371,1373,10,59,123,1299,191,193,8,1202,336,550,1000,1117,865,1375,7,870,1376,15,273,542,19]),
  (scl [21],[1377,11]),
  (scl [-50],[1378,257]),
  (scl [-79],[1378,571]),
  (scl [-51],[1372,1091,971,1315,233,1378,1020,995,232,1260,1359,898,603,1110,1107,870,8,351,1367,7,38]),
  (scl [233],[1381,1379,15]),
  (scl [-237],[1382,1260,1378,1359,1315,853,839,219,205,1132,10]),
  (scl [-4,2],[1091,971,1315,233,853,839,1378,1382,1260,336,615,8,10,1367,132]),
  (scl [-223],[1382,853,839,1260,1378,1359,1315,68,87,10,1132]),
  (scl [2,3],[1020,995,1385,232,1384,7]),
  (scl [-80],[1372,853,839,1359,1382,1260,1091,971,1315,233,1320,1378,958,819,428,1386,870,1103,989,1096,1361,1362,999,10,133,204,8,532,550,1000,834,749,1117,875,881,634,17]),
  (scl [81],[1387,1383,1380,19]),
  (scl [-2],[1388,1378,419]),
  (scl [-163],[1388,1378,815]),
  (scl [3],[1389,1386]),
  ([],[1390,1391,1372,428])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL00011
namespace FLTrial.K9RefinedL00011
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,4,5,6,7,9,10] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨156,-1⟩,⟨155,-2⟩],
  .ray [0,2,3,4,5,6,7,9,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨156,-1⟩,⟨175,-1⟩],
  .ray [0,2,3,4,5,6,8,10,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨157,-2⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,3,4,5,6,7,9,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨156,-1⟩,⟨201,-2⟩],
  .ray [0,2,3,4,5,6,8,10,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨157,-2⟩,⟨176,-2⟩,⟨201,-2⟩],
  .ray [0,3,4,5,6,7,8,11,12] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨165,-1⟩,⟨207,-1⟩,⟨206,-3⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,2,3,5],
  .capacity [0,1,2,3,7],
  .capacity [0,1,2,3,8],
  .capacity [0,1,2,3,9],
  .capacity [0,1,2,3,10],
  .capacity [0,1,2,3,19],
  .capacity [0,1,2,3,20],
  .capacity [0,1,2,5,8]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,2,5,9],
  .capacity [0,1,2,5,10],
  .capacity [0,1,2,5,13],
  .capacity [0,1,2,5,14],
  .capacity [0,1,2,5,20],
  .capacity [0,1,2,8,9],
  .capacity [0,1,2,9,10],
  .capacity [0,1,2,10,14],
  .capacity [0,1,3,5,7],
  .capacity [0,1,3,5,8],
  .capacity [0,1,3,5,9],
  .capacity [0,1,3,5,10],
  .capacity [0,1,3,7,9],
  .capacity [0,1,3,7,10],
  .capacity [0,1,3,8,9],
  .capacity [0,1,3,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,1,3,8,11],
  .capacity [0,1,3,8,12],
  .capacity [0,1,3,8,13],
  .capacity [0,1,3,8,14],
  .capacity [0,1,3,9,10],
  .capacity [0,1,3,10,12],
  .capacity [0,1,3,10,14],
  .capacity [0,1,3,10,20],
  .capacity [0,2,3,5,7],
  .capacity [0,2,3,5,8],
  .capacity [0,2,3,5,9],
  .capacity [0,2,3,5,10],
  .capacity [0,2,3,5,11],
  .capacity [0,2,3,5,12],
  .capacity [0,2,3,5,13],
  .capacity [0,2,3,5,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,2,3,5,20],
  .capacity [0,2,3,7,10],
  .capacity [0,2,3,8,10],
  .capacity [0,2,3,9,10],
  .capacity [0,2,3,10,20],
  .capacity [0,2,5,7,8],
  .capacity [0,2,5,7,9],
  .capacity [0,2,5,7,10],
  .capacity [0,2,5,7,13],
  .capacity [0,2,5,7,14],
  .capacity [0,2,5,8,9],
  .capacity [0,2,5,8,10],
  .capacity [0,2,5,8,11],
  .capacity [0,2,5,8,12],
  .capacity [0,2,5,8,13],
  .capacity [0,2,5,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,2,5,8,20],
  .capacity [0,2,5,9,10],
  .capacity [0,2,5,9,20],
  .capacity [0,2,5,10,20],
  .capacity [0,2,5,14,20],
  .capacity [0,2,7,9,10],
  .capacity [0,2,8,9,10],
  .capacity [0,3,5,7,9],
  .capacity [0,3,5,7,10],
  .capacity [0,3,5,7,11],
  .capacity [0,3,5,7,12],
  .capacity [0,3,5,7,13],
  .capacity [0,3,5,7,14],
  .capacity [0,3,5,9,10],
  .capacity [0,3,5,9,11],
  .capacity [0,3,5,9,12]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,3,5,9,13],
  .capacity [0,3,5,9,14],
  .capacity [0,3,5,9,16],
  .capacity [0,3,5,9,20],
  .capacity [0,3,5,10,11],
  .capacity [0,3,5,10,12],
  .capacity [0,3,5,10,13],
  .capacity [0,3,5,10,14],
  .capacity [0,3,5,10,20],
  .capacity [0,3,5,11,12],
  .capacity [0,3,5,11,13],
  .capacity [0,3,5,11,14],
  .capacity [0,3,5,12,14],
  .capacity [0,3,5,13,14],
  .capacity [0,3,5,14,16],
  .capacity [0,3,7,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [0,3,8,14,20],
  .capacity [0,3,9,10,11],
  .capacity [0,3,9,10,12],
  .capacity [0,3,9,10,13],
  .capacity [0,3,9,10,14],
  .capacity [0,3,11,14,20],
  .capacity [0,3,13,14,20],
  .capacity [0,9,10,14,20],
  .capacity [1,2,3,5,7],
  .capacity [1,2,3,5,8],
  .capacity [1,2,3,5,9],
  .capacity [1,2,3,5,10],
  .capacity [1,2,3,5,11],
  .capacity [1,2,3,5,12],
  .capacity [1,2,3,5,13],
  .capacity [1,2,3,5,14]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,2,3,5,19],
  .capacity [1,2,3,5,20],
  .capacity [1,2,3,8,9],
  .capacity [1,2,3,8,10],
  .capacity [1,2,3,9,10],
  .capacity [1,2,3,9,13],
  .capacity [1,2,3,9,14],
  .capacity [1,2,3,10,20],
  .capacity [1,2,5,7,8],
  .capacity [1,2,5,7,9],
  .capacity [1,2,5,7,10],
  .capacity [1,2,5,7,13],
  .capacity [1,2,5,7,14],
  .capacity [1,2,5,8,9],
  .capacity [1,2,5,8,10],
  .capacity [1,2,5,8,11]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,2,5,8,13],
  .capacity [1,2,5,8,14],
  .capacity [1,2,5,8,20],
  .capacity [1,2,5,9,10],
  .capacity [1,2,5,9,20],
  .capacity [1,2,5,10,13],
  .capacity [1,2,5,10,14],
  .capacity [1,2,5,10,20],
  .capacity [1,2,5,14,20],
  .capacity [1,2,7,9,10],
  .capacity [1,2,8,9,10],
  .capacity [1,3,5,7,8],
  .capacity [1,3,5,7,9],
  .capacity [1,3,5,7,10],
  .capacity [1,3,5,7,13],
  .capacity [1,3,5,8,9]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [1,3,5,8,10],
  .capacity [1,3,5,8,13],
  .capacity [1,3,5,8,14],
  .capacity [1,3,5,8,20],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,9,20],
  .capacity [1,3,5,14,20],
  .capacity [1,3,7,9,10],
  .capacity [1,3,7,10,20],
  .capacity [1,3,8,9,10],
  .capacity [1,3,8,10,20],
  .capacity [1,3,9,10,12],
  .capacity [1,3,9,10,20],
  .capacity [2,3,5,7,8],
  .capacity [2,3,5,7,9]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,3,5,7,10],
  .capacity [2,3,5,7,11],
  .capacity [2,3,5,7,12],
  .capacity [2,3,5,7,13],
  .capacity [2,3,5,7,14],
  .capacity [2,3,5,7,20],
  .capacity [2,3,5,8,9],
  .capacity [2,3,5,8,10],
  .capacity [2,3,5,8,11],
  .capacity [2,3,5,8,12],
  .capacity [2,3,5,8,13],
  .capacity [2,3,5,8,14],
  .capacity [2,3,5,8,15],
  .capacity [2,3,5,8,20],
  .capacity [2,3,5,9,10],
  .capacity [2,3,5,9,13]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,9,20],
  .capacity [2,3,5,10,12],
  .capacity [2,3,5,10,13],
  .capacity [2,3,5,10,14],
  .capacity [2,3,5,10,20],
  .capacity [2,3,5,12,14],
  .capacity [2,3,5,12,20],
  .capacity [2,3,5,14,20],
  .capacity [2,3,7,9,10],
  .capacity [2,3,8,9,10],
  .capacity [2,3,9,10,12],
  .capacity [2,3,9,10,14],
  .capacity [2,3,9,10,20],
  .capacity [2,5,7,8,9],
  .capacity [2,5,7,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [2,5,7,8,14],
  .capacity [2,5,7,9,10],
  .capacity [2,5,7,9,14],
  .capacity [2,5,8,9,10],
  .capacity [2,5,8,9,14],
  .capacity [2,5,8,9,20],
  .capacity [2,5,8,10,20],
  .capacity [2,5,8,14,20],
  .capacity [2,5,9,10,20],
  .capacity [2,7,8,9,10],
  .capacity [2,8,9,10,14],
  .capacity [3,5,7,9,10],
  .capacity [3,5,7,9,14],
  .capacity [3,5,7,10,14],
  .capacity [3,5,7,12,14],
  .capacity [3,5,7,14,19]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [3,5,7,14,20],
  .capacity [3,5,9,10,14],
  .capacity [3,5,9,10,17],
  .capacity [3,5,9,10,20],
  .capacity [3,7,9,10,12],
  .capacity [3,7,9,10,20],
  .capacity [3,9,10,12,20]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [-1,-7,-12,19,28]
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

end FLTrial.K9RefinedL00011

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL00011_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00011_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00011_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00011_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00011_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL00011 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7 ∧ a 1 + a 4 = a 2 + a 3)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hb
  apply FLTrial.K9RefinedL00011.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,false), (19,true), (28,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL00011_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL00011_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL00011_12 a h0).1 h))
  · exact (br_K9RefinedL00011_19 a h0).2 c3
  · exact (br_K9RefinedL00011_28 a h0).2 c4

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1_H4_R1.H2 := FLTrial.Step.S9_K9RefinedL00011
