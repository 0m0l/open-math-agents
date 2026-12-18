import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1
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
namespace FLTrial.K9L000010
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
  scl [-141,-142,-143,-144,-157,-156,-155],
  scl [-127,-160,-159,-158,-177,-176,-175],
  scl [-141,-142,-143,-144,-157,-156,-201],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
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
  scl [240,102,103,104,105],
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120]
]
noncomputable def baseTableC1 : List Clause := [
  scl [243,121,122,123,124,125,126],
  scl [-223,-224,-225,-227,-228],
  scl [-223,-224,-225,-228,-229],
  scl [-223,-224,-225,-228,-230],
  scl [-223,-224,-225,-228,-231],
  scl [-223,-224,-225,-228,-232],
  scl [-223,-224,-225,-228,-233],
  scl [-223,-224,-225,-228,-234],
  scl [-223,-224,-225,-228,-237],
  scl [-223,-224,-225,-228,-240],
  scl [-223,-224,-225,-228,-243],
  scl [-223,-225,-227,-228,-229],
  scl [-223,-225,-227,-228,-230],
  scl [-223,-225,-227,-228,-231],
  scl [-223,-225,-227,-228,-232],
  scl [-223,-225,-227,-228,-233],
  scl [-223,-225,-227,-228,-234],
  scl [-223,-225,-227,-228,-235],
  scl [-223,-225,-227,-228,-236],
  scl [-223,-225,-227,-228,-237]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-225,-227,-228,-240],
  scl [-223,-225,-227,-228,-242],
  scl [-223,-225,-228,-229,-230],
  scl [-223,-225,-228,-229,-231],
  scl [-223,-225,-228,-229,-232],
  scl [-223,-225,-228,-229,-233],
  scl [-223,-225,-228,-229,-234],
  scl [-223,-225,-228,-229,-237],
  scl [-223,-225,-228,-230,-231],
  scl [-223,-225,-228,-230,-232],
  scl [-223,-225,-228,-230,-233],
  scl [-223,-225,-228,-230,-237],
  scl [-223,-225,-228,-231,-232],
  scl [-223,-225,-228,-231,-233],
  scl [-223,-225,-228,-231,-243],
  scl [-223,-225,-228,-232,-233],
  scl [-223,-225,-228,-232,-234],
  scl [-223,-225,-228,-232,-237],
  scl [-223,-225,-228,-232,-240],
  scl [-223,-225,-228,-232,-243]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-225,-228,-233,-234],
  scl [-223,-225,-228,-233,-235],
  scl [-223,-225,-228,-233,-236],
  scl [-223,-225,-228,-233,-237],
  scl [-223,-225,-228,-233,-243],
  scl [-223,-225,-228,-234,-237],
  scl [-223,-225,-228,-235,-237],
  scl [-223,-225,-228,-236,-237],
  scl [-223,-225,-228,-237,-243],
  scl [-223,-225,-228,-240,-243],
  scl [-223,-228,-240,-242,-243],
  scl [-224,-225,-227,-228,-229],
  scl [-224,-225,-227,-228,-230],
  scl [-224,-225,-227,-228,-231],
  scl [-224,-225,-227,-228,-232],
  scl [-224,-225,-227,-228,-233],
  scl [-224,-225,-227,-228,-234],
  scl [-224,-225,-227,-228,-236],
  scl [-224,-225,-227,-228,-237],
  scl [-224,-225,-227,-228,-242]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-224,-225,-227,-228,-243],
  scl [-224,-225,-228,-229,-232],
  scl [-224,-225,-228,-229,-233],
  scl [-224,-225,-228,-229,-237],
  scl [-224,-225,-228,-230,-232],
  scl [-224,-225,-228,-230,-233],
  scl [-224,-225,-228,-230,-234],
  scl [-224,-225,-228,-230,-237],
  scl [-224,-225,-228,-230,-240],
  scl [-224,-225,-228,-230,-241],
  scl [-224,-225,-228,-230,-242],
  scl [-224,-225,-228,-231,-232],
  scl [-224,-225,-228,-231,-233],
  scl [-224,-225,-228,-231,-240],
  scl [-224,-225,-228,-231,-243],
  scl [-224,-225,-228,-232,-233],
  scl [-224,-225,-228,-232,-234],
  scl [-224,-225,-228,-232,-237],
  scl [-224,-225,-228,-232,-240],
  scl [-224,-225,-228,-232,-242]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-224,-225,-228,-232,-243],
  scl [-224,-225,-228,-233,-234],
  scl [-224,-225,-228,-233,-235],
  scl [-224,-225,-228,-233,-236],
  scl [-224,-225,-228,-233,-237],
  scl [-224,-225,-228,-233,-240],
  scl [-224,-225,-228,-233,-242],
  scl [-224,-225,-228,-233,-243],
  scl [-224,-225,-228,-234,-240],
  scl [-224,-225,-228,-234,-241],
  scl [-224,-225,-228,-237,-240],
  scl [-224,-225,-228,-237,-242],
  scl [-224,-225,-228,-237,-243],
  scl [-224,-225,-228,-241,-243],
  scl [-224,-225,-240,-242,-243],
  scl [-225,-227,-228,-229,-230],
  scl [-225,-227,-228,-229,-231],
  scl [-225,-227,-228,-229,-232],
  scl [-225,-227,-228,-229,-233],
  scl [-225,-227,-228,-229,-237]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-225,-227,-228,-229,-240],
  scl [-225,-227,-228,-230,-231],
  scl [-225,-227,-228,-230,-232],
  scl [-225,-227,-228,-230,-233],
  scl [-225,-227,-228,-230,-235],
  scl [-225,-227,-228,-230,-236],
  scl [-225,-227,-228,-230,-237],
  scl [-225,-227,-228,-230,-240],
  scl [-225,-227,-228,-230,-243],
  scl [-225,-227,-228,-231,-232],
  scl [-225,-227,-228,-231,-233],
  scl [-225,-227,-228,-231,-237],
  scl [-225,-227,-228,-231,-242],
  scl [-225,-227,-228,-231,-243],
  scl [-225,-227,-228,-232,-233],
  scl [-225,-227,-228,-232,-237],
  scl [-225,-227,-228,-232,-240],
  scl [-225,-227,-228,-232,-242],
  scl [-225,-227,-228,-232,-243],
  scl [-225,-227,-228,-233,-235]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-225,-227,-228,-233,-236],
  scl [-225,-227,-228,-233,-237],
  scl [-225,-227,-228,-233,-240],
  scl [-225,-227,-228,-233,-242],
  scl [-225,-227,-228,-233,-243],
  scl [-225,-227,-228,-237,-242],
  scl [-225,-227,-228,-237,-243],
  scl [-225,-227,-240,-242,-243],
  scl [-225,-228,-229,-230,-232],
  scl [-225,-228,-229,-230,-233],
  scl [-225,-228,-229,-230,-237],
  scl [-225,-228,-229,-232,-233],
  scl [-225,-228,-229,-232,-237],
  scl [-225,-228,-229,-232,-240],
  scl [-225,-228,-229,-233,-237],
  scl [-225,-228,-229,-233,-240],
  scl [-225,-228,-229,-233,-242],
  scl [-225,-228,-229,-237,-240],
  scl [-225,-228,-229,-237,-243],
  scl [-225,-228,-230,-231,-237]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-225,-228,-230,-232,-233],
  scl [-225,-228,-230,-232,-237],
  scl [-225,-228,-230,-232,-240],
  scl [-225,-228,-230,-233,-237],
  scl [-225,-228,-230,-233,-240],
  scl [-225,-228,-230,-233,-243],
  scl [-225,-228,-230,-234,-243],
  scl [-225,-228,-230,-237,-240],
  scl [-225,-228,-230,-237,-243],
  scl [-225,-228,-230,-242,-243],
  scl [-225,-228,-231,-232,-233],
  scl [-225,-228,-231,-232,-237],
  scl [-225,-228,-231,-232,-240],
  scl [-225,-228,-231,-232,-243],
  scl [-225,-228,-231,-233,-240],
  scl [-225,-228,-231,-236,-240],
  scl [-225,-228,-231,-237,-243],
  scl [-225,-228,-232,-233,-235],
  scl [-225,-228,-232,-233,-237],
  scl [-225,-228,-232,-233,-240]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-225,-228,-232,-233,-242],
  scl [-225,-228,-232,-233,-243],
  scl [-225,-228,-232,-237,-243],
  scl [-225,-228,-233,-235,-236],
  scl [-225,-228,-233,-236,-237],
  scl [-225,-228,-233,-236,-240],
  scl [-225,-228,-233,-236,-243],
  scl [-225,-228,-233,-237,-243],
  scl [-225,-228,-237,-240,-243],
  scl [-225,-228,-241,-242,-243],
  scl [-225,-232,-237,-242,-243],
  scl [-228,-231,-232,-240,-242],
  scl [-1],
  scl [-7],
  scl [-12],
  scl [-19],
  scl [16],
  scl [-21]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,29,16], ⟨0, 0, [(16,-1),(29,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩),
  (scl [23,8], ⟨0, 0, [(8,-1),(23,1)]⟩),
  (scl [22,8], ⟨0, 0, [(8,-1),(22,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [39,25,8], ⟨0, 0, [(8,-1),(25,1),(39,1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,1),(34,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩),
  (scl [32,24,16], ⟨0, 0, [(24,-1),(32,1)]⟩),
  (scl [38,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(38,1)]⟩),
  (scl [16,9], ⟨0, 0, [(9,-1),(16,1)]⟩),
  (scl [16,14], ⟨0, 0, [(14,-1),(16,1)]⟩),
  (scl [51,127,20], ⟨0, 0, [(20,-1),(51,-1),(127,1)]⟩),
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [46,25,8], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [35,30,20], ⟨0, 0, [(20,-1),(30,1),(35,1)]⟩),
  (scl [49,26,8], ⟨0, 0, [(8,1),(26,-1),(49,-1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [74,81,45,16], ⟨0, 0, [(45,1),(74,1),(81,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [76,68,16], ⟨0, 0, [(68,1),(76,-1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [72,75,51,16], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [54,34], ⟨0, 0, [(34,-1),(54,1)]⟩),
  (scl [52,29], ⟨0, 0, [(29,1),(52,1)]⟩),
  (scl [58,29], ⟨0, 0, [(29,1),(58,-1)]⟩),
  (scl [72,51,56], ⟨0, 0, [(51,-1),(56,1),(72,-1)]⟩),
  (scl [63,51,67], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩),
  (scl [61,28,8,-144], ⟨144, 1, [(8,2),(28,1),(61,1)]⟩),
  (scl [61,-2,8], ⟨2, 1, [(8,1),(61,1)]⟩),
  (scl [61,28,8,-142], ⟨142, 1, [(8,1),(28,1),(61,1)]⟩),
  (scl [72,57,51,141], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [70,25,8], ⟨0, 0, [(8,1),(25,-1),(70,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [144,8,-142], ⟨142, 1, [(8,-1),(144,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩),
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [65,25,8], ⟨0, 0, [(25,-1),(65,1)]⟩),
  (scl [16,10], ⟨0, 0, [(10,-1),(16,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [49,25,8], ⟨0, 0, [(8,1),(25,-1),(49,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [60,78,37], ⟨0, 0, [(37,-1),(60,1),(78,-1)]⟩),
  (scl [69,25,8], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩),
  (scl [81,102,37,8], ⟨0, 0, [(8,-1),(81,1),(102,1)]⟩),
  (scl [81,103,37,8], ⟨0, 0, [(81,1),(103,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [16,15], ⟨0, 0, [(15,-1),(16,1)]⟩),
  (scl [3,8], ⟨0, 0, [(3,-1),(8,1)]⟩),
  (scl [-61,2,8], ⟨61, 1, [(2,1),(8,-1)]⟩),
  (scl [78,-49,2,37,8], ⟨49, 1, [(2,-1),(8,1),(37,1),(78,1)]⟩),
  (scl [78,-70,24,8], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩),
  (scl [2,28,-142], ⟨142, 1, [(2,1),(28,1)]⟩),
  (scl [66,2,26], ⟨0, 0, [(26,-1),(66,1)]⟩),
  (scl [67,2,26], ⟨0, 0, [(2,1),(26,-1),(67,-1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [65,2,39,8], ⟨0, 0, [(8,-1),(39,1),(65,1)]⟩),
  (scl [69,2,39,8], ⟨0, 0, [(39,1),(69,-1)]⟩),
  (scl [70,2,39,8], ⟨0, 0, [(39,1),(70,-1)]⟩),
  (scl [70,26,8], ⟨0, 0, [(8,1),(26,-1),(70,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [51,102,2], ⟨0, 0, [(2,-1),(51,1),(102,1)]⟩),
  (scl [51,103,2], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [2,36,24], ⟨0, 0, [(2,-1),(24,1),(36,1)]⟩),
  (scl [51,26,8], ⟨0, 0, [(8,1),(26,-1),(51,-1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [2,22], ⟨0, 0, [(2,-1),(22,1)]⟩),
  (scl [2,37,23], ⟨0, 0, [(2,-1),(23,1),(37,1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [-72,2,37,25], ⟨72, 1, [(2,1),(25,-1),(37,-1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [32,30], ⟨0, 0, [(30,1),(32,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [61,78,49,32], ⟨0, 0, [(32,1),(49,1),(61,1),(78,-1)]⟩),
  (scl [52,32], ⟨0, 0, [(32,-1),(52,1)]⟩),
  (scl [115,49,32], ⟨0, 0, [(32,1),(49,1),(115,-1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [32,23], ⟨0, 0, [(23,-1),(32,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (scl [33,26,20], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [44,35,20], ⟨0, 0, [(20,1),(35,-1),(44,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [49,44,20,16], ⟨0, 0, [(16,1),(20,-1),(44,1),(49,-1)]⟩),
  (scl [75,51,53,49,32,20,16], ⟨0, 0, [(16,1),(20,-1),(32,1),(53,-1),(75,-1)]⟩),
  (scl [51,49,38,20,16], ⟨0, 0, [(16,1),(20,-1),(38,2),(49,-1),(51,-1)]⟩),
  (scl [53,37,16], ⟨0, 0, [(16,-1),(37,1),(53,1)]⟩),
  (scl [51,105,49,33,23,20,16], ⟨0, 0, [(16,1),(20,-1),(23,1),(33,-1),(105,-1)]⟩),
  (scl [51,126,49,20,16], ⟨0, 0, [(16,1),(20,-1),(126,-1)]⟩),
  (scl [61,51,103,49,23,20], ⟨0, 0, [(20,-1),(23,1),(61,1),(103,-1)]⟩),
  (scl [65,49,16], ⟨0, 0, [(16,-1),(49,1),(65,1)]⟩),
  (scl [51,78,55,16], ⟨0, 0, [(16,1),(51,-1),(55,-1),(78,-1)]⟩),
  (scl [51,56,78,16], ⟨0, 0, [(51,-1),(56,1),(78,-1)]⟩),
  (scl [62,78,49,37,16], ⟨0, 0, [(37,-1),(49,1),(62,1),(78,-1)]⟩),
  (scl [121,61,51,49,37,28,20,16], ⟨0, 0, [(16,1),(20,-2),(121,1)]⟩),
  (scl [61,51,122,49,37,28,20,16], ⟨0, 0, [(16,1),(20,-1),(122,-1)]⟩),
  (scl [61,51,49,37,28,20,16,123], ⟨0, 0, [(16,1),(20,-1),(123,-1)]⟩),
  (scl [51,124,49,37,28,20,16], ⟨0, 0, [(16,1),(20,-1),(124,-1)]⟩),
  (scl [51,125,37,16], ⟨0, 0, [(37,-1),(51,1),(125,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [37,26,20,16], ⟨0, 0, [(16,1),(26,-1),(37,-1)]⟩),
  (scl [54,78,32,16], ⟨0, 0, [(32,1),(54,-1),(78,-1)]⟩),
  (scl [51,54,69,32,20], ⟨0, 0, [(32,1),(54,-1),(69,-1)]⟩),
  (scl [51,67,78,16], ⟨0, 0, [(51,-1),(67,1),(78,-1)]⟩),
  (scl [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [60,75,51,32,16], ⟨0, 0, [(32,1),(51,1),(60,1),(75,-1)]⟩),
  (scl [60,78,32,16], ⟨0, 0, [(32,1),(60,1),(78,-1)]⟩),
  (scl [75,62,51,49,32,16], ⟨0, 0, [(32,1),(49,1),(51,1),(62,1),(75,-1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [51,49,35,16], ⟨0, 0, [(16,1),(35,-1),(49,-1)]⟩),
  (scl [59,-71,33,16], ⟨71, 1, [(16,-1),(33,1),(59,1)]⟩),
  (scl [61,51,81,38,16], ⟨0, 0, [(38,1),(51,-1),(61,-1),(81,1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [105,50,28], ⟨0, 0, [(28,1),(50,1),(105,1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [51,102,142,22], ⟨0, 0, [(22,1),(51,1),(102,1),(142,-2)]⟩),
  (scl [51,103,142,22], ⟨0, 0, [(22,1),(51,1),(103,-1),(142,-1)]⟩),
  (scl [61,51,104,37], ⟨0, 0, [(37,-1),(51,1),(61,1),(104,-1)]⟩),
  (scl [51,102,37,23], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [142,3,37], ⟨0, 0, [(3,-1),(37,-1),(142,1)]⟩),
  (scl [3,23], ⟨0, 0, [(3,-1),(23,1)]⟩),
  (scl [2,39,23], ⟨0, 0, [(2,-1),(23,1),(39,1)]⟩),
  (scl [2,39,25], ⟨0, 0, [(2,-1),(25,1),(39,1)]⟩),
  (scl [61,3,37,28,-161], ⟨161, 1, [(3,1),(28,1),(37,2),(61,-1)]⟩),
  (scl [3,37,-163], ⟨163, 1, [(3,1),(37,1)]⟩),
  (scl [61,3,37,28,-162], ⟨162, 1, [(3,2),(28,2),(37,1),(61,1)]⟩),
  (scl [3,45,25], ⟨0, 0, [(3,-1),(25,1),(45,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [127,-8,29], ⟨8, 1, [(29,-1),(127,1)]⟩),
  (scl [159,2,-127], ⟨127, 1, [(2,-1),(159,1)]⟩),
  (scl [29,8,-127], ⟨127, 1, [(8,1),(29,1)]⟩),
  (scl [127,2,-159], ⟨159, 1, [(2,1),(127,1)]⟩),
  (scl [60,75,51,37], ⟨0, 0, [(37,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [42,30,20], ⟨0, 0, [(20,-1),(30,1),(42,1)]⟩),
  (scl [37,28,8,-141], ⟨141, 1, [(8,1),(28,1),(37,1)]⟩),
  (scl [142,2,-28], ⟨28, 1, [(2,-1),(142,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [3,22], ⟨0, 0, [(3,-1),(22,1)]⟩),
  (scl [51,47,44,34], ⟨0, 0, [(34,-1),(44,-1),(47,1),(51,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [48,27,8], ⟨0, 0, [(27,1),(48,-1)]⟩),
  (scl [80,116,8], ⟨0, 0, [(8,-1),(80,1),(116,1)]⟩),
  (scl [80,117,8], ⟨0, 0, [(80,1),(117,-1)]⟩),
  (scl [79,104,28], ⟨0, 0, [(28,1),(79,1),(104,1)]⟩),
  (scl [79,102,141,28], ⟨0, 0, [(79,-1),(102,1)]⟩),
  (scl [79,103,141,28], ⟨0, 0, [(28,1),(79,1),(103,1),(141,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [20,8,-110], ⟨110, 1, [(8,1),(20,-1)]⟩),
  (scl [158,8,-160], ⟨160, 1, [(8,-2),(158,1)]⟩),
  (scl [80,127,20], ⟨0, 0, [(20,-1),(80,-1),(127,1)]⟩),
  (scl [127,157,160,-71,8], ⟨71, 1, [(8,1),(127,-1),(157,-1),(160,1)]⟩),
  (scl [127,103,20], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  (scl [80,105,160,159], ⟨0, 0, [(80,-3),(105,3),(159,-3),(160,2)]⟩),
  (scl [80,127,104,160,159], ⟨0, 0, [(80,-1),(104,1),(127,2),(159,-1)]⟩),
  (scl [56,96,8], ⟨0, 0, [(56,1),(96,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [127,81,159,50], ⟨0, 0, [(50,1),(81,1),(127,1),(159,-1)]⟩),
  (scl [36,25,8], ⟨0, 0, [(8,-1),(25,1),(36,1)]⟩),
  (scl [69,30,8], ⟨0, 0, [(30,1),(69,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [79,105,143,142], ⟨0, 0, [(79,2),(105,2),(142,1),(143,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [110,55,-59,8], ⟨59, 1, [(8,1),(55,-1),(110,-1)]⟩),
  (scl [81,142,50], ⟨0, 0, [(50,1),(81,1),(142,-1)]⟩),
  (scl [34,30,20], ⟨0, 0, [(20,-1),(30,1),(34,1)]⟩),
  (scl [127,160,42,8,-175], ⟨175, 1, [(8,2),(42,2),(127,2),(160,1)]⟩),
  (scl [127,159,34,-176], ⟨176, 1, [(34,1),(127,1),(159,1)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩),
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [54,49,28,16,8,-144], ⟨144, 1, [(8,2),(16,1),(28,1),(49,-1),(54,-1)]⟩),
  (scl [54,49,28,16,8,-157], ⟨157, 1, [(8,2),(16,2),(28,1),(49,-1),(54,-1)]⟩),
  (scl [60,76,51,49,28,20,16,8], ⟨0, 0, [(16,1),(20,-1),(49,-1),(60,1),(76,-1)]⟩),
  (scl [76,62,51,49,28,20,16,8], ⟨0, 0, [(16,1),(20,-1),(62,1),(76,-1)]⟩),
  (scl [142,20,16,8,-155], ⟨155, 1, [(8,1),(16,1),(20,1),(142,1)]⟩),
  (scl [142,-54,49,28,16,8], ⟨54, 1, [(8,1),(16,1),(28,1),(49,-1),(142,-1)]⟩),
  (scl [75,62,28,20,16,8], ⟨0, 0, [(16,1),(20,-1),(62,1),(75,-1)]⟩),
  (scl [51,69,122,49,20,16,8], ⟨0, 0, [(8,-1),(16,1),(51,1),(122,-1)]⟩),
  (scl [69,49,20,16,8,123], ⟨0, 0, [(16,1),(20,-1),(123,-1)]⟩),
  (scl [121,51,16,8], ⟨0, 0, [(8,-2),(16,1),(51,1),(121,1)]⟩),
  (scl [51,66,122,49,20,16,8], ⟨0, 0, [(8,-1),(16,1),(51,1),(122,-1)]⟩),
  (scl [66,49,16,8,123], ⟨0, 0, [(8,-1),(16,2),(49,-1),(66,-1),(123,-1)]⟩),
  (scl [75,57,28,16,8], ⟨0, 0, [(8,-1),(16,1),(57,1),(75,-1)]⟩),
  (scl [51,49,2,20,-143], ⟨143, 1, [(2,2),(20,1),(49,1),(51,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [2,20,-97], ⟨97, 1, [(2,1),(20,-1)]⟩),
  (scl [157,2,33,-143], ⟨143, 1, [(2,1),(33,-1),(157,1)]⟩),
  (scl [157,2,33,-141], ⟨141, 1, [(2,-1),(33,-1),(157,1)]⟩),
  (scl [141,2,33,-157], ⟨157, 1, [(2,1),(33,1),(141,1)]⟩),
  (scl [-55,2,24,20], ⟨55, 1, [(2,-1),(20,1),(24,1)]⟩),
  (scl [48,2,20,-159], ⟨159, 1, [(2,1),(20,1),(48,1)]⟩),
  (scl [104,2,20], ⟨0, 0, [(2,1),(20,-1),(104,-1)]⟩),
  (scl [2,38,24], ⟨0, 0, [(2,-1),(24,1),(38,1)]⟩),
  (scl [68,2,20], ⟨0, 0, [(2,-1),(20,1),(68,1)]⟩),
  (scl [38,26,20], ⟨0, 0, [(20,1),(26,-1),(38,-1)]⟩),
  (scl [3,44,33], ⟨0, 0, [(3,-1),(33,1),(44,1)]⟩),
  (scl [141,28,8,-37], ⟨37, 1, [(8,-1),(28,-1),(141,1)]⟩),
  (scl [42,20,8,-24], ⟨24, 1, [(8,1),(20,-1),(42,1)]⟩),
  (scl [3,20,-109], ⟨109, 1, [(3,1),(20,-1)]⟩),
  (scl [142,36,20], ⟨0, 0, [(20,1),(36,1),(142,-1)]⟩),
  (scl [103,49,2,20], ⟨0, 0, [(2,1),(20,-1),(103,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [48,3,28,20], ⟨0, 0, [(3,-1),(20,1),(28,-1),(48,1)]⟩),
  (scl [3,29,-142], ⟨142, 1, [(3,1),(29,1)]⟩),
  (scl [43,8,-26], ⟨26, 1, [(8,1),(43,-1)]⟩),
  (scl [102,159,20], ⟨0, 0, [(20,-1),(102,1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [45,35,8,-105], ⟨105, 1, [(8,1),(35,-1),(45,-1)]⟩),
  (scl [77,127,176,24], ⟨0, 0, [(24,1),(77,-1),(127,3),(176,-1)]⟩),
  (scl [3,32], ⟨0, 0, [(3,-1),(32,1)]⟩),
  (scl [3,45,34], ⟨0, 0, [(3,-1),(34,1),(45,1)]⟩),
  (scl [3,38,24], ⟨0, 0, [(3,-1),(24,1),(38,1)]⟩),
  (scl [53,24], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [75,163,20], ⟨0, 0, [(20,1),(75,1),(163,-1)]⟩),
  (scl [69,26,20,8], ⟨0, 0, [(8,1),(26,-1),(69,-1)]⟩),
  (scl [107,141,143,32,20], ⟨0, 0, [(20,-1),(32,1),(107,1),(141,-1)]⟩),
  (scl [108,141,143,32,20], ⟨0, 0, [(20,-1),(32,1),(108,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [109,143,32,20], ⟨0, 0, [(20,-1),(32,1),(109,-1)]⟩),
  (scl [143,2,-141], ⟨141, 1, [(2,-2),(143,1)]⟩),
  (scl [105,-78,2,20], ⟨78, 1, [(2,1),(20,-1),(105,-1)]⟩),
  (scl [2,39,29,16], ⟨0, 0, [(2,-1),(16,1),(29,-1),(39,1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [69,35,20], ⟨0, 0, [(20,1),(35,-1),(69,-1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [142,-75,20], ⟨75, 1, [(20,-1),(142,1)]⟩),
  (scl [142,-66,49,41,20], ⟨66, 1, [(20,1),(41,1),(49,1),(142,-1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [141,143,142,49,20,-105], ⟨105, 2, [(20,-2),(49,-2),(141,1),(142,-2),(143,1)]⟩),
  (scl [81,49,20,-142], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [32,31], ⟨0, 0, [(31,1),(32,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [51,81,144,142,2,-37], ⟨37, 1, [(2,1),(51,1),(81,-1),(142,1),(144,-1)]⟩),
  (scl [51,105,2,-142], ⟨142, 1, [(2,1),(51,1),(105,-1)]⟩),
  (scl [80,118,49,2,37,20,8], ⟨0, 0, [(8,1),(20,-1),(118,-1)]⟩),
  (scl [80,120,49,2,37,20,8], ⟨0, 0, [(37,1),(80,-1),(120,1)]⟩),
  (scl [119,20,8], ⟨0, 0, [(8,1),(20,-1),(119,-1)]⟩),
  (scl [127,176,20,123], ⟨0, 0, [(20,-3),(123,-3),(127,-1),(176,1)]⟩),
  (scl [65,41], ⟨0, 0, [(41,-1),(65,1)]⟩),
  (scl [122,2,20], ⟨0, 0, [(2,1),(20,-1),(122,-1)]⟩),
  (scl [2,38,29,16], ⟨0, 0, [(2,-1),(16,1),(29,-1),(38,1)]⟩),
  (scl [51,30,20,8], ⟨0, 0, [(8,1),(20,-1),(30,1),(51,-1)]⟩),
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [2,34,23,16], ⟨0, 0, [(2,-1),(16,1),(23,1),(34,-1)]⟩),
  (scl [163,48,20], ⟨0, 0, [(20,1),(48,1),(163,-1)]⟩),
  (scl [51,3,45,35,28], ⟨0, 0, [(3,-1),(28,-1),(35,1),(45,1),(51,1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [41,38,20], ⟨0, 0, [(20,-1),(38,1),(41,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [51,58,142,49,3,20], ⟨0, 0, [(3,-2),(20,-1),(49,-1),(51,-1),(58,-1),(142,3)]⟩),
  (scl [59,142,16], ⟨0, 0, [(16,1),(59,1),(142,-1)]⟩),
  (scl [51,58,120,142,49,20], ⟨0, 0, [(51,1),(58,-1),(120,-1)]⟩),
  (scl [51,58,117,143,142,49,20], ⟨0, 0, [(51,1),(58,-1),(117,-1)]⟩),
  (scl [116,51,58,143,142,49,20], ⟨0, 0, [(51,1),(58,-1),(116,1),(142,-1)]⟩),
  (scl [118,143,49,20], ⟨0, 0, [(20,-3),(49,-2),(118,-3),(143,1)]⟩),
  (scl [51,53,120,142,49,20,16], ⟨0, 0, [(16,-1),(51,1),(53,1),(120,-1)]⟩),
  (scl [51,53,117,143,142,49,20,16], ⟨0, 0, [(16,-1),(51,1),(53,1),(117,-1)]⟩),
  (scl [116,51,53,143,142,49,20,16], ⟨0, 0, [(16,-1),(20,-1),(53,1),(116,1)]⟩),
  (scl [62,51,142,49,20,16], ⟨0, 0, [(16,1),(62,1),(142,-1)]⟩),
  (scl [57,51,142,49,20,16], ⟨0, 0, [(16,1),(57,1),(142,-1)]⟩),
  (scl [52,111,142,20], ⟨0, 0, [(20,-1),(52,1),(111,-1)]⟩),
  (scl [52,51,106,143,142,49,20], ⟨0, 0, [(20,-2),(52,1),(106,1)]⟩),
  (scl [52,107,143,142,20], ⟨0, 0, [(20,-1),(52,1),(107,1),(142,-1)]⟩),
  (scl [52,108,143,142,20], ⟨0, 0, [(20,-1),(52,1),(108,-1)]⟩),
  (scl [52,112,51,143,142,49,20], ⟨0, 0, [(49,1),(52,1),(112,-1),(142,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [52,51,113,143,142,20], ⟨0, 0, [(20,-1),(52,1),(113,-1)]⟩),
  (scl [52,51,114,143,49,20], ⟨0, 0, [(20,-5),(49,5),(51,-5),(52,2),(114,-10),(143,1)]⟩),
  (scl [52,51,109,143,142,49,20], ⟨0, 0, [(49,1),(51,1),(52,1),(109,-1),(142,-1)]⟩),
  (scl [52,51,115,142,49,20], ⟨0, 0, [(49,1),(52,1),(115,-1),(142,-1)]⟩),
  (scl [110,52,143,20], ⟨0, 0, [(20,-1),(52,1),(110,-1)]⟩),
  (scl [60,51,142,49,20,16], ⟨0, 0, [(16,1),(60,1),(142,-1)]⟩),
  (scl [63,51,142,20,16], ⟨0, 0, [(16,1),(63,1),(142,-1)]⟩),
  (scl [142,-69,16], ⟨69, 1, [(16,-1),(142,1)]⟩),
  (scl [157,142,-8,16], ⟨8, 1, [(16,-1),(142,-1),(157,1)]⟩),
  (scl [106,143,49,32], ⟨0, 0, [(32,3),(49,3),(106,3),(143,-2)]⟩),
  (scl [51,111,49,32,20], ⟨0, 0, [(20,-1),(32,1),(111,-1)]⟩),
  (scl [112,143,49,32], ⟨0, 0, [(32,3),(49,3),(112,-3),(143,-1)]⟩),
  (scl [51,113,143,49,32,20], ⟨0, 0, [(20,-1),(32,1),(113,-1)]⟩),
  (scl [51,114,49,32,28,20], ⟨0, 0, [(28,-1),(49,1),(114,-1)]⟩),
  (scl [110,51,49,32,28], ⟨0, 0, [(28,-1),(32,1),(49,1),(51,1),(110,-1)]⟩),
  (scl [158,16,-177], ⟨177, 1, [(16,2),(158,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [158,20,16,-175], ⟨175, 1, [(16,2),(20,2),(158,1)]⟩),
  (scl [61,51,142,41,32,20,16], ⟨0, 0, [(32,1),(61,1),(142,-1)]⟩),
  (scl [51,53,142,41,32,20,16], ⟨0, 0, [(16,1),(32,1),(53,-1),(142,-1)]⟩),
  (scl [51,58,142,41,32,20,16], ⟨0, 0, [(32,1),(58,1),(142,-1)]⟩),
  (scl [57,51,142,41,32,20,16], ⟨0, 0, [(16,1),(32,1),(57,1),(142,-2)]⟩),
  (scl [51,2,37,16,123], ⟨0, 0, [(2,-1),(16,1),(37,-1),(51,1),(123,-1)]⟩),
  (scl [51,45,20,16], ⟨0, 0, [(16,1),(20,-1),(45,1),(51,-1)]⟩),
  (scl [5,16], ⟨0, 0, [(5,-1),(16,1)]⟩),
  (scl [51,163,41,28,20,16], ⟨0, 0, [(16,1),(20,1),(28,-1),(41,-1),(51,1),(163,-1)]⟩),
  (scl [55,163,3,28,20,16], ⟨0, 0, [(3,-1),(16,1),(20,1),(28,-1),(55,-1)]⟩),
  (scl [56,3,28,20,16], ⟨0, 0, [(3,-2),(16,1),(20,1),(28,-1),(56,1)]⟩),
  (scl [57,3,28,20,16], ⟨0, 0, [(3,-1),(16,1),(57,1)]⟩),
  (scl [63,3,41,28], ⟨0, 0, [(3,-1),(41,1),(63,1)]⟩),
  (scl [68,162,161,20,16], ⟨0, 0, [(16,3),(20,3),(68,3),(161,-4),(162,-1)]⟩),
  (scl [70,162,161,41], ⟨0, 0, [(41,3),(70,3),(161,-1),(162,-1)]⟩),
  (scl [69,163,28,16], ⟨0, 0, [(16,1),(69,1),(163,-1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [57,69,37,20], ⟨0, 0, [(57,1),(69,-1)]⟩),
  (scl [63,69,41,16], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [69,58,32,16], ⟨0, 0, [(16,-1),(32,1),(58,1),(69,-1)]⟩),
  (scl [57,69,32,20], ⟨0, 0, [(57,1),(69,-1)]⟩),
  (scl [53,69,32], ⟨0, 0, [(32,1),(53,-1),(69,-1)]⟩),
  (scl [61,51,69,142,3,41,20], ⟨0, 0, [(3,-1),(20,-1),(41,1),(51,-1),(61,-1),(69,1),(142,1)]⟩),
  (scl [51,53,69,142,3,41,20], ⟨0, 0, [(3,-2),(20,-1),(41,1),(51,-1),(53,1),(69,2),(142,1)]⟩),
  (scl [41,2,36,8], ⟨0, 0, [(2,-1),(36,1),(41,1)]⟩),
  (scl [72,2,16], ⟨0, 0, [(2,-1),(16,1),(72,1)]⟩),
  (scl [67,25,16,123], ⟨0, 0, [(25,1),(67,1),(123,-1)]⟩),
  (scl [126,67,2,35,25,16,8], ⟨0, 0, [(2,-1),(8,-1),(16,1),(25,1),(67,1),(126,-1)]⟩),
  (scl [124,67,2,35,25,16,8], ⟨0, 0, [(2,-1),(16,1),(25,1),(35,-1),(124,-1)]⟩),
  (scl [121,67,25,16], ⟨0, 0, [(67,1),(121,1)]⟩),
  (scl [126,67,2,38,25,20,16,8], ⟨0, 0, [(16,1),(20,-1),(126,-1)]⟩),
  (scl [124,67,2,38,25,20,16,8], ⟨0, 0, [(2,-1),(16,1),(38,-1),(67,1),(124,-1)]⟩),
  (scl [70,126,176,20,8], ⟨0, 0, [(8,-2),(20,-2),(70,-1),(126,-2),(176,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [70,124,176,20,8], ⟨0, 0, [(8,1),(20,-1),(124,-1)]⟩),
  (scl [70,176,8,-158], ⟨158, 1, [(8,1),(70,1),(176,1)]⟩),
  (scl [125,2,20,16,8], ⟨0, 0, [(16,1),(20,-1),(125,-1)]⟩),
  (scl [121,127,81,16,8], ⟨0, 0, [(8,-3),(16,1),(81,1),(121,1),(127,1)]⟩),
  (scl [70,126,127,81,20,16], ⟨0, 0, [(16,1),(20,-1),(126,-1)]⟩),
  (scl [70,124,127,81,20,16,8], ⟨0, 0, [(8,-1),(16,1),(20,-1),(70,-1),(81,1),(124,-2),(127,1)]⟩),
  (scl [81,16,8,123], ⟨0, 0, [(8,-1),(16,1),(81,1),(123,-1)]⟩),
  (scl [60,127,81,34,20,16,8], ⟨0, 0, [(20,-1),(34,1),(60,1),(81,-1)]⟩),
  (scl [63,127,81,34,20], ⟨0, 0, [(20,-2),(34,1),(63,1),(81,-1),(127,1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [62,127,81,34,20], ⟨0, 0, [(20,-2),(34,1),(62,2),(81,-2),(127,1)]⟩),
  (scl [56,78,141,41,28,20,16,8], ⟨0, 0, [(16,1),(56,1),(78,-1),(141,-1)]⟩),
  (scl [63,78,141,28,16,8], ⟨0, 0, [(16,1),(63,1),(78,-1),(141,-1)]⟩),
  (scl [75,63,141,41,28,20,8], ⟨0, 0, [(20,-1),(41,1),(63,1),(75,-1)]⟩),
  (scl [60,75,41,28,20,8], ⟨0, 0, [(20,-1),(41,1),(60,1),(75,-1)]⟩),
  (scl [54,122,141,41,28,20,8], ⟨0, 0, [(20,-1),(41,1),(122,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [54,141,41,28,8,-156], ⟨156, 1, [(8,4),(28,2),(41,4),(54,-2),(141,1)]⟩),
  (scl [41,30,20,8], ⟨0, 0, [(20,-1),(30,1),(41,1)]⟩),
  (scl [41,27,8], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [-54,41,2,8], ⟨54, 1, [(2,-1),(8,1),(41,1)]⟩),
  (scl [75,47,2], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  (scl [121,127,97,34], ⟨0, 0, [(97,1),(121,1)]⟩),
  (scl [105,48,25,16], ⟨0, 0, [(16,1),(25,-1),(48,-1),(105,1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [67,109,28,16], ⟨0, 0, [(28,-1),(67,1),(109,-1)]⟩),
  (scl [4,16], ⟨0, 0, [(4,-1),(16,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [49,25,16], ⟨0, 0, [(16,1),(25,-1),(49,-1)]⟩),
  (scl [49,31,16], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [3,38,28,16], ⟨0, 0, [(3,-1),(16,1),(28,-1),(38,1)]⟩),
  (scl [2,38,23,16], ⟨0, 0, [(2,-2),(16,1),(23,1),(38,1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [52,34,16], ⟨0, 0, [(34,-1),(52,1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩),
  (scl [62,163,3,28,16], ⟨0, 0, [(3,-1),(16,1),(62,1)]⟩),
  (scl [67,42,2], ⟨0, 0, [(2,-1),(42,1),(67,1)]⟩),
  (scl [62,142,32,16], ⟨0, 0, [(16,1),(32,1),(62,1),(142,-2)]⟩),
  (scl [61,142,2,-144], ⟨144, 1, [(2,1),(61,-1),(142,1)]⟩),
  (scl [61,142,41,2,37,-156], ⟨156, 1, [(2,2),(37,1),(41,2),(61,-3),(142,3)]⟩),
  (scl [61,142,2,37,-143], ⟨143, 1, [(2,2),(37,1),(61,-1),(142,1)]⟩),
  (scl [62,142,37,16], ⟨0, 0, [(16,1),(62,1),(142,-1)]⟩),
  (scl [60,163,3,41], ⟨0, 0, [(41,1),(60,1),(163,-1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [46,25,16], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [70,41,2], ⟨0, 0, [(2,-1),(41,1),(70,1)]⟩),
  (scl [78,142,41,2,16,-143], ⟨143, 1, [(2,2),(16,1),(41,-1),(78,-1),(142,1)]⟩),
  (scl [68,42,2,38,16,8], ⟨0, 0, [(2,-1),(8,-1),(16,1),(38,1),(42,1),(68,1)]⟩),
  (scl [68,42,2,30,16,8], ⟨0, 0, [(2,-1),(8,-1),(16,1),(30,1),(42,1),(68,1)]⟩),
  (scl [141,144,49,16,-156], ⟨156, 1, [(16,2),(49,-2),(141,1),(144,2)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [53,69,8], ⟨0, 0, [(8,-1),(53,1),(69,1)]⟩),
  (scl [3,44,24], ⟨0, 0, [(3,-1),(24,1),(44,1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [2,39,24], ⟨0, 0, [(2,-1),(24,1),(39,1)]⟩),
  (scl [32,25], ⟨0, 0, [(25,-1),(32,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [75,54,125], ⟨0, 0, [(54,1),(75,1),(125,-1)]⟩),
  (scl [104,81,141,28], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [156,141,50,-201], ⟨201, 2, [(50,2),(141,1),(156,1)]⟩),
  (scl [51,124,141,33,28], ⟨0, 0, [(33,1),(51,1),(124,-1),(141,-1)]⟩),
  (scl [51,122,141,142,33,28], ⟨0, 0, [(33,1),(51,1),(122,-1),(141,-1)]⟩),
  (scl [51,141,142,49,33,28,-155], ⟨155, 1, [(28,-1),(33,1),(49,-1),(51,-1),(141,2),(142,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [51,47,2,34,29,16], ⟨0, 0, [(2,-1),(16,1),(29,-1),(34,-1),(47,1),(51,1)]⟩),
  (scl [51,47,38,25], ⟨0, 0, [(25,-1),(38,-1),(47,1),(51,1)]⟩),
  (scl [51,47,2,34,24], ⟨0, 0, [(2,-1),(24,1),(34,-1),(47,1),(51,1)]⟩),
  (scl [61,45,2,34], ⟨0, 0, [(2,-1),(34,1),(45,1),(61,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [81,47,41,2,37,-24], ⟨24, 1, [(2,1),(37,-1),(41,1),(47,-1),(81,-1)]⟩),
  (scl [75,163,47,28], ⟨0, 0, [(47,1),(75,1),(163,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [51,126,141,16], ⟨0, 0, [(16,1),(51,1),(126,-1),(141,-1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [80,102], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩),
  (scl [141,37,8,-28], ⟨28, 1, [(8,-1),(37,-1),(141,1)]⟩),
  (scl [67,47,2], ⟨0, 0, [(2,-1),(47,1),(67,1)]⟩),
  (scl [75,3,26], ⟨0, 0, [(3,1),(26,-1),(75,-1)]⟩),
  (scl [75,62,51,49,37], ⟨0, 0, [(37,-1),(49,1),(51,1),(62,1),(75,-1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [75,51,163,-61,49,3], ⟨61, 1, [(3,-1),(49,-1),(51,-1),(75,1),(163,1)]⟩),
  (scl [51,47,2,39,30], ⟨0, 0, [(2,-1),(30,-1),(39,1),(47,1),(51,1)]⟩),
  (scl [51,47,34,30], ⟨0, 0, [(30,1),(34,1),(47,-1),(51,-1)]⟩),
  (scl [16,6], ⟨0, 0, [(6,-1),(16,1)]⟩),
  (scl [16,11], ⟨0, 0, [(11,-1),(16,1)]⟩),
  (scl [50,26,16,8], ⟨0, 0, [(8,-1),(16,1),(26,-1),(50,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [142,3,-29], ⟨29, 1, [(3,-1),(142,1)]⟩),
  (scl [59,-2,44,8], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  (scl [47,2,-96], ⟨96, 1, [(2,1),(47,-1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [-71,44,2,37,8], ⟨71, 1, [(2,1),(8,-1),(37,-1),(44,1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [80,142,-21], ⟨21, 1, [(80,-1),(142,1)]⟩),
  (scl [75,126,156,144,142], ⟨0, 0, [(75,2),(126,-2),(142,-3),(144,-2),(156,1)]⟩),
  (scl [75,124,156,142], ⟨0, 0, [(75,2),(124,-2),(142,-7),(156,1)]⟩),
  (scl [75,122,156,142], ⟨0, 0, [(75,1),(122,-1)]⟩),
  (scl [75,121,156,142], ⟨0, 0, [(75,1),(121,1),(142,-1)]⟩),
  (scl [105,78,144,142,42,34,28,16], ⟨0, 0, [(16,1),(28,-1),(42,-1),(105,-1)]⟩),
  (scl [73,141,142,42,16], ⟨0, 0, [(16,4),(42,-4),(73,1),(141,-2),(142,1)]⟩),
  (scl [73,34,16], ⟨0, 0, [(34,-1),(73,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [78,104,144,142,42,34,28,16], ⟨0, 0, [(16,1),(28,-1),(42,-1),(104,-1)]⟩),
  (scl [78,102,144,142,42,34,28,16], ⟨0, 0, [(16,3),(28,-1),(42,-3),(102,1),(142,-1)]⟩),
  (scl [78,103,142,48,28], ⟨0, 0, [(28,-1),(48,2),(103,-1)]⟩),
  (scl [63,51,66,141,28,8], ⟨0, 0, [(51,1),(63,1),(66,1),(141,-1)]⟩),
  (scl [51,141,47,41,16], ⟨0, 0, [(16,1),(41,-1),(47,1),(51,1),(141,-1)]⟩),
  (scl [51,47,41,38], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [77,51,163,47,28], ⟨0, 0, [(47,1),(51,1),(77,1),(163,-1)]⟩),
  (scl [73,51,47], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [51,78,163,47], ⟨0, 0, [(47,1),(51,1),(78,1),(163,-1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [57,51,142,49,32,16], ⟨0, 0, [(16,1),(32,1),(57,1),(142,-2)]⟩),
  (scl [57,51,142,41,33,16], ⟨0, 0, [(16,1),(57,1),(142,-1)]⟩),
  (scl [51,124,161,33,28], ⟨0, 0, [(33,1),(51,1),(124,-1),(161,-1)]⟩),
  (scl [51,122,162,161,33,28], ⟨0, 0, [(33,1),(51,1),(122,-1),(161,-1)]⟩),
  (scl [121,51,162,161,33,28], ⟨0, 0, [(33,1),(51,1),(121,1),(161,-2)]⟩),
  (scl [51,162,33,28,123], ⟨0, 0, [(33,2),(51,2),(123,-2),(162,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [51,126,161,16], ⟨0, 0, [(16,1),(51,1),(126,-1),(161,-1)]⟩),
  (scl [75,163,50,41,28,16], ⟨0, 0, [(50,1),(75,1),(163,-1)]⟩),
  (scl [50,49,27,16], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [49,26,16], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [46,26,16], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [32,26,16], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [68,47,2,38,16,8], ⟨0, 0, [(2,-1),(8,-2),(16,2),(38,1),(47,1),(68,1)]⟩),
  (scl [127,176,81,47,16,8], ⟨0, 0, [(16,1),(47,1),(81,1),(127,2),(176,-1)]⟩),
  (scl [70,78,30,8], ⟨0, 0, [(30,1),(70,-1),(78,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [-56,2,26], ⟨56, 1, [(2,1),(26,-1)]⟩),
  (scl [-67,3,26], ⟨67, 1, [(3,1),(26,-1)]⟩),
  (scl [51,66,41,2,30,16,8], ⟨0, 0, [(2,-1),(16,1),(30,1),(41,1),(51,-1),(66,-1)]⟩),
  (scl [47,44,26], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,1)]⟩),
  (scl [75,50,49,2], ⟨0, 0, [(2,-1),(50,1),(75,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [102,97,49], ⟨0, 0, [(97,1),(102,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [81,50,45,2,16], ⟨0, 0, [(2,-2),(16,1),(45,1),(50,1),(81,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [228],[198,8]),
  (scl [-13],[197,199]),
  (scl [-40],[197,200]),
  (scl [-33,-29],[197,202]),
  (scl [-37,-24],[197,205]),
  (scl [-32,-24],[197,216]),
  (scl [-38,-28,-8],[197,217]),
  (scl [-9],[197,218]),
  (scl [-14],[197,219]),
  (scl [-51,-42],[197,225]),
  (scl [-74,-81,-45],[197,231]),
  (scl [-48,42],[197,232]),
  (scl [-79,-42],[197,233]),
  (scl [-76,-68],[197,235]),
  (scl [-80,-66],[197,240]),
  (scl [-80,-50],[193,241]),
  (scl [-72,-75,-51],[197,244]),
  (scl [-10],[197,270]),
  (scl [-15],[197,282]),
  (scl [225],[732,195,715,722,6]),
  (scl [-49,-44,-20],[197,327]),
  (scl [-75,-51,-53,-49,-32,-20],[197,328]),
  (scl [-51,-49,-38,-20],[197,329]),
  (scl [-53,-37],[197,330]),
  (scl [-51,-105,-49,-33,-23,-20],[197,331]),
  (scl [-51,-126,-49,-20],[197,332]),
  (scl [-65,-49],[197,334]),
  (scl [-51,-78,-55],[197,335])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-51,-56,-78],[197,336]),
  (scl [-62,-78,-49,-37],[197,337]),
  (scl [-121,-61,-51,-49,-37,-28,-20],[197,338]),
  (scl [-61,-51,-122,-49,-37,-28,-20],[197,339]),
  (scl [-61,-51,-49,-37,-28,-20,-123],[197,340]),
  (scl [-51,-124,-49,-37,-28,-20],[197,341]),
  (scl [-51,-125,-37],[197,342]),
  (scl [-37,-26,-20],[197,343]),
  (scl [-54,-78,-32],[197,344]),
  (scl [-51,-67,-78],[197,346]),
  (scl [-37,33],[197,348]),
  (scl [-60,-75,-51,-32],[197,349]),
  (scl [-60,-78,-32],[197,350]),
  (scl [-75,-62,-51,-49,-32],[197,351]),
  (scl [-49,-34],[197,352]),
  (scl [-51,-49,-35],[197,353]),
  (scl [-59,71,-33],[197,354]),
  (scl [-61,-51,-81,-38],[197,355]),
  (scl [-33,37],[197,356]),
  (scl [-81,75,-41],[197,359]),
  (scl [-24,29],[197,360]),
  (scl [-54,-49,-28,-8,144],[197,425]),
  (scl [-54,-49,-28,-8,157],[197,426]),
  (scl [-60,-76,-51,-49,-28,-20,-8],[197,427]),
  (scl [-76,-62,-51,-49,-28,-20,-8],[197,428]),
  (scl [-142,-20,-8,155],[197,429]),
  (scl [-142,54,-49,-28,-8],[197,430]),
  (scl [-75,-62,-28,-20,-8],[197,431])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-51,-69,-122,-49,-20,-8],[197,432]),
  (scl [-69,-49,-20,-8,-123],[197,433]),
  (scl [-121,-51,-8],[197,434]),
  (scl [-51,-66,-122,-49,-20,-8],[197,435]),
  (scl [-66,-49,-8,-123],[197,436]),
  (scl [-75,-57,-28,-8],[197,437]),
  (scl [-2,-39,-29],[197,474]),
  (scl [-2,-38,-29],[197,495]),
  (scl [-2,-34,-23],[197,498]),
  (scl [-59,-142],[197,504]),
  (scl [-51,-53,-120,-142,-49,-20],[197,509]),
  (scl [-51,-53,-117,-143,-142,-49,-20],[197,510]),
  (scl [-116,-51,-53,-143,-142,-49,-20],[197,511]),
  (scl [-62,-51,-142,-49,-20],[197,512]),
  (scl [-57,-51,-142,-49,-20],[197,513]),
  (scl [-60,-51,-142,-49,-20],[197,524]),
  (scl [-63,-51,-142,-20],[197,525]),
  (scl [-142,69],[197,526]),
  (scl [-157,-142,8],[197,527]),
  (scl [-158,177],[197,534]),
  (scl [-158,-20,175],[197,535]),
  (scl [-61,-51,-142,-41,-32,-20],[197,536]),
  (scl [-51,-53,-142,-41,-32,-20],[197,537]),
  (scl [-51,-58,-142,-41,-32,-20],[197,538]),
  (scl [-57,-51,-142,-41,-32,-20],[197,539]),
  (scl [-51,-2,-37,-123],[197,540]),
  (scl [-51,-45,-20],[197,541]),
  (scl [-5],[197,542])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-51,-163,-41,-28,-20],[197,543]),
  (scl [-55,-163,-3,-28,-20],[197,544]),
  (scl [-56,-3,-28,-20],[197,545]),
  (scl [-57,-3,-28,-20],[197,546]),
  (scl [-68,-162,-161,-20],[197,548]),
  (scl [-69,-163,-28],[197,550]),
  (scl [-63,-69,-41],[197,552]),
  (scl [-69,-58,-32],[197,553]),
  (scl [-72,-2],[197,559]),
  (scl [-67,-25,-123],[197,560]),
  (scl [-126,-67,-2,-35,-25,-8],[197,561]),
  (scl [-124,-67,-2,-35,-25,-8],[197,562]),
  (scl [-121,-67,-25],[197,563]),
  (scl [-126,-67,-2,-38,-25,-20,-8],[197,564]),
  (scl [-124,-67,-2,-38,-25,-20,-8],[197,565]),
  (scl [-125,-2,-20,-8],[197,569]),
  (scl [-121,-127,-81,-8],[197,570]),
  (scl [-70,-126,-127,-81,-20],[197,571]),
  (scl [-70,-124,-127,-81,-20,-8],[197,572]),
  (scl [-81,-8,-123],[197,573]),
  (scl [-60,-127,-81,-34,-20,-8],[197,574]),
  (scl [-56,-78,-141,-41,-28,-20,-8],[197,578]),
  (scl [-63,-78,-141,-28,-8],[197,579]),
  (scl [-105,-48,-25],[197,593]),
  (scl [-29,24],[197,594]),
  (scl [-54,61,-49],[197,595]),
  (scl [-71],[193,197,596]),
  (scl [-67,-109,-28],[197,597])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-4],[197,598]),
  (scl [-49,-25],[197,599]),
  (scl [-49,-31],[197,600]),
  (scl [-3,-38,-28],[197,601]),
  (scl [-2,-38,-23],[197,602]),
  (scl [44,-127],[197,603]),
  (scl [-52,-34],[197,604]),
  (scl [-64],[197,605]),
  (scl [-62,-163,-3,-28],[197,606]),
  (scl [-62,-142,-32],[197,608]),
  (scl [-62,-142,-37],[197,612]),
  (scl [-46,-25],[197,615]),
  (scl [-78,-142,-41,-2,143],[197,617]),
  (scl [-68,-42,-2,-38,-8],[197,618]),
  (scl [-68,-42,-2,-30,-8],[197,619]),
  (scl [-141,-144,-49,156],[197,620]),
  (scl [-49,41],[197,621]),
  (scl [-51,-127],[198,630]),
  (scl [-51,-47,-2,-34,-29],[197,638]),
  (scl [-51,-126,-141],[197,646]),
  (scl [-6],[197,660]),
  (scl [-11],[197,661]),
  (scl [-50,-26,-8],[197,662]),
  (scl [-44,-2,-37,-8],[824,667]),
  (scl [-80,-142],[198,671]),
  (scl [-105,-78,-144,-142,-42,-34,-28],[197,676]),
  (scl [-73,-141,-142,-42],[197,677]),
  (scl [-73,-34],[197,678])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-78,-104,-144,-142,-42,-34,-28],[197,679]),
  (scl [-78,-102,-144,-142,-42,-34,-28],[197,680]),
  (scl [-51,-141,-47,-41],[197,683]),
  (scl [-57,-51,-142,-49,-32],[197,689]),
  (scl [-57,-51,-142,-41,-33],[197,690]),
  (scl [-51,-126,-161],[197,695]),
  (scl [-75,-163,-50,-41,-28],[197,696]),
  (scl [-50,-49,-27],[197,697]),
  (scl [-49,-26],[197,698]),
  (scl [-46,-26],[197,699]),
  (scl [-32,-26],[197,700]),
  (scl [-68,-47,-2,-38,-8],[197,701]),
  (scl [-127,-176,-81,-47,-8],[197,702]),
  (scl [-51,-66,-41,-2,-30,-8],[197,707]),
  (scl [-81,-50,-45,-2],[197,713]),
  (scl [-236,232,-2,-20,-8,237,-240],[733,714,716,284,423,421,325,221,176,186,13,723,226,237,391,796,482,12,17,11,438,484,590,472,767,384,609,764,583,1]),
  (scl [-51,232,-2,-20,-8,237],[284,423,421,325,226,237,12,17,842,438,484,590,472,767,384,609,764,583,1]),
  (scl [-143,-142,-144,-155,-156,-157,-2],[472,1]),
  (scl [-49,33,-2,-20,-8,230],[752,265,756,475,842,501,502,558,10]),
  (scl [33,-157,236,232,-2,-20,-8,230],[824,423,422,325,265,752,872,12,725,424,444,625,704,311,323,361,451,377,10,443,402,853,419,626,400,568,16,286]),
  (scl [-157,231,229,236,232,-2,-20,-8,230],[716,284,207,206,873,201,717,203,298,299,302,324,760,440,650,451,9,420,457,259,257,11,767,871,610]),
  (scl [33,236,232,-2,-20,-8,230],[423,422,325,265,752,872,12,725,424,444,625,704,311,323,361,451,377,10,443,853,419,626,16,286,568,400,789,790,2]),
  (scl [232,-2,-20,-8,237,-240,230],[733,714,221,207,206,869,870,13,156,175,874,875,201,717,203,298,299,302,324,760,442,9,383]),
  (scl [-240,-242,-243],[847,731,721,194,196,846,797,826,193,733,714,716,170,71,115,148,189,5,7,206,207,283,221,421,4,284,876,180,192,154,13,220,723,237,391,796,301,496,378,482,17,11,762,310,386,585,9,259,257,767,487,752,383,610,611,442,1]),
  (scl [-37,-20,-2,-8,-157,-243],[716,733,714,423,325,284,806,718,749,752,307,849,451,457,440,441,420,725,651,259,257,767,871,610,841,11,12,174]),
  (scl [-232,37,-20,-61,32,-242,-243],[733,714,716,760,421,221,170,191,181,174,13,723,237,391,796,666,482,17,11,759,267,315,501,10]),
  (scl [-20,-2,-8,-157,-242,-243],[733,714,284,265,170,221,325,423,878,760,872,879,12,875,226,187,13]),
  (scl [-46,45,36,35,42,43,37,231,32,230],[716,760,389,629,656,11,10,272])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-50,37,237,232,231,-2,32,230],[227,228,729,242,587,588,669,670,17,868,881,12,842,710,761]),
  (scl [-49,38,-51,37,32,230],[666,760,756,757,475,10]),
  (scl [-34,44,43,42,231,-61,-2],[716,315,641,11]),
  (scl [-39,44,43,42,231],[716,250,267,11]),
  (scl [37,237,233,232,231,-2,-8,230],[284,265,760,882,13,723,226,236,237,391,843,666,17,378,759,762,650,883,884,885,10,314,688,12]),
  (scl [-35,43,45,44,231],[716,311,501,11]),
  (scl [42,-144,-142,-28,43,45,44,-37,233,232,231,-61,-2,-157],[716,752,441,440,725,11,389,610,871,3,633,13,856,636,12]),
  (scl [-144,-142,-157,-28,43,45,44,-37,233,232,231,-61,-2],[888,723,588,13]),
  (scl [-8,-157,223,-242,-243],[846,797,826,193,196,733,714,170,283,4,806,284,880,7,133,138,144,146,886,752,307,849,637,441,420,457,651,259,257,889]),
  (scl [-157,223,-243,-242],[196,714,733,194,721,731,847,890,5,788,81,101,108,113,7,221,325,421,423,13,226,237,12,17,484]),
  (scl [-224,142,232,233,-243],[733,714,196,81,113,7,221,325,421,423,13,226,237,12,17,484]),
  (scl [-20,-2,142,233,240],[221,445,13,295,296,488,18]),
  (scl [-51,-37,-61,-2,142,240],[295,296,488,364,18]),
  (scl [142,232,233,223,-242,-243],[847,731,721,194,846,797,826,193,196,733,714,716,877,170,892,5,283,4,806,284,893,7,133,146,886,752,307,849,637,420,457,894,13,227,228,729,242,588,17,11,761,389,710,12]),
  (scl [-50,-142,-242],[196,733,714,850,221,242,416,7,17,146]),
  (scl [-237,48,-142,232,157,223,-242],[733,714,847,731,721,194,196,846,797,826,193,112,146,5,7,283,325,423,4,12,384,768,764]),
  (scl [-2,-49,-20,-51,-142,157,241,230],[475,756,787,476,666,477,384,438,472,442,752,10,319,529,532,533,471,528,530,531,469,470,19]),
  (scl [-20,-51,-142,232,157,223,241,230],[846,797,826,193,666,226,787,477,325,423,480,476,12,467,756,475,898,4,371,463,760,10]),
  (scl [232,233,223,-242,-243],[196,714,733,847,731,721,194,846,797,826,193,891,190,170,895,896,13,226,897,899,7,133,80,5,283,4,384,886,752,383,442]),
  (scl [233,223,-242,-243],[733,714,847,731,721,194,196,846,797,826,193,891,877,190,170,900,100,138,5,7,265,283,221,4,13,893,295,296,445,898,284,18,879,473,285]),
  (scl [223,-242,-243],[733,714,847,731,721,194,196,846,797,826,193,170,891,901,187,107,144,157,181,5,7,206,207,283,4,875,201,717,203,298,299,302,324,760,442,9,383]),
  (scl [-242,-243],[714,733,716,196,194,721,731,847,170,902,31,55,60,65,69,42,5,7,206,207,265,221,325,421,423,13,220,723,226,237,391,301,496,870,796,378,482,12,17,258,11,762,736,827,828,883,484,823,761,358,585,262,263,737,654,779,786,784,785,768,280,9,14,47]),
  (scl [-20,-8,237,232,231,-223,233],[716,733,714,265,207,206,221,325,421,423,13,220,723,226,237,391,301,496,870,796,378,482,12,17,258,11,762,736,827,828,484,823,761,358,585,779,787,786,784,785,783,768,280,622,9,43,47,883,262,263,14]),
  (scl [-50,-28,-37,-8,240,237],[383,729,242,357,17,277,278,632,18]),
  (scl [-37,61,235,234,229,-8,240,237,232,231,233],[716,824,833,207,206,204,718,262,263,297,306,737,752,385,650,302,758,637,9,420,457,383,905,13,723,226,236,237,11,17,389,493,761,358,856,12,238,730,280,655,775,380,654,823,14,804,682,712,15]),
  (scl [42,45,43,36,44,38,37,230,32,231],[716,887,760,885,11,10,315]),
  (scl [-42,233],[723,588,13]),
  (scl [45,44,-50,37,229,230,-8,231,42],[716,831,378,459,848,670,587,265,207,206,907,11,212,720,266,268,386,9])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-45,47,232,48],[308,390,12]),
  (scl [-50,37,229,230,-8,232,231,42],[760,265,725,227,587,669,670,910,881,909,12,272,290,756,10]),
  (scl [45,29,26,36,43,37,229,230,-8,231,42],[716,762,650,265,207,206,907,11,212,720,266,268,386,9]),
  (scl [37,236,229,230,-8,237,232,231,233],[908,725,911,13,236,237,391,843,666,301,17,378,243,912,642,281,724,649,910,16,686]),
  (scl [-223,233,-243],[847,731,721,194,196,714,733,31,55,60,69,70,5,206,207,904,7,129,32,37,38,39,913,204,718,297,306,752,385,906,650,302,637,258,420,9,457,259,257,383,889,442]),
  (scl [-28,-8,45,231,-37,233,-243],[193,826,797,846,196,733,714,914,283,4,284,752,637,457,718,650,259,257,383,442,878,889,7,139]),
  (scl [-232,-229,142,-2,233,-243],[733,714,196,139,154,7,893]),
  (scl [-20,232,237,142,-2,-8,230,233],[893,876]),
  (scl [-8,230,45,231,-37,233,-243],[846,797,826,193,716,196,733,714,752,637,302,385,306,297,718,204,914,908,725,206,207,283,650,457,4,11,284,389,915,384,9,159,916,917,7,121,894,13,227,729,242,12,17,710,761]),
  (scl [230,45,231,-37,233,-243],[847,731,721,194,733,714,196,914,918,5,81,101,114,7,892,221,788,13,899]),
  (scl [232,-2,-51,-20,237,-33,48],[421,237,17,423,325,12,870,438,484,472,788,442]),
  (scl [45,231,-37,233,-243],[196,716,846,797,826,193,733,714,847,731,721,194,752,637,302,385,306,297,718,204,914,908,725,919,169,129,7,221,421,482,13,237,391,17,11,761,467,371,4,304,305,920,101,149,5,9,915]),
  (scl [-45,25,48,-243],[847,731,721,194,733,714,196,308,390,420,5,81,101,7,12,325]),
  (scl [-37,233,-243],[733,714,847,731,721,194,196,846,797,826,193,914,908,725,752,302,922,921,174,177,95,134,5,7,283,221,4,13,920]),
  (scl [-8,-20,232,233,-243],[846,797,826,193,733,714,423,908,725,325,12,475,221,13,757,756,736,666,923,760,914,265,283,10,4,169,870]),
  (scl [-52,-143,-142,241,-49,-51,-20],[514,515,516,517,518,519,520,521,522,523,19]),
  (scl [-53,-2,-142,-49,-51,-20,242],[384,414,438,508,780,781,782,20]),
  (scl [-2,234,-81,-142,241,-49,-51,-20,37,242],[480,280,842,358,785,786,783,784,779,438,487,384,508,609,414,823,925,926,14,505,506,507,20]),
  (scl [-20,232,233,-243],[847,731,721,194,733,714,846,797,826,193,923,914,908,725,903,221,325,421,423,13,12,237,842,924,5,113,114,892,17,779,787,788,480,784,783,786,785,358,899,280,167,927,4,663,503,556,557,253,823,14]),
  (scl [232,233,-243],[196,714,733,847,731,721,194,846,797,826,193,923,914,928,7,129,134,147,81,5,283,886,4]),
  (scl [233,-243],[847,731,721,194,196,846,797,826,193,733,714,908,914,923,929,183,101,139,174,5,7,265,283,221,421,482,4,13,284,237,391,666,796,17,759,907,163,893,487,609]),
  (scl [-243],[733,714,847,731,721,194,196,846,797,826,193,903,930,187,188,65,108,145,166,182,5,7,283,491,325,421,423,4,284,875,203,760,451,878,725,442,12,472,611,484,17,393,394,489,490,20]),
  (scl [142,237,-49,-37,-8,-2,-20,-233],[733,714,806,307,749,385,306,297,718,204,491,206,304,421,287,484,9,17,157,393,394,489,490,20]),
  (scl [-142,-49,-37,-8,-2,-20],[842,590,284,767,384,611,609,610,871,764]),
  (scl [-37,-8,-2,-20,-233,232],[733,714,206,806,304,423,325,204,718,297,306,385,749,307,451,725,12,933,287,932,9,155]),
  (scl [-237,-8,-2,-20,-233,232],[733,714,934,760,185,164,875]),
  (scl [230,-8,-2,-20,-233,232],[733,714,824,833,931,934,760,813,265,494,447,439,806,423,325,875,872,184,12,725,444,625,234,311,323,361,485,607,377,10,271,592,413,419,15,492,566,567,21]),
  (scl [-48,240,237,-8,-2,-20],[931,813,494,445,421,725,444,451,377,458,401,403,17,18,817,814,473,286,815,816,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-8,-2,-20,-233,232],[733,714,445,439,304,423,325,206,284,934,935,936,165,150,937,12,734,827,828,842,862,454,711,831,459,585,584,18,378,9,473,259,450,838,472]),
  (scl [-142,37,-78,-49,45,231,230,234,-20],[842,502,734,485,309,779,787,453,480,481,804,907,280,410,318,835,805,555,317,554,750,754,14]),
  (scl [37,24,-78,-49,45,231,230,229,237,234,-2,-20],[822,842,502,734,485,862,828,827,309,304,421,939,287,484,17,668,907,312,321,709,9]),
  (scl [24,-78,-49,45,231,230,229,237,234,8,-2,-20],[862,842,828,827,304,822,940,297,752,385,305,9,287,788,838,442,472]),
  (scl [48,231,230,229,237,240,234,8,-2,-20,232],[445,439,423,325,910,12,309,734,842,454,711,485,502,18,473,941,718,719,300,907]),
  (scl [32,39,35,230,34,38,37,36],[10,760]),
  (scl [-2,-20,-233,232],[847,731,721,194,733,714,304,445,938,5,102,106,105,83,86,93,942,725,424,444,625,311,323,361,374,382,460,485,480,377,458,614,287,376,403,762,18,821,9,321,305,778,943]),
  (scl [-224,-48,30,26,27,31,25,2,-20,-233],[733,714,846,797,826,193,424,480,725,485,27,83,4,367,387,456,455,623,9]),
  (scl [-34,-20,-233,232],[847,731,721,194,846,797,826,193,733,714,944,423,422,421,325,210,214,249,251,252,756,417,497,832,853,12,725,424,704,485,945,5,283,399,258,451,664,4,415,762,61,63,64,254,378,401,17,243,576,575,577,818,16,14,286,412]),
  (scl [-39,-20,232],[423,325,361,475,725,12]),
  (scl [-35,-20,232],[423,325,311,501,725,842,12]),
  (scl [-38,-20,232],[423,325,323,502,725,842,12]),
  (scl [-32,2,-233],[847,731,721,194,846,797,826,193,714,733,265,463,5,4,27]),
  (scl [-237,2,-233],[733,714,847,731,721,194,846,797,826,193,105,64,5,4,283]),
  (scl [-78,54,-49,-41,-28,-37,66,235,234,61,-8,-20],[824,833,493,383,399,752,758,415,737,263,262,274,275,743,819,820,14,246,381,412,551,15]),
  (scl [-80,231,229,236,235,234,61,-8,230,32,34,-20,232],[824,716,399,207,206,949,948,947,423,422,325,728,398,401,668,850,378,943,264,762,262,263,297,306,737,752,385,749,451,650,302,758,457,725,420,9,415,11,12,383,763,320,322,952,16,280,775,581,769,580,14]),
  (scl [-37,-81,229,61,-8,-20,232],[207,206,423,325,204,718,297,306,752,385,749,451,302,725,9,12,484,823,768]),
  (scl [-8,230,-20,-233,232],[846,797,826,193,733,714,944,951,950,949,948,947,946,423,421,325,283,258,4,61,62,63,46,54,953,17,954,943,453,625,484,12]),
  (scl [-36,-81,-20,232],[423,325,453,625,484,12]),
  (scl [-81,-3,230,32,34,-20,232],[949,948,947,423,325,956,943,371,366,499,484,12]),
  (scl [61,60,63,62,55,57,56,-49,59,53,52,58,234],[823,14]),
  (scl [230,-20,-233,232],[847,731,721,194,733,714,846,797,826,193,824,833,944,951,950,949,948,947,946,423,422,421,325,955,5,27,102,103,104,83,4,367,387,452,957,17,728,398,668,850,943,456,718,262,263,297,306,737,752,385,749,371,302,758,467,499,9,12,800,801,825,799,803,834,320,322,740,842,16,547,613,274,958,370,372,802,549,15]),
  (scl [-20,-233,232],[194,721,731,847,193,826,797,846,714,733,944,959,51,86,4,5,283]),
  (scl [-79,-143,-141,-142,-28,240],[395,396,397,411,18]),
  (scl [-49,-81,-144,-141,-142,-28,-8],[931,817,842,768,841,761,631,672,675,674,673,21]),
  (scl [-46,43,45,44,231],[716,389,589,11]),
  (scl [-47,-81,43,45,44,-37,-2,231],[716,718,313,643,11]),
  (scl [-37,-233,232],[193,826,797,846,196,733,714,194,721,731,847,960,7,76,5,36,283,4,284,806,207,206,131,119,142,141,143,204,718,297,306,752,385,849,307,637,420,9,457,287,383,257,850,611,961,17,243,962,285,963,964,12,725,424,624,704,852,16])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-28,76,-48,37,-2,-8,236,240,230],[725,311,704,625,624,424,284,265,720,287,257,787,292,943,853,16,851,855,681,854,18]),
  (scl [-34,-78,28,44,-48,26,25,-2,-8,229,235],[824,833,831,378,459,725,607,234,392,806,207,206,214,413,9,409,840,703,15]),
  (scl [-30,69,34,-78,-48,37,-2,-8,235,230],[824,833,725,607,311,234,625,806,265,212,840,703,943,15,291]),
  (scl [-31,34,-48,37,32,230],[725,311,625,213,266,943]),
  (scl [-78,28,44,-48,26,25,37,-2,-8,229,235,230],[831,378,459,392,265,207,206,967,969,9,409,968]),
  (scl [76,44,-48,26,25,37,-2,-8,229,236,235,240,230],[824,833,831,378,459,725,607,311,234,704,625,624,424,392,806,265,207,206,966,970,16,853,969,9,212,409,840,943,291,293,15]),
  (scl [-76,79,237],[243,398,17]),
  (scl [-48,26,25,37,-2,-8,229,237,236,235,240,230],[265,725,424,624,625,704,726,311,972,971,272,290,650,943,762,853,378,16,379,419,286,568,400,789,2,418]),
  (scl [-42,49,48,232],[313,589,12]),
  (scl [-46,36,42,43,45,37,32,231,230],[688,881]),
  (scl [-160,-80,-159,-127,240],[648,647,404,405,18]),
  (scl [-44,49,48,43,45,-233,232],[194,721,731,847,193,196,733,714,826,797,846,974,965,960,7,36,76,5,283,4,265,131,142,141,143,124,272,290,650,762,300,378,379,975,12,229,314,316,591,943,853,419,866,462,17,976,972,16,400,286,568]),
  (scl [49,48,26,45,-233,232],[193,826,797,846,196,733,714,194,721,731,847,716,960,7,76,5,457,965,36,283,4,131,119,124,974,977,11,831,558,378,912]),
  (scl [26,25,-233,232],[193,826,797,846,196,733,714,194,721,731,847,960,7,76,5,420,965,36,283,4,265,207,206,119,142,141,140,143,124,973,978,756,475,828,842,501,585,558,943,212,446,777,720,9]),
  (scl [-26,-233,232],[194,721,731,847,193,196,733,714,826,797,846,960,7,36,76,5,283,4,224,460,863,705,725,12,406,665]),
  (scl [48,-233,232],[193,826,797,846,196,733,714,194,721,731,847,824,833,960,7,76,5,980,979,408,276,273,269,261,222,210,209,965,36,283,4,806,265,142,140,124,978,12,229,314,652,943,865,15,230,728,17]),
  (scl [-233,232],[833,824,193,826,797,846,194,721,731,847,714,733,196,960,7,124,36,76,140,5,265,283,4,806,965,980,979,209,210,261,269,276,408,981,725,234,311,607,15,943,839]),
  (scl [-25,47,-8,232],[982,908,725,222,273,12]),
  (scl [-229,-227,230,37,-8,-2,232],[733,714,982,117,120,886]),
  (scl [-38,230,37,26,-8,-2,232],[196,206,304,982,212,266,268,446,777,949,720,7,984,9,983,227,639,13]),
  (scl [-39,26,-8,-2,232],[196,733,714,457,206,304,982,908,725,213,248,290,369,776,475,627,656,292,947,885,12,787,7,117,227,287,13,9,658]),
  (scl [-34,230,37,26,-8,-2,232],[196,733,714,457,284,206,304,982,908,725,210,214,249,756,629,12,227,229,325,13,7,237,388,844,640,659,984,884,9,132,287,257,17,487]),
  (scl [-35,232],[982,908,725,314,501,688,842,12]),
  (scl [-36,233],[666,670,13]),
  (scl [230,37,26,-8,-2,232],[986,265,982,989,988,985,987,943]),
  (scl [-49,-81,-50,-2],[842,710,761]),
  (scl [-50,-230,43,-8,-2,232],[196,733,714,982,908,725,221,227,729,242,7,910,122,127,17,991,12,963,650,762,378,379,407]),
  (scl [47,231,49,44,43,232],[982,908,725,910,12,963])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [237,49,-230,43,-8,-2,232],[196,733,714,716,982,992,13,843,378,762,650,237,236,908,972,17,870,7,126,122,993,316,591,686,761,11,642,649,16]),
  (scl [49,-230,43,-8,-2,232],[733,714,196,982,992,13,843,378,762,650,994,127,160,7,993,325]),
  (scl [-30,68,67,235,-41,65,-51,-8,-2],[824,833,616,806,409,867,15]),
  (scl [-227,-41,31,25,65,-51,-230,37,26,-8,-2],[733,714,585,843,378,762,237,236,284,206,304,125,127,116,17,761,238,655,996,9,287,257,487]),
  (scl [37,26,-8,-2,232],[196,733,714,457,206,304,982,990,992,13,843,378,762,995,740,827,828,842,585,997,7,870,496,438,151,9,472,450]),
  (scl [-20,-51,-230,-49,-37,-8,-2,232],[733,714,752,982,908,725,920,933,168,893]),
  (scl [-230,-49,26,-8,-2,232],[196,733,714,806,998,307,385,306,297,718,204,457,284,206,304,982,992,13,236,237,999,7,127,116,128,17,9,894,383,257,962]),
  (scl [142,-37,-51,-2,-227,-8,-49],[733,714,297,843,378,762,284,842,585,207,206,862,828,827,287,894,9,121]),
  (scl [-37,-51,-2,-227,-8,-49],[284,842,590,752,1001,384,609,611,610,383,764,1,636]),
  (scl [-51,-2,-227,-8,230,-49],[733,714,842,558,284,265,501,862,475,756,236,237,1002,998,943,136,759,17]),
  (scl [-227,37,-232,-2,-8,-49],[733,714,842,558,265,501,475,756,308,123,1003,135,118,130,943,908,13,909,272]),
  (scl [37,-232,-2,-8,-49],[196,733,714,842,585,207,206,862,828,827,760,1004,7,221,872,584,734,161,149,831,459,13,378,9,438,450,472]),
  (scl [-20,-232,-2,-8,-49],[733,714,1005,297,718,204,842,585,207,206,862,828,827,221,933,287,651,9,472,152,438,13]),
  (scl [-232,-2,-8,-49],[196,733,714,842,585,207,206,862,828,827,1005,204,718,297,1006,7,123,1003,135,136,118,137,13,9,905]),
  (scl [-227,-2,-8,-49],[733,714,862,1007,998,849,297,718,204,1000,982,284,842,590,585,207,206,828,827,309,308,1003,13,729,242,991,17,120,132,9,287,257,764,889]),
  (scl [-2,-8,-49],[196,733,714,842,585,207,206,862,828,827,1007,982,998,1000,204,718,297,1008,7,933,287,917,893,9,158]),
  (scl [-229,-20,232,-223,-8],[733,714,982,48,44,904]),
  (scl [-69,124,125,-51,-20,-8,-49],[931,739,772,771,770,21]),
  (scl [-72,62,60,234,-141,55,-51,-37,61,-49],[824,752,758,737,263,262,245,255,260,958]),
  (scl [66,67,68,75,236,235,234,-28,-51,-20,-37,-8,-49],[824,833,748,747,1011,383,752,758,399,415,422,737,263,262,1009,258,823,842,740,322,320,952,16,765,766,1012,15,412,479,712,958]),
  (scl [-66,124,125,-51,-20,-8,-49],[931,739,772,774,773,21]),
  (scl [-67,62,60,234,55,-51,-37,61,-49],[824,752,758,737,263,262,247,381,256,958]),
  (scl [75,236,235,234,-28,-51,-20,-37,-8,-49],[824,1009,258,823,842,748,747,1014,952,752,758,399,415,422,322,320,16,765,766,1015,727,1013]),
  (scl [-20,-37,232,-8,-49],[193,826,797,846,824,733,714,752,758,737,297,263,262,718,204,982,1009,258,823,283,4,842,585,207,206,862,828,827,221,421,399,13,415,237,1010,9,954,383,17,66,67,68,1016,280,380,654,775,580,14]),
  (scl [-37,232,-8,-49],[193,826,797,846,196,714,733,982,1009,258,283,4,1017,7,32,34,37,40,41,38,906]),
  (scl [-223,237,37,-227,233,-8],[714,733,33,35,32,34,39,913]),
  (scl [-26,233,-8],[301,848,13]),
  (scl [-227,-223,37,233,-8],[714,733,40,1019])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [232,37,233,-8],[846,797,826,193,196,733,714,1020,908,725,283,265,998,4,1021,7,221,325,423,949,13,12,883,52,49,904]),
  (scl [-223,37,233,-8],[733,714,196,1022,1020,457,989,908,35,45,50,53,7,221,482,13,831,796,378,912]),
  (scl [-230,-20,-61,-2,-232,37,233],[733,714,221,13,237,421,163,162,893,17,609,487]),
  (scl [-81,-20,-61,-2,-232,37,43,233,32],[733,714,1024,221,13,796,908,482,989,759,907,173,893,609,487]),
  (scl [-20,37,233,-8],[193,826,797,846,733,714,283,1023,4,284,1022,1020,457,989,908,265,221,421,482,13,831,237,796,378,1024,1025,17,172,153,912]),
  (scl [-51,37,233,-8],[193,826,797,846,196,714,733,1022,1026,7,130,118,136,123,283,1023,4,284,1020,457,989,908,265,236,237,843,17,378,759,912,250,420,641,276,943,787,461,488]),
  (scl [37,233,-8],[846,797,826,193,196,733,714,1020,457,989,908,283,1022,1023,4,1026,7,123,136,118,130,1027,13,729,242,17,868,912,378,379,407]),
  (scl [-229,-50,49,44,43],[196,733,714,221,7,227,117,118,993]),
  (scl [-50,-2,233,-8],[196,733,714,1009,1028,752,302,718,650,385,306,297,204,1020,457,207,206,221,227,729,242,7,1029,9,287,416,17,136,132,993]),
  (scl [-28,-51,-2,-37,-8],[931,795,748,772,752,287,383,634,845,635,21]),
  (scl [-2,233,-8],[733,714,196,1028,752,302,385,306,297,718,204,1020,908,725,207,206,284,1030,13,1031,384,9,894,154,158,121,920,7]),
  (scl [-229,-223,-8],[714,733,196,45,32,1010,7]),
  (scl [-20,49,232,48],[325,423,12]),
  (scl [232,233,-8],[193,826,797,846,196,714,733,283,1032,4,1033,258,1028,908,725,1018,1034,7,41,34,37,40,38,906]),
  (scl [-51,233,-8],[824,196,714,733,193,826,797,846,716,931,1028,718,650,752,302,420,908,1020,457,283,1032,4,1035,53,11,35,7,58,57,297,385,306,207,206,204,1033,9,383,258,758,737,263,262,236,237,772,748,634,845,17,817,761,358,21,280,380,769,775,580,582,14]),
  (scl [233,-8],[846,797,826,193,733,714,283,207,206,1020,1028,204,718,297,306,752,385,302,1032,4,1033,9,1035,58,59,1036,905,13]),
  (scl [-37,-8],[196,714,733,193,826,797,846,716,283,1037,982,56,4,284,806,135,7,171,152,207,206,204,718,297,306,752,385,749,849,307,451,9,457,420,287,383,257,11,611,610,767,442,1]),
  (scl [45,29,26,-8],[193,826,797,846,714,733,196,716,1037,982,135,7,762,451,650,457,1038,283,56,4,171,161,152,11,912,558]),
  (scl [-124,-67,36,-25,39,34,-8],[193,826,797,846,714,733,196,1038,1037,982,135,7,283,56,4,161,265,809,812,943]),
  (scl [-81,-45,39,34,-8],[196,714,733,193,826,797,846,824,833,931,420,276,645,586,279,1038,283,1037,982,56,4,135,7,813,494,447,806,178,161,265,817,230,15,810,1040,21,808,811,943]),
  (scl [29,26,-8],[196,714,733,193,826,797,846,824,833,931,457,1038,283,1037,982,56,4,135,7,813,494,447,421,284,806,171,179,178,161,265,762,650,451,884,885,1039,279,420,586,645,276,1041,17,728,15,807,810,1040,21,808,811,943]),
  (scl [-29,-8],[196,714,733,193,826,797,846,931,283,1037,982,56,4,135,7,813,494,445,421,179,180,378,822,379,401,403,458,17,18,817,814,473,286,815,816,21]),
  (scl [-8],[733,714,846,797,826,193,196,824,833,283,1037,982,178,56,135,4,7,806,447,1043,1042,294,468,288,289,705,15,478]),
  (scl [224],[1044,194,721,731,847,5]),
  (scl [-233],[1045,733,714,982,96]),
  (scl [-42],[1046,908]),
  (scl [-36],[1046,989]),
  (scl [-48],[1047,725])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-232,240,-20,-2],[1044,1046,1045,733,714,716,1047,1048,221,13,445,296,295,18,473,741,893,480,280,787,477,786,788,779,796,391,482,97,85,92,11,838,472,442,752,907,318,753,791,792,793,345,794,835,14]),
  (scl [-230,240,-20,-2],[1049,1046,1044,1045,733,714,893,788,221,13,1050,1034,438,472,442,752,237,421,88,87,90,91,17,927]),
  (scl [240,-20,-2],[1046,1044,1049,1045,733,714,221,13,296,295,445,893,18,779,787,788,480,786,473,477,280,741,1050,1034,842,438,784,785,783,472,442,752,1051,883,898,318,735,791,793,110,958]),
  (scl [-20,-2],[1046,1045,733,714,1049,221,421,13,237,796,1052,89,94,99,109,111,1034,920,17,438,752,484,472,483,939,473]),
  (scl [-49,61,-51,37,-142,-227],[733,714,1045,850,79,236,17,787,477,779,73,77,842,883,804,358,761,318,753,755,857,805,555,280,958]),
  (scl [-51,37,-142,-2],[196,733,714,1045,1047,716,787,271,850,1053,7,79,74,78,75,236,391,972,17,487,609,1054,993,316,591,686,761,11,642,649,16]),
  (scl [-50,-142,237],[850,242,416,17]),
  (scl [-49,61,-81,-37,-51,-142,234],[836,752,737,263,262,787,779,842,823,804,358,761,858,280,380,14]),
  (scl [-142,-2],[196,733,714,1045,1044,1046,1053,7,79,74,78,77,75,787,850,788,271,1056,13,236,391,1055,972,17,752,442,472,611,1057,993,316,591,964,686,642,649,16]),
  (scl [-37,-2],[196,733,714,1045,1058,287,1053,7,72,806,304,204,718,297,306,752,385,305,307,637,9]),
  (scl [-23,-2],[196,733,714,1045,1048,1059,1053,7,75,988,73,321,368,778,830,943]),
  (scl [-27,-2],[196,733,714,1045,1048,1059,1053,7,75,988,73,248,249,268,709,943]),
  (scl [-30,-51,-2],[196,733,714,1045,1047,1048,1049,391,1059,1053,7,75,988,73,74,212,303,312,885,907,943,910,659]),
  (scl [-31,-2],[196,733,714,1045,1048,1059,1053,7,75,988,73,213,214,266,486,943]),
  (scl [-25,-51,-2],[196,733,714,1045,1049,1048,1059,1053,7,75,988,73,210,827,837,628,369,12,943,639]),
  (scl [29,26,-51,-2],[196,733,714,1045,1064,1062,1063,1061,1060,1058,287,1053,7,72,304,762,9]),
  (scl [-29,-51,-2],[196,733,714,1045,1048,1049,1059,1053,7,75,988,73,215,776,777,883,943,629,844,12]),
  (scl [-51,-2],[196,733,714,1045,1049,1047,716,1053,7,79,74,78,75,236,237,391,972,17,1066,1065,862,863,705,12,280,742,316,708,686,761,16,11,642]),
  (scl [-2],[196,1045,714,733,1046,304,1053,7,75,72,74,79,73,1058,287,1059,1060,1061,1063,1067,13,882,215,719,312,628,864,9]),
  (scl [49,-50],[196,733,1045,714,193,1068,826,797,846,1049,1047,1048,221,7,22,4,463,227,75,910,73,74,669,587,993,12,449,881,752]),
  (scl [-37,-50,29,26],[193,1068,826,797,846,196,733,714,1045,729,242,221,7,79,17,1069,842,761,861,828,827,22,4,387,367,72,762,297,371,9,860]),
  (scl [-50,29,26],[196,1045,714,733,846,797,826,1068,193,1048,762,221,669,7,72,22,73,4,367,387,463,1069,756,475,827,828,861,1070,943,212,829,9]),
  (scl [-230,142,-51],[1045,714,733,196,1049,237,236,85,88,73,17,7,484,1034]),
  (scl [44,-39,43],[196,733,714,1045,1047,885,92,74,947,7]),
  (scl [-39,43],[290,1073]),
  (scl [38,35,31,28,229,25,-3,37,29,26],[1046,1048,1047,716,1049,1045,733,714,1071,13,663,1072,463,387,367,391,1074,762,883,943,249,315,629,464,9,303,659,11,12,92]),
  (scl [-38,31,28,229,25,-3,29,26],[387,367,762,212,268,9]),
  (scl [31,28,229,25,-3,37,29,26],[1045,714,733,196,387,367,762,1076,1075,208,988,9,75,223,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [45,-35,43,44],[714,733,1045,887,988,92]),
  (scl [-31,230,32,37,43],[1048,1074,214,266,375,614,943,1078]),
  (scl [-35,-28,-3,-51],[1045,714,733,196,391,988,500,75,1078,7,326]),
  (scl [-44,-34,49,-51],[1047,196,1049,1045,714,733,629,482,388,7,12,75]),
  (scl [-28,230,-3,37,-51],[1048,1047,716,1045,714,733,1049,196,463,391,1074,829,883,1080,943,315,464,1081,11,92,74,1034,7]),
  (scl [-229,142,-51],[1045,733,714,196,1049,237,236,72,82,84,7,17,1034,484]),
  (scl [232,-25,230,32,37,-51],[1049,1048,837,827,210,391,1074,988,12,943,639]),
  (scl [-3,37,29,26],[1046,1045,733,714,196,716,1047,1071,13,391,463,663,1072,1079,1082,1083,1077,386,373,1084,75,92,7,11,482]),
  (scl [37,29,26],[1046,846,797,826,1068,193,1045,714,733,196,1049,716,1047,1048,1071,13,391,237,236,1085,4,22,26,28,29,25,24,7,17,482,796,1034,949,11,907,484,358,761,318,735,753,791,793,794,835,779,786,280,823,14]),
  (scl [-22,104,-142,240,-51],[347,362,363,18]),
  (scl [-23,-61,-49,-20,240,-37,-51],[364,752,738,365,333,18]),
  (scl [-223,232,29,26],[1046,1045,714,733,196,1049,931,1086,752,302,1071,13,748,385,306,297,237,236,762,22,28,29,30,23,7,17,1034,739,484,1057,364,1087,1088,9,747,744,745,746,21]),
  (scl [-20,-28,-163,232,-51],[1049,1034,798,842]),
  (scl [-61,-28,-3,-37,-51],[931,748,752,370,372,691,859,694,692,693,21]),
  (scl [-49,61,-81,-163,-3,-51],[842,657,761]),
  (scl [232,29,26],[1046,846,797,826,1068,193,196,1045,714,733,1086,752,302,385,306,297,1071,13,391,237,236,762,1089,4,367,387,366,371,449,1083,9,1090,7,78,74,79,972,17,1091,1092,993,316,686,644,687,685,16]),
  (scl [29,26],[716,1047,196,193,1068,826,797,846,714,733,1045,1046,1071,13,236,237,391,1086,752,1093,26,75,98,92,4,7,17,371,449,796,467,11,761]),
  (scl [-227,-3,43,-29],[1045,714,733,1047,1048,822,623,465,1074,215,204,75,74,73,988,907,943,464]),
  (scl [-49,-3,-51,-29],[196,1045,733,714,456,391,1095,7,480,280,786,787,779,822,465,466,254,253,215,204,842,883,784,785,481,783,556,87,410,958]),
  (scl [-3,-51,-29],[196,1049,1045,733,714,1047,1048,391,822,215,204,465,623,1095,7,796,1096,1034,85,92,907]),
  (scl [-51,-29],[846,797,826,1068,193,1045,714,733,196,1049,215,204,1097,4,22,26,24,7,1034,949,883]),
  (scl [-29],[1046,196,714,1045,733,846,797,826,1068,193,1098,13,221,587,7,22,1095,4]),
  (scl [26],[1099,1094]),
  (scl [-35],[1100,211]),
  (scl [-34],[1100,251]),
  (scl [-33],[1100,637]),
  (scl [-49],[1100,862]),
  (scl [-46],[1100,863])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-32],[1100,864]),
  (scl [-37],[1103,752]),
  (scl [-50],[1104,1069]),
  (scl [51],[1108,1046,13]),
  (scl [-79],[1109,236]),
  (scl [-43],[1109,391]),
  (scl [-39],[1111,1074]),
  (scl [-223],[1045,714,733,196,1049,1104,22,26,7,1034]),
  (scl [3],[1113,193,1068,826,797,846,4]),
  (scl [-75],[1114,1100,653]),
  (scl [67],[1114,1100,706]),
  (scl [-142],[1114,1099,663]),
  (scl [-74],[1116,239]),
  (scl [-78],[1116,1109,751]),
  (scl [-230],[1117,1109,1072]),
  (scl [38],[1120,1106,1112,1101,1048,1107,1102,943]),
  (scl [-44],[1121,272]),
  (scl [-20],[1121,1100,448]),
  (scl [227],[1123,196,7]),
  (scl [-232],[1124,733,714,1045,75]),
  (scl [-236],[1124,733,714,1045,78]),
  (scl [-231],[1124,733,714,1045,74]),
  (scl [-237],[1124,733,714,1045,79]),
  (scl [47],[1125,1104,1049,1105,12]),
  (scl [-76],[1128,1110,972]),
  (scl [-73],[1129,1109,686]),
  (scl [-41],[1129,1109,1121,684]),
  (scl [77],[1131,1119,1118,1126,1130,1115,16])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [45],[1132,716,1111,1047,1122,1127,11]),
  ([],[1133,1134,642])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L000010
namespace FLTrial.K9L000010
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,4,5,6,8,9,10] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨157,-2⟩,⟨156,-1⟩,⟨155,-2⟩],
  .ray [0,2,4,5,6,7,9,10,11] [⟨127,-2⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,3,4,5,6,8,9,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨157,-2⟩,⟨156,-1⟩,⟨201,-2⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,2,4,5],
  .capacity [0,1,2,5,6],
  .capacity [0,1,2,5,7],
  .capacity [0,1,2,5,8],
  .capacity [0,1,2,5,9],
  .capacity [0,1,2,5,10],
  .capacity [0,1,2,5,11],
  .capacity [0,1,2,5,14],
  .capacity [0,1,2,5,17],
  .capacity [0,1,2,5,20],
  .capacity [0,2,4,5,6]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,2,4,5,7],
  .capacity [0,2,4,5,8],
  .capacity [0,2,4,5,9],
  .capacity [0,2,4,5,10],
  .capacity [0,2,4,5,11],
  .capacity [0,2,4,5,12],
  .capacity [0,2,4,5,13],
  .capacity [0,2,4,5,14],
  .capacity [0,2,4,5,17],
  .capacity [0,2,4,5,19],
  .capacity [0,2,5,6,7],
  .capacity [0,2,5,6,8],
  .capacity [0,2,5,6,9],
  .capacity [0,2,5,6,10],
  .capacity [0,2,5,6,11],
  .capacity [0,2,5,6,14]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,2,5,7,8],
  .capacity [0,2,5,7,9],
  .capacity [0,2,5,7,10],
  .capacity [0,2,5,7,14],
  .capacity [0,2,5,8,9],
  .capacity [0,2,5,8,10],
  .capacity [0,2,5,8,20],
  .capacity [0,2,5,9,10],
  .capacity [0,2,5,9,11],
  .capacity [0,2,5,9,14],
  .capacity [0,2,5,9,17],
  .capacity [0,2,5,9,20],
  .capacity [0,2,5,10,11],
  .capacity [0,2,5,10,12],
  .capacity [0,2,5,10,13],
  .capacity [0,2,5,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,2,5,10,20],
  .capacity [0,2,5,11,14],
  .capacity [0,2,5,12,14],
  .capacity [0,2,5,13,14],
  .capacity [0,2,5,14,20],
  .capacity [0,2,5,17,20],
  .capacity [0,5,17,19,20],
  .capacity [1,2,4,5,6],
  .capacity [1,2,4,5,7],
  .capacity [1,2,4,5,8],
  .capacity [1,2,4,5,9],
  .capacity [1,2,4,5,10],
  .capacity [1,2,4,5,11],
  .capacity [1,2,4,5,13],
  .capacity [1,2,4,5,14],
  .capacity [1,2,4,5,19]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [1,2,4,5,20],
  .capacity [1,2,5,6,9],
  .capacity [1,2,5,6,10],
  .capacity [1,2,5,6,14],
  .capacity [1,2,5,7,9],
  .capacity [1,2,5,7,10],
  .capacity [1,2,5,7,11],
  .capacity [1,2,5,7,14],
  .capacity [1,2,5,7,17],
  .capacity [1,2,5,7,18],
  .capacity [1,2,5,7,19],
  .capacity [1,2,5,8,9],
  .capacity [1,2,5,8,10],
  .capacity [1,2,5,8,17],
  .capacity [1,2,5,8,20],
  .capacity [1,2,5,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,2,5,9,11],
  .capacity [1,2,5,9,14],
  .capacity [1,2,5,9,17],
  .capacity [1,2,5,9,19],
  .capacity [1,2,5,9,20],
  .capacity [1,2,5,10,11],
  .capacity [1,2,5,10,12],
  .capacity [1,2,5,10,13],
  .capacity [1,2,5,10,14],
  .capacity [1,2,5,10,17],
  .capacity [1,2,5,10,19],
  .capacity [1,2,5,10,20],
  .capacity [1,2,5,11,17],
  .capacity [1,2,5,11,18],
  .capacity [1,2,5,14,17],
  .capacity [1,2,5,14,19]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,2,5,14,20],
  .capacity [1,2,5,18,20],
  .capacity [1,2,17,19,20],
  .capacity [2,4,5,6,7],
  .capacity [2,4,5,6,8],
  .capacity [2,4,5,6,9],
  .capacity [2,4,5,6,10],
  .capacity [2,4,5,6,14],
  .capacity [2,4,5,6,17],
  .capacity [2,4,5,7,8],
  .capacity [2,4,5,7,9],
  .capacity [2,4,5,7,10],
  .capacity [2,4,5,7,12],
  .capacity [2,4,5,7,13],
  .capacity [2,4,5,7,14],
  .capacity [2,4,5,7,17]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [2,4,5,7,20],
  .capacity [2,4,5,8,9],
  .capacity [2,4,5,8,10],
  .capacity [2,4,5,8,14],
  .capacity [2,4,5,8,19],
  .capacity [2,4,5,8,20],
  .capacity [2,4,5,9,10],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,9,17],
  .capacity [2,4,5,9,19],
  .capacity [2,4,5,9,20],
  .capacity [2,4,5,10,12],
  .capacity [2,4,5,10,13],
  .capacity [2,4,5,10,14],
  .capacity [2,4,5,10,17],
  .capacity [2,4,5,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [2,4,5,10,20],
  .capacity [2,4,5,14,19],
  .capacity [2,4,5,14,20],
  .capacity [2,4,17,19,20],
  .capacity [2,5,6,7,9],
  .capacity [2,5,6,7,10],
  .capacity [2,5,6,7,14],
  .capacity [2,5,6,9,10],
  .capacity [2,5,6,9,14],
  .capacity [2,5,6,9,17],
  .capacity [2,5,6,10,14],
  .capacity [2,5,6,10,17],
  .capacity [2,5,6,10,19],
  .capacity [2,5,6,14,17],
  .capacity [2,5,6,14,20],
  .capacity [2,5,7,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [2,5,7,9,10],
  .capacity [2,5,7,9,14],
  .capacity [2,5,7,9,17],
  .capacity [2,5,7,10,14],
  .capacity [2,5,7,10,17],
  .capacity [2,5,7,10,20],
  .capacity [2,5,7,11,20],
  .capacity [2,5,7,14,17],
  .capacity [2,5,7,14,20],
  .capacity [2,5,7,19,20],
  .capacity [2,5,8,9,10],
  .capacity [2,5,8,9,14],
  .capacity [2,5,8,9,17],
  .capacity [2,5,8,9,20],
  .capacity [2,5,8,10,17],
  .capacity [2,5,8,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,5,8,14,20],
  .capacity [2,5,9,10,12],
  .capacity [2,5,9,10,14],
  .capacity [2,5,9,10,17],
  .capacity [2,5,9,10,19],
  .capacity [2,5,9,10,20],
  .capacity [2,5,9,14,20],
  .capacity [2,5,10,12,13],
  .capacity [2,5,10,13,14],
  .capacity [2,5,10,13,17],
  .capacity [2,5,10,13,20],
  .capacity [2,5,10,14,20],
  .capacity [2,5,14,17,20],
  .capacity [2,5,18,19,20],
  .capacity [2,9,14,19,20],
  .capacity [5,8,9,17,19]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [-1,-7,-12,-19,16,-21]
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

end FLTrial.K9L000010

namespace FLTrial.K9RefinedL01101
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
  scl [-127,-139,-138,-137,-136,-149,-148],
  scl [-127,-139,-138,-137,-136,-149,-168],
  scl [-127,-139,-138,-137,-136,-169,-168],
  scl [-127,-153,-152,-151,-150,-169,-168],
  scl [223,1,2,3,4,5,6],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120]
]
noncomputable def baseTableC1 : List Clause := [
  scl [243,121,122,123,124,125,126],
  scl [-223,-226,-227,-228,-229],
  scl [-223,-226,-227,-228,-231],
  scl [-223,-226,-227,-228,-233],
  scl [-223,-226,-227,-228,-240],
  scl [-223,-226,-227,-229,-233],
  scl [-223,-226,-227,-231,-237],
  scl [-223,-226,-227,-232,-237],
  scl [-223,-226,-227,-233,-237],
  scl [-223,-226,-227,-233,-243],
  scl [-223,-226,-227,-234,-237],
  scl [-223,-226,-227,-235,-237],
  scl [-223,-226,-227,-236,-237],
  scl [-223,-226,-227,-237,-239],
  scl [-223,-226,-227,-237,-243],
  scl [-223,-226,-228,-229,-233],
  scl [-223,-226,-228,-229,-240],
  scl [-223,-226,-228,-229,-243],
  scl [-223,-226,-228,-233,-240],
  scl [-223,-226,-237,-240,-243]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-227,-228,-229,-232],
  scl [-223,-227,-228,-229,-233],
  scl [-223,-227,-228,-229,-240],
  scl [-223,-227,-228,-229,-242],
  scl [-223,-227,-228,-231,-240],
  scl [-223,-227,-228,-231,-242],
  scl [-223,-227,-228,-231,-243],
  scl [-223,-227,-228,-232,-233],
  scl [-223,-227,-228,-232,-240],
  scl [-223,-227,-228,-233,-234],
  scl [-223,-227,-228,-233,-235],
  scl [-223,-227,-228,-233,-236],
  scl [-223,-227,-228,-233,-237],
  scl [-223,-227,-228,-233,-239],
  scl [-223,-227,-228,-233,-240],
  scl [-223,-227,-228,-233,-242],
  scl [-223,-227,-228,-233,-243],
  scl [-223,-227,-228,-234,-240],
  scl [-223,-227,-228,-236,-240],
  scl [-223,-227,-228,-237,-240]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-227,-228,-237,-243],
  scl [-223,-227,-229,-232,-233],
  scl [-223,-227,-229,-233,-240],
  scl [-223,-227,-229,-233,-242],
  scl [-223,-227,-229,-233,-243],
  scl [-223,-227,-232,-233,-237],
  scl [-223,-227,-232,-234,-237],
  scl [-223,-227,-232,-235,-237],
  scl [-223,-227,-232,-236,-237],
  scl [-223,-227,-232,-237,-239],
  scl [-223,-227,-232,-237,-240],
  scl [-223,-227,-232,-237,-241],
  scl [-223,-227,-233,-234,-237],
  scl [-223,-227,-233,-235,-237],
  scl [-223,-227,-233,-236,-237],
  scl [-223,-227,-233,-237,-239],
  scl [-223,-227,-233,-237,-240],
  scl [-223,-227,-233,-237,-241],
  scl [-223,-227,-234,-235,-237],
  scl [-223,-227,-234,-236,-237]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-227,-234,-237,-240],
  scl [-223,-227,-235,-237,-240],
  scl [-223,-227,-236,-237,-239],
  scl [-223,-227,-236,-237,-240],
  scl [-223,-227,-237,-242,-243],
  scl [-223,-228,-229,-232,-233],
  scl [-223,-228,-229,-233,-237],
  scl [-223,-228,-229,-233,-240],
  scl [-223,-228,-231,-233,-240],
  scl [-223,-228,-232,-233,-240],
  scl [-223,-228,-233,-234,-240],
  scl [-223,-228,-233,-236,-240],
  scl [-223,-228,-233,-237,-240],
  scl [-223,-228,-233,-240,-242],
  scl [-223,-228,-240,-242,-243],
  scl [-223,-232,-233,-237,-243],
  scl [-226,-227,-228,-240,-243],
  scl [-226,-228,-233,-240,-243],
  scl [-228,-233,-237,-242,-243],
  scl [-1]
]
noncomputable def baseTableC5 : List Clause := [
  scl [7],
  scl [12],
  scl [-19],
  scl [37]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [22,7], ⟨0, 0, [(7,-1),(22,1)]⟩),
  (scl [43,26,12,7], ⟨0, 0, [(7,1),(26,-1),(43,-1)]⟩),
  (scl [28,7,-127], ⟨127, 1, [(7,1),(28,1)]⟩),
  (scl [51,21,7,-28], ⟨28, 1, [(7,-1),(21,1),(51,1)]⟩),
  (scl [33,16,12,-127], ⟨127, 1, [(12,1),(16,1),(33,-1)]⟩),
  (scl [23,12,-28], ⟨28, 1, [(12,1),(23,-1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [37,30,7], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [37,24,7], ⟨0, 0, [(7,1),(24,-1),(37,-1)]⟩),
  (scl [45,26,7], ⟨0, 0, [(7,1),(26,-1),(45,-1)]⟩),
  (scl [51,127,20], ⟨0, 0, [(20,-1),(51,-1),(127,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [2,7], ⟨0, 0, [(2,-1),(7,1)]⟩),
  (scl [41,26,12,7], ⟨0, 0, [(26,-1),(41,1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [57,68,12], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [63,78,16,12], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [77,54,16,12], ⟨0, 0, [(12,1),(54,-1),(77,-1)]⟩),
  (scl [78,-91,16,7], ⟨91, 1, [(7,1),(16,-1),(78,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [104,81,7], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [21,16,-126], ⟨126, 1, [(16,1),(21,-1)]⟩),
  (scl [73,-83,16,7], ⟨83, 1, [(7,-1),(16,1),(73,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [139,12,7,-137], ⟨137, 1, [(7,1),(12,1),(139,1)]⟩),
  (scl [136,16,12,7,-139], ⟨139, 1, [(7,-1),(12,-1),(16,-1),(136,1)]⟩),
  (scl [75,95,7], ⟨0, 0, [(75,1),(95,1)]⟩),
  (scl [95,55,16,12,7], ⟨0, 0, [(55,-1),(95,1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [73,55,16,12], ⟨0, 0, [(55,-1),(73,1)]⟩),
  (scl [74,55,16,12], ⟨0, 0, [(55,-1),(74,1)]⟩),
  (scl [77,55,16,12], ⟨0, 0, [(16,1),(55,-1),(77,-1)]⟩),
  (scl [70,56,12], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [75,42,16], ⟨0, 0, [(16,1),(42,-1),(75,-1)]⟩),
  (scl [80,55,16,12], ⟨0, 0, [(12,1),(55,-1),(80,-1)]⟩),
  (scl [138,7,-139], ⟨139, 1, [(7,-1),(138,1)]⟩),
  (scl [79,102,7], ⟨0, 0, [(79,-1),(102,1)]⟩),
  (scl [80,103,7], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [80,102,7], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [51,-78,148,139,16,12,7], ⟨78, 1, [(7,1),(12,1),(16,1),(51,-1),(139,2),(148,-1)]⟩),
  (scl [81,118,12,7], ⟨0, 0, [(81,1),(118,-1)]⟩),
  (scl [81,16,12,7,123], ⟨0, 0, [(81,1),(123,-1)]⟩),
  (scl [80,120,139,12], ⟨0, 0, [(12,-3),(80,-3),(120,3),(139,1)]⟩),
  (scl [80,117,12,7], ⟨0, 0, [(80,1),(117,-1)]⟩),
  (scl [105,20,7], ⟨0, 0, [(7,1),(20,-1),(105,-1)]⟩),
  (scl [150,16,12,7,-153], ⟨153, 1, [(7,-1),(12,-1),(16,-1),(150,1)]⟩),
  (scl [66,-85,7], ⟨85, 1, [(7,1),(66,-1)]⟩),
  (scl [52,12], ⟨0, 0, [(12,-1),(52,1)]⟩),
  (scl [127,34,16,12], ⟨0, 0, [(12,1),(16,1),(34,-1),(127,-1)]⟩),
  (scl [70,34,12], ⟨0, 0, [(12,1),(34,-1),(70,-1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [72,62,17,12], ⟨0, 0, [(12,1),(17,-1),(62,1),(72,-1)]⟩),
  (scl [71,56,42,17,12], ⟨0, 0, [(12,1),(17,-2),(42,1),(56,1),(71,-1)]⟩),
  (scl [74,55,12], ⟨0, 0, [(55,-1),(74,1)]⟩),
  (scl [53,127,17,12], ⟨0, 0, [(12,-1),(17,-1),(53,1),(127,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [73,127,59,17,12], ⟨0, 0, [(17,-2),(73,1),(127,1)]⟩),
  (scl [76,56,127,12], ⟨0, 0, [(12,1),(56,1),(76,-1),(127,-1)]⟩),
  (scl [74,56,12], ⟨0, 0, [(56,1),(74,1)]⟩),
  (scl [60,73,12], ⟨0, 0, [(60,1),(73,1)]⟩),
  (scl [60,77,12], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [73,63,127,12], ⟨0, 0, [(63,1),(73,1)]⟩),
  (scl [63,78,12], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [71,57,127,42,17,12], ⟨0, 0, [(12,1),(17,-3),(42,1),(57,1),(71,-1),(127,1)]⟩),
  (scl [62,127,69,12], ⟨0, 0, [(62,1),(69,-1)]⟩),
  (scl [62,51,127,68,12], ⟨0, 0, [(12,-1),(51,-1),(62,-1),(68,1),(127,1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [127,69,17], ⟨0, 0, [(17,-1),(69,-1),(127,1)]⟩),
  (scl [56,78,50,12], ⟨0, 0, [(50,1),(56,1),(78,-1)]⟩),
  (scl [76,51,127,59,17,12], ⟨0, 0, [(12,-1),(17,-1),(51,-1),(59,-1),(76,1),(127,2)]⟩),
  (scl [76,63,51,127,12], ⟨0, 0, [(12,1),(51,1),(63,1),(76,-1),(127,-1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (scl [37,25,7], ⟨0, 0, [(7,1),(25,-1),(37,-1)]⟩),
  (scl [63,127,81,50,16,12], ⟨0, 0, [(12,1),(16,1),(50,-1),(63,1),(81,-1),(127,-1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [127,12,7,-23], ⟨23, 1, [(7,1),(12,1),(127,-1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [77,16,7,-89], ⟨89, 1, [(7,1),(16,-1),(77,1)]⟩),
  (scl [77,127,7,-100], ⟨100, 1, [(7,1),(77,1),(127,-1)]⟩),
  (scl [127,49,7,-101], ⟨101, 1, [(7,1),(49,1),(127,-1)]⟩),
  (scl [80,127,84,-49,16,7], ⟨49, 1, [(7,-1),(16,1),(80,-1),(84,-1),(127,1)]⟩),
  (scl [80,127,96,-49,7], ⟨49, 1, [(7,-1),(80,-1),(96,1),(127,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [51,78,95,7], ⟨0, 0, [(51,1),(78,1),(95,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [127,78,94,7], ⟨0, 0, [(78,1),(94,1)]⟩),
  (scl [75,51,127,94,7], ⟨0, 0, [(75,1),(94,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [59,16,12,7,-130], ⟨130, 1, [(7,1),(12,2),(16,1),(59,1)]⟩),
  (scl [127,-1,130,12,7], ⟨1, 1, [(7,-1),(12,-1),(127,-1),(130,1)]⟩),
  (scl [127,65,78,16], ⟨0, 0, [(16,-1),(65,1),(78,1)]⟩),
  (scl [51,127,81,12,7,-130], ⟨130, 1, [(7,1),(12,1),(51,-1),(81,1),(127,2)]⟩),
  (scl [51,127,85,-70,7], ⟨70, 1, [(7,-1),(51,-1),(85,1),(127,1)]⟩),
  (scl [51,127,97,-70,16,7], ⟨70, 1, [(7,-1),(16,-1),(51,-1),(97,1),(127,2)]⟩),
  (scl [74,-84,16,7], ⟨84, 1, [(7,-1),(16,1),(74,1)]⟩),
  (scl [-74,96,7], ⟨74, 1, [(7,1),(96,-1)]⟩),
  (scl [51,-74,100,7], ⟨74, 1, [(7,1),(51,-1),(100,-1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [51,55,-61,17], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [54,37,17], ⟨0, 0, [(17,-1),(37,1),(54,1)]⟩),
  (scl [68,81,17], ⟨0, 0, [(68,1),(81,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [81,103,7], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [60,78,23,7], ⟨0, 0, [(7,-1),(23,1),(60,1),(78,-1)]⟩),
  (scl [51,66,17], ⟨0, 0, [(17,-1),(51,1),(66,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [57,66,23,7], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [3,7], ⟨0, 0, [(3,-1),(7,1)]⟩),
  (scl [4,7], ⟨0, 0, [(4,-1),(7,1)]⟩),
  (scl [37,26,18], ⟨0, 0, [(18,1),(26,-1),(37,-1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [5,12], ⟨0, 0, [(5,-1),(12,1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [40,26,12,7], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [127,48,18], ⟨0, 0, [(18,-1),(48,-1),(127,1)]⟩),
  (scl [44,26,7], ⟨0, 0, [(7,1),(26,-1),(44,-1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [47,45,21], ⟨0, 0, [(21,-1),(45,1),(47,1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [64,40], ⟨0, 0, [(40,-1),(64,1)]⟩),
  (scl [75,63,40,37,21], ⟨0, 0, [(21,-1),(40,1),(63,1),(75,-1)]⟩),
  (scl [57,127,78,40,37,21], ⟨0, 0, [(40,1),(57,1),(78,-1)]⟩),
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [53,37,16], ⟨0, 0, [(16,-1),(37,1),(53,1)]⟩),
  (scl [51,78,106,33,28,21,16], ⟨0, 0, [(78,1),(106,1)]⟩),
  (scl [51,107,78,33,28,21,16], ⟨0, 0, [(21,-1),(78,1),(107,1)]⟩),
  (scl [51,78,108,33,28,21,16], ⟨0, 0, [(51,1),(78,1),(108,-1)]⟩),
  (scl [51,78,109,33,28,21,16], ⟨0, 0, [(28,-1),(51,1),(78,1),(109,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [112,51,78,33,28,21,16], ⟨0, 0, [(78,1),(112,-1)]⟩),
  (scl [51,78,113,33,28,21,16], ⟨0, 0, [(78,1),(113,-1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [51,69,21,16], ⟨0, 0, [(16,-1),(21,1),(51,1),(69,-1)]⟩),
  (scl [75,81,46], ⟨0, 0, [(46,1),(75,1),(81,-1)]⟩),
  (scl [73,46], ⟨0, 0, [(46,-1),(73,1)]⟩),
  (scl [105,50,28], ⟨0, 0, [(28,1),(50,1),(105,1)]⟩),
  (scl [80,127,21], ⟨0, 0, [(21,-1),(80,-1),(127,1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [76,97,7], ⟨0, 0, [(76,1),(97,-1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [127,81,95,28,17], ⟨0, 0, [(17,-3),(28,-1),(81,1),(95,1),(127,2)]⟩),
  (scl [127,81,97,28,17], ⟨0, 0, [(17,-1),(28,-1),(81,1),(97,-1),(127,1)]⟩),
  (scl [127,81,102], ⟨0, 0, [(81,1),(102,1)]⟩),
  (scl [60,-72,23,7], ⟨72, 1, [(7,-1),(23,1),(60,1)]⟩),
  (scl [60,-1,23,17,7], ⟨1, 1, [(7,-1),(17,1),(23,1),(60,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [51,103,7], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [142,7,-159], ⟨159, 1, [(7,1),(142,1)]⟩),
  (scl [104,20,7], ⟨0, 0, [(7,1),(20,-1),(104,-1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [127,43,21], ⟨0, 0, [(21,1),(43,1),(127,-1)]⟩),
  (scl [72,89,28], ⟨0, 0, [(72,1),(89,-1)]⟩),
  (scl [98,47,28], ⟨0, 0, [(28,1),(47,1),(98,1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [74,80,17], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  (scl [80,127,20], ⟨0, 0, [(20,-1),(80,-1),(127,1)]⟩),
  (scl [127,103,20], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  (scl [127,67,-81,17], ⟨81, 1, [(17,1),(67,1),(127,-1)]⟩),
  (scl [79,66,17], ⟨0, 0, [(66,-1),(79,1)]⟩),
  (scl [79,127,68,17], ⟨0, 0, [(17,-2),(68,1),(79,1),(127,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [74,127,81,17], ⟨0, 0, [(17,-2),(74,1),(81,1),(127,1)]⟩),
  (scl [71,73,127,17], ⟨0, 0, [(17,-2),(73,1),(127,1)]⟩),
  (scl [116,127,20,7], ⟨0, 0, [(7,1),(20,-3),(116,1),(127,1)]⟩),
  (scl [127,117,20,7], ⟨0, 0, [(7,1),(20,-2),(117,-1),(127,1)]⟩),
  (scl [98,21,7], ⟨0, 0, [(7,-1),(21,1),(98,1)]⟩),
  (scl [80,118,23], ⟨0, 0, [(23,1),(80,1),(118,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [78,100,7], ⟨0, 0, [(78,1),(100,-1)]⟩),
  (scl [56,78,23,7], ⟨0, 0, [(7,-1),(23,1),(56,1),(78,-1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [60,74,51,23,7], ⟨0, 0, [(7,-1),(23,1),(51,1),(60,1),(74,1)]⟩),
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [60,91,23], ⟨0, 0, [(23,1),(60,1),(91,-1)]⟩),
  (scl [77,56,16,12], ⟨0, 0, [(56,1),(77,-1)]⟩),
  (scl [73,56,16,12], ⟨0, 0, [(56,1),(73,1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [71,102,48,17,7], ⟨0, 0, [(7,1),(17,-2),(48,1),(102,1)]⟩),
  (scl [54,127,81,119,20,16,12,7], ⟨0, 0, [(7,1),(12,1),(20,-2),(119,-1)]⟩),
  (scl [62,81,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-2),(62,1),(81,-1)]⟩),
  (scl [57,81,16,12], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [127,81,55,16,12], ⟨0, 0, [(12,1),(16,1),(55,-1),(81,-1),(127,-1)]⟩),
  (scl [57,127,65,12], ⟨0, 0, [(57,1),(65,1)]⟩),
  (scl [127,102,20,7], ⟨0, 0, [(7,1),(20,-3),(102,1),(127,1)]⟩),
  (scl [78,119,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-2),(119,-1)]⟩),
  (scl [72,73,37,12], ⟨0, 0, [(72,1),(73,1)]⟩),
  (scl [51,102,7], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [28,12,-23], ⟨23, 1, [(12,1),(28,-1)]⟩),
  (scl [51,54,-85,28,12], ⟨85, 1, [(12,1),(28,-1),(51,1),(54,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [54,-70,12], ⟨70, 1, [(12,1),(54,-1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (scl [81,-71,20,17], ⟨71, 1, [(17,-1),(20,1),(81,1)]⟩),
  (scl [120,20,12], ⟨0, 0, [(12,1),(20,-1),(120,-1)]⟩),
  (scl [102,159,20], ⟨0, 0, [(20,-1),(102,1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [65,17], ⟨0, 0, [(17,-1),(65,1)]⟩),
  (scl [78,-75,42,17], ⟨75, 1, [(17,1),(42,-1),(78,1)]⟩),
  (scl [37,26,20], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [81,49,20,-142], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [75,99,7], ⟨0, 0, [(75,1),(99,-1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [68,78,21], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [70,83,7], ⟨0, 0, [(70,1),(83,1)]⟩),
  (scl [70,84,21,7], ⟨0, 0, [(21,-1),(70,1),(84,1)]⟩),
  (scl [65,83,7], ⟨0, 0, [(65,-1),(83,1)]⟩),
  (scl [127,104,-80,7], ⟨80, 1, [(7,-1),(104,1),(127,1)]⟩),
  (scl [120,42,23,16,7], ⟨0, 0, [(7,-1),(16,1),(23,1),(42,-1),(120,-1)]⟩),
  (scl [34,12,-45], ⟨45, 1, [(12,1),(34,-1)]⟩),
  (scl [129,12,-130], ⟨130, 1, [(12,1),(129,1)]⟩),
  (scl [151,12,-152], ⟨152, 1, [(12,-1),(151,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [75,113,28,21,12], ⟨0, 0, [(28,-1),(75,1),(113,-1)]⟩),
  (scl [75,109,28,12], ⟨0, 0, [(28,-1),(75,1),(109,-1)]⟩),
  (scl [74,63,21,16,12], ⟨0, 0, [(21,-1),(63,1),(74,1)]⟩),
  (scl [76,127,-55,16,12], ⟨55, 1, [(12,1),(16,1),(76,-1),(127,-1)]⟩),
  (scl [72,127,-55,21,12], ⟨55, 1, [(12,1),(21,1),(72,-1),(127,-1)]⟩),
  (scl [67,-55,12], ⟨55, 1, [(12,1),(67,-1)]⟩),
  (scl [68,-63,21,12], ⟨63, 1, [(12,-1),(21,1),(68,1)]⟩),
  (scl [75,127,-91,21,16,7], ⟨91, 1, [(7,1),(16,-1),(21,1),(75,1),(127,-1)]⟩),
  (scl [62,127,16,12,7,-136], ⟨136, 1, [(7,1),(12,2),(16,2),(62,1),(127,1)]⟩),
  (scl [61,-1,12], ⟨1, 1, [(12,1),(61,1)]⟩),
  (scl [127,139,-62,16,12], ⟨62, 1, [(12,-1),(16,-1),(127,-1),(139,1)]⟩),
  (scl [138,12,-137], ⟨137, 1, [(12,1),(138,1)]⟩),
  (scl [138,16,12,-136], ⟨136, 1, [(12,1),(16,1),(138,1)]⟩),
  (scl [51,91,96,16], ⟨0, 0, [(51,1),(91,1),(96,-1)]⟩),
  (scl [107,21,12,-94], ⟨94, 1, [(12,1),(21,-1),(107,1)]⟩),
  (scl [169,21,-168], ⟨168, 1, [(21,1),(169,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [111,21,12], ⟨0, 0, [(12,-1),(21,1),(111,1)]⟩),
  (scl [-112,94,12], ⟨112, 1, [(12,1),(94,-1)]⟩),
  (scl [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩),
  (scl [127,-91,136,46,16,12], ⟨91, 1, [(12,-1),(16,-2),(46,-1),(127,-2),(136,1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [101,7,-19], ⟨19, 1, [(7,1),(101,-1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [127,99,55,23,21,16], ⟨0, 0, [(16,1),(55,-1),(99,-1)]⟩),
  (scl [127,94,55,23,21,16], ⟨0, 0, [(55,-1),(94,1)]⟩),
  (scl [54,127,-66,23,21,7], ⟨66, 1, [(7,1),(21,1),(23,-1),(54,1),(127,-1)]⟩),
  (scl [54,127,46,23,16,7,-136], ⟨136, 1, [(7,-1),(16,2),(23,2),(46,1),(54,-1),(127,3)]⟩),
  (scl [127,66,-54,23,21,7], ⟨54, 1, [(7,-1),(21,-1),(23,1),(66,1),(127,1)]⟩),
  (scl [54,127,46,23,21,16,7,-148], ⟨148, 1, [(7,-1),(16,2),(21,1),(23,2),(46,2),(54,-1),(127,4)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [54,127,46,23,16,-138], ⟨138, 1, [(16,1),(23,1),(46,1),(54,-1),(127,2)]⟩),
  (scl [74,57,127,37,16], ⟨0, 0, [(57,1),(74,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [127,55,46,37,21,16,7,-151], ⟨151, 1, [(7,1),(16,1),(21,1),(37,-2),(46,1),(55,-1),(127,3)]⟩),
  (scl [127,55,46,37,21,16,7,-169], ⟨169, 1, [(7,1),(16,2),(21,1),(37,-2),(46,2),(55,-1),(127,4)]⟩),
  (scl [-86,55,37,7], ⟨86, 1, [(7,1),(37,-1),(55,-1)]⟩),
  (scl [127,55,46,37,21,16,7,-150], ⟨150, 1, [(7,1),(16,2),(21,1),(37,-2),(46,1),(55,-1),(127,3)]⟩),
  (scl [65,-81,46,21,16], ⟨81, 1, [(16,1),(21,-1),(46,1),(65,-1)]⟩),
  (scl [127,47,21,7,-101], ⟨101, 1, [(7,1),(21,1),(47,-1),(127,-1)]⟩),
  (scl [70,127,46,37,16,7,-149], ⟨149, 1, [(7,1),(16,2),(37,-1),(46,2),(70,1),(127,3)]⟩),
  (scl [70,127,46,16,7,-138], ⟨138, 1, [(7,1),(16,1),(46,1),(70,1),(127,1)]⟩),
  (scl [77,63,44,16,12], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩),
  (scl [70,112,16,12,7], ⟨0, 0, [(70,1),(112,-1)]⟩),
  (scl [70,139,12,7,-149], ⟨149, 1, [(7,1),(12,1),(70,-1),(139,2)]⟩),
  (scl [65,139,12,7,-169], ⟨169, 1, [(7,1),(12,1),(65,1),(139,2)]⟩),
  (scl [139,7,-138], ⟨138, 1, [(7,1),(139,1)]⟩),
  (scl [70,139,21,12,7,-148], ⟨148, 1, [(7,1),(12,1),(21,1),(70,-1),(139,2)]⟩),
  (scl [70,149,12,7,-139], ⟨139, 2, [(7,-1),(12,-1),(70,1),(149,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [70,114,16,12,7,-139], ⟨139, 1, [(7,1),(12,1),(16,1),(70,1),(114,-1)]⟩),
  (scl [127,115,-47,21,12], ⟨47, 1, [(12,1),(21,1),(115,-1),(127,-1)]⟩),
  (scl [110,21,7,-115], ⟨115, 1, [(7,-1),(21,1),(110,1)]⟩),
  (scl [72,74,44,21,16], ⟨0, 0, [(21,-1),(72,1),(74,1)]⟩),
  (scl [51,26,12], ⟨0, 0, [(12,1),(26,-1),(51,-1)]⟩),
  (scl [127,59,122,40,21,12,7], ⟨0, 0, [(21,-1),(40,2),(59,1),(122,-1)]⟩),
  (scl [127,59,40,21,12,7,123], ⟨0, 0, [(21,-1),(40,2),(59,1),(123,-1)]⟩),
  (scl [121,127,59,40,21,12,7], ⟨0, 0, [(21,-1),(40,2),(59,1),(121,1)]⟩),
  (scl [70,78,40], ⟨0, 0, [(40,1),(70,1),(78,-1)]⟩),
  (scl [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (scl [124,21,12,7], ⟨0, 0, [(12,1),(21,-1),(124,-1)]⟩),
  (scl [91,97,40,37,21,12], ⟨0, 0, [(21,-1),(40,1),(91,1),(97,-1)]⟩),
  (scl [86,97,40,37,12], ⟨0, 0, [(86,1),(97,-1)]⟩),
  (scl [112,97,37,21,12], ⟨0, 0, [(97,1),(112,-1)]⟩),
  (scl [76,57,40,37,12], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [48,37,21,12], ⟨0, 0, [(12,-1),(21,1),(37,-1),(48,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [62,66,47,12], ⟨0, 0, [(47,-1),(62,1),(66,1)]⟩),
  (scl [75,63,47,17,12], ⟨0, 0, [(12,1),(47,-1),(63,1),(75,-1)]⟩),
  (scl [44,37,12,-16], ⟨16, 1, [(12,1),(37,1),(44,-1)]⟩),
  (scl [37,26,21], ⟨0, 0, [(21,1),(26,-1),(37,-1)]⟩),
  (scl [51,126,40], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [79,127,98,149,28,16,12], ⟨0, 0, [(12,-1),(16,-1),(28,7),(79,1),(98,6),(127,-7),(149,1)]⟩),
  (scl [79,127,95,149,139,28,16,12], ⟨0, 0, [(12,-1),(16,-1),(28,2),(79,1),(95,-1),(127,-2),(139,-1),(149,1)]⟩),
  (scl [79,127,97,149,139,28,16,12], ⟨0, 0, [(28,1),(79,1),(97,1)]⟩),
  (scl [80,116,127,28,12], ⟨0, 0, [(80,1),(116,1)]⟩),
  (scl [80,127,119,139,28,12], ⟨0, 0, [(12,-1),(28,1),(80,-1),(119,1),(127,-1),(139,1)]⟩),
  (scl [127,105,81,139,28], ⟨0, 0, [(28,1),(81,-1),(105,1),(127,-2),(139,1)]⟩),
  (scl [116,127,81,28,12], ⟨0, 0, [(81,1),(116,1)]⟩),
  (scl [127,81,117,28,12], ⟨0, 0, [(81,1),(117,-1)]⟩),
  (scl [75,127,108,28,12], ⟨0, 0, [(75,1),(108,-1)]⟩),
  (scl [75,127,-59,47,16,12], ⟨59, 1, [(12,-1),(16,-1),(47,1),(75,1),(127,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [54,126,-75,12], ⟨75, 1, [(12,1),(54,-1),(126,1)]⟩),
  (scl [127,122,81,28,16,12], ⟨0, 0, [(81,1),(122,-1)]⟩),
  (scl [121,127,81,28,16,12], ⟨0, 0, [(81,1),(121,1)]⟩),
  (scl [80,54,127,97,47,28,16,12], ⟨0, 0, [(28,1),(80,-1),(97,1)]⟩),
  (scl [80,54,127,95,47,28,16,12], ⟨0, 0, [(28,-1),(47,-2),(80,-1),(95,1),(127,1)]⟩),
  (scl [80,54,127,48,16,12], ⟨0, 0, [(48,1),(80,-1)]⟩),
  (scl [127,102,50,28], ⟨0, 0, [(50,-1),(102,1)]⟩),
  (scl [127,78,55,16,12], ⟨0, 0, [(12,1),(16,1),(55,-1),(78,-1),(127,-1)]⟩),
  (scl [125,105,16,12,7], ⟨0, 0, [(7,-1),(12,1),(105,1),(125,-1)]⟩),
  (scl [124,105,16,12], ⟨0, 0, [(105,1),(124,-1)]⟩),
  (scl [74,127,68,16], ⟨0, 0, [(68,1),(74,1)]⟩),
  (scl [75,105,-70,16,7], ⟨70, 1, [(7,1),(16,-1),(75,1),(105,-1)]⟩),
  (scl [79,127,66,46,16], ⟨0, 0, [(46,1),(66,-1),(79,1)]⟩),
  (scl [74,63,127,120,16], ⟨0, 0, [(63,1),(74,1),(120,1)]⟩),
  (scl [103,50,7], ⟨0, 0, [(7,1),(50,-1),(103,-1)]⟩),
  (scl [73,127,55,47,17,12], ⟨0, 0, [(12,1),(17,-3),(47,1),(55,-1),(73,1),(127,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [127,78,99,7], ⟨0, 0, [(78,1),(99,-1)]⟩),
  (scl [127,59,78,95,47,17,12,7], ⟨0, 0, [(7,1),(17,-1),(47,-1),(95,1)]⟩),
  (scl [127,59,78,97,47,17,12,7], ⟨0, 0, [(7,-1),(17,-1),(47,1),(78,-1),(97,1),(127,1)]⟩),
  (scl [75,127,59,47,17,12], ⟨0, 0, [(12,-1),(17,-1),(47,1),(59,-1),(75,1),(127,1)]⟩),
  (scl [79,127,59,48,17,12], ⟨0, 0, [(17,-1),(48,1),(79,1)]⟩),
  (scl [127,105,78,48,7], ⟨0, 0, [(7,1),(48,1),(105,-1),(127,-1)]⟩),
  (scl [79,55,17,12], ⟨0, 0, [(12,1),(17,-1),(55,-1),(79,1)]⟩),
  (scl [57,127,78,48,17,12], ⟨0, 0, [(12,1),(17,-1),(57,1),(78,-1)]⟩),
  (scl [73,127,55,48,17,12], ⟨0, 0, [(17,-2),(73,1),(127,1)]⟩),
  (scl [75,57,127,12], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [74,127,85,40,7], ⟨0, 0, [(7,-1),(40,1),(74,1),(85,1)]⟩),
  (scl [74,57,127,40,12], ⟨0, 0, [(40,1),(57,1),(74,1)]⟩),
  (scl [53,127,40,12,7,-129], ⟨129, 1, [(7,1),(12,1),(40,1),(53,-1),(127,1)]⟩),
  (scl [75,79,127,46], ⟨0, 0, [(75,1),(79,1)]⟩),
  (scl [60,74,105,16,12,7], ⟨0, 0, [(7,-1),(60,1),(74,1),(105,1)]⟩),
  (scl [75,80,127,46], ⟨0, 0, [(75,1),(80,-1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [66,48,17], ⟨0, 0, [(17,-1),(48,1),(66,1)]⟩),
  (scl [77,34,12], ⟨0, 0, [(12,1),(34,-1),(77,-1)]⟩),
  (scl [62,65,46,12], ⟨0, 0, [(46,-1),(62,1),(65,1)]⟩),
  (scl [51,49,42,37,12], ⟨0, 0, [(12,1),(37,1),(42,-1),(49,-1),(51,-1)]⟩),
  (scl [51,37,18,12], ⟨0, 0, [(12,1),(18,-1),(37,1),(51,-1)]⟩),
  (scl [75,62,51,46,40,12], ⟨0, 0, [(40,1),(46,-1),(51,1),(62,1),(75,-1)]⟩),
  (scl [99,46,7], ⟨0, 0, [(7,1),(46,-1),(99,-1)]⟩),
  (scl [94,46,7], ⟨0, 0, [(46,-1),(94,1)]⟩),
  (scl [75,51,127,106,12,7], ⟨0, 0, [(75,1),(106,1)]⟩),
  (scl [75,51,127,59,114,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-2),(114,-1)]⟩),
  (scl [51,91,-66,7], ⟨66, 1, [(7,1),(51,-1),(91,-1)]⟩),
  (scl [70,77,16], ⟨0, 0, [(70,1),(77,-1)]⟩),
  (scl [127,118,-79,12,7], ⟨79, 1, [(7,1),(12,1),(118,-1),(127,-1)]⟩),
  (scl [-91,84,50], ⟨91, 1, [(50,1),(84,-1)]⟩),
  (scl [127,136,46,-149], ⟨149, 1, [(46,1),(127,1),(136,1)]⟩),
  (scl [127,136,50,46,-168], ⟨168, 1, [(46,1),(50,1),(127,2),(136,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [89,139,46,28,16], ⟨0, 0, [(16,-1),(28,-1),(46,-1),(89,-1),(139,1)]⟩),
  (scl [74,63,51,40,37,21], ⟨0, 0, [(40,1),(51,1),(63,1),(74,1)]⟩),
  (scl [74,62,51,46,40,37,21], ⟨0, 0, [(21,-1),(40,1),(46,-1),(62,1),(74,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [105,50,7], ⟨0, 0, [(7,-1),(50,1),(105,1)]⟩),
  (scl [7,6], ⟨0, 0, [(6,-1),(7,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-22],[101,107]),
  (scl [-43,-26],[102,101,108]),
  (scl [-28,127],[101,109]),
  (scl [-51,-21,28],[101,110]),
  (scl [-33,-16,127],[102,111]),
  (scl [-23,28],[102,112]),
  (scl [-29],[104,113]),
  (scl [-30],[104,101,117]),
  (scl [-24],[104,101,118]),
  (scl [-45,-26],[101,119]),
  (scl [-2],[101,123]),
  (scl [-41,-26],[102,101,124]),
  (scl [-57,-68],[102,128]),
  (scl [-63,-78,-16],[102,129]),
  (scl [-77,-54,-16],[102,130]),
  (scl [-78,91,-16],[101,131]),
  (scl [-104,-81],[101,133]),
  (scl [-73,83,-16],[101,136]),
  (scl [-139,137],[102,101,137]),
  (scl [-136,-16,139],[102,101,138]),
  (scl [-75,-95],[101,139]),
  (scl [-95,-55,-16],[102,101,140]),
  (scl [-73,-55,-16],[102,142]),
  (scl [-74,-55,-16],[102,143]),
  (scl [-77,-55,-16],[102,144]),
  (scl [-70,-56],[102,145]),
  (scl [-80,-55,-16],[102,147]),
  (scl [-138,139],[101,148])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-79,-102],[101,149]),
  (scl [-80,-103],[101,150]),
  (scl [-80,-102],[101,151]),
  (scl [-51,78,-148,-139,-16],[102,101,153]),
  (scl [-81,-118],[102,101,154]),
  (scl [-81,-16,-123],[102,101,155]),
  (scl [-80,-120,-139],[102,156]),
  (scl [-80,-117],[102,101,157]),
  (scl [-105,-20],[101,158]),
  (scl [-150,-16,153],[102,101,159]),
  (scl [-66,85],[101,160]),
  (scl [-52],[102,161]),
  (scl [-127,-34,-16],[102,162]),
  (scl [-70,-34],[102,163]),
  (scl [-72,-62,-17],[102,165]),
  (scl [-71,-56,-42,-17],[102,166]),
  (scl [-74,-55],[102,167]),
  (scl [-53,-127,-17],[102,168]),
  (scl [-73,-127,-59,-17],[102,169]),
  (scl [-76,-56,-127],[102,170]),
  (scl [-74,-56],[102,171]),
  (scl [-60,-73],[102,172]),
  (scl [-60,-77],[102,173]),
  (scl [-73,-63,-127],[102,174]),
  (scl [-63,-78],[102,175]),
  (scl [-71,-57,-127,-42,-17],[102,176]),
  (scl [-62,-127,-69],[102,177]),
  (scl [-62,-51,-127,-68],[102,178])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-56,-78,-50],[102,181]),
  (scl [-76,-51,-127,-59,-17],[102,182]),
  (scl [-76,-63,-51,-127],[102,183]),
  (scl [-25],[104,101,186]),
  (scl [-63,-127,-81,-50,-16],[102,187]),
  (scl [-127,23],[102,101,189]),
  (scl [-80,-50],[100,190]),
  (scl [-77,-16,89],[101,191]),
  (scl [-77,-127,100],[101,192]),
  (scl [-127,-49,101],[101,193]),
  (scl [-80,-127,-84,49,-16],[101,194]),
  (scl [-80,-127,-96,49],[101,195]),
  (scl [-51,-78,-95],[101,197]),
  (scl [-127,-78,-94],[101,199]),
  (scl [-75,-51,-127,-94],[101,200]),
  (scl [-59,-16,130],[102,101,201]),
  (scl [-127,-130],[100,102,101,202]),
  (scl [-51,-127,-81,130],[102,101,204]),
  (scl [-51,-127,-85,70],[101,205]),
  (scl [-51,-127,-97,70,-16],[101,206]),
  (scl [-74,84,-16],[101,207]),
  (scl [74,-96],[101,208]),
  (scl [-51,74,-100],[101,209]),
  (scl [-58],[104,214]),
  (scl [-54,-17],[104,215]),
  (scl [-81,-103],[101,217]),
  (scl [-60,-78,-23],[101,218]),
  (scl [-57,-66,-23],[101,223])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-3],[101,226]),
  (scl [-4],[101,227]),
  (scl [-26,-18],[104,228]),
  (scl [-31],[104,229]),
  (scl [-5],[102,230]),
  (scl [-40,-26],[102,101,233]),
  (scl [-44,-26],[101,235]),
  (scl [-75,-63,-40,-21],[104,240]),
  (scl [-57,-127,-78,-40,-21],[104,241]),
  (scl [-17,34],[104,242]),
  (scl [-53,-16],[104,244]),
  (scl [-16,33],[104,251]),
  (scl [-76,-97],[101,258]),
  (scl [-60,72,-23],[101,263]),
  (scl [-60,-23,-17],[100,101,264]),
  (scl [-51,-103],[101,265]),
  (scl [-142,159],[101,266]),
  (scl [-104,-20],[101,267]),
  (scl [-27],[104,268]),
  (scl [-116,-127,-20],[101,283]),
  (scl [-127,-117,-20],[101,284]),
  (scl [-98,-21],[101,285]),
  (scl [-78,-100],[101,289]),
  (scl [-56,-78,-23],[101,290]),
  (scl [-60,-74,-51,-23],[101,293]),
  (scl [-77,-56,-16],[102,298]),
  (scl [-73,-56,-16],[102,299]),
  (scl [-71,-102,-48,-17],[101,301])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-54,-127,-81,-119,-20,-16],[102,101,302]),
  (scl [-62,-81,-20,-16],[102,303]),
  (scl [-57,-81,-16],[102,304]),
  (scl [-127,-81,-55,-16],[102,305]),
  (scl [-57,-127,-65],[102,306]),
  (scl [-127,-102,-20],[101,307]),
  (scl [-78,-119,-20],[102,101,308]),
  (scl [-72,-73],[104,102,309]),
  (scl [-51,-102],[101,310]),
  (scl [-28,23],[102,311]),
  (scl [-51,-54,85,-28],[102,312]),
  (scl [-54,70],[102,313]),
  (scl [-105,-119],[102,315]),
  (scl [-120,-20],[102,317]),
  (scl [-26,-20],[104,322]),
  (scl [-75,-99],[101,331]),
  (scl [-70,-83],[101,337]),
  (scl [-70,-84,-21],[101,338]),
  (scl [-65,-83],[101,339]),
  (scl [-127,-104,80],[101,340]),
  (scl [-120,-42,-23,-16],[101,341]),
  (scl [-34,45],[102,342]),
  (scl [-129,130],[102,343]),
  (scl [-151,152],[102,344]),
  (scl [-75,-113,-28,-21],[102,345]),
  (scl [-75,-109,-28],[102,346]),
  (scl [-74,-63,-21,-16],[102,347]),
  (scl [-76,-127,55,-16],[102,348])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-72,-127,55,-21],[102,349]),
  (scl [-67,55],[102,350]),
  (scl [-68,63,-21],[102,351]),
  (scl [-75,-127,91,-21,-16],[101,352]),
  (scl [-62,-127,-16,136],[102,101,353]),
  (scl [-61],[100,102,354]),
  (scl [-127,-139,62,-16],[102,355]),
  (scl [-138,137],[102,356]),
  (scl [-138,-16,136],[102,357]),
  (scl [-107,-21,94],[102,359]),
  (scl [-111,-21],[102,361]),
  (scl [112,-94],[102,362]),
  (scl [-127,91,-136,-46,-16],[102,364]),
  (scl [-101],[101,103,366]),
  (scl [-71,-16],[100,367]),
  (scl [-54,-127,66,-23,-21],[101,370]),
  (scl [-54,-127,-46,-23,-16,136],[101,371]),
  (scl [-127,-66,54,-23,-21],[101,372]),
  (scl [-54,-127,-46,-23,-21,-16,148],[101,373]),
  (scl [-74,-57,-127,-16],[104,376]),
  (scl [-127,-55,-46,-21,-16,151],[104,101,377]),
  (scl [-127,-55,-46,-21,-16,169],[104,101,378]),
  (scl [86,-55],[104,101,379]),
  (scl [-127,-55,-46,-21,-16,150],[104,101,380]),
  (scl [-127,-47,-21],[101,635,382]),
  (scl [-70,-127,-46,-16,149],[104,101,383]),
  (scl [-70,-127,-46,-16,138],[101,384]),
  (scl [-77,-63,-44,-16],[102,385])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-70,-112,-16],[102,101,387]),
  (scl [-70,-139,149],[102,101,388]),
  (scl [-65,-139,169],[102,101,389]),
  (scl [-139,138],[101,390]),
  (scl [-70,-139,-21,148],[102,101,391]),
  (scl [-70,-149,139],[102,101,392]),
  (scl [-70,-114,-16,139],[102,101,393]),
  (scl [-127,-115,47,-21],[102,394]),
  (scl [-110,-21,115],[101,395]),
  (scl [-51,-26],[102,397]),
  (scl [-127,-59,-122,-40,-21],[102,101,398]),
  (scl [-127,-59,-40,-21,-123],[102,101,399]),
  (scl [-121,-127,-59,-40,-21],[102,101,400]),
  (scl [-125,-21],[102,402]),
  (scl [-124,-21],[102,101,403]),
  (scl [-91,-97,-40,-21],[104,102,404]),
  (scl [-86,-97,-40],[104,102,405]),
  (scl [-112,-97,-21],[104,102,406]),
  (scl [-76,-57,-40],[104,102,407]),
  (scl [-48,-21],[104,102,408]),
  (scl [-62,-66,-47],[102,409]),
  (scl [-75,-63,-47,-17],[102,410]),
  (scl [-44,16],[104,102,411]),
  (scl [-26,-21],[104,412]),
  (scl [-79,-127,-98,-149,-28,-16],[102,415]),
  (scl [-79,-127,-95,-149,-139,-28,-16],[102,416]),
  (scl [-79,-127,-97,-149,-139,-28,-16],[102,417]),
  (scl [-80,-116,-127,-28],[102,418])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-80,-127,-119,-139,-28],[102,419]),
  (scl [-116,-127,-81,-28],[102,421]),
  (scl [-127,-81,-117,-28],[102,422]),
  (scl [-75,-127,-108,-28],[102,423]),
  (scl [-75,-127,59,-47,-16],[102,424]),
  (scl [-54,-126,75],[102,425]),
  (scl [-127,-122,-81,-28,-16],[102,426]),
  (scl [-121,-127,-81,-28,-16],[102,427]),
  (scl [-80,-54,-127,-97,-47,-28,-16],[102,428]),
  (scl [-80,-54,-127,-95,-47,-28,-16],[102,429]),
  (scl [-80,-54,-127,-48,-16],[102,430]),
  (scl [-127,-78,-55,-16],[102,432]),
  (scl [-125,-105,-16],[102,101,433]),
  (scl [-124,-105,-16],[102,434]),
  (scl [-75,-105,70,-16],[101,436]),
  (scl [-103,-50],[101,439]),
  (scl [-73,-127,-55,-47,-17],[102,440]),
  (scl [-127,-78,-99],[101,441]),
  (scl [-127,-59,-78,-95,-47,-17],[102,101,442]),
  (scl [-127,-59,-78,-97,-47,-17],[102,101,443]),
  (scl [-75,-127,-59,-47,-17],[102,444]),
  (scl [-79,-127,-59,-48,-17],[102,445]),
  (scl [-127,-105,-78,-48],[101,446]),
  (scl [-79,-55,-17],[102,447]),
  (scl [-57,-127,-78,-48,-17],[102,448]),
  (scl [-73,-127,-55,-48,-17],[102,449]),
  (scl [-75,-57,-127],[102,450]),
  (scl [-74,-127,-85,-40],[101,451])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-74,-57,-127,-40],[102,452]),
  (scl [-53,-127,-40,129],[102,101,453]),
  (scl [-60,-74,-105,-16],[102,101,455]),
  (scl [-77,-34],[102,458]),
  (scl [-62,-65,-46],[102,459]),
  (scl [-51,-49,-42],[104,102,460]),
  (scl [-51,-18],[104,102,461]),
  (scl [-75,-62,-51,-46,-40],[102,462]),
  (scl [-99,-46],[101,463]),
  (scl [-94,-46],[101,464]),
  (scl [-75,-51,-127,-106],[102,101,465]),
  (scl [-75,-51,-127,-59,-114,-17],[102,101,466]),
  (scl [-51,-91,66],[101,467]),
  (scl [-127,-118,79],[102,101,469]),
  (scl [-74,-63,-51,-40,-21],[104,475]),
  (scl [-74,-62,-51,-46,-40,-21],[104,476]),
  (scl [-105,-50],[101,478]),
  (scl [-6],[101,479]),
  (scl [223],[723,100,492,566,567,570,5]),
  (scl [-51,237,-21],[332,485,164,484,16,554,555]),
  (scl [-21,-242,-243],[103,724,569,489,488,584,541,490,482,106,116,673,7,85,725,365,12,484,64,487,9]),
  (scl [-26,231],[483,491,493,571,572,319,10]),
  (scl [28,26,229],[569,489,488,584,541,490,482,487,9]),
  (scl [-227,240,21,-242],[724,8,44,46,56,727,728,484,414,12,544,255,693,431,613,18]),
  (scl [-127,-20,240],[583,518,277,599,18]),
  (scl [-16,127],[486,577]),
  (scl [-102,-242,-243],[103,724,726,8,95,729,7,236,608,730,484,728,38,731,6,296,294,243,121,512,602,318,12,582,99,86,16,326,11,316,593]),
  (scl [-242,-243],[724,103,726,8,95,729,7,121,518,236,583,294,608,730,484,728,38,731,672,6,327,732,314,18,12,511,563,99,16])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-20,240,-243],[724,106,121,518,236,243,583,294,296,608,730,8,484,731,728,672,38,327,6,314,575,12,615,87,86,232,11,457,336,16,563,316,18,593]),
  (scl [-102,-228,-227,-243],[724,47,727,61,57,510,512,602,16,12,262,126,127,185,328,329,484,731,728,672,38,41,6,114,115,122,10,11,232]),
  (scl [-103,233],[581,693,12]),
  (scl [-50,81,237],[544,196,16]),
  (scl [81,237,233],[737,12,152,164,16]),
  (scl [-228,240,-243],[103,724,734,7,47,57,61,727,735,736,738,498,18,722,12,125,712,725,414,484,731,728,38,41,6,122,259,314,11,711]),
  (scl [-75,-59,241,239,-17,-51,-21],[635,184,560,559,485,484,646,657,658,632,587,502,552,609,618,619,681,716,717,17,631,667,19]),
  (scl [-71,241,239,236,234,-17,-51,-21],[627,561,521,575,709,213,314,485,603,580,484,527,184,562,525,535,210,211,282,13,539,740,321,15]),
  (scl [-17,-51,-21,-227],[635,627,724,485,484,554,555,646,547,725,669,122,575,320,184,180,213,219,278,11,523,615,709,622,67,68,69,70,72,222,741,14,334,624,473,533,540,15]),
  (scl [-73,66,235,69,-16,-127,-21],[386,636,499,504,533,601,610,612,623,624,14]),
  (scl [75,76,77,78,236,235,234,-16,-51,-21],[627,561,521,485,484,554,553,374,252,386,636,576,135,603,683,639,743,15,505,530,179,558,590,620,641,396,435,611,13,14,626,501,500,652,653,360,3]),
  (scl [-75,78,241,-16,-105,-51,-21],[485,484,646,657,658,632,552,618,619,681,692,716,631,650,19,656,654,513]),
  (scl [-76,239,-16,-51,-21],[635,485,603,484,587,578,621,503,505,368,369,559,560,17]),
  (scl [78,76,241,236,235,234,-16,-105,-51,-21],[627,561,521,485,484,554,553,374,252,386,636,576,135,603,745,683,639,744,506,532,546,591,649,468,623,622,560,624,14,641,13,626,501,500,652,653,360,3]),
  (scl [-232,-16,-105,-51,-21,-227],[724,635,577,485,484,646,657,658,725,632,587,67,68,69,70,72,746,747,497,550,551,245,247,248,250,588,695,246,249,358,17,19,557,656,500,628,651,653,654,626,1]),
  (scl [-66,-46,-16,-51,-21],[485,603,484,520,639,556,638,640,375,647,501,629,1]),
  (scl [-77,235,70,66,65,69,-16,-127,-21],[374,386,636,506,649,623,622,624,14]),
  (scl [235,76,236,70,75,78,66,65,73,69,-16,-127,-21],[374,386,636,750,15,179,396,435,14]),
  (scl [-74,234,62,54,-16,-51,-21],[627,561,521,485,484,554,553,576,603,505,530,590,620,641,13]),
  (scl [76,236,70,62,66,65,73,-16,-51,-21,-227],[724,485,484,718,625,497,603,637,252,725,751,79,752,560,15,546]),
  (scl [-236,97,62,54,94,99,-16,-51,-21,-227],[724,635,363,725,587,83,80,752,559,560,17]),
  (scl [-55,-46,-127,-21,-16],[642,643,645,617,360,519,4]),
  (scl [233,104,240,-243],[103,724,635,739,8,669,116,105,734,7,736,12,602,725,485,18,35,484,603,547,554,646,555,742,6,748,11,254,714,715,381,749,718,637,634,630,626,648,557,754,753,621,755]),
  (scl [104,240,-243],[103,635,724,739,8,673,669,105,734,7,756,30,65,728,484,547,365,646,581,602,725,742,18,76,78,73,74,75,96,6,746,747,11,497,749,718]),
  (scl [-127,-104,-21],[256,613]),
  (scl [240,-243],[724,103,734,7,739,8,116,673,757,758,484,485,728,12,65]),
  (scl [-21,28,-240],[103,724,106,116,673,485,7,728,12,63]),
  (scl [-233,28,-240],[724,760,8,88,89,728,727])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-227,28,-240],[724,760,8,43,45,728,727]),
  (scl [127,-243],[103,724,759,484,731,672,760,8,761,762,7,121,236,608,327,12,728,314,38,6]),
  (scl [-21,-243],[635,103,724,763,554,547,759,105,106,669,365,646,7,725,742,555,40,71,81,82,84,6,11,252,254,381,749,755,718,621,497,625,744,751,468]),
  (scl [91,55,57,63,-16,75,-46,76,-50,236,234,-127],[627,561,521,554,553,576,254,543,497,470,634,558,626,638,15,532,591,13]),
  (scl [-77,60,55,57,63,-16,-46,234,-127],[627,561,521,554,553,576,543,487,496,545,591,474,13,501,626]),
  (scl [-56,77,75,73,76,-50,236],[530,538,15]),
  (scl [-136,-16,-46,-50,-127],[501,471,472,500,653,2]),
  (scl [-227,-243],[635,724,627,561,521,763,764,414,8,554,547,543,759,55,58,59,49,60,97,12,738,126,127,185,198,11,122,254,253,6,576,542,596,553,597,765,297,766,767,768,626,638,13]),
  (scl [-16,-243],[724,635,103,627,561,521,763,769,7,295,547,296,243,759,764,8,414,121,12,90,11,300,294,276,93,16,198,92,719,585,607,733,586,20,600,477,15,533,531,91,554,576,595,596,553,597,594,592,13]),
  (scl [-243],[635,103,724,733,759,763,547,764,8,414,769,7,121,236,243,294,295,296,607,276,585,586,12,719,20,92,93,90,98,600,16,11,198,300,477,15,770,6,316,282]),
  (scl [-20,-226,51,-127],[724,365,8,121,730,12,39]),
  (scl [-226,-81,-127],[103,724,554,555,365,8,262,563,498,772,7,25,24,18,12,722]),
  (scl [-18,51,-127],[635,103,724,365,8,547,185,231,236,291,234,12,7,11,48]),
  (scl [-233,-227,73,75,77,74,97,95,46,-228,102,103,76,104,-127],[724,635,559,543,487,547,52,54,55,48,15,18,551,588,695,700,17,11,273]),
  (scl [-50,-227,46,-228,102,103,104,-127],[635,724,543,487,547,126,127,255,11,18,49]),
  (scl [-227,67,75,66,74,97,95,68,-17,51,102,103,76,104,-127],[724,575,615,222,709,523,180,320,122,365,8,776,12,51,775,601,282,14]),
  (scl [-20,-17,-81,-127],[724,575,615,225,709,281,554,555,365,8,543,487,679,680,198,514,121,607,730,316,12,94,282,92,20,15,600]),
  (scl [-55,-73,232,-17,-127],[635,122,547,694,703,11]),
  (scl [-81,16,-127],[103,724,543,487,554,498,198,563,262,555,365,8,773,774,6,122,575,216,260,261,281,615,709,335,225,778,7,776,777,12,48,775,779,623]),
  (scl [-66,55,59,63,234,60,53,54,62,-23],[627,561,521,565,333,13]),
  (scl [-73,232,237,235,234,-17,62,81,-127],[575,615,222,523,278,543,580,180,527,320,562,533,601,282,528,779,781,336,16,280,14]),
  (scl [-79,55,-78,232,234,-17,62,-127],[635,627,561,521,543,589,534,580,527,562,122,547,132,11,699,702,13]),
  (scl [55,-78,96,232,239,237,234,-17,62,81,-127],[635,695,588,551,534,543,580,527,562,122,487,547,783,16,336,457,781,11,696,697,273,17]),
  (scl [-55,237,-17,81],[287,701,336,16]),
  (scl [-79,75,76,55,73,232,236,234,-17,62,-127],[575,709,481,783,15]),
  (scl [75,76,73,232,239,237,236,234,-17,62,81,-127],[635,785,575,709,547,786,16,549,275,784,15]),
  (scl [-75,55,232,234,-17,62,-127],[635,627,561,521,543,580,527,562,122,547,224,300,704,11,671,698,13]),
  (scl [75,73,-127,232,239,237,236,234,-17,62,81],[787,274,292,16])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-233,-227,-228,-17,62,81,-127],[724,50,51,52,53,54,48,782,785,788,789]),
  (scl [-50,104,103,-227,-228,46,-127],[543,487,431,776]),
  (scl [-51,-227,-17,-127],[742,414]),
  (scl [-50,232,46,49],[126,127,11]),
  (scl [-50,-237,103,46,-127],[635,103,724,543,487,547,121,544,255,431,793,7,613,18,71]),
  (scl [-51,-17,-127],[103,120,792,7]),
  (scl [233,-17,-127],[795,575,522,780,122,736,738,12,794]),
  (scl [-237,-17,-127],[724,103,796,795,365,8,53,93,7,730]),
  (scl [-20,-17,-127],[797,575,522,780,294,276,16]),
  (scl [-79,-17,-127],[724,103,575,522,780,796,795,365,8,798,7,790,211,524,51,278,615,222,523,180,320,279,280,14]),
  (scl [-17,-127],[635,103,724,547,122,575,522,780,795,365,8,796,797,798,7,790,48,799,16,336,670,457,11]),
  (scl [-139,242,-80,-127],[543,487,677,286,517,516,678,20]),
  (scl [-72,75,74,-16,236,76,-28],[221,272,601,545,15]),
  (scl [-70,-47,62,-16,239,236,234,-80,-127],[627,561,521,635,543,487,274,547,548,558,554,553,682,802,579,273,508,576,549,507,288,610,650,468,480,499,633,13,15,686,687,588,695,17]),
  (scl [-65,54,60,62,55,59,53,234,-127],[627,561,521,323,324,598,13]),
  (scl [-56,75,74,-16,236,76,-23],[589,591,592,15]),
  (scl [-47,62,-16,239,236,235,234,-80,-127],[635,627,561,521,547,548,558,508,623,374,220,188,554,553,386,636,576,274,543,487,682,802,579,803,605,804,14,494,805,13,495,533,649,15]),
  (scl [-63,-48,74,-16,236,76,-127],[477,300,495,533,15]),
  (scl [-48,62,-16,236,235,234,-80,-127],[635,627,561,521,547,548,558,508,623,374,220,188,554,553,386,636,576,274,543,487,300,688,802,805,579,804,807,13,494,288,14]),
  (scl [-80,-233,-127],[635,103,724,627,561,521,800,543,487,554,547,164,256,274,276,774,8,7,50,51,52,54,56,24,48,6,576,636,386,374,553,508,188,548,220,623,558,801,509,501,626,806,808,11,254,456,648,375,802,805,579,804,14,494,13,495,649,15]),
  (scl [-63,75,73,-44,-16,236,74,76],[495,649,15]),
  (scl [-77,63,72,66,-46,-16,235,234,-127],[543,579,374,220,386,636,506,468,766,623,494,598,14]),
  (scl [-57,67,65,72,66,69,64,71,235],[494,288,14]),
  (scl [-70,100,-46,-16,239,-79,-127],[635,715,714,481,559,543,487,647,655,674,675,676,17]),
  (scl [81,237,-127],[103,724,627,561,521,635,800,543,487,554,547,738,809,16,132,152,292,294,332,481,774,7,8,559,50,51,52,54,24,48,6,576,636,386,374,553,141,220,134,11,254,714,715,437,454,802,805,579,810,811,15,588,689,203,623,812,813,605,13,626,501,471,674,675,676,17]),
  (scl [-78,54,62,234,55,59,57,-16,-23],[627,561,521,576,495,564,589,13]),
  (scl [-56,75,236,-16,76,-23],[530,805]),
  (scl [-60,78,75,73,-105,236,-16,76],[532,708,15])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-46,-120,-105,236,234,-81,-127],[627,561,521,780,543,487,420,501,626,509,597,554,553,596,374,576,198,254,253,375,815,816,817,13,438,810]),
  (scl [-233,-227,-81,-127],[635,724,771,627,561,521,554,555,365,8,543,487,780,685,684,597,553,596,374,576,515,679,680,262,563,198,514,498,547,50,52,55,56,48,18,606,420,690,691,20,501,21,614,626,134,818,11,238,682,802,683,816,579,13,533,810]),
  (scl [-227,-81,-127],[724,627,561,521,554,555,365,8,780,597,553,596,576,262,563,198,498,543,487,819,12,255,791,542,18,253,768,638,59,58,816,626,765,13,297]),
  (scl [-81,-127],[635,103,724,627,561,521,543,487,554,547,514,198,555,680,679,780,365,576,374,596,553,597,8,820,7,121,243,295,296,607,730,595,325,12,94,90,91,92,146,20,11,816,802,594,807,13,579]),
  (scl [-20,-127],[724,821,814,106,121,730,120,8,12,93]),
  (scl [-233,-127],[635,103,724,822,7,821,814,800,547,809,66,53,75,73,77,29,76,78,74,613,8,105,669,365,646,6,11,581,602,746,749,18,718,747,497]),
  (scl [-16,-105,-21,-127],[635,103,646,365,669,822,7,821,547,543,748,11,254,714,715,381,755,749,621,637,718,634,630,626,648,557,753,754]),
  (scl [74,97,95,94,99,239,-51,98],[635,559,560,17]),
  (scl [-74,59,62,55,54,16,-21,-127],[635,724,103,627,561,521,543,622,579,554,616,271,822,7,821,814,800,105,6,27,547,646,669,28,11,270,269,672,330,10,707,31,365,530,720,13,706]),
  (scl [-57,74,76,16,-21,-127],[635,724,103,365,560,546,271,822,7,821,814,800,105,6,27,547,646,669,28,11,270,269,672,330,10,254,33,574,704,15]),
  (scl [-75,57,59,62,60,55,54,53,-40,234,-21],[627,561,521,224,573,13]),
  (scl [59,62,55,54,76,16,-21,-127],[635,724,103,627,561,521,543,622,579,554,616,271,822,7,821,814,800,105,6,27,547,646,669,28,11,270,269,672,330,10,707,254,31,33,365,826,560,546,827,828,15,534,589,13]),
  (scl [-59,-40,-21,-127],[771,365,413,664,663,660,661,662,21]),
  (scl [55,85,76,16,-21,-127],[635,724,103,543,487,365,604,520,271,822,7,821,814,800,105,6,27,547,646,669,28,11,270,269,672,330,10,830,239,254,33,32,623,622,829,536,537,211,713,721,710,14,560,401,546,15]),
  (scl [-55,95,-40,94,99,239,-51,98],[526,644,825,666]),
  (scl [-85,16,-21,-127],[724,103,635,547,646,669,822,7,821,814,800,105,6,28,11,714,363,271,27,270,269,672,330,10,715,34,365,587,257,705,665,825]),
  (scl [16,-21,-127],[635,103,724,627,561,521,646,365,271,669,587,105,822,7,821,814,800,554,616,543,487,547,672,6,27,34,28,31,11,269,270,330,714,715,10,363,707,830,832,622,579,833,604,831,529,578,668,540,825,13,721]),
  (scl [-21,-127],[635,103,724,823,736,822,7,821,814,547,669,365,646,758,602,834,252,824,18,84,82,71,81,11,254,381,755,749,621,718,497,625,744,751,468]),
  (scl [-127],[103,724,543,487,821,814,822,7,823,736,835,8,414,60,12,544,255,431,613,18]),
  (scl [-28],[836,484]),
  (scl [-16],[836,731]),
  (scl [-44],[838,672]),
  (scl [-226,-227,-228],[837,724,22,23,728,727]),
  (scl [-46,-228],[838,103,122,291,296,6,7,840]),
  (scl [-18,-227,51,-228],[837,724,185,568,12,728,42]),
  (scl [-227,51,-228],[838,837,724,841,840,842,6,575,212,615,728,232,42,41,12,793]),
  (scl [51,-228],[103,837,724,838,841,843,7,121,236,243,583,294,608,12,728,761,36,87,86,6,575,615,232,11,457,336,16,563,316,593,518,18]),
  (scl [-20,-228],[837,839,724,838,844,659,728,712,602,581,518,583,327,18,314,37,6])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-228],[837,103,724,838,841,844,125,659,712,728,845,7,840,41,6,259,314,11,711]),
  (scl [21],[846,8]),
  (scl [-18],[847,105]),
  (scl [-20],[847,106]),
  (scl [-50],[847,116]),
  (scl [-48],[847,669]),
  (scl [-26],[847,673]),
  (scl [-51],[847,837,485]),
  (scl [227],[849,103,7]),
  (scl [233],[850,853,12]),
  (scl [229],[852,837,728]),
  (scl [-226],[855,724,856,854,26]),
  (scl [-232],[855,724,854,856,62]),
  (scl [17],[857,838,848,6]),
  (scl [-46],[859,122]),
  (scl [34],[859,575]),
  (scl [45],[861,615]),
  (scl [-49],[862,232]),
  (scl [-47],[862,847,237]),
  ([],[863,864,860,858,851,11])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL01101
namespace FLTrial.K9RefinedL01101
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,4,5,6,7,9,10] [⟨127,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,4,5,6,7,9,11] [⟨127,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,4,5,6,7,10,11] [⟨127,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,5,6,7,8,10,11] [⟨127,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,3,4,5,6],
  .capacity [0,3,4,5,8],
  .capacity [0,3,4,5,10],
  .capacity [0,3,4,5,17],
  .capacity [0,3,4,6,10],
  .capacity [0,3,4,8,14],
  .capacity [0,3,4,9,14],
  .capacity [0,3,4,10,14],
  .capacity [0,3,4,10,20],
  .capacity [0,3,4,11,14],
  .capacity [0,3,4,12,14]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,3,4,13,14],
  .capacity [0,3,4,14,16],
  .capacity [0,3,4,14,20],
  .capacity [0,3,5,6,10],
  .capacity [0,3,5,6,17],
  .capacity [0,3,5,6,20],
  .capacity [0,3,5,10,17],
  .capacity [0,3,14,17,20],
  .capacity [0,4,5,6,9],
  .capacity [0,4,5,6,10],
  .capacity [0,4,5,6,17],
  .capacity [0,4,5,6,19],
  .capacity [0,4,5,8,17],
  .capacity [0,4,5,8,19],
  .capacity [0,4,5,8,20],
  .capacity [0,4,5,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,4,5,9,17],
  .capacity [0,4,5,10,11],
  .capacity [0,4,5,10,12],
  .capacity [0,4,5,10,13],
  .capacity [0,4,5,10,14],
  .capacity [0,4,5,10,16],
  .capacity [0,4,5,10,17],
  .capacity [0,4,5,10,19],
  .capacity [0,4,5,10,20],
  .capacity [0,4,5,11,17],
  .capacity [0,4,5,13,17],
  .capacity [0,4,5,14,17],
  .capacity [0,4,5,14,20],
  .capacity [0,4,6,9,10],
  .capacity [0,4,6,10,17],
  .capacity [0,4,6,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,4,6,10,20],
  .capacity [0,4,9,10,14],
  .capacity [0,4,9,11,14],
  .capacity [0,4,9,12,14],
  .capacity [0,4,9,13,14],
  .capacity [0,4,9,14,16],
  .capacity [0,4,9,14,17],
  .capacity [0,4,9,14,18],
  .capacity [0,4,10,11,14],
  .capacity [0,4,10,12,14],
  .capacity [0,4,10,13,14],
  .capacity [0,4,10,14,16],
  .capacity [0,4,10,14,17],
  .capacity [0,4,10,14,18],
  .capacity [0,4,11,12,14],
  .capacity [0,4,11,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,4,11,14,17],
  .capacity [0,4,12,14,17],
  .capacity [0,4,13,14,16],
  .capacity [0,4,13,14,17],
  .capacity [0,4,14,19,20],
  .capacity [0,5,6,9,10],
  .capacity [0,5,6,10,14],
  .capacity [0,5,6,10,17],
  .capacity [0,5,8,10,17],
  .capacity [0,5,9,10,17],
  .capacity [0,5,10,11,17],
  .capacity [0,5,10,13,17],
  .capacity [0,5,10,14,17],
  .capacity [0,5,10,17,19],
  .capacity [0,5,17,19,20],
  .capacity [0,9,10,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [3,4,5,17,20],
  .capacity [3,5,10,17,20],
  .capacity [5,10,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource5 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource6 s hm)
noncomputable def units : List Lit := scl [-1,7,12,-19,37]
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

end FLTrial.K9RefinedL01101

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L000010_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000010_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000010_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000010_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000010_16 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 16 = true ↔ a 1 + a 5 = a 6 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(5,1),(6,-1)] (by decide) ⟨16,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000010_21 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 21 = true ↔ a 1 + a 7 = a 8 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(7,1),(8,-1)] (by decide) ⟨21,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL01101_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL01101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL01101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL01101_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL01101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL01101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL01101_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL01101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL01101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL01101_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL01101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL01101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL01101_37 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL01101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 37 = true ↔ a 1 + a 5 = a 2 + a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL01101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(4,-1),(5,1)] (by decide) ⟨37,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_P2 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 5 = a 6 ∧ ¬ (a 1 + a 7 = a 8)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 5 = a 2 + a 4)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  rcases hb with h0 | h1
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := h0
    apply FLTrial.K9L000010.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,false), (7,false), (12,false), (19,false), (16,true), (21,false)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9L000010_1 a h0).1 h))
    · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9L000010_7 a h0).1 h))
    · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9L000010_12 a h0).1 h))
    · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9L000010_19 a h0).1 h))
    · exact (br_K9L000010_16 a h0).2 c4
    · exact Bool.eq_false_iff.2 (fun h => c5 ((br_K9L000010_21 a h0).1 h))
  · obtain ⟨c0, c1, c2, c3, c4⟩ := h1
    apply FLTrial.K9RefinedL01101.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,false), (7,true), (12,true), (19,false), (37,true)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL01101_1 a h0).1 h))
    · exact (br_K9RefinedL01101_7 a h0).2 c1
    · exact (br_K9RefinedL01101_12 a h0).2 c2
    · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL01101_19 a h0).1 h))
    · exact (br_K9RefinedL01101_37 a h0).2 c4

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1.H1 := FLTrial.Step.S9_P2
