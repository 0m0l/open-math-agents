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
namespace FLTrial.K9RefinedL000000000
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
  [(186,false),(209,false),(210,false),(144,false),(208,false),(207,false),(206,false)],
  [(223,true),(1,true),(2,true),(3,true),(4,true),(5,true),(6,true)],
  [(224,true),(7,true),(8,true),(9,true),(10,true),(11,true)],
  [(225,true),(12,true),(13,true),(14,true),(15,true)],
  [(226,true),(16,true),(17,true),(18,true)],
  [(227,true),(19,true),(20,true)],
  [(228,true),(21,true)],
  [(229,true),(22,true),(23,true),(24,true),(25,true),(26,true),(27,true),(28,true),(29,true),(30,true),(31,true)],
  [(230,true),(32,true),(33,true),(34,true),(35,true),(36,true),(37,true),(38,true),(39,true)],
  [(231,true),(40,true),(41,true),(42,true),(43,true),(44,true),(45,true)],
  [(232,true),(46,true),(47,true),(48,true),(49,true)],
  [(233,true),(50,true),(51,true)],
  [(234,true),(52,true),(53,true),(54,true),(55,true),(56,true),(57,true),(58,true),(59,true),(60,true),(61,true),(62,true),(63,true)],
  [(235,true),(64,true),(65,true),(66,true),(67,true),(68,true),(69,true),(70,true),(71,true),(72,true)],
  [(236,true),(73,true),(74,true),(75,true),(76,true),(77,true),(78,true)],
  [(237,true),(79,true),(80,true),(81,true)],
  [(238,true),(82,true),(83,true),(84,true),(85,true),(86,true),(87,true),(88,true),(89,true),(90,true),(91,true),(92,true),(93,true)],
  [(239,true),(94,true),(95,true),(96,true),(97,true),(98,true),(99,true),(100,true),(101,true)],
  [(240,true),(102,true),(103,true),(104,true),(105,true)],
  [(241,true),(106,true),(107,true),(108,true),(109,true),(110,true),(111,true),(112,true),(113,true),(114,true),(115,true)]
]
noncomputable def baseTableC1 : List Clause := [
  [(242,true),(116,true),(117,true),(118,true),(119,true),(120,true)],
  [(243,true),(121,true),(122,true),(123,true),(124,true),(125,true),(126,true)],
  [(223,false),(224,false),(225,false),(227,false),(228,false)],
  [(223,false),(224,false),(226,false),(227,false),(228,false)],
  [(223,false),(224,false),(226,false),(228,false),(233,false)],
  [(223,false),(224,false),(227,false),(228,false),(231,false)],
  [(223,false),(224,false),(227,false),(228,false),(232,false)],
  [(223,false),(224,false),(227,false),(228,false),(233,false)],
  [(223,false),(224,false),(227,false),(228,false),(234,false)],
  [(223,false),(224,false),(227,false),(228,false),(235,false)],
  [(223,false),(224,false),(227,false),(228,false),(236,false)],
  [(223,false),(224,false),(227,false),(228,false),(237,false)],
  [(223,false),(224,false),(227,false),(228,false),(243,false)],
  [(223,false),(224,false),(228,false),(231,false),(233,false)],
  [(223,false),(224,false),(228,false),(232,false),(233,false)],
  [(223,false),(224,false),(228,false),(233,false),(237,false)],
  [(223,false),(224,false),(228,false),(233,false),(243,false)],
  [(223,false),(225,false),(226,false),(227,false),(228,false)],
  [(223,false),(225,false),(226,false),(228,false),(233,false)],
  [(223,false),(225,false),(227,false),(228,false),(230,false)]
]
noncomputable def baseTableC2 : List Clause := [
  [(223,false),(225,false),(227,false),(228,false),(231,false)],
  [(223,false),(225,false),(227,false),(228,false),(232,false)],
  [(223,false),(225,false),(227,false),(228,false),(233,false)],
  [(223,false),(225,false),(228,false),(231,false),(233,false)],
  [(223,false),(225,false),(228,false),(232,false),(233,false)],
  [(223,false),(225,false),(228,false),(233,false),(237,false)],
  [(223,false),(226,false),(227,false),(228,false),(229,false)],
  [(223,false),(226,false),(227,false),(228,false),(230,false)],
  [(223,false),(226,false),(227,false),(228,false),(231,false)],
  [(223,false),(226,false),(227,false),(228,false),(232,false)],
  [(223,false),(226,false),(227,false),(228,false),(233,false)],
  [(223,false),(226,false),(227,false),(228,false),(234,false)],
  [(223,false),(226,false),(227,false),(228,false),(235,false)],
  [(223,false),(226,false),(227,false),(228,false),(236,false)],
  [(223,false),(226,false),(227,false),(228,false),(237,false)],
  [(223,false),(226,false),(227,false),(228,false),(242,false)],
  [(223,false),(226,false),(228,false),(229,false),(233,false)],
  [(223,false),(226,false),(228,false),(230,false),(233,false)],
  [(223,false),(226,false),(228,false),(231,false),(233,false)],
  [(223,false),(226,false),(228,false),(232,false),(233,false)]
]
noncomputable def baseTableC3 : List Clause := [
  [(223,false),(226,false),(228,false),(233,false),(234,false)],
  [(223,false),(226,false),(228,false),(233,false),(235,false)],
  [(223,false),(226,false),(228,false),(233,false),(236,false)],
  [(223,false),(226,false),(228,false),(233,false),(237,false)],
  [(223,false),(226,false),(228,false),(233,false),(239,false)],
  [(223,false),(226,false),(228,false),(233,false),(242,false)],
  [(223,false),(226,false),(228,false),(233,false),(243,false)],
  [(223,false),(227,false),(228,false),(229,false),(231,false)],
  [(223,false),(227,false),(228,false),(229,false),(233,false)],
  [(223,false),(227,false),(228,false),(230,false),(232,false)],
  [(223,false),(227,false),(228,false),(230,false),(233,false)],
  [(223,false),(227,false),(228,false),(231,false),(232,false)],
  [(223,false),(227,false),(228,false),(231,false),(233,false)],
  [(223,false),(227,false),(228,false),(231,false),(242,false)],
  [(223,false),(227,false),(228,false),(231,false),(243,false)],
  [(223,false),(227,false),(228,false),(232,false),(233,false)],
  [(223,false),(227,false),(228,false),(232,false),(234,false)],
  [(223,false),(227,false),(228,false),(232,false),(236,false)],
  [(223,false),(227,false),(228,false),(232,false),(237,false)],
  [(223,false),(227,false),(228,false),(233,false),(234,false)]
]
noncomputable def baseTableC4 : List Clause := [
  [(223,false),(227,false),(228,false),(233,false),(235,false)],
  [(223,false),(227,false),(228,false),(233,false),(236,false)],
  [(223,false),(227,false),(228,false),(233,false),(237,false)],
  [(223,false),(227,false),(228,false),(233,false),(242,false)],
  [(223,false),(227,false),(228,false),(233,false),(243,false)],
  [(223,false),(227,false),(228,false),(237,false),(243,false)],
  [(223,false),(227,false),(232,false),(242,false),(243,false)],
  [(223,false),(228,false),(229,false),(231,false),(233,false)],
  [(223,false),(228,false),(230,false),(232,false),(233,false)],
  [(223,false),(228,false),(231,false),(232,false),(233,false)],
  [(223,false),(228,false),(231,false),(233,false),(237,false)],
  [(223,false),(228,false),(232,false),(233,false),(234,false)],
  [(223,false),(228,false),(232,false),(233,false),(237,false)],
  [(223,false),(228,false),(233,false),(234,false),(237,false)],
  [(223,false),(228,false),(233,false),(235,false),(237,false)],
  [(223,false),(228,false),(233,false),(236,false),(237,false)],
  [(224,false),(225,false),(226,false),(227,false),(228,false)],
  [(224,false),(225,false),(226,false),(228,false),(232,false)],
  [(224,false),(225,false),(226,false),(228,false),(233,false)],
  [(224,false),(225,false),(227,false),(228,false),(230,false)]
]
noncomputable def baseTableC5 : List Clause := [
  [(224,false),(225,false),(227,false),(228,false),(231,false)],
  [(224,false),(225,false),(227,false),(228,false),(232,false)],
  [(224,false),(225,false),(227,false),(228,false),(233,false)],
  [(224,false),(225,false),(227,false),(228,false),(235,false)],
  [(224,false),(225,false),(227,false),(228,false),(237,false)],
  [(224,false),(225,false),(227,false),(228,false),(243,false)],
  [(224,false),(225,false),(228,false),(231,false),(233,false)],
  [(224,false),(225,false),(228,false),(232,false),(233,false)],
  [(224,false),(225,false),(228,false),(233,false),(237,false)],
  [(224,false),(225,false),(228,false),(233,false),(242,false)],
  [(224,false),(225,false),(228,false),(233,false),(243,false)],
  [(224,false),(226,false),(227,false),(228,false),(229,false)],
  [(224,false),(226,false),(227,false),(228,false),(230,false)],
  [(224,false),(226,false),(227,false),(228,false),(231,false)],
  [(224,false),(226,false),(227,false),(228,false),(232,false)],
  [(224,false),(226,false),(227,false),(228,false),(233,false)],
  [(224,false),(226,false),(227,false),(228,false),(234,false)],
  [(224,false),(226,false),(227,false),(228,false),(235,false)],
  [(224,false),(226,false),(227,false),(228,false),(236,false)],
  [(224,false),(226,false),(227,false),(228,false),(237,false)]
]
noncomputable def baseTableC6 : List Clause := [
  [(224,false),(226,false),(227,false),(228,false),(239,false)],
  [(224,false),(226,false),(227,false),(228,false),(242,false)],
  [(224,false),(226,false),(227,false),(228,false),(243,false)],
  [(224,false),(226,false),(228,false),(229,false),(233,false)],
  [(224,false),(226,false),(228,false),(230,false),(233,false)],
  [(224,false),(226,false),(228,false),(231,false),(233,false)],
  [(224,false),(226,false),(228,false),(232,false),(233,false)],
  [(224,false),(226,false),(228,false),(233,false),(234,false)],
  [(224,false),(226,false),(228,false),(233,false),(235,false)],
  [(224,false),(226,false),(228,false),(233,false),(236,false)],
  [(224,false),(226,false),(228,false),(233,false),(237,false)],
  [(224,false),(226,false),(228,false),(233,false),(241,false)],
  [(224,false),(226,false),(228,false),(233,false),(242,false)],
  [(224,false),(226,false),(228,false),(242,false),(243,false)],
  [(224,false),(227,false),(228,false),(229,false),(231,false)],
  [(224,false),(227,false),(228,false),(229,false),(232,false)],
  [(224,false),(227,false),(228,false),(229,false),(233,false)],
  [(224,false),(227,false),(228,false),(229,false),(234,false)],
  [(224,false),(227,false),(228,false),(229,false),(235,false)],
  [(224,false),(227,false),(228,false),(229,false),(237,false)]
]
noncomputable def baseTableC7 : List Clause := [
  [(224,false),(227,false),(228,false),(229,false),(242,false)],
  [(224,false),(227,false),(228,false),(229,false),(243,false)],
  [(224,false),(227,false),(228,false),(230,false),(232,false)],
  [(224,false),(227,false),(228,false),(230,false),(233,false)],
  [(224,false),(227,false),(228,false),(230,false),(243,false)],
  [(224,false),(227,false),(228,false),(231,false),(232,false)],
  [(224,false),(227,false),(228,false),(231,false),(233,false)],
  [(224,false),(227,false),(228,false),(231,false),(243,false)],
  [(224,false),(227,false),(228,false),(232,false),(233,false)],
  [(224,false),(227,false),(228,false),(232,false),(235,false)],
  [(224,false),(227,false),(228,false),(232,false),(237,false)],
  [(224,false),(227,false),(228,false),(232,false),(242,false)],
  [(224,false),(227,false),(228,false),(233,false),(234,false)],
  [(224,false),(227,false),(228,false),(233,false),(235,false)],
  [(224,false),(227,false),(228,false),(233,false),(236,false)],
  [(224,false),(227,false),(228,false),(233,false),(237,false)],
  [(224,false),(227,false),(228,false),(233,false),(239,false)],
  [(224,false),(227,false),(228,false),(233,false),(240,false)],
  [(224,false),(227,false),(228,false),(233,false),(242,false)],
  [(224,false),(227,false),(228,false),(233,false),(243,false)]
]
noncomputable def baseTableC8 : List Clause := [
  [(224,false),(227,false),(228,false),(236,false),(242,false)],
  [(224,false),(227,false),(228,false),(237,false),(242,false)],
  [(224,false),(228,false),(229,false),(231,false),(233,false)],
  [(224,false),(228,false),(229,false),(232,false),(233,false)],
  [(224,false),(228,false),(229,false),(233,false),(237,false)],
  [(224,false),(228,false),(229,false),(233,false),(243,false)],
  [(224,false),(228,false),(230,false),(232,false),(233,false)],
  [(224,false),(228,false),(231,false),(232,false),(233,false)],
  [(224,false),(228,false),(231,false),(233,false),(237,false)],
  [(224,false),(228,false),(231,false),(242,false),(243,false)],
  [(224,false),(228,false),(232,false),(233,false),(237,false)],
  [(224,false),(228,false),(232,false),(233,false),(242,false)],
  [(224,false),(228,false),(233,false),(235,false),(237,false)],
  [(224,false),(228,false),(233,false),(237,false),(239,false)],
  [(224,false),(228,false),(233,false),(237,false),(240,false)],
  [(224,false),(228,false),(233,false),(237,false),(243,false)],
  [(225,false),(226,false),(227,false),(228,false),(229,false)],
  [(225,false),(226,false),(227,false),(228,false),(230,false)],
  [(225,false),(226,false),(227,false),(228,false),(231,false)],
  [(225,false),(226,false),(227,false),(228,false),(232,false)]
]
noncomputable def baseTableC9 : List Clause := [
  [(225,false),(226,false),(227,false),(228,false),(233,false)],
  [(225,false),(226,false),(227,false),(228,false),(235,false)],
  [(225,false),(226,false),(227,false),(228,false),(236,false)],
  [(225,false),(226,false),(227,false),(228,false),(237,false)],
  [(225,false),(226,false),(227,false),(228,false),(242,false)],
  [(225,false),(226,false),(227,false),(228,false),(243,false)],
  [(225,false),(226,false),(228,false),(229,false),(233,false)],
  [(225,false),(226,false),(228,false),(230,false),(233,false)],
  [(225,false),(226,false),(228,false),(231,false),(233,false)],
  [(225,false),(226,false),(228,false),(232,false),(233,false)],
  [(225,false),(226,false),(228,false),(233,false),(237,false)],
  [(225,false),(226,false),(228,false),(233,false),(240,false)],
  [(225,false),(226,false),(228,false),(233,false),(242,false)],
  [(225,false),(226,false),(228,false),(233,false),(243,false)],
  [(225,false),(227,false),(228,false),(229,false),(231,false)],
  [(225,false),(227,false),(228,false),(229,false),(232,false)],
  [(225,false),(227,false),(228,false),(229,false),(233,false)],
  [(225,false),(227,false),(228,false),(230,false),(231,false)],
  [(225,false),(227,false),(228,false),(230,false),(233,false)],
  [(225,false),(227,false),(228,false),(230,false),(235,false)]
]
noncomputable def baseTableC10 : List Clause := [
  [(225,false),(227,false),(228,false),(230,false),(237,false)],
  [(225,false),(227,false),(228,false),(230,false),(242,false)],
  [(225,false),(227,false),(228,false),(230,false),(243,false)],
  [(225,false),(227,false),(228,false),(231,false),(232,false)],
  [(225,false),(227,false),(228,false),(231,false),(233,false)],
  [(225,false),(227,false),(228,false),(231,false),(235,false)],
  [(225,false),(227,false),(228,false),(231,false),(236,false)],
  [(225,false),(227,false),(228,false),(231,false),(237,false)],
  [(225,false),(227,false),(228,false),(231,false),(242,false)],
  [(225,false),(227,false),(228,false),(231,false),(243,false)],
  [(225,false),(227,false),(228,false),(232,false),(233,false)],
  [(225,false),(227,false),(228,false),(232,false),(237,false)],
  [(225,false),(227,false),(228,false),(232,false),(242,false)],
  [(225,false),(227,false),(228,false),(232,false),(243,false)],
  [(225,false),(227,false),(228,false),(233,false),(235,false)],
  [(225,false),(227,false),(228,false),(233,false),(236,false)],
  [(225,false),(227,false),(228,false),(233,false),(237,false)],
  [(225,false),(227,false),(228,false),(233,false),(239,false)],
  [(225,false),(227,false),(228,false),(233,false),(240,false)],
  [(225,false),(227,false),(228,false),(233,false),(242,false)]
]
noncomputable def baseTableC11 : List Clause := [
  [(225,false),(227,false),(228,false),(233,false),(243,false)],
  [(225,false),(227,false),(228,false),(236,false),(242,false)],
  [(225,false),(227,false),(228,false),(237,false),(242,false)],
  [(225,false),(228,false),(229,false),(231,false),(233,false)],
  [(225,false),(228,false),(229,false),(233,false),(237,false)],
  [(225,false),(228,false),(230,false),(233,false),(235,false)],
  [(225,false),(228,false),(230,false),(233,false),(237,false)],
  [(225,false),(228,false),(231,false),(232,false),(233,false)],
  [(225,false),(228,false),(231,false),(233,false),(237,false)],
  [(225,false),(228,false),(231,false),(233,false),(240,false)],
  [(225,false),(228,false),(231,false),(233,false),(243,false)],
  [(225,false),(228,false),(232,false),(233,false),(237,false)],
  [(225,false),(228,false),(232,false),(233,false),(240,false)],
  [(225,false),(228,false),(232,false),(233,false),(242,false)],
  [(225,false),(228,false),(232,false),(233,false),(243,false)],
  [(225,false),(228,false),(233,false),(235,false),(237,false)],
  [(225,false),(228,false),(233,false),(237,false),(243,false)],
  [(226,false),(227,false),(228,false),(229,false),(230,false)],
  [(226,false),(227,false),(228,false),(229,false),(231,false)],
  [(226,false),(227,false),(228,false),(229,false),(232,false)]
]
noncomputable def baseTableC12 : List Clause := [
  [(226,false),(227,false),(228,false),(229,false),(233,false)],
  [(226,false),(227,false),(228,false),(229,false),(236,false)],
  [(226,false),(227,false),(228,false),(229,false),(237,false)],
  [(226,false),(227,false),(228,false),(229,false),(243,false)],
  [(226,false),(227,false),(228,false),(230,false),(231,false)],
  [(226,false),(227,false),(228,false),(230,false),(232,false)],
  [(226,false),(227,false),(228,false),(230,false),(233,false)],
  [(226,false),(227,false),(228,false),(230,false),(235,false)],
  [(226,false),(227,false),(228,false),(230,false),(236,false)],
  [(226,false),(227,false),(228,false),(230,false),(237,false)],
  [(226,false),(227,false),(228,false),(230,false),(242,false)],
  [(226,false),(227,false),(228,false),(231,false),(232,false)],
  [(226,false),(227,false),(228,false),(231,false),(233,false)],
  [(226,false),(227,false),(228,false),(231,false),(236,false)],
  [(226,false),(227,false),(228,false),(231,false),(237,false)],
  [(226,false),(227,false),(228,false),(231,false),(242,false)],
  [(226,false),(227,false),(228,false),(231,false),(243,false)],
  [(226,false),(227,false),(228,false),(232,false),(233,false)],
  [(226,false),(227,false),(228,false),(232,false),(235,false)],
  [(226,false),(227,false),(228,false),(232,false),(236,false)]
]
noncomputable def baseTableC13 : List Clause := [
  [(226,false),(227,false),(228,false),(232,false),(237,false)],
  [(226,false),(227,false),(228,false),(232,false),(242,false)],
  [(226,false),(227,false),(228,false),(232,false),(243,false)],
  [(226,false),(227,false),(228,false),(233,false),(235,false)],
  [(226,false),(227,false),(228,false),(233,false),(236,false)],
  [(226,false),(227,false),(228,false),(233,false),(237,false)],
  [(226,false),(227,false),(228,false),(233,false),(238,false)],
  [(226,false),(227,false),(228,false),(233,false),(239,false)],
  [(226,false),(227,false),(228,false),(233,false),(240,false)],
  [(226,false),(227,false),(228,false),(233,false),(242,false)],
  [(226,false),(227,false),(228,false),(233,false),(243,false)],
  [(226,false),(227,false),(228,false),(236,false),(243,false)],
  [(226,false),(228,false),(229,false),(231,false),(233,false)],
  [(226,false),(228,false),(229,false),(232,false),(233,false)],
  [(226,false),(228,false),(229,false),(233,false),(237,false)],
  [(226,false),(228,false),(230,false),(231,false),(233,false)],
  [(226,false),(228,false),(230,false),(232,false),(233,false)],
  [(226,false),(228,false),(230,false),(233,false),(240,false)],
  [(226,false),(228,false),(230,false),(233,false),(242,false)],
  [(226,false),(228,false),(230,false),(237,false),(243,false)]
]
noncomputable def baseTableC14 : List Clause := [
  [(226,false),(228,false),(231,false),(232,false),(233,false)],
  [(226,false),(228,false),(231,false),(233,false),(235,false)],
  [(226,false),(228,false),(231,false),(233,false),(237,false)],
  [(226,false),(228,false),(231,false),(233,false),(240,false)],
  [(226,false),(228,false),(231,false),(233,false),(242,false)],
  [(226,false),(228,false),(231,false),(233,false),(243,false)],
  [(226,false),(228,false),(232,false),(233,false),(236,false)],
  [(226,false),(228,false),(232,false),(233,false),(237,false)],
  [(226,false),(228,false),(232,false),(233,false),(242,false)],
  [(226,false),(228,false),(232,false),(233,false),(243,false)],
  [(226,false),(228,false),(233,false),(240,false),(243,false)],
  [(227,false),(228,false),(229,false),(230,false),(233,false)],
  [(227,false),(228,false),(229,false),(231,false),(232,false)],
  [(227,false),(228,false),(229,false),(231,false),(233,false)],
  [(227,false),(228,false),(229,false),(231,false),(237,false)],
  [(227,false),(228,false),(229,false),(232,false),(233,false)],
  [(227,false),(228,false),(229,false),(233,false),(235,false)],
  [(227,false),(228,false),(229,false),(233,false),(236,false)],
  [(227,false),(228,false),(229,false),(233,false),(237,false)],
  [(227,false),(228,false),(229,false),(233,false),(243,false)]
]
noncomputable def baseTableC15 : List Clause := [
  [(227,false),(228,false),(230,false),(231,false),(232,false)],
  [(227,false),(228,false),(230,false),(231,false),(233,false)],
  [(227,false),(228,false),(230,false),(232,false),(233,false)],
  [(227,false),(228,false),(230,false),(232,false),(242,false)],
  [(227,false),(228,false),(230,false),(233,false),(235,false)],
  [(227,false),(228,false),(230,false),(233,false),(236,false)],
  [(227,false),(228,false),(230,false),(233,false),(237,false)],
  [(227,false),(228,false),(230,false),(233,false),(239,false)],
  [(227,false),(228,false),(230,false),(233,false),(240,false)],
  [(227,false),(228,false),(230,false),(233,false),(242,false)],
  [(227,false),(228,false),(230,false),(233,false),(243,false)],
  [(227,false),(228,false),(231,false),(232,false),(233,false)],
  [(227,false),(228,false),(231,false),(232,false),(237,false)],
  [(227,false),(228,false),(231,false),(233,false),(235,false)],
  [(227,false),(228,false),(231,false),(233,false),(236,false)],
  [(227,false),(228,false),(231,false),(233,false),(237,false)],
  [(227,false),(228,false),(231,false),(233,false),(239,false)],
  [(227,false),(228,false),(231,false),(233,false),(240,false)],
  [(227,false),(228,false),(231,false),(233,false),(242,false)],
  [(227,false),(228,false),(231,false),(237,false),(242,false)]
]
noncomputable def baseTableC16 : List Clause := [
  [(227,false),(228,false),(231,false),(237,false),(243,false)],
  [(227,false),(228,false),(232,false),(233,false),(235,false)],
  [(227,false),(228,false),(232,false),(233,false),(236,false)],
  [(227,false),(228,false),(232,false),(233,false),(237,false)],
  [(227,false),(228,false),(232,false),(233,false),(239,false)],
  [(227,false),(228,false),(232,false),(233,false),(240,false)],
  [(227,false),(228,false),(232,false),(235,false),(237,false)],
  [(227,false),(228,false),(232,false),(236,false),(243,false)],
  [(227,false),(228,false),(232,false),(237,false),(243,false)],
  [(227,false),(228,false),(233,false),(235,false),(237,false)],
  [(227,false),(228,false),(233,false),(236,false),(237,false)],
  [(227,false),(228,false),(233,false),(236,false),(239,false)],
  [(227,false),(228,false),(233,false),(236,false),(242,false)],
  [(227,false),(228,false),(233,false),(237,false),(239,false)],
  [(227,false),(228,false),(233,false),(237,false),(240,false)],
  [(227,false),(228,false),(233,false),(237,false),(242,false)],
  [(227,false),(228,false),(233,false),(237,false),(243,false)],
  [(227,false),(228,false),(233,false),(240,false),(243,false)],
  [(227,false),(231,false),(233,false),(236,false),(243,false)],
  [(227,false),(232,false),(233,false),(239,false),(242,false)]
]
noncomputable def baseTableC17 : List Clause := [
  [(227,false),(232,false),(237,false),(242,false),(243,false)],
  [(228,false),(229,false),(231,false),(232,false),(233,false)],
  [(228,false),(229,false),(231,false),(233,false),(237,false)],
  [(228,false),(229,false),(231,false),(233,false),(242,false)],
  [(228,false),(230,false),(231,false),(232,false),(233,false)],
  [(228,false),(230,false),(232,false),(233,false),(237,false)],
  [(228,false),(231,false),(232,false),(233,false),(237,false)],
  [(228,false),(231,false),(232,false),(233,false),(242,false)],
  [(228,false),(231,false),(233,false),(237,false),(242,false)],
  [(228,false),(231,false),(233,false),(237,false),(243,false)],
  [(228,false),(232,false),(233,false),(235,false),(237,false)],
  [(228,false),(232,false),(233,false),(237,false),(242,false)],
  [(228,false),(232,false),(233,false),(237,false),(243,false)],
  [(228,false),(233,false),(235,false),(237,false),(242,false)],
  [(228,false),(233,false),(236,false),(237,false),(243,false)],
  [(228,false),(233,false),(237,false),(242,false),(243,false)],
  [(1,false)],
  [(7,false)],
  [(12,false)],
  [(19,false)]
]
noncomputable def baseTableC18 : List Clause := [
  [(16,false)],
  [(21,false)],
  [(28,false)],
  [(51,false)],
  [(71,false)]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12,baseTableC13,baseTableC14,baseTableC15,baseTableC16,baseTableC17,baseTableC18].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  ([(10,true),(9,true)], ⟨0, 0, [(9,1),(10,-1)]⟩),
  ([(33,true),(24,true)], ⟨0, 0, [(24,-1),(33,1)]⟩),
  ([(37,true),(29,true)], ⟨0, 0, [(29,1),(37,-1)]⟩),
  ([(47,true),(43,true)], ⟨0, 0, [(43,1),(47,1)]⟩),
  ([(13,true),(9,true)], ⟨0, 0, [(9,-1),(13,1)]⟩),
  ([(23,true),(8,true)], ⟨0, 0, [(8,-1),(23,1)]⟩),
  ([(33,true),(13,true)], ⟨0, 0, [(13,-1),(33,1)]⟩),
  ([(22,true),(8,true)], ⟨0, 0, [(8,-1),(22,1)]⟩),
  ([(36,true),(27,true)], ⟨0, 0, [(27,1),(36,-1)]⟩),
  ([(35,true),(27,true)], ⟨0, 0, [(27,1),(35,1)]⟩),
  ([(34,true),(25,true)], ⟨0, 0, [(25,-1),(34,1)]⟩),
  ([(35,true),(26,true)], ⟨0, 0, [(26,-1),(35,1)]⟩),
  ([(38,true),(30,true)], ⟨0, 0, [(30,1),(38,-1)]⟩),
  ([(39,true),(31,true)], ⟨0, 0, [(31,1),(39,-1)]⟩),
  ([(34,true),(31,true)], ⟨0, 0, [(31,1),(34,1)]⟩),
  ([(32,true),(29,true)], ⟨0, 0, [(29,1),(32,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  ([(40,true),(13,true)], ⟨0, 0, [(13,-1),(40,1)]⟩),
  ([(41,true),(17,true)], ⟨0, 0, [(17,-1),(41,1)]⟩),
  ([(127,true),(49,true),(17,true)], ⟨0, 0, [(17,-1),(49,-1),(127,1)]⟩),
  ([(40,true),(17,true)], ⟨0, 0, [(17,-1),(40,1)]⟩),
  ([(17,true),(14,true)], ⟨0, 0, [(14,-1),(17,1)]⟩),
  ([(17,true),(10,true)], ⟨0, 0, [(10,-1),(17,1)]⟩),
  ([(47,true),(27,true),(13,true)], ⟨0, 0, [(27,1),(47,1)]⟩),
  ([(47,true),(26,true),(13,true)], ⟨0, 0, [(26,-1),(47,1)]⟩),
  ([(17,true),(15,true)], ⟨0, 0, [(15,-1),(17,1)]⟩),
  ([(50,true),(20,true)], ⟨0, 0, [(20,-1),(50,1)]⟩),
  ([(20,true),(11,true)], ⟨0, 0, [(11,-1),(20,1)]⟩),
  ([(49,true),(25,true),(13,true)], ⟨0, 0, [(13,1),(25,-1),(49,-1)]⟩),
  ([(46,true),(25,true),(8,true)], ⟨0, 0, [(25,-1),(46,1)]⟩),
  ([(35,true),(30,true),(20,true)], ⟨0, 0, [(20,-1),(30,1),(35,1)]⟩),
  ([(49,true),(29,true),(17,true),(13,true)], ⟨0, 0, [(13,1),(17,-1),(29,1),(49,-1)]⟩),
  ([(49,true),(26,true),(8,true)], ⟨0, 0, [(8,1),(26,-1),(49,-1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  ([(46,true),(17,true)], ⟨0, 0, [(17,-1),(46,1)]⟩),
  ([(50,true),(47,true)], ⟨0, 0, [(47,-1),(50,1)]⟩),
  ([(50,true),(48,true)], ⟨0, 0, [(48,1),(50,1)]⟩),
  ([(79,true),(47,true)], ⟨0, 0, [(47,-1),(79,1)]⟩),
  ([(66,true),(81,true),(45,true)], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  ([(66,true),(42,true)], ⟨0, 0, [(42,-1),(66,1)]⟩),
  ([(42,true),(18,true)], ⟨0, 0, [(18,-1),(42,1)]⟩),
  ([(75,true),(67,true)], ⟨0, 0, [(67,1),(75,-1)]⟩),
  ([(67,true),(78,true),(50,true)], ⟨0, 0, [(50,1),(67,1),(78,-1)]⟩),
  ([(74,true),(67,true)], ⟨0, 0, [(67,1),(74,1)]⟩),
  ([(74,true),(18,true)], ⟨0, 0, [(18,-1),(74,1)]⟩),
  ([(50,true),(18,true)], ⟨0, 0, [(18,-1),(50,1)]⟩),
  ([(80,true),(1,false),(50,true)], ⟨1, 1, [(50,1),(80,1)]⟩),
  ([(79,true),(50,true)], ⟨0, 0, [(50,-1),(79,1)]⟩),
  ([(76,true),(81,true)], ⟨0, 0, [(76,1),(81,-1)]⟩),
  ([(60,true),(73,true),(13,true)], ⟨0, 0, [(13,-1),(60,1),(73,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  ([(72,true),(55,true),(50,true)], ⟨0, 0, [(50,1),(55,-1),(72,-1)]⟩),
  ([(72,true),(63,true)], ⟨0, 0, [(63,1),(72,-1)]⟩),
  ([(57,true),(68,true)], ⟨0, 0, [(57,1),(68,-1)]⟩),
  ([(72,true),(56,true),(50,true)], ⟨0, 0, [(50,1),(56,1),(72,-1)]⟩),
  ([(56,true),(67,true)], ⟨0, 0, [(56,1),(67,-1)]⟩),
  ([(39,true),(27,true)], ⟨0, 0, [(27,1),(39,-1)]⟩),
  ([(34,true),(27,true)], ⟨0, 0, [(27,1),(34,1)]⟩),
  ([(37,true),(27,true),(17,true)], ⟨0, 0, [(27,1),(37,-1)]⟩),
  ([(45,true),(30,true),(17,true),(13,true)], ⟨0, 0, [(13,1),(17,-1),(30,1),(45,-1)]⟩),
  ([(45,true),(39,true)], ⟨0, 0, [(39,1),(45,-1)]⟩),
  ([(34,true),(26,true)], ⟨0, 0, [(26,-1),(34,1)]⟩),
  ([(44,true),(36,true),(17,true),(13,true)], ⟨0, 0, [(36,1),(44,-1)]⟩),
  ([(54,true),(34,true)], ⟨0, 0, [(34,-1),(54,1)]⟩),
  ([(64,true),(44,true)], ⟨0, 0, [(44,1),(64,1)]⟩),
  ([(61,true),(81,true),(50,true),(34,true),(17,true)], ⟨0, 0, [(34,-1),(50,1),(61,-1),(81,1)]⟩),
  ([(34,true),(29,true),(17,true)], ⟨0, 0, [(17,-1),(29,1),(34,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  ([(58,true),(29,true)], ⟨0, 0, [(29,1),(58,-1)]⟩),
  ([(61,true),(69,true),(29,true),(13,true),(8,true)], ⟨0, 0, [(8,1),(13,-1),(29,1),(69,-1)]⟩),
  ([(69,true),(29,true),(17,true),(8,true)], ⟨0, 0, [(8,1),(17,-1),(29,1),(69,-1)]⟩),
  ([(63,true),(78,true),(13,true)], ⟨0, 0, [(63,1),(78,-1)]⟩),
  ([(61,true),(2,false),(8,true)], ⟨2, 1, [(8,1),(61,1)]⟩),
  ([(44,true),(13,true),(8,true),(28,false)], ⟨28, 1, [(8,-1),(13,1),(44,1)]⟩),
  ([(61,true),(101,true),(34,true),(13,true),(8,true),(142,false)], ⟨142, 1, [(8,1),(13,1),(34,-1),(61,1),(101,-1)]⟩),
  ([(61,true),(71,false),(34,true),(24,true),(17,true),(8,true)], ⟨71, 1, [(8,1),(17,-1),(24,-1),(34,1),(61,1)]⟩),
  ([(59,true),(13,true),(8,true),(144,false)], ⟨144, 1, [(8,1),(13,1),(59,1)]⟩),
  ([(55,true),(75,false),(13,true)], ⟨75, 1, [(13,1),(55,-1)]⟩),
  ([(49,false),(34,true),(13,true)], ⟨49, 1, [(13,1),(34,-1)]⟩),
  ([(34,true),(30,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(17,-1),(30,1),(34,1)]⟩),
  ([(58,true),(37,true)], ⟨0, 0, [(37,1),(58,-1)]⟩),
  ([(52,true),(37,true)], ⟨0, 0, [(37,1),(52,1)]⟩),
  ([(144,true),(8,true),(142,false)], ⟨142, 1, [(8,-1),(144,1)]⟩),
  ([(60,true),(39,true)], ⟨0, 0, [(39,1),(60,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  ([(58,true),(39,true),(17,true)], ⟨0, 0, [(39,1),(58,-1)]⟩),
  ([(54,true),(39,true)], ⟨0, 0, [(39,1),(54,1)]⟩),
  ([(58,true),(25,true),(17,true)], ⟨0, 0, [(17,1),(25,-1),(58,-1)]⟩),
  ([(54,true),(25,true)], ⟨0, 0, [(25,-1),(54,1)]⟩),
  ([(68,true),(81,true),(17,true)], ⟨0, 0, [(68,1),(81,-1)]⟩),
  ([(57,true),(81,true),(17,true)], ⟨0, 0, [(57,1),(81,-1)]⟩),
  ([(53,true),(13,true)], ⟨0, 0, [(13,-1),(53,1)]⟩),
  ([(13,true),(10,true)], ⟨0, 0, [(10,-1),(13,1)]⟩),
  ([(32,true),(8,true)], ⟨0, 0, [(8,-1),(32,1)]⟩),
  ([(38,true),(31,true)], ⟨0, 0, [(31,1),(38,-1)]⟩),
  ([(43,true),(36,true)], ⟨0, 0, [(36,1),(43,-1)]⟩),
  ([(34,true),(30,true),(18,true),(13,true),(8,true)], ⟨0, 0, [(18,-1),(30,1),(34,1)]⟩),
  ([(41,true),(39,true)], ⟨0, 0, [(39,1),(41,1)]⟩),
  ([(41,true),(18,true)], ⟨0, 0, [(18,-1),(41,1)]⟩),
  ([(38,true),(27,true)], ⟨0, 0, [(27,1),(38,-1)]⟩),
  ([(77,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(77,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  ([(73,true),(2,true),(25,true),(13,true)], ⟨0, 0, [(25,-1),(73,1)]⟩),
  ([(14,true),(10,true)], ⟨0, 0, [(10,-1),(14,1)]⟩),
  ([(18,true),(15,true)], ⟨0, 0, [(15,-1),(18,1)]⟩),
  ([(22,true),(9,true)], ⟨0, 0, [(9,-1),(22,1)]⟩),
  ([(40,true),(30,true)], ⟨0, 0, [(30,1),(40,1)]⟩),
  ([(23,true),(9,true)], ⟨0, 0, [(9,-1),(23,1)]⟩),
  ([(32,true),(9,true)], ⟨0, 0, [(9,-1),(32,1)]⟩),
  ([(45,true),(25,true),(9,true)], ⟨0, 0, [(9,-1),(25,1),(45,1)]⟩),
  ([(69,true),(44,true)], ⟨0, 0, [(44,1),(69,-1)]⟩),
  ([(49,false),(25,true),(9,true)], ⟨49, 1, [(9,1),(25,-1)]⟩),
  ([(73,true),(25,true),(9,true)], ⟨0, 0, [(25,-1),(73,1)]⟩),
  ([(24,true),(9,true)], ⟨0, 0, [(9,-1),(24,1)]⟩),
  ([(34,true),(14,true)], ⟨0, 0, [(14,-1),(34,1)]⟩),
  ([(44,true),(38,true)], ⟨0, 0, [(38,1),(44,-1)]⟩),
  ([(54,true),(14,true)], ⟨0, 0, [(14,-1),(54,1)]⟩),
  ([(60,true),(78,true),(44,true)], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  ([(14,true),(11,true)], ⟨0, 0, [(11,-1),(14,1)]⟩),
  ([(49,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(49,-1)]⟩),
  ([(72,true),(78,true)], ⟨0, 0, [(72,1),(78,-1)]⟩),
  ([(78,true),(2,true),(37,true),(25,true)], ⟨0, 0, [(2,1),(25,-1),(37,-1),(78,-1)]⟩),
  ([(69,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩),
  ([(44,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(44,-1)]⟩),
  ([(33,true),(14,true)], ⟨0, 0, [(14,-1),(33,1)]⟩),
  ([(62,true),(81,true),(18,true),(14,true)], ⟨0, 0, [(14,1),(18,-1),(62,1),(81,-1)]⟩),
  ([(67,true),(81,true),(24,true),(8,true)], ⟨0, 0, [(8,-1),(24,1),(67,1),(81,-1)]⟩),
  ([(67,true),(81,true),(44,true)], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  ([(67,true),(78,true),(35,true),(14,true)], ⟨0, 0, [(14,-1),(35,1),(67,1),(78,-1)]⟩),
  ([(72,true),(81,true),(35,true),(24,true),(14,true),(8,true)], ⟨0, 0, [(8,-1),(14,1),(24,1),(35,-1),(72,1),(81,-1)]⟩),
  ([(70,true),(45,true)], ⟨0, 0, [(45,1),(70,-1)]⟩),
  ([(64,true),(45,true)], ⟨0, 0, [(45,1),(64,1)]⟩),
  ([(75,true),(56,true)], ⟨0, 0, [(56,1),(75,-1)]⟩),
  ([(75,true),(43,true)], ⟨0, 0, [(43,1),(75,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  ([(57,true),(81,true),(14,true)], ⟨0, 0, [(57,1),(81,-1)]⟩),
  ([(75,true),(81,true),(45,true)], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  ([(3,true),(8,true)], ⟨0, 0, [(3,-1),(8,1)]⟩),
  ([(4,true),(8,true)], ⟨0, 0, [(4,-1),(8,1)]⟩),
  ([(5,true),(8,true)], ⟨0, 0, [(5,-1),(8,1)]⟩),
  ([(8,true),(6,true)], ⟨0, 0, [(6,-1),(8,1)]⟩),
  ([(68,true),(2,true),(18,true)], ⟨0, 0, [(2,-1),(18,1),(68,1)]⟩),
  ([(61,false),(2,true),(8,true)], ⟨61, 1, [(2,1),(8,-1)]⟩),
  ([(78,true),(49,false),(2,true),(37,true),(8,true)], ⟨49, 1, [(2,-1),(8,1),(37,1),(78,1)]⟩),
  ([(78,true),(70,false),(24,true),(8,true)], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩),
  ([(75,true),(49,false),(2,true),(18,true),(14,true),(8,true)], ⟨49, 1, [(2,-1),(8,1),(14,-1),(18,1),(75,1)]⟩),
  ([(75,true),(18,true),(8,true),(183,false)], ⟨183, 1, [(8,1),(18,1),(75,1)]⟩),
  ([(71,false),(2,true),(35,true),(24,true),(18,true)], ⟨71, 1, [(2,1),(18,-1),(24,-1),(35,1)]⟩),
  ([(4,true),(9,true)], ⟨0, 0, [(4,-1),(9,1)]⟩),
  ([(18,true),(6,true)], ⟨0, 0, [(6,-1),(18,1)]⟩),
  ([(166,true),(2,true),(14,true)], ⟨0, 0, [(2,1),(14,1),(166,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  ([(40,true),(38,true)], ⟨0, 0, [(38,1),(40,1)]⟩),
  ([(14,true),(9,true),(101,false)], ⟨101, 1, [(9,1),(14,-1)]⟩),
  ([(163,true),(3,true),(37,false)], ⟨37, 1, [(3,-1),(163,1)]⟩),
  ([(69,true),(144,true),(2,true),(14,true)], ⟨0, 0, [(2,-1),(14,-1),(69,-1),(144,1)]⟩),
  ([(161,true),(2,true),(14,true),(182,false)], ⟨182, 1, [(2,3),(14,3),(161,1)]⟩),
  ([(62,false),(2,true),(9,true)], ⟨62, 1, [(2,1),(9,-1)]⟩),
  ([(2,true),(14,true),(182,true),(161,false)], ⟨161, 1, [(2,-3),(14,-3),(182,1)]⟩),
  ([(66,true),(2,true),(26,true)], ⟨0, 0, [(26,-1),(66,1)]⟩),
  ([(67,true),(2,true),(29,true),(18,true)], ⟨0, 0, [(2,1),(18,-1),(29,1),(67,-1)]⟩),
  ([(67,true),(2,true),(26,true)], ⟨0, 0, [(2,1),(26,-1),(67,-1)]⟩),
  ([(67,true),(2,true),(24,true),(18,true),(14,true)], ⟨0, 0, [(2,-1),(14,-1),(18,1),(24,1),(67,1)]⟩),
  ([(64,true),(2,true),(14,true),(8,true)], ⟨0, 0, [(14,-1),(64,1)]⟩),
  ([(40,true),(14,true)], ⟨0, 0, [(14,-1),(40,1)]⟩),
  ([(44,true),(39,true)], ⟨0, 0, [(39,1),(44,-1)]⟩),
  ([(69,true),(2,true),(39,true),(8,true)], ⟨0, 0, [(39,1),(69,-1)]⟩),
  ([(76,true),(2,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(2,-1),(8,1),(14,-1),(18,1),(76,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  ([(35,true),(29,true),(18,true)], ⟨0, 0, [(18,-1),(29,1),(35,1)]⟩),
  ([(38,true),(26,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(18,1),(26,-1),(38,-1)]⟩),
  ([(36,true),(24,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(8,-1),(24,1),(36,1)]⟩),
  ([(72,true),(2,true),(38,true),(25,true)], ⟨0, 0, [(2,-1),(25,1),(38,1),(72,1)]⟩),
  ([(101,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(101,-1)]⟩),
  ([(97,true),(2,true),(18,true)], ⟨0, 0, [(2,1),(18,-1),(97,-1)]⟩),
  ([(99,true),(2,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(99,-1)]⟩),
  ([(94,true),(2,true),(25,true),(8,true)], ⟨0, 0, [(25,-1),(94,1)]⟩),
  ([(37,true),(26,true),(18,true)], ⟨0, 0, [(18,1),(26,-1),(37,-1)]⟩),
  ([(70,true),(26,true),(8,true)], ⟨0, 0, [(8,1),(26,-1),(70,-1)]⟩),
  ([(73,true),(2,true),(26,true),(13,true)], ⟨0, 0, [(26,-1),(73,1)]⟩),
  ([(77,true),(2,true),(18,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(8,-1),(13,1),(18,-1),(77,-1)]⟩),
  ([(2,true),(13,true),(183,true)], ⟨0, 0, [(2,1),(13,1),(183,-1)]⟩),
  ([(80,true),(2,true),(18,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(8,-1),(13,1),(18,-1),(80,-1)]⟩),
  ([(79,true),(2,true),(18,true),(13,true),(8,true)], ⟨0, 0, [(18,-1),(79,1)]⟩),
  ([(37,true),(30,true)], ⟨0, 0, [(30,1),(37,-1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  ([(33,true),(27,true)], ⟨0, 0, [(27,1),(33,1)]⟩),
  ([(2,true),(36,true),(24,true)], ⟨0, 0, [(2,-1),(24,1),(36,1)]⟩),
  ([(34,true),(29,true),(18,true)], ⟨0, 0, [(18,-1),(29,1),(34,1)]⟩),
  ([(2,true),(36,true),(29,true),(18,true)], ⟨0, 0, [(2,-1),(18,1),(29,-1),(36,1)]⟩),
  ([(33,true),(25,true)], ⟨0, 0, [(25,-1),(33,1)]⟩),
  ([(35,true),(31,true),(18,true)], ⟨0, 0, [(18,-1),(31,1),(35,1)]⟩),
  ([(78,true),(2,true),(35,true),(25,true),(18,true)], ⟨0, 0, [(2,1),(18,-1),(25,-1),(35,1),(78,-1)]⟩),
  ([(25,true),(10,true)], ⟨0, 0, [(10,-1),(25,1)]⟩),
  ([(44,true),(30,true)], ⟨0, 0, [(30,1),(44,-1)]⟩),
  ([(44,true),(23,true),(10,true)], ⟨0, 0, [(10,-1),(23,1)]⟩),
  ([(44,true),(22,true),(10,true)], ⟨0, 0, [(10,-1),(22,1)]⟩),
  ([(18,true),(11,true)], ⟨0, 0, [(11,-1),(18,1)]⟩),
  ([(35,true),(30,true),(18,true)], ⟨0, 0, [(18,-1),(30,1),(35,1)]⟩),
  ([(2,true),(35,true),(23,true),(18,true)], ⟨0, 0, [(2,-1),(18,1),(23,1),(35,-1)]⟩),
  ([(2,true),(22,true)], ⟨0, 0, [(2,-1),(22,1)]⟩),
  ([(66,true),(18,true)], ⟨0, 0, [(18,-1),(66,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  ([(2,true),(37,true),(23,true)], ⟨0, 0, [(2,-1),(23,1),(37,1)]⟩),
  ([(37,true),(31,true)], ⟨0, 0, [(31,1),(37,-1)]⟩),
  ([(2,true),(25,true),(14,true),(142,false)], ⟨142, 1, [(2,1),(14,1),(25,-1)]⟩),
  ([(5,true),(9,true)], ⟨0, 0, [(5,-1),(9,1)]⟩),
  ([(5,true),(14,true)], ⟨0, 0, [(5,-1),(14,1)]⟩),
  ([(4,true),(22,true)], ⟨0, 0, [(4,-1),(22,1)]⟩),
  ([(4,true),(23,true)], ⟨0, 0, [(4,-1),(23,1)]⟩),
  ([(4,true),(44,true),(190,false)], ⟨190, 1, [(4,1),(44,1)]⟩),
  ([(81,true),(61,false),(18,true),(14,true)], ⟨61, 1, [(14,-1),(18,1),(81,1)]⟩),
  ([(47,true),(18,true)], ⟨0, 0, [(18,-1),(47,1)]⟩),
  ([(49,true),(45,true)], ⟨0, 0, [(45,1),(49,-1)]⟩),
  ([(40,true),(18,true)], ⟨0, 0, [(18,-1),(40,1)]⟩),
  ([(127,true),(48,true),(18,true)], ⟨0, 0, [(18,-1),(48,-1),(127,1)]⟩),
  ([(48,true),(43,true)], ⟨0, 0, [(43,1),(48,-1)]⟩),
  ([(43,true),(26,true),(9,true)], ⟨0, 0, [(9,-1),(26,1),(43,1)]⟩),
  ([(49,true),(29,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(29,1),(49,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  ([(49,true),(30,true),(14,true),(9,true)], ⟨0, 0, [(9,1),(14,-1),(30,1),(49,-1)]⟩),
  ([(39,true),(29,true),(14,true),(9,true)], ⟨0, 0, [(9,-1),(14,1),(29,-1),(39,1)]⟩),
  ([(43,true),(29,true),(18,true),(9,true)], ⟨0, 0, [(9,-1),(18,1),(29,-1),(43,1)]⟩),
  ([(49,true),(29,true),(18,true),(8,true)], ⟨0, 0, [(8,1),(18,-1),(29,1),(49,-1)]⟩),
  ([(49,true),(43,true)], ⟨0, 0, [(43,1),(49,-1)]⟩),
  ([(20,true),(18,true)], ⟨0, 0, [(18,-1),(20,1)]⟩),
  ([(20,true),(15,true)], ⟨0, 0, [(15,-1),(20,1)]⟩),
  ([(41,true),(31,true)], ⟨0, 0, [(31,1),(41,1)]⟩),
  ([(42,true),(36,true)], ⟨0, 0, [(36,1),(42,1)]⟩),
  ([(42,true),(35,true)], ⟨0, 0, [(35,-1),(42,1)]⟩),
  ([(32,true),(30,true)], ⟨0, 0, [(30,1),(32,1)]⟩),
  ([(47,true),(42,true)], ⟨0, 0, [(42,-1),(47,1)]⟩),
  ([(47,true),(35,true)], ⟨0, 0, [(35,-1),(47,1)]⟩),
  ([(40,true),(33,true)], ⟨0, 0, [(33,-1),(40,1)]⟩),
  ([(41,true),(34,true)], ⟨0, 0, [(34,-1),(41,1)]⟩),
  ([(74,true),(47,true)], ⟨0, 0, [(47,-1),(74,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  ([(73,true),(49,true)], ⟨0, 0, [(49,1),(73,1)]⟩),
  ([(40,true),(24,true)], ⟨0, 0, [(24,-1),(40,1)]⟩),
  ([(32,true),(23,true)], ⟨0, 0, [(23,-1),(32,1)]⟩),
  ([(77,true),(49,true)], ⟨0, 0, [(49,1),(77,-1)]⟩),
  ([(34,true),(17,true),(37,false)], ⟨37, 1, [(17,1),(34,-1)]⟩),
  ([(59,true),(71,false),(34,true),(17,true)], ⟨71, 1, [(17,-1),(34,1),(59,1)]⟩),
  ([(42,true),(38,true),(20,true)], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  ([(37,true),(17,true),(34,false)], ⟨34, 1, [(17,1),(37,-1)]⟩),
  ([(49,true),(37,true),(17,true),(13,false)], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  ([(47,true),(20,true)], ⟨0, 0, [(20,-1),(47,1)]⟩),
  ([(44,true),(35,true),(20,true)], ⟨0, 0, [(20,1),(35,-1),(44,-1)]⟩),
  ([(114,true),(49,true),(23,true)], ⟨0, 0, [(23,1),(49,1),(114,-1)]⟩),
  ([(49,true),(44,true),(37,true),(14,true),(161,false)], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  ([(61,true),(49,true),(44,true),(37,true),(14,true),(162,false)], ⟨162, 1, [(14,2),(37,-1),(44,2),(49,2),(61,3)]⟩),
  ([(61,true),(104,true),(18,true),(14,true)], ⟨0, 0, [(14,1),(18,-1),(61,1),(104,-1)]⟩),
  ([(42,true),(39,true),(20,true)], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  ([(32,true),(14,true)], ⟨0, 0, [(14,-1),(32,1)]⟩),
  ([(41,true),(14,true)], ⟨0, 0, [(14,-1),(41,1)]⟩),
  ([(46,true),(14,true)], ⟨0, 0, [(14,-1),(46,1)]⟩),
  ([(44,true),(37,true),(13,true),(141,false)], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  ([(59,true),(13,true),(142,false)], ⟨142, 1, [(13,1),(59,1)]⟩),
  ([(59,true),(70,false),(17,true),(13,true)], ⟨70, 1, [(13,1),(17,-1),(59,1)]⟩),
  ([(24,true),(13,true),(28,false)], ⟨28, 1, [(13,1),(24,-1)]⟩),
  ([(142,true),(59,false),(13,true)], ⟨59, 1, [(13,-1),(142,1)]⟩),
  ([(61,true),(44,true),(13,true),(142,false)], ⟨142, 1, [(13,1),(44,1),(61,1)]⟩),
  ([(58,true),(49,true),(17,true),(13,true)], ⟨0, 0, [(13,-1),(17,1),(49,1),(58,-1)]⟩),
  ([(54,true),(49,true),(13,true)], ⟨0, 0, [(13,-1),(49,1),(54,1)]⟩),
  ([(49,true),(31,true),(13,true)], ⟨0, 0, [(31,1),(49,-1)]⟩),
  ([(49,true),(13,true),(34,false)], ⟨34, 1, [(13,1),(49,-1)]⟩),
  ([(4,true),(13,true)], ⟨0, 0, [(4,-1),(13,1)]⟩),
  ([(142,true),(3,true),(37,true)], ⟨0, 0, [(3,-1),(37,-1),(142,1)]⟩),
  ([(70,true),(2,true),(17,true),(28,false)], ⟨28, 1, [(2,-1),(17,1),(70,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  ([(5,true),(13,true)], ⟨0, 0, [(5,-1),(13,1)]⟩),
  ([(64,true),(13,true)], ⟨0, 0, [(13,-1),(64,1)]⟩),
  ([(3,true),(23,true)], ⟨0, 0, [(3,-1),(23,1)]⟩),
  ([(2,true),(38,true),(13,true),(159,false)], ⟨159, 1, [(2,1),(13,1),(38,1)]⟩),
  ([(2,true),(38,true),(13,true),(157,false)], ⟨157, 1, [(2,1),(13,2),(38,1)]⟩),
  ([(38,true),(17,true),(13,true),(8,true),(25,false)], ⟨25, 1, [(8,1),(13,-1),(17,1),(38,-1)]⟩),
  ([(38,true),(17,true),(13,true),(45,false)], ⟨45, 1, [(13,1),(17,-1),(38,1)]⟩),
  ([(38,true),(13,true),(127,false)], ⟨127, 1, [(13,1),(38,1)]⟩),
  ([(39,true),(29,true),(17,true),(8,true)], ⟨0, 0, [(8,-1),(17,1),(29,-1),(39,1)]⟩),
  ([(2,true),(39,true),(29,true),(17,true)], ⟨0, 0, [(2,-1),(17,1),(29,-1),(39,1)]⟩),
  ([(2,true),(39,true),(23,true)], ⟨0, 0, [(2,-1),(23,1),(39,1)]⟩),
  ([(3,true),(22,true),(17,true),(13,true)], ⟨0, 0, [(3,-1),(22,1)]⟩),
  ([(32,true),(13,true)], ⟨0, 0, [(13,-1),(32,1)]⟩),
  ([(81,true),(119,true),(144,true),(142,true)], ⟨0, 0, [(81,1),(119,-1),(142,-2),(144,1)]⟩),
  ([(3,true),(37,true),(163,false)], ⟨163, 1, [(3,1),(37,1)]⟩),
  ([(3,true),(45,true),(25,true)], ⟨0, 0, [(3,-1),(25,1),(45,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  ([(42,true),(27,true)], ⟨0, 0, [(27,1),(42,1)]⟩),
  ([(3,true),(45,true),(29,true),(17,true)], ⟨0, 0, [(3,-1),(17,1),(29,-1),(45,1)]⟩),
  ([(45,true),(31,true)], ⟨0, 0, [(31,1),(45,-1)]⟩),
  ([(17,true),(6,true)], ⟨0, 0, [(6,-1),(17,1)]⟩),
  ([(127,true),(159,true),(23,true),(13,true)], ⟨0, 0, [(13,-1),(23,1),(127,2),(159,-1)]⟩),
  ([(29,true),(17,true),(25,false)], ⟨25, 1, [(17,1),(29,-1)]⟩),
  ([(127,true),(8,false),(29,true)], ⟨8, 1, [(29,-1),(127,1)]⟩),
  ([(25,true),(17,true),(29,false)], ⟨29, 1, [(17,1),(25,-1)]⟩),
  ([(101,true),(159,true),(17,true),(13,true),(8,true),(160,false)], ⟨160, 1, [(8,-1),(13,1),(17,-1),(101,-1),(159,2)]⟩),
  ([(159,true),(2,true),(127,false)], ⟨127, 1, [(2,-1),(159,1)]⟩),
  ([(157,true),(13,true),(159,false)], ⟨159, 1, [(13,-1),(157,1)]⟩),
  ([(29,true),(8,true),(127,false)], ⟨127, 1, [(8,1),(29,1)]⟩),
  ([(127,true),(2,true),(159,false)], ⟨159, 1, [(2,1),(127,1)]⟩),
  ([(127,true),(13,true),(38,false)], ⟨38, 1, [(13,-1),(127,1)]⟩),
  ([(69,true),(2,true),(31,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(13,-1),(31,1),(69,-2)]⟩),
  ([(127,true),(81,true),(96,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(17,-1),(81,1),(96,-1),(127,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  ([(127,true),(81,true),(95,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(13,-1),(17,-1),(81,1),(95,1),(127,1)]⟩),
  ([(127,true),(81,true),(102,true)], ⟨0, 0, [(81,1),(102,1)]⟩),
  ([(60,true),(2,true),(34,true)], ⟨0, 0, [(2,-1),(34,1),(60,1)]⟩),
  ([(100,true),(2,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(17,-1),(100,-1)]⟩),
  ([(121,true),(42,true),(2,true),(17,true),(13,true)], ⟨0, 0, [(42,-1),(121,1)]⟩),
  ([(122,true),(42,true),(2,true),(17,true),(13,true)], ⟨0, 0, [(2,1),(42,-1),(122,-1)]⟩),
  ([(69,true),(42,true),(2,true),(37,true),(17,true),(13,true),(8,true),(123,true)], ⟨0, 0, [(2,1),(42,-1),(69,-2),(123,-1)]⟩),
  ([(124,true),(69,true),(42,true),(2,true),(37,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(42,-1),(69,-2),(124,-1)]⟩),
  ([(70,true),(59,false),(17,true),(13,true)], ⟨59, 1, [(13,-1),(17,1),(70,1)]⟩),
  ([(75,true),(61,false),(42,true),(13,true)], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩),
  ([(78,true),(61,false),(17,true),(13,true)], ⟨61, 1, [(13,-1),(17,1),(78,1)]⟩),
  ([(61,true),(126,true),(69,true),(42,true),(37,true),(17,true),(13,true)], ⟨0, 0, [(17,1),(42,-1),(69,-1),(126,-1)]⟩),
  ([(62,true),(1,false),(13,true)], ⟨1, 1, [(13,1),(62,1)]⟩),
  ([(57,true),(67,true)], ⟨0, 0, [(57,1),(67,-1)]⟩),
  ([(44,true),(27,true),(20,true)], ⟨0, 0, [(27,1),(44,-1)]⟩),
  ([(72,true),(54,true),(8,true)], ⟨0, 0, [(8,-1),(54,1),(72,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  ([(76,true),(57,true),(13,true)], ⟨0, 0, [(57,1),(76,-1)]⟩),
  ([(63,true),(141,true),(37,true),(17,true),(128,false)], ⟨128, 1, [(17,1),(37,-1),(63,1),(141,1)]⟩),
  ([(142,true),(2,true),(28,false)], ⟨28, 1, [(2,-1),(142,1)]⟩),
  ([(13,true),(6,true)], ⟨0, 0, [(6,-1),(13,1)]⟩),
  ([(37,true),(27,true)], ⟨0, 0, [(27,1),(37,-1)]⟩),
  ([(41,true),(25,true)], ⟨0, 0, [(25,-1),(41,1)]⟩),
  ([(46,true),(25,true),(13,true)], ⟨0, 0, [(25,-1),(46,1)]⟩),
  ([(70,true),(3,true),(34,true)], ⟨0, 0, [(3,-1),(34,1),(70,1)]⟩),
  ([(72,true),(142,true),(3,true),(44,true),(34,true),(13,true)], ⟨0, 0, [(3,-2),(13,1),(34,1),(44,1),(72,1)]⟩),
  ([(88,true),(44,true),(2,true)], ⟨0, 0, [(44,1),(88,-1)]⟩),
  ([(82,true),(44,true),(2,true)], ⟨0, 0, [(2,-1),(44,1),(82,1)]⟩),
  ([(3,true),(22,true)], ⟨0, 0, [(3,-1),(22,1)]⟩),
  ([(46,true),(41,true)], ⟨0, 0, [(41,-1),(46,1)]⟩),
  ([(46,true),(45,true)], ⟨0, 0, [(45,1),(46,1)]⟩),
  ([(96,true),(2,true),(23,true),(18,true),(13,true)], ⟨0, 0, [(2,1),(18,-1),(96,-1)]⟩),
  ([(43,true),(35,true),(13,true)], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  ([(37,true),(35,true),(17,true)], ⟨0, 0, [(17,1),(35,-1),(37,-1)]⟩),
  ([(17,true),(11,true)], ⟨0, 0, [(11,-1),(17,1)]⟩),
  ([(48,true),(27,true),(8,true)], ⟨0, 0, [(27,1),(48,-1)]⟩),
  ([(48,true),(42,true),(13,true)], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  ([(80,true),(116,true),(8,true)], ⟨0, 0, [(8,-1),(80,1),(116,1)]⟩),
  ([(80,true),(117,true),(8,true)], ⟨0, 0, [(80,1),(117,-1)]⟩),
  ([(76,true),(80,true)], ⟨0, 0, [(76,1),(80,-1)]⟩),
  ([(98,true),(20,true),(8,true)], ⟨0, 0, [(8,-1),(20,1),(98,1)]⟩),
  ([(20,true),(8,true),(110,false)], ⟨110, 1, [(8,1),(20,-1)]⟩),
  ([(158,true),(8,true),(160,false)], ⟨160, 1, [(8,-2),(158,1)]⟩),
  ([(73,true),(63,true),(127,true),(13,true)], ⟨0, 0, [(13,-2),(63,1),(73,1),(127,1)]⟩),
  ([(57,true),(127,true),(66,true)], ⟨0, 0, [(57,1),(66,1)]⟩),
  ([(80,true),(127,true),(20,true)], ⟨0, 0, [(20,-1),(80,-1),(127,1)]⟩),
  ([(127,true),(157,true),(160,true),(71,false),(8,true)], ⟨71, 1, [(8,1),(127,-1),(157,-1),(160,1)]⟩),
  ([(81,true),(118,true),(8,true)], ⟨0, 0, [(81,1),(118,-1)]⟩),
  ([(127,true),(81,true),(157,true),(48,true),(17,true),(8,true),(158,false)], ⟨158, 1, [(8,1),(17,-1),(48,-1),(81,1),(127,2),(157,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  ([(127,true),(81,true),(157,true),(159,true),(47,true),(17,true),(8,true)], ⟨0, 0, [(17,-1),(47,1),(81,1),(127,2),(159,-1)]⟩),
  ([(79,true),(67,true),(17,true)], ⟨0, 0, [(17,-1),(67,1),(79,1)]⟩),
  ([(48,true),(26,true),(13,true)], ⟨0, 0, [(13,1),(26,-1),(48,-1)]⟩),
  ([(73,true),(56,true),(13,true)], ⟨0, 0, [(13,-1),(56,1),(73,1)]⟩),
  ([(60,true),(72,true),(127,true),(13,true)], ⟨0, 0, [(13,-1),(60,-1),(72,1),(127,1)]⟩),
  ([(127,true),(103,true),(20,true)], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  ([(127,true),(159,true),(47,true),(13,true),(201,false)], ⟨201, 1, [(13,1),(47,1),(127,1),(159,1)]⟩),
  ([(66,true),(8,true),(201,true),(160,false)], ⟨160, 1, [(8,-1),(66,-1),(201,1)]⟩),
  ([(79,true),(127,true),(159,true),(48,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(8,-1),(48,1),(79,1)]⟩),
  ([(127,true),(67,true),(81,false),(17,true)], ⟨81, 1, [(17,1),(67,1),(127,-1)]⟩),
  ([(79,true),(66,true),(17,true)], ⟨0, 0, [(66,-1),(79,1)]⟩),
  ([(80,true),(127,true),(97,true),(157,true),(159,true),(17,true),(8,true)], ⟨0, 0, [(8,-1),(80,-1),(97,1),(127,1)]⟩),
  ([(127,true),(66,true),(98,true),(157,true),(159,true),(8,true)], ⟨0, 0, [(66,1),(98,1),(127,2),(157,-1)]⟩),
  ([(66,true),(95,true),(157,true),(159,true),(8,true)], ⟨0, 0, [(66,-1),(95,1)]⟩),
  ([(127,true),(66,true),(104,true),(96,true),(157,true),(159,true),(17,true),(8,true)], ⟨0, 0, [(17,-1),(96,-1),(104,1),(127,1)]⟩),
  ([(105,true),(96,true),(157,true),(17,true),(8,true)], ⟨0, 0, [(8,-1),(17,-2),(96,-1),(105,1),(157,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  ([(80,true),(67,true),(17,true)], ⟨0, 0, [(67,1),(80,-1)]⟩),
  ([(67,true),(103,true),(98,true),(157,true),(159,true),(17,true),(8,true)], ⟨0, 0, [(8,-2),(98,1),(103,-1),(159,1)]⟩),
  ([(127,true),(67,true),(104,true),(98,true),(157,true),(159,true),(17,true),(8,true)], ⟨0, 0, [(98,1),(104,-1)]⟩),
  ([(105,true),(67,true),(98,true),(157,true),(159,true),(17,true),(8,true)], ⟨0, 0, [(98,1),(105,-1)]⟩),
  ([(127,true),(67,true),(97,true),(157,true),(159,true),(8,true),(160,false)], ⟨160, 1, [(8,-1),(67,1),(97,-1),(127,-1),(157,1),(159,1)]⟩),
  ([(74,true),(127,true),(81,true),(17,true)], ⟨0, 0, [(17,-2),(74,1),(81,1),(127,1)]⟩),
  ([(48,true),(13,true),(35,false)], ⟨35, 1, [(13,1),(48,-1)]⟩),
  ([(128,true),(56,false),(20,true),(13,true)], ⟨56, 1, [(13,-1),(20,-1),(128,1)]⟩),
  ([(127,true),(20,true),(13,true),(35,false)], ⟨35, 1, [(13,1),(20,1),(127,-1)]⟩),
  ([(56,true),(127,true),(81,true),(17,true)], ⟨0, 0, [(17,1),(56,1),(81,-1),(127,-1)]⟩),
  ([(76,true),(63,true),(68,true),(20,true),(17,true),(13,true)], ⟨0, 0, [(68,1),(76,-1)]⟩),
  ([(56,true),(20,true),(17,true),(13,true),(8,true),(176,false)], ⟨176, 1, [(8,1),(13,1),(17,1),(20,1),(56,1)]⟩),
  ([(127,true),(176,true),(1,false),(17,true),(8,true)], ⟨1, 1, [(8,-1),(17,-1),(127,-1),(176,1)]⟩),
  ([(75,true),(35,true),(13,true)], ⟨0, 0, [(13,1),(35,-1),(75,-1)]⟩),
  ([(80,true),(55,true),(13,true)], ⟨0, 0, [(13,1),(55,-1),(80,-1)]⟩),
  ([(50,true),(26,true),(17,true)], ⟨0, 0, [(26,-1),(50,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  ([(127,true),(81,true),(159,true),(50,true)], ⟨0, 0, [(50,1),(81,1),(127,1),(159,-1)]⟩),
  ([(66,true),(35,true)], ⟨0, 0, [(35,-1),(66,1)]⟩),
  ([(69,true),(45,true),(2,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(45,1),(69,-1)]⟩),
  ([(95,true),(48,true),(2,true)], ⟨0, 0, [(2,-1),(48,1),(95,1)]⟩),
  ([(96,true),(48,true),(2,true)], ⟨0, 0, [(48,1),(96,-1)]⟩),
  ([(45,true),(2,true),(17,true),(13,true),(157,false)], ⟨157, 1, [(2,1),(13,1),(17,1),(45,1)]⟩),
  ([(54,true),(45,true),(13,true)], ⟨0, 0, [(13,-1),(45,1),(54,1)]⟩),
  ([(125,true),(13,true),(21,false)], ⟨21, 1, [(13,1),(125,-1)]⟩),
  ([(54,true),(35,true)], ⟨0, 0, [(35,-1),(54,1)]⟩),
  ([(176,true),(2,true),(39,true),(180,false)], ⟨180, 1, [(2,-1),(39,1),(176,1)]⟩),
  ([(80,true),(2,true),(39,true),(20,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(13,1),(20,-1),(39,1),(80,-1)]⟩),
  ([(63,true),(66,true),(39,true),(26,true),(20,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(8,1),(13,-1),(20,-1),(26,-1),(66,2)]⟩),
  ([(57,true),(66,true),(26,true),(20,true),(13,true),(8,true)], ⟨0, 0, [(8,1),(13,-1),(20,-1),(26,-1),(66,2)]⟩),
  ([(52,true),(13,true)], ⟨0, 0, [(13,-1),(52,1)]⟩),
  ([(67,true),(47,true),(2,true),(13,true),(8,true)], ⟨0, 0, [(2,-1),(47,1),(67,1)]⟩),
  ([(69,true),(30,true),(8,true)], ⟨0, 0, [(30,1),(69,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  ([(61,true),(68,true),(47,true),(13,true)], ⟨0, 0, [(13,-1),(47,1),(61,-1),(68,1)]⟩),
  ([(79,true),(144,true),(142,true),(18,true),(13,true)], ⟨0, 0, [(18,-1),(79,1)]⟩),
  ([(65,true),(34,true)], ⟨0, 0, [(34,-1),(65,1)]⟩),
  ([(58,true),(35,true),(18,true)], ⟨0, 0, [(18,1),(35,-1),(58,-1)]⟩),
  ([(61,true),(78,true),(18,true),(13,true)], ⟨0, 0, [(13,1),(18,-1),(61,1),(78,-1)]⟩),
  ([(57,true),(78,true),(13,true)], ⟨0, 0, [(57,1),(78,-1)]⟩),
  ([(46,true),(18,true)], ⟨0, 0, [(18,-1),(46,1)]⟩),
  ([(78,true),(142,true),(44,true),(18,true)], ⟨0, 0, [(18,-1),(44,-1),(78,-1),(142,1)]⟩),
  ([(68,true),(78,true),(35,true),(25,true),(13,true),(8,true)], ⟨0, 0, [(68,1),(78,-1)]⟩),
  ([(78,true),(120,true),(142,true),(35,true),(25,true),(18,true),(13,true),(8,true)], ⟨0, 0, [(18,-2),(35,1),(78,-1),(120,-1),(142,1)]⟩),
  ([(35,true),(20,true),(13,true),(127,false)], ⟨127, 1, [(13,1),(20,1),(35,-1)]⟩),
  ([(61,true),(74,false),(50,true),(17,true),(13,true)], ⟨74, 1, [(13,-1),(17,1),(50,1),(61,-1)]⟩),
  ([(110,true),(55,true),(59,false),(8,true)], ⟨59, 1, [(8,1),(55,-1),(110,-1)]⟩),
  ([(68,true),(58,true),(50,true),(34,true),(13,true)], ⟨0, 0, [(13,-1),(50,1),(58,-1),(68,1)]⟩),
  ([(60,true),(75,true),(50,true),(13,true)], ⟨0, 0, [(13,-1),(50,1),(60,-1),(75,1)]⟩),
  ([(81,true),(142,true),(50,true)], ⟨0, 0, [(50,1),(81,1),(142,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  ([(76,true),(79,true)], ⟨0, 0, [(76,1),(79,1)]⟩),
  ([(34,true),(30,true),(20,true)], ⟨0, 0, [(20,-1),(30,1),(34,1)]⟩),
  ([(127,true),(160,true),(159,true),(70,false),(34,true),(8,true)], ⟨70, 1, [(8,1),(34,-1),(127,-1),(159,-1),(160,1)]⟩),
  ([(127,true),(159,true),(34,true),(176,false)], ⟨176, 1, [(34,1),(127,1),(159,1)]⟩),
  ([(105,true),(159,true),(42,true),(34,true),(8,true),(160,false)], ⟨160, 1, [(8,-1),(34,1),(42,-1),(105,-1),(159,2)]⟩),
  ([(103,true),(159,true),(42,true),(34,true),(8,true)], ⟨0, 0, [(8,-2),(34,1),(42,-1),(103,-1),(159,1)]⟩),
  ([(127,true),(104,true),(159,true),(42,true),(34,true),(8,true)], ⟨0, 0, [(8,-1),(34,1),(42,-1),(104,-1),(127,-1),(159,1)]⟩),
  ([(37,true),(26,true),(20,true),(13,true),(8,true)], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  ([(45,true),(8,true),(25,false)], ⟨25, 1, [(8,1),(45,-1)]⟩),
  ([(60,true),(2,false),(45,true),(8,true)], ⟨2, 1, [(8,1),(45,-1),(60,1)]⟩),
  ([(60,false),(45,true),(2,true),(8,true)], ⟨60, 1, [(2,1),(8,-1),(45,1)]⟩),
  ([(79,true),(20,true)], ⟨0, 0, [(20,-1),(79,1)]⟩),
  ([(74,true),(20,true)], ⟨0, 0, [(20,-1),(74,1)]⟩),
  ([(46,true),(20,true)], ⟨0, 0, [(20,-1),(46,1)]⟩),
  ([(48,true),(45,true),(20,true),(14,true)], ⟨0, 0, [(14,-1),(20,1),(45,-1),(48,1)]⟩),
  ([(81,true),(55,true),(161,true),(14,true)], ⟨0, 0, [(14,-1),(55,1),(81,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  ([(75,true),(48,true)], ⟨0, 0, [(48,1),(75,-1)]⟩),
  ([(48,true),(44,true),(20,true),(17,true)], ⟨0, 0, [(17,-1),(20,1),(44,-1),(48,1)]⟩),
  ([(72,true),(73,true),(45,true),(17,true)], ⟨0, 0, [(17,-1),(45,1),(72,1),(73,1)]⟩),
  ([(61,true),(81,true),(20,true),(14,true)], ⟨0, 0, [(14,-1),(20,1),(61,-1),(81,1)]⟩),
  ([(2,true),(20,true),(97,false)], ⟨97, 1, [(2,1),(20,-1)]⟩),
  ([(35,true),(31,true),(20,true)], ⟨0, 0, [(20,-1),(31,1),(35,1)]⟩),
  ([(48,true),(2,true),(20,true),(159,false)], ⟨159, 1, [(2,1),(20,1),(48,1)]⟩),
  ([(104,true),(2,true),(20,true)], ⟨0, 0, [(2,1),(20,-1),(104,-1)]⟩),
  ([(2,true),(38,true),(24,true)], ⟨0, 0, [(2,-1),(24,1),(38,1)]⟩),
  ([(68,true),(2,true),(20,true)], ⟨0, 0, [(2,-1),(20,1),(68,1)]⟩),
  ([(38,true),(26,true),(20,true)], ⟨0, 0, [(20,1),(26,-1),(38,-1)]⟩),
  ([(81,true),(71,false),(20,true),(17,true)], ⟨71, 1, [(17,-1),(20,1),(81,1)]⟩),
  ([(48,true),(42,true),(17,true)], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  ([(142,true),(70,false),(17,true)], ⟨70, 1, [(17,-1),(142,1)]⟩),
  ([(5,true),(33,true)], ⟨0, 0, [(5,-1),(33,1)]⟩),
  ([(3,true),(44,true),(33,true)], ⟨0, 0, [(3,-1),(33,1),(44,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  ([(42,true),(20,true),(8,true),(24,false)], ⟨24, 1, [(8,1),(20,-1),(42,1)]⟩),
  ([(44,true),(36,true),(20,true)], ⟨0, 0, [(36,1),(44,-1)]⟩),
  ([(4,true),(24,true)], ⟨0, 0, [(4,-1),(24,1)]⟩),
  ([(103,true),(49,true),(2,true),(20,true)], ⟨0, 0, [(2,1),(20,-1),(103,-1)]⟩),
  ([(49,true),(31,true),(9,true)], ⟨0, 0, [(31,1),(49,-1)]⟩),
  ([(2,true),(36,true),(26,true)], ⟨0, 0, [(2,-1),(26,1),(36,1)]⟩),
  ([(3,true),(29,true),(142,false)], ⟨142, 1, [(3,1),(29,1)]⟩),
  ([(53,true),(38,true)], ⟨0, 0, [(38,1),(53,1)]⟩),
  ([(36,true),(26,true),(9,true)], ⟨0, 0, [(9,-1),(26,1),(36,1)]⟩),
  ([(49,true),(30,true),(17,true),(8,true)], ⟨0, 0, [(8,1),(17,-1),(30,1),(49,-1)]⟩),
  ([(49,true),(31,true),(8,true)], ⟨0, 0, [(31,1),(49,-1)]⟩),
  ([(31,true),(17,true),(8,true),(140,false)], ⟨140, 1, [(8,1),(17,1),(31,1)]⟩),
  ([(43,true),(8,true),(26,false)], ⟨26, 1, [(8,1),(43,-1)]⟩),
  ([(43,true),(39,true),(20,true),(17,true),(13,true),(180,false)], ⟨180, 1, [(13,1),(17,1),(20,1),(39,1),(43,1)]⟩),
  ([(127,true),(38,true),(13,false)], ⟨13, 1, [(38,-1),(127,1)]⟩),
  ([(102,true),(159,true),(20,true)], ⟨0, 0, [(20,-1),(102,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  ([(77,true),(17,true),(8,true),(183,false)], ⟨183, 1, [(8,1),(17,1),(77,1)]⟩),
  ([(44,false),(24,true),(8,true)], ⟨44, 1, [(8,1),(24,-1)]⟩),
  ([(42,true),(26,true)], ⟨0, 0, [(26,-1),(42,1)]⟩),
  ([(55,true),(26,true)], ⟨0, 0, [(26,-1),(55,1)]⟩),
  ([(45,true),(35,true),(8,true),(105,false)], ⟨105, 1, [(8,1),(35,-1),(45,-1)]⟩),
  ([(78,true),(2,true),(17,true),(8,true),(13,false)], ⟨13, 1, [(2,-1),(8,1),(17,1),(78,1)]⟩),
  ([(72,true),(2,true),(17,true)], ⟨0, 0, [(2,-1),(17,1),(72,1)]⟩),
  ([(5,true),(17,true)], ⟨0, 0, [(5,-1),(17,1)]⟩),
  ([(3,true),(32,true)], ⟨0, 0, [(3,-1),(32,1)]⟩),
  ([(3,true),(36,true),(26,true)], ⟨0, 0, [(3,-1),(26,1),(36,1)]⟩),
  ([(44,true),(26,true),(20,true)], ⟨0, 0, [(20,1),(26,-1),(44,-1)]⟩),
  ([(3,true),(39,true),(30,true),(17,true),(13,true),(180,true)], ⟨0, 0, [(3,-1),(13,-1),(17,-1),(30,-1),(39,-1),(180,1)]⟩),
  ([(3,true),(38,true),(24,true)], ⟨0, 0, [(3,-1),(24,1),(38,1)]⟩),
  ([(53,true),(24,true)], ⟨0, 0, [(24,-1),(53,1)]⟩),
  ([(4,true),(36,true),(26,true)], ⟨0, 0, [(4,-1),(26,1),(36,1)]⟩),
  ([(33,true),(9,true)], ⟨0, 0, [(9,-1),(33,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  ([(45,true),(38,true),(17,true),(9,true)], ⟨0, 0, [(9,-1),(17,1),(38,-1),(45,1)]⟩),
  ([(65,true),(17,true)], ⟨0, 0, [(17,-1),(65,1)]⟩),
  ([(66,true),(2,true),(20,true),(9,true)], ⟨0, 0, [(2,1),(9,-1),(20,-1),(66,1)]⟩),
  ([(105,true),(78,false),(2,true),(20,true)], ⟨78, 1, [(2,1),(20,-1),(105,-1)]⟩),
  ([(40,true),(39,true)], ⟨0, 0, [(39,1),(40,1)]⟩),
  ([(20,true),(6,true)], ⟨0, 0, [(6,-1),(20,1)]⟩),
  ([(77,true),(39,true)], ⟨0, 0, [(39,1),(77,-1)]⟩),
  ([(49,true),(39,true)], ⟨0, 0, [(39,1),(49,-1)]⟩),
  ([(37,true),(26,true),(20,true)], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  ([(48,true),(29,true),(20,true),(9,true)], ⟨0, 0, [(9,-1),(20,1),(29,-1),(48,1)]⟩),
  ([(60,true),(3,true),(25,true)], ⟨0, 0, [(3,-1),(25,1),(60,1)]⟩),
  ([(70,true),(142,true),(14,true)], ⟨0, 0, [(14,-1),(70,-1),(142,1)]⟩),
  ([(64,true),(9,true)], ⟨0, 0, [(9,-1),(64,1)]⟩),
  ([(67,true),(78,true),(2,true),(38,true),(29,true),(20,true),(14,true),(9,true)], ⟨0, 0, [(14,-1),(20,1),(38,-1),(67,1),(78,-1)]⟩),
  ([(67,true),(2,true),(30,true),(20,true)], ⟨0, 0, [(2,1),(20,-1),(30,1),(67,-1)]⟩),
  ([(70,true),(2,true),(29,true),(14,true)], ⟨0, 0, [(2,1),(14,-1),(29,1),(70,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  ([(49,true),(34,true),(9,true)], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩),
  ([(70,false),(3,true),(25,true)], ⟨70, 1, [(3,1),(25,-1)]⟩),
  ([(49,true),(29,true),(14,true),(9,true)], ⟨0, 0, [(9,1),(14,-1),(29,1),(49,-1)]⟩),
  ([(69,true),(35,true),(20,true)], ⟨0, 0, [(20,1),(35,-1),(69,-1)]⟩),
  ([(69,true),(38,true)], ⟨0, 0, [(38,1),(69,-1)]⟩),
  ([(70,true),(56,true)], ⟨0, 0, [(56,1),(70,-1)]⟩),
  ([(72,true),(141,true),(3,true),(34,true)], ⟨0, 0, [(3,-3),(34,2),(72,2),(141,1)]⟩),
  ([(34,true),(10,true)], ⟨0, 0, [(10,-1),(34,1)]⟩),
  ([(5,true),(10,true)], ⟨0, 0, [(5,-1),(10,1)]⟩),
  ([(48,true),(30,true),(20,true),(8,true)], ⟨0, 0, [(8,1),(20,-1),(30,1),(48,-1)]⟩),
  ([(70,true),(159,true),(14,true),(9,true)], ⟨0, 0, [(9,-1),(14,-1),(70,-1),(159,1)]⟩),
  ([(127,true),(160,true),(158,true),(25,true),(17,false)], ⟨17, 2, [(25,2),(127,2),(158,-1),(160,1)]⟩),
  ([(142,true),(75,false),(20,true)], ⟨75, 1, [(20,-1),(142,1)]⟩),
  ([(49,true),(41,true),(16,false)], ⟨16, 1, [(41,1),(49,1)]⟩),
  ([(44,true),(20,true),(42,false)], ⟨42, 1, [(20,1),(44,-1)]⟩),
  ([(81,true),(49,true),(20,true),(142,false)], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  ([(44,false),(42,true),(20,true)], ⟨44, 1, [(20,1),(42,-1)]⟩),
  ([(40,true),(35,true),(20,true)], ⟨0, 0, [(35,-1),(40,1)]⟩),
  ([(80,true),(118,true),(49,true),(2,true),(37,true),(20,true),(8,true)], ⟨0, 0, [(8,1),(20,-1),(118,-1)]⟩),
  ([(80,true),(120,true),(49,true),(2,true),(37,true),(20,true),(8,true)], ⟨0, 0, [(37,1),(80,-1),(120,1)]⟩),
  ([(75,true),(2,true),(25,true),(20,true),(13,true)], ⟨0, 0, [(2,1),(13,1),(20,-1),(25,-1),(75,-1)]⟩),
  ([(101,true),(161,true),(2,true),(24,true),(182,true)], ⟨0, 0, [(2,3),(24,3),(101,-3),(161,1),(182,-1)]⟩),
  ([(118,true),(161,true),(44,true),(20,true),(182,true)], ⟨0, 0, [(20,-5),(44,3),(118,-5),(161,-2),(182,1)]⟩),
  ([(119,true),(161,true),(44,true),(2,true),(37,true),(24,true),(20,true),(182,true)], ⟨0, 0, [(2,-3),(20,-3),(24,3),(37,3),(44,6),(119,-3),(161,-4),(182,1)]⟩),
  ([(120,true),(161,true),(44,true),(2,true),(20,true),(182,true)], ⟨0, 0, [(2,3),(20,3),(120,3),(161,1),(182,-1)]⟩),
  ([(117,true),(161,true),(44,true),(20,true),(182,true)], ⟨0, 0, [(20,-15),(44,6),(117,-15),(161,1),(182,2)]⟩),
  ([(116,true),(161,true),(44,true),(20,true),(182,true)], ⟨0, 0, [(20,-1),(116,1)]⟩),
  ([(43,true),(30,true),(20,true),(9,true)], ⟨0, 0, [(9,-1),(20,1),(30,-1),(43,1)]⟩),
  ([(43,true),(29,true),(20,true),(9,true)], ⟨0, 0, [(9,-1),(20,1),(29,-1),(43,1)]⟩),
  ([(73,true),(45,true),(2,true),(29,true),(14,true),(9,true)], ⟨0, 0, [(2,1),(9,-1),(14,-1),(29,1),(73,1)]⟩),
  ([(128,true),(2,true),(13,true),(30,false)], ⟨30, 1, [(2,-1),(13,-1),(128,1)]⟩),
  ([(119,true),(20,true),(8,true)], ⟨0, 0, [(8,1),(20,-1),(119,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  ([(127,true),(25,true),(8,true),(17,false)], ⟨17, 1, [(8,-1),(25,1),(127,1)]⟩),
  ([(70,true),(120,true),(49,true),(2,true),(24,true),(20,true),(14,true),(8,true)], ⟨0, 0, [(14,-1),(20,1),(120,1)]⟩),
  ([(70,true),(118,true),(49,true),(2,true),(24,true),(20,true),(14,true),(8,true)], ⟨0, 0, [(2,1),(20,-1),(118,-1)]⟩),
  ([(127,true),(176,true),(20,true),(123,true)], ⟨0, 0, [(20,-3),(123,-3),(127,-1),(176,1)]⟩),
  ([(65,true),(41,true)], ⟨0, 0, [(41,-1),(65,1)]⟩),
  ([(127,true),(41,true),(20,true),(8,true),(123,true)], ⟨0, 0, [(8,-1),(20,-1),(41,1),(123,-1),(127,1)]⟩),
  ([(125,true),(127,true),(159,true),(41,true),(20,true),(8,true)], ⟨0, 0, [(8,-1),(20,-1),(41,1),(125,-1),(127,1)]⟩),
  ([(124,true),(127,true),(41,true),(20,true),(8,true)], ⟨0, 0, [(8,-1),(20,-1),(41,1),(124,-1),(127,1)]⟩),
  ([(121,true),(127,true),(41,true),(20,true),(8,true)], ⟨0, 0, [(8,-3),(20,-1),(41,1),(121,1),(127,2)]⟩),
  ([(122,true),(2,true),(20,true)], ⟨0, 0, [(2,1),(20,-1),(122,-1)]⟩),
  ([(127,true),(31,true),(9,true)], ⟨0, 0, [(9,1),(31,1),(127,-1)]⟩),
  ([(36,true),(25,true),(9,true)], ⟨0, 0, [(9,-1),(25,1),(36,1)]⟩),
  ([(56,true),(49,true),(2,true),(13,true)], ⟨0, 0, [(2,-1),(13,1),(49,-1),(56,1)]⟩),
  ([(107,true),(44,true),(2,true),(20,true),(13,true)], ⟨0, 0, [(20,-1),(107,1)]⟩),
  ([(108,true),(44,true),(2,true),(20,true),(13,true)], ⟨0, 0, [(2,1),(20,-1),(108,-1)]⟩),
  ([(106,true),(44,true),(2,true),(34,true),(23,true),(13,true)], ⟨0, 0, [(2,-2),(13,-1),(23,3),(34,-1),(106,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  ([(70,true),(111,true),(44,true),(2,true),(34,true),(23,true),(20,true),(13,true)], ⟨0, 0, [(20,1),(34,-1),(44,-1),(111,1)]⟩),
  ([(70,true),(112,true),(44,true),(2,true),(34,true),(23,true),(13,true)], ⟨0, 0, [(2,-1),(23,2),(34,-1),(112,-1)]⟩),
  ([(70,true),(113,true),(44,true),(2,true),(34,true),(23,true),(13,true)], ⟨0, 0, [(2,-1),(23,2),(34,-1),(113,-1)]⟩),
  ([(70,true),(109,true),(44,true),(2,true),(34,true),(23,true),(20,true),(13,true)], ⟨0, 0, [(20,-1),(23,1),(109,-1)]⟩),
  ([(70,true),(110,true),(44,true),(2,true),(34,true),(23,true),(20,true),(13,true)], ⟨0, 0, [(20,-1),(23,1),(110,-1)]⟩),
  ([(70,true),(115,true),(44,true),(2,true),(34,true),(23,true),(13,true)], ⟨0, 0, [(2,-1),(13,1),(23,1),(34,-1),(115,-1)]⟩),
  ([(67,true),(118,true),(25,true)], ⟨0, 0, [(25,1),(67,1),(118,-1)]⟩),
  ([(60,false),(2,true),(25,true)], ⟨60, 1, [(2,1),(25,-1)]⟩),
  ([(127,true),(67,true),(45,true),(2,true),(25,true),(20,true),(13,true),(158,false)], ⟨158, 1, [(2,1),(13,1),(20,1),(25,1),(45,1),(67,1),(127,1)]⟩),
  ([(127,true),(91,false),(45,true),(2,true)], ⟨91, 1, [(2,1),(45,1),(127,-1)]⟩),
  ([(127,true),(67,true),(45,true),(2,true),(25,true),(20,true),(13,true),(160,false)], ⟨160, 1, [(2,1),(13,1),(20,1),(25,-1),(45,-1),(67,1),(127,1)]⟩),
  ([(101,true),(67,false),(45,true),(2,true),(20,true)], ⟨67, 1, [(2,1),(20,-1),(45,1),(101,-1)]⟩),
  ([(127,true),(118,true),(45,true),(2,true),(25,true),(20,true),(13,true)], ⟨0, 0, [(2,1),(20,-1),(118,-1)]⟩),
  ([(71,false),(3,true),(9,true)], ⟨71, 1, [(3,1),(9,-1)]⟩),
  ([(4,true),(45,true),(25,true)], ⟨0, 0, [(4,-1),(25,1),(45,1)]⟩),
  ([(163,true),(48,true),(20,true)], ⟨0, 0, [(20,1),(48,1),(163,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  ([(62,true),(96,true),(161,true),(24,true),(20,true)], ⟨0, 0, [(20,-1),(24,1),(62,1),(96,-1)]⟩),
  ([(62,true),(100,true),(161,true),(37,true),(24,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(62,1),(100,-1)]⟩),
  ([(62,true),(94,true),(161,true),(37,true),(24,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(62,1),(94,1),(161,-1)]⟩),
  ([(62,true),(95,true),(161,true),(24,true),(20,true)], ⟨0, 0, [(20,-1),(24,1),(62,1),(95,1),(161,-1)]⟩),
  ([(62,true),(99,true),(161,true),(37,true),(24,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(99,-1)]⟩),
  ([(62,true),(97,true),(161,true),(24,true),(20,true)], ⟨0, 0, [(20,-1),(24,1),(62,1),(97,-1)]⟩),
  ([(60,true),(94,true),(161,true),(24,true)], ⟨0, 0, [(60,1),(94,1)]⟩),
  ([(60,true),(100,true),(24,true)], ⟨0, 0, [(24,1),(60,1),(100,-1)]⟩),
  ([(60,true),(95,true),(161,true),(37,true),(20,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(20,-1),(37,1),(95,1),(161,-1)]⟩),
  ([(60,true),(99,true),(161,true),(24,true)], ⟨0, 0, [(60,1),(99,-1)]⟩),
  ([(60,true),(96,true),(161,true),(37,true),(20,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,1),(20,-1),(37,1),(60,1),(96,-1),(161,-1)]⟩),
  ([(60,true),(97,true),(161,true),(37,true),(20,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,1),(20,-1),(37,1),(60,1),(97,-1),(161,-1)]⟩),
  ([(60,true),(80,true),(20,true),(14,true)], ⟨0, 0, [(14,1),(20,-1),(60,1),(80,-1)]⟩),
  ([(41,true),(35,true)], ⟨0, 0, [(35,-1),(41,1)]⟩),
  ([(41,true),(38,true),(20,true)], ⟨0, 0, [(20,-1),(38,1),(41,1)]⟩),
  ([(40,true),(9,true)], ⟨0, 0, [(9,-1),(40,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  ([(41,true),(2,true),(36,true),(8,true)], ⟨0, 0, [(2,-1),(36,1),(41,1)]⟩),
  ([(70,true),(126,true),(176,true),(20,true),(8,true)], ⟨0, 0, [(8,-2),(20,-2),(70,-1),(126,-2),(176,1)]⟩),
  ([(70,true),(124,true),(176,true),(20,true),(8,true)], ⟨0, 0, [(8,1),(20,-1),(124,-1)]⟩),
  ([(70,true),(176,true),(8,true),(158,false)], ⟨158, 1, [(8,1),(70,1),(176,1)]⟩),
  ([(56,true),(81,true),(34,true)], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  ([(62,true),(127,true),(81,true),(34,true),(20,true)], ⟨0, 0, [(20,-2),(34,1),(62,2),(81,-2),(127,1)]⟩),
  ([(24,true),(10,true)], ⟨0, 0, [(10,-1),(24,1)]⟩),
  ([(80,true),(20,true),(9,true),(166,false)], ⟨166, 1, [(9,1),(20,1),(80,1)]⟩),
  ([(4,true),(48,true),(29,true),(20,true)], ⟨0, 0, [(4,-1),(20,1),(29,-1),(48,1)]⟩),
  ([(35,true),(11,true)], ⟨0, 0, [(11,-1),(35,1)]⟩),
  ([(120,true),(71,false),(45,true),(2,true),(35,true),(13,true),(8,true)], ⟨71, 1, [(2,1),(8,-1),(13,-1),(35,1),(45,1),(120,1)]⟩),
  ([(74,true),(35,true),(13,true)], ⟨0, 0, [(35,-1),(74,1)]⟩),
  ([(78,true),(117,true),(35,true),(13,true),(8,true)], ⟨0, 0, [(13,1),(35,-1),(117,-1)]⟩),
  ([(116,true),(78,true),(35,true),(13,true),(8,true)], ⟨0, 0, [(35,-1),(116,1)]⟩),
  ([(78,true),(2,true),(13,true),(8,true),(17,false)], ⟨17, 1, [(2,1),(8,-1),(13,1),(78,-1)]⟩),
  ([(100,true),(2,true),(18,true)], ⟨0, 0, [(2,1),(18,-1),(100,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  ([(98,true),(45,true),(35,true),(8,true)], ⟨0, 0, [(8,-1),(35,1),(45,1),(98,1)]⟩),
  ([(101,true),(118,true),(45,true),(2,true),(35,true),(18,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(18,-1),(118,-1)]⟩),
  ([(117,true),(101,true),(2,true),(35,true),(13,true),(8,true)], ⟨0, 0, [(8,1),(35,-1),(117,-1)]⟩),
  ([(101,true),(119,true),(45,true),(35,true),(18,true),(13,true),(8,true)], ⟨0, 0, [(13,1),(18,-1),(119,-1)]⟩),
  ([(45,true),(36,true)], ⟨0, 0, [(36,1),(45,-1)]⟩),
  ([(50,true),(43,true)], ⟨0, 0, [(43,1),(50,1)]⟩),
  ([(50,true),(42,true)], ⟨0, 0, [(42,-1),(50,1)]⟩),
  ([(46,true),(43,true)], ⟨0, 0, [(43,1),(46,1)]⟩),
  ([(46,true),(42,true)], ⟨0, 0, [(42,-1),(46,1)]⟩),
  ([(74,true),(81,true),(34,true),(13,true)], ⟨0, 0, [(34,-1),(74,1),(81,1)]⟩),
  ([(34,true),(11,true)], ⟨0, 0, [(11,-1),(34,1)]⟩),
  ([(13,true),(11,true)], ⟨0, 0, [(11,-1),(13,1)]⟩),
  ([(97,true),(42,true),(2,true),(30,true),(8,true)], ⟨0, 0, [(2,-1),(30,1),(42,1),(97,1)]⟩),
  ([(98,true),(42,true),(2,true),(30,true),(8,true)], ⟨0, 0, [(2,-1),(30,1),(42,1),(98,2)]⟩),
  ([(70,true),(96,true),(42,true),(2,true),(34,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(42,-1),(96,-1)]⟩),
  ([(70,true),(95,true),(42,true),(2,true),(34,true),(13,true),(8,true)], ⟨0, 0, [(42,-1),(95,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  ([(70,true),(100,true),(2,true),(34,true),(30,true),(8,true)], ⟨0, 0, [(30,1),(70,-1),(100,1)]⟩),
  ([(72,true),(2,true),(34,true),(30,true),(13,true),(8,true)], ⟨0, 0, [(2,-1),(30,1),(34,1),(72,1)]⟩),
  ([(54,false),(41,true),(2,true),(8,true)], ⟨54, 1, [(2,-1),(8,1),(41,1)]⟩),
  ([(75,true),(47,true),(2,true)], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  ([(73,true),(35,true),(13,true)], ⟨0, 0, [(35,-1),(73,1)]⟩),
  ([(77,true),(35,true),(13,true)], ⟨0, 0, [(13,1),(35,-1),(77,-1)]⟩),
  ([(50,true),(26,true),(13,true)], ⟨0, 0, [(26,-1),(50,1)]⟩),
  ([(74,true),(50,true),(2,true),(37,true),(25,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(25,-1),(37,-1),(50,-1),(74,1)]⟩),
  ([(70,true),(81,true),(50,true),(49,true),(44,true)], ⟨0, 0, [(44,1),(49,1),(50,1),(70,-1),(81,1)]⟩),
  ([(75,true),(66,true),(13,true)], ⟨0, 0, [(13,-1),(66,1),(75,1)]⟩),
  ([(56,true),(66,true)], ⟨0, 0, [(56,1),(66,1)]⟩),
  ([(60,true),(94,true),(13,true)], ⟨0, 0, [(13,-1),(60,1),(94,1)]⟩),
  ([(66,true),(81,true),(34,true)], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  ([(74,true),(66,true)], ⟨0, 0, [(66,-1),(74,1)]⟩),
  ([(121,true),(127,true),(97,true),(34,true)], ⟨0, 0, [(97,1),(121,1)]⟩),
  ([(80,true),(42,true),(2,true),(34,true),(8,true)], ⟨0, 0, [(2,1),(8,-1),(34,1),(42,-1),(80,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  ([(80,true),(66,false),(17,true)], ⟨66, 1, [(17,1),(80,-1)]⟩),
  ([(121,true),(85,true),(17,true),(13,true)], ⟨0, 0, [(13,-1),(85,1),(121,1)]⟩),
  ([(102,true),(2,true),(18,true)], ⟨0, 0, [(2,1),(18,-2),(102,1)]⟩),
  ([(67,true),(2,true),(23,true),(18,true),(13,true)], ⟨0, 0, [(2,-1),(13,-1),(18,1),(23,1),(67,1)]⟩),
  ([(70,true),(105,true),(44,true),(2,true),(34,true),(23,true),(18,true),(13,true)], ⟨0, 0, [(2,1),(18,-1),(70,-1),(105,-1)]⟩),
  ([(103,true),(44,true),(2,true),(34,true),(18,true),(13,true)], ⟨0, 0, [(2,1),(18,-1),(103,-1)]⟩),
  ([(72,true),(98,true),(44,true),(2,true),(34,true),(23,true),(18,true),(13,true)], ⟨0, 0, [(2,-1),(18,1),(72,1),(98,1)]⟩),
  ([(72,true),(101,true),(44,true),(2,true),(34,true),(23,true),(13,true)], ⟨0, 0, [(23,1),(34,-1),(101,-1)]⟩),
  ([(72,true),(95,true),(2,true),(34,true),(23,true),(18,true),(13,true)], ⟨0, 0, [(13,-1),(18,-1),(23,1),(72,1),(95,1)]⟩),
  ([(116,true),(2,true),(18,true),(13,true)], ⟨0, 0, [(18,-1),(116,1)]⟩),
  ([(104,true),(44,true),(2,true),(34,true),(18,true),(13,true)], ⟨0, 0, [(2,1),(18,-1),(104,-1)]⟩),
  ([(81,true),(142,true),(3,true),(44,true),(35,true),(17,true),(13,true),(123,true)], ⟨0, 0, [(3,-1),(44,-1),(81,1),(123,-1),(142,1)]⟩),
  ([(122,true),(3,true),(35,true),(17,true),(13,true)], ⟨0, 0, [(3,-1),(13,2),(35,-1),(122,-1)]⟩),
  ([(79,true),(142,true),(44,true),(35,true),(17,true),(13,true)], ⟨0, 0, [(35,-1),(79,1)]⟩),
  ([(73,true),(2,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(17,-1),(73,1)]⟩),
  ([(105,true),(47,true),(39,true),(30,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(8,-1),(13,1),(17,-1),(47,1),(105,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  ([(103,true),(47,true),(2,true),(39,true),(30,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(47,-1),(103,-1)]⟩),
  ([(104,true),(47,true),(2,true),(39,true),(13,true)], ⟨0, 0, [(2,-1),(39,1),(47,1),(104,1)]⟩),
  ([(102,true),(47,true),(2,true),(39,true),(30,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(30,1),(39,-1),(47,-1),(102,1)]⟩),
  ([(67,true),(81,true),(2,true),(35,true),(30,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(13,1),(17,-1),(30,1),(67,-1),(81,1)]⟩),
  ([(81,true),(140,true),(2,true),(35,true),(17,true),(8,true)], ⟨0, 0, [(2,-1),(8,-1),(17,-1),(35,1),(81,1),(140,1)]⟩),
  ([(2,true),(30,true),(13,true),(128,false)], ⟨128, 1, [(2,1),(13,1),(30,1)]⟩),
  ([(2,true),(30,true),(17,true),(13,true),(8,true),(176,false)], ⟨176, 1, [(2,1),(8,1),(13,1),(17,1),(30,1)]⟩),
  ([(81,true),(50,true),(2,true),(30,true),(13,true),(180,true)], ⟨0, 0, [(2,-2),(50,2),(81,2),(180,1)]⟩),
  ([(68,true),(2,true),(17,true)], ⟨0, 0, [(2,-1),(17,1),(68,1)]⟩),
  ([(124,true),(48,true),(25,true)], ⟨0, 0, [(25,1),(48,1),(124,-1)]⟩),
  ([(125,true),(48,true),(34,true)], ⟨0, 0, [(34,1),(48,1),(125,-1)]⟩),
  ([(59,true),(38,true)], ⟨0, 0, [(38,1),(59,-1)]⟩),
  ([(67,true),(42,true),(2,true)], ⟨0, 0, [(2,-1),(42,1),(67,1)]⟩),
  ([(44,true),(31,true)], ⟨0, 0, [(31,1),(44,-1)]⟩),
  ([(70,true),(41,true),(2,true)], ⟨0, 0, [(2,-1),(41,1),(70,1)]⟩),
  ([(3,true),(44,true),(24,true)], ⟨0, 0, [(3,-1),(24,1),(44,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  ([(74,true),(48,true)], ⟨0, 0, [(48,1),(74,1)]⟩),
  ([(48,true),(36,true)], ⟨0, 0, [(36,1),(48,-1)]⟩),
  ([(99,true),(2,true),(17,true)], ⟨0, 0, [(2,1),(17,-1),(99,-1)]⟩),
  ([(75,true),(66,true),(37,true),(24,true)], ⟨0, 0, [(24,-1),(37,-1),(66,1),(75,1)]⟩),
  ([(32,true),(25,true)], ⟨0, 0, [(25,-1),(32,1)]⟩),
  ([(5,true),(40,true)], ⟨0, 0, [(5,-1),(40,1)]⟩),
  ([(40,true),(25,true)], ⟨0, 0, [(25,-1),(40,1)]⟩),
  ([(40,true),(31,true)], ⟨0, 0, [(31,1),(40,1)]⟩),
  ([(46,true),(34,true)], ⟨0, 0, [(34,-1),(46,1)]⟩),
  ([(126,true),(48,true),(41,true)], ⟨0, 0, [(41,1),(48,1),(126,-1)]⟩),
  ([(40,true),(10,true)], ⟨0, 0, [(10,-1),(40,1)]⟩),
  ([(33,true),(10,true)], ⟨0, 0, [(10,-1),(33,1)]⟩),
  ([(74,true),(42,true)], ⟨0, 0, [(42,-1),(74,1)]⟩),
  ([(66,true),(48,true),(17,true)], ⟨0, 0, [(17,-1),(48,1),(66,1)]⟩),
  ([(75,true),(79,true),(127,true),(49,true)], ⟨0, 0, [(75,1),(79,1)]⟩),
  ([(99,true),(49,true),(2,true)], ⟨0, 0, [(49,1),(99,-1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  ([(4,true),(33,true)], ⟨0, 0, [(4,-1),(33,1)]⟩),
  ([(61,true),(45,true),(2,true),(34,true)], ⟨0, 0, [(2,-1),(34,1),(45,1),(61,1)]⟩),
  ([(77,true),(45,true)], ⟨0, 0, [(45,1),(77,-1)]⟩),
  ([(65,true),(45,true)], ⟨0, 0, [(45,1),(65,1)]⟩),
  ([(80,true),(102,true)], ⟨0, 0, [(80,1),(102,1)]⟩),
  ([(80,true),(103,true)], ⟨0, 0, [(80,1),(103,-1)]⟩),
  ([(69,true),(2,true),(9,true)], ⟨0, 0, [(2,1),(9,-1),(69,-1)]⟩),
  ([(44,true),(8,true),(24,false)], ⟨24, 1, [(8,1),(44,-1)]⟩),
  ([(63,true),(78,true),(44,true),(37,true)], ⟨0, 0, [(63,1),(78,-1)]⟩),
  ([(66,true),(47,true),(2,true),(9,true)], ⟨0, 0, [(2,1),(9,-1),(47,-1),(66,1)]⟩),
  ([(68,true),(47,true),(2,true),(29,true),(9,true)], ⟨0, 0, [(2,-1),(29,1),(47,1),(68,1)]⟩),
  ([(67,true),(47,true),(2,true)], ⟨0, 0, [(2,-1),(47,1),(67,1)]⟩),
  ([(47,true),(36,true)], ⟨0, 0, [(36,1),(47,1)]⟩),
  ([(63,true),(68,true),(50,true),(37,true)], ⟨0, 0, [(37,1),(50,1),(63,-1),(68,1)]⟩),
  ([(15,true),(6,true)], ⟨0, 0, [(6,-1),(15,1)]⟩),
  ([(15,true),(11,true)], ⟨0, 0, [(11,-1),(15,1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  ([(50,true),(26,true),(10,true)], ⟨0, 0, [(26,-1),(50,1)]⟩),
  ([(50,true),(15,true)], ⟨0, 0, [(15,-1),(50,1)]⟩),
  ([(46,true),(10,true)], ⟨0, 0, [(10,-1),(46,1)]⟩),
  ([(46,true),(15,true)], ⟨0, 0, [(15,-1),(46,1)]⟩),
  ([(47,true),(15,true)], ⟨0, 0, [(15,-1),(47,1)]⟩),
  ([(49,true),(26,true),(9,true)], ⟨0, 0, [(9,1),(26,-1),(49,-1)]⟩),
  ([(78,true),(3,true),(10,true)], ⟨0, 0, [(3,1),(10,-1),(78,-1)]⟩),
  ([(49,true),(29,true),(15,true),(9,true)], ⟨0, 0, [(9,1),(15,-1),(29,1),(49,-1)]⟩),
  ([(74,true),(49,true),(2,true),(15,true),(10,true)], ⟨0, 0, [(15,-1),(74,1)]⟩),
  ([(78,true),(2,true),(10,true)], ⟨0, 0, [(2,1),(10,-1),(78,-1)]⟩),
  ([(75,true),(68,true)], ⟨0, 0, [(68,1),(75,-1)]⟩),
  ([(74,true),(81,true),(25,true),(9,true)], ⟨0, 0, [(25,-1),(74,1),(81,1)]⟩),
  ([(49,true),(2,true),(30,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(30,1),(49,-1)]⟩),
  ([(46,true),(39,true)], ⟨0, 0, [(39,1),(46,1)]⟩),
  ([(75,true),(36,true)], ⟨0, 0, [(36,1),(75,-1)]⟩),
  ([(4,true),(32,true)], ⟨0, 0, [(4,-1),(32,1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  ([(66,true),(50,true),(2,true),(17,true)], ⟨0, 0, [(2,-1),(17,1),(50,1),(66,-1)]⟩),
  ([(79,true),(3,true),(18,true),(14,true)], ⟨0, 0, [(18,-1),(79,1)]⟩),
  ([(79,true),(2,true),(18,true),(14,true),(9,true)], ⟨0, 0, [(18,-1),(79,1)]⟩),
  ([(48,true),(39,true),(18,true),(14,true)], ⟨0, 0, [(14,1),(18,-1),(39,1),(48,-1)]⟩),
  ([(80,true),(38,true),(18,true),(14,true)], ⟨0, 0, [(14,1),(18,-1),(38,1),(80,-1)]⟩),
  ([(142,true),(3,true),(18,true),(26,false)], ⟨26, 1, [(3,1),(18,1),(142,-1)]⟩),
  ([(142,true),(3,true),(29,false)], ⟨29, 1, [(3,-1),(142,1)]⟩),
  ([(59,true),(2,false),(44,true),(8,true)], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  ([(61,false),(44,true),(2,true),(24,true)], ⟨61, 1, [(2,1),(24,-1),(44,-1)]⟩),
  ([(5,true),(32,true)], ⟨0, 0, [(5,-1),(32,1)]⟩),
  ([(71,false),(44,true),(2,true),(37,true),(8,true)], ⟨71, 1, [(2,1),(8,-1),(37,-1),(44,1)]⟩),
  ([(80,true),(36,true)], ⟨0, 0, [(36,1),(80,-1)]⟩),
  ([(41,true),(10,true)], ⟨0, 0, [(10,-1),(41,1)]⟩),
  ([(40,true),(34,true)], ⟨0, 0, [(34,-1),(40,1)]⟩),
  ([(75,true),(80,true),(161,true),(49,true)], ⟨0, 0, [(75,1),(80,-1)]⟩),
  ([(80,true),(57,true),(161,true),(14,true)], ⟨0, 0, [(57,1),(80,-1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  ([(25,true),(14,true),(28,false)], ⟨28, 1, [(14,1),(25,-1)]⟩),
  ([(48,true),(42,true),(14,true)], ⟨0, 0, [(14,-1),(42,1),(48,1)]⟩),
  ([(37,true),(18,true),(35,false)], ⟨35, 1, [(18,1),(37,-1)]⟩),
  ([(35,true),(15,true)], ⟨0, 0, [(15,-1),(35,1)]⟩),
  ([(42,true),(15,true)], ⟨0, 0, [(15,-1),(42,1)]⟩),
  ([(50,true),(35,true)], ⟨0, 0, [(35,-1),(50,1)]⟩),
  ([(50,true),(36,true)], ⟨0, 0, [(36,1),(50,1)]⟩),
  ([(10,true),(6,true)], ⟨0, 0, [(6,-1),(10,1)]⟩),
  ([(48,true),(26,true),(10,true)], ⟨0, 0, [(10,-1),(26,1),(48,1)]⟩),
  ([(80,true),(142,true),(21,false)], ⟨21, 1, [(80,-1),(142,1)]⟩),
  ([(48,true),(35,true),(14,true)], ⟨0, 0, [(14,-1),(35,1),(48,1)]⟩),
  ([(9,true),(6,true)], ⟨0, 0, [(6,-1),(9,1)]⟩),
  ([(79,true),(35,true),(14,true)], ⟨0, 0, [(35,-1),(79,1)]⟩),
  ([(80,true),(35,true),(14,true)], ⟨0, 0, [(14,1),(35,-1),(80,-1)]⟩),
  ([(85,false),(3,true),(35,true)], ⟨85, 1, [(3,1),(35,-1)]⟩),
  ([(73,true),(142,true),(15,true)], ⟨0, 0, [(15,-2),(73,1),(142,1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  ([(41,true),(15,true)], ⟨0, 0, [(15,-1),(41,1)]⟩),
  ([(142,true),(36,true),(15,true)], ⟨0, 0, [(15,1),(36,1),(142,-1)]⟩),
  ([(34,true),(15,true)], ⟨0, 0, [(15,-1),(34,1)]⟩),
  ([(46,true),(35,true)], ⟨0, 0, [(35,-1),(46,1)]⟩),
  ([(11,true),(6,true)], ⟨0, 0, [(6,-1),(11,1)]⟩),
  ([(3,true),(35,true),(18,true),(163,false)], ⟨163, 1, [(3,1),(18,1),(35,-1)]⟩),
  ([(14,true),(6,true)], ⟨0, 0, [(6,-1),(14,1)]⟩),
  ([(70,true),(104,true),(49,true),(44,true),(2,true),(35,true),(24,true),(14,true)], ⟨0, 0, [(2,1),(35,-1),(49,-1),(104,-1)]⟩),
  ([(94,true),(49,true),(2,true)], ⟨0, 0, [(2,-1),(49,1),(94,1)]⟩),
  ([(5,true),(25,true)], ⟨0, 0, [(5,-1),(25,1)]⟩),
  ([(33,true),(15,true)], ⟨0, 0, [(15,-1),(33,1)]⟩),
  ([(26,true),(15,true),(28,false)], ⟨28, 1, [(15,1),(26,-1)]⟩),
  ([(4,true),(48,true),(29,true),(18,true)], ⟨0, 0, [(4,-1),(18,1),(29,-1),(48,1)]⟩),
  ([(73,true),(45,true),(2,true),(38,true),(29,true)], ⟨0, 0, [(2,-1),(45,1),(73,1)]⟩),
  ([(4,true),(48,true),(26,true)], ⟨0, 0, [(4,-1),(26,1),(48,1)]⟩),
  ([(71,false),(48,true),(3,true),(26,true)], ⟨71, 1, [(3,1),(26,-1),(48,-1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  ([(36,true),(29,true),(18,true),(190,true)], ⟨0, 0, [(18,1),(29,-1),(36,2),(190,-1)]⟩),
  ([(2,true),(36,true),(23,true),(18,true)], ⟨0, 0, [(2,-1),(23,1),(36,1)]⟩),
  ([(2,true),(38,true),(23,true)], ⟨0, 0, [(2,-1),(23,1),(38,1)]⟩),
  ([(32,true),(24,true)], ⟨0, 0, [(24,-1),(32,1)]⟩),
  ([(48,true),(25,true),(9,true)], ⟨0, 0, [(9,-1),(25,1),(48,1)]⟩),
  ([(68,true),(48,true),(45,true),(2,true),(38,true),(29,true),(14,true),(9,true)], ⟨0, 0, [(2,-1),(9,1),(38,1),(48,-1),(68,1)]⟩),
  ([(67,true),(48,true),(45,true),(2,true),(38,true),(29,true),(14,true),(9,true)], ⟨0, 0, [(2,1),(9,-1),(48,1),(67,-1)]⟩),
  ([(66,true),(48,true),(45,true),(2,true),(38,true),(29,true),(14,true),(9,true)], ⟨0, 0, [(2,1),(9,-2),(48,1),(66,1)]⟩),
  ([(48,true),(29,true),(15,true),(9,true)], ⟨0, 0, [(9,1),(15,-1),(29,1),(48,-1)]⟩),
  ([(73,true),(48,true),(2,true),(37,true),(25,true),(15,true),(8,true)], ⟨0, 0, [(2,-1),(48,1),(73,1)]⟩),
  ([(68,true),(48,true),(2,true),(38,true),(8,true)], ⟨0, 0, [(2,-1),(8,1),(38,1),(48,-1),(68,1)]⟩),
  ([(97,true),(48,true),(2,true),(38,true),(15,true)], ⟨0, 0, [(2,1),(15,-1),(97,-1)]⟩),
  ([(66,true),(48,true),(2,true),(38,true),(15,true),(8,true)], ⟨0, 0, [(8,-1),(15,-1),(38,1),(48,1),(66,2)]⟩),
  ([(67,true),(98,true),(48,true),(2,true),(38,true),(15,true),(8,true)], ⟨0, 0, [(2,1),(15,-1),(48,1),(67,-1),(98,-1)]⟩),
  ([(67,true),(100,true),(48,true),(2,true),(38,true),(25,true),(15,true),(8,true)], ⟨0, 0, [(2,1),(25,-1),(38,-1),(100,-1)]⟩),
  ([(67,true),(101,true),(48,true),(2,true),(38,true),(25,true),(15,true),(8,true)], ⟨0, 0, [(8,1),(15,-1),(101,-1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  ([(73,true),(67,true),(48,true),(25,true),(8,true)], ⟨0, 0, [(25,-1),(73,1)]⟩),
  ([(73,true),(18,true)], ⟨0, 0, [(18,-1),(73,1)]⟩),
  ([(103,true),(2,true),(25,true),(18,true),(8,true)], ⟨0, 0, [(2,1),(8,1),(18,-1),(25,-1),(103,-1)]⟩),
  ([(67,true),(104,true),(48,true),(2,true),(38,true),(25,true),(18,true),(8,true)], ⟨0, 0, [(8,-1),(25,1),(67,1),(104,-1)]⟩),
  ([(105,true),(67,true),(48,true),(2,true),(38,true),(25,true),(18,true),(8,true)], ⟨0, 0, [(2,1),(18,-1),(48,1),(67,-1),(105,-1)]⟩),
  ([(77,true),(48,true)], ⟨0, 0, [(48,1),(77,-1)]⟩),
  ([(70,true),(48,true),(2,true),(34,true),(24,true),(18,true)], ⟨0, 0, [(2,1),(18,-1),(24,-1),(34,1),(48,1),(70,-1)]⟩),
  ([(70,true),(98,true),(48,true),(2,true),(24,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(2,1),(18,-1),(48,1),(70,-1),(98,-1)]⟩),
  ([(70,true),(99,true),(48,true),(2,true),(24,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(70,1),(99,-1)]⟩),
  ([(70,true),(94,true),(48,true),(2,true),(24,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(2,-1),(70,1),(94,1)]⟩),
  ([(102,true),(2,true),(35,true),(14,true)], ⟨0, 0, [(2,1),(14,-1),(35,-1),(102,1)]⟩),
  ([(103,true),(2,true),(35,true),(14,true)], ⟨0, 0, [(2,1),(35,-1),(103,-1)]⟩),
  ([(105,true),(35,true),(24,true)], ⟨0, 0, [(24,1),(35,-1),(105,-1)]⟩),
  ([(127,true),(49,true),(2,true),(15,true),(8,true)], ⟨0, 0, [(15,-1),(49,-1),(127,1)]⟩),
  ([(70,true),(49,true),(2,true),(34,true),(24,true),(18,true)], ⟨0, 0, [(2,1),(18,-1),(24,-1),(34,1),(49,1),(70,-1)]⟩),
  ([(49,true),(2,true),(34,true),(183,true)], ⟨0, 0, [(2,1),(34,1),(49,1),(183,-1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  ([(72,true),(98,true),(49,true),(2,true),(24,true),(18,true),(8,true),(183,true)], ⟨0, 0, [(2,-1),(18,1),(72,1),(98,1)]⟩),
  ([(72,true),(95,true),(49,true),(2,true),(18,true),(8,true),(183,true)], ⟨0, 0, [(2,1),(8,1),(18,-1),(72,1),(95,1),(183,-1)]⟩),
  ([(72,true),(96,true),(49,true),(2,true),(18,true),(8,true),(183,true)], ⟨0, 0, [(2,1),(18,-1),(96,-1)]⟩),
  ([(103,true),(49,true),(2,true),(24,true),(18,true),(8,true)], ⟨0, 0, [(2,1),(18,-1),(103,-1)]⟩),
  ([(70,true),(105,true),(49,true),(2,true),(24,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(2,1),(18,-1),(70,-1),(105,-1)]⟩),
  ([(75,true),(98,true),(44,true),(2,true),(35,true),(18,true),(9,true)], ⟨0, 0, [(9,-1),(18,1),(98,1)]⟩),
  ([(75,true),(101,true),(49,true),(44,true),(2,true),(35,true),(18,true),(9,true)], ⟨0, 0, [(2,1),(35,-1),(44,-1),(49,1),(75,-1),(101,-1)]⟩),
  ([(75,true),(95,true),(2,true),(35,true),(9,true)], ⟨0, 0, [(2,2),(9,-1),(35,-2),(75,-1),(95,1)]⟩),
  ([(75,true),(96,true),(2,true),(35,true),(9,true)], ⟨0, 0, [(75,1),(96,-1)]⟩),
  ([(44,true),(27,true),(18,true),(9,true)], ⟨0, 0, [(27,1),(44,-1)]⟩),
  ([(48,true),(35,true),(9,true)], ⟨0, 0, [(9,-1),(35,1),(48,1)]⟩),
  ([(45,true),(2,true),(38,true),(26,true),(18,true),(14,true),(9,true),(209,false)], ⟨209, 1, [(2,3),(9,-1),(14,2),(18,2),(26,-2),(38,-1),(45,2)]⟩),
  ([(45,true),(2,true),(38,true),(26,true),(18,true),(14,true),(9,true),(207,false)], ⟨207, 1, [(2,3),(9,1),(14,4),(18,1),(26,-1),(38,1),(45,1)]⟩),
  ([(56,false),(2,true),(26,true)], ⟨56, 1, [(2,1),(26,-1)]⟩),
  ([(45,true),(2,true),(38,true),(26,true),(18,true),(14,true),(9,true),(208,false)], ⟨208, 1, [(2,3),(9,2),(14,2),(18,2),(26,-2),(38,-1),(45,2)]⟩),
  ([(45,true),(2,true),(38,true),(26,true),(18,true),(14,true),(9,true),(210,false)], ⟨210, 1, [(2,3),(9,1),(14,1),(18,1),(26,-1),(38,1),(45,1)]⟩)
]
noncomputable def conflictTableC49 : List (Clause × Conflict) := [
  ([(45,true),(2,true),(18,true),(14,true),(206,false)], ⟨206, 1, [(2,1),(14,1),(18,1),(45,1)]⟩),
  ([(45,true),(2,true),(14,true),(144,false)], ⟨144, 1, [(2,1),(14,1),(45,1)]⟩),
  ([(45,true),(38,true),(26,true),(18,true),(14,true),(9,true),(186,false)], ⟨186, 1, [(9,1),(14,1),(18,1),(26,-1),(38,1),(45,1)]⟩),
  ([(76,true),(2,true),(38,true),(26,false)], ⟨26, 1, [(2,1),(38,-1),(76,-1)]⟩),
  ([(45,true),(27,true)], ⟨0, 0, [(27,1),(45,-1)]⟩),
  ([(78,true),(45,true),(2,true),(37,true),(9,true)], ⟨0, 0, [(2,1),(9,-1),(37,-1),(45,1),(78,-1)]⟩),
  ([(73,true),(144,true),(45,true),(2,true),(37,true),(9,true)], ⟨0, 0, [(2,-1),(45,1),(73,1)]⟩),
  ([(68,true),(2,true),(38,true),(26,true)], ⟨0, 0, [(2,-1),(26,1),(38,1),(68,1)]⟩),
  ([(73,true),(144,true),(45,true),(2,true),(38,true),(9,true)], ⟨0, 0, [(2,-1),(45,1),(73,1)]⟩),
  ([(74,true),(44,true),(2,true),(37,true),(15,true),(9,true)], ⟨0, 0, [(2,1),(9,-1),(15,-1),(74,1)]⟩),
  ([(75,true),(86,true),(44,true),(2,true),(37,true),(15,true),(9,true)], ⟨0, 0, [(2,1),(15,-1),(86,-1)]⟩),
  ([(75,true),(92,true),(44,true),(2,true),(37,true),(15,true),(9,true)], ⟨0, 0, [(2,1),(15,-1),(75,-1),(92,-1)]⟩),
  ([(75,true),(87,true),(44,true),(2,true),(37,true),(15,true),(9,true)], ⟨0, 0, [(9,-1),(15,1),(87,1)]⟩),
  ([(75,true),(93,true),(44,true),(2,true),(37,true),(25,true),(15,true),(9,true)], ⟨0, 0, [(2,1),(9,1),(15,-1),(25,-1),(75,-1),(93,-1)]⟩),
  ([(75,true),(83,true),(44,true),(2,true),(37,true),(25,true),(15,true),(9,true)], ⟨0, 0, [(2,1),(9,-1),(25,-1),(83,1)]⟩),
  ([(75,true),(91,true),(44,true),(2,true),(37,true),(25,true),(15,true),(9,true)], ⟨0, 0, [(2,1),(25,-1),(37,-1),(91,-1)]⟩)
]
noncomputable def conflictTableC50 : List (Clause × Conflict) := [
  ([(75,true),(89,true),(44,true),(2,true),(37,true),(25,true),(15,true),(9,true)], ⟨0, 0, [(2,1),(15,-1),(37,-1),(44,2),(75,2),(89,-3)]⟩),
  ([(75,true),(90,true),(44,true),(2,true),(37,true),(15,true),(9,true)], ⟨0, 0, [(2,1),(15,-1),(37,-1),(44,2),(75,-1),(90,-3)]⟩),
  ([(75,true),(85,true),(44,true),(2,true),(37,true),(15,true),(9,true)], ⟨0, 0, [(2,1),(15,-1),(85,-1)]⟩),
  ([(75,true),(84,true),(44,true),(2,true),(37,true),(15,true),(9,true)], ⟨0, 0, [(2,-2),(15,-1),(37,-1),(44,2),(75,2),(84,3)]⟩),
  ([(47,true),(26,true),(9,true)], ⟨0, 0, [(26,-1),(47,1)]⟩),
  ([(73,true),(44,true),(2,true),(37,true),(26,true),(14,true),(9,true)], ⟨0, 0, [(2,1),(9,3),(26,-5),(37,-2),(44,-2),(73,1)]⟩),
  ([(78,true),(44,true),(2,true),(37,true),(26,true),(14,true),(9,true)], ⟨0, 0, [(2,1),(26,-1),(44,-1),(78,-1)]⟩),
  ([(67,false),(3,true),(26,true)], ⟨67, 1, [(3,1),(26,-1)]⟩),
  ([(126,true),(75,false),(3,true),(25,true)], ⟨75, 1, [(3,1),(25,-1),(126,1)]⟩),
  ([(36,true),(29,true),(15,true),(190,true)], ⟨0, 0, [(15,1),(36,1),(190,-1)]⟩),
  ([(4,true),(78,true),(45,true),(29,true),(141,false)], ⟨141, 1, [(4,1),(29,1),(45,1),(78,-1)]⟩),
  ([(4,true),(38,true),(163,false)], ⟨163, 1, [(4,1),(38,1)]⟩),
  ([(4,true),(67,true),(78,true),(71,false),(45,true),(38,true),(29,true),(15,true)], ⟨71, 1, [(4,-1),(15,1),(29,-1),(38,1),(45,-1),(67,1),(78,1)]⟩),
  ([(4,true),(68,true),(38,true),(29,true),(15,true)], ⟨0, 0, [(4,-1),(15,1),(68,1)]⟩),
  ([(66,true),(163,true),(141,true),(45,true),(15,true),(10,true)], ⟨0, 0, [(15,-1),(45,1),(66,1)]⟩),
  ([(61,true),(3,false),(38,true),(26,true),(18,true),(9,true),(186,true)], ⟨3, 1, [(9,-1),(18,-2),(26,2),(38,-1),(61,1),(186,1)]⟩)
]
noncomputable def conflictTableC51 : List (Clause × Conflict) := [
  ([(62,true),(67,true),(38,true),(18,true),(186,true)], ⟨0, 0, [(18,-2),(38,-1),(62,2),(67,-2),(186,1)]⟩),
  ([(52,true),(38,true),(26,true),(18,true),(9,true),(186,true)], ⟨0, 0, [(38,2),(52,2),(186,-1)]⟩),
  ([(58,true),(38,true),(26,true),(18,true),(9,true),(186,true)], ⟨0, 0, [(38,1),(58,-1)]⟩),
  ([(63,true),(78,true),(38,true),(186,true)], ⟨0, 0, [(63,1),(78,-1)]⟩),
  ([(56,true),(68,true),(38,true),(26,true),(18,true),(9,true),(186,true)], ⟨0, 0, [(38,1),(56,-1),(68,1)]⟩),
  ([(91,true),(71,false),(14,true),(9,true)], ⟨71, 1, [(9,-1),(14,1),(91,1)]⟩),
  ([(67,true),(71,false),(29,true),(18,true),(9,true)], ⟨71, 1, [(9,-1),(18,1),(29,-1),(67,1)]⟩),
  ([(62,true),(68,true),(18,true),(9,true)], ⟨0, 0, [(9,-1),(18,1),(62,-1),(68,1)]⟩),
  ([(68,true),(78,true),(45,true),(38,true),(29,true),(18,true),(14,true),(9,true)], ⟨0, 0, [(68,1),(78,-1)]⟩),
  ([(60,true),(79,true),(48,true),(45,true),(38,true),(18,true),(14,true)], ⟨0, 0, [(18,-1),(38,1),(79,1)]⟩),
  ([(40,true),(26,true),(8,true)], ⟨0, 0, [(26,-1),(40,1)]⟩),
  ([(46,true),(26,true),(9,true)], ⟨0, 0, [(26,-1),(46,1)]⟩),
  ([(33,true),(11,true)], ⟨0, 0, [(11,-1),(33,1)]⟩),
  ([(32,true),(27,true)], ⟨0, 0, [(27,1),(32,1)]⟩),
  ([(24,true),(11,true)], ⟨0, 0, [(11,-1),(24,1)]⟩),
  ([(23,true),(11,true)], ⟨0, 0, [(11,-1),(23,1)]⟩)
]
noncomputable def conflictTableC52 : List (Clause × Conflict) := [
  ([(25,true),(11,true)], ⟨0, 0, [(11,-1),(25,1)]⟩),
  ([(50,true),(46,true),(37,true),(11,true)], ⟨0, 0, [(11,-1),(46,1),(50,1)]⟩),
  ([(26,true),(11,true)], ⟨0, 0, [(11,-1),(26,1)]⟩),
  ([(50,true),(49,true),(37,true),(11,true)], ⟨0, 0, [(11,-1),(50,1)]⟩),
  ([(75,true),(50,true),(49,true),(2,true)], ⟨0, 0, [(2,-1),(50,1),(75,1)]⟩),
  ([(44,true),(32,true),(10,true)], ⟨0, 0, [(10,-1),(32,1)]⟩),
  ([(74,true),(44,true),(2,true),(37,true),(26,true)], ⟨0, 0, [(26,-1),(74,1)]⟩),
  ([(4,true),(78,false),(10,true)], ⟨78, 1, [(4,1),(10,-1)]⟩),
  ([(68,true),(50,true),(49,true),(2,true),(34,true),(24,true),(8,true)], ⟨0, 0, [(2,-1),(50,1),(68,1)]⟩),
  ([(72,true),(74,true),(50,true),(49,true),(2,true),(34,true),(24,true),(8,true)], ⟨0, 0, [(50,-1),(72,1),(74,1)]⟩),
  ([(102,true),(97,true),(49,true)], ⟨0, 0, [(97,1),(102,1)]⟩),
  ([(70,true),(63,true)], ⟨0, 0, [(63,1),(70,-1)]⟩),
  ([(49,true),(27,true),(9,true)], ⟨0, 0, [(27,1),(49,-1)]⟩),
  ([(68,true),(50,true),(49,true),(2,true),(14,true),(8,true)], ⟨0, 0, [(2,-1),(8,1),(14,-1),(50,1),(68,1)]⟩),
  ([(72,true),(74,true),(50,true),(49,true),(2,true),(24,true),(14,true),(8,true)], ⟨0, 0, [(50,-1),(72,1),(74,1)]⟩),
  ([(70,true),(49,true),(2,true),(24,true),(14,true),(8,true),(182,false)], ⟨182, 1, [(2,4),(8,1),(14,4),(24,-2),(49,2),(70,-1)]⟩)
]
noncomputable def conflictTableC53 : List (Clause × Conflict) := [
  ([(98,true),(162,true),(161,true),(50,true),(49,true),(2,true)], ⟨0, 0, [(2,-1),(50,1),(98,1)]⟩),
  ([(96,true),(161,true),(50,true),(49,true),(2,true)], ⟨0, 0, [(2,-1),(50,1),(96,1)]⟩),
  ([(95,true),(161,true),(50,true),(49,true),(2,true)], ⟨0, 0, [(2,1),(49,1),(50,-1),(95,1),(161,-1)]⟩),
  ([(100,true),(161,true),(49,true),(2,true)], ⟨0, 0, [(2,1),(49,3),(100,-3),(161,-1)]⟩),
  ([(97,true),(161,true),(50,true),(49,true),(2,true)], ⟨0, 0, [(2,-1),(50,1),(97,1)]⟩),
  ([(65,true),(14,true)], ⟨0, 0, [(14,-1),(65,1)]⟩),
  ([(52,true),(49,true),(24,true),(14,true),(8,true)], ⟨0, 0, [(8,-1),(52,1)]⟩),
  ([(74,true),(56,true),(161,true),(49,true),(14,true)], ⟨0, 0, [(56,1),(74,1),(161,-1)]⟩),
  ([(75,true),(62,true),(161,true),(50,true),(49,true),(14,true)], ⟨0, 0, [(14,-1),(50,1),(62,-1),(75,1)]⟩),
  ([(60,true),(75,true),(161,true),(50,true),(49,true),(14,true)], ⟨0, 0, [(14,-1),(50,1),(60,-1),(75,1)]⟩),
  ([(74,true),(62,true),(161,true),(50,true),(49,true),(14,true)], ⟨0, 0, [(14,1),(49,3),(50,-2),(62,2),(74,2),(161,-1)]⟩),
  ([(60,true),(74,true),(161,true),(50,true),(49,true),(14,true)], ⟨0, 0, [(14,1),(49,1),(50,-2),(60,2),(74,2),(161,-1)]⟩),
  ([(62,true),(78,true),(161,true),(49,true),(14,true)], ⟨0, 0, [(14,1),(49,3),(62,2),(78,-2),(161,-1)]⟩),
  ([(62,true),(67,true),(2,true),(30,true),(18,true)], ⟨0, 0, [(2,1),(18,-1),(30,1),(67,-1)]⟩),
  ([(70,true),(2,true),(30,true),(14,true)], ⟨0, 0, [(2,1),(14,-1),(30,1),(70,-1)]⟩),
  ([(80,true),(56,true),(14,true)], ⟨0, 0, [(56,1),(80,-1)]⟩)
]
noncomputable def conflictTableC54 : List (Clause × Conflict) := [
  ([(57,true),(3,true),(18,true)], ⟨0, 0, [(3,-1),(18,1),(57,1)]⟩),
  ([(30,true),(9,true),(127,false)], ⟨127, 1, [(9,1),(30,1)]⟩),
  ([(61,true),(68,true),(81,true),(2,true),(14,true)], ⟨0, 0, [(68,1),(81,-1)]⟩),
  ([(68,true),(144,true),(50,true),(2,true),(38,true),(29,true),(14,true),(9,true)], ⟨0, 0, [(2,-1),(29,1),(50,1),(68,1)]⟩),
  ([(74,true),(144,true),(50,true),(2,true),(38,true),(29,true),(14,true),(9,true)], ⟨0, 0, [(2,1),(14,-1),(29,1),(38,-1),(50,-1),(74,1)]⟩),
  ([(50,true),(26,true),(14,true)], ⟨0, 0, [(26,-1),(50,1)]⟩),
  ([(81,true),(50,true),(45,true),(2,true),(17,true)], ⟨0, 0, [(2,-1),(45,1),(50,1),(81,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48,conflictTableC49,conflictTableC50,conflictTableC51,conflictTableC52,conflictTableC53,conflictTableC54].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  ([(228,true)],[362,7]),
  ([(80,false),(50,false)],[357,410]),
  ([(44,false),(13,false),(8,false)],[363,435]),
  ([(61,false),(34,false),(24,false),(17,false),(8,false)],[365,437]),
  ([(2,false),(35,false),(24,false),(18,false)],[365,506]),
  ([(59,false),(34,false),(17,false)],[365,595]),
  ([(24,false),(13,false)],[363,612]),
  ([(70,false),(2,false),(17,false)],[363,621]),
  ([(62,false),(13,false)],[357,666]),
  ([(142,false),(2,false)],[363,672]),
  ([(127,false),(157,false),(160,false),(8,false)],[365,699]),
  ([(127,false),(176,false),(17,false),(8,false)],[357,730]),
  ([(125,false),(13,false)],[362,741]),
  ([(81,false),(20,false),(17,false)],[365,793]),
  ([(49,false),(41,false)],[361,859]),
  ([(3,false),(9,false)],[365,907]),
  ([(120,false),(45,false),(2,false),(35,false),(13,false),(8,false)],[365,936]),
  ([(44,false),(2,false),(37,false),(8,false)],[365,1064]),
  ([(25,false),(14,false)],[363,1070]),
  ([(80,false),(142,false)],[362,1079]),
  ([(26,false),(15,false)],[363,1097]),
  ([(48,false),(3,false),(26,false)],[365,1101]),
  ([(4,false),(67,false),(78,false),(45,false),(38,false),(29,false),(15,false)],[365,1178]),
  ([(91,false),(14,false),(9,false)],[365,1187]),
  ([(67,false),(29,false),(18,false),(9,false)],[365,1188]),
  ([(13,false),(44,false),(49,false),(17,false),(81,false),(236,true),(50,false),(242,false),(243,false)],[360,358,1237,357,363,1003,550,593,590,733,821,687,641,387,765,412,391,6,370,1243,618,619,393,396,1239,614,420,951,3,664,15,141,33,1202,2,624,633,8]),
  ([(9,false),(34,true),(230,true),(37,true),(38,true),(39,true),(50,false)],[1076,1075,468,829,9]),
  ([(17,false),(231,true),(232,true),(81,false),(236,true),(50,false),(242,false),(243,false)],[360,359,1237,358,391,6,1076,1075,1039,948,947,400,399,383,385,386,387,398,687,11,568,837,10,475,1262,4,598,202,106,594,1263,3,454,1029,9,367])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  ([(8,false),(37,false),(6,true),(5,true),(44,false),(223,true)],[357,496,497,1254,2]),
  ([(14,false),(44,false),(39,true),(230,true),(229,true),(224,true),(223,true),(50,false)],[358,363,1003,550,475,1076,1075,463,474,478,484,562,606,1255,1092,1235,9,368,674,1265,3,465,467,473,8]),
  ([(44,false),(39,true),(230,true),(229,true),(225,true),(224,true),(223,true),(50,false)],[359,358,1039,1266,4,370,453,953,1239,3]),
  ([(40,false),(225,true),(15,true)],[359,382,522,4]),
  ([(41,false),(232,true),(50,false)],[400,399,682,1251,11]),
  ([(45,false),(232,true),(50,false)],[400,399,568,683,11]),
  ([(231,false),(50,false),(242,false),(243,false)],[360,361,359,358,357,1237,363,391,6,1076,1075,1039,411,1238,409,400,399,170,320,256,74,209,16,5,386,387,398,641,687,821,733,4,370,372,1243,619,634,3,371,373,496,2,1236,501,628,428,651,597,618,649,11,645,304,293,9,379,419,8,996,997,743]),
  ([(232,false),(50,false),(242,false),(243,false)],[360,1237,361,359,358,357,1271,391,6,1039,948,947,411,1238,409,341,262,87,152,213,16,5,1268,383,386,387,641,687,821,4,370,1243,619,3,496,1029,2,10,1236]),
  ([(224,false),(17,false),(50,false),(242,false),(243,false)],[360,1237,1272,1271,391,6,411,1238,161,162,1264,16]),
  ([(13,false),(224,true),(44,false),(11,true),(10,true)],[358,370,1239,3]),
  ([(17,false),(50,false),(242,false),(243,false)],[360,359,1237,1272,1270,1269,1271,391,6,1039,948,947,411,1238,385,386,387,687,10,1273,1274,4,222,223,1264,16]),
  ([(50,false),(242,false),(243,false)],[360,361,1237,391,409,947,948,1039,6,1271,1272,1269,1270,1275,5,56,122,185,244,251,1268,10,523,1267]),
  ([(8,false),(61,false),(14,false),(18,false),(230,true),(223,true),(44,false)],[606,562,484,474,508,523,475,1029,1265,434,528,1241,9]),
  ([(81,false),(14,false),(10,true),(18,false),(230,true),(223,true),(44,false),(224,true)],[358,357,562,553,508,485,566,1277,3,507,1252,515,2]),
  ([(80,false),(14,false),(18,false),(230,true),(44,false)],[606,484,474,523,475,1065,1083,1072,9]),
  ([(9,false),(79,false),(14,false),(18,false),(223,true)],[357,1055,562,508,507,1056,2]),
  ([(10,true),(18,false),(230,true),(223,true),(44,false),(15,true),(225,true),(224,true),(237,true)],[359,358,553,523,475,1274,4,474,484,606,1278,1279,16,1082,1072,9,1280,3,1029,528]),
  ([(10,false),(15,true),(225,true)],[359,453,463,4]),
  ([(18,false),(44,false),(15,true),(225,true),(224,true),(237,true),(233,false),(242,false)],[360,1237,1282,579,6,84,310,1281]),
  ([(44,false),(15,true),(225,true),(17,true),(224,true),(237,true),(233,false),(242,false)],[361,1237,360,359,358,357,1282,475,523,1283,5,66,270,279,289,6,392,599,777,779,835,860,600,799,1274,4,474,484,562,606,1071,9,11,1265,3,507,1252,2,1246,509,861,933,16]),
  ([(43,false),(46,true),(47,true),(232,true)],[571,578,11]),
  ([(226,false),(45,true),(44,true),(15,true),(225,true),(231,true),(233,false),(242,false)],[1237,360,359,1268,270,289,6,599,779,862,1285,10,607,1251,923,4,11,724]),
  ([(13,false),(236,true),(223,true),(75,true),(18,false),(10,true),(17,true),(224,true),(237,true)],[358,357,1119,553,508,408,370,619,622,3,496,2,940,537,539,540,15,16,412]),
  ([(8,false),(81,false),(14,false),(235,true),(230,true),(236,true),(43,false),(18,false)],[365,566,412,1219,606,484,474,493,456,1119,557,408,810,434,377,527,534,535,519,500,521,9,836,524,15,14,480]),
  ([(81,false),(14,false),(235,true),(230,true),(236,true),(223,true),(43,false),(18,false),(10,true),(224,true)],[358,357,562,553,508,485,1288,3,507,1252,515,2]),
  ([(9,false),(81,true),(14,false),(235,true),(230,true),(229,true),(236,true),(223,true),(43,false),(18,false),(237,true)],[357,363,365,1219,1255,606,562,484,474,493,456,1119,557,508,408,465,467,473,507,842,1252,1280,572,576,2,16,515,500,1028,692,1058,1083,1072,9,379,419,836,8,15,1228,1227,480,14]),
  ([(45,true),(15,true),(225,true),(17,true),(224,true),(231,true),(242,false),(243,false)],[364,361,360,1237,359,358,357,365,1276,12,356,1284,1282,1268,1286,5,404,408,459,508,553,557,567,579,756,1119,10,6,456,493,1285,84,333,300,310,322,1287,4,474,484,562,606,1219,1289,1290,3,496,497,810,2,377,527,534,535,519,500,525,521,9,836,524,15,14,480]),
  ([(14,false),(230,true),(223,true),(18,false),(45,false),(10,true),(224,true),(237,true)],[358,357,553,508,946,423,474,484,562,606,1255,774,3,507,1252,1280,2,515,485,16,1058,1083,9,1072])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  ([(18,false),(45,false),(15,true),(225,true),(17,true),(224,true),(237,true),(233,false),(242,false)],[360,1237,359,358,357,1282,508,553,579,6,84,333,310,1292,4,370,619,622,1287,3,505,496,538,2]),
  ([(15,true),(225,true),(17,true),(224,true),(231,true),(242,false),(243,false)],[364,361,1237,360,359,358,1276,12,356,1282,1291,568,683,1293,5,270,289,6,392,599,11,780,4,370,724,3,760,774,878]),
  ([(15,false),(17,true),(233,false),(242,false)],[361,360,1237,464,580,5,6,270]),
  ([(17,true),(224,true),(231,true),(242,false),(243,false)],[364,1237,361,360,1276,12,1295,1294,193,220,5,6,579]),
  ([(225,false),(17,false),(231,true),(237,true),(233,false),(242,false)],[1237,360,398,385,383,220,234,6,599,777,1250,1285,16,974,403,1019,860,10,11,568]),
  ([(20,false),(8,false),(44,true),(13,false),(17,false),(231,true),(237,true),(233,false)],[357,1237,496,747,1245,634,619,452,372,821,641,398,385,383,599,777,1250,862,16,698,974,1065,1256,732,629,760,649,968,610,645,774,10,578,1285,810,440,773,517,746,2,434,92,89,9,445,446,447,745,13]),
  ([(66,false),(45,true),(2,false),(8,false),(44,true),(40,true),(41,true),(231,true)],[403,517,10,810]),
  ([(42,false),(37,true),(34,true),(235,true),(66,true),(38,true),(68,true),(72,true),(70,true),(2,false),(230,true),(8,false),(32,true),(64,true),(33,true),(65,true)],[365,582,583,1002,9,14,524]),
  ([(34,true),(235,true),(45,true),(2,false),(230,true),(8,false),(44,true),(13,false),(17,false),(231,true)],[365,383,385,1299,628,998,820,1244,634,623,372,831,597,1300,10,456,810,685,519,9,14,524]),
  ([(34,false),(29,true),(229,true),(8,false),(13,false),(17,false)],[363,645,373,371,1243,380,420,424,441,8]),
  ([(42,false),(232,true),(49,true),(13,false),(46,true)],[585,689,11]),
  ([(45,true),(2,false),(230,true),(229,true),(227,false),(8,false),(44,true),(13,false),(17,false),(231,true),(233,false)],[1237,398,385,383,628,651,649,1302,618,1301,322,1303,10,369,1285]),
  ([(48,false),(127,false),(157,false),(8,false),(13,false),(17,false),(237,true)],[1247,695,648,1019,710,701,974,16]),
  ([(47,false),(127,false),(157,false),(8,false),(13,false),(17,false),(237,true)],[1247,648,401,708,702,709,16,974]),
  ([(67,false),(239,true),(127,false),(94,true),(157,false),(99,true),(100,true),(240,true),(8,false),(13,false),(17,false)],[648,1247,646,711,722,653,654,655,18,719,720,721,19]),
  ([(224,true),(231,true),(242,false),(243,false)],[364,359,358,360,357,1237,365,1276,12,356,1296,386,387,390,398,641,687,821,831,1297,4,370,619,623,1274,3,496,1298,6,84,338,300,310,2,1244,657,820,998,1008,1304,568,739,774,736,648,533,647,1247,646,1305,1306,11,340,322,1307,14,402,712,714,715,16,713,1026,1027,18,717,716,19]),
  ([(231,true),(242,false),(243,false)],[364,1237,360,361,1276,12,356,1308,134,159,110,172,6,579,580,599,777,779,5,1268,1285,383,1250,16,974,403,1019,860,10,11,568]),
  ([(233,false),(242,false),(243,false)],[358,359,361,360,1237,356,1309,348,170,231,285,319,344,6,392,579,580,599,777,779,5,1282,386,1250,4,16,370,698,974,3,1019,649,11,1302,618]),
  ([(242,false),(243,false)],[364,1276,12,1310]),
  ([(20,false),(80,false),(66,false),(8,false),(232,true),(13,false),(231,false),(17,false),(233,false),(242,true)],[1237,357,691,690,1019,735,496,619,821,641,398,599,877,726,11,649,618,594,1302,88,2,864,865,21]),
  ([(49,false),(229,true),(8,false),(13,false),(17,false)],[618,396,1302]),
  ([(29,true),(37,true),(47,false),(26,true),(2,false),(230,true),(229,true),(240,true),(36,true),(103,true),(102,true),(35,true),(8,false),(13,false),(17,false)],[363,388,1313,440,373,371,634,1243,372,645,627,9,379,991,8,19,989]),
  ([(80,false),(66,false),(8,false),(232,true),(231,false),(17,false),(233,false),(243,false)],[359,360,1237,357,390,386,231,4,967,1019,971,735,496,634,619,372,350,821,641,398,1311,692,1026,1027,1065,1312,6,85,338,300,311,315,2,988,538,517,814,15,1313,440,11,502,1314,630,649,9,1306,626]),
  ([(66,false),(8,false),(232,true),(231,false),(17,false),(233,false),(243,false)],[359,360,1237,357,363,496,373,371,390,386,231,4,634,619,1243,372,350,821,641,398,712,735,1019,1315,16,1250,402,970,6,628,597,618,85,338,300,311,651,11,2,649,388,389,1034,645,9,379,991,8,989,990,992,19]),
  ([(47,false),(38,true),(37,true),(34,true),(68,true),(72,true),(70,true),(2,false),(235,true),(230,true),(66,true),(8,false),(13,false),(65,true)],[365,634,623,372,586,748,1034,14,9,524]),
  ([(67,false),(26,true),(35,false),(27,true),(29,true),(2,false),(229,true),(80,true),(8,false),(13,false),(237,true),(17,false)],[363,645,373,371,1243,703,16,994,993,809,8]),
  ([(29,true),(2,false),(235,true),(230,true),(229,true),(66,true),(8,false),(232,true),(13,false),(237,true),(17,false)],[365,363,1313,440,597,998,820,1244,974,373,371,623,1243,831,398,645,627,1317,11,688,724,704,1318,14,652,749,8]),
  ([(227,false),(8,false),(232,true),(231,false),(17,false),(233,false),(243,false)],[359,1237,357,365,1316,496,390,386,231,4,623,619,350,831,821,641,85,338,300,311,314,317,2,1244,657,820,998,1008,1319,432,643,649,14,533,651,1307,626])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  ([(8,false),(232,true),(231,false),(17,false),(233,false),(243,false)],[1237,360,350,1316,974,1320,6,777,1250,16]),
  ([(2,false),(30,true),(37,false),(26,true),(27,true),(29,true),(25,true),(31,true),(229,true),(24,true)],[363,556,558,8]),
  ([(232,true),(231,false),(17,false),(233,false),(243,false)],[359,358,1237,360,357,363,390,386,231,4,619,1243,370,350,821,687,641,398,387,1321,3,147,37,166,6,599,777,1250,16,974,1019,11,617,618,393,396,420,424,594,767,1322,2,624,633,8]),
  ([(231,false),(17,false),(233,false),(243,false)],[359,1237,360,358,357,821,687,641,390,387,386,350,231,4,370,372,619,634,1323,312,90,168,345,342,6,3,1313,777,1250,496,440,16,2,597,974,1065,698,744,735,629,9]),
  ([(2,false),(127,false),(35,false),(45,false),(8,false),(13,false),(20,false),(242,true)],[818,774,877,1253,906,833,938,939,21]),
  ([(13,false),(20,false),(224,true),(17,false),(233,false),(243,false)],[358,357,1237,365,1250,778,599,1324,831,821,687,641,398,387,385,383,1311,370,452,619,623,1245,747,1274,3,862,496,1298,694,355,353,1285,10,490,568,1024,740,774,611,11,448,482,645,762,782,1019,724,649,962,1248,711,729,1325,2,434,775,94,95,664,15,670,13,415,728,14]),
  ([(20,false),(224,true),(17,false),(233,false),(243,false)],[359,1237,1324,398,390,386,385,383,599,777,1250,1326,4,235,237,1285,16,974,403,1019,860,10,11,568]),
  ([(224,true),(17,false),(233,false),(243,false)],[360,359,358,357,1237,365,1324,831,821,687,641,398,390,387,386,1327,6,85,221,338,300,311,337,4,370,619,623,1274,3,496,1313,2,1244,657,820,998,1008,1304,739,736,776,648,969,647,1305,1306,1247,11,646,322,325,1307,14,712,402,715,714,16,1026,1027,713,18,717,716,19]),
  ([(45,false),(38,true),(48,true),(35,true),(36,true),(47,true),(13,false),(224,false),(17,false),(233,false)],[1237,634,372,398,423,568,440,11,597,167,9]),
  ([(2,false),(39,false),(128,true),(66,false),(13,false),(229,true),(17,false)],[363,445,419,379,1243,556,901,517,995,631,632,8]),
  ([(17,false),(233,false),(243,false)],[360,359,1237,357,363,383,385,386,390,398,641,821,1324,1328,37,160,111,166,176,6,4,599,777,1250,372,1243,619,634,16,718,974,1065,1256,698,403,735,968,1019,610,629,860,725,662,1329,10,578,1285,440,167,597,9,379,419,811,1330,2,624,633,804,847,1173,825,8]),
  ([(66,false),(13,false),(232,true),(231,true),(40,true),(20,false)],[779,599,1285,403,735,860,724,11,568,1251,10]),
  ([(44,true),(49,false),(43,true),(231,true),(40,true),(20,false)],[1251,568,862,10]),
  ([(3,false),(142,true),(30,true),(26,true),(27,true),(25,true),(31,true),(24,true),(229,true)],[363,624,681,804,8]),
  ([(80,false),(44,false),(49,false),(66,true),(13,false),(241,true),(236,true),(235,true),(234,true),(20,false),(229,true),(223,true)],[357,365,363,860,470,618,767,752,424,420,616,393,617,593,590,747,1245,623,622,619,1243,452,835,778,692,1256,732,610,614,663,15,433,477,480,755,1334,2,556,891,892,791,890,1002,13,14,430,8,601,893,898,894,895,896,897,899,20]),
  ([(49,false),(66,true),(13,false),(43,true),(241,true),(236,true),(235,true),(234,true),(231,true),(40,true),(20,false),(237,true),(229,true),(223,true)],[357,365,623,622,619,835,777,618,752,1333,470,1335,16,861,487,1246,858,2,1048,677,678,14]),
  ([(3,false),(70,true),(31,true),(30,true),(27,true),(142,true),(26,true),(24,true),(229,true)],[847,1334]),
  ([(13,false),(241,true),(236,true),(235,true),(234,true),(232,true),(231,true),(40,true),(20,false),(237,true),(229,true),(223,true),(17,true)],[357,365,363,779,599,1285,835,778,777,1243,619,622,623,1332,1336,11,1303,782,1123,724,704,860,858,375,395,760,787,849,923,962,651,698,10,16,490,1025,412,15,480,1337,2,556,940,791,1104,644,14,8,902,904,857]),
  ([(48,false),(14,false),(43,true),(231,true),(40,true),(20,false)],[607,780,1071,10,860]),
  ([(2,false),(161,false),(37,false),(44,false),(14,false),(20,false),(229,true),(242,true)],[368,824,668,1003,550,1255,1322,514,869,868,871,872,870,21]),
  ([(24,false),(2,true),(44,false),(5,true),(6,true),(223,true)],[357,800,1005,2]),
  ([(3,false),(24,true),(37,false),(26,true),(27,true),(31,true),(30,true),(25,true),(229,true)],[620,1334]),
  ([(224,false),(233,false),(243,false)],[360,361,1237,359,357,363,1331,1311,37,160,111,166,176,6,579,580,599,779,835,5,1268,125,126,127,128,129,130,132,1285,1338,4,474,484,562,606,1255,1339,11,837,1333,475,550,1003,600,668,799,824,9,368,602,1340,1341,1342,2,563,564,8]),
  ([(2,true),(5,true),(44,false),(10,true),(223,true),(6,true),(11,true),(224,true)],[358,357,1341,1029,3,507,1252,2]),
  ([(24,true),(81,true),(166,true),(22,true),(49,false),(14,false),(44,false),(10,true),(226,false),(20,false),(224,true),(233,false)],[358,363,1237,1255,824,668,1003,550,777,392,1029,3,467,848,933,8,16,275]),
  ([(44,false),(232,true),(240,true),(225,true),(223,true),(226,false),(20,false),(224,true),(233,false),(242,true)],[359,358,580,1282,835,779,599,392,1274,860,4,1071,562,11,1344,556,1246,509,786,789,801,861,1208,19,833,1345,473,3,877,503,879,880,1213,516,871,872,21]),
  ([(20,false),(233,false),(243,false)],[361,1237,359,358,1343,1331,1311,392,579,580,599,779,5,67,194,291,286,290,1268,1282,1285,1346,862,1333,11,1339,4,370,724,3,760,923,878,774,10]),
  ([(13,false),(233,false),(243,false)],[361,360,358,357,1237,1347,6,337,1343,221,1331,271,5,464,85,311,1282,1281,756,569,567,553,508,459,404,1311,370,619,622,3,496,2,538,941,531,539,540,983,505,16,1287,700,328,332,339,1285,10,568,774,11,533,532,724,737,738,942,1253,18,945,944,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  ([(48,false),(24,true),(8,false),(14,false),(18,false),(230,true),(229,true)],[363,373,371,1255,606,484,474,570,1007,688,1080,1057,649,1072,9,378,455,527,8]),
  ([(49,true),(48,true),(2,false),(8,false),(45,true),(14,false),(44,true),(18,false),(230,true),(227,false),(233,false)],[1237,365,521,525,500,1219,606,484,474,1119,756,569,567,557,459,408,404,504,11,312,323,322,10,456,810,377,527,534,535,519,9,836,524,15,14,480]),
  ([(8,false),(45,true),(14,false),(44,true),(18,false),(230,true),(229,true),(223,true),(227,false),(233,false)],[357,363,1255,606,562,484,474,508,371,373,496,497,815,2,1349,1350,837,577,397,808,1050,8,374,375,460,674,9]),
  ([(233,false),(243,false)],[1237,357,358,359,361,360,1331,1343,1347,6,85,221,271,300,311,337,5,404,459,464,508,553,567,569,756,1282,1281,1348,4,474,484,562,606,1292,1351,3,507,1252,1280,2,515,485,16,1058,1065,1083,1072,9,837,1057,11,312,323,322,10,1290]),
  ([(14,false),(44,true),(243,false)],[364,360,361,1237,1352,12,391,6,948,947,409,386,522,607,5,263,257,1270,10]),
  ([(226,false),(44,true),(243,false)],[364,360,1237,1352,12,391,6,1039,948,947,263,186,257,1269,1270,1268,10]),
  ([(45,true),(44,true),(243,false)],[360,361,364,359,358,357,1237,363,1352,12,409,1354,5,733,821,687,641,398,387,385,383,1353,391,6,1076,1075,1039,948,947,411,1238,400,399,10,321,210,148,75,16,4,370,372,1243,619,634,628,3,651,371,373,496,649,2,645,501,428,597,618,11,293,301,9,379,419,8,996,997,743]),
  ([(223,false),(44,true),(243,false)],[360,359,361,364,1237,358,1352,12,409,1354,5,1355,568,1039,1353,391,6,1270,214,4,440,597,411,1238,329,16,495,439,490,611,740,747,1245,634,452,372,370,1236,451,412,328,1024,423,687,387,1076,1075,70,77,33,9,3,627,629,434,775,448,723,727,664,13,15,696]),
  ([(44,true),(243,false)],[364,360,361,359,357,358,1237,1352,12,391,6,1039,411,1238,409,1353,1354,5,387,641,687,821,733,1355,490,640,1154,1270,795,329,214,16,4,1236,370,1243,619,422,1356,2,496,1337,3,136]),
  ([(27,false),(232,false),(243,false)],[359,361,1237,364,360,1352,12,391,6,1039,214,1282,409,263,5,687,1357,386,4,1274,145,634,372,523,475,1076,1075,420,421,9]),
  ([(232,false),(243,false)],[364,360,361,359,1237,357,365,1357,1003,550,470,427,1352,12,391,6,1039,411,1238,409,329,263,214,16,5,1282,765,450,487,386,641,687,821,831,733,4,1243,619,1274,610,27,142,150,662,1358,1337,2,1054,820,14]),
  ([(13,false),(2,false),(27,true),(24,true),(229,true),(49,false),(26,true),(17,false),(44,false)],[1003,550,618,393,396,594,1322]),
  ([(13,true),(8,true),(17,false),(243,false)],[360,364,359,1237,358,1359,1352,12,400,399,398,11,687,387,386,1357,523,475,391,6,1039,4,598,106,203,594,1263,3]),
  ([(24,true),(229,true),(17,false),(3,true),(243,false)],[360,364,1237,357,1359,1352,12,400,399,398,11,733,821,687,641,387,1357,1003,550,391,6,1029,1361,619,1274,618,393,396,33,594,2,420,1322]),
  ([(24,false),(17,false),(243,false)],[360,364,359,1237,1359,1352,12,400,399,398,11,386,1357,523,475,391,6,1076,1075,1039,367,1243,1105,4,598,203,594,9]),
  ([(17,false),(3,true),(243,false)],[364,360,1237,1357,1352,12,391,6,387,687,1363,1029,1362,1361,142,1274]),
  ([(13,false),(10,true),(224,true),(44,false)],[953,1274]),
  ([(24,true),(49,false),(26,true),(14,false),(10,true),(229,true),(224,true),(44,false)],[358,363,1255,478,1003,550,1029,3,465,467,848,1210,8]),
  ([(230,false),(3,true),(243,false)],[358,359,361,360,364,1237,357,365,1352,12,1039,391,6,409,1364,5,186,1282,1357,123,1365,4,478,244,1235,1359,400,399,608,11,1366,473,3,800,593,590,1219,1092,562,272,470,427,411,1238,280,48,248,16,2,412,487,966,1211,1202,503,15,971,1212,14]),
  ([(68,false),(78,true),(57,true),(76,true),(61,true),(59,true),(55,true),(161,false),(234,true),(37,false),(52,true),(53,true),(49,false),(14,false),(236,true),(50,false)],[442,593,590,476,1035,1048,15,1225,1221,1224,13]),
  ([(74,false),(72,false),(57,true),(61,true),(59,true),(55,true),(161,false),(58,true),(234,true),(52,true),(53,true),(49,false),(14,false),(50,false)],[417,415,476,1225,1224,13]),
  ([(72,false),(78,true),(57,true),(76,true),(61,true),(59,true),(55,true),(161,false),(58,true),(234,true),(52,true),(53,true),(49,false),(14,false),(236,true),(50,false)],[593,590,476,415,417,1369,15,1222,1223,13]),
  ([(3,true),(243,false)],[364,360,361,359,358,1237,365,1359,1357,523,475,470,427,1352,12,391,6,1076,1075,1039,411,1238,409,400,399,1364,5,123,244,272,186,1282,1365,4,474,478,484,606,608,1219,1235,11,590,593,1366,473,827,3,1220,1367,1266,9,86,53,52,442,602,1254,16,781,1061,434,412,487,494,966,503,1368,1370,14,971,1009,15]),
  ([(226,false),(243,false)],[364,360,1237,358,359,1371,1252,496,1357,1352,12,391,6,1039,123,186,1282,1365,3,4,478]),
  ([(243,false)],[364,360,361,358,1237,363,1352,12,391,399,400,409,6,1357,550,1003,1359,1371,496,624,681,1252,1005,1372,5,387,398,687,733,1361,11,3,618,393,396,142,420,8]),
  ([(3,false),(17,false),(79,true),(80,true),(49,false),(13,false),(44,false),(227,false)],[1237,365,618,1242,662,594,609,752,424,420,393,453,953,1274,1243,1003,550,470,427,1342,852,139,140,16,450,487,970,14]),
  ([(223,false),(17,false),(50,false),(49,false),(13,false),(44,false),(227,false)],[1237,365,618,1242,613,614,664,662,615,411,1238,752,616,593,590,453,953,1274,747,1245,452,470,427,29,30,31,32,16,412,450,451,487,951,970,930,15,14,764,414,415,13]),
  ([(50,false),(49,false),(13,false),(226,true),(44,false),(227,false)],[361,357,1237,618,424,420,616,453,953,1274,747,673,1245,622,619,1243,452,550,409,1238,411,5,615,594,1242,609,613,614,1374,1375,2,1202,1360,890,876,656,439,138,140,671,13,16,451])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  ([(2,false),(229,true),(240,true),(239,true),(235,true),(49,false),(13,false),(226,true),(44,false)],[361,363,365,618,752,424,420,393,1243,1003,550,470,427,556,1021,1094,1360,5,557,544,979,984,500,941,531,976,8,19,684,977,978,14,980,981,982,18]),
  ([(49,false),(13,false),(226,true),(44,false),(227,false)],[364,1237,357,361,453,953,1274,673,622,619,1243,1003,550,618,393,420,424,1376,12,28,154,157,158,137,1377,2,1342,1334,594,1059,5]),
  ([(18,false),(2,true),(49,true),(13,false),(44,false),(227,false)],[364,1237,357,363,453,953,1274,747,673,1245,622,619,1243,452,1003,550,409,567,756,12,28,149,153,137,2,11,624,681,1258,1059,1230,782,724,610,614,804,439,375,742,753,8,1337,840,851,1209,13]),
  ([(233,false),(25,false),(17,false),(2,true),(49,true),(13,false),(44,false),(227,false)],[1237,357,1373,645,440,597,425,398,453,953,1274,1249,673,634,622,619,372,523,475,28,149,156,144,2,9,804,586,731,987,986,1084,1256,11,1174,975,16,999,22,985]),
  ([(50,false),(37,true),(36,true),(46,true),(34,true),(49,true),(224,false),(32,true),(33,true),(44,false),(227,false)],[1237,523,475,399,400,1075,11,9,143]),
  ([(2,true),(13,false),(226,true),(44,false),(227,false)],[361,364,357,1237,1378,440,453,953,1274,673,634,622,619,1243,372,1003,550,523,475,1379,5,398,425,597,1381,12,28,144,1380,2,9,643,1060,375,377,137,1334]),
  ([(17,false),(61,true),(49,true),(13,false),(44,false),(227,false)],[364,1237,440,453,953,1274,634,372,523,475,398,425,597,664,1381,12,155,156,144,9,731,735,937,962,963,15,974,412,766,16]),
  ([(13,false),(226,true),(44,false),(227,false)],[361,364,1237,363,1003,550,453,1243,953,1274,1378,1382,556,1246,614,1383,5,408,409,567,756,1119,12,149,155,156,137,11,782,1123,724,704,375,526,555,8,548,15,412,692,766,16]),
  ([(18,false),(224,false),(14,true),(13,true),(227,false)],[364,359,1237,409,464,12,4,103]),
  ([(25,false),(34,true),(37,true),(36,true),(35,true),(230,true),(44,false)],[523,475,546,1010,9]),
  ([(32,false),(2,true),(223,true),(5,true),(6,true)],[357,822,1053,2]),
  ([(2,true),(34,true),(37,true),(36,true),(35,true),(230,true),(223,true),(5,true),(6,true),(44,false)],[357,523,475,1387,9,1022,797,2]),
  ([(224,false),(14,true),(226,true),(44,false),(227,false)],[361,359,1237,364,365,1384,470,427,1385,5,390,398,641,821,831,4,104,105,103,23,100,102,12,399,400,1238,411,1075,1076,11,16,598,450,487,966,594,1388,820,1054,14]),
  ([(230,true),(34,true),(35,true),(9,false),(225,false),(17,false),(44,false),(227,false)],[364,1237,363,597,829,473,468,467,465,1003,550,523,475,1263,9,12,374,889,806,197,643,8]),
  ([(230,false),(225,false),(17,false),(224,true),(44,false),(227,false)],[1237,364,365,831,821,687,641,387,470,427,199,200,201,40,12,1344,1238,411,1244,820,998,1054,16,14,487]),
  ([(34,false),(9,false),(225,false),(17,false),(44,false),(227,false)],[363,1237,364,473,467,465,398,1003,550,376,420,424,846,429,8,196,197,12,399,400,11]),
  ([(17,false),(224,true),(14,true),(8,true),(13,true),(44,false),(227,false)],[359,358,364,1237,365,523,475,470,427,387,390,641,687,821,831,4,3,1391,1392,597,1390,1263,735,12,974,43,215,217,1344,1244,820,998,14,487,703,16]),
  ([(75,false),(49,false),(2,false),(9,false),(35,false),(239,true),(18,false),(44,false)],[1094,1021,531,941,1140,1139,1141,1142,18]),
  ([(76,false),(237,true)],[692,766,16,412]),
  ([(77,false),(232,true),(46,true),(47,true)],[593,1123,11]),
  ([(10,false),(29,true),(26,true),(27,true),(229,true),(44,false)],[363,1003,550,549,932,551,552,8]),
  ([(35,false),(76,true),(232,true),(229,true),(239,true),(236,true),(223,true),(18,false),(224,true),(8,true),(44,false)],[358,363,567,756,1396,1119,553,508,408,1003,550,375,377,526,1397,3,465,467,473,561,1144,8,1344,11,548,1394,15]),
  ([(25,false),(9,false),(37,true),(35,true),(230,true),(44,false)],[376,889,1386]),
  ([(36,false),(25,true),(2,false),(9,false),(229,true),(18,false),(44,false)],[363,1143,473,467,465,1003,550,806,545,8]),
  ([(10,true),(35,true),(230,true),(229,true),(223,true),(18,false),(224,true),(8,true),(44,false)],[358,363,1072,553,508,1003,550,523,475,3,465,467,468,473,561,829,1143,1344,1399,1400,9,424,544,8]),
  ([(14,true),(8,true),(226,true),(44,false),(227,false)],[361,364,359,1237,357,363,1384,1003,550,523,475,1389,1393,5,408,409,464,508,567,756,1119,12,4,43,216,217,218,197,199,211,1395,1396,1398,1072,1401,549,853,854,932,1017,551,552,1203,9,374,1052,15,1044,1047,2,565,828,1102,8]),
  ([(225,false),(18,false),(14,false),(8,true),(44,false),(227,false)],[364,1237,358,409,12,478,463,103,43,217,199,3,1278,1279,1280,16]),
  ([(230,true),(223,true),(27,true),(24,true),(23,true),(22,true),(224,true),(225,true),(18,false),(25,true),(10,true),(8,true),(44,false),(227,false)],[364,1237,363,409,12,464,1003,550,1281,299,1401,377,526,8])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  ([(223,true),(224,true),(18,false),(14,false),(8,true),(44,false),(227,false)],[364,358,1237,363,365,478,463,3,1143,473,467,465,1403,409,12,1119,567,557,408,1219,1092,1255,608,562,1003,550,470,427,1344,1280,515,500,485,1404,292,303,305,306,307,1396,1395,16,1229,1147,1366,8,11,845,1261,782,14,15,480]),
  ([(29,false),(230,true),(232,true),(9,false),(18,false),(14,false),(44,false)],[567,608,606,484,474,523,475,368,848,526,9,11,1007]),
  ([(224,true),(18,false),(14,false),(8,true),(44,false),(227,false)],[364,358,1237,363,409,12,1255,606,484,478,474,463,1003,550,523,475,3,465,467,473,1143,1405,69,76,71,1406,8,377,534,806,9]),
  ([(36,false),(29,true),(2,false),(229,true),(18,false),(25,true),(44,false)],[363,556,1003,550,374,543,1103,803,8]),
  ([(35,true),(36,true),(230,true),(18,false),(32,true),(33,true),(34,true),(44,false)],[523,475,1072,9]),
  ([(29,true),(2,false),(230,true),(229,true),(18,false),(25,true),(32,true),(33,true),(34,true),(44,false)],[363,556,1003,550,1408,1409,375,377,1241,555,8]),
  ([(2,false),(230,true),(229,true),(18,false),(25,true),(32,true),(33,true),(34,true),(44,false)],[523,475,1410,368,526,545,9]),
  ([(29,false),(2,true),(76,true),(77,true),(230,true),(236,true),(223,true),(18,false),(6,true),(32,true),(5,true),(33,true),(34,true),(44,false)],[357,1119,408,523,475,368,526,9,1052,1102,15,565,757,2,804]),
  ([(3,false),(142,true),(36,false),(24,true),(229,true),(25,true),(44,false)],[374,1003,550,1334,823]),
  ([(36,false),(29,true),(2,true),(76,true),(77,true),(229,true),(236,true),(223,true),(18,false),(6,true),(25,true),(5,true),(44,false)],[357,363,1341,1119,408,1003,550,374,1052,15,757,1413,2,563,564,828,8]),
  ([(4,false),(26,true),(27,true),(29,true),(24,true),(229,true),(25,true),(44,false)],[363,1003,550,563,564,8]),
  ([(8,true),(226,true),(44,false),(227,false)],[361,364,1237,357,1003,550,1402,386,474,484,562,606,608,1255,1092,5,409,567,12,1407,28,149,155,156,137,144,1396,1395,1411,1341,1412,1414,1409,375,377,1415,2,1059,1334]),
  ([(224,false),(18,false),(233,false),(226,true),(44,false),(227,false)],[1237,357,1416,1029,367,483,499,498,497,496,454,1384,1385,28,137,144,474,2,1411]),
  ([(14,false),(230,true),(18,false),(233,false),(8,false),(44,false),(227,false)],[1237,1029,367,499,498,454,474,528,1279,1409,1082,1241,1341,434,83,566,16]),
  ([(70,false),(34,false),(2,false),(232,true),(18,false),(24,false)],[756,567,1124,1132,11]),
  ([(230,true),(18,false),(233,false),(226,true),(44,false),(227,false)],[359,1237,1417,1119,756,567,464,408,1416,1029,1196,932,367,483,499,498,454,1384,1418,4,43,216,217,197,211,1344,1395,1396,1411,1419,503,15,505,782,1133,11]),
  ([(75,false),(2,false),(14,false),(240,true),(239,true),(235,true),(18,false),(8,false),(44,false)],[365,501,604,976,531,941,500,1029,520,530,1219,557,470,427,504,505,1021,1094,1137,19,1138,14,1134,1135,1136,18]),
  ([(49,false),(70,false),(2,false),(14,false),(240,true),(18,false),(24,false),(8,false)],[501,604,976,1137,1138,19]),
  ([(18,false),(233,false),(226,true),(44,false),(227,false)],[1237,359,1416,1029,1196,932,499,498,1384,408,464,567,756,1119,1417,1420,199,71,303,305,306,307,308,309,4,1344,1396,1395,530,941,531,1421,15,503,1422,11,737,738,1125,1126,1127,18]),
  ([(233,false),(226,true),(44,false),(227,false)],[361,359,1237,365,1416,1029,1196,932,367,499,498,454,1384,523,475,470,427,1423,5,386,390,831,1389,4,1391,43,215,217,1265,1344,594,543,1244,820,998,9,735,974,14,486,703,16]),
  ([(2,false),(230,true),(17,false),(36,true),(35,true),(8,false),(44,false)],[1029,367,454,523,475,501,1254,1240,9]),
  ([(226,true),(44,false),(227,false)],[364,361,359,1237,523,475,1384,1416,454,498,499,1029,367,1424,12,399,400,409,1039,1075,1076,5,386,398,1389,4,1391,1425,1341,42,11,598,594,9]),
  ([(8,false),(24,false),(2,true),(230,true),(44,false),(227,false)],[1237,364,359,365,1105,827,1243,367,1426,523,475,470,427,498,499,1061,434,1341,54,38,55,50,51,53,52,1395,12,399,400,1238,411,1039,1075,1076,16,4,487,494,474,608,1219,9,1396,11,442,443,602,590,966,781,503,1368,1370,14,971,1009,15]),
  ([(24,false),(2,true),(230,true),(44,false),(227,false)],[358,1237,364,359,1426,473,1243,932,1196,1427,3,116,97,24,12,1039,4,562,1092,1341]),
  ([(14,false),(5,true),(6,true),(223,true),(10,true),(50,false),(2,true),(230,true),(44,false),(227,false)],[1237,357,1387,1076,1075,1428,1426,1003,550,523,475,474,478,484,1255,1235,9,1344,368,674,112,1415,1342,2]),
  ([(34,true),(232,true),(229,true),(3,false),(13,false),(32,true),(50,false),(24,true),(230,true),(44,false)],[964,372,1076,1075,400,399,1003,550,523,475,618,9,11,674,676,1342]),
  ([(5,true),(6,true),(223,true),(50,false),(225,true),(2,true),(230,true),(44,false),(227,false)],[359,357,1237,1039,1282,411,1238,1428,1426,1003,550,1387,1429,4,619,953,1274,964,2,112,120,115,16,765,1430,376,420,1334]),
  ([(5,false),(15,true),(225,true)],[359,562,622,4])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  ([(6,false),(15,true),(225,true)],[359,673,1092,4]),
  ([(50,false),(225,true),(2,true),(230,true),(44,false),(227,false)],[1237,359,1428,1426,399,400,1039,1282,1432,1433,1431,24,50,47,1365,4,608,1235,1366,11]),
  ([(14,false),(5,true),(6,true),(223,true),(224,true),(2,true),(44,false)],[463,478,1344]),
  ([(10,true),(5,true),(6,true),(223,true),(224,true),(225,true),(2,true),(44,false)],[359,1435,1365,1344,4,1037]),
  ([(37,false),(26,true),(10,false),(229,true),(44,false)],[368,674,1397]),
  ([(5,true),(6,true),(223,true),(229,true),(224,true),(225,true),(24,true),(2,true),(230,true),(44,false)],[363,357,1003,550,523,475,1387,1436,549,853,1017,551,552,1282,1073,1257,1437,9,374,1087,8,1413,1175,2,565]),
  ([(5,false),(224,true),(225,true),(8,true)],[358,561,854,1432,3,1037]),
  ([(5,true),(223,true),(44,false),(229,true),(224,true),(225,true),(24,true),(2,true),(230,true)],[1438,1036,1433]),
  ([(225,true),(2,true),(230,true),(44,false),(227,false)],[364,1237,1428,1029,1426,1434,12,116,241,51,1439,1440]),
  ([(6,false),(224,true),(8,true)],[358,1077,1081,1090,3]),
  ([(11,false),(5,true),(6,true),(50,false),(223,true),(232,true),(2,true),(230,true),(44,false)],[1076,1075,400,399,952,1388,1199,1201,11]),
  ([(5,true),(6,true),(50,false),(224,true),(229,true),(223,true),(232,true),(2,true),(230,true),(44,false)],[1076,1075,1443,1344,853,1038,1388,1437]),
  ([(2,true),(230,true),(44,false),(227,false)],[1237,364,358,1426,523,475,1428,1029,1441,180,181,38,177,97,12,399,400,1075,1076,1442,1444,561,796,854,1063,3,952,9,1199,1201,11]),
  ([(37,false),(11,false),(229,true),(2,false),(44,false)],[1200,1198,1196,1003,550,368,674,1322]),
  ([(11,false),(36,true),(35,true),(229,true),(2,false),(230,true),(44,false)],[363,556,1003,550,523,475,952,1194,1196,1197,1198,1200,1446,9,381,1195,8]),
  ([(25,false),(37,false),(9,false),(81,false),(76,true),(50,false),(236,true),(2,false)],[471,472,1049,481,593,1202,15]),
  ([(26,false),(9,false),(48,true),(47,true),(232,true)],[1043,1193,11]),
  ([(25,false),(9,false),(81,false),(76,true),(50,false),(236,true),(2,false),(230,true),(44,false)],[1076,1075,376,1386,1448]),
  ([(34,false),(9,false),(48,true),(47,true),(232,true)],[846,1014,11]),
  ([(9,false),(81,false),(76,true),(50,false),(229,true),(236,true),(232,true),(2,false),(230,true),(44,false)],[400,399,1003,550,523,475,473,1449,1450,1451,1263,368,674,1322]),
  ([(10,false),(50,false),(229,true),(230,true),(44,false)],[1076,1075,523,475,853,1017,1038,1203,9,1437]),
  ([(225,false),(224,true),(230,true),(44,false),(227,false)],[1237,364,358,365,1445,1426,523,475,470,427,180,181,183,177,182,184,12,1395,399,400,1238,411,1075,1076,16,487,1447,1452,1453,3,454,1029,1254,367,9,752,1014,970,1396,11,590,1202,966,1206,503,14,15,1207]),
  ([(50,false),(11,true),(224,true),(230,true),(44,false),(227,false)],[359,358,1237,1454,1445,1426,1003,550,523,475,399,400,1039,1075,1076,1282,1365,4,474,484,606,608,1255,1235,9,368,674,1254,3,473,515,1322,240,242,243,1396,11,1395,590,1202,602,1226,1224,15]),
  ([(25,false),(37,false),(9,false),(13,true),(76,true),(238,true),(236,true),(225,true),(2,false),(44,false)],[359,680,679,1246,471,472,560,481,593,4,1159,15,1161,1165,1164,1160,1162,1166,1167,1168,1169,1163,17]),
  ([(37,false),(9,false),(13,true),(76,true),(232,true),(229,true),(238,true),(236,true),(225,true),(2,false),(44,false)],[359,473,1003,550,368,674,1456,1322,1257,1193,1204,1147,4,492,1171,1172,15,1170,1396]),
  ([(26,false),(48,true),(9,false),(232,true)],[1170,1449]),
  ([(46,false),(13,true),(225,true)],[359,608,1041,4]),
  ([(47,false),(34,true),(37,true),(33,true),(32,true),(230,true),(44,false)],[523,475,586,1034,9])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  ([(35,true),(34,true),(37,true),(9,false),(10,true),(232,true),(229,true),(225,true),(224,true),(22,true),(230,true),(44,false)],[363,359,468,829,1460,1365,1459,473,467,1003,550,523,475,9,1399,374,1007,806,8,11,1045,1366,4]),
  ([(34,true),(37,true),(9,false),(10,true),(232,true),(229,true),(225,true),(224,true),(22,true),(230,true),(44,false)],[359,1365,1459,829,473,468,1460,1461,377,1073,1144,4,11,1366]),
  ([(10,true),(8,true),(76,true),(232,true),(229,true),(238,true),(236,true),(11,true),(225,true),(224,true),(2,false),(230,true),(44,false)],[358,359,556,1365,3,1457,1462,474,1088,4]),
  ([(10,false),(76,true),(232,true),(229,true),(236,true),(225,true),(2,false),(230,true),(44,false)],[523,475,853,1017,1040,1203,1282,1047,1042,1073,1257,1396,1437,9,1007,1052,11,590,1046,15]),
  ([(34,true),(8,false),(13,true),(232,true),(235,true),(237,true),(240,true),(225,true),(2,false),(230,true),(44,false)],[359,365,1029,543,367,1254,501,454,1459,523,475,470,427,1460,9,735,1073,1130,4,1219,1080,1082,1083,1128,1129,11,16,19,487,489,1232,1093,14]),
  ([(8,false),(13,true),(44,false),(232,true),(235,true),(237,true),(240,true),(225,true),(2,false),(230,true)],[359,1465,474,1088,4]),
  ([(11,true),(224,true),(230,true),(44,false),(227,false)],[364,1237,1454,1445,1426,1455,12,269,266,264,265,267,241,258,1395,1464,1365,1463,1466]),
  ([(224,true),(230,true),(227,false),(44,false)],[359,1454,1467,478,953,1037,4]),
  ([(13,true),(50,false),(239,true),(232,true),(229,true),(2,false),(230,true),(225,true),(44,false)],[359,1076,1075,1039,400,399,1003,550,523,475,1459,4,11,474,484,606,1255,1235,1021,1094,9,368,674,602,1322,514,1217,1215,1216,1218,1062,867,18,603,1214]),
  ([(34,true),(26,true),(13,false),(36,true),(35,true),(48,true),(47,true),(232,true),(229,true),(2,false),(230,true),(44,false)],[634,1243,372,1003,550,523,475,618,9,11,368,674,676,1322]),
  ([(230,true),(225,true),(44,false),(227,false)],[1237,364,365,1426,470,427,1445,1468,1246,116,112,119,117,118,120,115,121,12,1395,399,400,1238,411,1075,1076,16,487,1469,452,1245,747,964,610,614,1470,426,440,752,656,951,970,930,590,593,1202,966,15,439,433,480,755,13,14,763]),
  ([(225,true),(44,false),(227,false)],[1237,364,359,358,365,1426,470,427,1471,48,113,246,247,248,249,250,238,12,1395,399,400,1238,411,1039,16,1282,1432,1433,487,1365,1436,1459,4,1396,11,478,1219,1235,590,1366,1202,966,473,1062,3,1232,503,15,971,1212,14]),
  ([(44,false),(227,false)],[1237,1426,1472,178,97,1468]),
  ([(37,false),(26,true),(2,false),(31,true),(25,true),(24,true),(30,true),(229,true)],[368,674,1322]),
  ([(26,true),(2,false),(34,true),(31,true),(25,true),(39,true),(24,true),(33,true),(38,true),(30,true),(36,true),(35,true),(229,true),(230,true)],[363,556,1474,9,381,592,1195,8]),
  ([(26,false),(40,false),(224,true)],[358,1016,925,1200,3,1192]),
  ([(8,false),(2,true),(5,true),(223,true)],[357,496,497,499,2]),
  ([(226,false),(224,true),(230,true),(225,false),(227,false)],[1237,364,358,1473,179,180,181,38,177,12,399,400,947,948,1075,1076,1269,1270,10,466,510,587,591,834,925,1011,1012,1013,1016,1067,1476,1475,1477,1442,3,1387,9,1199,1201,11]),
  ([(40,false),(226,true)],[361,385,569,5]),
  ([(17,false),(39,true),(38,true),(33,true),(36,true),(35,true),(34,true),(224,true),(230,true)],[358,387,687,597,9,454,468,3]),
  ([(39,true),(38,true),(33,true),(36,true),(35,true),(34,true),(2,true),(224,true),(230,true),(225,false),(227,false)],[361,364,1237,1478,1480,5,409,508,1072,12,9,43,1063,1387]),
  ([(18,false),(39,false),(40,true),(225,false),(227,false)],[364,1237,1051,458,423,1473,404,409,567,12,205,211,10,1285]),
  ([(223,true),(17,false),(2,true),(224,true)],[358,357,821,687,641,387,1477,3,507,1252,2]),
  ([(39,false),(2,true),(226,true),(224,true),(225,false),(227,false)],[361,1237,364,1479,837,1051,1482,5,1483,43,42,12,399,400,11]),
  ([(17,false),(2,true),(40,true),(224,true),(225,false),(227,false)],[1237,364,1473,383,1483,43,41,42,12,947,948,1270,10]),
  ([(9,false),(5,true),(223,true),(6,true),(2,true)],[357,507,1252,2]),
  ([(5,true),(38,false),(24,true),(26,true),(229,true),(78,false),(48,false),(223,true),(18,false),(2,true),(224,true)],[358,357,363,460,455,378,553,508,1477,1486,3,549,1044,2,563,564,1098,8]),
  ([(5,false),(11,true),(224,true)],[358,498,561,854,3])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  ([(35,false),(24,true),(26,true),(229,true),(23,true),(22,true),(25,true),(27,true),(31,true),(18,false)],[363,554,526,8]),
  ([(229,true),(2,true),(224,true),(230,true),(225,false),(227,false)],[357,358,361,364,1237,1478,1479,1485,5,409,12,43,553,1488,1477,508,1486,3,756,211,567,1473,205,404,459,1285,10,568,11,1078,932,853,1396,216,408,217,1395,1119,782,15,1044,2,564,563,946,1017,549,1154,640,1484,1487,1481,1489]),
  ([(2,true),(224,true),(230,true),(225,false),(227,false)],[361,364,1237,1478,1479,1485,5,409,12,1490,197]),
  ([(229,false),(2,false),(18,false),(224,true)],[364,360,1237,359,579,6,1473,409,12,756,569,567,464,459,404,197,294,296,298,299,292,69,1282,1285,10,568,1292,11,4,570,782,647,1287,648,739]),
  ([(48,false),(8,false),(13,false),(17,false),(229,true),(22,true),(18,false)],[371,1243,570,704,688,724,649,547,1489,645]),
  ([(17,false),(225,true),(2,false),(18,false),(224,true)],[364,360,359,358,1237,464,1282,1492,556,579,6,409,12,1119,756,567,553,408,386,4,370,538,3,505,814,1313,501,754,1493,11,324,323,1395,15]),
  ([(232,false),(77,true),(78,true),(75,true),(18,false)],[364,360,1237,579,6,409,12,1119,408,324,323,1395,15]),
  ([(13,false),(48,true),(225,true),(2,false),(18,false),(224,true)],[358,363,1494,464,1282,1492,556,756,567,553,370,1243,538,3,505,371,940,537,1495,11,617,618,393,577,397,420,457,8]),
  ([(8,false),(14,false),(48,true),(230,true),(229,true),(2,false),(18,false)],[364,360,1237,1255,579,6,1473,409,12,569,459,404,774,1350,1351,578,73,10]),
  ([(49,false),(9,false),(14,false),(229,true),(22,true)],[363,473,467,1255,802,1043,574,848,1210,8]),
  ([(48,true),(230,true),(225,true),(2,false),(18,false),(224,true)],[364,360,359,358,1237,464,1282,1492,556,579,6,1473,409,12,756,569,567,553,459,404,1496,4,1497,3,515,485,1498,11,324,312,323,322,76,1292,10,1290]),
  ([(26,true),(70,true),(236,true),(235,true),(9,false),(38,false),(65,true),(25,true),(48,false),(229,true),(2,false),(18,false)],[363,365,842,1104,850,790,460,455,378,1123,782,500,556,1119,557,408,1153,8,15,1261,480,14]),
  ([(14,false),(48,false),(230,true),(10,true),(2,false),(18,false),(224,true)],[364,360,358,1237,1007,571,1492,579,6,1473,409,12,569,553,459,404,474,484,606,1255,1219,1080,1057,1072,9,790,1058,1349,3,515,1056,485,16,330,331,316,10,490,1151,1150,1500,1152,1145,1146,1148,1149,1]),
  ([(237,false),(45,false),(99,true),(94,true),(8,false),(35,false),(13,false),(96,true),(95,true),(2,false),(18,false)],[364,360,1237,1253,942,983,531,941,579,6,409,12,336,334,18,943,945,944,21]),
  ([(45,false),(230,true),(225,true),(2,false),(18,false),(224,true)],[364,360,359,358,1237,464,1282,553,1499,1501,4,370,3,724,547,375,704,556,555,1243,1492,1489,532,533,540,539,1494,940,983,738,737,1123,782,531,941,579,6,409,12,1119,408,942,1253,1502,1395,16,1293,15,700,332,18,945,944,21]),
  ([(230,true),(225,true),(2,false),(18,false),(224,true)],[364,360,359,358,1237,1494,464,1282,579,6,1473,409,12,1119,569,553,459,408,404,1499,571,782,1123,1501,4,370,3,940,1503,10,316,315,1395,15]),
  ([(225,true),(2,false),(18,false),(224,true)],[364,360,1237,359,358,365,363,1492,500,556,579,6,1473,409,12,1119,756,569,567,557,553,464,459,408,404,1282,1494,1504,71,302,303,305,306,307,1285,1396,1395,10,490,491,568,640,1025,1154,11,570,782,1287,15,4,480,1255,1151,774,513,3,14,467,473,1231,519,518,8]),
  ([(224,true),(8,true),(2,false),(18,false)],[364,360,1237,358,365,363,500,556,579,6,1473,409,12,1119,756,569,567,557,553,459,408,404,1492,1505,205,216,215,217,211,1395,1285,1396,10,490,491,568,640,1025,1154,11,570,782,15,480,1047,3,467,473,469,1028,1231,14,519,518,8]),
  ([(14,false),(224,false),(2,false),(18,false)],[1237,360,364,365,363,567,756,409,12,579,6,149,1396,156,1395,408,155,1119,1473,147,404,459,569,1285,10,568,11,782,15,480,1154,1025,946,640,491,490,423,144,137,154,500,556,557,474,484,606,1255,1080,1151,1072,513,9,14,378,790,1104,519,518,8]),
  ([(224,false),(2,false),(18,false)],[364,360,1237,556,579,6,1473,409,12,1119,756,569,567,459,408,404,149,155,156,137,147,1285,1396,1395,10,568,640,1154,11,782,15,1507,1385,1243,704,724,555,1489,548]),
  ([(2,false),(18,false)],[364,360,1237,365,579,6,1473,409,12,1119,756,569,567,557,459,408,404,500,976,1508,1505,1506,1482,205,216,215,217,219,199,211,454,501,1395,1285,1396,10,490,491,568,946,1025,774,1023,11,482,546,1120,782,15,480,502,548,14,9,1122,1121,19]),
  ([(8,false),(18,false)],[364,360,1237,359,365,1509,579,6,1473,409,12,1119,756,569,567,557,464,459,408,404,498,434,1477,43,73,76,80,81,82,83,84,1285,1396,1395,10,490,491,568,1025,775,774,11,449,482,1255,782,4,15,452,1245,747,724,439,433,755,480,758,753,938,939,14,418,900,13,438,610,751,1256,759,16,21,635]),
  ([(25,false),(9,true),(45,false),(18,false)],[364,360,358,357,1237,1510,1509,579,6,409,12,553,508,549,1095,637,908,3,2,28]),
  ([(223,false),(9,true),(18,false)],[364,360,1237,358,1510,579,6,409,12,553,464,43,28,1282,3]),
  ([(224,true),(9,true),(18,false)],[364,360,358,1237,1510,1509,579,6,409,12,553,464,3,1282,199,1491]),
  ([(35,false),(48,false),(45,false),(18,false)],[364,360,1237,357,1154,640,1509,579,6,409,12,508,464,377,554,1144,1080,1511,1512,1513,103,137,1385,1432,1243,619,2,1091,1342,512]),
  ([(3,false),(224,false),(48,false),(45,false),(18,false)],[1237,360,364,1514,1072,409,12,579,6,144,724,1385,484,946,423,606,474,9,378,137,1154,640,490,1258,826,1059,1337]),
  ([(224,false),(48,false),(45,false),(18,false)],[364,360,1237,357,363,1514,724,1072,1154,946,640,423,1509,579,6,409,12,508,464,28,103,137,144,1385,1432,474,484,606,1255,9,378,1515,2,563,564,800,1098,1100,8])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  ([(29,false),(48,false),(45,false),(18,false)],[359,1237,360,364,365,1514,1072,409,12,579,6,1509,508,553,1516,1488,1513,1486,71,829,946,423,468,464,724,43,4,474,9,850,1024,782,408,82,1119,83,1395,15,480,81,1025,491,490,557,1261,1190,14]),
  ([(68,false),(60,true),(63,true),(186,false),(26,false),(38,false),(54,true),(234,true),(9,false),(18,false)],[1252,1181,1184,1183,817,1001,805,416,1186,1189,13]),
  ([(48,false),(45,false),(18,false)],[364,360,1237,359,363,365,1154,1025,1024,946,640,491,490,423,1509,579,6,409,12,1119,557,553,508,464,408,570,782,1514,1072,724,1516,1488,1513,465,467,468,473,829,1252,469,1486,1231,43,69,80,81,82,83,71,4,1395,474,476,15,9,480,805,850,1001,1058,1517,8,817,1152,1183,1184,1181,1185,566,16,1191,1518,14,418,667,1182,13]),
  ([(232,false),(18,false)],[364,360,1237,1509,579,6,409,12,508,464,211,149,76,1432,1513,1486]),
  ([(231,false),(18,false)],[364,360,1237,1509,579,6,409,12,508,464,205,147,73,1432,1513,1486]),
  ([(18,false)],[360,404,459,567,569,579,756,6,1473,1520,1285,1521,10,568,1519,11]),
  ([(48,true),(45,false),(76,true),(232,true),(229,true),(236,true),(235,true),(14,false),(46,true),(2,false),(9,false)],[363,365,1260,903,1231,1154,1024,640,490,465,1498,1219,1255,1028,842,473,467,11,1458,589,961,1031,1033,8,1032,875,14,15,480]),
  ([(26,true),(48,false),(45,false),(76,true),(230,true),(229,true),(236,true),(235,true),(14,false),(2,false),(9,false)],[363,365,1144,1006,782,1260,903,1231,1154,1024,946,640,490,423,1219,1255,474,1028,842,829,473,467,465,8,1475,1107,875,1108,1109,14,15,480]),
  ([(78,false),(26,false),(35,true),(45,false),(230,true),(235,true),(65,true),(34,true),(2,false),(9,false)],[365,519,517,946,490,423,1028,842,829,468,480,1155,14,9,1157]),
  ([(45,false),(76,true),(232,true),(230,true),(229,true),(236,true),(235,true),(14,false),(46,true),(2,false),(9,false)],[1219,474,829,468,423,946,1024,1151,1523,782,1006,1144,1524,1525,15,1156,1158,9]),
  ([(48,false),(45,true),(231,true),(14,false),(44,true),(40,true)],[607,571,1071,10]),
  ([(14,false),(46,true),(233,false),(227,false),(2,false),(9,false)],[1522,361,1237,1473,925,465,386,607,5,266,264,265,241,247,253,258,1395,1498,1526,1527,11,369,585,10]),
  ([(225,true),(233,false),(227,false),(2,false),(9,false)],[359,1522,361,1237,363,1473,925,829,473,468,467,465,370,1459,1528,4,390,1042,1073,1074,1086,1088,1257,5,241,247,253,258,1285,10,423,568,640,946,1154,469,11,1110,8,378,541,9]),
  ([(48,false),(45,false),(17,false),(230,true),(229,true),(235,true),(2,false),(224,true),(9,false)],[365,363,469,643,830,1154,946,640,423,998,820,1244,831,1028,842,829,473,467,465,1019,1144,14,1480,519,594,8,541]),
  ([(47,false),(68,true),(72,true),(70,true),(65,true),(235,true),(2,false),(9,false)],[365,1028,842,1031,1033,14]),
  ([(42,false),(68,true),(72,true),(70,true),(65,true),(235,true),(69,true),(2,false),(64,true)],[365,403,1002,14]),
  ([(233,false),(227,false),(2,false),(224,true),(9,false)],[1237,1522,361,1473,1028,925,842,1529,181,205,215,197,199,211,5,383,398,831,1244,820,998,1531,1285,1532,10,568,1530,11]),
  ([(223,true),(2,true),(3,true),(6,true),(5,true),(4,true)],[357,2]),
  ([(10,true),(9,true),(11,true),(8,true),(224,true)],[358,3]),
  ([(14,true),(225,true),(13,true),(15,true)],[359,4]),
  ([(17,true),(226,true)],[361,1522,5]),
  ([(227,true),(20,true)],[360,6]),
  ([(29,true),(25,true),(26,true),(31,true),(24,true),(27,true),(23,true),(30,true),(22,true),(229,true)],[363,8]),
  ([(233,true),(50,true)],[364,12]),
  ([(67,true),(66,true),(235,true),(70,true),(72,true),(65,true),(69,true),(68,true),(64,true)],[365,14]),
  ([(121,true),(123,true),(122,true),(124,true),(125,true),(126,true)],[1373,22]),
  ([(223,false),(224,false),(226,false),(233,false)],[1237,25]),
  ([(231,false),(224,false),(227,false),(223,false)],[1237,26])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  ([(232,false),(224,false),(223,false),(227,false)],[1237,27]),
  ([(223,false),(224,false),(233,false),(227,false)],[1237,28]),
  ([(231,false),(223,false),(224,false),(233,false)],[1237,34]),
  ([(232,false),(223,false),(233,false),(224,false)],[1237,35]),
  ([(237,false),(223,false),(233,false),(224,false)],[1237,36]),
  ([(223,false),(226,false),(225,false),(233,false)],[1237,39]),
  ([(231,false),(225,false),(223,false),(233,false)],[1237,44]),
  ([(232,false),(223,false),(225,false),(233,false)],[1237,45]),
  ([(237,false),(223,false),(225,false),(233,false)],[1237,46]),
  ([(231,false),(226,false),(227,false),(223,false)],[1237,49]),
  ([(232,false),(226,false),(227,false),(223,false)],[1237,50]),
  ([(223,false),(226,false),(227,false),(233,false)],[1237,51]),
  ([(223,false),(229,false),(226,false),(233,false)],[1237,57]),
  ([(223,false),(226,false),(230,false),(233,false)],[1237,58]),
  ([(231,false),(226,false),(223,false),(233,false)],[1237,59]),
  ([(232,false),(226,false),(223,false),(233,false)],[1237,60]),
  ([(234,false),(223,false),(233,false),(226,false)],[1237,61]),
  ([(235,false),(223,false),(233,false),(226,false)],[1237,62]),
  ([(223,false),(236,false),(233,false),(226,false)],[1237,63]),
  ([(223,false),(237,false),(233,false),(226,false)],[1237,64]),
  ([(239,false),(223,false),(233,false),(226,false)],[1237,65]),
  ([(231,false),(223,false),(227,false),(229,false)],[1237,68]),
  ([(223,false),(229,false),(227,false),(233,false)],[1237,69]),
  ([(232,false),(223,false),(227,false),(230,false)],[1237,70]),
  ([(223,false),(230,false),(227,false),(233,false)],[1237,71]),
  ([(231,false),(232,false),(227,false),(223,false)],[1237,72]),
  ([(231,false),(223,false),(227,false),(233,false)],[1237,73]),
  ([(232,false),(223,false),(227,false),(233,false)],[1237,76])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  ([(234,false),(232,false),(227,false),(223,false)],[1237,77]),
  ([(236,false),(232,false),(227,false),(223,false)],[1237,78]),
  ([(237,false),(232,false),(227,false),(223,false)],[1237,79]),
  ([(234,false),(223,false),(233,false),(227,false)],[1237,80]),
  ([(235,false),(223,false),(233,false),(227,false)],[1237,81]),
  ([(236,false),(223,false),(233,false),(227,false)],[1237,82]),
  ([(237,false),(223,false),(233,false),(227,false)],[1237,83]),
  ([(231,false),(232,false),(223,false),(233,false)],[1237,90]),
  ([(237,false),(231,false),(233,false),(223,false)],[1237,91]),
  ([(237,false),(232,false),(233,false),(223,false)],[1237,93]),
  ([(234,false),(237,false),(233,false),(223,false)],[1237,94]),
  ([(235,false),(237,false),(233,false),(223,false)],[1237,95]),
  ([(236,false),(237,false),(233,false),(223,false)],[1237,96]),
  ([(224,false),(226,false),(225,false),(227,false)],[1237,97]),
  ([(232,false),(224,false),(225,false),(226,false)],[1237,98]),
  ([(224,false),(225,false),(226,false),(233,false)],[1237,99]),
  ([(231,false),(224,false),(225,false),(227,false)],[1237,101]),
  ([(232,false),(224,false),(225,false),(227,false)],[1237,102]),
  ([(224,false),(225,false),(227,false),(233,false)],[1237,103]),
  ([(231,false),(225,false),(224,false),(233,false)],[1237,107]),
  ([(232,false),(224,false),(233,false),(225,false)],[1237,108]),
  ([(237,false),(224,false),(225,false),(233,false)],[1237,109]),
  ([(224,false),(226,false),(227,false),(231,false)],[1237,114]),
  ([(232,false),(224,false),(227,false),(226,false)],[1237,115]),
  ([(224,false),(226,false),(227,false),(233,false)],[1237,116]),
  ([(224,false),(229,false),(226,false),(233,false)],[1237,124]),
  ([(230,false),(224,false),(226,false),(233,false)],[1237,125]),
  ([(224,false),(226,false),(231,false),(233,false)],[1237,126])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  ([(232,false),(224,false),(226,false),(233,false)],[1237,127]),
  ([(234,false),(224,false),(233,false),(226,false)],[1237,128]),
  ([(235,false),(224,false),(233,false),(226,false)],[1237,129]),
  ([(236,false),(224,false),(233,false),(226,false)],[1237,130]),
  ([(237,false),(224,false),(233,false),(226,false)],[1237,131]),
  ([(241,false),(224,false),(233,false),(226,false)],[1237,132]),
  ([(242,false),(224,false),(233,false),(226,false)],[1237,133]),
  ([(231,false),(229,false),(227,false),(224,false)],[1237,135]),
  ([(229,false),(232,false),(227,false),(224,false)],[1237,136]),
  ([(229,false),(224,false),(227,false),(233,false)],[1237,137]),
  ([(231,false),(232,false),(224,false),(227,false)],[1237,146]),
  ([(231,false),(224,false),(227,false),(233,false)],[1237,147]),
  ([(232,false),(224,false),(227,false),(233,false)],[1237,149]),
  ([(232,false),(237,false),(227,false),(224,false)],[1237,151]),
  ([(237,false),(224,false),(233,false),(227,false)],[1237,156]),
  ([(231,false),(229,false),(224,false),(233,false)],[1237,163]),
  ([(232,false),(229,false),(233,false),(224,false)],[1237,164]),
  ([(237,false),(229,false),(233,false),(224,false)],[1237,165]),
  ([(232,false),(224,false),(230,false),(233,false)],[1237,167]),
  ([(231,false),(232,false),(224,false),(233,false)],[1237,168]),
  ([(237,false),(231,false),(233,false),(224,false)],[1237,169]),
  ([(237,false),(232,false),(233,false),(224,false)],[1237,171]),
  ([(235,false),(237,false),(233,false),(224,false)],[1237,173]),
  ([(237,false),(239,false),(233,false),(224,false)],[1237,174]),
  ([(237,false),(240,false),(233,false),(224,false)],[1237,175]),
  ([(230,false),(226,false),(227,false),(225,false)],[1237,178]),
  ([(231,false),(226,false),(227,false),(225,false)],[1237,179]),
  ([(226,false),(225,false),(227,false),(233,false)],[1237,181])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  ([(229,false),(226,false),(233,false),(225,false)],[1237,187]),
  ([(230,false),(225,false),(226,false),(233,false)],[1237,188]),
  ([(231,false),(226,false),(225,false),(233,false)],[1237,189]),
  ([(232,false),(226,false),(225,false),(233,false)],[1237,190]),
  ([(237,false),(226,false),(225,false),(233,false)],[1237,191]),
  ([(240,false),(226,false),(225,false),(233,false)],[1237,192]),
  ([(231,false),(229,false),(227,false),(225,false)],[1237,195]),
  ([(229,false),(225,false),(227,false),(233,false)],[1237,197]),
  ([(231,false),(230,false),(227,false),(225,false)],[1237,198]),
  ([(230,false),(225,false),(227,false),(233,false)],[1237,199]),
  ([(232,false),(231,false),(227,false),(225,false)],[1237,204]),
  ([(231,false),(225,false),(227,false),(233,false)],[1237,205]),
  ([(235,false),(231,false),(227,false),(225,false)],[1237,206]),
  ([(236,false),(231,false),(227,false),(225,false)],[1237,207]),
  ([(231,false),(237,false),(227,false),(225,false)],[1237,208]),
  ([(232,false),(225,false),(227,false),(233,false)],[1237,211]),
  ([(232,false),(237,false),(227,false),(225,false)],[1237,212]),
  ([(235,false),(225,false),(233,false),(227,false)],[1237,215]),
  ([(236,false),(225,false),(233,false),(227,false)],[1237,216]),
  ([(237,false),(225,false),(233,false),(227,false)],[1237,217]),
  ([(231,false),(229,false),(225,false),(233,false)],[1237,224]),
  ([(237,false),(229,false),(233,false),(225,false)],[1237,225]),
  ([(235,false),(230,false),(233,false),(225,false)],[1237,226]),
  ([(237,false),(230,false),(233,false),(225,false)],[1237,227]),
  ([(232,false),(231,false),(225,false),(233,false)],[1237,228]),
  ([(237,false),(231,false),(233,false),(225,false)],[1237,229]),
  ([(240,false),(231,false),(233,false),(225,false)],[1237,230]),
  ([(237,false),(232,false),(233,false),(225,false)],[1237,232])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  ([(240,false),(232,false),(233,false),(225,false)],[1237,233]),
  ([(235,false),(237,false),(233,false),(225,false)],[1237,236]),
  ([(231,false),(229,false),(226,false),(227,false)],[1237,239]),
  ([(232,false),(226,false),(229,false),(227,false)],[1237,240]),
  ([(229,false),(226,false),(227,false),(233,false)],[1237,241]),
  ([(231,false),(226,false),(230,false),(227,false)],[1237,245]),
  ([(232,false),(226,false),(230,false),(227,false)],[1237,246]),
  ([(230,false),(226,false),(227,false),(233,false)],[1237,247]),
  ([(232,false),(231,false),(226,false),(227,false)],[1237,252]),
  ([(231,false),(226,false),(227,false),(233,false)],[1237,253]),
  ([(231,false),(226,false),(236,false),(227,false)],[1237,254]),
  ([(231,false),(226,false),(237,false),(227,false)],[1237,255]),
  ([(232,false),(226,false),(227,false),(233,false)],[1237,258]),
  ([(235,false),(232,false),(226,false),(227,false)],[1237,259]),
  ([(236,false),(232,false),(226,false),(227,false)],[1237,260]),
  ([(232,false),(237,false),(226,false),(227,false)],[1237,261]),
  ([(235,false),(226,false),(227,false),(233,false)],[1237,264]),
  ([(236,false),(226,false),(227,false),(233,false)],[1237,265]),
  ([(237,false),(226,false),(227,false),(233,false)],[1237,266]),
  ([(239,false),(226,false),(227,false),(233,false)],[1237,268]),
  ([(240,false),(226,false),(233,false),(227,false)],[1237,269]),
  ([(231,false),(229,false),(226,false),(233,false)],[1237,273]),
  ([(232,false),(229,false),(226,false),(233,false)],[1237,274]),
  ([(231,false),(230,false),(226,false),(233,false)],[1237,276]),
  ([(232,false),(230,false),(226,false),(233,false)],[1237,277]),
  ([(240,false),(230,false),(233,false),(226,false)],[1237,278]),
  ([(242,false),(230,false),(233,false),(226,false)],[1237,279]),
  ([(232,false),(231,false),(226,false),(233,false)],[1237,281])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  ([(235,false),(231,false),(233,false),(226,false)],[1237,282]),
  ([(226,false),(237,false),(233,false),(231,false)],[1237,283]),
  ([(240,false),(231,false),(233,false),(226,false)],[1237,284]),
  ([(242,false),(226,false),(233,false),(231,false)],[1237,285]),
  ([(236,false),(232,false),(233,false),(226,false)],[1237,287]),
  ([(237,false),(232,false),(233,false),(226,false)],[1237,288]),
  ([(231,false),(232,false),(227,false),(229,false)],[1237,293]),
  ([(231,false),(229,false),(227,false),(233,false)],[1237,294]),
  ([(231,false),(237,false),(227,false),(229,false)],[1237,295]),
  ([(232,false),(229,false),(227,false),(233,false)],[1237,296]),
  ([(235,false),(229,false),(233,false),(227,false)],[1237,297]),
  ([(231,false),(232,false),(227,false),(230,false)],[1237,301]),
  ([(231,false),(230,false),(227,false),(233,false)],[1237,302]),
  ([(232,false),(230,false),(227,false),(233,false)],[1237,303]),
  ([(232,false),(231,false),(227,false),(233,false)],[1237,312]),
  ([(232,false),(231,false),(227,false),(237,false)],[1237,313]),
  ([(235,false),(231,false),(233,false),(227,false)],[1237,314]),
  ([(231,false),(237,false),(233,false),(227,false)],[1237,316]),
  ([(240,false),(231,false),(233,false),(227,false)],[1237,318]),
  ([(235,false),(232,false),(233,false),(227,false)],[1237,322]),
  ([(232,false),(237,false),(233,false),(227,false)],[1237,324]),
  ([(239,false),(232,false),(233,false),(227,false)],[1237,325]),
  ([(240,false),(232,false),(233,false),(227,false)],[1237,326]),
  ([(235,false),(237,false),(227,false),(232,false)],[1237,327]),
  ([(235,false),(237,false),(233,false),(227,false)],[1237,330]),
  ([(239,false),(237,false),(233,false),(227,false)],[1237,334]),
  ([(240,false),(237,false),(233,false),(227,false)],[1237,335]),
  ([(231,false),(232,false),(229,false),(233,false)],[1237,342])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  ([(231,false),(237,false),(233,false),(229,false)],[1237,343]),
  ([(231,false),(242,false),(233,false),(229,false)],[1237,344]),
  ([(232,false),(231,false),(230,false),(233,false)],[1237,345]),
  ([(237,false),(232,false),(233,false),(230,false)],[1237,346]),
  ([(231,false),(232,false),(233,false),(237,false)],[1237,347]),
  ([(237,false),(242,false),(233,false),(231,false)],[1237,349]),
  ([(235,false),(237,false),(233,false),(232,false)],[1237,351]),
  ([(237,false),(242,false),(233,false),(232,false)],[1237,352]),
  ([(235,false),(237,false),(233,false),(242,false)],[1237,354]),
  ([(45,false),(17,false),(225,false),(50,false),(227,false),(2,false)],[411,1238,1270,1236,1645,16]),
  ([(17,false),(225,false),(50,false),(227,false),(2,false),(9,false)],[948,947,400,399,1473,1028,925,842,383,398,831,1244,820,998,1054,1722,10,1643,1642,1639,1395,1396,11,590,1641,1202,1541,407,406,15]),
  ([(225,false),(227,false),(2,false),(224,true),(9,false)],[1533,1540,1723,1537,1626,1478]),
  ([(231,false),(14,false),(46,true),(48,true),(47,true),(227,false),(9,false)],[386,1537,465,1665,1659,11,1498]),
  ([(38,false),(75,true),(66,true),(29,false),(76,true),(236,true),(235,true),(45,false),(14,false),(50,false),(2,false),(9,false)],[1151,1024,490,1219,1028,842,1099,1233,1234,15,480,406,1541]),
  ([(227,false),(2,false),(224,true),(9,false)],[925,829,473,467,465,370,1473,1533,1540,399,400,1238,411,947,948,1039,1075,1076,1724,1459,1536,386,474,607,1255,1260,1235,1537,1725,10,423,640,1154,1270,903,1670,1671,1660,1672,1231,1395,16,1539,402,495,1726,1663,1475]),
  ([(45,false),(14,false),(20,false),(2,false),(9,false)],[386,1537,1260,511,1255,474,391,1540,779,778,599,829,473,467,465,423,568,640,946,1024,1154,903,780,905,11,1231,405,519,1689,1690,1679,1681,1539,1395,875,15,488,843,1475]),
  ([(37,false),(26,true),(229,true),(25,true),(2,false),(24,true)],[368,541,559,674,1322]),
  ([(39,false),(26,true),(232,false),(45,true),(14,false),(20,false),(9,false)],[391,1540,386,1537,1679,1684,1255,607,925,473,467,465,379,419,523,575,605,1539,10,873]),
  ([(36,false),(231,true),(45,true),(41,true),(20,false),(40,true)],[456,582,799,10]),
  ([(35,false),(26,true),(229,true),(231,true),(45,true),(25,true),(41,true),(20,false),(9,false)],[925,473,467,465,375,583,395,600,787,10,1539,874]),
  ([(26,true),(232,false),(14,false),(20,false),(2,false),(9,false)],[925,607,1728,391,1540,386,1537,1684,1731,1681,1679,1255,474,829,473,468,467,465,1729,1730,1732,9,378,455,460,475,596,1539,10,874]),
  ([(232,false),(14,false),(20,false),(2,false),(9,false)],[1728,386,1537,607,391,1540,925,1684,1733,816,572,824,10]),
  ([(231,false),(14,false),(20,false),(2,false),(9,false)],[1734,386,1537,1219,1255,474,391,1540,832,789,791,779,599,1028,842,829,473,467,465,370,1685,1687,1678,1680,1498,11,1007,1144,788,839,647,813,856,812,888,707,19,833,480,1541,519,844,1539,1475,419]),
  ([(14,false),(2,false),(224,true),(9,false)],[1727,1538,391,1540,779,599,1246,925,473,465,366,386,509,1537,1734,1285,1735,1339,11,1333,861,1345]),
  ([(48,true),(230,true),(240,true),(229,true),(44,false),(232,true),(20,false),(2,false),(9,false)],[824,799,600,1003,550,523,475,789,786,779,599,829,473,468,11,1451,801,1208,1475,9,19,481,833]),
  ([(226,false),(44,false),(232,true),(225,false),(20,false),(2,false),(9,false)],[824,668,1003,550,391,1540,473,467,465,1629,1634,1630,1737,1106,839,1539]),
  ([(44,false),(232,true),(225,false),(20,false),(2,false),(9,false)],[391,1540,832,791,777,1028,842,860,1002,1738,1537,831,1244,820,1250,974,1541,16,1658]),
  ([(17,false),(232,true),(2,false),(224,true),(9,false)],[1727,1538,580,370,1736,1536,1739,862,779,599,1285,391,1540,832,777,925,383,1250,974,16,1658,1650,1652,1654,1333,10,11,1530])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  ([(45,false),(78,false),(34,true),(38,true),(35,true),(36,true),(230,true),(2,false),(9,false)],[829,468,423,1155,9]),
  ([(232,true),(2,false),(224,true),(9,false)],[1727,1538,580,370,1736,1536,391,1540,789,779,777,599,515,925,829,473,468,1285,1739,862,1740,1537,1631,1629,1633,1634,1630,1333,471,11,1007,1144,788,839,647,813,698,812,888,707,16,19,931,833,1741,10,458,9,541,674,838,1322]),
  ([(2,false),(224,true),(9,false)],[370,1727,1538,391,580,777,832,1540,1736,1536,1742,1632,1656,1537,1250,974,16]),
  ([(225,false),(20,false),(223,false),(40,true)],[391,1540,779,777,599,1551,1550,1552,1553,1537,1285,1250,16,974,403,1019,860,11,1333]),
  ([(20,false),(223,false),(9,false)],[925,465,370,391,580,599,779,1540,1744,1536,386,1537,1559,1560,1557,1285,1498,1339,11]),
  ([(226,false),(227,false),(223,false),(40,true)],[1473,1556,1554,1555,1540,1269,1270,947,948,10]),
  ([(224,true),(9,false)],[1081,925,561,370,1743,1486,1745,1538,1746,1537,386,390,1536,1485]),
  ([(223,false),(9,false)],[1747,925,1745,1538,1473,1544,1546,1545,1540,1269,1270,947,948,10]),
  ([(231,false),(50,false),(227,false),(9,false)],[1039,400,399,1747,370,1589,1459,1536,1725]),
  ([(41,false),(50,false),(9,false)],[1039,1747,370,383,607,1269,1537,1536,1587]),
  ([(50,false),(227,false),(9,false)],[1473,1081,561,1748,1486,1747,925,1238,411,947,948,1749,1750,10,1270,1614,1596,16,1537,1236]),
  ([(227,false),(9,false)],[1081,561,1748,1486,1747,1751,1540,1591,1529]),
  ([(14,false),(9,false)],[1752,1538,391,1540,779,599,1081,561,1748,1486,1747,925,465,386,1734,1735,1537,1285,1598,1339,1498,11]),
  ([(9,false)],[370,561,1081,1747,1748,1486,1752,1538,391,580,777,832,1540,1753,1536,1588,1594,1537,1250,974,16]),
  ([(225,false),(20,false),(233,false),(224,false)],[779,777,599,1592,1588,1593,1594,1479,1537,1285,1250,16,974,403,1019,860,11,1333]),
  ([(49,false),(229,true),(235,true),(240,true),(239,true),(13,false),(226,true),(43,true),(231,true),(2,false),(40,true),(20,false)],[1333,1377]),
  ([(226,true),(232,true),(43,true),(231,true),(2,false),(20,false),(233,false),(224,false)],[791,580,1755,1268,779,777,599,1537,386,831,1244,820,1250,1536,623,1332,974,16,1624,1625,1623,1618,1756,11,788,724,647,849,711,1541]),
  ([(48,false),(241,true),(229,true),(223,true),(237,true),(236,true),(235,true),(234,true),(232,true),(43,true),(231,true),(2,false),(225,true),(20,false)],[580,1268,777,1339,788,1536,647,1338,698,1250,16]),
  ([(232,true),(43,true),(231,true),(2,false),(20,false),(233,false),(224,false)],[1246,580,1755,1268,779,777,599,1757,1602,1603,1604,1605,1543,1607,1598,1599,1606,1758,11,568,837,1251,1333,861,1731,475,860,600,16,403,1335,1536,474,484,606,9,1340,602]),
  ([(43,true),(231,true),(2,false),(20,false),(233,false),(224,false)],[580,1755,1268,777,599,1759,1601,1622,1537,383,386,1250,1536,16,1065,698,974,760,629,403,1019,1329,860,10]),
  ([(43,false),(2,false),(20,false),(233,false),(224,false)],[1755,779,777,599,580,456,578,1285,1601,1622,1619,1617,1537,386,1250,1536,16,372,634,685,440,698,974,597,629,968,9,725,1330]),
  ([(2,false),(20,false),(233,false),(224,false)],[1755,779,777,599,580,1761,1760,1620,1616,1621,1600,1537,386,1250,1536,16,1243,974,968,1019,517,725,11,995,617,618,393,1474,594]),
  ([(231,false),(20,false),(233,false),(224,false)],[1762,580,1755,1432,835,779,777,599,1620,1547,1616,1621,1600,1537,386,1250,1536,16,1243,619,1256,718,974,1534,1173,1019,804,11,645,617,618,420,594,767,1342]),
  ([(49,false),(3,false),(229,true),(13,false),(17,false),(43,true),(231,true),(40,true),(20,false)],[1243,1333,617,618,396,550,668,824,677,1060,1337]),
  ([(17,false),(232,true),(20,false),(233,false),(224,false)],[779,599,1285,1763,1762,580,1755,1432,1268,835,777,383,386,1250,1536,1243,619,1332,974,16,1549,1618,1534,1764,11,1303,782,783,704,724,10,858,375,395,787,637,1334]),
  ([(232,true),(20,false),(233,false),(224,false)],[1763,1762,580,1755,1432,1268,835,779,599,1285,1765,1537,1602,1603,1604,1605,1543,1598,1599,1606,1338,1536,474,607,1255,1339,11,568,1333,1731,550,1003,1341,600,668,824,1388,368,1342,1415,1534]),
  ([(20,false),(233,false),(224,false)],[580,599,777,835,1755,1268,1432,1762,1763,1766,1601,1622,1619,1617,1548,1537,1387,383,386,1250,1536,16,372,1243,619,1065,1256,718,698,974,1534,804,1173,760,629,403,1019,645,1329,860,10,578,440,597,9,379,419,811,825,1334]),
  ([(49,true),(47,true),(3,false),(13,false),(17,false),(40,true),(231,true),(229,true),(232,true),(44,true)],[398,1285,681,624,1243,383,11,1303,704,724,10,375,640,422,637,639,1539])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  ([(49,false),(3,false),(13,false),(17,false),(229,true)],[681,624,1243,617,618,393,396,420,424,594,1539,541]),
  ([(3,false),(13,false),(17,false),(40,true),(231,true),(229,true),(232,true),(44,true)],[1243,398,383,624,681,1769,1303,1768,369,388,389,10,640,422,637,639,1539]),
  ([(47,false),(2,false),(13,false),(17,false),(40,true),(231,true),(229,true),(237,true),(44,true)],[556,1243,383,369,585,388,389,10,640,739,422,648,647,1306,642,644,645,1539]),
  ([(25,true),(27,true),(30,true),(31,true),(26,true),(43,true),(2,false),(13,false),(17,false),(40,true),(231,true),(229,true),(232,true),(44,true)],[556,1243,398,383,643,1729,1539,594,1104,618,651,1303,647,10,648,739]),
  ([(25,false),(47,true),(2,false),(13,false),(17,false),(40,true),(231,true),(237,true),(232,true),(44,true)],[398,1285,383,393,645,1303,11,10,739,648,647,644,1305]),
  ([(26,true),(25,true),(43,true),(2,false),(13,false),(17,false),(40,true),(231,true),(229,true),(232,true),(44,true)],[1243,398,383,1729,594,618,1303,10,640,1154,422,1772]),
  ([(233,false),(224,false)],[1767,1538,1473,1546,1613,1591,1615,1610,1612,1597,1479,1537,386,390,398,641,821,1536,619,1770,1534,1771,1285,1773,1774,424,704,618,11]),
  ([(17,false),(231,true),(225,true),(224,false)],[1775,1540,1039,1432,1268,1433,391,1538,1473,948,947,411,1238,383,386,733,10,1536,490,640,1154,1270,422,1243,619,795,1545,1609,1614,1337,16,1534,1236]),
  ([(231,true),(225,true),(224,false)],[1775,1540,1039,1268,391,1538,1473,948,947,1776,1537,1596,1269,1270,10]),
  ([(225,true),(224,false)],[1775,1540,391,1538,1039,400,399,1433,1432,1777,1611,1608,1544,1595,1537,386,398,733,1536,11,1243,619,617,618,393,396,1769,420,594,1534,541,1322]),
  ([(224,false)],[1775,1540,391,947,948,1538,1473,1778,1586,1590,1589,1479,1269,1270,10]),
  ([(50,false),(227,false),(226,true),(231,true),(225,false)],[1779,1537,1479,1485,1473,383,947,948,1722,10]),
  ([(42,false),(232,true),(229,true),(24,true),(17,false)],[1754,1779,687,387,1535,373,371,398,585,638,816,794,11,384,808,479,807,649,1539]),
  ([(47,true),(45,false),(232,true),(237,true),(235,true),(236,true),(2,false),(44,true),(226,true),(231,true)],[1754,1779,1537,687,387,1535,774,482,1024,568,491,1395,998,820,1244,831,398,1479,11,1773,782,1006,1019,819,15,1541,1118]),
  ([(45,false),(232,true),(230,true),(229,true),(237,true),(235,true),(236,true),(2,false),(44,true),(226,true),(231,true)],[1754,1779,1537,687,387,1535,501,1479,423,946,774,1023,546,645,649,1782,586,1771,1480,812]),
  ([(232,true),(230,true),(229,true),(237,true),(235,true),(236,true),(2,false),(44,true),(226,true),(231,true)],[1754,1779,1537,687,387,1535,815,398,383,1479,1781,1783,10,369,1285]),
  ([(227,false),(226,true),(231,true),(225,false)],[1779,1537,1479,1473,1485,1780,1540,1647,1646,1648,1636,1638,1784,1644]),
  ([(232,false),(44,true),(226,true),(231,true),(225,false)],[1754,1779,1785,1538,1537,1479,1744,1483,789,391,1540,1250,777,687,387,1535,1656,1657,16,1298,1026,1027,819,19,833]),
  ([(44,true),(226,true),(231,true),(225,false)],[1754,1779,1537,1479,1785,1538,1744,1483,998,820,1244,391,1540,1250,777,599,687,387,1535,831,398,383,862,1786,1285,10,1333,491,774,11,645,482,1019,649,974,711,16,1541,1658]),
  ([(226,true),(231,true),(225,false)],[1754,1779,1479,1537,387,687,831,1535,1785,1538,391,1744,1540,1483,1244,820,998,1787,427,470,860,600,799,1425,1532,1651]),
  ([(44,false),(17,false),(226,false),(225,false)],[1754,1779,687,387,1535,385,1473,1538,391,1744,600,799,1540,1483,1630,1425]),
  ([(233,false),(17,false),(231,true),(225,false)],[1754,1779,1788,1789,687,387,1535,1628,1550,1633,1634,1538,1483,1298,777,1250,789,819,16,833,1026,1027,19]),
  ([(227,false),(226,false),(225,false)],[1779,1626,1478]),
  ([(80,false),(2,false),(8,false),(44,true),(230,true),(229,true),(232,true),(20,false),(231,true)],[815,779,599,1285,1065,698,647,788,11,837,1333,397,808,479,466,510,587,1067,863,1475]),
  ([(40,false),(38,true),(25,true),(30,true),(36,true),(24,true),(2,false),(230,true),(229,true),(20,false)],[1779,587,834,1013,1067,863,1476,1475]),
  ([(8,false),(44,true),(17,true),(230,true),(240,true),(237,true),(229,true),(223,true),(232,true),(20,false),(231,true)],[1779,862,779,599,1285,392,1488,777,1477,815,1246,789,887,1792,16,861,11,1007,788,855,647,813,878,707,774,19,833,940,812,1793,10,1015,883,884,885,886,1542]),
  ([(2,false),(48,false),(10,false),(240,true),(20,false)],[789,1047,788,833,647,813,19,707]),
  ([(3,false),(38,true),(32,true),(142,true),(26,true),(163,true),(27,true),(36,true),(31,true),(39,true),(33,true),(24,true),(34,true),(25,true),(230,true),(229,true),(20,false)],[1334,636,395,9])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  ([(38,true),(2,true),(26,true),(27,true),(36,true),(31,true),(39,true),(48,false),(33,true),(24,true),(34,true),(25,true),(230,true),(229,true),(223,true),(20,false)],[1779,392,1488,835,1387,782,858,909,1796,1534,563,564,934,1539,541,395,9]),
  ([(44,true),(17,true),(230,true),(240,true),(237,true),(229,true),(223,true),(232,true),(20,false),(231,true)],[1779,1754,779,599,1285,392,1488,835,862,1794,1535,549,853,932,1016,1017,1066,1333,10,11,423,490,640,946,1154,782,909,1078,858,1795,1797,378,1177,1337,1534]),
  ([(2,true),(26,true),(36,true),(35,true),(44,false),(230,true),(229,true),(223,true),(6,true),(11,true)],[1779,1488,1344,853,1437,1388]),
  ([(10,false),(2,false),(26,true),(36,true),(35,true),(31,true),(30,true),(39,true),(38,true),(230,true),(229,true)],[549,853,932,1017,1475]),
  ([(231,true),(225,false)],[1754,1779,1788,1791,1538,391,392,599,777,779,835,1540,1488,1632,1550,1629,1633,1634,1630,1790,1798,475,523,550,1003,860,600,799,824,1799,1246,786,789,887,1800,1535,454,1029,1265,367,9,973,16,861,11,788,1000,647,771,813,769,972,19,881,833,503,927,928,1542]),
  ([(226,false),(231,false),(225,false)],[1631,1627,1540,1538,391]),
  ([(50,false),(225,false)],[1754,1779,1801,1802,1537,687,387,1535,373,371,398,1479,391,399,400,1238,411,1075,1076,733,1538,1473,1485,1637,1635,1639,1643,815,501,11,16,837,384,808,479,807,428,649,1539,460,542,1480]),
  ([(231,false),(225,false)],[1779,1754,1802,1537,387,398,687,1535,1803,1540,1640,1551,1649,1653,1655,1654,1538,1483,599,777,1250,789,16,1026,1027,974,19,1019,833,11,819,1313]),
  ([(225,false)],[1801,1804]),
  ([(17,false),(232,true),(229,true),(2,false),(231,false),(20,false),(233,false)],[1754,1779,1805,392,580,1282,1535,779,777,599,386,1250,1536,1313,11,1019,724,974,760,16,651,1718,628,1325]),
  ([(159,false),(240,true),(237,true),(17,true),(2,false),(20,false)],[1754,1779,1805,392,580,1282,1535,501,789,777,647,813,698,707,19,16,833,785,940,1536]),
  ([(232,true),(229,true),(2,false),(231,false),(20,false),(233,false)],[1754,1779,1805,789,786,1246,392,580,1282,1535,454,373,371,779,777,599,1806,1537,1559,1688,1680,1686,1687,1346,815,1807,650,788,649,11,837,861,397,808,479,801,1208,16,1729,19,1065,833,940,1536,474,484,1083,1050,9,1539,460]),
  ([(229,true),(2,false),(231,false),(20,false),(233,false)],[1754,1805,1779,392,580,1282,1535,777,1808,1715,1717,1684,1537,386,1250,1536,16,372,1313,440,1065,698,744,760,629,1480]),
  ([(13,false),(80,false),(20,false),(8,false),(232,true),(242,true),(231,false),(17,false),(233,false)],[1312,974]),
  ([(229,false),(231,false),(20,false),(233,false)],[1754,1779,1805,392,580,1282,1535,777,1678,1713,1714,1712,1537,386,1250,1536,16,1810]),
  ([(231,false),(20,false),(233,false)],[1754,1779,1805,392,580,1282,1535,1488,779,777,599,1811,1809,1477,1559,1581,1580,1537,386,1250,1536,16,1313,974,11,1019]),
  ([(2,true),(56,true),(67,true),(73,true),(75,true),(45,false),(66,true),(17,false),(77,true),(20,false),(233,false)],[1754,1779,1805,580,386,1536,439,392,1282,1535,774,482,448,490,611,740,1812,1274,1298,747,1245,623,452,831,1488,778,1477,434,775,1583,1584,1585,664,15,670,13,415,728,1541]),
  ([(17,false),(232,true),(20,false),(233,false)],[1754,1805,1779,599,779,1396,1285,1812,392,580,1282,1535,1268,383,386,831,1250,1536,1243,623,1274,1332,798,1298,1333,10,11,490,774,782,724,482,760,962,1248,711,729,1813,791,820,1325,1541,1721]),
  ([(13,false),(17,true),(232,true),(231,true),(20,false)],[1805,1754,1779,779,599,1285,392,580,1282,1535,1268,1243,1274,798,1333,11,724,923,760,10,878,774]),
  ([(230,false),(232,true),(20,false),(233,false)],[1779,1805,580,1268,1812,779,599,1285,1814,1815,1536,1339,11,1333,1537,1682,1683,1558,1346]),
  ([(80,false),(76,true),(234,true),(236,true),(37,false),(44,false),(49,false),(14,false),(77,true),(20,false)],[1805,1754,1779,392,580,1282,1535,694,1254,1061,762,434,602,442,1029,1220,827,590,476,778,922,1229,1069,1068,15,1030,1226,13]),
  ([(60,false),(239,true),(161,false),(37,false),(24,false),(14,false),(20,false)],[1805,1754,1779,392,580,1282,1535,530,693,917,916,919,921,920,918,18]),
  ([(232,true),(20,false),(233,false)],[1754,1779,1805,1812,392,580,1282,1535,693,694,454,1268,1488,835,779,777,599,1285,1396,1814,1537,1815,1536,474,476,484,607,1255,1219,1339,530,774,11,1731,837,1333,427,470,475,860,600,1029,403,827,1220,1816,9,442,1254,1265,602,434,1061,1564,1563,1561,1562,1565,762,1395,1817,16,861,487,494,841,858,492,1048,1541,415,1818,13,910,913,915,911,912,914,18]),
  ([(44,false),(35,true),(20,false),(233,false)],[1754,1779,1805,1819,392,580,1282,1535,454,1488,835,475,523,799,1274,1029,1536,367,386,474,1537,1560,1681,1265,9]),
  ([(37,false),(76,true),(229,true),(236,true),(2,false),(24,true),(20,false)],[1754,1779,1805,392,580,1282,1535,778,368,541,559,674,838,1322,1255,461,481,901,1536,413,866,15]),
  ([(13,false),(39,false),(226,false),(2,false),(44,true),(20,false),(233,false)],[1805,1754,1779,392,580,1282,1535,1812,423,862,1268,458,10,810,493,836,1819,1690,1395,1689,778,1298,536,940,15]),
  ([(39,false),(226,false),(2,false),(44,true),(20,false),(233,false)],[1754,1779,1805,1819,1690,392,580,1282,1535,501,862,1812,1268,777,423,458,10,810,1147,1822,1536,785,1229,16]),
  ([(33,false),(15,true)],[1805,372,484,1536])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  ([(39,true),(34,true),(36,true),(230,true),(38,true),(35,true),(20,false),(233,false)],[1805,1754,1779,392,580,1282,1535,1820,815,1824,1819,454,1488,9,1480,1537,1689,1560,1690,1679,1477,1395,1821]),
  ([(2,false),(39,false),(34,true),(230,true),(44,true),(20,false),(233,false)],[1754,1779,1805,458,423,1819,1812,392,580,1282,1535,1268,777,1823,1299,1537,386,1250,974,1536,16,1301,1719]),
  ([(223,false),(44,true),(20,false),(233,false)],[1754,1779,1805,1819,1812,392,580,1282,1535,1582,1560,1537,386,1298,1536]),
  ([(34,true),(36,true),(230,true),(38,true),(35,true),(20,false),(233,false)],[1805,1754,1779,392,1488,580,1282,1535,1820,1827,1477,1825,1826]),
  ([(34,false),(2,false),(42,true),(44,true),(231,true),(8,false),(40,true)],[501,424,588,1023,810,10]),
  ([(36,false),(2,false),(231,true),(20,false)],[1805,1754,1779,392,580,1282,1535,1268,946,926,1731]),
  ([(230,false),(44,true),(20,false),(233,false)],[1754,1779,1805,1819,1812,392,580,1282,1535,1681,1716,1537,1298,386,1536]),
  ([(35,true),(20,false),(233,false)],[1754,1779,1805,1812,392,580,1282,1535,1268,1488,1820,862,1827,1477,1246,444,1829,1830,1831,1828,792,924,810,10,1151,1536,726,629]),
  ([(20,false),(233,false)],[1779,1754,1805,392,580,1488,1268,1282,1535,1812,1819,1832,377,583,923,600,810,1827,10,1477,774,818,1255,833,1536,940,760,1298,1325,1720]),
  ([(237,false),(127,false),(2,false),(45,false),(35,false),(233,false)],[1805,1754,1779,935,1073,1282,1535,774,878,998,1255,1536,657,739,776,706,533,532,482,1025,491,490,735,1833,1538,1710,1711,1709,1307,1541]),
  ([(127,false),(2,false),(231,true),(35,false),(233,false)],[1805,1754,1779,935,1073,1282,1535,377,810,923,583,1268,1833,1538,1473,10,774,533,532,776,1255,1536,482,1025,491,490,735,586,878,706,739,657,998,1834,1773,1704,1706,1707,1541,1307]),
  ([(2,false),(231,true),(35,false),(233,false)],[1754,1779,1805,1073,935,1282,1535,377,810,923,583,1268,1833,1538,1473,10,774,1255,1536,937,962,731,1024,1835,649,645,1537,940,1675,1674,1395,15]),
  ([(231,true),(35,false),(233,false)],[1754,1779,1805,377,935,1073,1282,1535,810,1268,1488,923,583,1833,1538,1473,10,1024,774,1255,1536,731,962,937,1836,1477,434,1579,1746,1578,1395,1537,15,664]),
  ([(35,false),(233,false)],[1779,1754,1805,1833,1538,586,735,935,1073,1089,1488,1282,1535,1837,1702,1666,1701,1699,1571,1692,1697,1537,1477,386,686,1536,594,618,1319,11,649,651,1305,626]),
  ([(127,false),(47,false),(2,false),(17,false),(237,true),(8,false)],[1805,390,386,1536,1306,651,626]),
  ([(231,false),(8,false),(233,false)],[1805,498,454,1838,1833,1538,1702,1666,1701,1699,1703,1571,1692,1697,1537,1477,386,390,398,1536,1824,724,1313,11,440,1034,597,1839,649,629,1319,9,1330,991,876,989,990,992,19]),
  ([(47,false),(45,true),(41,true),(40,true),(231,true),(44,true)],[369,585,10]),
  ([(232,true),(45,true),(17,false),(2,false),(13,false),(8,false),(233,false)],[1833,1538,1473,1840,382,383,1841,1299,998,820,1244,831,398,501,1838,724,1249,623,1285,11,10,1313,618,659,658,1002,1695,594,1541,660,661,665,1542]),
  ([(45,true),(17,false),(2,false),(13,false),(8,false),(233,false)],[1840,1833,1538,1473,1842,1694,1698,1304]),
  ([(237,true),(94,true),(69,true),(157,false),(45,false),(100,true),(68,true),(99,true),(72,true),(70,true),(17,false),(13,false),(8,false),(233,false)],[648,774,645,649,1247,646,568,831,398,1838,724,623,1833,1538,1306,11,1704,1706,1707,1307,1541,712,402,714,715,16,1026,1027,713,18,717,716,19]),
  ([(17,false),(2,false),(13,false),(8,false),(233,false)],[1838,724,623,1833,1538,398,831,1244,820,1008,998,657,1843,568,774,739,736,645,533,648,649,1247,1844,1705,1710,1711,1709,11,1307,708,1541,709]),
  ([(25,false),(76,true),(236,true),(232,true),(78,true),(2,false),(48,true),(13,false),(8,false)],[394,461,479,462,11,589,961,15]),
  ([(47,false),(2,false),(13,false),(8,false),(233,false)],[1838,724,1845,940,1833,1538,1537,1669,1674,1675,1395,1846,774,1661,1673,1664,501,623,382,372,1840,1473,815,454,585,1034,389,1033,750,1841,1829,1729,458,882,960,1004,9,669,850,629,626,625,1541,1247,708,709]),
  ([(41,false),(47,true),(232,true),(48,true)],[682,1251,11]),
  ([(46,false),(41,true),(45,true),(40,true),(231,true),(44,true)],[949,950,10]),
  ([(69,false),(27,true),(31,true),(26,true),(25,true),(229,true),(61,false),(13,false),(24,true),(8,false)],[373,371,431,749,1539]),
  ([(70,true),(75,false),(42,false),(49,false),(25,true),(229,true),(235,true),(240,true),(237,true),(2,false),(13,false),(24,true),(8,false)],[501,397,808,638,1850,1048,618,973,752,623,373,371,1532,959,1539,649,650,768,772,1020,771,770,16,19,655]),
  ([(127,false),(70,false),(34,false),(2,false),(13,false),(8,false)],[651,650,769,626,929,1247,695])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  ([(2,false),(13,false),(8,false),(233,false)],[1838,724,382,1840,1833,1538,1473,815,373,371,1246,501,1845,1537,940,1669,1676,1675,1677,1673,1674,1661,1395,1846,774,1847,1848,1849,1285,1396,11,10,590,397,808,618,1094,1021,638,1018,15,436,1851,956,957,1852,649,1539,955,954,958,18]),
  ([(75,false),(45,false),(79,true),(17,false),(237,true),(13,false)],[495,967,16,974]),
  ([(13,false),(8,false),(233,false)],[1779,1840,498,1838,1833,1538,1473,372,382,452,623,1245,747,724,1853,1477,434,1572,1579,1569,1746,1567,1576,1577,1578,1395,1537,1313,383,398,831,664,440,11,401,589,1034,1841,423,490,1024,774,740,775,1480,611,482,448,629,1854,439,15,696,705,784,13,416,667,697,1541]),
  ([(17,false),(13,true)],[1805,386,390,1536]),
  ([(15,true),(2,false),(229,true),(232,true),(13,true),(231,true),(8,false),(44,true)],[1805,1246,444,1459,815,373,371,1268,1536,607,1255,1151,1841,1527,11,1285,397,808,573,1050,10,1539,638]),
  ([(40,false),(15,false),(2,false),(229,true),(230,true),(232,true),(46,true),(24,true),(8,false),(35,true)],[1257,1096,1088,1042,373,371,466,510,834,1012,1013,1475,374,1007,1539,11,649,1131]),
  ([(37,false),(75,true),(76,true),(48,false),(25,false),(49,true),(77,true),(15,false),(2,false),(236,true),(8,false)],[1006,502,1111,15]),
  ([(38,false),(48,false),(25,false),(65,true),(64,true),(70,true),(15,false),(2,false),(235,true),(239,true),(8,false)],[738,737,532,533,482,1114,1113,529,1112,1541,1115,1116,1117,18]),
  ([(8,false),(233,false)],[1805,1838,1833,1538,1473,454,498,815,1840,1855,1459,1856,1537,1669,1664,1556,1676,1673,1674,1661,1477,1857,1042,1074,1086,1088,1096,1285,1396,1858,10,423,490,491,568,946,1025,774,11,1860,782,9,1859,1675,1395]),
  ([(38,true),(2,false),(36,true),(31,true),(39,true),(24,true),(25,true),(229,true),(230,true),(26,true),(33,true),(34,true),(35,true)],[1729,1475,9,584]),
  ([(2,false),(74,true),(75,true),(45,false),(76,true),(77,true),(229,true),(236,true),(230,true),(10,false),(26,true),(33,true),(34,true),(35,true)],[1154,946,640,423,932,549,556,1047,15,1862,378,1104,1099,1539]),
  ([(78,true),(30,true),(2,true),(74,true),(75,true),(27,true),(31,true),(76,true),(77,true),(229,true),(236,true),(223,true),(15,false),(8,true)],[1805,1754,1779,1037,1535,932,549,1257,1439,1442,1205,15,1534,1085,1334]),
  ([(38,false),(2,true),(74,true),(75,true),(45,false),(76,true),(77,true),(229,true),(236,true),(235,true),(223,true),(15,false),(8,true)],[1805,1754,1779,1154,1025,640,491,490,1037,1535,932,549,1257,1439,1442,378,850,1864,480,1044,1534,563,564,1177,1539,1176,1179,1259,1180,1541]),
  ([(15,false),(233,false)],[1805,1779,1754,1861,1439,1442,1838,1833,1538,1473,390,1037,1041,1042,1074,1086,1088,1096,1257,1537,1535,1666,1669,1664,1556,1675,1673,1674,1661,549,932,1016,1285,1396,1395,10,423,568,640,946,1154,11,782,1006,1863,1387,1865,9,368,541,1342,1534,563,564,1539]),
  ([(233,false)],[1779,1754,1805,1861,1866,1282,1535,478,953,1536]),
  ([(50,true)],[1867,1540]),
  ([(20,false)],[1868,391]),
  ([(47,false)],[1868,399]),
  ([(48,false)],[1868,400]),
  ([(80,false)],[1868,1238]),
  ([(79,false)],[1868,411]),
  ([(43,false)],[1868,947]),
  ([(42,false)],[1868,948]),
  ([(15,false)],[1868,1039]),
  ([(35,false)],[1868,1075]),
  ([(36,false)],[1868,1076]),
  ([(227,true)],[1869,1538]),
  ([(40,false)],[1876,1805,1268])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  ([(10,false)],[1876,1805,1282]),
  ([(5,false)],[1876,1805,1432]),
  ([(33,false)],[1876,1824]),
  ([(44,false)],[1879,1473]),
  ([(11,false)],[1876,1805,478,953,1536]),
  ([(8,true)],[1885,1754,1881,1779,1535]),
  ([(23,false)],[1886,371]),
  ([(22,false)],[1886,373]),
  ([(32,false)],[1886,454]),
  ([(24,false)],[1886,1884,815]),
  ([(2,true),(45,false)],[1868,1805,1876,1882,1886,1880,1879,1872,1873,1779,1883,1878,1877,774,1255,1536,747,1245,452,449,376,1270,1024,490,423,1477,434,775,1746,1573,1574,1575,1568,1537,1395,16,1854,1480,611,448,664,451,439,629,723,727,15,13,696]),
  ([(17,false),(45,false)],[1805,1876,1886,1868,1872,1873,1879,1891,501,774,1255,1536,482,1270,1025,491,490,1054,761,820,998,1236,407,16,1541,1708]),
  ([(45,false)],[1876,1805,1879,1883,1877,1889,1878,1886,1868,423,1024,1270,774,376,1255,1536,1891,776,462,764,1892,1537,878,940,1672,1671,1663,629,1395,9,15,965]),
  ([(232,false),(226,false),(2,false)],[1879,1893,1874,1880,1886,1884,1875,1872,1873,1876,1805,1877,1883,1890,1878,1868,1665,1672,1660,1663,10,1829,16,458,581,607,675,1536,964,1862,629,625,734]),
  ([(38,false),(13,false),(81,false),(2,false)],[1868,629,625,734]),
  ([(34,true),(37,true),(38,true),(13,false),(230,true),(232,true)],[1883,1877,1889,1878,1871,1870,618,9,11,1051]),
  ([(34,false),(13,false),(226,false),(2,false)],[1884,1874,1875,1880,1893,1879,1873,1872,1870,1886,1868,1894,1269,10,1668,16,1395,1667,501,1014,428,951,440,1396,940,590,1202,15]),
  ([(13,false),(226,false),(2,false)],[1884,1874,1875,1880,1893,1879,1873,1872,1868,1871,1870,1890,1886,1894,1269,10,1668,16,1662,1659,964,1895,1897,618,1896,11,1729,394]),
  ([(226,false),(2,false)],[1887,1888,1890,1878,1883,1877,1886,1868,1870,1871,1805,1876,1879,1884,1874,1875,1880,1893,1894,1269,10,1659,1662,1898,1459,1536,11,474,1255,1235,837,808,573,1050,1862,1539,460]),
  ([(34,true),(2,false)],[1884,1874,1875,1880,1893,1871,1870,1879,1779,1883,1878,1877,1872,1873,1890,1888,1887,1886,1868,1899,1537,1856,628,651,649,645,383,10,733,398,618,11,1696,1700,1691,1480,16,379,419,1539,996,997,743]),
  ([(2,false)],[1893,1880,1875,1874,1884,1868,1886,1872,1873,1879,501,1899,1537,383,1856,628,10,651,649,1900,428,1302,16,1693]),
  ([(223,true)],[1901,1886,1882,1477]),
  ([(226,false)],[1902,1879,1880,1746]),
  ([(17,true)],[1903,1537]),
  ([(41,false)],[1904,383]),
  ([(46,false)],[1904,398]),
  ([(13,true)],[1904,1856]),
  ([(231,true)],[1905,1884,1874,1875,1880,1893,10])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  ([(232,false)],[1908,1879,1902,1570]),
  ([(229,false)],[1908,1902,1879,1566]),
  ([(49,true)],[1909,1906,1870,1871,11]),
  ([],[1911,1910,1886,1907,1904,1313])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24].flatten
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
theorem okconflictTableC54 : conflictTableC54.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC54 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL000000000
namespace FLTrial.K9RefinedL000000000
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,3,5,7,8,9,10,11,12] [⟨186,-1⟩,⟨209,-1⟩,⟨210,-1⟩,⟨144,-3⟩,⟨208,-1⟩,⟨207,-1⟩,⟨206,-3⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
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
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,2,4,5],
  .capacity [0,1,3,4,5],
  .capacity [0,1,3,5,10],
  .capacity [0,1,4,5,8],
  .capacity [0,1,4,5,9],
  .capacity [0,1,4,5,10],
  .capacity [0,1,4,5,11],
  .capacity [0,1,4,5,12],
  .capacity [0,1,4,5,13],
  .capacity [0,1,4,5,14]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,4,5,20],
  .capacity [0,1,5,8,10],
  .capacity [0,1,5,9,10],
  .capacity [0,1,5,10,14],
  .capacity [0,1,5,10,20],
  .capacity [0,2,3,4,5],
  .capacity [0,2,3,5,10],
  .capacity [0,2,4,5,7],
  .capacity [0,2,4,5,8],
  .capacity [0,2,4,5,9],
  .capacity [0,2,4,5,10],
  .capacity [0,2,5,8,10],
  .capacity [0,2,5,9,10],
  .capacity [0,2,5,10,14],
  .capacity [0,3,4,5,6],
  .capacity [0,3,4,5,7]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,3,4,5,8],
  .capacity [0,3,4,5,9],
  .capacity [0,3,4,5,10],
  .capacity [0,3,4,5,11],
  .capacity [0,3,4,5,12],
  .capacity [0,3,4,5,13],
  .capacity [0,3,4,5,14],
  .capacity [0,3,4,5,19],
  .capacity [0,3,5,6,10],
  .capacity [0,3,5,7,10],
  .capacity [0,3,5,8,10],
  .capacity [0,3,5,9,10],
  .capacity [0,3,5,10,11],
  .capacity [0,3,5,10,12],
  .capacity [0,3,5,10,13],
  .capacity [0,3,5,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,3,5,10,16],
  .capacity [0,3,5,10,19],
  .capacity [0,3,5,10,20],
  .capacity [0,4,5,6,8],
  .capacity [0,4,5,6,10],
  .capacity [0,4,5,7,9],
  .capacity [0,4,5,7,10],
  .capacity [0,4,5,8,9],
  .capacity [0,4,5,8,10],
  .capacity [0,4,5,8,19],
  .capacity [0,4,5,8,20],
  .capacity [0,4,5,9,10],
  .capacity [0,4,5,9,11],
  .capacity [0,4,5,9,13],
  .capacity [0,4,5,9,14],
  .capacity [0,4,5,10,11]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,4,5,10,12],
  .capacity [0,4,5,10,13],
  .capacity [0,4,5,10,14],
  .capacity [0,4,5,10,19],
  .capacity [0,4,5,10,20],
  .capacity [0,4,5,14,20],
  .capacity [0,4,9,19,20],
  .capacity [0,5,6,8,10],
  .capacity [0,5,7,9,10],
  .capacity [0,5,8,9,10],
  .capacity [0,5,8,10,14],
  .capacity [0,5,9,10,11],
  .capacity [0,5,9,10,14],
  .capacity [0,5,10,11,14],
  .capacity [0,5,10,12,14],
  .capacity [0,5,10,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,2,3,4,5],
  .capacity [1,2,3,5,9],
  .capacity [1,2,3,5,10],
  .capacity [1,2,4,5,7],
  .capacity [1,2,4,5,8],
  .capacity [1,2,4,5,9],
  .capacity [1,2,4,5,10],
  .capacity [1,2,4,5,12],
  .capacity [1,2,4,5,14],
  .capacity [1,2,4,5,20],
  .capacity [1,2,5,8,10],
  .capacity [1,2,5,9,10],
  .capacity [1,2,5,10,14],
  .capacity [1,2,5,10,19],
  .capacity [1,2,5,10,20],
  .capacity [1,3,4,5,6]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,3,4,5,7],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,10],
  .capacity [1,3,4,5,11],
  .capacity [1,3,4,5,12],
  .capacity [1,3,4,5,13],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,16],
  .capacity [1,3,4,5,19],
  .capacity [1,3,4,5,20],
  .capacity [1,3,5,6,10],
  .capacity [1,3,5,7,10],
  .capacity [1,3,5,8,10],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,10,11]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,3,5,10,12],
  .capacity [1,3,5,10,13],
  .capacity [1,3,5,10,14],
  .capacity [1,3,5,10,18],
  .capacity [1,3,5,10,19],
  .capacity [1,3,5,19,20],
  .capacity [1,4,5,6,8],
  .capacity [1,4,5,6,9],
  .capacity [1,4,5,6,10],
  .capacity [1,4,5,6,11],
  .capacity [1,4,5,6,12],
  .capacity [1,4,5,6,14],
  .capacity [1,4,5,6,19],
  .capacity [1,4,5,6,20],
  .capacity [1,4,5,7,9],
  .capacity [1,4,5,7,10]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,4,5,7,20],
  .capacity [1,4,5,8,9],
  .capacity [1,4,5,8,10],
  .capacity [1,4,5,8,20],
  .capacity [1,4,5,9,10],
  .capacity [1,4,5,9,12],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,9,19],
  .capacity [1,4,5,10,11],
  .capacity [1,4,5,10,12],
  .capacity [1,4,5,10,13],
  .capacity [1,4,5,10,14],
  .capacity [1,4,5,10,16],
  .capacity [1,4,5,10,17],
  .capacity [1,4,5,10,19],
  .capacity [1,4,5,10,20]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [1,4,5,13,19],
  .capacity [1,4,5,14,19],
  .capacity [1,5,6,8,10],
  .capacity [1,5,6,9,10],
  .capacity [1,5,6,10,14],
  .capacity [1,5,6,10,20],
  .capacity [1,5,7,9,10],
  .capacity [1,5,8,9,10],
  .capacity [1,5,8,10,14],
  .capacity [1,5,8,19,20],
  .capacity [1,5,9,10,14],
  .capacity [1,5,9,10,19],
  .capacity [1,5,10,12,14],
  .capacity [1,5,10,14,16],
  .capacity [1,5,10,14,17],
  .capacity [1,5,10,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,3,4,5,6],
  .capacity [2,3,4,5,7],
  .capacity [2,3,4,5,8],
  .capacity [2,3,4,5,9],
  .capacity [2,3,4,5,10],
  .capacity [2,3,4,5,12],
  .capacity [2,3,4,5,13],
  .capacity [2,3,4,5,14],
  .capacity [2,3,4,5,19],
  .capacity [2,3,4,5,20],
  .capacity [2,3,5,6,10],
  .capacity [2,3,5,7,10],
  .capacity [2,3,5,8,10],
  .capacity [2,3,5,9,10],
  .capacity [2,3,5,10,14],
  .capacity [2,3,5,10,17]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,3,5,10,19],
  .capacity [2,3,5,10,20],
  .capacity [2,4,5,6,8],
  .capacity [2,4,5,6,9],
  .capacity [2,4,5,6,10],
  .capacity [2,4,5,7,8],
  .capacity [2,4,5,7,10],
  .capacity [2,4,5,7,12],
  .capacity [2,4,5,7,14],
  .capacity [2,4,5,7,19],
  .capacity [2,4,5,7,20],
  .capacity [2,4,5,8,9],
  .capacity [2,4,5,8,10],
  .capacity [2,4,5,8,12],
  .capacity [2,4,5,8,13],
  .capacity [2,4,5,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [2,4,5,8,19],
  .capacity [2,4,5,8,20],
  .capacity [2,4,5,9,10],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,9,19],
  .capacity [2,4,5,9,20],
  .capacity [2,4,5,10,12],
  .capacity [2,4,5,10,13],
  .capacity [2,4,5,10,14],
  .capacity [2,4,5,10,16],
  .capacity [2,4,5,10,17],
  .capacity [2,4,5,10,19],
  .capacity [2,4,5,10,20],
  .capacity [2,4,5,13,19],
  .capacity [2,4,5,14,19],
  .capacity [2,5,6,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [2,5,6,10,14],
  .capacity [2,5,7,10,12],
  .capacity [2,5,7,10,14],
  .capacity [2,5,8,9,10],
  .capacity [2,5,8,10,14],
  .capacity [2,5,8,10,17],
  .capacity [2,5,8,10,20],
  .capacity [2,5,9,10,14],
  .capacity [2,5,9,10,17],
  .capacity [2,5,9,10,19],
  .capacity [2,5,9,10,20],
  .capacity [2,5,10,12,14],
  .capacity [2,5,10,14,20],
  .capacity [3,4,5,6,7],
  .capacity [3,4,5,6,8],
  .capacity [3,4,5,6,9]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [3,4,5,6,10],
  .capacity [3,4,5,6,13],
  .capacity [3,4,5,6,14],
  .capacity [3,4,5,6,20],
  .capacity [3,4,5,7,8],
  .capacity [3,4,5,7,9],
  .capacity [3,4,5,7,10],
  .capacity [3,4,5,7,12],
  .capacity [3,4,5,7,13],
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,7,19],
  .capacity [3,4,5,8,9],
  .capacity [3,4,5,8,10],
  .capacity [3,4,5,8,13],
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,19]
]
set_option maxHeartbeats 0 in
theorem oksource15 : source15.all checkSource = true := by decide +kernel
noncomputable def source16 : List Source := [
  .capacity [3,4,5,8,20],
  .capacity [3,4,5,9,10],
  .capacity [3,4,5,9,12],
  .capacity [3,4,5,9,13],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,19],
  .capacity [3,4,5,9,20],
  .capacity [3,4,5,10,12],
  .capacity [3,4,5,10,13],
  .capacity [3,4,5,10,14],
  .capacity [3,4,5,10,15],
  .capacity [3,4,5,10,16],
  .capacity [3,4,5,10,17],
  .capacity [3,4,5,10,19],
  .capacity [3,4,5,10,20],
  .capacity [3,4,5,13,20]
]
set_option maxHeartbeats 0 in
theorem oksource16 : source16.all checkSource = true := by decide +kernel
noncomputable def source17 : List Source := [
  .capacity [3,5,6,8,10],
  .capacity [3,5,6,9,10],
  .capacity [3,5,6,10,14],
  .capacity [3,5,7,8,10],
  .capacity [3,5,7,9,10],
  .capacity [3,5,7,10,17],
  .capacity [3,5,7,10,19],
  .capacity [3,5,7,14,20],
  .capacity [3,5,8,9,10],
  .capacity [3,5,8,10,12],
  .capacity [3,5,8,10,14],
  .capacity [3,5,8,10,17],
  .capacity [3,5,8,10,19],
  .capacity [3,5,8,10,20],
  .capacity [3,5,9,10,13],
  .capacity [3,5,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource17 : source17.all checkSource = true := by decide +kernel
noncomputable def source18 : List Source := [
  .capacity [3,5,9,10,19],
  .capacity [3,5,9,10,20],
  .capacity [3,5,10,17,20],
  .capacity [4,5,6,7,10],
  .capacity [4,5,6,8,9],
  .capacity [4,5,6,8,10],
  .capacity [4,5,6,8,14],
  .capacity [4,5,6,9,10],
  .capacity [4,5,6,10,12],
  .capacity [4,5,6,10,13],
  .capacity [4,5,6,10,14],
  .capacity [4,5,6,10,20],
  .capacity [4,5,7,8,9],
  .capacity [4,5,7,8,10],
  .capacity [4,5,7,9,10],
  .capacity [4,5,7,9,19]
]
set_option maxHeartbeats 0 in
theorem oksource18 : source18.all checkSource = true := by decide +kernel
noncomputable def source19 : List Source := [
  .capacity [4,5,7,10,12],
  .capacity [4,5,7,10,13],
  .capacity [4,5,7,10,14],
  .capacity [4,5,7,10,16],
  .capacity [4,5,7,10,17],
  .capacity [4,5,7,10,19],
  .capacity [4,5,7,10,20],
  .capacity [4,5,8,9,10],
  .capacity [4,5,8,9,14],
  .capacity [4,5,8,10,12],
  .capacity [4,5,8,10,13],
  .capacity [4,5,8,10,14],
  .capacity [4,5,8,10,16],
  .capacity [4,5,8,10,17],
  .capacity [4,5,8,10,19],
  .capacity [4,5,8,14,19]
]
set_option maxHeartbeats 0 in
theorem oksource19 : source19.all checkSource = true := by decide +kernel
noncomputable def source20 : List Source := [
  .capacity [4,5,8,14,20],
  .capacity [4,5,9,10,12],
  .capacity [4,5,9,10,13],
  .capacity [4,5,9,10,14],
  .capacity [4,5,9,10,16],
  .capacity [4,5,9,10,17],
  .capacity [4,5,9,12,14],
  .capacity [4,5,9,13,20],
  .capacity [4,5,9,14,20],
  .capacity [4,5,10,12,14],
  .capacity [4,5,10,13,14],
  .capacity [4,5,10,13,16],
  .capacity [4,5,10,13,19],
  .capacity [4,5,10,14,16],
  .capacity [4,5,10,14,17],
  .capacity [4,5,10,14,19]
]
set_option maxHeartbeats 0 in
theorem oksource20 : source20.all checkSource = true := by decide +kernel
noncomputable def source21 : List Source := [
  .capacity [4,5,10,14,20],
  .capacity [4,5,10,17,20],
  .capacity [4,8,10,13,20],
  .capacity [4,9,10,16,19],
  .capacity [4,9,14,19,20],
  .capacity [5,6,8,9,10],
  .capacity [5,6,8,10,14],
  .capacity [5,6,8,10,19],
  .capacity [5,7,8,9,10],
  .capacity [5,7,9,10,14],
  .capacity [5,8,9,10,14],
  .capacity [5,8,9,10,19],
  .capacity [5,8,10,14,19],
  .capacity [5,8,10,14,20],
  .capacity [5,9,10,12,14],
  .capacity [5,9,10,14,19]
]
set_option maxHeartbeats 0 in
theorem oksource21 : source21.all checkSource = true := by decide +kernel
noncomputable def source22 : List Source := [
  .capacity [5,9,10,14,20],
  .capacity [5,10,12,14,19],
  .capacity [5,10,13,14,20],
  .capacity [5,10,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource22 : source22.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14,source15,source16,source17,source18,source19,source20,source21,source22].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact of_decide_eq_true (List.all_eq_true.mp oksource20 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource21 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource22 s hm)
noncomputable def units : List Lit := [(1,false),(7,false),(12,false),(19,false),(16,false),(21,false),(28,false),(51,false),(71,false)]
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

end FLTrial.K9RefinedL000000000

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL000000000_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000000_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000000_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000000_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000000_16 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 16 = true ↔ a 1 + a 5 = a 6 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(5,1),(6,-1)] (by decide) ⟨16,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000000_21 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 21 = true ↔ a 1 + a 7 = a 8 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(7,1),(8,-1)] (by decide) ⟨21,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000000_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000000_51 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 51 = true ↔ a 1 + a 8 = a 2 + a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(7,-1),(8,1)] (by decide) ⟨51,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000000_71 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 71 = true ↔ a 2 + a 6 = a 3 + a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000000.rows 222 a h0
    (flagAssign a 9 222) [(2,1),(3,-1),(5,-1),(6,1)] (by decide) ⟨71,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL000000000 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ ¬ (a 1 + a 4 = a 2 + a 3) ∧ ¬ (a 1 + a 8 = a 2 + a 7) ∧ ¬ (a 2 + a 6 = a 3 + a 5))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hb
  apply FLTrial.K9RefinedL000000000.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,false), (19,false), (16,false), (21,false), (28,false), (51,false), (71,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL000000000_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL000000000_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL000000000_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL000000000_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL000000000_16 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c5 ((br_K9RefinedL000000000_21 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c6 ((br_K9RefinedL000000000_28 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c7 ((br_K9RefinedL000000000_51 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c8 ((br_K9RefinedL000000000_71 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1.H2 := FLTrial.Step.S9_K9RefinedL000000000
