import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1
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
namespace FLTrial.K9L1101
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
  scl [-127,-128,-129,-137,-136,-135,-134],
  scl [-127,-128,-129,-137,-136,-135,-148],
  scl [-127,-128,-129,-137,-150,-149,-148],
  scl [-127,-128,-129,-151,-150,-149,-148],
  scl [-140,-139,-138,-151,-150,-149,-148],
  scl [-154,-153,-152,-151,-150,-149,-148],
  scl [-127,-128,-129,-137,-136,-135,-168],
  scl [-127,-128,-129,-137,-150,-149,-168],
  scl [-140,-139,-138,-151,-150,-149,-168],
  scl [-154,-153,-152,-173,-170,-169,-168],
  scl [-127,-128,-129,-137,-136,-135,-194],
  scl [-140,-139,-138,-151,-150,-149,-194],
  scl [-140,-139,-138,-151,-170,-169,-194],
  scl [-141,-160,-179,-178,-177,-202,-201],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45]
]
noncomputable def baseTableC1 : List Clause := [
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [240,102,103,104,105],
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-225,-226,-228,-229,-232],
  scl [-225,-226,-228,-229,-237],
  scl [-225,-226,-228,-230,-231],
  scl [-225,-226,-228,-230,-232],
  scl [-225,-226,-228,-230,-233],
  scl [-225,-226,-228,-230,-234],
  scl [-225,-226,-228,-230,-237],
  scl [-225,-226,-228,-230,-241],
  scl [-225,-226,-228,-230,-242]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-225,-226,-228,-230,-243],
  scl [-225,-226,-228,-231,-232],
  scl [-225,-226,-228,-231,-233],
  scl [-225,-226,-228,-231,-235],
  scl [-225,-226,-228,-231,-237],
  scl [-225,-226,-228,-231,-238],
  scl [-225,-226,-228,-231,-243],
  scl [-225,-226,-228,-232,-233],
  scl [-225,-226,-228,-232,-234],
  scl [-225,-226,-228,-232,-235],
  scl [-225,-226,-228,-232,-237],
  scl [-225,-226,-228,-232,-238],
  scl [-225,-226,-228,-232,-240],
  scl [-225,-226,-228,-232,-243],
  scl [-225,-226,-228,-233,-237],
  scl [-225,-226,-228,-233,-243],
  scl [-225,-226,-228,-234,-237],
  scl [-225,-226,-228,-235,-237],
  scl [-225,-226,-228,-237,-240],
  scl [-225,-226,-228,-237,-243]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-225,-226,-229,-230,-233],
  scl [-225,-226,-229,-231,-233],
  scl [-225,-226,-229,-232,-233],
  scl [-225,-226,-229,-233,-237],
  scl [-225,-226,-229,-233,-242],
  scl [-225,-226,-230,-231,-233],
  scl [-225,-226,-230,-231,-242],
  scl [-225,-226,-230,-232,-233],
  scl [-225,-226,-230,-233,-237],
  scl [-225,-226,-230,-233,-242],
  scl [-225,-226,-230,-241,-242],
  scl [-225,-226,-230,-242,-243],
  scl [-225,-226,-231,-232,-233],
  scl [-225,-226,-231,-233,-235],
  scl [-225,-226,-231,-233,-236],
  scl [-225,-226,-231,-233,-237],
  scl [-225,-226,-231,-233,-242],
  scl [-225,-226,-231,-235,-242],
  scl [-225,-226,-231,-238,-242],
  scl [-225,-226,-231,-241,-242]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-225,-226,-231,-242,-243],
  scl [-225,-226,-232,-233,-237],
  scl [-225,-226,-232,-233,-242],
  scl [-225,-226,-232,-233,-243],
  scl [-225,-226,-232,-242,-243],
  scl [-225,-226,-233,-234,-242],
  scl [-225,-226,-233,-235,-242],
  scl [-225,-226,-233,-236,-242],
  scl [-225,-226,-233,-241,-242],
  scl [-225,-226,-233,-242,-243],
  scl [-225,-226,-237,-242,-243],
  scl [-225,-226,-241,-242,-243],
  scl [-225,-228,-229,-230,-237],
  scl [-225,-228,-229,-231,-237],
  scl [-225,-228,-229,-232,-233],
  scl [-225,-228,-229,-232,-240],
  scl [-225,-228,-229,-233,-237],
  scl [-225,-228,-229,-237,-241],
  scl [-225,-228,-229,-237,-242],
  scl [-225,-228,-229,-237,-243]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-225,-228,-230,-231,-237],
  scl [-225,-228,-230,-232,-233],
  scl [-225,-228,-230,-232,-237],
  scl [-225,-228,-230,-232,-240],
  scl [-225,-228,-230,-233,-234],
  scl [-225,-228,-230,-233,-237],
  scl [-225,-228,-230,-233,-243],
  scl [-225,-228,-230,-234,-241],
  scl [-225,-228,-230,-234,-242],
  scl [-225,-228,-230,-234,-243],
  scl [-225,-228,-230,-237,-240],
  scl [-225,-228,-230,-237,-243],
  scl [-225,-228,-230,-241,-243],
  scl [-225,-228,-230,-242,-243],
  scl [-225,-228,-231,-232,-233],
  scl [-225,-228,-231,-232,-237],
  scl [-225,-228,-231,-232,-240],
  scl [-225,-228,-231,-232,-243],
  scl [-225,-228,-231,-233,-237],
  scl [-225,-228,-231,-233,-243]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-225,-228,-231,-237,-240],
  scl [-225,-228,-231,-237,-243],
  scl [-225,-228,-232,-233,-236],
  scl [-225,-228,-232,-233,-237],
  scl [-225,-228,-232,-233,-240],
  scl [-225,-228,-232,-233,-241],
  scl [-225,-228,-232,-233,-242],
  scl [-225,-228,-232,-233,-243],
  scl [-225,-228,-232,-237,-240],
  scl [-225,-228,-232,-237,-243],
  scl [-225,-228,-233,-237,-240],
  scl [-225,-228,-233,-237,-241],
  scl [-225,-228,-233,-237,-242],
  scl [-225,-228,-233,-237,-243],
  scl [-225,-228,-237,-240,-243],
  scl [-225,-228,-241,-242,-243],
  scl [-225,-229,-230,-232,-233],
  scl [-225,-229,-230,-233,-234],
  scl [-225,-229,-230,-233,-241],
  scl [-225,-229,-230,-233,-242]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-225,-229,-231,-232,-233],
  scl [-225,-229,-232,-233,-241],
  scl [-225,-229,-232,-233,-242],
  scl [-225,-229,-233,-241,-242],
  scl [-225,-230,-231,-232,-233],
  scl [-225,-230,-231,-233,-242],
  scl [-225,-230,-234,-241,-242],
  scl [-225,-230,-241,-242,-243],
  scl [-225,-231,-232,-233,-234],
  scl [-225,-231,-232,-233,-241],
  scl [-225,-231,-232,-233,-242],
  scl [-225,-232,-233,-241,-242],
  scl [-225,-232,-237,-242,-243],
  scl [-225,-233,-241,-242,-243],
  scl [-226,-228,-229,-230,-232],
  scl [-226,-228,-229,-230,-237],
  scl [-226,-228,-229,-231,-232],
  scl [-226,-228,-229,-231,-237],
  scl [-226,-228,-229,-232,-233],
  scl [-226,-228,-229,-232,-237]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-226,-228,-229,-233,-237],
  scl [-226,-228,-230,-231,-232],
  scl [-226,-228,-230,-231,-237],
  scl [-226,-228,-230,-232,-233],
  scl [-226,-228,-230,-232,-235],
  scl [-226,-228,-230,-232,-237],
  scl [-226,-228,-230,-233,-237],
  scl [-226,-228,-230,-233,-242],
  scl [-226,-228,-230,-235,-237],
  scl [-226,-228,-230,-237,-243],
  scl [-226,-228,-231,-232,-233],
  scl [-226,-228,-231,-232,-235],
  scl [-226,-228,-231,-232,-237],
  scl [-226,-228,-231,-232,-238],
  scl [-226,-228,-231,-232,-240],
  scl [-226,-228,-231,-232,-243],
  scl [-226,-228,-231,-233,-235],
  scl [-226,-228,-231,-233,-237],
  scl [-226,-228,-231,-233,-242],
  scl [-226,-228,-231,-233,-243]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-226,-228,-231,-235,-237],
  scl [-226,-228,-231,-235,-238],
  scl [-226,-228,-231,-235,-243],
  scl [-226,-228,-231,-237,-240],
  scl [-226,-228,-231,-237,-243],
  scl [-226,-228,-232,-233,-235],
  scl [-226,-228,-232,-233,-237],
  scl [-226,-228,-232,-233,-238],
  scl [-226,-228,-232,-233,-242],
  scl [-226,-228,-232,-233,-243],
  scl [-226,-228,-232,-235,-240],
  scl [-226,-228,-232,-237,-240],
  scl [-226,-228,-232,-238,-240],
  scl [-226,-228,-233,-235,-237],
  scl [-226,-228,-233,-237,-240],
  scl [-226,-228,-241,-242,-243],
  scl [-226,-229,-230,-232,-233],
  scl [-226,-229,-231,-233,-242],
  scl [-226,-229,-232,-233,-237],
  scl [-226,-229,-232,-233,-242]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-226,-230,-232,-233,-242],
  scl [-226,-231,-232,-233,-242],
  scl [-226,-231,-233,-235,-242],
  scl [-226,-231,-233,-235,-243],
  scl [-226,-231,-235,-241,-242],
  scl [-226,-231,-235,-242,-243],
  scl [-226,-231,-241,-242,-243],
  scl [-226,-232,-233,-235,-243],
  scl [-226,-232,-233,-241,-242],
  scl [-226,-232,-237,-242,-243],
  scl [-226,-233,-241,-242,-243],
  scl [-228,-233,-237,-242,-243],
  scl [1],
  scl [7],
  scl [-12],
  scl [19]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [48,47], ⟨0, 0, [(47,1),(48,1)]⟩),
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [19,17], ⟨0, 0, [(17,-1),(19,1)]⟩),
  (scl [22,7], ⟨0, 0, [(7,-1),(22,1)]⟩),
  (scl [34,31,7], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [76,1,21,19], ⟨0, 0, [(1,-1),(21,1),(76,1)]⟩),
  (scl [1,28,7,-128], ⟨128, 1, [(1,1),(7,1),(28,1)]⟩),
  (scl [1,28,7,-129], ⟨129, 1, [(1,1),(7,2),(28,1)]⟩),
  (scl [28,7,-127], ⟨127, 1, [(7,1),(28,1)]⟩),
  (scl [128,1,7,-28], ⟨28, 1, [(1,-1),(7,-1),(128,1)]⟩),
  (scl [75,1,21,19,7,-28], ⟨28, 1, [(1,-1),(7,-1),(19,1),(21,1),(75,1)]⟩),
  (scl [70,1,19,16,7,-28], ⟨28, 1, [(1,-1),(7,-1),(16,1),(19,1),(70,1)]⟩),
  (scl [129,1,7,-28], ⟨28, 1, [(1,-1),(7,-2),(129,1)]⟩),
  (scl [51,21,7,-28], ⟨28, 1, [(7,-1),(21,1),(51,1)]⟩),
  (scl [47,21,19,7,-28], ⟨28, 1, [(7,-1),(19,1),(21,1),(47,-1)]⟩),
  (scl [49,19,7,-28], ⟨28, 1, [(7,-1),(19,1),(49,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [-60,1,24,19,7], ⟨60, 1, [(1,1),(7,1),(19,-1),(24,-1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [-91,1,33,23,19], ⟨91, 1, [(1,1),(19,-1),(23,1),(33,-1)]⟩),
  (scl [-54,1,33,19], ⟨54, 1, [(1,-1),(19,1),(33,1)]⟩),
  (scl [19,7,-101], ⟨101, 1, [(7,1),(19,-1)]⟩),
  (scl [-60,1,34], ⟨60, 1, [(1,1),(34,-1)]⟩),
  (scl [-55,1,34,21], ⟨55, 1, [(1,-1),(21,1),(34,1)]⟩),
  (scl [16,7,-92], ⟨92, 1, [(7,1),(16,-1)]⟩),
  (scl [34,19,7,-24], ⟨24, 1, [(7,1),(19,-1),(34,1)]⟩),
  (scl [-59,1,37,16], ⟨59, 1, [(1,1),(16,-1),(37,1)]⟩),
  (scl [-54,1,37,19,16], ⟨54, 1, [(1,-1),(16,1),(19,1),(37,-1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩),
  (scl [-55,1,38,21,19], ⟨55, 1, [(1,-1),(19,1),(21,1),(38,-1)]⟩),
  (scl [-60,1,38,19], ⟨60, 1, [(1,1),(19,-1),(38,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [38,7,-24], ⟨24, 1, [(7,1),(38,-1)]⟩),
  (scl [-75,47,1], ⟨75, 1, [(1,1),(47,-1)]⟩),
  (scl [127,42,21,19], ⟨0, 0, [(19,1),(21,1),(42,-1),(127,-1)]⟩),
  (scl [128,45,1,19], ⟨0, 0, [(1,1),(19,1),(45,1),(128,-1)]⟩),
  (scl [128,-47,1,21,19], ⟨47, 1, [(1,1),(19,1),(21,1),(128,-1)]⟩),
  (scl [128,130,1,-23], ⟨23, 1, [(1,1),(128,-2),(130,1)]⟩),
  (scl [-69,40,1], ⟨69, 1, [(1,1),(40,-1)]⟩),
  (scl [19,14], ⟨0, 0, [(14,-1),(19,1)]⟩),
  (scl [128,1,39,19,16], ⟨0, 0, [(1,1),(16,1),(39,1),(128,-1)]⟩),
  (scl [-91,1,19,16,7], ⟨91, 1, [(1,1),(7,1),(16,-1),(19,-1)]⟩),
  (scl [-58,1,32], ⟨58, 1, [(1,1),(32,-1)]⟩),
  (scl [128,1,32,16,7,-136], ⟨136, 1, [(1,-1),(7,1),(16,1),(32,1),(128,2)]⟩),
  (scl [-71,1,16], ⟨71, 1, [(1,1),(16,-1)]⟩),
  (scl [-44,128,1,16], ⟨44, 1, [(1,-1),(16,-1),(128,1)]⟩),
  (scl [128,1,32,19,16,7,-135], ⟨135, 1, [(1,-1),(7,1),(16,1),(19,1),(32,1),(128,2)]⟩),
  (scl [128,1,32,21,19,16,7,-134], ⟨134, 1, [(1,-1),(7,1),(16,1),(19,1),(21,1),(32,1),(128,2)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [128,1,32,7,-137], ⟨137, 1, [(1,-1),(7,1),(32,1),(128,2)]⟩),
  (scl [-12,128,1,37], ⟨12, 1, [(1,-1),(37,-1),(128,1)]⟩),
  (scl [50,48,19], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩),
  (scl [32,24,16], ⟨0, 0, [(24,-1),(32,1)]⟩),
  (scl [72,1,19], ⟨0, 0, [(1,-1),(19,1),(72,1)]⟩),
  (scl [-65,40,1,19], ⟨65, 1, [(1,-1),(19,1),(40,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [75,-47,1], ⟨47, 1, [(1,1),(75,-1)]⟩),
  (scl [-85,47,1,16,7], ⟨85, 1, [(1,1),(7,1),(16,-1),(47,-1)]⟩),
  (scl [47,27,13], ⟨0, 0, [(27,1),(47,1)]⟩),
  (scl [47,26,13], ⟨0, 0, [(26,-1),(47,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [37,30,7], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [37,24,7], ⟨0, 0, [(7,1),(24,-1),(37,-1)]⟩),
  (scl [44,29,13,7], ⟨0, 0, [(7,1),(13,-1),(29,1),(44,-1)]⟩),
  (scl [45,26,7], ⟨0, 0, [(7,1),(26,-1),(45,-1)]⟩),
  (scl [19,15], ⟨0, 0, [(15,-1),(19,1)]⟩),
  (scl [19,18], ⟨0, 0, [(18,-1),(19,1)]⟩),
  (scl [102,50,1,7], ⟨0, 0, [(50,-1),(102,1)]⟩),
  (scl [80,47,1,19], ⟨0, 0, [(1,1),(47,-1),(80,-1)]⟩),
  (scl [102,48,1,19,7], ⟨0, 0, [(48,1),(102,1)]⟩),
  (scl [103,48,1,19,7], ⟨0, 0, [(48,1),(103,-1)]⟩),
  (scl [-67,48,1,16], ⟨67, 1, [(1,1),(16,-1),(48,1)]⟩),
  (scl [39,26,7], ⟨0, 0, [(7,1),(26,-1),(39,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [-70,41,1], ⟨70, 1, [(1,1),(41,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [60,140,135,7,-34], ⟨34, 2, [(7,-1),(60,-1),(135,1),(140,-2)]⟩),
  (scl [138,7,-139], ⟨139, 1, [(7,-1),(138,1)]⟩),
  (scl [80,103,7], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [80,102,7], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,149,139,-194], ⟨194, 1, [(80,-1),(139,1),(149,1)]⟩),
  (scl [80,19,7,-96], ⟨96, 1, [(7,1),(19,-1),(80,1)]⟩),
  (scl [79,19,7,-95], ⟨95, 1, [(7,-1),(19,1),(79,1)]⟩),
  (scl [51,149,140,-168], ⟨168, 1, [(51,-1),(140,1),(149,1)]⟩),
  (scl [104,-51,139,140,7], ⟨51, 1, [(7,-1),(104,1),(139,-1),(140,2)]⟩),
  (scl [66,-85,7], ⟨85, 1, [(7,1),(66,-1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [37,25,7], ⟨0, 0, [(7,1),(25,-1),(37,-1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [-74,96,7], ⟨74, 1, [(7,1),(96,-1)]⟩),
  (scl [45,25,7], ⟨0, 0, [(7,1),(25,-1),(45,-1)]⟩),
  (scl [52,23,7], ⟨0, 0, [(23,-1),(52,1)]⟩),
  (scl [58,23,7], ⟨0, 0, [(7,1),(23,-1),(58,-1)]⟩),
  (scl [44,24,7], ⟨0, 0, [(7,1),(24,-1),(44,-1)]⟩),
  (scl [64,24,7], ⟨0, 0, [(24,-1),(64,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩),
  (scl [55,36], ⟨0, 0, [(36,1),(55,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [8,7], ⟨0, 0, [(7,1),(8,-1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [49,25,7], ⟨0, 0, [(7,1),(25,-1),(49,-1)]⟩),
  (scl [44,26,7], ⟨0, 0, [(7,1),(26,-1),(44,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [79,1,35,13], ⟨0, 0, [(1,1),(13,-1),(35,-1),(79,1)]⟩),
  (scl [42,39,21], ⟨0, 0, [(21,-1),(39,1),(42,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [32,30], ⟨0, 0, [(30,1),(32,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [40,34,19], ⟨0, 0, [(34,-1),(40,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [40,35,21,19], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [44,34,19], ⟨0, 0, [(19,1),(34,-1),(44,-1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [44,19,-41], ⟨41, 1, [(19,1),(44,-1)]⟩),
  (scl [49,37,28,21,19,-110], ⟨110, 1, [(19,1),(21,-1),(28,-1),(37,-1),(49,2)]⟩),
  (scl [49,44,19,-16], ⟨16, 1, [(19,1),(44,-1),(49,1)]⟩),
  (scl [-44,41,19], ⟨44, 1, [(19,1),(41,-1)]⟩),
  (scl [40,27,21,19], ⟨0, 0, [(27,1),(40,1)]⟩),
  (scl [44,25,19], ⟨0, 0, [(19,1),(25,-1),(44,-1)]⟩),
  (scl [40,26,21,19], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [40,25,19], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [47,21,19,-127], ⟨127, 1, [(19,1),(21,1),(47,-1)]⟩),
  (scl [51,125,37,16], ⟨0, 0, [(37,-1),(51,1),(125,-1)]⟩),
  (scl [51,120,32], ⟨0, 0, [(32,1),(51,1),(120,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [51,38,21,16], ⟨0, 0, [(16,1),(21,-1),(38,1),(51,-1)]⟩),
  (scl [51,-12,33,21,16], ⟨12, 1, [(16,-1),(21,1),(33,1),(51,1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [51,124,23,16], ⟨0, 0, [(23,1),(51,1),(124,-1)]⟩),
  (scl [-12,49,33,19,16], ⟨12, 1, [(16,-1),(19,1),(33,1),(49,1)]⟩),
  (scl [41,19,16,-127], ⟨127, 1, [(16,1),(19,1),(41,-1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [127,39,19,16], ⟨0, 0, [(19,1),(39,1),(127,-1)]⟩),
  (scl [57,81,19,16], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [128,81,34,21,19,16], ⟨0, 0, [(16,1),(19,1),(21,1),(34,-1),(81,1),(128,-1)]⟩),
  (scl [81,42,21,19,16,-139], ⟨139, 1, [(16,1),(19,1),(21,2),(42,-1),(81,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,21,19,16,-140], ⟨140, 1, [(16,1),(19,1),(21,1),(42,-1)]⟩),
  (scl [51,37,21,13], ⟨0, 0, [(13,-1),(21,1),(37,-1),(51,1)]⟩),
  (scl [51,44,21,13], ⟨0, 0, [(13,-1),(21,1),(44,-1),(51,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [-8,44,28,13], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩),
  (scl [24,13,-28], ⟨28, 1, [(13,1),(24,-1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [86,95,37,13], ⟨0, 0, [(13,-1),(86,1),(95,1)]⟩),
  (scl [-62,1,13], ⟨62, 1, [(1,1),(13,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [141,1,7,-179], ⟨179, 1, [(1,2),(7,2),(141,1)]⟩),
  (scl [141,1,13,7,-177], ⟨177, 1, [(1,2),(7,2),(13,2),(141,1)]⟩),
  (scl [141,1,37,7,-178], ⟨178, 1, [(1,1),(7,1),(37,-1),(141,1)]⟩),
  (scl [51,104,1,37,13,7], ⟨0, 0, [(1,1),(7,1),(13,-2),(37,-1),(51,1),(104,-1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (scl [51,103,1], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [127,1,-128], ⟨128, 1, [(1,1),(127,1)]⟩),
  (scl [51,127,101,1,-97], ⟨97, 1, [(1,1),(51,1),(101,1),(127,-1)]⟩),
  (scl [51,127,119,129,1], ⟨0, 0, [(1,-1),(51,1),(119,-1),(127,-2),(129,1)]⟩),
  (scl [116,51,127,129], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [51,127,117,129], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [51,127,118,129], ⟨0, 0, [(51,2),(118,-2),(127,-3),(129,1)]⟩),
  (scl [71,57,51,127], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [51,105,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(105,-1)]⟩),
  (scl [60,-72,23,7], ⟨72, 1, [(7,-1),(23,1),(60,1)]⟩),
  (scl [101,-60,1,28,13], ⟨60, 1, [(1,1),(13,-1),(28,1),(101,1)]⟩),
  (scl [87,95,160,141,37,13], ⟨0, 0, [(87,2),(95,2),(141,-5),(160,1)]⟩),
  (scl [45,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(45,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [51,42,19], ⟨0, 0, [(19,1),(42,-1),(51,-1)]⟩),
  (scl [43,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(43,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [70,51,-55,44,13], ⟨55, 1, [(13,1),(44,1),(51,-1),(70,-1)]⟩),
  (scl [51,27,13], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [65,47,1,21,13], ⟨0, 0, [(1,1),(13,-2),(21,1),(47,-1),(65,1)]⟩),
  (scl [66,47,1,13], ⟨0, 0, [(1,1),(13,-1),(47,-1),(66,1)]⟩),
  (scl [70,47,1,21,13], ⟨0, 0, [(1,1),(13,-1),(21,1),(47,-1),(70,-1)]⟩),
  (scl [127,69,1,13], ⟨0, 0, [(1,1),(13,-2),(69,-1),(127,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [43,35,13], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩),
  (scl [127,43,21], ⟨0, 0, [(21,1),(43,1),(127,-1)]⟩),
  (scl [80,48,1], ⟨0, 0, [(48,1),(80,-1)]⟩),
  (scl [79,48,1], ⟨0, 0, [(48,1),(79,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [43,39,21,13], ⟨0, 0, [(13,-1),(21,1),(39,-1),(43,1)]⟩),
  (scl [82,44,1], ⟨0, 0, [(44,1),(82,1)]⟩),
  (scl [101,47,23,21,13], ⟨0, 0, [(13,-1),(21,1),(23,1),(47,-1),(101,-1)]⟩),
  (scl [103,47,1,7], ⟨0, 0, [(1,1),(47,-1),(103,-1)]⟩),
  (scl [141,1,-160], ⟨160, 1, [(1,2),(141,1)]⟩),
  (scl [141,47,13,179,-201], ⟨201, 2, [(13,2),(47,2),(141,1),(179,1)]⟩),
  (scl [92,13,7], ⟨0, 0, [(7,1),(13,-1),(92,-1)]⟩),
  (scl [116,1,21,7], ⟨0, 0, [(21,-1),(116,1)]⟩),
  (scl [117,1,21,7], ⟨0, 0, [(1,1),(21,-1),(117,-1)]⟩),
  (scl [118,1,21,7], ⟨0, 0, [(7,1),(21,-1),(118,-1)]⟩),
  (scl [120,21,13], ⟨0, 0, [(13,-1),(21,1),(120,1)]⟩),
  (scl [74,43,1], ⟨0, 0, [(43,1),(74,1)]⟩),
  (scl [48,42,13], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  (scl [-56,48,1,13], ⟨56, 1, [(1,1),(13,-1),(48,1)]⟩),
  (scl [121,141,50,13,179], ⟨0, 0, [(13,-4),(50,-2),(121,2),(141,-1),(179,1)]⟩),
  (scl [122,141,50,13,179], ⟨0, 0, [(50,-2),(122,-2),(141,-3),(179,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [141,50,13,123,179], ⟨0, 0, [(13,-1),(50,-2),(123,-2),(141,-2),(179,1)]⟩),
  (scl [126,141,50,13,178,179], ⟨0, 0, [(13,-1),(50,1),(126,1)]⟩),
  (scl [104,160,50,1,179], ⟨0, 0, [(1,6),(50,-2),(104,-2),(160,-3),(179,1)]⟩),
  (scl [90,1,13,7], ⟨0, 0, [(1,1),(7,1),(13,-2),(90,-1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [80,104,141,7], ⟨0, 0, [(7,1),(80,1),(104,-1),(141,-1)]⟩),
  (scl [124,141,50,13,7], ⟨0, 0, [(7,2),(13,1),(50,-2),(124,-2),(141,-1)]⟩),
  (scl [65,55,50,23,7], ⟨0, 0, [(50,1),(55,-1),(65,1)]⟩),
  (scl [125,13,-21], ⟨21, 1, [(13,1),(125,-1)]⟩),
  (scl [45,30,19,7], ⟨0, 0, [(7,1),(19,-1),(30,1),(45,-1)]⟩),
  (scl [35,23,19,7], ⟨0, 0, [(7,-1),(19,1),(23,1),(35,-1)]⟩),
  (scl [70,30,19,7], ⟨0, 0, [(7,1),(19,-1),(30,1),(70,-1)]⟩),
  (scl [70,25,7], ⟨0, 0, [(7,1),(25,-1),(70,-1)]⟩),
  (scl [65,25,7], ⟨0, 0, [(25,-1),(65,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [60,69,19], ⟨0, 0, [(60,1),(69,-1)]⟩),
  (scl [60,71,127,19], ⟨0, 0, [(19,1),(60,1),(71,-1),(127,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [71,55,50,19], ⟨0, 0, [(50,1),(55,-1),(71,-1)]⟩),
  (scl [127,69,55,50,19], ⟨0, 0, [(50,1),(55,-1),(69,-1)]⟩),
  (scl [69,34,19], ⟨0, 0, [(19,1),(34,-1),(69,-1)]⟩),
  (scl [60,80,42,34,19], ⟨0, 0, [(19,1),(42,-1),(80,-1)]⟩),
  (scl [60,79,42,34,19], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [34,23,19,7], ⟨0, 0, [(7,-1),(19,1),(23,1),(34,-1)]⟩),
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [49,31,7], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [51,102,7], ⟨0, 0, [(51,1),(102,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [127,38,-13], ⟨13, 1, [(38,-1),(127,1)]⟩),
  (scl [62,127,1,-38], ⟨38, 1, [(1,-1),(62,1),(127,1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [64,1,39], ⟨0, 0, [(39,1),(64,1)]⟩),
  (scl [69,1,39], ⟨0, 0, [(39,1),(69,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [48,26,7], ⟨0, 0, [(7,1),(26,-1),(48,-1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [32,31], ⟨0, 0, [(31,1),(32,1)]⟩),
  (scl [69,45,1], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [74,35,13], ⟨0, 0, [(35,-1),(74,1)]⟩),
  (scl [67,1,35], ⟨0, 0, [(1,1),(35,-1),(67,-1)]⟩),
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [69,1,23,13,7], ⟨0, 0, [(1,1),(13,-1),(69,-1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [104,50,44,1,23,13,7], ⟨0, 0, [(1,1),(7,1),(13,-1),(44,-1),(50,-1),(104,-1)]⟩),
  (scl [51,104,1,23,13], ⟨0, 0, [(1,1),(13,-2),(23,1),(51,1),(104,-1)]⟩),
  (scl [81,50,1], ⟨0, 0, [(1,-1),(50,1),(81,1)]⟩),
  (scl [50,26,13], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [-67,42,1], ⟨67, 1, [(1,1),(42,-1)]⟩),
  (scl [67,1,-42], ⟨42, 1, [(1,1),(67,-1)]⟩),
  (scl [60,66,21], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [82,1,34,19,7], ⟨0, 0, [(34,-1),(82,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [93,19,7], ⟨0, 0, [(7,-1),(19,1),(93,1)]⟩),
  (scl [70,78,34,19], ⟨0, 0, [(19,1),(34,-1),(70,-1),(78,1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [79,66,19], ⟨0, 0, [(66,-1),(79,1)]⟩),
  (scl [80,66,19], ⟨0, 0, [(19,1),(66,-1),(80,-1)]⟩),
  (scl [86,129,50,34,19,13], ⟨0, 0, [(13,1),(19,3),(34,-2),(50,1),(86,1),(129,-1)]⟩),
  (scl [103,129,42,34,13], ⟨0, 0, [(13,-3),(34,1),(42,-1),(103,-1),(129,1)]⟩),
  (scl [105,128,129,42,34,13], ⟨0, 0, [(13,-1),(34,1),(42,-1),(105,-1),(128,-1),(129,1)]⟩),
  (scl [19,13,179,-202], ⟨202, 1, [(13,2),(19,2),(179,1)]⟩),
  (scl [44,36,19], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [79,84,141,1,19,13,178], ⟨0, 0, [(1,2),(13,1),(19,2),(79,2),(84,-2),(141,1),(178,-2)]⟩),
  (scl [79,85,141,1,19,13,178], ⟨0, 0, [(1,1),(19,1),(79,1),(85,1),(178,-1)]⟩),
  (scl [50,27,19,13,7], ⟨0, 0, [(7,1),(13,-3),(19,1),(27,1),(50,1)]⟩),
  (scl [111,21,19,13], ⟨0, 0, [(13,-2),(19,1),(21,1),(111,1)]⟩),
  (scl [73,19], ⟨0, 0, [(19,-1),(73,1)]⟩),
  (scl [127,19,13,-34], ⟨34, 1, [(13,1),(19,1),(127,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [65,1,30,19,7], ⟨0, 0, [(19,-1),(30,1),(65,1)]⟩),
  (scl [39,29,19,7], ⟨0, 0, [(7,-1),(19,1),(29,-1),(39,1)]⟩),
  (scl [70,1,31,7], ⟨0, 0, [(31,1),(70,-1)]⟩),
  (scl [65,1,31,7], ⟨0, 0, [(31,1),(65,1)]⟩),
  (scl [69,1,25,19,7], ⟨0, 0, [(7,1),(25,-1),(69,-1)]⟩),
  (scl [54,65], ⟨0, 0, [(54,-1),(65,1)]⟩),
  (scl [68,1,19], ⟨0, 0, [(1,-1),(19,1),(68,1)]⟩),
  (scl [70,83,7], ⟨0, 0, [(70,1),(83,1)]⟩),
  (scl [70,89,7], ⟨0, 0, [(70,1),(89,-1)]⟩),
  (scl [70,82,19,7], ⟨0, 0, [(70,1),(82,1)]⟩),
  (scl [70,88,19,7], ⟨0, 0, [(70,1),(88,-1)]⟩),
  (scl [89,1,19,13,7], ⟨0, 0, [(1,1),(7,1),(13,-1),(19,-1),(89,-1)]⟩),
  (scl [42,30,21,19,7], ⟨0, 0, [(7,1),(19,-1),(21,-1),(30,1),(42,1)]⟩),
  (scl [42,25,21,7], ⟨0, 0, [(7,1),(21,-1),(25,-1),(42,1)]⟩),
  (scl [43,31,21,7], ⟨0, 0, [(7,1),(21,-1),(31,1),(43,-1)]⟩),
  (scl [43,27,7], ⟨0, 0, [(27,1),(43,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [43,26,7], ⟨0, 0, [(7,1),(26,-1),(43,-1)]⟩),
  (scl [42,37,21,19,13], ⟨0, 0, [(13,-1),(19,1),(21,1),(37,-1),(42,-1)]⟩),
  (scl [66,1,30,21,19,7], ⟨0, 0, [(1,1),(19,-1),(21,-1),(30,1),(66,1)]⟩),
  (scl [66,1,25,21,7], ⟨0, 0, [(1,1),(21,-1),(25,-1),(66,1)]⟩),
  (scl [87,21,19,7], ⟨0, 0, [(7,-1),(21,1),(87,1)]⟩),
  (scl [86,1,21,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,1),(21,1),(86,1)]⟩),
  (scl [83,1,19,13,7], ⟨0, 0, [(1,1),(7,1),(13,-2),(19,-1),(83,1)]⟩),
  (scl [56,69,21,19], ⟨0, 0, [(56,1),(69,-1)]⟩),
  (scl [66,43,1], ⟨0, 0, [(43,1),(66,1)]⟩),
  (scl [79,42,1,19], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [48,31,21,7], ⟨0, 0, [(7,1),(21,-1),(31,1),(48,-1)]⟩),
  (scl [-91,48,42,1,19,7], ⟨91, 1, [(1,1),(7,1),(19,-1),(42,-1),(48,-1)]⟩),
  (scl [61,-12,1], ⟨12, 1, [(1,1),(61,-1)]⟩),
  (scl [-12,104,42,1,30,19], ⟨12, 1, [(1,1),(19,1),(30,-1),(42,-1),(104,-1)]⟩),
  (scl [71,105,48,1,30,19], ⟨0, 0, [(1,1),(19,-1),(30,1),(48,-1),(71,-1),(105,1)]⟩),
  (scl [81,48,1,19,7,-138], ⟨138, 1, [(1,2),(7,1),(19,1),(48,1),(81,-1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [-12,81,48,1,29,19,7], ⟨12, 1, [(1,1),(7,-1),(19,1),(29,-1),(48,1),(81,-1)]⟩),
  (scl [81,48,1,19,-140], ⟨140, 1, [(1,1),(19,1),(48,1),(81,-1)]⟩),
  (scl [81,149,1,-148], ⟨148, 1, [(1,1),(81,-1),(149,1)]⟩),
  (scl [81,19,7,-97], ⟨97, 1, [(7,1),(19,-1),(81,1)]⟩),
  (scl [126,-91,1,21,19,7], ⟨91, 1, [(1,1),(7,1),(19,-1),(21,-1),(126,-1)]⟩),
  (scl [70,84,21,7], ⟨0, 0, [(21,-1),(70,1),(84,1)]⟩),
  (scl [-81,1,21], ⟨81, 1, [(1,1),(21,-1)]⟩),
  (scl [97,1,19,7,-21], ⟨21, 1, [(1,1),(7,1),(19,-1),(97,-1)]⟩),
  (scl [-12,139,1,29,7], ⟨12, 1, [(1,-1),(7,-1),(29,-1),(139,1)]⟩),
  (scl [105,-12,48,29,19], ⟨12, 1, [(19,1),(29,-1),(48,1),(105,-1)]⟩),
  (scl [126,104,1,16,7], ⟨0, 0, [(7,1),(16,-1),(104,-1),(126,1)]⟩),
  (scl [104,122,48,1,29,19,16,7], ⟨0, 0, [(29,1),(104,1),(122,-1)]⟩),
  (scl [121,104,48,1,29,19,16,7], ⟨0, 0, [(29,1),(104,1),(121,1)]⟩),
  (scl [119,48,23,19], ⟨0, 0, [(23,1),(48,1),(119,-1)]⟩),
  (scl [116,104,48,1,23,19,7], ⟨0, 0, [(23,1),(48,2),(104,-1),(116,1)]⟩),
  (scl [116,105,48,1,23,19,7], ⟨0, 0, [(23,1),(48,2),(116,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [105,48,25,16], ⟨0, 0, [(16,1),(25,-1),(48,-1),(105,1)]⟩),
  (scl [-12,55,48,1,16], ⟨12, 1, [(1,1),(16,-1),(48,1),(55,1)]⟩),
  (scl [111,140,48,1,7,-151], ⟨151, 1, [(1,1),(7,1),(48,-1),(111,1),(140,2)]⟩),
  (scl [106,140,1,19,7], ⟨0, 0, [(19,-1),(106,1),(140,1)]⟩),
  (scl [150,19,-149], ⟨149, 1, [(19,1),(150,1)]⟩),
  (scl [140,1,23,16,-150], ⟨150, 1, [(1,1),(16,1),(23,1),(140,2)]⟩),
  (scl [107,48,1,7], ⟨0, 0, [(48,1),(107,1)]⟩),
  (scl [108,48,1,7], ⟨0, 0, [(48,1),(108,-1)]⟩),
  (scl [115,140,32,19], ⟨0, 0, [(19,-1),(32,1),(115,-1),(140,1)]⟩),
  (scl [153,7,-152], ⟨152, 1, [(7,1),(153,1)]⟩),
  (scl [153,1,-154], ⟨154, 1, [(1,-1),(153,1)]⟩),
  (scl [151,139,1,-23], ⟨23, 1, [(1,1),(139,-2),(151,1)]⟩),
  (scl [120,48,37,19], ⟨0, 0, [(37,-1),(48,1),(120,-1)]⟩),
  (scl [120,48,32,19], ⟨0, 0, [(32,1),(48,1),(120,-1)]⟩),
  (scl [113,1,19,7], ⟨0, 0, [(1,1),(19,-1),(113,-1)]⟩),
  (scl [60,138,139,-135], ⟨135, 1, [(60,-1),(138,1),(139,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [52,115,139,19], ⟨0, 0, [(19,-1),(52,1),(115,-1),(139,1)]⟩),
  (scl [53,115,139,19,16], ⟨0, 0, [(16,-1),(19,-1),(53,1),(115,-1),(139,1)]⟩),
  (scl [58,115,139,19], ⟨0, 0, [(19,-3),(58,-3),(115,-3),(139,1)]⟩),
  (scl [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (scl [91,1,19,7,-16], ⟨16, 1, [(1,1),(7,1),(19,-1),(91,-1)]⟩),
  (scl [71,140,1,39,19], ⟨0, 0, [(1,1),(19,1),(39,1),(71,-1),(140,-1)]⟩),
  (scl [64,1,25,19,7], ⟨0, 0, [(25,-1),(64,1)]⟩),
  (scl [71,1,-16], ⟨16, 1, [(1,1),(71,-1)]⟩),
  (scl [151,140,48,44,19,123], ⟨0, 0, [(44,-1),(48,1),(123,-1),(140,-1),(151,1)]⟩),
  (scl [124,151,140,48,44,1,19], ⟨0, 0, [(1,-1),(44,-1),(48,1),(124,-1),(140,-1),(151,1)]⟩),
  (scl [121,151,48,44,19], ⟨0, 0, [(44,-1),(48,1),(121,1),(151,1)]⟩),
  (scl [125,151,140,48,44,1,19,7], ⟨0, 0, [(44,-1),(48,1),(125,-1)]⟩),
  (scl [122,151,48,44,19], ⟨0, 0, [(44,-1),(48,1),(122,-1),(151,1)]⟩),
  (scl [127,104,-80,7], ⟨80, 1, [(7,-1),(104,1),(127,1)]⟩),
  (scl [74,-50,1,19], ⟨50, 1, [(1,1),(19,-1),(74,1)]⟩),
  (scl [74,127,136,1,-148], ⟨148, 1, [(1,1),(74,1),(127,1),(136,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [127,103,136,1,19,7,-168], ⟨168, 1, [(1,1),(7,1),(19,1),(103,-1),(127,1),(136,1)]⟩),
  (scl [79,127,136,1,19,-168], ⟨168, 1, [(1,1),(19,1),(79,1),(127,1),(136,1)]⟩),
  (scl [50,1,19,7,-96], ⟨96, 1, [(1,1),(7,1),(19,-1),(50,-1)]⟩),
  (scl [53,128,7,-136], ⟨136, 1, [(7,1),(53,1),(128,2)]⟩),
  (scl [126,64,50,1], ⟨0, 0, [(50,-1),(64,1),(126,-1)]⟩),
  (scl [51,66,1,19,-16], ⟨16, 1, [(1,1),(19,-1),(51,1),(66,1)]⟩),
  (scl [51,104,1,7,-139], ⟨139, 1, [(1,2),(7,1),(51,1),(104,-1)]⟩),
  (scl [97,1,19,-105], ⟨105, 1, [(1,-1),(19,1),(97,1)]⟩),
  (scl [65,1,19,-40], ⟨40, 1, [(1,1),(19,-1),(65,1)]⟩),
  (scl [125,48,34], ⟨0, 0, [(34,1),(48,1),(125,-1)]⟩),
  (scl [127,-49,19], ⟨49, 1, [(19,-1),(127,1)]⟩),
  (scl [92,1,21,19,16,-97], ⟨97, 1, [(1,1),(16,1),(19,-1),(21,-1),(92,1)]⟩),
  (scl [92,42,1,24,19,7,123], ⟨0, 0, [(24,1),(42,-1),(123,-1)]⟩),
  (scl [124,42,24,19], ⟨0, 0, [(24,1),(42,-1),(124,-1)]⟩),
  (scl [92,42,1,21,19,7,-138], ⟨138, 1, [(1,1),(7,2),(19,1),(21,1),(42,-1),(92,-1)]⟩),
  (scl [-91,92,1,19], ⟨91, 1, [(1,1),(19,-1),(92,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [69,43,1,21,19], ⟨0, 0, [(43,1),(69,-1)]⟩),
  (scl [121,1,33,21,7], ⟨0, 0, [(21,-1),(121,1)]⟩),
  (scl [125,33,21], ⟨0, 0, [(21,-1),(33,1),(125,-1)]⟩),
  (scl [122,1,33,21,7], ⟨0, 0, [(1,1),(21,-1),(122,-1)]⟩),
  (scl [124,33,21,7], ⟨0, 0, [(7,1),(21,-1),(124,-1)]⟩),
  (scl [1,33,21,7,123], ⟨0, 0, [(7,1),(21,-1),(123,-1)]⟩),
  (scl [59,85,1,23,19,7,123], ⟨0, 0, [(7,-1),(23,1),(85,1),(123,-1)]⟩),
  (scl [70,43,1,21], ⟨0, 0, [(43,1),(70,-1)]⟩),
  (scl [62,90,44,1,23,7], ⟨0, 0, [(1,-1),(7,1),(62,2),(90,-1)]⟩),
  (scl [62,40,1,23,7], ⟨0, 0, [(1,-1),(40,1),(62,1)]⟩),
  (scl [59,40,1], ⟨0, 0, [(1,-1),(40,1),(59,1)]⟩),
  (scl [30,19,7,-39], ⟨39, 1, [(7,1),(19,-1),(30,1)]⟩),
  (scl [43,1,21,19,16,7,-152], ⟨152, 1, [(1,1),(7,1),(16,1),(19,1),(21,1),(43,1)]⟩),
  (scl [-61,43,1,30,21,19,7], ⟨61, 1, [(1,1),(7,1),(19,-1),(21,-1),(30,1),(43,-1)]⟩),
  (scl [120,43,24,19,7], ⟨0, 0, [(7,-1),(24,1),(43,1),(120,-1)]⟩),
  (scl [-61,43,1,25,21,7], ⟨61, 1, [(1,1),(7,1),(21,-1),(25,-1),(43,-1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [-67,45,1,21], ⟨67, 1, [(1,1),(21,-1),(45,1)]⟩),
  (scl [111,152,1,23,21,19,7], ⟨0, 0, [(1,-2),(7,-2),(19,-1),(21,-1),(23,1),(111,-1),(152,1)]⟩),
  (scl [36,21,7,-31], ⟨31, 1, [(7,-1),(21,1),(36,1)]⟩),
  (scl [56,1,21,7,-25], ⟨25, 1, [(1,1),(7,1),(21,-1),(56,-1)]⟩),
  (scl [35,21,7,-25], ⟨25, 1, [(7,1),(21,-1),(35,1)]⟩),
  (scl [29,16,7,-38], ⟨38, 1, [(7,1),(16,-1),(29,1)]⟩),
  (scl [110,-12,21,19,7], ⟨12, 1, [(7,-1),(19,1),(21,1),(110,1)]⟩),
  (scl [106,1,29,19], ⟨0, 0, [(19,-1),(29,1),(106,1)]⟩),
  (scl [107,1,29,21,19,7], ⟨0, 0, [(1,1),(19,-1),(21,-1),(29,1),(107,1)]⟩),
  (scl [108,1,29,21,19,7], ⟨0, 0, [(1,1),(7,1),(19,-1),(21,-1),(29,1),(108,-1)]⟩),
  (scl [114,19,7], ⟨0, 0, [(7,1),(19,-1),(114,-1)]⟩),
  (scl [115,-67,1,29,21,16,7], ⟨67, 1, [(1,1),(7,1),(16,-1),(21,-1),(29,1),(115,1)]⟩),
  (scl [111,120,19], ⟨0, 0, [(111,1),(120,-1)]⟩),
  (scl [111,119,19,7], ⟨0, 0, [(111,1),(119,-1)]⟩),
  (scl [109,1,21,19,7], ⟨0, 0, [(1,1),(7,1),(19,-1),(21,-1),(109,-1)]⟩),
  (scl [106,1,25,16,7], ⟨0, 0, [(25,-1),(106,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [54,1,31,7], ⟨0, 0, [(31,1),(54,1)]⟩),
  (scl [53,1,31,19,7], ⟨0, 0, [(31,1),(53,1)]⟩),
  (scl [52,1,31,19,16,7], ⟨0, 0, [(31,1),(52,1)]⟩),
  (scl [106,1,23,19,7], ⟨0, 0, [(19,-1),(106,1)]⟩),
  (scl [107,1,23,21,19,7], ⟨0, 0, [(1,1),(19,-1),(21,-1),(107,1)]⟩),
  (scl [107,1,25,21,16,7], ⟨0, 0, [(1,1),(21,-1),(25,-1),(107,1)]⟩),
  (scl [108,1,25,21,16,7], ⟨0, 0, [(7,2),(21,-1),(25,-1),(108,-1)]⟩),
  (scl [108,1,23,21,19,7], ⟨0, 0, [(1,1),(7,1),(19,-1),(21,-1),(108,-1)]⟩),
  (scl [112,1,19,7], ⟨0, 0, [(1,1),(19,-1),(112,-1)]⟩),
  (scl [115,1,25,19,16,7,-150], ⟨150, 1, [(1,1),(7,2),(16,2),(19,3),(25,-1),(115,2)]⟩),
  (scl [115,1,25,19,16,7,-153], ⟨153, 1, [(1,1),(7,1),(16,1),(19,2),(25,-1),(115,1)]⟩),
  (scl [115,1,23,19,7,-128], ⟨128, 1, [(1,1),(7,1),(19,1),(23,-1),(115,1)]⟩),
  (scl [152,1,29,19,16,7,-169], ⟨169, 1, [(1,-1),(7,-2),(16,1),(19,1),(29,-1),(152,2)]⟩),
  (scl [152,1,29,7,-173], ⟨173, 1, [(1,-1),(7,-2),(29,-1),(152,2)]⟩),
  (scl [152,1,7,-154], ⟨154, 1, [(1,-1),(7,-1),(152,1)]⟩),
  (scl [152,1,29,16,7,-170], ⟨170, 1, [(1,-1),(7,-2),(16,1),(29,-1),(152,2)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [152,1,29,21,19,16,7,-168], ⟨168, 1, [(1,-1),(7,-2),(16,1),(19,1),(21,1),(29,-1),(152,2)]⟩),
  (scl [29,19,16,7,-34], ⟨34, 1, [(7,-1),(16,1),(19,1),(29,-1)]⟩),
  (scl [107,138,1,32,21,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,-1),(21,-1),(32,1),(107,1),(138,2)]⟩),
  (scl [108,138,1,32,21,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,-1),(21,-1),(32,1),(108,-1),(138,2)]⟩),
  (scl [107,152,1,32,21,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,-1),(21,-1),(32,1),(107,1),(152,2)]⟩),
  (scl [108,152,1,32,21,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,-1),(21,-1),(32,1),(108,-1),(152,2)]⟩),
  (scl [106,152,1,32,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,-1),(32,1),(106,1),(152,2)]⟩),
  (scl [115,152,1,32,19,7], ⟨0, 0, [(19,-1),(32,1),(115,-1)]⟩),
  (scl [107,152,1,37,21,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,-1),(21,-1),(37,-1),(107,1),(152,2)]⟩),
  (scl [108,152,1,37,21,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,-1),(21,-1),(37,-1),(108,-1),(152,2)]⟩),
  (scl [106,152,1,37,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,-1),(37,-1),(106,1),(152,2)]⟩),
  (scl [115,152,1,37,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,-1),(37,-1),(115,-1),(152,1)]⟩),
  (scl [107,129,21,19], ⟨0, 0, [(19,-3),(21,-3),(107,3),(129,1)]⟩),
  (scl [108,129,21,19], ⟨0, 0, [(19,-3),(21,-3),(108,-3),(129,2)]⟩),
  (scl [59,1,-33], ⟨33, 1, [(1,1),(59,-1)]⟩),
  (scl [106,129,19], ⟨0, 0, [(19,-1),(106,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [115,129,1,19,7,-23], ⟨23, 1, [(1,1),(7,2),(19,1),(115,1),(129,-1)]⟩),
  (scl [-51,129,1,21,7], ⟨51, 1, [(1,-1),(7,-1),(21,-1),(129,1)]⟩),
  (scl [136,129,-58,16,7], ⟨58, 1, [(7,-1),(16,1),(129,2),(136,-1)]⟩),
  (scl [58,1,-32], ⟨32, 1, [(1,1),(58,-1)]⟩),
  (scl [78,41,1,16,-127], ⟨127, 1, [(1,1),(16,1),(41,-1),(78,-1)]⟩),
  (scl [44,1,16,-128], ⟨128, 1, [(1,1),(16,1),(44,1)]⟩),
  (scl [54,120,42,1], ⟨0, 0, [(42,-1),(54,1),(120,-1)]⟩),
  (scl [119,21,7], ⟨0, 0, [(7,1),(21,-1),(119,-1)]⟩),
  (scl [42,29,16,-110], ⟨110, 1, [(16,1),(29,-1),(42,-1)]⟩),
  (scl [43,1,21,19,16,-153], ⟨153, 1, [(1,1),(16,1),(19,1),(21,1),(43,1)]⟩),
  (scl [-91,1,34,29], ⟨91, 1, [(1,1),(29,-1),(34,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [49,38,19,16], ⟨0, 0, [(16,1),(19,-1),(38,1),(49,-1)]⟩),
  (scl [49,1,19,-128], ⟨128, 1, [(1,1),(19,1),(49,1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [30,21,19,7,-35], ⟨35, 1, [(7,-1),(19,1),(21,1),(30,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [39,19,7,-30], ⟨30, 1, [(7,-1),(19,1),(39,1)]⟩),
  (scl [25,7,-39], ⟨39, 1, [(7,1),(25,-1)]⟩),
  (scl [51,1,21,-128], ⟨128, 1, [(1,1),(21,1),(51,1)]⟩),
  (scl [77,1,-46], ⟨46, 1, [(1,1),(77,-1)]⟩),
  (scl [-70,49,1,16], ⟨70, 1, [(1,1),(16,-1),(49,1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [139,1,-140], ⟨140, 1, [(1,-1),(139,1)]⟩),
  (scl [-91,41,1,28], ⟨91, 1, [(1,1),(28,-1),(41,-1)]⟩),
  (scl [32,26,21,16], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [92,38,28], ⟨0, 0, [(28,-1),(38,1),(92,-1)]⟩),
  (scl [92,-61,1,37,28,16], ⟨61, 1, [(1,1),(16,-1),(28,-1),(37,1),(92,-1)]⟩),
  (scl [101,41,16,-28], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  (scl [120,1,23,21,7,-128], ⟨128, 1, [(1,1),(7,1),(21,1),(23,-1),(120,1)]⟩),
  (scl [111,128,49,1,21,16,7,-134], ⟨134, 1, [(1,-2),(7,1),(16,1),(21,2),(49,-2),(111,1),(128,3)]⟩),
  (scl [111,-58,49,1,21], ⟨58, 1, [(1,1),(21,-1),(49,1),(111,-1)]⟩),
  (scl [52,128,49,1,21,16,7,-148], ⟨148, 1, [(1,-1),(7,1),(16,1),(21,1),(49,-1),(52,1),(128,3)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [52,128,49,1,16,7,-149], ⟨149, 1, [(1,-1),(7,1),(16,1),(49,-1),(52,1),(128,3)]⟩),
  (scl [52,128,16,7,-150], ⟨150, 1, [(7,1),(16,1),(52,1),(128,2)]⟩),
  (scl [71,127,59,28,16,-130], ⟨130, 1, [(16,1),(28,-1),(59,-1),(71,2),(127,3)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [-86,55,37,7], ⟨86, 1, [(7,1),(37,-1),(55,-1)]⟩),
  (scl [41,27,21], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [139,7,-138], ⟨138, 1, [(7,1),(139,1)]⟩),
  (scl [44,16,7,-28], ⟨28, 1, [(7,-1),(16,1),(44,1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [51,128,130,-61,21,7], ⟨61, 1, [(7,1),(21,-1),(51,-1),(128,2),(130,-1)]⟩),
  (scl [128,120,21,7,-130], ⟨130, 1, [(7,1),(21,1),(120,1),(128,1)]⟩),
  (scl [65,55,21], ⟨0, 0, [(55,-1),(65,1)]⟩),
  (scl [63,127,69,19], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [54,69,19], ⟨0, 0, [(19,1),(54,-1),(69,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [65,59,19], ⟨0, 0, [(19,-1),(59,1),(65,1)]⟩),
  (scl [40,31,19], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [57,65,48,23,21,19,7], ⟨0, 0, [(7,-1),(23,1),(48,2),(57,1),(65,1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [59,118,48,42,23,19,7], ⟨0, 0, [(23,1),(48,1),(118,-1)]⟩),
  (scl [54,78,48,40,23,21,19,7], ⟨0, 0, [(7,-1),(23,1),(40,1),(48,1),(54,-1),(78,-1)]⟩),
  (scl [53,78,48,40,23,21,7], ⟨0, 0, [(7,-1),(23,1),(40,1),(48,1),(53,-1),(78,-1)]⟩),
  (scl [24,7,-38], ⟨38, 1, [(7,1),(24,-1)]⟩),
  (scl [-12,45,24,19,7], ⟨12, 1, [(7,-1),(19,1),(24,1),(45,1)]⟩),
  (scl [60,67,24,21,19,7,-45], ⟨45, 1, [(7,1),(19,-1),(21,1),(24,-1),(60,-1),(67,1)]⟩),
  (scl [60,1,19,-38], ⟨38, 1, [(1,-1),(19,1),(60,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [69,122,137,49,1,21,19], ⟨0, 0, [(1,1),(21,-1),(49,1),(69,-1),(122,-1),(137,1)]⟩),
  (scl [64,122,137,49,1,21,19], ⟨0, 0, [(1,1),(21,-1),(49,1),(64,1),(122,-1),(137,1)]⟩),
  (scl [125,69,137,21,7], ⟨0, 0, [(7,-1),(21,-4),(69,-4),(125,-4),(137,1)]⟩),
  (scl [124,69,137,21], ⟨0, 0, [(21,-5),(69,-5),(124,-5),(137,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [125,64,137,21,7], ⟨0, 0, [(21,-1),(64,1),(125,-1)]⟩),
  (scl [124,64,137,21], ⟨0, 0, [(21,-1),(64,1),(124,-1),(137,1)]⟩),
  (scl [64,137,1,21,123], ⟨0, 0, [(21,-1),(64,1),(123,-1),(137,1)]⟩),
  (scl [69,137,1,21,123], ⟨0, 0, [(21,-1),(69,-1),(123,-1),(137,1)]⟩),
  (scl [121,69,137,49,1,21,19], ⟨0, 0, [(1,1),(21,-1),(49,1),(69,-1),(121,1),(137,1)]⟩),
  (scl [121,64,137,49,1,21,19], ⟨0, 0, [(1,1),(21,-1),(49,1),(64,1),(121,1),(137,1)]⟩),
  (scl [70,90,49,7], ⟨0, 0, [(49,-1),(70,1),(90,-1)]⟩),
  (scl [128,7,-129], ⟨129, 1, [(7,1),(128,1)]⟩),
  (scl [137,49,40,21,19,-148], ⟨148, 1, [(19,2),(21,1),(40,1),(49,1),(137,1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩),
  (scl [60,64,19], ⟨0, 0, [(60,1),(64,1)]⟩),
  (scl [91,1,38,19,-29], ⟨29, 1, [(1,1),(19,-1),(38,1),(91,-1)]⟩),
  (scl [88,-83,19], ⟨83, 1, [(19,1),(88,-1)]⟩),
  (scl [75,-49,1,21], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  (scl [32,25], ⟨0, 0, [(25,-1),(32,1)]⟩),
  (scl [128,44,1,33,-37], ⟨37, 1, [(1,-1),(33,-1),(44,-1),(128,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [40,31], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [127,44,1,32,7,-136], ⟨136, 1, [(1,1),(7,1),(32,1),(44,-1),(127,3)]⟩),
  (scl [138,140,33,-150], ⟨150, 1, [(33,1),(138,1),(140,1)]⟩),
  (scl [74,1,21,-46], ⟨46, 1, [(1,1),(21,-1),(74,1)]⟩),
  (scl [57,1,37,21], ⟨0, 0, [(1,-1),(21,1),(57,1)]⟩),
  (scl [81,1,-21], ⟨21, 1, [(1,1),(81,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [126,127,50,16], ⟨0, 0, [(16,-1),(50,1),(126,1)]⟩),
  (scl [75,105,-70,16,7], ⟨70, 1, [(7,1),(16,-1),(75,1),(105,-1)]⟩),
  (scl [103,50,7], ⟨0, 0, [(7,1),(50,-1),(103,-1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [51,120,34,19,16], ⟨0, 0, [(16,1),(34,-1),(51,-1),(120,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [51,91,-66,7], ⟨66, 1, [(7,1),(51,-1),(91,-1)]⟩),
  (scl [38,26,19], ⟨0, 0, [(19,1),(26,-1),(38,-1)]⟩),
  (scl [37,26,19], ⟨0, 0, [(19,1),(26,-1),(37,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [32,26,19], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [40,35,19], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [40,36,19], ⟨0, 0, [(36,1),(40,1)]⟩),
  (scl [23,7,-37], ⟨37, 1, [(7,1),(23,-1)]⟩),
  (scl [-61,45,1,38,19], ⟨61, 1, [(1,1),(19,-1),(38,1),(45,-1)]⟩),
  (scl [104,50,1,29], ⟨0, 0, [(1,-1),(29,1),(50,1),(104,1)]⟩),
  (scl [79,43,1,19,16], ⟨0, 0, [(43,1),(79,1)]⟩),
  (scl [110,127,151,50,1,19], ⟨0, 0, [(1,-1),(19,-1),(50,-1),(110,-1),(127,-2),(151,1)]⟩),
  (scl [127,118,151,50], ⟨0, 0, [(50,-1),(118,-1),(127,-2),(151,1)]⟩),
  (scl [50,27,19,16], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [79,55,19,16], ⟨0, 0, [(55,-1),(79,1)]⟩),
  (scl [79,126,128,16], ⟨0, 0, [(16,-1),(79,1),(126,1)]⟩),
  (scl [80,55,19,16], ⟨0, 0, [(16,1),(55,-1),(80,-1)]⟩),
  (scl [80,127,128,151,16,123], ⟨0, 0, [(80,1),(123,-1),(127,-1),(128,-1),(151,1)]⟩),
  (scl [80,124,128,151,16], ⟨0, 0, [(80,1),(124,-1),(128,-2),(151,1)]⟩),
  (scl [80,122,128,151,16], ⟨0, 0, [(80,1),(122,-1),(128,-1),(151,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [80,121,128,151,16], ⟨0, 0, [(80,1),(121,1),(128,-1),(151,1)]⟩),
  (scl [80,125,128,151,129,16], ⟨0, 0, [(80,1),(125,-1),(128,-1),(129,-1),(151,1)]⟩),
  (scl [80,116,128,129], ⟨0, 0, [(80,1),(116,1)]⟩),
  (scl [127,111,118,129,19], ⟨0, 0, [(111,1),(118,-1)]⟩),
  (scl [80,108,128,129,19], ⟨0, 0, [(19,-1),(80,1),(108,-1),(128,-1),(129,1)]⟩),
  (scl [80,107,128,129,19], ⟨0, 0, [(19,-1),(80,1),(107,1)]⟩),
  (scl [80,109,128,129,19,16,-33], ⟨33, 1, [(16,1),(19,1),(80,-1),(109,1),(128,1),(129,-1)]⟩),
  (scl [110,119,19], ⟨0, 0, [(110,1),(119,-1)]⟩),
  (scl [110,125,128,129,19,16], ⟨0, 0, [(16,2),(19,2),(110,2),(125,-2),(128,1),(129,-2)]⟩),
  (scl [110,127,128,19,16,123], ⟨0, 0, [(110,1),(123,-1)]⟩),
  (scl [110,124,19,16], ⟨0, 0, [(110,1),(124,-1)]⟩),
  (scl [110,122,128,19,16], ⟨0, 0, [(110,1),(122,-1)]⟩),
  (scl [110,121,128,19,16], ⟨0, 0, [(110,1),(121,1)]⟩),
  (scl [109,85,32,16], ⟨0, 0, [(32,1),(85,1),(109,-1)]⟩),
  (scl [79,127,128,120,32], ⟨0, 0, [(32,-1),(79,1),(120,1)]⟩),
  (scl [127,105,108,128,32,19], ⟨0, 0, [(19,-1),(32,1),(105,1),(108,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [127,107,105,128,32,19], ⟨0, 0, [(19,-1),(32,1),(105,1),(107,1)]⟩),
  (scl [105,109,128,32,19], ⟨0, 0, [(19,-1),(32,1),(105,1),(109,-1)]⟩),
  (scl [110,127,105,32,19], ⟨0, 0, [(19,-1),(32,1),(105,1),(110,-1)]⟩),
  (scl [116,127,105,128,32], ⟨0, 0, [(32,1),(105,1),(116,1)]⟩),
  (scl [79,1,35,19,16], ⟨0, 0, [(35,-1),(79,1)]⟩),
  (scl [80,104,45,19,16,7], ⟨0, 0, [(7,-1),(16,1),(45,1),(80,-1),(104,1)]⟩),
  (scl [80,56,19,16], ⟨0, 0, [(56,1),(80,-1)]⟩),
  (scl [80,57,19,16], ⟨0, 0, [(57,1),(80,-1)]⟩),
  (scl [51,117,138,32], ⟨0, 0, [(32,1),(51,1),(117,-1),(138,1)]⟩),
  (scl [51,118,138,45,32,19,16], ⟨0, 0, [(16,-1),(19,-1),(32,1),(45,-1),(51,1),(118,-1),(138,1)]⟩),
  (scl [51,108,138,32,19], ⟨0, 0, [(19,-1),(32,1),(51,1),(108,-1),(138,1)]⟩),
  (scl [51,107,138,32,19], ⟨0, 0, [(19,-1),(32,1),(51,1),(107,1),(138,1)]⟩),
  (scl [116,51,138,32], ⟨0, 0, [(32,1),(51,1),(116,1),(138,1)]⟩),
  (scl [63,69,23,19,7], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [62,69,23,7], ⟨0, 0, [(62,1),(69,-1)]⟩),
  (scl [70,19,16,7,-129], ⟨129, 1, [(7,1),(16,1),(19,1),(70,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [121,47,1,23,19,16], ⟨0, 0, [(47,-1),(121,1)]⟩),
  (scl [126,47,45], ⟨0, 0, [(45,1),(47,1),(126,1)]⟩),
  (scl [122,47,45,1,23,19,16], ⟨0, 0, [(23,1),(45,1),(47,-1),(122,-1)]⟩),
  (scl [104,50,45,1,19,16,7], ⟨0, 0, [(1,-1),(7,-1),(16,1),(45,1),(50,1),(104,1)]⟩),
  (scl [79,110,1,23,19], ⟨0, 0, [(23,-1),(79,1),(110,1)]⟩),
  (scl [79,111,1,23,19,7], ⟨0, 0, [(23,-1),(79,1),(111,1)]⟩),
  (scl [79,108,45,23,16], ⟨0, 0, [(23,1),(45,1),(79,-1),(108,-1)]⟩),
  (scl [79,107,45,23,16], ⟨0, 0, [(23,1),(45,1),(79,-1),(107,1)]⟩),
  (scl [79,109,23,19], ⟨0, 0, [(23,-1),(79,1),(109,1)]⟩),
  (scl [45,1,19,16,7,-138], ⟨138, 1, [(1,1),(7,1),(16,1),(19,1),(45,1)]⟩),
  (scl [80,104,-70,1,19,16,7], ⟨70, 1, [(1,1),(7,1),(16,-1),(19,-1),(80,1),(104,-1)]⟩),
  (scl [80,105,1,7], ⟨0, 0, [(1,1),(7,-1),(80,-1),(105,1)]⟩),
  (scl [117,19,-107], ⟨107, 1, [(19,1),(117,-1)]⟩),
  (scl [121,128,119,16], ⟨0, 0, [(119,1),(121,1)]⟩),
  (scl [102,85,19,16], ⟨0, 0, [(85,1),(102,1)]⟩),
  (scl [127,150,50,19,-168], ⟨168, 1, [(19,1),(50,1),(127,1),(150,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [85,50,1,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,1),(50,1),(85,1)]⟩),
  (scl [127,87,50,19,7], ⟨0, 0, [(7,-1),(50,1),(87,1)]⟩),
  (scl [-91,84,50], ⟨91, 1, [(50,1),(84,-1)]⟩),
  (scl [79,127,150,1,123], ⟨0, 0, [(1,-1),(79,-1),(123,-1),(127,-2),(150,1)]⟩),
  (scl [79,127,122,150,1], ⟨0, 0, [(1,-1),(79,-1),(122,-1),(127,-1),(150,1)]⟩),
  (scl [79,124,127,150,1], ⟨0, 0, [(1,-2),(79,-1),(124,-1),(127,-2),(150,1)]⟩),
  (scl [79,121,127,150,1], ⟨0, 0, [(1,-1),(79,-1),(121,1),(127,-1),(150,1)]⟩),
  (scl [79,125,127,150,1,7], ⟨0, 0, [(1,-2),(7,-1),(79,-1),(125,-1),(127,-2),(150,1)]⟩),
  (scl [102,42,1,19,7], ⟨0, 0, [(42,-1),(102,1)]⟩),
  (scl [80,42,1,19], ⟨0, 0, [(1,1),(42,-1),(80,-1)]⟩),
  (scl [79,126,40,1], ⟨0, 0, [(40,-1),(79,1),(126,1)]⟩),
  (scl [128,1,-127], ⟨127, 1, [(1,-1),(128,1)]⟩),
  (scl [80,127,137,40,1,19,-168], ⟨168, 1, [(1,1),(19,1),(40,1),(80,-1),(127,2),(137,1)]⟩),
  (scl [127,137,40,19,-149], ⟨149, 1, [(19,1),(40,1),(127,1),(137,1)]⟩),
  (scl [80,110,52,19,7], ⟨0, 0, [(7,1),(19,-2),(52,1),(80,1),(110,-1)]⟩),
  (scl [80,52,109,1,19,7], ⟨0, 0, [(19,-1),(52,1),(80,1),(109,-1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [127,136,40,1,-23], ⟨23, 1, [(1,-1),(40,-1),(127,-3),(136,1)]⟩),
  (scl [57,50,40,1,19], ⟨0, 0, [(1,-1),(40,1),(50,1),(57,1)]⟩),
  (scl [51,55,40,1,23,19,7], ⟨0, 0, [(1,-1),(19,1),(40,1),(55,-1)]⟩),
  (scl [62,51,105,44,1,23,7], ⟨0, 0, [(1,-1),(7,1),(44,-1),(51,1),(62,1),(105,-1)]⟩),
  (scl [51,105,55,44,1,23,19,7], ⟨0, 0, [(1,-1),(7,1),(23,1),(44,-1),(51,1),(55,-1),(105,-2)]⟩),
  (scl [140,1,23,-151], ⟨151, 1, [(1,1),(23,1),(140,2)]⟩),
  (scl [51,140,44,1,23,19,-194], ⟨194, 1, [(1,1),(19,1),(23,1),(44,-1),(51,-1),(140,4)]⟩),
  (scl [140,44,1,23,-170], ⟨170, 1, [(1,1),(23,1),(44,-1),(140,3)]⟩),
  (scl [140,44,1,23,19,-169], ⟨169, 1, [(1,1),(19,1),(23,1),(44,-1),(140,3)]⟩),
  (scl [51,53,105,44,1,23], ⟨0, 0, [(23,-1),(44,1),(51,-1),(53,1),(105,1)]⟩),
  (scl [63,44,1,19], ⟨0, 0, [(1,-1),(19,1),(63,1)]⟩),
  (scl [62,86,50,37,19,7], ⟨0, 0, [(7,-1),(37,1),(50,1),(62,-1),(86,1)]⟩),
  (scl [62,87,50,1,37,19,7], ⟨0, 0, [(7,-1),(50,1),(87,1)]⟩),
  (scl [55,50,44,1,37,19], ⟨0, 0, [(1,-1),(19,1),(50,1),(55,-1)]⟩),
  (scl [53,104,50,44,37,7], ⟨0, 0, [(7,-1),(37,1),(44,1),(50,1),(53,1),(104,1)]⟩),
  (scl [70,127,86,50,7], ⟨0, 0, [(7,-1),(50,1),(70,-1),(86,1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [127,69,137,1,-150], ⟨150, 1, [(1,1),(69,-1),(127,1),(137,1)]⟩),
  (scl [127,64,137,50,1,123], ⟨0, 0, [(1,1),(50,-1),(64,1),(123,-1),(127,-1),(137,1)]⟩),
  (scl [64,122,137,50,1], ⟨0, 0, [(50,-1),(64,1),(122,-1),(137,1)]⟩),
  (scl [124,127,64,137,50], ⟨0, 0, [(50,-1),(64,1),(124,-1)]⟩),
  (scl [121,64,137,50,1], ⟨0, 0, [(50,-1),(64,1),(121,1),(137,1)]⟩),
  (scl [125,127,64,137,50,7], ⟨0, 0, [(50,-1),(64,1),(125,-1)]⟩),
  (scl [57,51,69,23,19,7], ⟨0, 0, [(57,1),(69,-1)]⟩),
  (scl [62,78,40,23,19,7], ⟨0, 0, [(19,-1),(40,1),(62,1),(78,-1)]⟩),
  (scl [63,78,40,23,7], ⟨0, 0, [(40,1),(63,1),(78,-1)]⟩),
  (scl [51,26,19], ⟨0, 0, [(19,1),(26,-1),(51,-1)]⟩),
  (scl [59,-85,47,37,7], ⟨85, 1, [(7,1),(37,-1),(47,-1),(59,1)]⟩),
  (scl [70,54,-12], ⟨12, 1, [(54,1),(70,1)]⟩),
  (scl [54,105,-70,47,37,19,7], ⟨70, 1, [(7,1),(19,1),(37,-1),(47,-1),(54,-1),(105,-1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [51,35,19], ⟨0, 0, [(19,1),(35,-1),(51,-1)]⟩),
  (scl [80,127,-50,128], ⟨50, 1, [(80,-1),(127,-1),(128,1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [79,128,135,-168], ⟨168, 1, [(79,1),(128,1),(135,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [126,33,29,21,7], ⟨0, 0, [(21,-1),(29,1),(33,1),(126,-1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [120,50,33,16], ⟨0, 0, [(33,-1),(50,1),(120,1)]⟩),
  (scl [128,102,135,7,-194], ⟨194, 1, [(7,1),(102,1),(128,1),(135,1)]⟩),
  (scl [70,74,80,1,16,-127], ⟨127, 1, [(1,-1),(16,1),(70,1),(74,1),(80,1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [105,50,7], ⟨0, 0, [(7,-1),(50,1),(105,1)]⟩),
  (scl [51,122,140,1,33,7], ⟨0, 0, [(33,1),(51,1),(122,-1),(140,1)]⟩),
  (scl [53,40,1,23,7,-129], ⟨129, 1, [(1,2),(7,2),(23,-1),(40,-1),(53,1)]⟩),
  (scl [57,50,49,44,1], ⟨0, 0, [(1,-1),(50,1),(57,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-17],[216,219]),
  (scl [-22],[214,220]),
  (scl [-34,-31],[214,221]),
  (scl [-76,-21],[213,216,222]),
  (scl [-28,128],[213,214,223]),
  (scl [-28,129],[213,214,224]),
  (scl [-28,127],[214,225]),
  (scl [-128,28],[213,214,226]),
  (scl [-75,-21,28],[213,216,214,227]),
  (scl [-70,-16,28],[213,216,214,228]),
  (scl [-129,28],[213,214,229]),
  (scl [-51,-21,28],[214,230]),
  (scl [-47,-21,28],[216,214,231]),
  (scl [-49,28],[216,214,232]),
  (scl [60,-24],[213,216,214,233]),
  (scl [-46],[216,235]),
  (scl [91,-33,-23],[213,216,236]),
  (scl [54,-33],[213,216,237]),
  (scl [101],[216,214,238]),
  (scl [60,-34],[213,239]),
  (scl [55,-34,-21],[213,240]),
  (scl [-16,92],[214,241]),
  (scl [-34,24],[216,214,242]),
  (scl [59,-37,-16],[213,243]),
  (scl [54,-37,-16],[213,216,244]),
  (scl [55,-38,-21],[213,216,247]),
  (scl [60,-38],[213,216,248]),
  (scl [-38,24],[214,249])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [75,-47],[213,250]),
  (scl [-127,-42,-21],[216,251]),
  (scl [-128,-45],[213,216,252]),
  (scl [-128,47,-21],[213,216,253]),
  (scl [-128,-130,23],[213,254]),
  (scl [69,-40],[213,255]),
  (scl [-14],[216,256]),
  (scl [-128,-39,-16],[213,216,257]),
  (scl [91,-16],[213,216,214,258]),
  (scl [58,-32],[213,259]),
  (scl [-128,-32,-16,136],[213,214,260]),
  (scl [71,-16],[213,261]),
  (scl [44,-128,-16],[213,262]),
  (scl [-128,-32,-16,135],[213,216,214,263]),
  (scl [-128,-32,-21,-16,134],[213,216,214,264]),
  (scl [-128,-32,137],[213,214,265]),
  (scl [-128,-37],[215,213,266]),
  (scl [-50,-48],[216,267]),
  (scl [-72],[213,216,274]),
  (scl [65,-40],[213,216,275]),
  (scl [-75,47],[213,277]),
  (scl [85,-47,-16],[213,214,278]),
  (scl [-37,-30],[214,282]),
  (scl [-37,-24],[214,283]),
  (scl [-44,-29,-13],[214,284]),
  (scl [-45,-26],[214,285]),
  (scl [-15],[216,286]),
  (scl [-18],[216,287])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-102,-50],[213,214,288]),
  (scl [-80,-47],[213,216,289]),
  (scl [-102,-48],[213,216,214,290]),
  (scl [-103,-48],[213,216,214,291]),
  (scl [67,-48,-16],[213,292]),
  (scl [-39,-26],[214,293]),
  (scl [70,-41],[213,296]),
  (scl [-60,-140,-135,34],[214,299]),
  (scl [-138,139],[214,300]),
  (scl [-80,-103],[214,301]),
  (scl [-80,-102],[214,302]),
  (scl [-80,96],[216,214,305]),
  (scl [-79,95],[216,214,306]),
  (scl [-104,51,-139,-140],[214,308]),
  (scl [-66,85],[214,309]),
  (scl [-37,-25],[214,311]),
  (scl [74,-96],[214,313]),
  (scl [-45,-25],[214,314]),
  (scl [-52,-23],[214,315]),
  (scl [-58,-23],[214,316]),
  (scl [-44,-24],[214,317]),
  (scl [-64,-24],[214,318]),
  (scl [-8],[214,345]),
  (scl [-49,-25],[214,347]),
  (scl [-44,-26],[214,348]),
  (scl [-79,-35,-13],[213,351]),
  (scl [-40,-34],[216,360]),
  (scl [-40,-35,-21],[216,361])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-44,-34],[216,363]),
  (scl [-44,41],[216,365]),
  (scl [-49,-37,-28,-21,110],[216,366]),
  (scl [-49,-44,16],[216,367]),
  (scl [44,-41],[216,368]),
  (scl [-40,-27,-21],[216,369]),
  (scl [-44,-25],[216,370]),
  (scl [-40,-26,-21],[216,371]),
  (scl [-40,-25],[216,372]),
  (scl [-47,-21,127],[216,374]),
  (scl [-51,-33,-21,-16],[215,378]),
  (scl [-49,-33,-16],[215,216,382]),
  (scl [-41,-16,127],[216,383]),
  (scl [-127,-39,-16],[216,385]),
  (scl [-57,-81,-16],[216,386]),
  (scl [-128,-81,-34,-21,-16],[216,387]),
  (scl [-81,-42,-21,-16,139],[216,388]),
  (scl [-42,-21,-16,140],[216,390]),
  (scl [-44,-28,-13],[1001,395]),
  (scl [62,-13],[213,399]),
  (scl [-141,179],[213,214,401]),
  (scl [-141,-13,177],[213,214,402]),
  (scl [-141,-37,178],[213,214,403]),
  (scl [-51,-104,-37,-13],[213,214,404]),
  (scl [-51,-103],[213,411]),
  (scl [-127,128],[213,412]),
  (scl [-51,-127,97],[941,213,413]),
  (scl [-51,-127,-119,-129],[213,414])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-60,-23],[969,214,421]),
  (scl [60,-28,-13],[941,213,422]),
  (scl [-45,-37,-13],[216,424]),
  (scl [-51,-42],[216,425]),
  (scl [-43,-37,-13],[216,426]),
  (scl [-65,-47,-21,-13],[213,431]),
  (scl [-66,-47,-13],[213,432]),
  (scl [-70,-47,-21,-13],[213,433]),
  (scl [-127,-69,-13],[213,434]),
  (scl [-80,-48],[213,439]),
  (scl [-79,-48],[213,440]),
  (scl [-82,-44],[213,442]),
  (scl [-47,-23,-21,-13],[941,443]),
  (scl [-103,-47],[213,214,444]),
  (scl [-141,160],[213,445]),
  (scl [-92,-13],[214,447]),
  (scl [-116,-21],[213,214,448]),
  (scl [-117,-21],[213,214,449]),
  (scl [-118,-21],[213,214,450]),
  (scl [-74,-43],[213,452]),
  (scl [56,-48,-13],[213,454]),
  (scl [-104,-160,-50,-179],[213,459]),
  (scl [-90,-13],[213,214,460]),
  (scl [-80,-104,-141],[214,464]),
  (scl [-124,-141,-50,-13],[214,465]),
  (scl [-65,-55,-50,-23],[214,466]),
  (scl [-45,-30],[216,214,468]),
  (scl [-35,-23],[216,214,469])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-70,-30],[216,214,470]),
  (scl [-70,-25],[214,471]),
  (scl [-65,-25],[214,472]),
  (scl [-60,-69],[216,473]),
  (scl [-60,-71,-127],[216,474]),
  (scl [-71,-55,-50],[216,480]),
  (scl [-127,-69,-55,-50],[216,481]),
  (scl [-69,-34],[216,482]),
  (scl [-60,-80,-42,-34],[216,483]),
  (scl [-60,-79,-42,-34],[216,484]),
  (scl [-34,-23],[216,214,485]),
  (scl [-49,-31],[214,487]),
  (scl [-51,-102],[214,488]),
  (scl [-62,-127,38],[213,490]),
  (scl [-64,-39],[213,493]),
  (scl [-69,-39],[213,494]),
  (scl [-48,-26],[214,500]),
  (scl [-69,-45],[213,503]),
  (scl [-67,-35],[213,506]),
  (scl [-69,-23,-13],[213,214,509]),
  (scl [-104,-50,-44,-23,-13],[213,214,511]),
  (scl [-51,-104,-23,-13],[213,512]),
  (scl [-81,-50],[213,513]),
  (scl [67,-42],[213,515]),
  (scl [-67,42],[213,516]),
  (scl [-82,-34],[213,216,214,520]),
  (scl [-93],[216,214,521]),
  (scl [-70,-78,-34],[216,522])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-79,-66],[216,524]),
  (scl [-80,-66],[216,525]),
  (scl [-86,-129,-50,-34,-13],[216,526]),
  (scl [-13,-179,202],[216,529]),
  (scl [-44,-36],[216,530]),
  (scl [-79,-84,-141,-13,-178],[213,216,531]),
  (scl [-79,-85,-141,-13,-178],[213,216,532]),
  (scl [-50,-27,-13],[216,214,533]),
  (scl [-111,-21,-13],[216,534]),
  (scl [-73],[216,535]),
  (scl [-127,-13,34],[216,536]),
  (scl [-65,-30],[213,216,214,537]),
  (scl [-39,-29],[216,214,538]),
  (scl [-70,-31],[213,214,539]),
  (scl [-65,-31],[213,214,540]),
  (scl [-69,-25],[213,216,214,541]),
  (scl [-68],[213,216,543]),
  (scl [-70,-83],[214,544]),
  (scl [-70,-89],[214,545]),
  (scl [-70,-82],[216,214,546]),
  (scl [-70,-88],[216,214,547]),
  (scl [-89,-13],[213,216,214,548]),
  (scl [-42,-30,-21],[216,214,549]),
  (scl [-42,-25,-21],[214,550]),
  (scl [-43,-31,-21],[214,551]),
  (scl [-43,-27],[214,552]),
  (scl [-43,-26],[214,553]),
  (scl [-42,-37,-21,-13],[216,554])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-66,-30,-21],[213,216,214,555]),
  (scl [-66,-25,-21],[213,214,556]),
  (scl [-87,-21],[216,214,557]),
  (scl [-86,-21],[213,216,214,558]),
  (scl [-83,-13],[213,216,214,559]),
  (scl [-56,-69,-21],[216,560]),
  (scl [-66,-43],[213,561]),
  (scl [-79,-42],[213,216,562]),
  (scl [-48,-31,-21],[214,563]),
  (scl [91,-48,-42],[213,216,214,564]),
  (scl [-61],[215,213,565]),
  (scl [-104,-42,-30],[215,213,216,566]),
  (scl [-71,-105,-48,-30],[213,216,567]),
  (scl [-81,-48,138],[213,216,214,568]),
  (scl [-81,-48,-29],[215,213,216,214,569]),
  (scl [-81,-48,140],[213,216,570]),
  (scl [-81,-149,148],[213,571]),
  (scl [-81,97],[216,214,572]),
  (scl [-126,91,-21],[213,216,214,573]),
  (scl [-70,-84,-21],[214,574]),
  (scl [81,-21],[213,575]),
  (scl [-97,21],[213,216,214,576]),
  (scl [-139,-29],[215,213,214,577]),
  (scl [-105,-48,-29],[215,216,578]),
  (scl [-126,-104,-16],[213,214,579]),
  (scl [-104,-122,-48,-29,-16],[213,216,214,580]),
  (scl [-121,-104,-48,-29,-16],[213,216,214,581]),
  (scl [-119,-48,-23],[216,582])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-116,-104,-48,-23],[213,216,214,583]),
  (scl [-116,-105,-48,-23],[213,216,214,584]),
  (scl [-55,-48,-16],[215,213,586]),
  (scl [-111,-140,-48,151],[213,214,587]),
  (scl [-106,-140],[213,216,214,588]),
  (scl [-150,149],[216,589]),
  (scl [-140,-23,-16,150],[213,590]),
  (scl [-107,-48],[213,214,591]),
  (scl [-108,-48],[213,214,592]),
  (scl [-115,-140,-32],[216,593]),
  (scl [-153,152],[214,594]),
  (scl [-153,154],[213,595]),
  (scl [-151,-139,23],[213,596]),
  (scl [-120,-48,-37],[216,597]),
  (scl [-120,-48,-32],[216,598]),
  (scl [-113],[213,216,214,599]),
  (scl [-52,-115,-139],[216,601]),
  (scl [-53,-115,-139,-16],[216,602]),
  (scl [-58,-115,-139],[216,603]),
  (scl [-91,16],[213,216,214,605]),
  (scl [-71,-140,-39],[213,216,606]),
  (scl [-64,-25],[213,216,214,607]),
  (scl [-71,16],[213,608]),
  (scl [-151,-140,-48,-44,-123],[216,609]),
  (scl [-124,-151,-140,-48,-44],[213,216,610]),
  (scl [-121,-151,-48,-44],[216,611]),
  (scl [-125,-151,-140,-48,-44],[213,216,214,612]),
  (scl [-122,-151,-48,-44],[216,613])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-127,-104,80],[214,614]),
  (scl [-74,50],[213,216,615]),
  (scl [-74,-127,-136,148],[213,616]),
  (scl [-127,-103,-136,168],[213,216,214,617]),
  (scl [-79,-127,-136,168],[213,216,618]),
  (scl [-50,96],[213,216,214,619]),
  (scl [-53,-128,136],[214,620]),
  (scl [-126,-64,-50],[213,621]),
  (scl [-51,-66,16],[213,216,622]),
  (scl [-51,-104,139],[213,214,623]),
  (scl [-97,105],[213,216,624]),
  (scl [-65,40],[213,216,625]),
  (scl [-127,49],[216,627]),
  (scl [-92,-21,-16,97],[213,216,628]),
  (scl [-92,-42,-24,-123],[213,216,214,629]),
  (scl [-124,-42,-24],[216,630]),
  (scl [-92,-42,-21,138],[213,216,214,631]),
  (scl [91,-92],[213,216,632]),
  (scl [-69,-43,-21],[213,216,633]),
  (scl [-121,-33,-21],[213,214,634]),
  (scl [-122,-33,-21],[213,214,636]),
  (scl [-124,-33,-21],[214,637]),
  (scl [-33,-21,-123],[213,214,638]),
  (scl [-59,-85,-23,-123],[213,216,214,639]),
  (scl [-70,-43,-21],[213,640]),
  (scl [-62,-90,-44,-23],[213,214,641]),
  (scl [-62,-40,-23],[213,214,642]),
  (scl [-59,-40],[213,643])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-30,39],[216,214,644]),
  (scl [-43,-21,-16,152],[213,216,214,645]),
  (scl [-43,-30,-21],[1129,213,216,214,646]),
  (scl [-120,-43,-24],[216,214,647]),
  (scl [-43,-25,-21],[1129,213,214,648]),
  (scl [67,-45,-21],[213,649]),
  (scl [-111,-152,-23,-21],[213,216,214,650]),
  (scl [-36,-21,31],[214,651]),
  (scl [-56,-21,25],[213,214,652]),
  (scl [-35,-21,25],[214,653]),
  (scl [-29,-16,38],[214,654]),
  (scl [-110,-21],[215,216,214,655]),
  (scl [-106,-29],[213,216,656]),
  (scl [-107,-29,-21],[213,216,214,657]),
  (scl [-108,-29,-21],[213,216,214,658]),
  (scl [-114],[216,214,659]),
  (scl [-115,67,-29,-21,-16],[213,214,660]),
  (scl [-111,-120],[216,661]),
  (scl [-111,-119],[216,214,662]),
  (scl [-109,-21],[213,216,214,663]),
  (scl [-106,-25,-16],[213,214,664]),
  (scl [-54,-31],[213,214,665]),
  (scl [-53,-31],[213,216,214,666]),
  (scl [-52,-31,-16],[213,216,214,667]),
  (scl [-106,-23],[213,216,214,668]),
  (scl [-107,-23,-21],[213,216,214,669]),
  (scl [-107,-25,-21,-16],[213,214,670]),
  (scl [-108,-25,-21,-16],[213,214,671])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-108,-23,-21],[213,216,214,672]),
  (scl [-112],[213,216,214,673]),
  (scl [-115,-25,-16,150],[213,216,214,674]),
  (scl [-115,-25,-16,153],[213,216,214,675]),
  (scl [-115,-23,128],[213,216,214,676]),
  (scl [-152,-29,-16,169],[213,216,214,677]),
  (scl [-152,-29,173],[213,214,678]),
  (scl [-152,154],[213,214,679]),
  (scl [-152,-29,-16,170],[213,214,680]),
  (scl [-152,-29,-21,-16,168],[213,216,214,681]),
  (scl [-29,-16,34],[216,214,682]),
  (scl [-107,-138,-32,-21],[213,216,214,683]),
  (scl [-108,-138,-32,-21],[213,216,214,684]),
  (scl [-107,-152,-32,-21],[213,216,214,685]),
  (scl [-108,-152,-32,-21],[213,216,214,686]),
  (scl [-106,-152,-32],[213,216,214,687]),
  (scl [-115,-152,-32],[213,216,214,688]),
  (scl [-107,-152,-37,-21],[213,216,214,689]),
  (scl [-108,-152,-37,-21],[213,216,214,690]),
  (scl [-106,-152,-37],[213,216,214,691]),
  (scl [-115,-152,-37],[213,216,214,692]),
  (scl [-107,-129,-21],[216,693]),
  (scl [-108,-129,-21],[216,694]),
  (scl [-59,33],[213,695]),
  (scl [-106,-129],[216,696]),
  (scl [-115,-129,23],[213,216,214,697]),
  (scl [51,-129,-21],[213,214,698]),
  (scl [-136,-129,58,-16],[214,699])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-58,32],[213,700]),
  (scl [-78,-41,-16,127],[213,701]),
  (scl [-44,-16,128],[213,702]),
  (scl [-54,-120,-42],[213,703]),
  (scl [-119,-21],[214,704]),
  (scl [-43,-21,-16,153],[213,216,706]),
  (scl [91,-34,-29],[213,707]),
  (scl [-49,-38,-16],[216,709]),
  (scl [-49,128],[213,216,710]),
  (scl [-54,-49,-16],[1129,711]),
  (scl [-30,-21,35],[216,214,712]),
  (scl [-39,30],[216,214,713]),
  (scl [-25,39],[214,714]),
  (scl [-51,-21,128],[213,715]),
  (scl [-77],[213,938,716]),
  (scl [70,-49,-16],[213,717]),
  (scl [-139,140],[213,719]),
  (scl [91,-41,-28],[213,720]),
  (scl [-92,-37,-28,-16],[1129,213,723]),
  (scl [-41,-16,28],[941,724]),
  (scl [-120,-23,-21,128],[213,214,725]),
  (scl [-111,-128,-49,-21,-16,134],[213,214,726]),
  (scl [-111,58,-49,-21],[213,727]),
  (scl [-52,-128,-49,-21,-16,148],[213,214,728]),
  (scl [-52,-128,-49,-16,149],[213,214,729]),
  (scl [-52,-128,-16,150],[214,730]),
  (scl [86,-55,-37],[214,733]),
  (scl [-139,138],[214,737])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-44,-16,28],[214,738]),
  (scl [-51,-128,-130,-21],[1129,214,740]),
  (scl [-128,-120,-21,130],[214,741]),
  (scl [-63,-127,-69],[216,743]),
  (scl [-54,-69],[216,744]),
  (scl [-65,-59],[216,745]),
  (scl [-40,-31],[216,746]),
  (scl [-57,-65,-48,-23,-21],[216,214,747]),
  (scl [-59,-118,-48,-42,-23],[216,214,749]),
  (scl [-54,-78,-48,-40,-23,-21],[216,214,750]),
  (scl [-53,-78,-48,-40,-23,-21],[214,751]),
  (scl [-24,38],[214,752]),
  (scl [-45,-24],[215,216,214,753]),
  (scl [-60,-67,-24,-21,45],[216,214,754]),
  (scl [-60,38],[213,216,755]),
  (scl [-69,-122,-137,-49,-21],[213,216,757]),
  (scl [-64,-122,-137,-49,-21],[213,216,758]),
  (scl [-125,-69,-137,-21],[214,759]),
  (scl [-125,-64,-137,-21],[214,761]),
  (scl [-64,-137,-21,-123],[213,763]),
  (scl [-69,-137,-21,-123],[213,764]),
  (scl [-121,-69,-137,-49,-21],[213,216,765]),
  (scl [-121,-64,-137,-49,-21],[213,216,766]),
  (scl [-70,-90,-49],[214,767]),
  (scl [-128,129],[214,768]),
  (scl [-137,-49,-40,-21,148],[216,769]),
  (scl [-60,-64],[216,771]),
  (scl [-91,-38,29],[213,216,772])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-88,83],[216,773]),
  (scl [-75,49,-21],[213,774]),
  (scl [-128,-44,-33,37],[213,776]),
  (scl [-127,-44,-32,136],[213,214,778]),
  (scl [-74,-21],[213,938,780]),
  (scl [-57,-37,-21],[213,781]),
  (scl [-81,21],[213,782]),
  (scl [-75,-105,70,-16],[214,785]),
  (scl [-103,-50],[214,786]),
  (scl [-51,-120,-34,-16],[216,788]),
  (scl [-51,-91,66],[214,790]),
  (scl [-38,-26],[216,791]),
  (scl [-37,-26],[216,792]),
  (scl [-32,-26],[216,793]),
  (scl [-40,-35],[216,794]),
  (scl [-40,-36],[216,795]),
  (scl [-23,37],[214,796]),
  (scl [-45,-38],[1129,213,216,797]),
  (scl [-104,-50,-29],[213,798]),
  (scl [-79,-43,-16],[213,216,799]),
  (scl [-110,-127,-151,-50],[213,216,800]),
  (scl [-50,-27,-16],[216,802]),
  (scl [-79,-55,-16],[216,803]),
  (scl [-80,-55,-16],[216,805]),
  (scl [-127,-111,-118,-129],[216,812]),
  (scl [-80,-108,-128,-129],[216,813]),
  (scl [-80,-107,-128,-129],[216,814]),
  (scl [-80,-109,-128,-129,-16,33],[216,815])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-110,-119],[216,816]),
  (scl [-110,-125,-128,-129,-16],[216,817]),
  (scl [-110,-127,-128,-16,-123],[216,818]),
  (scl [-110,-124,-16],[216,819]),
  (scl [-110,-122,-128,-16],[216,820]),
  (scl [-110,-121,-128,-16],[216,821]),
  (scl [-127,-105,-108,-128,-32],[216,824]),
  (scl [-127,-107,-105,-128,-32],[216,825]),
  (scl [-105,-109,-128,-32],[216,826]),
  (scl [-110,-127,-105,-32],[216,827]),
  (scl [-79,-35,-16],[213,216,829]),
  (scl [-80,-104,-45,-16],[216,214,830]),
  (scl [-80,-56,-16],[216,831]),
  (scl [-80,-57,-16],[216,832]),
  (scl [-51,-118,-138,-45,-32,-16],[216,834]),
  (scl [-51,-108,-138,-32],[216,835]),
  (scl [-51,-107,-138,-32],[216,836]),
  (scl [-63,-69,-23],[216,214,838]),
  (scl [-62,-69,-23],[214,839]),
  (scl [-70,-16,129],[216,214,840]),
  (scl [-121,-47,-23,-16],[213,216,841]),
  (scl [-122,-47,-45,-23,-16],[213,216,843]),
  (scl [-104,-50,-45,-16],[213,216,214,844]),
  (scl [-79,-110,-23],[213,216,845]),
  (scl [-79,-111,-23],[213,216,214,846]),
  (scl [-79,-109,-23],[216,849]),
  (scl [-45,-16,138],[213,216,214,850]),
  (scl [-80,-104,70,-16],[213,216,214,851])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-80,-105],[213,214,852]),
  (scl [-117,107],[216,853]),
  (scl [-102,-85,-16],[216,855]),
  (scl [-127,-150,-50,168],[216,856]),
  (scl [-85,-50],[213,216,214,857]),
  (scl [-127,-87,-50],[216,214,858]),
  (scl [-79,-127,-150,-123],[213,860]),
  (scl [-79,-127,-122,-150],[213,861]),
  (scl [-79,-124,-127,-150],[213,862]),
  (scl [-79,-121,-127,-150],[213,863]),
  (scl [-79,-125,-127,-150],[213,214,864]),
  (scl [-102,-42],[213,216,214,865]),
  (scl [-80,-42],[213,216,866]),
  (scl [-79,-126,-40],[213,867]),
  (scl [-128,127],[213,868]),
  (scl [-80,-127,-137,-40,168],[213,216,869]),
  (scl [-127,-137,-40,149],[216,870]),
  (scl [-80,-110,-52],[216,214,871]),
  (scl [-80,-52,-109],[213,216,214,872]),
  (scl [-127,-136,-40,23],[213,873]),
  (scl [-57,-50,-40],[213,216,874]),
  (scl [-51,-55,-40,-23],[213,216,214,875]),
  (scl [-62,-51,-105,-44,-23],[213,214,876]),
  (scl [-51,-105,-55,-44,-23],[213,216,214,877]),
  (scl [-140,-23,151],[213,878]),
  (scl [-51,-140,-44,-23,194],[213,216,879]),
  (scl [-140,-44,-23,170],[213,880]),
  (scl [-140,-44,-23,169],[213,216,881])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-51,-53,-105,-44,-23],[213,882]),
  (scl [-63,-44],[213,216,883]),
  (scl [-62,-86,-50,-37],[216,214,884]),
  (scl [-62,-87,-50,-37],[213,216,214,885]),
  (scl [-55,-50,-44,-37],[213,216,886]),
  (scl [-53,-104,-50,-44,-37],[214,887]),
  (scl [-70,-127,-86,-50],[214,888]),
  (scl [-127,-69,-137,150],[213,889]),
  (scl [-127,-64,-137,-50,-123],[213,890]),
  (scl [-64,-122,-137,-50],[213,891]),
  (scl [-121,-64,-137,-50],[213,893]),
  (scl [-125,-127,-64,-137,-50],[214,894]),
  (scl [-57,-51,-69,-23],[216,214,895]),
  (scl [-62,-78,-40,-23],[216,214,896]),
  (scl [-63,-78,-40,-23],[214,897]),
  (scl [-51,-26],[216,898]),
  (scl [-59,85,-47,-37],[214,899]),
  (scl [-70,-54],[215,900]),
  (scl [-54,-105,70,-47,-37],[216,214,901]),
  (scl [-51,-35],[216,903]),
  (scl [-126,-33,-29,-21],[214,908]),
  (scl [-128,-102,-135,194],[214,912]),
  (scl [-70,-74,-80,-16,127],[213,913]),
  (scl [-105,-50],[214,915]),
  (scl [-51,-122,-140,-33],[213,214,916]),
  (scl [-53,-40,-23,129],[213,214,917]),
  (scl [-57,-50,-49,-44],[213,918]),
  (scl [-16,-241,-242,-243],[977,957,215,218,944,15,136,148,154,17,281,1139,22,934,1272,1418,906,377,1017,928,929,1277,958,1022,19,961,964,965,966,1])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-241,-242,-243],[215,957,977,923,978,1426,16,1166,92,196,207,211,15,17,276,281,22,934,1038,435,1272,392,1276,953,20]),
  (scl [-21,233,-13,241],[1218,1162,1232,281,1214,1222,1099,22,934,391,928,1331,1252,1253,1255,1256,29]),
  (scl [-39,231,43,42,40],[322,331,341,20]),
  (scl [44,45,231,43,42,40],[1011,20]),
  (scl [-51,21,-13,-226,-242,-243],[938,1321,1140,17,407,276,269,294,303,310,1033,1038,435,1418,906,26,929,406,170,185,210,936,21,326,1429,19,1037,1430,393,1027,1028,1029,1049,1094,446,14]),
  (scl [-37,233,-13,-226,-242,-243],[938,1089,218,1166,1427,1428,1431,22,859,1422,1375,1323,510,508,312,295,979,968,1321,17,1123,1315,1112,1057,1050,1026,276,967,1037,1401,1402,1267,21,210,176,26,1430,393,1046,1058,27,28,193]),
  (scl [-44,39,37,36,35,27,26,47,48,-228,-13,-226],[938,924,1271,1203,1331,407,269,218,975,999,334,1007,1010,1025,735,19,21,18,155]),
  (scl [231,37,66,36,35,27,26,42,43,47,48,-228,-13,-226],[969,1107,938,1087,276,1186,218,1169,407,405,269,1429,1433,1430,335,346,1080,1332,24,21,326,165,19]),
  (scl [233,-13,-226,-242,-243],[938,969,1107,276,1186,218,1169,405,1026,1427,1428,17,1431,22,968,295,508,510,514,1098,1375,909,910,1087,993,1432,1434,206,176,21,400,486,1070,24]),
  (scl [-49,42,43,231,-13],[276,218,346,1010,1430]),
  (scl [-44,38,34,39,37,230,-13],[407,269,1008,1095,504,19]),
  (scl [42,43,37,231,230,237,-13],[407,276,269,1087,1429,1436,1187,326,406,1437,1430,507,1208,19,1321,1004,505,26,995,990]),
  (scl [-42,232,237,-13],[938,357,453,1126,1383,21,26,362,1321]),
  (scl [-43,232],[938,268,349,350,21]),
  (scl [-228,-13,-226,-242,-243],[938,1435,276,212,168,179,189,1439,1440,1438,1436,1037,1430,1008,393,504,1027,1028,1029,1049,462,1094,14,21,446]),
  (scl [42,43,231,-21,-233,-13,-226,241,-242],[938,924,1218,1162,1232,1099,1222,1214,276,1087,1429,1436,1208,1203,1271,1187,1430,1211,929,1385,1016,975,999,1003,735,736,1055,21,200,18,1227,1228,1231,1235,29]),
  (scl [-42,-21,-233,-13,-226,-242],[938,407,269,354,355,357,453,1118,952,352,362,21,406,326,201,19]),
  (scl [-43,67,-21,-233,65,71,64,-226,-243],[969,1107,1125,1440,1193,1199,208,24]),
  (scl [-66,232,-81,-13],[938,1041,463,523,462,400,21]),
  (scl [-69,232,-21,-13],[938,1043,1070,1124,1016,400,1055,21]),
  (scl [-13,-226,-242,-243],[969,1107,938,1427,218,276,1026,405,1169,1186,1435,1441,17,1139,1443,1087,1444,1442,202,203,1445,1446,24,486,499,1042,21,1055]),
  (scl [-40,-137,-127,-129,-128,-21],[1187,956,1387,1312,1406,3]),
  (scl [-21,43,233,231,241],[1218,1162,1232,281,1214,1222,22,934,1038,1272,928,929,953,967,1252,1253,1255,1187,1331,1256,29,1281,1259,966,1448,1430,1010,1318,1280,964,1]),
  (scl [-44,-74,36,35,38,-49,230],[1298,945,1267,967,936,929,928,495,1010,1317,19,966,1318,964,1177,2]),
  (scl [-49,81,97,43,233,231,230,237,13],[936,346,495,1267,928,929,967,1033,489,22,1298,312,510,1180,909,910,945,26,995,1450,1430,956,359,19,966,1386,1387,1406,8]),
  (scl [-50,49,232],[938,968,295,21]),
  (scl [-226,-242,-243],[977,957,215,1427,1447,15,91,72,81,85,90,1440,1449,1140,1321,1451,1452,22,303,310,26]),
  (scl [233,50,43,127,231,-242,-243],[215,957,977,923,978,924,1176,995,990,1453,16,929,1287,1019,218,15,234,1427,1449,22,17,1321,303,1038,1414,26,1429,20,100,1203,1271,409,1299,1369,914,708,987,18,1275,1153,1395,1152,9,307])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [81,-233,80,49,-242,-243],[923,978,215,957,977,938,1453,16,218,15,1139,17,212,127,26,297,1045,21]),
  (scl [-150,-48,-81,-16],[1321,298,1023,1134,1132,1152,604,1135,5]),
  (scl [-48,230,-81,-16,241],[1218,1162,1232,1321,1222,1214,959,983,298,1132,1133,1134,1149,1154,1155,756,1081,352,1023,1314,1151,943,1456,1153,779,1159,379,1150,19,29,1156]),
  (scl [-42,24,25,30,23,29,229,-21,28],[924,408,491,410,18]),
  (scl [42,-21,43,44,41,231,40],[1087,20,1208]),
  (scl [-23,-139,-140,-138,-81,-16],[1153,1395,1152,5,1135]),
  (scl [50,43,49,231,-242,-243],[215,957,977,923,978,938,1453,16,1187,929,1287,1019,218,15,944,234,1427,1176,995,990,1454,1455,1321,1214,1016,1459,1191,705,1024,1113,1114,1023,389,1460,1458,140,143,1457,21]),
  (scl [43,49,231,-242,-243],[215,957,977,923,978,924,1453,16,1187,929,1287,1019,218,15,234,1461,281,979,312,510,1085,1323,1422,1452,1336,17,1429,20,153,1203,1271,976,409,1299,1369,1365,26,708,987,28,1275,96,18,1153,1395,1152,12,304]),
  (scl [-23,-152,-21,128,241],[1218,1162,1232,1222,1214,1227,1228,1231,1235,1209,29]),
  (scl [29,23,25,30,31,229,26,27,28,-16],[924,389,18]),
  (scl [49,231,-242,-243],[923,978,215,957,977,1453,16,218,15,1427,1187,929,1385,1462,435,508,1116,1117,1440,22,127,143,17,1115,1204,1205,1207,1264,1238,1463,1464,1236,1237,1239,1240,10]),
  (scl [-21,-49,-16,241],[1218,1162,1232,936,928,944,1277,1331,1256,1255,1267,963,929,1214,1222,1252,1253,29,1281,1280,1259,966,1318,964,1]),
  (scl [-49,-242,-243],[923,978,215,957,977,1453,16,218,15,944,1427,936,495,1267,380,1018,739,1266,928,929,1277,963,504,1095,1466,17,1321,783,114,1450,19,995,966,1318,964,990,1180,7,905,26,22,134]),
  (scl [21,-242,-243],[923,978,215,957,977,1467,1465,1453,16,218,15,17,1321,120,118,122,1452,22,303,310,26]),
  (scl [-242,-243],[938,215,957,977,923,978,1427,1453,16,218,15,1467,1187,1465,929,1468,281,1139,1016,934,22,151,146,21,1457]),
  (scl [-16,-48,127,-120,-21],[215,957,977,1218,1162,1232,1129,1161,1259,1139,1134,1151,1132,987,1160,756,1155,1154,1133,281,929,934,22,1385,1279,451,15,1136,1185,1220,1222,1214,959,962,1021,983,298,585,1149,389,384,1314,319,321,1131,1167,320,1081,1262,943,1458,1254,19,1301,138,139,29,1163,1164,23]),
  (scl [38,34,35,39,230,229,32,37,36,29,31,26,23,28],[924,1271,1203,1298,19,18,342]),
  (scl [34,35,39,230,229,32,37,36,-140,29,-138,31,26,23,28],[987,1471,949,986,600]),
  (scl [-34,67,-78,235,71,-81],[969,1107,942,477,1070,523,1090,1313,24]),
  (scl [39,34,230,229,32,37,36,-140,29,-138,31,26,23,28,-21],[1271,1472,1212]),
  (scl [-48,-231,49,-21,-243],[215,957,977,978,923,1273,1100,969,1107,281,1187,929,934,22,1051,1263,1053,1469,1052,30,1385,1279,1316,451,15,1319,1139,926,1079,1127,1132,1133,1134,756,1160,1161,1470,16,1166,1169,204,75,62,66,1128,25,1087,1473,1474,492,1077,1078,1270,1186,1063,1119,24]),
  (scl [-25,-16,241,111,-21],[1218,1162,1232,1222,1214,1139,1223,1229,1230,29,1233,1234,1152,604,1157,1158,1135,6]),
  (scl [34,37,32,35,56,-16,230,234,-21],[1129,384,1254,1259,1269,1270,962,321,319,1139,1021,959,1241,1314,1301,19,339,1210,1224,1225,1226,23]),
  (scl [-34,-115,-16,-21],[942,945,389,1299,1300,1219]),
  (scl [34,32,25,-16,230,229,234,23,28,-21],[924,1212,1269,1211,1241,1477,389,344,427,1327,18]),
  (scl [-34,-16,241,111,-21],[1218,1162,1232,1222,1214,945,1478,389,1216,1217,29,1215]),
  (scl [-231,49,-21,-243],[215,957,977,938,978,923,924,281,1187,929,934,22,1051,1263,1053,1469,1052,30,1385,1279,1016,451,15,1220,1475,21,84,149,150,141,145,16,1476,1212,1269,1480,1241,1479,389,502,721,919,18]),
  (scl [-106,-32,44,41,-16,231,-21],[234,1151,1246,1024,1204,1459])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-138,115,106,241,-32,111,-21],[1218,1162,1232,1222,1214,1242,1243,29]),
  (scl [115,241,-32,44,41,-16,231,111,-21],[1218,1162,1232,1482,944,234,1222,1214,1483,1191,1459,1204,1244,1245,29]),
  (scl [-32,-232,41,-16,231,23,28,-225,111,-21],[924,1287,234,281,934,22,272,273,356,502,721,775,919,18,142,1484,1156,1247,1024,1204,1459]),
  (scl [37,38,34,35,39,36,230,32,-16],[384,19]),
  (scl [-43,230,32,-232,-16,127,-120,-21],[215,957,977,924,1218,1162,1232,281,929,934,22,1385,1279,451,15,1220,1222,1214,330,1116,1117,1115,1204,1205,1207,1206,1270,1212,945,950,708,18,142,1486,1248,1249,1250,1251,29]),
  (scl [230,-232,-16,231,127,-120,-21],[215,957,977,1220,451,15,929,1385,1279,1019,1485,1287,959,234,1214,1487,1459,354,355,705,352,1262,389,1314,947,945,1486]),
  (scl [-42,229,-16,23,28,-21],[1214,408,491,705,410,1113,1114,1464]),
  (scl [-16,231,49,-120,-21],[215,957,977,938,924,281,1187,929,934,22,1385,1279,1016,451,15,234,1019,1287,1470,21,1488,137,1489,1459,1116,1117,1115,1205,1207,1206,18,708]),
  (scl [-40,32,37,36,29,31,26,-226,23,28,-225,-21],[924,281,934,22,332,340,359,1005,1006,1012,1015,373,492,19,18,61]),
  (scl [49,-21,-243],[215,957,977,978,923,938,924,1051,1263,1053,1469,1052,30,451,15,1139,281,1187,929,1385,1016,934,1279,22,1481,1490,16,1166,84,1440,21,1079,1127,1133,756,1160,1161,1128,1087,1208,1491,1429,1430,1203,1271,999,334,1007,1008,436,736,18,985,61,1416,19,940]),
  (scl [-21,-243],[1469,1051,1052,1053,1214,1263,30,1492,936,1267,1009,1289,1331,955]),
  (scl [13,230,231,-226,-49,-243],[977,957,215,350,1493,1321,1140,17,15,56,60,1451]),
  (scl [-13,231,-226,-28,21],[929,1187,350,783,928,927,1321,17,1036,1101,1436,1071,1072,510,1382,528,527,1175,26,22,28,195]),
  (scl [231,-226,-28,-243],[977,957,215,929,1187,1493,17,1495,15,1494,41]),
  (scl [16,-28,-243],[978,923,977,957,215,969,1107,1493,929,783,1187,17,16,1169,1496,180,47,176,185,183,22,15,1439,1375,276,1026,405,1043,1087,993,1186,486,24]),
  (scl [-50,110,-28,111,-243],[215,957,977,1218,1162,1232,927,1497,963,1095,929,1187,739,504,218,15,1266,1018,928,967,1331,1256,1255,1493,1321,17,312,1180,995,1450,112,113,26,1340,1341,1342,29]),
  (scl [50,-28,-120,-243],[215,957,977,927,1497,963,1095,929,1187,739,504,218,15,1266,380,495,1493,783,967,1321,17,904,22,134,107,26,1486,823]),
  (scl [-32,-74,-16,-127,-129,-128],[963,966,1318,964,1177,2]),
  (scl [-28,-120,-243],[977,957,215,1129,1220,1493,17,927,928,929,967,1187,1331,955,1497,218,962,1268,1274,739,1266,963,15,319,321,921,731,476,499,504,1095,1499,1180,1068,1498,995,1335,1450,604,110,1284,1500,1259,1258,23,1181]),
  (scl [-74,-16,-120,-243],[215,957,977,938,924,218,15,1501,1287,234,936,1493,17,364,1054,1176,748,787,21,979,1323,1422,1336,911,118,379,1430,1331,976,996,409,1061,1299,1365,708,28,18,96]),
  (scl [-232,50,80,-225,-243],[1493,1321,17,128,130,22,26,303]),
  (scl [-51,-16,-120,-243],[215,957,977,938,218,15,1502,995,990,1180,1503,1440,1501,1287,932,234,936,1493,1321,17,294,303,1031,1038,1075,1414,1324,21,26,1241,951,100,122,135,1322,1430,28,996,409,1061,1369,914,1184,1464,1275,1153,1395,1152,9,307]),
  (scl [-16,-120,-243],[977,957,215,938,1501,936,1493,1321,17,218,15,1502,995,990,1180,1503,1504,22,134,26,297,1045,21]),
  (scl [-225,-120,-243],[923,978,1505,16,1501,936,1493,1321,17,56,54,60,1452,22,303,310,26]),
  (scl [-51,232,80,-120,-243],[923,978,215,957,977,938,1440,1501,930,1032,1506,15,406,936,326,407,276,269,1505,16,1493,1321,17,294,303,1038,1418,906,21,26,170,185,1429,19,1037,1430,393,1027,1028,1029,1049,1094,446,14]),
  (scl [-47,230,231,43,38,34,-13],[407,276,269,357,358,902,1429,19,1037,1430,393,1027,1028,1029,1049,1094,446,14]),
  (scl [-237,-233,232,-120,-243],[215,957,977,923,978,938,969,1107,1493,17,1505,16,180,1440,1506,15,276,1186,1501,930,1032,406,936,326,405,1169,170,194,1508,21,453,1055,1160,1087,1429,499,519,1437,24,1430,1080]),
  (scl [232,50,-120,-243],[938,1176,995,990,1501,936,1493,1321,1507,22,1509,26,297,1045,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [50,-120,-243],[923,978,215,957,977,924,1501,930,1032,1506,15,406,936,326,396,407,276,269,1505,16,1493,1321,17,1176,995,990,1510,176,190,22,303,1031,1038,435,1075,1414,1418,906,430,26,1429,170,160,192,1203,1271,19,245,344,1030,18,28,420]),
  (scl [-120,-243],[978,923,977,957,215,1089,1493,17,1501,936,1505,16,1166,1192,1506,15,276,1026,1057,1112,1123,1315,1511,968,979,295,508,510,514,1098,1323,1375,909,910,1422,859,1452,993,176,1434,1037,1401,1402,1430,1046,393,27,1027,1049,193,1056,28]),
  (scl [-226,-50,-232,-243],[977,957,215,1089,1375,993,1422,910,909,1323,510,508,295,979,968,1493,17,54,176,15,218,276,1026,1050,1057,1112,1123,514,1098,1166,1315,1434,859,1037,1401,1402,1430,1046,393,27,1027,1049,193,1056,28]),
  (scl [-37,-80,231,27,-16,105,103,42,43,102,-232,-228],[215,957,977,924,234,1429,1271,1203,218,15,944,947,245,246,967,344,1277,1327,1416,1261,1370,1430,28,1369,96,987,18,1275,1153,1395,1152,12,304]),
  (scl [-240,23,237,233,231,27,-16,42,43,-232,21],[215,957,977,234,1429,1271,1203,218,15,1321,1140,17,96,104,1451,1187,929,1287,1430,976,409,1299,1464,708]),
  (scl [-50,-232,-243],[978,923,977,957,215,1129,1512,1493,1321,17,1469,979,312,508,510,1180,1323,909,910,1422,995,1513,16,218,234,959,962,1336,15,319,321,1068,118,128,130,1429,26,1355,1356,1514,1331,384,1254,1515,28,1333,1354,1370,389,1314,1430,932,419,1362,1416,1421,945,1261,1500,1486,811,1341,1259,110,1372,1258,1181,23,1284,1388,604,1498,801,1221,30]),
  (scl [-232,-243],[977,957,215,978,923,924,1493,1321,17,1516,1176,995,990,1503,15,218,269,276,407,16,1497,176,190,936,396,22,326,950,303,1031,1038,435,1075,1414,1418,906,430,26,1429,170,160,192,1203,1271,19,245,344,1030,18,28,420]),
  (scl [-13,-37,40,42,49,231,232],[938,1440,1037,1430,1008,393,504,1027,1028,1029,1049,462,1094,14,21,446]),
  (scl [-225,-226,50,-243],[1176,995,990,1493,1321,17,56,60,22,26,303]),
  (scl [-79,49,232],[938,297,1045,21]),
  (scl [42,44,70,65,235,66,231,-13,43],[969,1107,276,218,1169,405,1087,24,1080,1430]),
  (scl [231,-226,50,-243],[215,957,977,938,1519,15,1176,995,990,1517,1440,1493,1321,17,1496,930,936,1032,326,406,1520,26,170,1508,21,294,1055,462,22,519,194,498,499,504,1008,1521,453]),
  (scl [-226,50,-243],[977,957,215,1176,995,990,1517,1493,1321,17,1519,15,218,1522,1497,185,936,26,1520]),
  (scl [-79,50,-243],[923,978,215,957,977,1523,16,218,15,944,1517,1493,17,303,1353,1520,22,936,495,1267,380,1018,1266,107,928,929,1277,963,1095,19,966,1318,964,1179,7]),
  (scl [50,-243],[978,923,977,957,215,1517,1440,1493,1321,1140,17,1176,995,990,1523,16,218,234,15,1524,26,100,122,134,22,1033,1038,1414,929,1019,1429,1287,1203,1271,20,409,1299,1369,914,708,987,1464,1275,1153,1395,1152,9,307]),
  (scl [-243],[977,957,215,1129,1469,1493,17,1321,1512,1517,1525,312,1180,909,910,1452,995,936,1267,928,929,1497,963,1500,218,962,1018,1268,1274,1266,1400,1425,1450,1259,15,321,1068,921,1254,499,110,112,1258,26,1181,811,1341,23,1372,1284,1388,604,1498,801,1221,30]),
  (scl [-151,-16,-28,-80],[1526,929,990,995,1176,784,928,927,806,807,808,809,810,31]),
  (scl [-121,242,241,109,-16,107,108,116,-127,-129,-128],[1218,1162,1232,967,1331,1256,1372,1255,1348,854,29,1220,1339,30]),
  (scl [-111,242,117,116,-127,-129],[1220,1221,1339,30]),
  (scl [-16,-225,-28,-80,-228],[1129,1218,1162,1232,1526,928,927,967,1331,1256,955,1341,1372,929,1187,1255,1340,811,990,995,1176,909,907,962,1018,1268,1266,1338,1355,1356,963,1342,784,1500,319,321,921,731,1450,1259,1258,1181,1527,604,1284,23,108,109,1528,1529,29,1345,1347,1346,1344,31]),
  (scl [-137,-40,-28,-80],[956,929,928,927,1386,1387,1406,8]),
  (scl [-230,-225,-28,-80,21,-228],[923,978,1129,1218,1162,1232,929,1187,1530,1010,16,928,927,967,1331,1256,1341,1372,1255,1340,811,953,990,995,1176,1054,1383,34,37,39,40,1495,1430,1529,489,956,970,1202,1390,1391,1301,1076,1291,1290,1069,498,1181,1531,966,1259,23,1389,1388,29]),
  (scl [231,32,230,44,-226,-28,-80,21],[929,1187,495,927,967,953,990,995,1176,909,1054,907,1383,1495,1430,489,359,1005,19]),
  (scl [-40,32,230,-28,-80],[929,1187,495,927,967,990,995,1176,909,907,340,359,1005,19]),
  (scl [-33,65,235,71,-80],[969,1107,1383,1087,1092,940,770,1291,1416,24]),
  (scl [38,33,32,230,-28,-80],[929,1187,495,927,967,990,995,1176,909,907,1298,19,945]),
  (scl [32,-225,-28,-80,21,-228],[923,978,969,1107,1532,929,1187,1530,1010,1169,16,1383,1087,1092,1533,44,1534,1186,1535,1536,949,497,419,1313,24]),
  (scl [-64,-137,-127,-50],[1526,1182,1407,1408,1409,892,1410,31])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-70,238,91,-127,-50],[1089,859,1192,1376,1187,1375,1108,1109,1110,1111,1310,1405,27]),
  (scl [-225,-28,-80,21,-228],[978,923,969,1107,929,1187,927,953,928,990,995,1176,1054,1383,1087,1092,1530,16,1166,1169,1010,501,1537,966,1531,1186,20,44,46,1538,1539,24,1406,1152,1374,8]),
  (scl [-28,-80,21,-228],[977,957,215,978,923,969,1107,1089,990,995,1176,1375,1054,1383,1087,1092,928,929,1187,1376,1540,15,218,276,1026,405,1050,1057,1112,1123,1436,400,1043,16,1166,1169,1186,486,1315,1088,1093,859,24,27,182]),
  (scl [-235,-226,40,-232,-80,-228,237],[977,957,215,990,995,1054,1383,1371,989,988,191,50,165,172,28,15,1058,1438,393,1037,1430]),
  (scl [231,125,-13,-226,40,-80,-228],[1526,990,995,1176,1098,514,909,1054,907,1383,1092,1044,980,1434,1037,1430,393,1027,1029,455,456,457,458,1059,31]),
  (scl [-37,29,229,238,-13,235,71,65,28,-50,67,66],[924,1089,969,1107,1123,1315,396,1098,514,1112,1057,405,1026,962,1166,859,1192,1375,973,994,344,1401,1402,18,27,1082,1110,24]),
  (scl [-13,235,71,65,-80,21,-228],[923,978,969,1107,1535,962,16,970,990,995,1176,1541,936,1452,930,1032,909,1383,1087,907,1371,1092,989,988,405,407,467,326,406,1543,162,174,175,157,28,1333,1544,19,1078,1270,24,1063]),
  (scl [-70,37,29,230,231,229,33,40,28,35,43,36,42],[924,1331,1429,1271,1203,335,419,1104,1430,937,942,949,1003,19,18,919]),
  (scl [70,231,235,71,65,-80],[969,1107,970,990,995,1054,1383,1087,1092,985,1008,20,336,1080,24]),
  (scl [71,65,-80,21,-228,237],[978,923,977,957,215,924,1129,1089,970,990,995,1176,1541,936,1452,909,1375,1054,907,1383,1371,989,988,962,16,1166,1192,859,1542,1535,1254,1545,15,32,52,42,49,35,53,1429,28,1203,1271,1333,1547,335,419,476,499,1104,1108,1109,1110,1111,1416,920,1546,1430,937,327,328,427,1327,1403,1404,18,23,1200,1401,1402,27]),
  (scl [-71,-80,21,-228,237],[977,957,215,990,995,1176,1541,936,1452,1054,1383,1371,989,988,321,1169,1026,1336,932,15,1370,28,117,125,1515,1514,1331]),
  (scl [37,29,230,229,33,38,24,31,30,34,25,28,35,36],[924,1270,1331,19,1328,919,18]),
  (scl [-80,21,-228,237],[978,923,977,957,215,924,1129,988,989,990,1371,907,995,1176,909,1541,933,936,1452,1549,962,1548,16,461,1065,477,496,498,1102,1105,542,1186,1292,937,949,940,956,276,1391,15,32,49,35,53,28,1333,1550,327,328,427,1327,18,1361,1424,1060,23]),
  (scl [-37,-225,-79,-228],[1273,1100,924,978,923,1218,1162,1232,303,312,22,297,971,922,1126,479,245,967,973,974,994,344,427,1327,927,1032,1267,1520,123,95,126,48,115,25,18,16,1260,1227,1235,1366,1367,1368,234,1287,1334,20,847,848,29]),
  (scl [28,43,-16,231,229,23,42],[234,1429,1271,1203,1278,1287,20,976,409,1299,914,1464,708]),
  (scl [-232,-225,-79,-228],[978,923,1552,1331,303,312,22,1126,102,95,48,115,16,234,944,1334,1353,1429,1553,927,928,929,722,963,1007,1095,1486,966,1318,964,1179,7]),
  (scl [-32,-16,-49,-79],[1267,963,936,929,928,966,1318,964,1179,7]),
  (scl [-16,-225,-79,-228],[938,1129,1526,1552,1331,1045,297,1554,21,1267,955,936,929,928,495,303,312,22,962,1337,1353,380,1268,1274,1266,804,963,731,319,321,921,476,499,1095,1555,1259,1486,1258,105,1181,23,1284,1377,1378,1379,1380,1381,31]),
  (scl [-225,-79,-228],[938,978,923,1526,303,312,22,1126,1045,297,1552,1554,1440,21,936,346,495,1267,929,1556,16,1010,36,43,1430,956,340,359,1005,1329,1330,1384,19,966,1406,1377,1378,1379,1380,1381,31]),
  (scl [-127,-79,-228],[923,978,215,957,977,969,1107,1557,15,276,1186,218,1169,16,405,1026,1126,1087,303,312,22,1091,1187,1043,350,1436,486,24,177]),
  (scl [-39,235,65,71,64,67,66],[969,1107,1078,1270,24,1063]),
  (scl [37,39,231,230,34,38,35,-13,42,237],[407,269,1438,19,330]),
  (scl [-70,-37,231,238,-13,-79],[1089,991,398,1039,1123,1315,218,1166,1112,1057,1050,276,1126,335,1110,1430,393,1029,1049,1096,1097,423,27]),
  (scl [-79,-228,237],[977,957,215,978,923,924,969,1107,303,312,1091,1126,22,1087,1557,15,218,276,405,1004,16,1169,1186,1558,929,406,936,396,1520,326,164,186,188,159,171,1559,1203,1271,1560,427,1327,1561,245,344,18,24,1082]),
  (scl [-47,28,79,237],[935,980,1321,26]),
  (scl [-48,25,-13,79,237],[1044,1055,26,1211,1321]),
  (scl [49,232,48,79,237],[938,1187,21,929,1563]),
  (scl [-49,66,235,-13,65,71,67],[969,1107,405,1026,400,486,1070,24])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [231,39,237,37,34,38,230,-13,42],[1560,1438,437]),
  (scl [-49,231,40,16,43,42],[346,1010,1430]),
  (scl [-70,-51,238,-49,91],[1089,936,929,783,1122,1121,397,1192,1108,1109,1110,1111,1310,1138,27]),
  (scl [-69,-137,126,-21,-49],[1526,1307,1302,1304,760,1308,31]),
  (scl [-51,238,-225,235,65,-49,-231,71,67],[923,978,1218,1162,1232,969,1107,1526,936,928,1267,967,1331,1256,955,1255,929,962,1166,16,1034,415,416,417,783,1183,1214,1222,1137,1289,1252,1253,30,80,29,1281,1259,966,1569,1570,24,1303,1305,762,1306,1309,31]),
  (scl [-51,235,65,-49,-231,71,67],[923,978,977,957,215,1267,967,1331,955,936,929,928,962,16,1034,415,416,417,783,1183,1289,1566,30,15,79,1571]),
  (scl [21,79,237],[1321,26,17,1551]),
  (scl [-21,65,-49,-231,71,67],[923,978,977,957,215,1267,967,1331,955,936,928,962,16,1051,1052,1053,1263,1289,1257,30,1572,205,78,203,1428,15]),
  (scl [21,237],[17,1573,1562]),
  (scl [-49,-231,71,67,-21],[923,978,977,957,215,962,16,1263,1053,1052,1051,936,1002,1074,495,1267,928,929,967,1331,955,1212,1210,954,1289,1574,30,1040,477,542,1186,15,489,940,1448,67,19,966]),
  (scl [-48,23,-120,-65,28,-226,-21],[215,957,977,1186,276,15,1014,1105,1210,1139,1133,1160,1161,1491]),
  (scl [-120,-65,49,-226,237],[215,957,977,924,1186,276,15,1575,1014,1012,542,940,1105,1210,1102,1270,1065,1212,461,949,937,477,281,1187,929,934,22,1385,518,1279,1577,1565,63,18,245,272,19,68]),
  (scl [-65,49,-226,237],[977,957,215,1273,1100,924,1129,1575,281,1187,929,934,22,1316,1319,1263,1139,518,1053,1052,1051,926,461,1065,496,498,1102,1105,542,1186,742,1292,937,956,276,1012,1014,15,1578,30,83,86,88,65,1565,25,1133,18,997,998,1361,1294,1297,23]),
  (scl [-242,-226,-225,40,49,237],[924,1526,1575,281,1187,929,934,22,1139,518,83,77,65,70,89,1440,1565,1457,1079,1127,1133,1134,1166,1137,1128,1087,1429,1208,1203,1271,1430,999,736,18,1395,1170,1171,1172,1173,1174,31]),
  (scl [-24,42,71,43,-226,-225,65,-233,-21],[969,1107,1087,1208,970,937,999,1000,419,1066,517,1430,24,74]),
  (scl [25,229,24,42,32,37,-140,29,-138,31,36,26,43,23,-226,-225,40,28,-21],[924,945,1087,1208,281,934,22,1212,1269,1270,18,1474,734,736,66,20]),
  (scl [-25,42,71,43,-226,-225,65,-233,-21],[969,1107,1087,1208,970,1013,1064,1106,1120,1168,1430,24,74]),
  (scl [232,-226,-225,65,49,237],[1575,1187,1385,1051,1052,1053,1263,970,1580,30,1279,281,929,934,22,1139,518,1440,1565,1079,756,1470,1127,1132,1133,1134,1160,1161,1166,1169,1128,1087,1208,1581,945,950,1583,1212,1582,1269,62,61,1270,1430,19,1008,940,985,1416]),
  (scl [24,30,35,25,26,29,36,31,23,230,229,28],[924,945,950,18,342,427,1550]),
  (scl [-24,71,-120,-233,-226,-225,65,-21],[937,1299,1206,1581,1300,1086]),
  (scl [-230,-233,49,-226,-225],[69,68,1579,1584]),
  (scl [-24,29,-233,-21,-226,-225],[969,1107,1263,1053,1052,1051,937,1000,389,1299,419,461,1066,517,1300,1169,24,1586,87,30]),
  (scl [25,229,26,24,29,31,23,230,28,-21],[1210,1212,1269,1585]),
  (scl [-25,28,-21,-226,-225],[281,934,22,936,1013,1015,428,1065,1114,1207,1459,76,73,1584]),
  (scl [21,-233,-226,-225],[17,1575,55]),
  (scl [-233,26,29,31,23,28,-226,-225],[936,1587,1591,1590,1588,1589,63,64,1579,1584]),
  (scl [-21,233,28],[281,934,22]),
  (scl [-30,42,43,231],[332,343,1061,1430])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-24,42,43,231],[999,373,1299,1430]),
  (scl [26,29,31,23,28,-226,-225],[936,1592,1593,17,1575,33,38,45,51,1440,1452,22,1038,1418,906,1594,1270,1595,1271,1585]),
  (scl [-36,51,31,-226,-225],[1210,910,1591,22]),
  (scl [-230,51,28,-226,-225],[936,1587,1593,22,17,1452,35]),
  (scl [-26,31,28,-226,-225],[270,984,323,789,1326,1327,1328,1414,1597,1598,19]),
  (scl [-29,33,38,34,37,35,230,36],[272,1103,19]),
  (scl [-28,51,-226,-225],[928,929,1257,17,1541,1575,1591,1175,59,22,979,1323,1422,28]),
  (scl [233,51,-226,-225],[1601,936,1593,22,17,1575,1452,51]),
  (scl [-33,-29,-21],[1526,1194,635,1195,1196,1197,1419,31]),
  (scl [34,-120,65,-29,37,35,230,-233,36,-226,-225],[1591,1603,1103,272,1241,1169,19,950,1586]),
  (scl [37,35,230,51,26,31,-226,-225],[938,1601,1602,1591,935,1263,1139,1053,1052,1051,930,1032,936,1597,1331,1596,1133,21,82,83,73,1579,30,1604,1488,1265,1166]),
  (scl [-44,126,-151,-140,-48],[1526,1170,1171,1172,1173,1174,31]),
  (scl [-37,230,51,26,31,-226,-225],[938,1273,1100,1218,1162,1232,1129,1601,1602,1591,1590,1211,935,931,1319,1263,1222,1214,1139,1122,1053,1052,1051,926,936,930,245,327,328,1320,1285,1596,1035,1227,1235,1228,1231,1279,30,83,77,86,88,89,1440,21,25,1457,29,1134,1166,1150,1137,939,1128,1254,1087,1208,1606,1011,20,1296,1413,1297,1412,23]),
  (scl [230,51,26,31,-226,-225],[1601,1602,1591,1590,1212,1607,1605]),
  (scl [51,26,31,-226,-225],[1601,1608,1598]),
  (scl [21,-230,-226,-225],[17,1575,38]),
  (scl [-230,-51,-226,-225],[435,1610,1051,1052,1053,1263,1272,1288,1289,30,67,70,71,1449]),
  (scl [-40,24,-127,-129,-128,-21,230,36,35],[950,945,1269,1270,967,359,1448,19,966]),
  (scl [231,-127,-129,-128,-21,230,36,35,43,42],[1187,1269,1270,967,1595,945,950,1612,1568,1486,961,964,965,966,1]),
  (scl [-21,-51,-226,-225],[1611,1038,1087,906,1418,435,1051,1052,1053,1263,934,1272,928,929,1288,1187,1289,30,1613,1576,80,1169,1466]),
  (scl [-16,-47,231,229,127,-51],[1526,929,435,1038,234,1553,1019,1287,972,1331,1363,381,20,375,946,842,1364,1198,31]),
  (scl [-45,65,66,71,235,67],[969,1107,335,336,1080,24]),
  (scl [-105,54,57,-44,-23,59,52,58,56,60,234,-51],[1129,1400,1393,1394,1399,23]),
  (scl [40,-23,59,52,58,66,71,56,231,240,235,234,-51],[969,1107,1038,435,1595,950,1301,1087,1075,1031,1186,1616,1430,324,333,24,476,1416,1617,28,1184,1275,1286,1396,1395,1397,1398,13]),
  (scl [-37,-51,-226,-225],[938,1129,1614,783,1575,17,33,45,294,51,929,936,21,1615,1166,397,1183,1169,951,337,1038,435,1595,950,1301,933,59,58,57,1414,245,327,328,344,1415,1596,1618,956,1201,1424,1392,1291,1360,1411,23]),
  (scl [-40,37,24,30,28,229,36,35,230],[1270,1271,950,945,359,1293,1600,1550]),
  (scl [-51,230,-226,-225],[938,969,1107,294,1038,435,1414,1418,906,1614,1087,17,783,1575,33,51,58,929,45,936,1594,1595,21,945,950,1615,1169,1183,1619,1331,1620,1186,1616,1430,324,333,735,24,1596,1416,1600,940]),
  (scl [31,51,-226,-225],[1601,1609,1599])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [51,-226,-225],[938,1601,1602,936,1591,935,1622,353,409,410,1115,1127,735,777,21,20,73]),
  (scl [-51,-226,-225],[1611,1621]),
  (scl [-226,-225],[1623,1624]),
  (scl [-31,230,-51,-16],[906,1418,925,271,329,344,502,1486]),
  (scl [39,38,37,28,230,-51,-225],[923,978,1218,1162,1232,1298,945,1625,16,1213,1331,934,1575,17,1287,1626,959,1325,993,906,1418,1414,435,1038,234,1203,1271,1486,1585,960,376,822,99,98,94,1430,1369,987,833,1357,837,1358,1359,1275,1165,30,1151,1221,1343,29]),
  (scl [-39,28,-51,-225],[923,978,938,934,1575,17,1625,16,932,936,1075,435,1038,1031,294,962,234,1167,1429,1275,116,121,1184,21,28,951,1322]),
  (scl [-38,28,-51,-225],[923,978,938,934,1575,17,1625,16,932,936,1075,435,1038,1031,294,959,950,1314,1595,1141,116,121,1184,21,28,951,1322]),
  (scl [-231,28,230,-51,-225],[923,978,938,1526,1625,16,1628,1629,1627,379,947,946,375,1213,1298,1271,1203,934,1575,17,932,936,1626,959,1325,993,906,1418,1414,1075,1031,294,94,116,121,1585,21,1363,381,1198,1417,28,1184,1143,1275,31,1423]),
  (scl [28,230,-51,-225],[923,978,435,1038,1625,16,234,1287,1628,1629,1627,379,1630,1430,1369,987,1275,779,1152,604,307,9]),
  (scl [230,-51,-225],[923,978,906,1418,1625,16,944,1631,927,928,929,1277,722,963,958,783,1007,1486,966,961,964,965,1]),
  (scl [-32,-21,-127,-129,-128,-16],[966,961,964,965,1]),
  (scl [-28,37,-51,-225],[923,978,1129,1625,16,384,1254,1331,1632,959,1325,519,475,962,321,319,927,928,929,478,955,1187,415,416,417,783,1067,418,1289,1466,1268,30,147,1633,1259,1258,1181,23,1282,1283,1284,4,604]),
  (scl [37,-51,-225],[923,978,1632,435,1038,1625,16,1331,1634,934,17,1575,93,101,1553]),
  (scl [-51,-225],[923,978,938,1625,16,294,1632,1635,967,1032,1267,1272,17,1575,93,101,103,1615,21]),
  (scl [-230,21,-225],[923,978,1575,17,1636,1625,16,111,103,106,22,979,1323,1422,1452,28,936,929,1530,1175]),
  (scl [-127,21,-225],[923,978,1218,1162,1232,1637,1575,17,1636,1625,16,218,1032,1187,732,1020,489,930,967,1311,380,739,1095,1530,1331,1255,504,1175,1256,1450,1486,995,966,961,964,1180,7,11,22,1178,1420,133,131,132,28,1351,1352,828,1349,1350,1372,29,1529]),
  (scl [37,35,30,29,25,36,229,28,230,-16],[389,945,1270,959,1314,384,1550,1486,502]),
  (scl [-105,21,-225],[923,978,938,1625,16,1638,929,932,936,1637,1575,17,1636,962,1422,1322,22,951,97,124,133,21,1079,1154,756,983,298,585,1142,1131,1372,1081,408,1639,344,946,1160,1464,1295,1146,1148,30]),
  (scl [-48,104,240,105],[981,982,28]),
  (scl [-47,104,240,105,-16],[1048,972,28,1373]),
  (scl [104,240,21,-225],[923,978,938,1640,1638,929,936,1575,17,1636,1625,16,1641,1642,21,124,22,979,1323,28]),
  (scl [-232,-104,21,-225],[923,978,1625,16,1638,929,1287,1575,17,1636,234,124,116,22,508,510,1365,1430]),
  (scl [-139,-104,51],[1275,992]),
  (scl [-37,-48,-42,242,229,-104,28,-16],[1154,1372,1130,1270,1271,491,408,245,344,946,1160,1464,1295,1146,1147,30]),
  (scl [-104,21,-225],[923,978,938,1526,1625,16,1638,929,1287,936,1019,1637,1575,17,1636,944,234,1143,1644,1440,1452,22,97,133,119,1645,987,1369,20,354,355,357,1130,21,1270,1271,1646,1639,1241,708,1144,1145,626,1189,1190,31]),
  (scl [21,-225],[1636,17,1575,1638,929,936,1647,1643,129,131,1452,22]),
  (scl [-48,-225],[923,978,1625,16,944,1648,1188,1185,1636,1257,928,281,22,718,1263,1139,1053,1052,1051,962,1079,1470,298,585,1456,1127,1133,1134,1131,30,408,1153,1464,140,144,1457]),
  (scl [-42,229,-225],[923,978,1636,1648,1257,928,1139,1625,16,944,1191,1024,1023,1489,1460])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [-43,-29,-225],[923,978,1648,1625,16,1204,1264,1238,1236,1237,1239,1240,10]),
  (scl [-29,42,-225],[923,978,938,1648,1636,718,1016,1257,928,936,1649,21,1625,16,1287,1019,281,22,1263,1053,1052,1051,234,1241,1651,1459,150,151,1480,30,1220]),
  (scl [-231,23,229,29,-225],[938,923,978,924,1625,16,389,945,1648,1636,718,1016,1257,928,936,1649,21,281,22,1263,1053,1052,1051,145,149,150,151,30,1220,1476,1212,1479,1269,502,721,919,18]),
  (scl [23,229,42,-225],[923,978,1652,1625,16,1636,1648,1257,928,1287,718,1019,234,1653,1459,1116,1117,1115,1205,1207,1464]),
  (scl [-23,42,-225],[923,978,938,1648,1636,718,1016,1257,928,936,1649,21,1625,16,1287,1019,1311,281,22,1263,1053,1052,1051,234,1279,30,151,152,1459,1463,1204]),
  (scl [-229,-225],[923,978,938,1648,1636,718,1016,1257,928,936,1649,21,281,22,1263,1053,1052,1051,1625,16,137,141,143,1488,30]),
  (scl [229,-225,42],[1654,1655]),
  (scl [229,-225],[1650,1657]),
  (scl [-225],[1656,1658]),
  (scl [13],[1659,215,957,977,15]),
  (scl [-16],[1660,218]),
  (scl [-33],[1660,269]),
  (scl [-40],[1660,276]),
  (scl [-64],[1660,405]),
  (scl [-32],[1660,407]),
  (scl [226],[1661,923,978,16]),
  (scl [-71],[1661,1169]),
  (scl [-65],[1663,1186]),
  (scl [-21,-23],[1660,938,1218,1162,1232,1666,1331,967,1235,1073,400,1062,462,1035,1036,1227,1051,1052,1053,1214,1222,1263,451,1099,1047,1228,1231,1593,30,21,29,209]),
  (scl [-232,-23,42],[1666,1663,1660,1669,1575,17,1331,1037,1039,1035,949,1073,166,187,192,173,1430,1508,1008,971,985,325,429,22,979,1323,1422,1083,28]),
  (scl [-23,42],[938,1663,1666,1660,1062,1073,1331,462,400,1669,17,1575,1670,1452,21,1518,1048,184,178,22,1075,420,1084,28]),
  (scl [34,-231,-47,232,229,42],[1660,1666,1667,1664,1668,1665,1662,924,279,1041,902,358,297,280,217,1671,1087,1101,400,929,406,1016,1565,396,17,163,181,1559,1203,1271,19,245,344,18]),
  (scl [-231,-51,-47,232,229,42],[1667,1660,1087,1672,942,326,1301,1576,406,783]),
  (scl [-47,233,232,229,42],[1666,1667,1668,1663,1660,924,1440,1671,1087,217,951,280,295,297,1041,279,22,1673,1436,1595,1594,1429,326,1565,1316,950,394,1271,1508,17,169,1616,1430,975,735,18]),
  (scl [49,47,233,232],[938,1452,21,22,294]),
  (scl [233,232,229,42],[1660,1667,1666,1440,1087,1674,1675,936,1436,1576,929,17,1575,783,1541,184,22,1175,979,1323,1422,28]),
  (scl [21,-231,-233],[1666,17,1575,178]),
  (scl [-231,47,-233,232,67],[938,1666,1660,969,1664,1107,1668,1667,1677,1051,1052,1053,1139,1263,451,1446,1576,1445,30,21,203,1055,24,499])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC27 : List Step := [
  (scl [47,-233,232,42],[1663,938,1666,1660,1668,1440,1087,1678,1436,1429,1520,21,1271,1055,462,1564,499,519,1211,504,17,1008,194,1521]),
  (scl [231,-233,232,42],[1663,1660,1665,1662,1666,1679,902,358,297,951,217,1440,1436,1595,1518,1429,326,1316,1565,950,19,17,167]),
  (scl [232,229,42],[1676,1679,1680,1673,1677,718,1016]),
  (scl [-233,-231,-232],[1666,1660,1677,202,1051,1052,1053,1263,451,30]),
  (scl [-21,233,-231,67],[1667,1593,1576,929,1187]),
  (scl [-231,-232,67],[1666,1682,1683,17,1575,173]),
  (scl [-51,39,30,230,28,229,23],[1660,1665,1662,1271,396,950,936,326,1414,1418,906,19,245,344,1585]),
  (scl [43,21,233,229,42],[1666,1663,1660,1665,1662,1087,1681,1684,1495,396,950,936,326,17,1575,166,1671,1594,1429,1271,1685,22,909,910,514,19,245,344,1585]),
  (scl [-43,233],[435,508,22]),
  (scl [233,229,42],[1660,1087,1681,1684,1687,1595,1686,394,1593]),
  (scl [-21,43,229,42],[1666,1660,1688,1087,1681,1684,1051,1052,1053,1263,451,30,209,1442]),
  (scl [21,-233,-232],[1666,17,1575,187]),
  (scl [229,42],[1660,1662,1665,1666,1681,1688,1690,1051,1052,1053,1263,451,1689,30,330,350,1039,437,438,441,201,326,19,406]),
  (scl [-43,42],[1666,1660,1691,1087,338,350,1039,1440,1687,325,326,1684,197,1690,199,948,441,1567]),
  (scl [-233,-242,42],[1666,1691,198,200,1680]),
  (scl [-21,42],[1660,1692,1087,1051,1052,1053,1263,451,30,1693,1683,1593,1595,394]),
  (scl [42],[1666,1660,1691,1692,1694,17,1575,158,156,161,160,1436,1595,326,1675,950,1508]),
  (scl [-47],[1695,357]),
  (scl [-51],[1695,1038]),
  (scl [-48],[1695,1660,453]),
  (scl [-50],[1695,510]),
  (scl [233],[1699,1697,22]),
  (scl [21,231],[1700,1660,1666,1696,1698,938,1690,1495,21,936]),
  (scl [-21],[1695,1666,1660,1700,1053,1263,451,1051,1052,1443,30]),
  (scl [-231],[1702,1700,1677]),
  ([],[1702,1703,1701])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24,traceTableC25,traceTableC26,traceTableC27].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L1101
namespace FLTrial.K9L1101
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,3,4,6,7,8,9] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨134,-1⟩],
  .ray [0,1,2,3,4,6,7,8,10] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,4,6,8,9,10] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,4,7,8,9,10] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,3,4,5,7,8,9,10] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,4,5,6,7,8,9,10] [⟨154,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,4,6,7,8,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,6,8,9,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,4,5,7,8,9,11] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,4,5,6,8,9,10,11] [⟨154,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨173,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,6,7,8,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨194,-1⟩],
  .ray [0,1,3,4,5,7,8,9,12] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨194,-1⟩],
  .ray [0,1,3,4,5,7,9,10,12] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨151,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨194,-1⟩],
  .ray [0,2,3,5,7,8,9,11,12] [⟨141,-1⟩,⟨160,-1⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨202,-1⟩,⟨201,-2⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [2,3,5,6,9]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [2,3,5,6,14],
  .capacity [2,3,5,7,8],
  .capacity [2,3,5,7,9],
  .capacity [2,3,5,7,10],
  .capacity [2,3,5,7,11],
  .capacity [2,3,5,7,14],
  .capacity [2,3,5,7,18],
  .capacity [2,3,5,7,19],
  .capacity [2,3,5,7,20],
  .capacity [2,3,5,8,9],
  .capacity [2,3,5,8,10],
  .capacity [2,3,5,8,12],
  .capacity [2,3,5,8,14],
  .capacity [2,3,5,8,15],
  .capacity [2,3,5,8,20],
  .capacity [2,3,5,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [2,3,5,9,11],
  .capacity [2,3,5,9,12],
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,9,15],
  .capacity [2,3,5,9,17],
  .capacity [2,3,5,9,20],
  .capacity [2,3,5,10,14],
  .capacity [2,3,5,10,20],
  .capacity [2,3,5,11,14],
  .capacity [2,3,5,12,14],
  .capacity [2,3,5,14,17],
  .capacity [2,3,5,14,20],
  .capacity [2,3,6,7,10],
  .capacity [2,3,6,8,10],
  .capacity [2,3,6,9,10],
  .capacity [2,3,6,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [2,3,6,10,19],
  .capacity [2,3,7,8,10],
  .capacity [2,3,7,8,19],
  .capacity [2,3,7,9,10],
  .capacity [2,3,7,10,14],
  .capacity [2,3,7,10,19],
  .capacity [2,3,7,18,19],
  .capacity [2,3,7,19,20],
  .capacity [2,3,8,9,10],
  .capacity [2,3,8,10,12],
  .capacity [2,3,8,10,13],
  .capacity [2,3,8,10,14],
  .capacity [2,3,8,10,19],
  .capacity [2,3,8,12,19],
  .capacity [2,3,8,15,19],
  .capacity [2,3,8,18,19]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [2,3,8,19,20],
  .capacity [2,3,9,10,14],
  .capacity [2,3,9,10,19],
  .capacity [2,3,9,10,20],
  .capacity [2,3,9,19,20],
  .capacity [2,3,10,11,19],
  .capacity [2,3,10,12,19],
  .capacity [2,3,10,13,19],
  .capacity [2,3,10,18,19],
  .capacity [2,3,10,19,20],
  .capacity [2,3,14,19,20],
  .capacity [2,3,18,19,20],
  .capacity [2,5,6,7,14],
  .capacity [2,5,6,8,14],
  .capacity [2,5,6,9,10],
  .capacity [2,5,6,9,17]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [2,5,6,10,14],
  .capacity [2,5,6,14,18],
  .capacity [2,5,6,14,19],
  .capacity [2,5,6,14,20],
  .capacity [2,5,7,8,14],
  .capacity [2,5,7,9,10],
  .capacity [2,5,7,9,14],
  .capacity [2,5,7,9,17],
  .capacity [2,5,7,10,11],
  .capacity [2,5,7,10,14],
  .capacity [2,5,7,10,20],
  .capacity [2,5,7,11,18],
  .capacity [2,5,7,11,19],
  .capacity [2,5,7,11,20],
  .capacity [2,5,7,14,17],
  .capacity [2,5,7,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [2,5,7,18,20],
  .capacity [2,5,7,19,20],
  .capacity [2,5,8,9,10],
  .capacity [2,5,8,9,14],
  .capacity [2,5,8,9,17],
  .capacity [2,5,8,9,20],
  .capacity [2,5,8,10,14],
  .capacity [2,5,8,10,20],
  .capacity [2,5,8,14,17],
  .capacity [2,5,8,14,20],
  .capacity [2,5,9,10,13],
  .capacity [2,5,9,10,14],
  .capacity [2,5,9,10,17],
  .capacity [2,5,9,10,18],
  .capacity [2,5,9,10,19],
  .capacity [2,5,9,10,20]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [2,5,9,14,17],
  .capacity [2,5,9,14,20],
  .capacity [2,5,10,14,17],
  .capacity [2,5,10,14,18],
  .capacity [2,5,10,14,19],
  .capacity [2,5,10,14,20],
  .capacity [2,5,14,17,20],
  .capacity [2,5,18,19,20],
  .capacity [2,6,7,9,10],
  .capacity [2,6,7,10,11],
  .capacity [2,6,7,10,18],
  .capacity [2,6,7,10,19],
  .capacity [2,6,8,9,10],
  .capacity [2,6,9,10,18],
  .capacity [2,6,9,10,19],
  .capacity [2,6,10,18,19]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [2,7,8,9,10],
  .capacity [2,7,8,10,19],
  .capacity [2,7,11,18,19],
  .capacity [2,7,18,19,20],
  .capacity [2,8,9,10,11],
  .capacity [2,8,9,10,18],
  .capacity [2,8,9,10,19],
  .capacity [2,9,10,18,19],
  .capacity [2,9,14,19,20],
  .capacity [2,10,18,19,20],
  .capacity [3,5,6,7,9],
  .capacity [3,5,6,7,14],
  .capacity [3,5,6,8,9],
  .capacity [3,5,6,8,14],
  .capacity [3,5,6,9,10],
  .capacity [3,5,6,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [3,5,6,10,14],
  .capacity [3,5,7,8,9],
  .capacity [3,5,7,8,14],
  .capacity [3,5,7,9,10],
  .capacity [3,5,7,9,12],
  .capacity [3,5,7,9,14],
  .capacity [3,5,7,10,14],
  .capacity [3,5,7,10,19],
  .capacity [3,5,7,12,14],
  .capacity [3,5,7,14,20],
  .capacity [3,5,8,9,10],
  .capacity [3,5,8,9,12],
  .capacity [3,5,8,9,14],
  .capacity [3,5,8,9,15],
  .capacity [3,5,8,9,17],
  .capacity [3,5,8,9,20]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [3,5,8,10,12],
  .capacity [3,5,8,10,14],
  .capacity [3,5,8,10,19],
  .capacity [3,5,8,10,20],
  .capacity [3,5,8,12,14],
  .capacity [3,5,8,12,15],
  .capacity [3,5,8,12,20],
  .capacity [3,5,8,14,17],
  .capacity [3,5,8,14,20],
  .capacity [3,5,9,10,12],
  .capacity [3,5,9,10,14],
  .capacity [3,5,9,10,15],
  .capacity [3,5,9,10,19],
  .capacity [3,5,9,10,20],
  .capacity [3,5,9,12,17],
  .capacity [3,5,9,14,17]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [3,5,9,15,17],
  .capacity [3,5,10,12,14],
  .capacity [3,5,10,14,17],
  .capacity [3,5,18,19,20],
  .capacity [3,6,7,9,10],
  .capacity [3,6,8,10,19],
  .capacity [3,6,9,10,14],
  .capacity [3,6,9,10,19],
  .capacity [3,7,9,10,19],
  .capacity [3,8,9,10,19],
  .capacity [3,8,10,12,19],
  .capacity [3,8,10,12,20],
  .capacity [3,8,12,18,19],
  .capacity [3,8,12,19,20],
  .capacity [3,8,18,19,20],
  .capacity [3,9,10,12,20]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [3,9,10,18,19],
  .capacity [3,9,14,19,20],
  .capacity [3,10,18,19,20],
  .capacity [5,10,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [1,7,-12,19]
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

end FLTrial.K9L1101

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L1101_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1101_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1101_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1101_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L1101 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3⟩ := hb
  apply FLTrial.K9L1101.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,true), (7,true), (12,false), (19,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact (br_K9L1101_1 a h0).2 c0
  · exact (br_K9L1101_7 a h0).2 c1
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9L1101_12 a h0).1 h))
  · exact (br_K9L1101_19 a h0).2 c3

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1.H2 := FLTrial.Step.S9_K9L1101
