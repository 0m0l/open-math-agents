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
namespace FLTrial.K9L1010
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
  scl [-127,-128,-138,-137,-136,-149,-148],
  scl [-127,-128,-138,-137,-136,-149,-168],
  scl [-127,-128,-138,-137,-136,-169,-168],
  scl [-140,-139,-152,-151,-150,-169,-168],
  scl [-141,-160,-159,-178,-177,-176,-175],
  scl [224,7,8,9,10,11],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105]
]
noncomputable def baseTableC1 : List Clause := [
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-224,-226,-227,-228,-229],
  scl [-224,-226,-227,-228,-230],
  scl [-224,-226,-227,-228,-231],
  scl [-224,-226,-227,-228,-232],
  scl [-224,-226,-227,-228,-233],
  scl [-224,-226,-227,-228,-235],
  scl [-224,-226,-227,-228,-236],
  scl [-224,-226,-227,-228,-237],
  scl [-224,-226,-227,-228,-240],
  scl [-224,-226,-227,-228,-242],
  scl [-224,-226,-227,-228,-243],
  scl [-224,-226,-227,-229,-233],
  scl [-224,-226,-227,-230,-233],
  scl [-224,-226,-227,-231,-233],
  scl [-224,-226,-227,-231,-240],
  scl [-224,-226,-227,-232,-233],
  scl [-224,-226,-227,-232,-240]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-224,-226,-227,-233,-235],
  scl [-224,-226,-227,-233,-236],
  scl [-224,-226,-227,-233,-238],
  scl [-224,-226,-227,-233,-240],
  scl [-224,-226,-227,-233,-243],
  scl [-224,-226,-227,-240,-243],
  scl [-224,-226,-228,-230,-237],
  scl [-224,-226,-228,-231,-237],
  scl [-224,-226,-228,-232,-233],
  scl [-224,-226,-228,-232,-237],
  scl [-224,-226,-228,-233,-236],
  scl [-224,-226,-228,-233,-237],
  scl [-224,-226,-228,-237,-243],
  scl [-224,-226,-228,-242,-243],
  scl [-224,-227,-228,-229,-231],
  scl [-224,-227,-228,-229,-232],
  scl [-224,-227,-228,-229,-233],
  scl [-224,-227,-228,-229,-236],
  scl [-224,-227,-228,-229,-237],
  scl [-224,-227,-228,-229,-240]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-224,-227,-228,-229,-242],
  scl [-224,-227,-228,-229,-243],
  scl [-224,-227,-228,-230,-231],
  scl [-224,-227,-228,-230,-232],
  scl [-224,-227,-228,-230,-236],
  scl [-224,-227,-228,-230,-237],
  scl [-224,-227,-228,-231,-232],
  scl [-224,-227,-228,-231,-233],
  scl [-224,-227,-228,-231,-236],
  scl [-224,-227,-228,-231,-237],
  scl [-224,-227,-228,-231,-238],
  scl [-224,-227,-228,-231,-240],
  scl [-224,-227,-228,-231,-241],
  scl [-224,-227,-228,-231,-243],
  scl [-224,-227,-228,-232,-233],
  scl [-224,-227,-228,-232,-236],
  scl [-224,-227,-228,-232,-237],
  scl [-224,-227,-228,-232,-238],
  scl [-224,-227,-228,-232,-239],
  scl [-224,-227,-228,-232,-240]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-224,-227,-228,-232,-242],
  scl [-224,-227,-228,-233,-236],
  scl [-224,-227,-228,-233,-237],
  scl [-224,-227,-228,-233,-243],
  scl [-224,-227,-228,-236,-237],
  scl [-224,-227,-228,-236,-238],
  scl [-224,-227,-228,-236,-239],
  scl [-224,-227,-228,-236,-240],
  scl [-224,-227,-228,-236,-241],
  scl [-224,-227,-228,-236,-243],
  scl [-224,-227,-228,-237,-240],
  scl [-224,-227,-228,-237,-242],
  scl [-224,-227,-228,-237,-243],
  scl [-224,-227,-229,-230,-233],
  scl [-224,-227,-229,-231,-233],
  scl [-224,-227,-229,-232,-233],
  scl [-224,-227,-229,-232,-240],
  scl [-224,-227,-229,-233,-236],
  scl [-224,-227,-229,-233,-238],
  scl [-224,-227,-229,-233,-239]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-224,-227,-229,-233,-240],
  scl [-224,-227,-229,-233,-243],
  scl [-224,-227,-229,-238,-240],
  scl [-224,-227,-229,-239,-240],
  scl [-224,-227,-229,-240,-241],
  scl [-224,-227,-230,-231,-233],
  scl [-224,-227,-230,-233,-236],
  scl [-224,-227,-230,-233,-238],
  scl [-224,-227,-230,-233,-239],
  scl [-224,-227,-230,-233,-240],
  scl [-224,-227,-230,-233,-243],
  scl [-224,-227,-231,-232,-233],
  scl [-224,-227,-231,-233,-236],
  scl [-224,-227,-231,-233,-240],
  scl [-224,-227,-232,-233,-236],
  scl [-224,-227,-232,-233,-240],
  scl [-224,-227,-232,-233,-243],
  scl [-224,-227,-232,-236,-240],
  scl [-224,-227,-233,-236,-238],
  scl [-224,-227,-233,-236,-240]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-227,-233,-238,-240],
  scl [-224,-227,-233,-240,-241],
  scl [-224,-227,-233,-240,-243],
  scl [-224,-227,-233,-242,-243],
  scl [-224,-227,-240,-242,-243],
  scl [-224,-228,-229,-230,-237],
  scl [-224,-228,-229,-232,-237],
  scl [-224,-228,-229,-233,-237],
  scl [-224,-228,-229,-236,-237],
  scl [-224,-228,-229,-237,-238],
  scl [-224,-228,-229,-237,-239],
  scl [-224,-228,-229,-237,-240],
  scl [-224,-228,-229,-237,-242],
  scl [-224,-228,-230,-231,-233],
  scl [-224,-228,-230,-232,-233],
  scl [-224,-228,-230,-232,-237],
  scl [-224,-228,-230,-233,-236],
  scl [-224,-228,-230,-233,-237],
  scl [-224,-228,-230,-237,-240],
  scl [-224,-228,-230,-237,-242]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-224,-228,-230,-242,-243],
  scl [-224,-228,-231,-232,-233],
  scl [-224,-228,-231,-232,-237],
  scl [-224,-228,-231,-233,-236],
  scl [-224,-228,-231,-233,-237],
  scl [-224,-228,-231,-242,-243],
  scl [-224,-228,-232,-233,-236],
  scl [-224,-228,-232,-233,-237],
  scl [-224,-228,-232,-237,-239],
  scl [-224,-228,-232,-237,-240],
  scl [-224,-228,-232,-237,-242],
  scl [-224,-228,-232,-239,-243],
  scl [-224,-228,-233,-237,-239],
  scl [-224,-228,-233,-237,-240],
  scl [-224,-228,-233,-237,-242],
  scl [-224,-228,-233,-237,-243],
  scl [-224,-228,-237,-239,-240],
  scl [-224,-228,-237,-240,-242],
  scl [1],
  scl [-7]
]
noncomputable def baseTableC8 : List Clause := [
  scl [12],
  scl [-19]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [12,8], ⟨0, 0, [(8,-1),(12,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [32,12], ⟨0, 0, [(12,-1),(32,1)]⟩),
  (scl [1,33,16,12,-128], ⟨128, 1, [(1,1),(12,1),(16,1),(33,-1)]⟩),
  (scl [-59,1,33], ⟨59, 1, [(1,1),(33,-1)]⟩),
  (scl [33,16,12,-127], ⟨127, 1, [(12,1),(16,1),(33,-1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [-60,1,34], ⟨60, 1, [(1,1),(34,-1)]⟩),
  (scl [-67,1,34,21,12], ⟨67, 1, [(1,1),(12,1),(21,-1),(34,-1)]⟩),
  (scl [1,37,12,-128], ⟨128, 1, [(1,1),(12,1),(37,1)]⟩),
  (scl [23,12,-28], ⟨28, 1, [(12,1),(23,-1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [-7,37,28,12], ⟨7, 1, [(12,1),(28,-1),(37,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩),
  (scl [1,38,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(38,1)]⟩),
  (scl [-75,47,1], ⟨75, 1, [(1,1),(47,-1)]⟩),
  (scl [12,9], ⟨0, 0, [(9,-1),(12,1)]⟩),
  (scl [128,130,1,-23], ⟨23, 1, [(1,1),(128,-2),(130,1)]⟩),
  (scl [-71,1,16], ⟨71, 1, [(1,1),(16,-1)]⟩),
  (scl [-44,128,1,16], ⟨44, 1, [(1,-1),(16,-1),(128,1)]⟩),
  (scl [36,27], ⟨0, 0, [(27,1),(36,-1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [35,31,21], ⟨0, 0, [(21,-1),(31,1),(35,1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [-61,1,12], ⟨61, 1, [(1,1),(12,-1)]⟩),
  (scl [48,44,21,16], ⟨0, 0, [(16,-1),(21,1),(44,-1),(48,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [75,-47,1], ⟨47, 1, [(1,1),(75,-1)]⟩),
  (scl [-77,46,1], ⟨77, 1, [(1,1),(46,-1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [51,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [81,1,18], ⟨0, 0, [(1,1),(18,-1),(81,-1)]⟩),
  (scl [51,140,20], ⟨0, 0, [(20,-2),(51,-1),(140,1)]⟩),
  (scl [140,49,20], ⟨0, 0, [(20,-2),(49,-1),(140,1)]⟩),
  (scl [76,140,50,49,1], ⟨0, 0, [(1,-1),(49,-1),(50,1),(76,1),(140,2)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [49,36,16,12], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [46,36,16,12], ⟨0, 0, [(36,1),(46,1)]⟩),
  (scl [49,35,16,12], ⟨0, 0, [(16,1),(35,-1),(49,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [67,41,1], ⟨0, 0, [(1,-1),(41,1),(67,1)]⟩),
  (scl [-66,47,1,16], ⟨66, 1, [(1,-1),(16,1),(47,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [45,12,-34], ⟨34, 1, [(12,1),(45,-1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [115,140,46,12], ⟨0, 0, [(12,-1),(46,1),(115,1),(140,1)]⟩),
  (scl [42,21,12,-34], ⟨34, 1, [(12,1),(21,-1),(42,1)]⟩),
  (scl [102,152,21], ⟨0, 0, [(21,-1),(102,1),(152,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [105,50,29,12], ⟨0, 0, [(29,1),(50,1),(105,1)]⟩),
  (scl [61,104,50,29], ⟨0, 0, [(29,1),(50,1),(61,-1),(104,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [75,61,50,12], ⟨0, 0, [(12,-1),(50,1),(61,-1),(75,1)]⟩),
  (scl [76,61,127,50,12], ⟨0, 0, [(12,-2),(50,1),(61,-2),(76,2),(127,1)]⟩),
  (scl [74,61,50,17,12], ⟨0, 0, [(12,1),(17,-1),(50,-1),(61,1),(74,1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [127,12,-37], ⟨37, 1, [(12,-1),(127,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [12,11], ⟨0, 0, [(11,-1),(12,1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [76,50,44,1,17], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩),
  (scl [61,1,13], ⟨0, 0, [(1,1),(13,-1),(61,-1)]⟩),
  (scl [12,10], ⟨0, 0, [(10,-1),(12,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [51,98,28], ⟨0, 0, [(28,1),(51,-1),(98,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [76,1,18], ⟨0, 0, [(1,1),(18,-1),(76,-1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [44,35,12], ⟨0, 0, [(12,1),(35,-1),(44,-1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [44,24,12], ⟨0, 0, [(12,1),(24,-1),(44,-1)]⟩),
  (scl [44,34,12], ⟨0, 0, [(12,1),(34,-1),(44,-1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [80,1,18], ⟨0, 0, [(1,1),(18,-1),(80,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [101,49,22], ⟨0, 0, [(22,1),(49,1),(101,-1)]⟩),
  (scl [92,44,22], ⟨0, 0, [(22,1),(44,1),(92,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [98,49,44,22,20,17], ⟨0, 0, [(20,-1),(22,1),(98,-1)]⟩),
  (scl [119,49,44,33,20,17], ⟨0, 0, [(20,-1),(33,1),(44,1),(119,-1)]⟩),
  (scl [51,49,38,20,16], ⟨0, 0, [(16,1),(20,-1),(38,2),(49,-1),(51,-1)]⟩),
  (scl [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [51,104,22], ⟨0, 0, [(22,1),(51,1),(104,-1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [59,113,49,33,23], ⟨0, 0, [(23,1),(49,1),(113,-1)]⟩),
  (scl [114,49,23], ⟨0, 0, [(23,1),(49,1),(114,-1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [105,50,28], ⟨0, 0, [(28,1),(50,1),(105,1)]⟩),
  (scl [81,83,41,21], ⟨0, 0, [(41,-1),(83,1)]⟩),
  (scl [81,84,41], ⟨0, 0, [(41,-1),(81,1),(84,1)]⟩),
  (scl [81,90,21,16], ⟨0, 0, [(16,-1),(21,1),(81,1),(90,-1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [105,87,17], ⟨0, 0, [(87,1),(105,-1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [51,49,1,20,-160], ⟨160, 1, [(1,2),(20,1),(49,1),(51,1)]⟩),
  (scl [51,-67,1,17], ⟨67, 1, [(1,1),(17,-1),(51,1)]⟩),
  (scl [94,49,1], ⟨0, 0, [(49,1),(94,1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [91,1,17], ⟨0, 0, [(1,1),(17,-1),(91,-1)]⟩),
  (scl [127,102,1,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [105,97,1,17], ⟨0, 0, [(1,1),(17,-1),(97,-1),(105,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (scl [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (scl [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩),
  (scl [51,103,1], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [127,1,-128], ⟨128, 1, [(1,1),(127,1)]⟩),
  (scl [51,127,101,1,-97], ⟨97, 1, [(1,1),(51,1),(101,1),(127,-1)]⟩),
  (scl [42,30,20], ⟨0, 0, [(20,-1),(30,1),(42,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [95,1,28,20], ⟨0, 0, [(1,1),(20,-2),(95,1)]⟩),
  (scl [-72,1,17], ⟨72, 1, [(1,1),(17,-1)]⟩),
  (scl [89,160,17], ⟨0, 0, [(17,-3),(89,-3),(160,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [66,46,1,21], ⟨0, 0, [(1,-1),(21,1),(46,1),(66,-1)]⟩),
  (scl [70,46,1], ⟨0, 0, [(1,-1),(46,1),(70,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [68,1,21], ⟨0, 0, [(1,-1),(21,1),(68,1)]⟩),
  (scl [77,41,1], ⟨0, 0, [(1,1),(41,-1),(77,-1)]⟩),
  (scl [73,45,1], ⟨0, 0, [(45,1),(73,1)]⟩),
  (scl [73,42,1,21], ⟨0, 0, [(42,-1),(73,1)]⟩),
  (scl [73,41,1], ⟨0, 0, [(41,-1),(73,1)]⟩),
  (scl [72,74,50,49,44,1], ⟨0, 0, [(50,-1),(72,1),(74,1)]⟩),
  (scl [68,50,49,44,1], ⟨0, 0, [(1,-1),(50,1),(68,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [87,50,22,17], ⟨0, 0, [(22,-1),(50,1),(87,1)]⟩),
  (scl [80,48,1], ⟨0, 0, [(48,1),(80,-1)]⟩),
  (scl [79,48,1], ⟨0, 0, [(48,1),(79,1)]⟩),
  (scl [77,1,17], ⟨0, 0, [(1,1),(17,-1),(77,-1)]⟩),
  (scl [80,42,1,17], ⟨0, 0, [(1,1),(42,-1),(80,-1)]⟩),
  (scl [79,42,1,17], ⟨0, 0, [(1,1),(17,-1),(42,-1),(79,1)]⟩),
  (scl [89,47,44,1,22,21], ⟨0, 0, [(22,1),(44,1),(47,-1),(89,-1)]⟩),
  (scl [83,47,44,1,22,21], ⟨0, 0, [(22,1),(44,1),(47,-1),(83,1)]⟩),
  (scl [72,91,47,44,1,22,21], ⟨0, 0, [(22,2),(44,1),(47,-1),(72,1),(91,-2)]⟩),
  (scl [72,105,85,47,44,1,21], ⟨0, 0, [(72,1),(85,-1),(105,1)]⟩),
  (scl [72,102,85,1], ⟨0, 0, [(1,-1),(72,1),(85,1),(102,1)]⟩),
  (scl [72,101,87,47,44,1,21], ⟨0, 0, [(1,-1),(21,1),(72,1),(87,1),(101,-1)]⟩),
  (scl [72,87,100,47,44,1,21], ⟨0, 0, [(1,-1),(21,1),(72,2),(87,1),(100,-1)]⟩),
  (scl [72,87,99,47,1,21], ⟨0, 0, [(1,-1),(21,1),(72,2),(87,1),(99,-1)]⟩),
  (scl [88,44,1], ⟨0, 0, [(44,1),(88,-1)]⟩),
  (scl [72,89,47,44,1,21], ⟨0, 0, [(72,1),(89,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [82,44,1], ⟨0, 0, [(44,1),(82,1)]⟩),
  (scl [72,84,47,44,1,21], ⟨0, 0, [(21,-1),(72,1),(84,1)]⟩),
  (scl [72,86,100,47,44,1,21], ⟨0, 0, [(21,1),(44,-1),(47,-1),(72,1),(100,-2)]⟩),
  (scl [72,86,98,47,44,1,21], ⟨0, 0, [(72,1),(86,-1),(98,1)]⟩),
  (scl [72,90,47,44,1,21], ⟨0, 0, [(21,-1),(44,1),(47,1),(72,1),(90,-2)]⟩),
  (scl [72,102,92,47,1], ⟨0, 0, [(47,-1),(72,1),(102,1)]⟩),
  (scl [72,83,22], ⟨0, 0, [(22,1),(72,1),(83,1)]⟩),
  (scl [72,89,22], ⟨0, 0, [(22,1),(72,1),(89,-1)]⟩),
  (scl [72,93,1,22], ⟨0, 0, [(1,-1),(22,1),(72,1),(93,-1)]⟩),
  (scl [72,86,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(86,-1)]⟩),
  (scl [87,47,22], ⟨0, 0, [(22,-1),(47,1),(87,1)]⟩),
  (scl [96,47,1], ⟨0, 0, [(1,1),(47,-1),(96,-1)]⟩),
  (scl [141,1,-160], ⟨160, 1, [(1,2),(141,1)]⟩),
  (scl [95,47,1], ⟨0, 0, [(47,-1),(95,1)]⟩),
  (scl [47,44,1,21,17,-160], ⟨160, 1, [(1,2),(17,1),(21,1),(44,1),(47,-1)]⟩),
  (scl [103,1,21], ⟨0, 0, [(1,1),(21,-1),(103,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [96,48,1], ⟨0, 0, [(48,1),(96,-1)]⟩),
  (scl [95,48,1], ⟨0, 0, [(48,1),(95,1)]⟩),
  (scl [74,97,28], ⟨0, 0, [(28,1),(74,1),(97,1)]⟩),
  (scl [-86,42,1,28], ⟨86, 1, [(1,1),(28,-1),(42,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [74,80,17], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  (scl [97,1,20], ⟨0, 0, [(1,1),(20,-1),(97,-1)]⟩),
  (scl [80,127,20], ⟨0, 0, [(20,-1),(80,-1),(127,1)]⟩),
  (scl [127,103,20], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  (scl [74,127,81,17], ⟨0, 0, [(17,-2),(74,1),(81,1),(127,1)]⟩),
  (scl [50,26,17], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [61,91,34,22], ⟨0, 0, [(22,1),(34,-1),(91,-1)]⟩),
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [48,44,20,17], ⟨0, 0, [(17,-1),(20,1),(44,-1),(48,1)]⟩),
  (scl [44,36,12], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [28,12,-23], ⟨23, 1, [(12,1),(28,-1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [61,51,90,49,20,17,12], ⟨0, 0, [(12,1),(17,-1),(61,1),(90,-1)]⟩),
  (scl [61,51,84,17,12], ⟨0, 0, [(12,1),(17,-2),(51,1),(61,1),(84,1)]⟩),
  (scl [61,51,100,49,20,12], ⟨0, 0, [(12,1),(20,-1),(49,1),(51,-1),(61,1),(100,-2)]⟩),
  (scl [51,105,98,49,20], ⟨0, 0, [(98,1),(105,-1)]⟩),
  (scl [61,51,95,49,20,12], ⟨0, 0, [(12,1),(20,-2),(61,1),(95,1)]⟩),
  (scl [104,86,17], ⟨0, 0, [(86,1),(104,-1)]⟩),
  (scl [51,117,86,49,20,17,12], ⟨0, 0, [(12,1),(20,-1),(86,1),(117,-1)]⟩),
  (scl [86,118,17,12], ⟨0, 0, [(12,1),(17,-1),(86,1),(118,-1)]⟩),
  (scl [116,61,51,12], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [61,51,117,92,49,20,17,12], ⟨0, 0, [(12,2),(17,-2),(51,1),(61,1),(117,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [61,99,93,49,17,12], ⟨0, 0, [(12,1),(17,-1),(61,1),(93,1),(99,-1)]⟩),
  (scl [61,51,49,28,20,17,12,-177], ⟨177, 1, [(12,4),(17,2),(20,1),(28,-2),(49,3),(51,1),(61,2)]⟩),
  (scl [61,51,49,28,20,17,12,-175], ⟨175, 1, [(12,4),(17,2),(20,3),(28,-2),(49,3),(51,1),(61,2)]⟩),
  (scl [61,51,49,28,20,12,-178], ⟨178, 1, [(12,2),(20,1),(28,-1),(49,1),(51,1),(61,1)]⟩),
  (scl [61,51,49,28,20,17,12,-176], ⟨176, 1, [(12,2),(17,1),(20,1),(28,-1),(49,1),(51,1),(61,1)]⟩),
  (scl [51,24,20,17,12], ⟨0, 0, [(12,1),(17,1),(20,-1),(24,-1),(51,-1)]⟩),
  (scl [51,49,29,20,12], ⟨0, 0, [(12,1),(20,-1),(29,2),(49,-1),(51,-1)]⟩),
  (scl [51,119,49,20,12], ⟨0, 0, [(12,1),(20,-1),(49,-1),(51,1),(119,-2)]⟩),
  (scl [51,118,49,20,12], ⟨0, 0, [(12,1),(20,-1),(49,-1),(51,1),(118,-2)]⟩),
  (scl [51,117,49,28,20,12], ⟨0, 0, [(12,1),(20,-1),(117,-1)]⟩),
  (scl [100,49,22], ⟨0, 0, [(22,1),(49,1),(100,-1)]⟩),
  (scl [48,30,20,12], ⟨0, 0, [(12,1),(20,-1),(30,1),(48,-1)]⟩),
  (scl [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (scl [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (scl [99,160,49,28], ⟨0, 0, [(49,1),(99,-1)]⟩),
  (scl [99,160,49,22], ⟨0, 0, [(22,3),(49,3),(99,-3),(160,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [102,1,24,20,17,12], ⟨0, 0, [(1,1),(20,-2),(102,1)]⟩),
  (scl [116,86,17,12], ⟨0, 0, [(12,1),(17,-2),(86,1),(116,1)]⟩),
  (scl [120,20,12], ⟨0, 0, [(12,1),(20,-1),(120,-1)]⟩),
  (scl [95,1,22,20], ⟨0, 0, [(1,1),(20,-3),(22,1),(95,1)]⟩),
  (scl [99,1,33,22,17,12], ⟨0, 0, [(1,1),(17,-2),(22,1),(99,-1)]⟩),
  (scl [94,1,33,28,17,12], ⟨0, 0, [(1,1),(17,-2),(94,1)]⟩),
  (scl [100,1,33,28,17,12], ⟨0, 0, [(1,1),(17,-1),(100,-1)]⟩),
  (scl [99,1,33,28,17,12], ⟨0, 0, [(1,1),(17,-1),(99,-1)]⟩),
  (scl [117,101,1,33,28,20,17,12], ⟨0, 0, [(1,1),(12,1),(20,-2),(117,-1)]⟩),
  (scl [71,1,17], ⟨0, 0, [(1,1),(17,-1),(71,-1)]⟩),
  (scl [160,1,-141], ⟨141, 1, [(1,-2),(160,1)]⟩),
  (scl [117,141,42,1,23,17], ⟨0, 0, [(1,1),(23,1),(42,-1),(117,-1),(141,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [45,27,20,17], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [71,90], ⟨0, 0, [(71,1),(90,-1)]⟩),
  (scl [141,31,17], ⟨0, 0, [(17,1),(31,2),(141,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [51,39,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-2),(39,1),(51,-1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [141,49,42,20,-17], ⟨17, 1, [(20,-1),(42,1),(49,-1),(141,1)]⟩),
  (scl [40,35,20], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [44,25,12], ⟨0, 0, [(12,1),(25,-1),(44,-1)]⟩),
  (scl [49,29,20,12], ⟨0, 0, [(12,1),(20,-1),(29,1),(49,-1)]⟩),
  (scl [73,34,16,12], ⟨0, 0, [(34,-1),(73,1)]⟩),
  (scl [51,34,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-1),(34,-1),(51,-1)]⟩),
  (scl [51,128,1,20], ⟨0, 0, [(1,-1),(20,-1),(51,-1),(128,1)]⟩),
  (scl [77,1,20], ⟨0, 0, [(1,1),(20,-1),(77,-1)]⟩),
  (scl [73,1,20], ⟨0, 0, [(1,1),(20,-2),(73,1)]⟩),
  (scl [41,38,20,12], ⟨0, 0, [(12,1),(20,-2),(38,1),(41,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [49,30,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-2),(30,1),(49,-1)]⟩),
  (scl [49,26,16,12], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [127,98,22,20], ⟨0, 0, [(20,-2),(22,1),(98,-1),(127,1)]⟩),
  (scl [127,128,94,22,20], ⟨0, 0, [(20,-5),(22,1),(94,1),(127,1),(128,1)]⟩),
  (scl [128,100,22,20], ⟨0, 0, [(20,-3),(22,1),(100,-1),(128,1)]⟩),
  (scl [127,101,22,20], ⟨0, 0, [(20,-2),(22,1),(101,-1),(127,1)]⟩),
  (scl [81,1,20], ⟨0, 0, [(1,1),(20,-1),(81,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [51,45,20,16], ⟨0, 0, [(16,1),(20,-1),(45,1),(51,-1)]⟩),
  (scl [128,99,20], ⟨0, 0, [(20,-2),(99,-2),(128,1)]⟩),
  (scl [104,1,20], ⟨0, 0, [(1,1),(20,-1),(104,-1)]⟩),
  (scl [102,141,1,20], ⟨0, 0, [(1,1),(20,-2),(102,1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [81,50,1], ⟨0, 0, [(1,-1),(50,1),(81,1)]⟩),
  (scl [74,50,1,34,30], ⟨0, 0, [(1,-1),(30,1),(34,1),(50,1),(74,-1)]⟩),
  (scl [-67,42,1], ⟨67, 1, [(1,1),(42,-1)]⟩),
  (scl [67,1,-42], ⟨42, 1, [(1,1),(67,-1)]⟩),
  (scl [104,1,21], ⟨0, 0, [(1,1),(21,-1),(104,-1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [96,42,1], ⟨0, 0, [(1,1),(42,-1),(96,-1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [73,1,17], ⟨0, 0, [(1,1),(17,-2),(73,1)]⟩),
  (scl [-55,42,1,12], ⟨55, 1, [(1,-1),(12,1),(42,1)]⟩),
  (scl [105,48,31,16,12], ⟨0, 0, [(31,1),(48,-1),(105,1)]⟩),
  (scl [1,33,29,-90], ⟨90, 1, [(1,1),(29,-1),(33,-1)]⟩),
  (scl [-81,1,21], ⟨81, 1, [(1,1),(21,-1)]⟩),
  (scl [48,1,29,12,-97], ⟨97, 1, [(1,1),(12,-1),(29,-1),(48,1)]⟩),
  (scl [105,48,25,16], ⟨0, 0, [(16,1),(25,-1),(48,-1),(105,1)]⟩),
  (scl [140,1,23,16,-150], ⟨150, 1, [(1,1),(16,1),(23,1),(140,2)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [153,1,-154], ⟨154, 1, [(1,-1),(153,1)]⟩),
  (scl [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (scl [71,1,-16], ⟨16, 1, [(1,1),(71,-1)]⟩),
  (scl [74,127,136,1,-148], ⟨148, 1, [(1,1),(74,1),(127,1),(136,1)]⟩),
  (scl [105,118,1,12], ⟨0, 0, [(105,1),(118,-1)]⟩),
  (scl [127,105,117,1,12], ⟨0, 0, [(105,1),(117,-1)]⟩),
  (scl [116,127,105,1,12], ⟨0, 0, [(105,1),(116,1)]⟩),
  (scl [79,124,127,136,1], ⟨0, 0, [(1,-2),(79,-1),(124,-1),(127,-2),(136,1)]⟩),
  (scl [79,127,136,1,123], ⟨0, 0, [(1,-1),(79,-1),(123,-1),(127,-2),(136,1)]⟩),
  (scl [79,121,127,136,1], ⟨0, 0, [(1,-1),(79,-1),(121,1),(127,-1),(136,1)]⟩),
  (scl [101,93,33,12], ⟨0, 0, [(93,1),(101,-1)]⟩),
  (scl [51,127,105,1,12,-130], ⟨130, 1, [(1,1),(12,1),(51,-1),(105,1),(127,2)]⟩),
  (scl [110,51,127,93,16,12], ⟨0, 0, [(16,1),(51,1),(93,1),(110,-1),(127,-1)]⟩),
  (scl [51,102,1,22], ⟨0, 0, [(22,1),(51,1),(102,1)]⟩),
  (scl [87,98,16], ⟨0, 0, [(87,1),(98,-1)]⟩),
  (scl [51,29,21,12], ⟨0, 0, [(12,1),(21,-1),(29,1),(51,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [138,140,-7,1], ⟨7, 1, [(1,-1),(138,1),(140,-1)]⟩),
  (scl [120,-81,1,12], ⟨81, 1, [(1,1),(12,-1),(120,1)]⟩),
  (scl [140,1,28,-152], ⟨152, 1, [(1,1),(28,-1),(140,2)]⟩),
  (scl [102,139,21], ⟨0, 0, [(21,-1),(102,1),(139,1)]⟩),
  (scl [102,1,28,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [101,34,28,12], ⟨0, 0, [(12,1),(28,-1),(34,-1),(101,-1)]⟩),
  (scl [85,1,34,21,12], ⟨0, 0, [(1,1),(12,1),(21,-1),(34,-1),(85,-1)]⟩),
  (scl [49,36,21,12], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [127,-71,1,33,12], ⟨71, 1, [(1,1),(12,1),(33,-1),(127,-1)]⟩),
  (scl [128,40,21,12,123], ⟨0, 0, [(21,-1),(40,1),(123,-1)]⟩),
  (scl [121,127,128,40,21,12], ⟨0, 0, [(21,-1),(40,1),(121,1)]⟩),
  (scl [127,122,128,40,21,12], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (scl [92,140,1,16,-138], ⟨138, 1, [(1,1),(16,1),(92,1),(140,1)]⟩),
  (scl [87,97,1,16], ⟨0, 0, [(87,1),(97,-1)]⟩),
  (scl [86,1,21,-93], ⟨93, 1, [(1,-1),(21,1),(86,1)]⟩),
  (scl [-86,93,1,21], ⟨86, 1, [(1,1),(21,-1),(93,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [59,1,-33], ⟨33, 1, [(1,1),(59,-1)]⟩),
  (scl [100,41,1,30,12], ⟨0, 0, [(1,-1),(30,1),(41,1),(100,1)]⟩),
  (scl [44,1,16,-128], ⟨128, 1, [(1,1),(16,1),(44,1)]⟩),
  (scl [-56,43,1,12], ⟨56, 1, [(1,1),(12,-1),(43,1)]⟩),
  (scl [91,46,1,28,16], ⟨0, 0, [(1,-1),(28,1),(46,1),(91,1)]⟩),
  (scl [128,1,12,-37], ⟨37, 1, [(1,-1),(12,-1),(128,1)]⟩),
  (scl [78,1,-19], ⟨19, 1, [(1,1),(78,-1)]⟩),
  (scl [46,25,16,12], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [-74,46,1,21], ⟨74, 1, [(1,-1),(21,1),(46,1)]⟩),
  (scl [139,1,30,16,12], ⟨0, 0, [(1,1),(12,1),(16,1),(30,1),(139,-1)]⟩),
  (scl [84,1,34,21,12], ⟨0, 0, [(12,1),(21,-1),(34,-1),(84,1)]⟩),
  (scl [91,1,34,30,16], ⟨0, 0, [(1,-1),(30,1),(34,1),(91,1)]⟩),
  (scl [87,34,30,21,16], ⟨0, 0, [(30,1),(34,1),(87,1)]⟩),
  (scl [82,1,30,12], ⟨0, 0, [(30,1),(82,1)]⟩),
  (scl [88,1,30,12], ⟨0, 0, [(30,1),(88,-1)]⟩),
  (scl [89,1,34,12], ⟨0, 0, [(1,1),(34,-1),(89,-1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [86,1,34,30,21,16], ⟨0, 0, [(1,-1),(30,1),(34,1),(86,1)]⟩),
  (scl [92,1,30,16,12,-150], ⟨150, 1, [(1,1),(12,2),(16,4),(30,1),(92,2)]⟩),
  (scl [92,1,30,16,12,-153], ⟨153, 1, [(1,1),(12,1),(16,2),(30,1),(92,1)]⟩),
  (scl [92,22,16], ⟨0, 0, [(16,-1),(22,1),(92,-1)]⟩),
  (scl [92,1,29,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(29,1),(92,1)]⟩),
  (scl [139,1,29,16,12,-92], ⟨92, 1, [(1,-1),(12,-1),(16,-1),(29,-1),(139,1)]⟩),
  (scl [34,12,-45], ⟨45, 1, [(12,1),(34,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [105,21,16,-92], ⟨92, 1, [(16,-1),(21,1),(105,1)]⟩),
  (scl [102,1,29,21,12], ⟨0, 0, [(21,-1),(29,1),(102,1)]⟩),
  (scl [82,1,34,22,16,12], ⟨0, 0, [(22,1),(34,-2),(82,1)]⟩),
  (scl [88,1,34,22,16,12], ⟨0, 0, [(16,-1),(22,1),(88,-1)]⟩),
  (scl [151,12,-152], ⟨152, 1, [(12,-1),(151,1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [154,-7,30,16,12], ⟨7, 1, [(12,-1),(16,-1),(30,-1),(154,1)]⟩),
  (scl [82,139,16], ⟨0, 0, [(16,-1),(82,1),(139,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [88,139,16], ⟨0, 0, [(16,-3),(88,-3),(139,1)]⟩),
  (scl [-86,127,128,98,16], ⟨86, 1, [(16,-1),(98,1),(127,-1),(128,1)]⟩),
  (scl [51,1,21,-128], ⟨128, 1, [(1,1),(21,1),(51,1)]⟩),
  (scl [73,51,138,1,21,16,12,-169], ⟨169, 1, [(1,1),(12,1),(16,1),(21,1),(51,1),(73,1),(138,1)]⟩),
  (scl [73,51,138,1,21,16,12,-168], ⟨168, 1, [(1,1),(12,1),(16,1),(21,2),(51,1),(73,1),(138,1)]⟩),
  (scl [138,12,-137], ⟨137, 1, [(12,1),(138,1)]⟩),
  (scl [138,16,12,-136], ⟨136, 1, [(12,1),(16,1),(138,1)]⟩),
  (scl [77,1,-46], ⟨46, 1, [(1,1),(77,-1)]⟩),
  (scl [77,51,138,1,21,16,12,-149], ⟨149, 1, [(1,1),(12,1),(16,1),(21,1),(51,1),(77,-1),(138,1)]⟩),
  (scl [77,51,97,1,21,-138], ⟨138, 1, [(1,1),(21,3),(51,2),(77,-1),(97,1)]⟩),
  (scl [77,94], ⟨0, 0, [(77,1),(94,1)]⟩),
  (scl [77,99], ⟨0, 0, [(77,1),(99,-1)]⟩),
  (scl [77,51,100,1,21,12,-130], ⟨130, 1, [(1,1),(12,1),(21,2),(51,2),(77,-1),(100,1)]⟩),
  (scl [77,51,135,1,21,16,12,-100], ⟨100, 1, [(1,-2),(12,-1),(16,-1),(21,-3),(51,-3),(77,2),(135,1)]⟩),
  (scl [114,1,12,-100], ⟨100, 1, [(1,1),(12,-1),(114,1)]⟩),
  (scl [77,107,21,12], ⟨0, 0, [(21,-1),(77,1),(107,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [77,51,84,1,21,16,12,-135], ⟨135, 1, [(1,2),(12,1),(16,2),(21,3),(51,2),(77,-2),(84,-1)]⟩),
  (scl [51,87,96,1,21,16], ⟨0, 0, [(87,1),(96,-1)]⟩),
  (scl [77,83,16], ⟨0, 0, [(16,-1),(77,1),(83,1)]⟩),
  (scl [51,91,96,16], ⟨0, 0, [(51,1),(91,1),(96,-1)]⟩),
  (scl [77,89,21,16,-105], ⟨105, 1, [(16,1),(21,-1),(77,-1),(89,1)]⟩),
  (scl [51,109,21,16,12,-89], ⟨89, 1, [(12,-1),(16,-1),(21,2),(51,1),(109,1)]⟩),
  (scl [77,106,12], ⟨0, 0, [(77,1),(106,1)]⟩),
  (scl [51,108,86,21,16,12], ⟨0, 0, [(86,1),(108,-1)]⟩),
  (scl [113,86,21,16,12], ⟨0, 0, [(86,1),(113,-1)]⟩),
  (scl [112,51,86,21,16,12], ⟨0, 0, [(86,1),(112,-1)]⟩),
  (scl [-70,49,1,16], ⟨70, 1, [(1,1),(16,-1),(49,1)]⟩),
  (scl [51,-78,49,1,21], ⟨78, 1, [(1,1),(21,-1),(49,1),(51,-1)]⟩),
  (scl [107,21,12,-94], ⟨94, 1, [(12,1),(21,-1),(107,1)]⟩),
  (scl [111,21,12], ⟨0, 0, [(12,-1),(21,1),(111,1)]⟩),
  (scl [89,21,16,-96], ⟨96, 1, [(16,1),(21,-1),(89,1)]⟩),
  (scl [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [127,113,46,1,12], ⟨0, 0, [(1,1),(12,1),(46,-1),(113,-1),(127,-1)]⟩),
  (scl [127,131,-7,1,16,12], ⟨7, 1, [(1,-1),(12,-1),(16,-1),(127,-1),(131,1)]⟩),
  (scl [127,92,1,16,12,-131], ⟨131, 1, [(1,1),(12,1),(16,2),(92,1),(127,1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [139,1,-140], ⟨140, 1, [(1,-1),(139,1)]⟩),
  (scl [85,140,41,1,22,21], ⟨0, 0, [(21,-1),(22,1),(41,-1),(85,-1),(140,1)]⟩),
  (scl [112,140,41,1,22,16,12], ⟨0, 0, [(16,1),(22,1),(41,-1),(112,-1),(140,1)]⟩),
  (scl [106,140,41,1,22,16,12], ⟨0, 0, [(16,1),(22,1),(41,-1),(106,1),(140,1)]⟩),
  (scl [108,140,41,1,22,21,16,12], ⟨0, 0, [(16,1),(21,-1),(22,1),(41,-1),(108,-1),(140,1)]⟩),
  (scl [110,41,22,21,16,12], ⟨0, 0, [(12,1),(21,-1),(22,1),(41,-1),(110,-1)]⟩),
  (scl [109,41,1,22,21,16,12], ⟨0, 0, [(16,1),(21,-1),(22,1),(41,-1),(109,-1)]⟩),
  (scl [106,140,41,1,28,16,12], ⟨0, 0, [(16,1),(28,-1),(41,-1),(106,1),(140,1)]⟩),
  (scl [140,41,1,28,21,12,-168], ⟨168, 1, [(1,1),(12,1),(21,1),(28,-1),(41,1),(140,3)]⟩),
  (scl [140,41,1,28,12,-169], ⟨169, 1, [(1,1),(12,1),(28,-1),(41,1),(140,3)]⟩),
  (scl [99,41,1,22,16], ⟨0, 0, [(22,1),(41,-1),(99,-1)]⟩),
  (scl [102,1,22,21], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [86,41,1,30,21,16,12], ⟨0, 0, [(1,-1),(30,1),(41,1),(86,1)]⟩),
  (scl [98,41,30,21,12], ⟨0, 0, [(30,1),(41,1),(98,1)]⟩),
  (scl [85,99,21,16], ⟨0, 0, [(85,1),(99,-1)]⟩),
  (scl [87,41,30,21,16,12], ⟨0, 0, [(30,1),(41,1),(87,1)]⟩),
  (scl [92,-59,1,28,12], ⟨59, 1, [(1,1),(12,-1),(28,1),(92,1)]⟩),
  (scl [91,41,1,-28], ⟨28, 1, [(1,1),(41,-1),(91,-1)]⟩),
  (scl [101,41,16,-28], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  (scl [73,43,1,21,16], ⟨0, 0, [(43,1),(73,1)]⟩),
  (scl [127,137,46,16,-149], ⟨149, 1, [(16,1),(46,1),(127,1),(137,1)]⟩),
  (scl [141,1,28,-159], ⟨159, 1, [(1,1),(28,-1),(141,1)]⟩),
  (scl [74,1,34,21,16], ⟨0, 0, [(16,1),(21,-1),(34,-1),(74,1)]⟩),
  (scl [128,102,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [128,-7,1,28], ⟨7, 1, [(1,-1),(28,-1),(128,1)]⟩),
  (scl [128,1,31,16], ⟨0, 0, [(1,1),(16,1),(31,1),(128,-1)]⟩),
  (scl [49,25,16], ⟨0, 0, [(16,1),(25,-1),(49,-1)]⟩),
  (scl [49,31,16], ⟨0, 0, [(31,1),(49,-1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [46,31,16,12], ⟨0, 0, [(31,1),(46,1)]⟩),
  (scl [44,16,12,-37], ⟨37, 1, [(12,-1),(16,1),(44,1)]⟩),
  (scl [51,21,12,-37], ⟨37, 1, [(12,-1),(21,1),(51,1)]⟩),
  (scl [51,30,21,16], ⟨0, 0, [(16,1),(21,-1),(30,1),(51,-1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [47,25,21,16], ⟨0, 0, [(16,1),(21,-1),(25,-1),(47,1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [44,26,21], ⟨0, 0, [(21,1),(26,-1),(44,-1)]⟩),
  (scl [70,115,139,16,12], ⟨0, 0, [(12,-1),(16,-1),(70,-1),(115,1),(139,1)]⟩),
  (scl [127,115,-47,21,12], ⟨47, 1, [(12,1),(21,1),(115,-1),(127,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [126,47,17], ⟨0, 0, [(17,-1),(47,1),(126,1)]⟩),
  (scl [51,26,12], ⟨0, 0, [(12,1),(26,-1),(51,-1)]⟩),
  (scl [69,59], ⟨0, 0, [(59,1),(69,-1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (scl [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (scl [124,40,37,21,12], ⟨0, 0, [(21,-1),(40,1),(124,-1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [48,37,21,12], ⟨0, 0, [(12,-1),(21,1),(37,-1),(48,1)]⟩),
  (scl [105,47,33,22,21,17,12], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (scl [47,38,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(38,1),(47,1)]⟩),
  (scl [159,33,21,123], ⟨0, 0, [(21,-1),(33,1),(123,-1)]⟩),
  (scl [122,159,47,33,21,17,12], ⟨0, 0, [(12,1),(21,-1),(122,-1)]⟩),
  (scl [121,159,47,33,21,17,12], ⟨0, 0, [(12,2),(21,-2),(121,2),(159,-1)]⟩),
  (scl [87,98,47,33,21,17,12], ⟨0, 0, [(87,1),(98,-1)]⟩),
  (scl [83,160,17], ⟨0, 0, [(17,-5),(83,2),(160,1)]⟩),
  (scl [105,92,47,33,21,17,12], ⟨0, 0, [(17,-1),(21,1),(92,-1),(105,1)]⟩),
  (scl [128,44,37,22,12,-136], ⟨136, 1, [(12,3),(22,1),(37,2),(44,-1),(128,1)]⟩),
  (scl [44,37,12,-16], ⟨16, 1, [(12,1),(37,1),(44,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [75,65,1,33,29,21,12,123], ⟨0, 0, [(21,-1),(29,1),(33,1),(123,-1)]⟩),
  (scl [75,124,65,33,29,21,12], ⟨0, 0, [(21,-1),(29,1),(33,1),(124,-1)]⟩),
  (scl [75,65,122,1,33,29,21,12], ⟨0, 0, [(21,-1),(29,2),(33,1),(122,-1)]⟩),
  (scl [75,121,65,1,33,29,21,12], ⟨0, 0, [(21,-1),(29,2),(33,1),(121,1)]⟩),
  (scl [75,105,65,33,23], ⟨0, 0, [(23,1),(33,-1),(65,1),(75,1),(105,-1)]⟩),
  (scl [75,-49,1,21], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  (scl [74,98,1,23,12], ⟨0, 0, [(23,-1),(74,1),(98,1)]⟩),
  (scl [40,36,21,12], ⟨0, 0, [(36,1),(40,1)]⟩),
  (scl [40,25], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [85,49,1,33,22,21,12], ⟨0, 0, [(1,1),(21,-1),(22,1),(33,-1),(49,1),(85,-1)]⟩),
  (scl [105,65,49,1,33,22,21,12], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (scl [72,105,49,1,33,28,21,12], ⟨0, 0, [(1,-1),(21,1),(28,1),(49,-1),(72,1),(105,1)]⟩),
  (scl [66,49,1,33,21,-37], ⟨37, 1, [(1,1),(21,-1),(33,-1),(49,1),(66,1)]⟩),
  (scl [126,-70,49,1,21], ⟨70, 1, [(1,1),(21,-1),(49,1),(126,-1)]⟩),
  (scl [74,1,21,-46], ⟨46, 1, [(1,1),(21,-1),(74,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [-44,126,128,1,21], ⟨44, 1, [(1,-1),(21,-1),(126,-1),(128,1)]⟩),
  (scl [81,1,-21], ⟨21, 1, [(1,1),(81,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [51,118,28,12], ⟨0, 0, [(28,-1),(51,1),(118,-1)]⟩),
  (scl [49,38,17,12], ⟨0, 0, [(12,1),(17,-1),(38,1),(49,-1)]⟩),
  (scl [77,34,12], ⟨0, 0, [(12,1),(34,-1),(77,-1)]⟩),
  (scl [118,50,22,12], ⟨0, 0, [(22,1),(50,-1),(118,-1)]⟩),
  (scl [96,50,49,22], ⟨0, 0, [(22,1),(49,1),(50,-1),(96,-1)]⟩),
  (scl [95,50,49,22], ⟨0, 0, [(22,1),(49,1),(50,-1),(95,1)]⟩),
  (scl [60,83,12], ⟨0, 0, [(60,1),(83,1)]⟩),
  (scl [90,33,22,12], ⟨0, 0, [(22,1),(33,-1),(90,-1)]⟩),
  (scl [114,46,22,12], ⟨0, 0, [(22,1),(46,-1),(114,-1)]⟩),
  (scl [127,26,16,12], ⟨0, 0, [(12,1),(16,1),(26,-1),(127,-1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [51,47,41,38,12], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [51,27,12], ⟨0, 0, [(27,1),(51,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [49,25,12], ⟨0, 0, [(12,1),(25,-1),(49,-1)]⟩),
  (scl [106,49,1,33,28,17,12], ⟨0, 0, [(1,1),(12,1),(17,-3),(106,1)]⟩),
  (scl [51,117,49,1,33,28,17,12], ⟨0, 0, [(1,1),(12,1),(17,-2),(51,1),(117,-1)]⟩),
  (scl [51,117,47,1,34,28,16,12], ⟨0, 0, [(12,1),(28,-1),(34,-1),(51,1),(117,-1)]⟩),
  (scl [51,47,1,34,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(34,-1),(47,1),(51,1)]⟩),
  (scl [51,117,140,1,23], ⟨0, 0, [(23,1),(51,1),(117,-1),(140,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [85,96,16], ⟨0, 0, [(85,1),(96,-1)]⟩),
  (scl [79,126,128,16], ⟨0, 0, [(16,-1),(79,1),(126,1)]⟩),
  (scl [101,45,28,16], ⟨0, 0, [(28,-1),(45,1),(101,-1)]⟩),
  (scl [96,50,45,1,28,16], ⟨0, 0, [(16,1),(28,-1),(45,1),(50,-1),(96,-1)]⟩),
  (scl [93,45,22], ⟨0, 0, [(22,1),(45,1),(93,-1)]⟩),
  (scl [85,50,45,1,22], ⟨0, 0, [(22,1),(45,1),(50,-1),(85,-1)]⟩),
  (scl [84,50,45,1,22], ⟨0, 0, [(22,1),(45,1),(50,-1),(84,1)]⟩),
  (scl [79,125,128,16,12], ⟨0, 0, [(12,-2),(16,-2),(79,2),(125,2),(128,1)]⟩),
  (scl [80,93,97,140,16], ⟨0, 0, [(16,-1),(80,-1),(93,-1),(97,1),(140,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [85,97,140,16], ⟨0, 0, [(16,-1),(85,-1),(97,1),(140,1)]⟩),
  (scl [85,98,139,16], ⟨0, 0, [(16,-3),(85,-3),(98,3),(139,1)]⟩),
  (scl [80,93,98,139,16], ⟨0, 0, [(16,-1),(80,-1),(93,-1),(98,1),(139,1)]⟩),
  (scl [-91,84,50], ⟨91, 1, [(50,1),(84,-1)]⟩),
  (scl [128,1,22,12,-137], ⟨137, 1, [(1,-1),(12,1),(22,1),(128,2)]⟩),
  (scl [128,1,22,-138], ⟨138, 1, [(1,-1),(22,1),(128,2)]⟩),
  (scl [128,1,-127], ⟨127, 1, [(1,-1),(128,1)]⟩),
  (scl [80,102], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [80,116,22,12], ⟨0, 0, [(22,1),(80,1),(116,1)]⟩),
  (scl [140,1,23,-151], ⟨151, 1, [(1,1),(23,1),(140,2)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [127,136,50,46,-168], ⟨168, 1, [(46,1),(50,1),(127,2),(136,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [51,47,34,30], ⟨0, 0, [(30,1),(34,1),(47,-1),(51,-1)]⟩),
  (scl [80,127,-50,128], ⟨50, 1, [(80,-1),(127,-1),(128,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [46,26,16,12], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [108,139,50,46,38,22,16], ⟨0, 0, [(16,-1),(22,2),(38,-1),(46,-2),(50,-2),(108,-2),(139,1)]⟩),
  (scl [111,50,46,38,16,12], ⟨0, 0, [(12,-1),(46,1),(50,1),(111,1)]⟩),
  (scl [110,50,46,38,22,16], ⟨0, 0, [(22,-1),(38,1),(46,1),(50,1),(110,1)]⟩),
  (scl [109,139,50,46,38,22,16,12], ⟨0, 0, [(12,1),(16,1),(22,-1),(38,2),(46,1),(50,1),(109,1),(139,-1)]⟩),
  (scl [113,139,46,38,22,16], ⟨0, 0, [(22,1),(46,-1),(113,-1)]⟩),
  (scl [112,139,46,22,12], ⟨0, 0, [(22,1),(46,-1),(112,-1),(139,1)]⟩),
  (scl [107,139,50,46,38,22,16], ⟨0, 0, [(22,1),(46,-1),(50,-1),(107,1)]⟩),
  (scl [86,139,50,46,38,28,16,12], ⟨0, 0, [(16,1),(28,1),(38,2),(46,1),(50,1),(86,1),(139,-1)]⟩),
  (scl [93,46,28,16], ⟨0, 0, [(28,1),(46,1),(93,1)]⟩),
  (scl [89,139,46,28,16], ⟨0, 0, [(16,-1),(28,-1),(46,-1),(89,-1),(139,1)]⟩),
  (scl [87,50,46,38,28,16,12], ⟨0, 0, [(28,1),(38,1),(46,1),(50,1),(87,1)]⟩),
  (scl [105,49,44,22,21,17], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (scl [87,49,44,22,21,17], ⟨0, 0, [(21,1),(22,-1),(44,-1),(87,1)]⟩),
  (scl [93,49,44,22,17], ⟨0, 0, [(17,-1),(22,1),(93,-1)]⟩),
  (scl [105,49,44,28,21,17], ⟨0, 0, [(17,-1),(21,1),(28,1),(44,-1),(105,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [115,49,44,17,12], ⟨0, 0, [(12,1),(17,-1),(115,-1)]⟩),
  (scl [124,49,44,33,21,17], ⟨0, 0, [(21,-1),(33,1),(124,-1)]⟩),
  (scl [48,45,21,17], ⟨0, 0, [(17,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [48,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [73,48,21], ⟨0, 0, [(48,1),(73,1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [44,28,-92], ⟨92, 1, [(28,-1),(44,1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [74,50,41,1,16,-128], ⟨128, 1, [(1,2),(16,1),(41,-1),(50,-1),(74,1)]⟩),
  (scl [113,139,41,38,28], ⟨0, 0, [(28,-1),(38,-1),(41,-1),(113,-1),(139,1)]⟩),
  (scl [109,139,140,50,41,38,28], ⟨0, 0, [(28,1),(38,1),(41,1),(50,1),(109,1),(139,-1),(140,1)]⟩),
  (scl [112,139,140,41,38,28], ⟨0, 0, [(28,-1),(38,-1),(41,-1),(112,-1),(140,2)]⟩),
  (scl [110,50,41,38,28], ⟨0, 0, [(28,1),(38,1),(41,1),(50,1),(110,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [111,140,50,41,38], ⟨0, 0, [(38,1),(41,1),(50,1),(111,1),(140,1)]⟩),
  (scl [66,47,1,17], ⟨0, 0, [(1,1),(17,-1),(47,-1),(66,1)]⟩),
  (scl [74,65,50,33,12], ⟨0, 0, [(33,-1),(50,1),(65,1),(74,-1)]⟩),
  (scl [70,1,33,12,-19], ⟨19, 1, [(1,1),(12,1),(33,-1),(70,-1)]⟩),
  (scl [72,46,1,33,12], ⟨0, 0, [(1,-1),(46,1),(72,1)]⟩),
  (scl [65,46,1,33,12,-127], ⟨127, 1, [(1,1),(12,1),(33,-1),(46,-1),(65,1)]⟩),
  (scl [68,50,46,1,33,12], ⟨0, 0, [(1,-1),(46,1),(50,1),(68,1)]⟩),
  (scl [66,50,46,1,33,12], ⟨0, 0, [(1,-1),(46,1),(50,1),(66,-1)]⟩),
  (scl [108,50,49,1,28,12], ⟨0, 0, [(12,1),(28,-1),(49,1),(50,-1),(108,-1)]⟩),
  (scl [109,50,49,1,33,28,17,12], ⟨0, 0, [(1,1),(12,1),(17,-1),(28,-1),(50,-1),(109,-1)]⟩),
  (scl [112,49,1,33,28,17,12], ⟨0, 0, [(1,1),(12,1),(17,-2),(112,-1)]⟩),
  (scl [107,50,49,1,28,12], ⟨0, 0, [(28,-1),(49,1),(50,-1),(107,1)]⟩),
  (scl [110,50,49,33,28,17,12], ⟨0, 0, [(12,-1),(28,1),(50,1),(110,1)]⟩),
  (scl [111,50,33,17], ⟨0, 0, [(33,-1),(50,1),(111,1)]⟩),
  (scl [40,26,12], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [98,50,49,44,22,17], ⟨0, 0, [(22,-1),(50,1),(98,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [85,50,49,44,1,22,17], ⟨0, 0, [(1,1),(17,-1),(22,1),(50,-1),(85,-1)]⟩),
  (scl [83,140,49,1,22,16], ⟨0, 0, [(16,-1),(22,1),(49,1),(83,1),(140,1)]⟩),
  (scl [89,140,49,1,22,16], ⟨0, 0, [(16,-1),(22,1),(49,1),(89,-1),(140,1)]⟩),
  (scl [86,140,50,49,1,22,16], ⟨0, 0, [(1,-1),(22,-1),(49,-1),(50,1),(86,1),(140,1)]⟩),
  (scl [79,122,128,136], ⟨0, 0, [(79,-1),(122,-1),(128,-1),(136,1)]⟩),
  (scl [104,85,46,16], ⟨0, 0, [(46,1),(85,1),(104,-1)]⟩),
  (scl [80,127,104,128,12,-130], ⟨130, 1, [(12,1),(80,-1),(104,1),(127,1),(128,1)]⟩),
  (scl [50,49,27,16], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [46,27,16], ⟨0, 0, [(27,1),(46,1)]⟩),
  (scl [70,74,80,1,16,-127], ⟨127, 1, [(1,-1),(16,1),(70,1),(74,1),(80,1)]⟩),
  (scl [49,48], ⟨0, 0, [(48,1),(49,-1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [127,119,137,50,1], ⟨0, 0, [(1,-1),(50,-1),(119,-1),(127,-2),(137,1)]⟩),
  (scl [102,97,49], ⟨0, 0, [(97,1),(102,1)]⟩),
  (scl [73,56,21,12], ⟨0, 0, [(56,1),(73,1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩),
  (scl [74,86,22,16], ⟨0, 0, [(22,-1),(74,1),(86,1)]⟩),
  (scl [74,87,1,22,16], ⟨0, 0, [(22,-1),(74,1),(87,1)]⟩),
  (scl [80,95,45,28,16], ⟨0, 0, [(28,-1),(45,1),(80,1),(95,1)]⟩),
  (scl [74,80,99,45,1,28,16], ⟨0, 0, [(1,1),(74,-1),(80,-1),(99,-1)]⟩),
  (scl [74,80,94,45,1,28,16], ⟨0, 0, [(28,-1),(45,2),(94,1)]⟩),
  (scl [100,45,1,28,16], ⟨0, 0, [(28,-1),(45,1),(100,-1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-8],[161,165]),
  (scl [-32],[161,167]),
  (scl [-33,-16,128],[159,161,168]),
  (scl [59,-33],[159,169]),
  (scl [-33,-16,127],[161,170]),
  (scl [60,-34],[159,173]),
  (scl [67,-34,-21],[159,161,174]),
  (scl [-37,128],[159,161,175]),
  (scl [-23,28],[161,176]),
  (scl [-37,-28],[160,161,178]),
  (scl [-38,-16,139],[159,161,180]),
  (scl [75,-47],[159,181]),
  (scl [-9],[161,182]),
  (scl [-128,-130,23],[159,183]),
  (scl [71,-16],[159,184]),
  (scl [44,-128,-16],[159,185]),
  (scl [61],[159,161,193]),
  (scl [-75,47],[159,195]),
  (scl [77,-46],[159,196]),
  (scl [-81,-18],[159,203]),
  (scl [-76,-140,-50,-49],[159,206]),
  (scl [-49,-36,-16],[161,208]),
  (scl [-46,-36,-16],[161,209]),
  (scl [-49,-35,-16],[161,210]),
  (scl [-67,-41],[159,214]),
  (scl [66,-47,-16],[159,215]),
  (scl [-45,34],[161,217]),
  (scl [-115,-140,-46],[161,219])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-42,-21,34],[161,220]),
  (scl [-105,-50,-29],[161,223]),
  (scl [-104,-50,-29],[794,224]),
  (scl [-75,-50],[794,161,227]),
  (scl [-76,-127,-50],[794,161,228]),
  (scl [-74,-50,-17],[794,161,229]),
  (scl [-127,37],[161,234]),
  (scl [-11],[161,237]),
  (scl [-76,-50,-44,-17],[159,245]),
  (scl [-13],[794,159,246]),
  (scl [-10],[161,247]),
  (scl [224],[816,160,778,790,813,6]),
  (scl [-76,-18],[159,253]),
  (scl [-44,-35],[161,260]),
  (scl [-44,-24],[161,262]),
  (scl [-44,-34],[161,263]),
  (scl [-80,-18],[159,266]),
  (scl [-49,-37,-17],[815,285]),
  (scl [-51,-49,-20,160],[159,307]),
  (scl [-51,67,-17],[159,308]),
  (scl [-94,-49],[159,309]),
  (scl [-91,-17],[159,311]),
  (scl [-127,-102,-21],[159,312]),
  (scl [-105,-97,-17],[159,313]),
  (scl [-51,-103],[159,319]),
  (scl [-127,128],[159,320]),
  (scl [-51,-127,-101,97],[159,321]),
  (scl [-95,-28,-20],[159,323])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [72,-17],[159,324]),
  (scl [-66,-46,-21],[159,329]),
  (scl [-70,-46],[159,330]),
  (scl [-68,-21],[159,332]),
  (scl [-77,-41],[159,333]),
  (scl [-73,-45],[159,334]),
  (scl [-73,-42,-21],[159,335]),
  (scl [-73,-41],[159,336]),
  (scl [-72,-74,-50,-49,-44],[159,337]),
  (scl [-68,-50,-49,-44],[159,338]),
  (scl [-80,-48],[159,340]),
  (scl [-79,-48],[159,341]),
  (scl [-77,-17],[159,342]),
  (scl [-80,-42,-17],[159,343]),
  (scl [-79,-42,-17],[159,344]),
  (scl [-89,-47,-44,-22,-21],[159,345]),
  (scl [-83,-47,-44,-22,-21],[159,346]),
  (scl [-72,-91,-47,-44,-22,-21],[159,347]),
  (scl [-72,-105,-85,-47,-44,-21],[159,348]),
  (scl [-72,-102,-85],[159,349]),
  (scl [-72,-101,-87,-47,-44,-21],[159,350]),
  (scl [-72,-87,-100,-47,-44,-21],[159,351]),
  (scl [-72,-87,-99,-47,-21],[159,352]),
  (scl [-88,-44],[159,353]),
  (scl [-72,-89,-47,-44,-21],[159,354]),
  (scl [-82,-44],[159,355]),
  (scl [-72,-84,-47,-44,-21],[159,356]),
  (scl [-72,-86,-100,-47,-44,-21],[159,357])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-72,-86,-98,-47,-44,-21],[159,358]),
  (scl [-72,-90,-47,-44,-21],[159,359]),
  (scl [-72,-102,-92,-47],[159,360]),
  (scl [-72,-93,-22],[159,363]),
  (scl [-96,-47],[159,366]),
  (scl [-141,160],[159,367]),
  (scl [-95,-47],[159,368]),
  (scl [-47,-44,-21,-17,160],[159,369]),
  (scl [-103,-21],[159,370]),
  (scl [-96,-48],[159,371]),
  (scl [-95,-48],[159,372]),
  (scl [86,-42,-28],[159,374]),
  (scl [-97,-20],[159,377]),
  (scl [-91,-34,-22],[794,385]),
  (scl [-44,-36],[161,390]),
  (scl [-28,23],[161,391]),
  (scl [-51,-90,-49,-20,-17],[794,161,393]),
  (scl [-51,-84,-17],[794,161,394]),
  (scl [-51,-100,-49,-20],[794,161,395]),
  (scl [-51,-95,-49,-20],[794,161,397]),
  (scl [-51,-117,-86,-49,-20,-17],[161,399]),
  (scl [-86,-118,-17],[161,400]),
  (scl [-116,-51],[794,161,401]),
  (scl [-51,-117,-92,-49,-20,-17],[794,161,402]),
  (scl [-99,-93,-49,-17],[794,161,403]),
  (scl [-51,-49,-28,-20,-17,177],[794,161,404]),
  (scl [-51,-49,-28,-20,-17,175],[794,161,405]),
  (scl [-51,-49,-28,-20,178],[794,161,406])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-51,-49,-28,-20,-17,176],[794,161,407]),
  (scl [-51,-24,-20,-17],[161,408]),
  (scl [-51,-49,-29,-20],[161,409]),
  (scl [-51,-119,-49,-20],[161,410]),
  (scl [-51,-118,-49,-20],[161,411]),
  (scl [-51,-117,-49,-28,-20],[161,412]),
  (scl [-48,-30,-20],[161,414]),
  (scl [-105,-119],[161,415]),
  (scl [-102,-24,-20,-17],[159,161,419]),
  (scl [-116,-86,-17],[161,420]),
  (scl [-120,-20],[161,421]),
  (scl [-95,-22,-20],[159,422]),
  (scl [-99,-33,-22,-17],[159,161,423]),
  (scl [-94,-33,-28,-17],[159,161,424]),
  (scl [-100,-33,-28,-17],[159,161,425]),
  (scl [-99,-33,-28,-17],[159,161,426]),
  (scl [-117,-101,-33,-28,-20,-17],[159,161,427]),
  (scl [-71,-17],[159,428]),
  (scl [-160,141],[159,429]),
  (scl [-117,-141,-42,-23,-17],[159,430]),
  (scl [-51,-39,-20,-16],[161,435]),
  (scl [-44,-25],[161,443]),
  (scl [-49,-29,-20],[161,444]),
  (scl [-73,-34,-16],[161,445]),
  (scl [-51,-34,-20,-16],[161,446]),
  (scl [-51,-128,-20],[159,447]),
  (scl [-77,-20],[159,448]),
  (scl [-73,-20],[159,449])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-41,-38,-20],[161,450]),
  (scl [-49,-30,-20,-16],[161,451]),
  (scl [-49,-26,-16],[161,452]),
  (scl [-81,-20],[159,457]),
  (scl [-104,-20],[159,461]),
  (scl [-102,-141,-20],[159,462]),
  (scl [-81,-50],[159,467]),
  (scl [-74,-50,-34,-30],[159,468]),
  (scl [67,-42],[159,469]),
  (scl [-67,42],[159,470]),
  (scl [-104,-21],[159,471]),
  (scl [-96,-42],[159,473]),
  (scl [-73,-17],[159,475]),
  (scl [55,-42],[159,161,476]),
  (scl [-105,-48,-31,-16],[161,477]),
  (scl [-33,-29,90],[159,478]),
  (scl [81,-21],[159,479]),
  (scl [-48,-29,97],[159,161,480]),
  (scl [-140,-23,-16,150],[159,482]),
  (scl [-153,154],[159,483]),
  (scl [-71,16],[159,485]),
  (scl [-74,-127,-136,148],[159,486]),
  (scl [-105,-118],[159,161,487]),
  (scl [-127,-105,-117],[159,161,488]),
  (scl [-116,-127,-105],[159,161,489]),
  (scl [-79,-124,-127,-136],[159,490]),
  (scl [-79,-127,-136,-123],[159,491]),
  (scl [-79,-121,-127,-136],[159,492])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-101,-93,-33],[161,493]),
  (scl [-51,-127,-105,130],[159,161,494]),
  (scl [-110,-51,-127,-93,-16],[161,495]),
  (scl [-51,-102,-22],[159,496]),
  (scl [-51,-29,-21],[161,498]),
  (scl [-138,-140],[160,159,499]),
  (scl [-120,81],[159,161,500]),
  (scl [-140,-28,152],[159,501]),
  (scl [-102,-28,-21],[159,503]),
  (scl [-101,-34,-28],[161,504]),
  (scl [-85,-34,-21],[159,161,505]),
  (scl [-49,-36,-21],[161,506]),
  (scl [-127,71,-33],[159,161,507]),
  (scl [-128,-40,-21,-123],[161,508]),
  (scl [-121,-127,-128,-40,-21],[161,509]),
  (scl [-127,-122,-128,-40,-21],[161,510]),
  (scl [-92,-140,-16,138],[159,511]),
  (scl [-87,-97,-16],[159,512]),
  (scl [-86,-21,93],[159,513]),
  (scl [86,-93,-21],[159,514]),
  (scl [-59,33],[159,515]),
  (scl [-100,-41,-30],[159,161,516]),
  (scl [-44,-16,128],[159,517]),
  (scl [56,-43],[159,161,518]),
  (scl [-91,-46,-28,-16],[159,519]),
  (scl [-128,37],[159,161,520]),
  (scl [-78],[159,162,521]),
  (scl [-46,-25,-16],[161,522])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [74,-46,-21],[159,523]),
  (scl [-139,-30,-16],[159,161,524]),
  (scl [-84,-34,-21],[159,161,525]),
  (scl [-91,-34,-30,-16],[159,526]),
  (scl [-82,-30],[159,161,528]),
  (scl [-88,-30],[159,161,529]),
  (scl [-89,-34],[159,161,530]),
  (scl [-86,-34,-30,-21,-16],[159,531]),
  (scl [-92,-30,-16,150],[159,161,532]),
  (scl [-92,-30,-16,153],[159,161,533]),
  (scl [-92,-29,-16,139],[159,161,535]),
  (scl [-139,-29,-16,92],[159,161,536]),
  (scl [-34,45],[161,537]),
  (scl [-102,-29,-21],[159,161,540]),
  (scl [-82,-34,-22,-16],[159,161,541]),
  (scl [-88,-34,-22,-16],[159,161,542]),
  (scl [-151,152],[161,543]),
  (scl [-154,-30,-16],[160,161,545]),
  (scl [-51,-21,128],[159,549]),
  (scl [-73,-51,-138,-21,-16,169],[159,161,550]),
  (scl [-73,-51,-138,-21,-16,168],[159,161,551]),
  (scl [-138,137],[161,552]),
  (scl [-138,-16,136],[161,553]),
  (scl [-77,46],[159,554]),
  (scl [-77,-51,-138,-21,-16,149],[159,161,555]),
  (scl [-77,-51,-97,-21,138],[159,556]),
  (scl [-77,-51,-100,-21,130],[159,161,559]),
  (scl [-77,-51,-135,-21,-16,100],[159,161,560])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-114,100],[159,161,561]),
  (scl [-77,-107,-21],[161,562]),
  (scl [-77,-51,-84,-21,-16,135],[159,161,563]),
  (scl [-51,-87,-96,-21,-16],[159,564]),
  (scl [-51,-109,-21,-16,89],[161,568]),
  (scl [-77,-106],[161,569]),
  (scl [-51,-108,-86,-21,-16],[161,570]),
  (scl [-113,-86,-21,-16],[161,571]),
  (scl [-112,-51,-86,-21,-16],[161,572]),
  (scl [70,-49,-16],[159,573]),
  (scl [-51,-49,-21],[972,159,574]),
  (scl [-107,-21,94],[161,575]),
  (scl [-111,-21],[161,576]),
  (scl [-127,-113,-46],[159,161,579]),
  (scl [-127,-131,-16],[160,159,161,580]),
  (scl [-127,-92,-16,131],[159,161,581]),
  (scl [-139,140],[159,583]),
  (scl [-85,-140,-41,-22,-21],[159,584]),
  (scl [-112,-140,-41,-22,-16],[159,161,585]),
  (scl [-106,-140,-41,-22,-16],[159,161,586]),
  (scl [-108,-140,-41,-22,-21,-16],[159,161,587]),
  (scl [-110,-41,-22,-21,-16],[161,588]),
  (scl [-109,-41,-22,-21,-16],[159,161,589]),
  (scl [-106,-140,-41,-28,-16],[159,161,590]),
  (scl [-140,-41,-28,-21,168],[159,161,591]),
  (scl [-140,-41,-28,169],[159,161,592]),
  (scl [-99,-41,-22,-16],[159,593]),
  (scl [-102,-22,-21],[159,594])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-86,-41,-30,-21,-16],[159,161,595]),
  (scl [-98,-41,-30,-21],[161,596]),
  (scl [-87,-41,-30,-21,-16],[161,598]),
  (scl [-92,59,-28],[159,161,599]),
  (scl [-91,-41,28],[159,600]),
  (scl [-73,-43,-21,-16],[159,602]),
  (scl [-141,-28,159],[159,604]),
  (scl [-74,-34,-21,-16],[159,605]),
  (scl [-128,-28],[160,159,607]),
  (scl [-128,-31,-16],[159,608]),
  (scl [-46,-31,-16],[161,612]),
  (scl [-44,-16,37],[161,613]),
  (scl [-51,-21,37],[161,614]),
  (scl [-70,-115,-139,-16],[161,620]),
  (scl [-127,-115,47,-21],[161,621]),
  (scl [-51,-26],[161,624]),
  (scl [-125,-21],[161,629]),
  (scl [-124,-40,-37,-21],[161,630]),
  (scl [-48,-37,-21],[161,632]),
  (scl [-105,-47,-33,-22,-21,-17],[161,633]),
  (scl [-47,-38,-21,-17],[161,634]),
  (scl [-122,-159,-47,-33,-21,-17],[161,636]),
  (scl [-121,-159,-47,-33,-21,-17],[161,637]),
  (scl [-87,-98,-47,-33,-21,-17],[161,638]),
  (scl [-105,-92,-47,-33,-21,-17],[161,640]),
  (scl [-128,-44,-37,-22,136],[161,641]),
  (scl [-44,-37,16],[161,642]),
  (scl [-75,-65,-33,-29,-21,-123],[159,161,643])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-75,-124,-65,-33,-29,-21],[161,644]),
  (scl [-75,-65,-122,-33,-29,-21],[159,161,645]),
  (scl [-75,-121,-65,-33,-29,-21],[159,161,646]),
  (scl [-75,49,-21],[159,648]),
  (scl [-74,-98,-23],[159,161,649]),
  (scl [-40,-36,-21],[161,650]),
  (scl [-85,-49,-33,-22,-21],[159,161,653]),
  (scl [-105,-65,-49,-33,-22,-21],[159,161,654]),
  (scl [-72,-105,-49,-33,-28,-21],[159,161,655]),
  (scl [-66,-49,-33,-21,37],[159,656]),
  (scl [-126,70,-49,-21],[159,657]),
  (scl [-74,-21,46],[159,658]),
  (scl [44,-126,-128,-21],[159,659]),
  (scl [-81,21],[159,660]),
  (scl [-51,-118,-28],[161,662]),
  (scl [-49,-38,-17],[161,663]),
  (scl [-77,-34],[161,664]),
  (scl [-118,-50,-22],[161,665]),
  (scl [-60,-83],[161,668]),
  (scl [-90,-33,-22],[161,669]),
  (scl [-114,-46,-22],[161,670]),
  (scl [-127,-26,-16],[161,671]),
  (scl [-51,-47,-41,-38],[161,673]),
  (scl [-51,-27],[161,674]),
  (scl [-49,-25],[161,675]),
  (scl [-106,-49,-33,-28,-17],[159,161,676]),
  (scl [-51,-117,-49,-33,-28,-17],[159,161,677]),
  (scl [-51,-117,-47,-34,-28,-16],[159,161,678])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-51,-47,-34,-16,139],[159,161,679]),
  (scl [-51,-117,-140,-23],[159,680]),
  (scl [-96,-50,-45,-28,-16],[159,685]),
  (scl [-85,-50,-45,-22],[159,687]),
  (scl [-84,-50,-45,-22],[159,688]),
  (scl [-79,-125,-128,-16],[161,689]),
  (scl [-128,-22,137],[159,161,695]),
  (scl [-128,-22,138],[159,696]),
  (scl [-128,127],[159,697]),
  (scl [-80,-116,-22],[161,700]),
  (scl [-140,-23,151],[159,701]),
  (scl [-46,-26,-16],[161,707]),
  (scl [-111,-50,-46,-38,-16],[161,709]),
  (scl [-109,-139,-50,-46,-38,-22,-16],[161,711]),
  (scl [-112,-139,-46,-22],[161,713]),
  (scl [-86,-139,-50,-46,-38,-28,-16],[161,715]),
  (scl [-87,-50,-46,-38,-28,-16],[161,718]),
  (scl [-115,-49,-44,-17],[161,723]),
  (scl [-74,-50,-41,-16,128],[159,734]),
  (scl [-66,-47,-17],[159,740]),
  (scl [-74,-65,-50,-33],[161,741]),
  (scl [-70,-33],[159,161,162,742]),
  (scl [-72,-46,-33],[159,161,743]),
  (scl [-65,-46,-33,127],[159,161,744]),
  (scl [-68,-50,-46,-33],[159,161,745]),
  (scl [-66,-50,-46,-33],[159,161,746]),
  (scl [-108,-50,-49,-28],[159,161,747]),
  (scl [-109,-50,-49,-33,-28,-17],[159,161,748])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-112,-49,-33,-28,-17],[159,161,749]),
  (scl [-107,-50,-49,-28],[159,161,750]),
  (scl [-110,-50,-49,-33,-28,-17],[161,751]),
  (scl [-40,-26],[161,753]),
  (scl [-85,-50,-49,-44,-22,-17],[159,755]),
  (scl [-83,-140,-49,-22,-16],[159,756]),
  (scl [-89,-140,-49,-22,-16],[159,757]),
  (scl [-86,-140,-50,-49,-22,-16],[159,758]),
  (scl [-80,-127,-104,-128,130],[161,761]),
  (scl [-70,-74,-80,-16,127],[159,764]),
  (scl [-127,-119,-137,-50],[159,768]),
  (scl [-73,-56,-21],[161,770]),
  (scl [-74,-87,-22,-16],[159,773]),
  (scl [-74,-80,-99,-45,-28,-16],[159,775]),
  (scl [-74,-80,-94,-45,-28,-16],[159,776]),
  (scl [-100,-45,-28,-16],[159,777]),
  (scl [-21,-242,-243],[162,817,164,199,870,928,8,124,125,14,992,606,1038,1094,20,786,947,791]),
  (scl [-128,-130],[1038,791,786]),
  (scl [-51,237,81],[222,225,17]),
  (scl [-17,76,-50,236],[972,809,846,930,811,16]),
  (scl [77,127,-16,-80,75,48,47,232,236],[972,375,796,13,277,1011,16,1123]),
  (scl [128,-16,-80,42,43,75,48,47,232,236,231],[166,831,968,1134,838,681,12]),
  (scl [-227,-242,-243],[817,1130,9,54,146,1071,62,84,90,93,81,1132,14,212,213,809,232,235,463,464,17,375,1133,7,1135,793,1039,971,1038,1094,259,820,911,177,326,291,786,1079,1107,10,1011,1092,1093,1055,13,603,703,2]),
  (scl [-16,139,-49,128,36,230],[779,265,986,437,785,780,801,788,11]),
  (scl [-80,-20,226,231,230,-228],[972,817,286,795,917,916,388,387,269,201,225,844,375,378,728,14,16,1094,147,13,205,265,268,1018,1137,7,438,198,847,12,439]),
  (scl [28,22,30,31,24,25,29,27,26,229],[786,10]),
  (scl [-242,-243],[817,162,1130,9,1071,141,146,54,1136,8,201,269,286,386,388,922,1138,17,158,133,151,155,14,204,211,830,915,1045,1081,727,1018,13,1137,824,892,1082,7,908,392,891,923,434,322,20,290,1139,1036,887,888,889,890,5]),
  (scl [-22,102,-44,-20,-51,-237,96,-49,-17,-228],[817,922,874,881,880,824,830,826,290,280,418,287,20,19,157])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-42,-49,-17,-228,-243],[162,817,779,1082,317,265,986,1073,437,826,823,827,1140,806,270,271,314,847,848,431,464,929,1071,17,952,156,93,14,8,830,884,879,891,306,824,880,881,893,894,878,874,922,283,322,440,22,325,639,923,434,857,859,882,885,895,1141,1139,126,130,131,132,11,20,396,305,18,886,946,19]),
  (scl [-20,-49,-17,-228,-243],[817,972,1142,392,268,265,930,846,198,197,201,286,386,387,921,439,14,795,12,156,144,17,16,375]),
  (scl [-49,-17,-228,-243],[162,817,198,197,265,268,1142,392,1143,8,74,84,90,12,14,814,1133]),
  (scl [-227,51,-17,-228,-243],[817,84,90,93,14,235,924,1133,17,375]),
  (scl [51,-17,-228,-243],[162,972,817,1144,930,846,202,1145,8,201,286,386,387,921,14,795,156,17,844,375,13,16,147]),
  (scl [-22,240,104,-51],[830,290,949,20]),
  (scl [-20,239,-232,-51,-17,-228,242],[817,779,392,929,271,727,1081,1045,884,907,792,874,900,921,922,322,440,891,284,304,1132,821,911,616,1056,150,127,136,11,317,1147,1139,833,251,383,1072,905,903,904,22,19,906]),
  (scl [-17,-228,-243],[162,817,972,1140,202,846,930,1144,1146,211,230,825,310,13,226,152,1148,8,90,93,16,1132,236]),
  (scl [-227,-51,-228,-243],[817,1081,1045,211,1149,34,62,93,1132,797,1071,7,928,1012,992,1042,1061,950,615,793,1039,303,1038,1094,789,911,1139,1092,1093,1055,1147,80,13,974,603,939,1]),
  (scl [-49,-16,-20,-51,-228,242],[817,204,1018,921,1132,915,922,900,727,1081,1045,884,1082,892,893,894,1137,919,610,303,22,139,126,895,1147,1139]),
  (scl [-51,-228,-243],[162,817,779,1149,1140,211,331,727,1150,8,269,286,388,921,204,915,1132,1018,785,53,7,166,780,968,207,788,910,914,459,1151,13,136,143,11,12,458]),
  (scl [-20,-228,-243],[972,817,1152,201,286,386,387,916,917,921,14,795,156,17,375,16,51,137,144,1138]),
  (scl [77,74,-80,-16,-50,236,231,229,-227,-228,242],[972,817,699,698,375,166,924,952,464,463,809,213,212,796,16,277,839,841,13,12,80,259,820,911,968,1041,616,538,1038,1094,1131,326,786,1079,1122,10,20,1095,1075,897,941,22]),
  (scl [-77,-16,-50,231,229],[166,464,463,838,997,681,12,973,1040,1097,763,259,820,968,1041,538,1038,1094,1139,1092,1093,1055,603,703,2]),
  (scl [-128,46,-80,-16,-50,229,-227,-228,242],[817,699,698,924,952,213,212,971,1038,1094,1131,793,1039,177,255,326,291,179,786,1079,1122,911,1107,10,1011,1092,1095,1075,13,1124,22,80,941,20]),
  (scl [-22,-45,238,-74,-16,-50],[804,783,1076,980,792,433,534,772,1126,686,1089,1090,875,988,989,18]),
  (scl [29,28,22,30,26,25,27,31,-16,229],[786,303,10]),
  (scl [-29,240,103,102,-50],[807,808,20]),
  (scl [-228,-243],[162,817,1140,1149,1152,1153,8,34,62,74,84,90,93,14,212,213,809,232,235,463,464,924,7,17,166,698,699,1155,796,1154,1156,968,1135,1104,152,78,80,12,804,315,767,188,240,925,1157,1159,1158,877,373,684,1129,1088,774,1127,1128,1062,19]),
  (scl [-28,-16,-243],[162,817,1160,9,164,8,928,870,199,787,954,1042,296,14,966,123,1033,20,539]),
  (scl [-25,-105,232,-16,-21],[973,609,617,481,13]),
  (scl [-26,232,-16,-21],[431,920,1097,218,1061,13,789]),
  (scl [-27,37,230,33],[779,186,187,238,239,244,11]),
  (scl [-140,-92,-16],[951,962]),
  (scl [-30,-92,-16],[983,991,937]),
  (scl [-105,37,232,230,229,33,28,-16,-21],[779,1164,1163,786,539,534,1162,1165,1018,788,984,303,1166,10,190,191,192,610,1040,932,11,13,702]),
  (scl [-31,38,37,232,230,33,-16,-21],[779,190,191,192,316,610,1040,11,218,13,702]),
  (scl [-25,232,-16,-21],[188,973,609,617,806,13,218])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [47,46,48,232,-16,-21],[302,13,622]),
  (scl [-47,34,38,37,230,33,-21],[779,272,273,702,11]),
  (scl [34,38,37,232,230,33,-16,-21],[779,806,218,1171,1170,800,704,733,11]),
  (scl [51,-16,-243],[162,972,817,1161,786,1160,9,934,300,236,164,8,928,870,199,582,14,1094,782,102,111,117,123,785,1163,1164,1167,20,221,502,987,1029,990,788,303,484,1168,1169,10,978,979,982,1172,783,784,913,956,976,980,1037,1074,977,527,981,1076,226,16,965,119,18]),
  (scl [-22,-74,-46,-37,-128,-16],[793,1094,1092,1093,1055,603,939,1]),
  (scl [-138,-46,-51,-16,-21],[974,796,992,1094,995,996,998,939,1]),
  (scl [-86,241,109,114,106,107,113,-51,-16,-21],[1012,1061,789,992,1094,1044,1014,964,1008,1010,948,21]),
  (scl [-46,-51,28,-16,-21],[162,817,870,928,992,606,1094,1131,947,20,793,911,859,857,1016,1017,1042,179,1039,615,950,1081,1045,786,934,300,164,8,796,974,1015,557,558,1000,1001,1003,1004,565,567,1007,578,1002,1006,1174,10,103,104,105,1175,999,832,1176,965,548,19,682,1005,566,18]),
  (scl [-16,-243],[162,817,972,1160,9,934,236,164,8,928,870,1161,1173,211,1045,1081,1012,992,1042,950,615,1061,606,1094,1131,793,1039,789,947,911,20,1177,997,1069,1170,118,97,16,1158,1092,1093,1055,993,994,3]),
  (scl [-128,-243],[162,972,817,1178,1160,9,934,236,164,8,928,870,163,971,606,1094,1131,1048,582,947,1012,20,1061,46,789,7,202,846,930,380,13,16,118]),
  (scl [-102,31,24,30,26,27,25,-243],[817,162,1160,9,163,1178,164,8,199,1179,992,14,45,7,317,102,954,1029,1139]),
  (scl [-49,231,-243],[817,162,1160,9,1179,785,163,1178,164,8,199,992,14,45,7,282,806,804,198,197,123,102,928,870,268,1082,627,628,12,317,259,820,616,1180,20,722,719,1139]),
  (scl [47,-243],[162,972,817,1160,9,1179,785,163,1178,164,8,199,992,14,45,7,282,806,804,202,1069,930,846,198,197,117,934,236,795,16,113,1181,13,267,726,12]),
  (scl [-243],[162,817,779,1160,9,163,164,199,870,928,8,1178,1179,785,992,14,45,102,111,123,7,834,282,1182,789,272,273,1050,702,1061,11,1082,627,628,171,172,256,317,1180,20,1066,1049,1139]),
  (scl [-105,-33,229,-17,-47,-49,-21],[256,172,171,1082,317,834,628,627,1066,1049,1139]),
  (scl [-17,-47,44,-49,-21],[162,817,779,1012,582,1094,785,199,14,265,986,628,627,957,276,275,1082,437,268,164,8,928,870,197,198,1073,317,12,114,95,106,11,171,172,256,1184,20,954,1029,1139]),
  (scl [-231,17,-49,-21],[162,817,1012,582,1094,199,14,957,164,8,928,870,163,114,37,106,7,1137,502,1018,20,1165,539]),
  (scl [-16,230,-105,-49,-21],[1012,582,1094,957,1137,539,1018,1165]),
  (scl [230,-105,231,44,-49,-21],[779,1012,582,1094,785,265,986,957,276,275,437,268,1187,438,12,252,274,11]),
  (scl [-105,17,44,-49,-21],[162,817,1186,199,1012,14,582,628,627,1082,164,8,163,1188,36,94,7,610,782,539,966,534,1165,1166,1033,1018,1158,984]),
  (scl [-230,105,17,95,96,-49,-21],[162,817,199,1012,14,628,627,1082,826,164,8,934,928,870,163,108,109,110,36,94,20,7,221,954,987,1029,769,300,622,610,577,990,1034,601,1158,298,299,484,978,979,982,967,1030,1031,1032,965,19,18,597]),
  (scl [28,29,241,238,229,115,-140,88,82,30,-16,-47,-49,-21],[1165,934,622,299,298,866,577,610,300,826,1013,628,627,1082,1014,1034,1158,413,1023,1024,365,1019,1020,1021,1022,1002,21,1009,965,18]),
  (scl [-16,230,105,-47,-49,-21],[162,817,1012,582,1094,199,14,957,164,8,928,870,622,1011,1137,502,975,546,547,1018,1043,20,1165,101,121,122,985,1191,877,1026,1027,953,936,1096,4]),
  (scl [-47,44,-49,-21],[779,1012,582,1094,785,265,986,957,276,275,437,268,866,868,1185,1186,1189,1190,1192,438,12,252,274,11]),
  (scl [16,231,226,44,42,-49,18],[268,265,438,12,7,198]),
  (scl [44,-49,-21],[162,972,817,199,1012,14,544,275,279,277,934,236,164,8,163,1193,795,16,42,113,1194,301,622]),
  (scl [-102,-236,-49,-21],[817,162,1082,163,1012,582,1094,1195,968,164,8,199,14,42,7,317,98,616,820,259,628,627,954,1029,1139]),
  (scl [-236,-49,-21],[162,817,1195,616,1012,582,1094,968,820,259,199,14,628,627,1082,164,8,928,870,163,120,42,98,7,317,1196,20,722,719,1139])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-22,-105,-49,-21],[162,972,817,779,277,544,279,934,236,1197,16,795,1012,582,1094,1195,968,938,859,857,249,248,241,785,275,927,199,14,265,986,957,276,437,164,8,837,163,281,719,365,849,850,7,41,43,36,11,1107,1067,1065,1077,1064,15,851,860,865,364,18]),
  (scl [-29,-49,-21],[162,972,817,779,1183,277,544,279,934,236,1197,16,795,1012,582,1094,1195,968,938,249,248,241,785,275,927,199,14,265,986,957,276,1082,437,164,8,1046,837,163,317,7,41,36,11,1107,1067,933,1068,863,15,1057,1059,1058,1060,23]),
  (scl [-28,-105,-49,-21],[162,972,817,277,544,279,934,236,1197,16,1012,582,1094,1195,968,938,248,241,785,275,927,199,14,164,8,837,163,877,722,732,1033,7,966,41,1107,1067,647,1066,15]),
  (scl [93,83,85,84,89,90,92,87,91,238,-44,-21],[859,857,964,18]),
  (scl [-105,-49,-21],[162,972,817,779,1199,277,544,279,934,236,1197,16,795,868,866,1195,616,1012,582,1094,968,820,259,249,785,199,14,265,986,628,627,957,276,1082,437,826,164,8,163,1198,1200,1139,94,99,100,35,11,7,827,834,869,305,829,1054,863,858,860,852,639,1201,886,946,965,861,862,19]),
  (scl [-93,-229,-49,-21],[972,779,817,162,163,1012,582,1094,1195,968,164,8,199,14,35,7,834,870,928,1202,101,20,769,249,276,265,986,785,437,957,94,11,100,277,544,279,934,236,1197,16,795,868,866,826,886,946,965,861,862,19]),
  (scl [-229,-49,-21],[162,972,817,779,1202,277,544,279,934,236,1197,16,795,868,866,1012,582,1094,1195,968,249,785,199,14,265,986,957,276,437,826,164,8,928,870,163,94,99,100,101,35,11,20,7,769,827,834,869,863,858,860,864,853,639,1203,1201,855,856,1053,854,19]),
  (scl [-99,-160,229,29,31,24,30,26,27,-49],[1082,417,418,1139]),
  (scl [-159,124,-33,-17,-47,-21],[1183,623,1046,635,1051,1052,23]),
  (scl [-33,-17,-49,-21],[162,972,817,1195,277,544,279,934,236,1197,16,795,869,639,908,834,860,858,863,827,1204,1202,1199,616,820,259,199,1012,14,628,627,1082,164,8,928,870,724,1206,1036,1139,1029,281,720,1064,20,121,721,1201]),
  (scl [-102,-49,-21],[1204,1199,1195,616,820,259,628,627,1082,954,1029,1139]),
  (scl [-49,-21],[162,817,779,164,8,928,870,199,163,265,437,1012,276,957,986,582,14,1094,785,1195,249,968,1202,1208,20,44,110,7,11,1207]),
  (scl [-17,-44,-240,-21],[162,972,817,1209,1061,934,236,164,8,199,202,846,930,200,1069,16,14,120]),
  (scl [-233,-44,-240,-21],[162,817,1210,1209,1061,789,164,8,163,44,116,7,968,194,1038,1094,13,582,1177]),
  (scl [-44,-240,-21],[162,817,972,1209,1061,789,934,236,164,8,199,259,911,616,618,619,1211,14,211,992,1042,950,1038,1094,1056,1177,997,1069,1170,118,97,16,1158,1092,1093,1055,993,994,3]),
  (scl [46,-51,-240,-21],[162,817,972,1212,992,793,211,1209,1061,789,934,236,164,8,163,997,1069,13,40,118,7,16,930]),
  (scl [-51,-240,-21],[162,817,1183,1212,164,8,1046,163,331,992,1042,1094,793,1070,1213,202,327,328,466,7,38,12,959,1047,960,961,23]),
  (scl [-46,231,226,44,18],[202,327,328,465,466,7,12,166]),
  (scl [-240,-21],[162,817,972,1209,1061,789,934,236,164,8,199,163,1212,1214,14,44,114,116,120,1215,997,1069,13,16,729]),
  (scl [-16,229,238,-48,232,-102,-21],[871,221,990,1029,987,954,934,300,218,1163,1169,484,577,314,806,316,1158,783,956,976,977,527,981,978,979,982,1076,18,965]),
  (scl [232,231,44,226,46,-102,-21],[162,972,817,1069,997,199,606,992,14,1209,1061,789,934,236,164,8,163,13,267,729,16,119,98,1217,7,197,198,416,725,12]),
  (scl [231,44,226,46,-102,-21],[162,817,972,1069,997,199,606,992,14,1209,1061,934,236,164,8,163,1218,115,16,839,840,841,930,1125,7,969,166,12]),
  (scl [-231,46,-233,-21],[162,817,972,1069,997,1209,1061,789,934,236,164,8,112,113,13,16,729]),
  (scl [226,46,-102,-21],[162,817,199,606,992,14,1220,954,786,1029,987,1209,1061,789,164,8,163,1219,259,820,911,616,618,619,968,10,7,96,726,13]),
  (scl [46,-102,-21],[162,817,972,199,606,992,14,1209,1061,789,934,236,164,8,997,1069,1221,42,39,16,13,729]),
  (scl [-44,229,-102,-21],[1029,987,954,259,820,911,616,618,619,1139]),
  (scl [-226,-102,-21],[162,817,779,1222,733,704,652,466,465,328,327,199,606,992,14,785,164,8,35,36,37,1223,12,252,274,1063,11]),
  (scl [-102,-21],[162,779,817,164,8,199,163,828,502,606,785,992,14,1222,202,327,328,465,466,652,704,733,1224,7,166,968,782,800,788,12,11,106])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-231,44,226,-233,-21],[162,817,870,928,1216,1225,20,164,8,163,112,95,106,1220,202,7,539,793,611,782,785,966,1167,1033]),
  (scl [-73,-16,231,44,-21],[1209,1061,789,302,166,839,840,1035,12]),
  (scl [-16,230,33,37,74,77,231,44,-233,-21],[162,972,817,966,870,928,1216,1225,20,1209,1061,934,236,164,8,539,1033,1227,16,98,115,1167]),
  (scl [-17,37,46,231,44,-233,-21],[162,972,817,1069,997,1209,1061,789,934,236,164,8,197,198,930,282,16,804,806,115,12,13,267]),
  (scl [37,44,226,-233,-21],[162,972,817,163,1226,1215,1069,997,1209,1061,934,236,164,8,812,1229,7,1227,16,107,782,1228]),
  (scl [-128,-21],[870,928,1216,1225,20,1094,1131,582,947]),
  (scl [226,-233,-21],[162,972,817,1231,785,1209,1061,789,934,236,164,8,163,1230,968,7,202,846,930,726,1069,16,13,115]),
  (scl [77,-233,-21],[817,162,972,164,8,1232,39,42,1209,1061,789,934,236,796,1069,13,16,729]),
  (scl [-44,-233,-21],[817,162,779,1233,997,835,164,8,1232,36,41,1231,831,785,934,837,241,248,249,254,819,821,876,250,968,11,938,1107,1108,1109,15]),
  (scl [-233,-21],[162,817,779,1231,785,164,8,1232,36,37,1233,997,465,1234,838,436,1074,681,466,733,12,252,274,1063,11]),
  (scl [-21],[199,1231,992,1235,14]),
  (scl [228],[1236,9]),
  (scl [-81],[1236,1071]),
  (scl [-120],[1238,952]),
  (scl [-22,-50,-16,241,-38,-46],[788,1018,805,1098,796,1007,1078,710,708,1099,714,712,1100,21]),
  (scl [-38,27,44,-46,233],[162,1237,817,1238,388,8,466,465,382,328,327,202,796,189,242,252,12,70,71,72,73,26,55,1132,7,14,792,973,1097,565,788,235,433,546,547,1018,17,1165,698,699,985,1240,1158,297,970,716,1102,1101,717,20,694,18,760]),
  (scl [-36,233],[727,731,14]),
  (scl [230,33,37,-46,233],[779,733,704,652,1242,1164,11,249,1241]),
  (scl [-230,128,-46],[162,1237,817,388,8,382,202,63,25,1215,7,968]),
  (scl [37,-46,233],[162,1237,817,1238,466,927,388,8,382,836,202,812,971,1244,1243,780,781,626,1108,1109,938,7,625,29,31,1132,14,1111,1110,15]),
  (scl [-229,79,-128,-227],[1237,817,1238,1239,1131,1094,59,60,61,17,698,699,1122,20,897,940,941,942,22]),
  (scl [-33,-50,-37,-46],[162,388,8,785,235,1246,1094,326,261,255,787,177,172,258,672,958,938,793,1139,1092,1093,1055,603,703,2]),
  (scl [-46,233],[162,1236,1237,817,1238,1239,202,327,328,382,388,465,466,8,1245,785,177,787,255,261,326,1094,1131,661,14,235,1246,1247,291,1056,7,32,33,26,31,12,17,278,651,1117,698,699,1122,1139,20,1075,1095,897,941,22]),
  (scl [-242,231,44,-50,16,46],[162,1237,817,201,8,464,232,213,212,81,33,13,1194]),
  (scl [-240,76,-50,16],[162,1237,817,201,8,232,32,88,7,1133]),
  (scl [226,231,-37,-50,16,46],[162,1237,817,785,1094,810,1056,201,8,464,232,213,212,7,1194,1133,13,76]),
  (scl [231,-22,-37,-50,16,46],[162,1237,817,1238,1239,785,1094,1092,1124,1075,810,1250,1131,1056,201,8,235,1249,1251,31,17,698,699,1122,1095,20,22,941]),
  (scl [-231,76,-50,16],[162,1237,817,201,8,232,69,26,1133,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-37,229,-50,16,46],[162,1237,817,201,8,464,463,213,212,785,177,787,255,261,326,1056,1094,810,1253,1251,1252,27,13,265,438,12,1082,278,1139,1117]),
  (scl [-40,34,39,230,37,35,36],[779,252,274,11]),
  (scl [-226,37,-50,16,233],[162,1237,817,1238,972,779,464,927,201,8,730,463,235,809,213,212,938,1248,997,1242,27,30,29,25,26,31,13,17,265,277,437,438,375,986,16,472,1255,12,241,248,249,843,842,11,1107,1106,15]),
  (scl [-28,115,-49,-33,241,-17,-50],[752,781,877,1112,1115,1083,1114,1113,1116,295,294,21]),
  (scl [-44,229,-50,16,233],[162,1237,817,1238,779,232,1248,1254,1256,7,827,694,381,282,834,201,8,730,235,213,212,1242,249,254,259,820,857,859,911,616,814,317,1250,1133,85,86,87,89,65,76,17,11,13,698,699,257,826,1103,1257,1139,281,1077,280,413,666,667,754,339,361,865,362,1118,902,19,18,829,398,20]),
  (scl [-231,-50,16],[162,1237,817,1238,201,8,235,70,1253,17,375]),
  (scl [-226,-50,16,233],[162,1237,817,201,8,1248,24,1256,1254]),
  (scl [-50,16,233],[162,1237,817,1248,201,232,463,464,8,1259,1260,7,1251,197,198,282,804,12,814,1258,1133,58]),
  (scl [-22,240,-51],[292,1147]),
  (scl [-17,-227,-51,46],[817,1237,1238,972,1239,1132,91,1262,85,77,59,92,1081,1045,884,211,997,930,392,230,825,310,931,226,13,16,1082,631,317,171,172,256,1139,383,1072,1084,22]),
  (scl [-227,-51,16,46],[1238,1237,817,972,1132,997,31,85,1263,7,231,818,264,766,16,795]),
  (scl [17,16,233],[1238,1236,162,1237,817,1248,1261,14,1264,8,286,269,661,1094,785,1132,331,211,1242,7,48,47,50,13,265,437,438,824,986,908,441,439,12,442,1255]),
  (scl [-28,-49,-17,-20,-51],[392,283,824,887,888,889,890,1036,5]),
  (scl [-49,-17,-20,-51,77],[1238,1237,817,1239,972,392,440,911,317,616,859,857,322,931,929,827,306,891,879,286,795,922,917,387,874,1132,1081,1045,884,830,826,824,880,881,893,894,878,283,325,639,923,1141,1266,1139,133,132,129,130,131,22,20,16,882,885,396,305,18,886,19,631,946]),
  (scl [16,233],[1238,162,817,1237,1248,997,1261,14,211,1132,1264,8,286,1265,1267,13,151,149,1148]),
  (scl [-20,49,-51,233],[1238,1236,1237,817,779,1268,661,1094,968,785,782,207,1132,331,211,166,1248,1242,286,204,910,914,459,13,1018,143,136,788,12,11,458]),
  (scl [34,49,-51,233],[1236,162,817,1237,1238,779,1248,211,1132,1269,8,77,13,273,70,66,1268,661,1094,968,785,782,207,331,166,1242,804,12,243,1080,11]),
  (scl [49,-51,233],[1238,162,1237,817,1239,1132,1081,1045,884,211,1268,1248,1269,8,92,59,77,91,13,1262,1270,188,192,1086,705,1018,1165,985,1158,383,1072,1085,22]),
  (scl [-227,-51,233],[1238,1236,1237,817,1239,1268,1271,610,1082,661,1094,1132,1081,1045,884,1242,92,59,66,91,1137,1262,975,1018,1165,985,1158,877,383,1072,1087,22]),
  (scl [-51,233],[1236,1238,162,1237,817,779,1268,1242,661,1132,1094,782,785,1271,437,801,293,1272,8,1151,289,140,11]),
  (scl [-237,-49,233],[162,1237,817,972,1268,622,1273,14,1011,1107,291,971,1104,277,201,8,809,1248,997,1242,66,85,1137,16,1018,798]),
  (scl [-28,-49,233],[1238,972,817,1237,162,779,1268,293,1011,1107,291,1242,1273,14,730,437,201,8,622,971,1104,1248,997,277,809,235,1274,17,375,16,65,11,1137,1018,739,1043,89,877,1112,1115,735,737,1025,736,738,295,21]),
  (scl [-85,99,95,96,100,101,-139,239,94,-16],[1018,691,692,19]),
  (scl [-87,99,95,96,100,101,239,94,-16],[497,963,19]),
  (scl [-49,233],[162,1238,972,1237,817,1273,14,201,8,235,809,1268,792,433,1248,997,1242,277,826,1082,762,622,1011,610,920,1107,291,971,1104,1274,17,375,698,699,16,88,86,87,58,65,1159,1137,303,975,546,547,1018,1165,1275,1139,1034,601,413,666,667,1028,1119,1120,1121,694,1276,1277,18,690,693,19]),
  (scl [233],[162,817,1238,1237,1248,997,1268,166,1273,14,201,212,213,235,463,464,8,1278,13,77,56,64,67,79,81,78,80,76,17,1154,698,699,1156,1159,785,968,780,1104,1164,12,804,315,1157,188,240,925,1158,877,373,955,1129,1127,1128,1088,774,1062,19]),
  (scl [-50,-16,49],[162,1279,1237,817,201,212,213,8,57,68,75,1155,13,796]),
  (scl [-48,237],[1238,844,845,17])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-47,237,-16],[1238,216,803,17,233]),
  (scl [-227,-16,49],[1279,1237,817,1238,1183,1280,28,83,57,68,75,1281,1282,13,382,973,1040,1097,763,1215,259,820,968,1041,538,1038,1094,1139,706,1055,17,943,944,945,683,1091,759,23]),
  (scl [-48,-20,-16],[1279,1237,817,874,871,872,896,218,1281,935,314,431,440,153,128,303,911,616,968,460,1038,1094,1139,455,453,454,456,19]),
  (scl [-16,49],[1238,1237,817,1279,162,1283,8,286,386,388,1284,13,142,49,148,135,1138,17]),
  (scl [-232,-20],[1279,817,1237,1238,386,142,49,148,135,1138,17]),
  (scl [-22,-128,239,95,96,-20],[1094,460,874,455,453,454,456,19]),
  (scl [-20,49],[1279,1237,817,1239,1285,269,286,874,388,922,1286,13,267,871,872,896,1281,935,155,52,153,154,128,145,7,197,198,389,416,318,12,804,315,432,240,282,785,787,1094,379,1287,1139,898,20,897,940,941,942,22]),
  (scl [-47,49],[162,817,1237,1279,1238,1288,8,83,28,1285,216,264,17,7,474,1105]),
  (scl [49],[162,1279,1237,817,1285,1288,8,28,83,75,1281,1289,13,202,382,7]),
  (scl [-45],[1290,265]),
  (scl [-43],[1290,268]),
  (scl [-73],[1290,277]),
  (scl [-77],[1290,279]),
  (scl [-94],[1290,826]),
  (scl [-39],[1290,437]),
  (scl [-25],[1290,1082]),
  (scl [-48],[1290,765]),
  (scl [-34],[1291,986]),
  (scl [226,-80,16,75],[972,1294,1293,1279,817,162,1237,375,822,7,376,16,82,137,144,8,1138]),
  (scl [-80,16,75],[1279,1237,817,162,972,1294,1293,375,1300,28,51,8,16,387]),
  (scl [-79,75],[162,972,1294,1293,1279,1237,817,384,386,771,8,16,82]),
  (scl [42,-20,231,226,16],[1290,269,1194,439]),
  (scl [-28,119,-141,-42,-17,242],[1239,877,873,909,883,899,22]),
  (scl [16,75],[1238,1279,1237,817,162,1299,1296,779,1297,1290,1295,1302,1301,17,155,52,83,153,128,138,145,8,269,874,912,7,823,1073,1303,270,271,314,431,929,322,440,283,11,820,616,867,288,1205,1304,1139,901,287,280,413,19]),
  (scl [-20,47],[1290,1299,1296,779,1279,1237,817,1298,1292,1238,795,1305,1011,1107,291,971,622,802,926,801,799,1302,1286,918,11,134,137,138,1135,17]),
  (scl [47],[1290,162,1279,1237,817,1238,1298,1292,795,1302,1305,622,1011,802,1107,926,291,971,1306,8,83,68,75,82,17,1135]),
  (scl [-79],[1307,216]),
  (scl [-18],[1307,264])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-20],[1307,286]),
  (scl [227],[1310,162,8]),
  (scl [-226],[1311,817,1279,1237,28]),
  (scl [-237],[1311,817,1237,1279,83]),
  (scl [-16],[1313,1307,1282]),
  (scl [80],[1313,1308,1238,17]),
  (scl [17],[1314,1309,1312,7]),
  (scl [-66],[1316,1307,1105]),
  ([],[1317,1316,1315,474])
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
theorem okconflictTableC38 : conflictTableC38.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L1010
namespace FLTrial.K9L1010
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,3,5,6,7,9,10] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,5,6,7,9,11] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,5,6,7,10,11] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,4,6,7,8,10,11] [⟨140,-1⟩,⟨139,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,2,3,5,6,8,9,10,11] [⟨141,-1⟩,⟨160,-1⟩,⟨159,-2⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [1,3,4,5,6],
  .capacity [1,3,4,5,7],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,10],
  .capacity [1,3,4,5,12],
  .capacity [1,3,4,5,13],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,17]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [1,3,4,5,19],
  .capacity [1,3,4,5,20],
  .capacity [1,3,4,6,10],
  .capacity [1,3,4,7,10],
  .capacity [1,3,4,8,10],
  .capacity [1,3,4,8,17],
  .capacity [1,3,4,9,10],
  .capacity [1,3,4,9,17],
  .capacity [1,3,4,10,12],
  .capacity [1,3,4,10,13],
  .capacity [1,3,4,10,15],
  .capacity [1,3,4,10,17],
  .capacity [1,3,4,10,20],
  .capacity [1,3,4,17,20],
  .capacity [1,3,5,7,14],
  .capacity [1,3,5,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,10,13],
  .capacity [1,3,5,10,14],
  .capacity [1,3,5,14,20],
  .capacity [1,3,5,19,20],
  .capacity [1,4,5,6,8],
  .capacity [1,4,5,6,9],
  .capacity [1,4,5,6,10],
  .capacity [1,4,5,6,13],
  .capacity [1,4,5,6,14],
  .capacity [1,4,5,6,17],
  .capacity [1,4,5,6,19],
  .capacity [1,4,5,6,20],
  .capacity [1,4,5,7,8],
  .capacity [1,4,5,7,9]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [1,4,5,7,13],
  .capacity [1,4,5,7,14],
  .capacity [1,4,5,8,9],
  .capacity [1,4,5,8,10],
  .capacity [1,4,5,8,13],
  .capacity [1,4,5,8,14],
  .capacity [1,4,5,8,15],
  .capacity [1,4,5,8,17],
  .capacity [1,4,5,8,18],
  .capacity [1,4,5,8,20],
  .capacity [1,4,5,9,10],
  .capacity [1,4,5,9,13],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,9,15],
  .capacity [1,4,5,9,16],
  .capacity [1,4,5,9,17]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [1,4,5,9,19],
  .capacity [1,4,5,10,13],
  .capacity [1,4,5,10,14],
  .capacity [1,4,5,10,20],
  .capacity [1,4,5,13,14],
  .capacity [1,4,5,13,15],
  .capacity [1,4,5,13,16],
  .capacity [1,4,5,13,17],
  .capacity [1,4,5,13,18],
  .capacity [1,4,5,13,20],
  .capacity [1,4,5,14,17],
  .capacity [1,4,5,14,19],
  .capacity [1,4,5,14,20],
  .capacity [1,4,6,7,10],
  .capacity [1,4,6,8,10],
  .capacity [1,4,6,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,4,6,9,17],
  .capacity [1,4,6,10,13],
  .capacity [1,4,6,10,15],
  .capacity [1,4,6,10,16],
  .capacity [1,4,6,10,17],
  .capacity [1,4,6,10,20],
  .capacity [1,4,6,15,17],
  .capacity [1,4,6,16,17],
  .capacity [1,4,6,17,18],
  .capacity [1,4,7,8,10],
  .capacity [1,4,7,10,13],
  .capacity [1,4,7,10,15],
  .capacity [1,4,7,10,16],
  .capacity [1,4,7,10,17],
  .capacity [1,4,7,10,20],
  .capacity [1,4,8,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,4,8,10,13],
  .capacity [1,4,8,10,17],
  .capacity [1,4,9,10,13],
  .capacity [1,4,9,10,17],
  .capacity [1,4,9,10,20],
  .capacity [1,4,9,13,17],
  .capacity [1,4,10,13,15],
  .capacity [1,4,10,13,17],
  .capacity [1,4,10,15,17],
  .capacity [1,4,10,17,18],
  .capacity [1,4,10,17,20],
  .capacity [1,4,10,19,20],
  .capacity [1,4,17,19,20],
  .capacity [1,5,6,7,14],
  .capacity [1,5,6,9,14],
  .capacity [1,5,6,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,5,6,13,14],
  .capacity [1,5,6,14,15],
  .capacity [1,5,6,14,16],
  .capacity [1,5,6,14,17],
  .capacity [1,5,6,14,19],
  .capacity [1,5,7,8,10],
  .capacity [1,5,7,9,10],
  .capacity [1,5,7,9,14],
  .capacity [1,5,7,10,13],
  .capacity [1,5,7,10,14],
  .capacity [1,5,7,14,17],
  .capacity [1,5,7,14,19],
  .capacity [1,5,7,19,20],
  .capacity [1,5,8,9,10],
  .capacity [1,5,8,9,14],
  .capacity [1,5,8,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,5,8,10,14],
  .capacity [1,5,8,19,20],
  .capacity [1,5,9,10,13],
  .capacity [1,5,9,10,14],
  .capacity [1,5,9,14,16],
  .capacity [1,5,9,14,17],
  .capacity [1,5,9,14,19],
  .capacity [1,5,9,16,20],
  .capacity [1,5,10,14,16],
  .capacity [1,5,10,14,17],
  .capacity [1,5,10,14,19],
  .capacity [1,5,10,14,20],
  .capacity [1,5,14,16,17],
  .capacity [1,5,14,17,19]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [1,-7,12,-19]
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

end FLTrial.K9L1010

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L1010_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1010_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1010_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1010_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L1010 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3⟩ := hb
  apply FLTrial.K9L1010.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,true), (7,false), (12,true), (19,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact (br_K9L1010_1 a h0).2 c0
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9L1010_7 a h0).1 h))
  · exact (br_K9L1010_12 a h0).2 c2
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9L1010_19 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1_H4_R1.H3 := FLTrial.Step.S9_K9L1010
