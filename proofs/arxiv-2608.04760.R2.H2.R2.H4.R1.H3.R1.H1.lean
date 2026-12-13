import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1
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
namespace FLTrial.K9L1111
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
  scl [-127,-128,-129,-130,-131,-132,-133],
  scl [-127,-128,-129,-130,-131,-132,-134],
  scl [-127,-128,-129,-130,-136,-135,-134],
  scl [-140,-139,-138,-137,-136,-135,-134],
  scl [-127,-128,-129,-130,-131,-132,-148],
  scl [-127,-128,-129,-130,-136,-135,-148],
  scl [-127,-128,-129,-130,-150,-149,-148],
  scl [-140,-139,-138,-137,-136,-135,-148],
  scl [-140,-139,-138,-137,-150,-149,-148],
  scl [-154,-153,-152,-151,-150,-149,-148],
  scl [-127,-128,-129,-130,-131,-132,-168],
  scl [-127,-128,-129,-130,-136,-135,-168],
  scl [-127,-128,-129,-130,-150,-149,-168],
  scl [-127,-128,-129,-130,-170,-169,-168],
  scl [-140,-139,-138,-137,-136,-135,-168],
  scl [-140,-139,-138,-137,-150,-149,-168],
  scl [-140,-139,-138,-137,-170,-169,-168],
  scl [-154,-153,-152,-151,-150,-149,-168],
  scl [-154,-153,-152,-151,-170,-169,-168],
  scl [-174,-171,-172,-173,-170,-169,-168]
]
noncomputable def baseTableC1 : List Clause := [
  scl [-127,-128,-129,-130,-131,-132,-194],
  scl [-127,-128,-129,-130,-136,-135,-194],
  scl [-127,-128,-129,-130,-150,-149,-194],
  scl [-140,-139,-138,-137,-136,-135,-194],
  scl [-140,-139,-138,-137,-150,-149,-194],
  scl [-154,-153,-152,-151,-150,-149,-194],
  scl [-154,-153,-152,-151,-170,-169,-194],
  scl [-174,-171,-172,-173,-170,-169,-194],
  scl [-196,-197,-198,-199,-200,-195,-194],
  scl [226,16,17,18],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [240,102,103,104,105]
]
noncomputable def baseTableC2 : List Clause := [
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-226,-228,-229,-230,-232],
  scl [-226,-228,-229,-230,-237],
  scl [-226,-228,-229,-231,-237],
  scl [-226,-228,-229,-232,-233],
  scl [-226,-228,-229,-232,-237],
  scl [-226,-228,-229,-232,-238],
  scl [-226,-228,-229,-232,-240],
  scl [-226,-228,-229,-233,-237],
  scl [-226,-228,-229,-237,-240],
  scl [-226,-228,-229,-237,-242],
  scl [-226,-228,-230,-231,-232],
  scl [-226,-228,-230,-231,-237],
  scl [-226,-228,-230,-232,-233],
  scl [-226,-228,-230,-232,-237],
  scl [-226,-228,-230,-232,-240],
  scl [-226,-228,-230,-233,-237],
  scl [-226,-228,-230,-233,-242],
  scl [-226,-228,-230,-235,-237]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-226,-228,-230,-237,-242],
  scl [-226,-228,-230,-237,-243],
  scl [-226,-228,-231,-232,-233],
  scl [-226,-228,-231,-232,-235],
  scl [-226,-228,-231,-232,-237],
  scl [-226,-228,-231,-232,-243],
  scl [-226,-228,-231,-233,-235],
  scl [-226,-228,-231,-233,-237],
  scl [-226,-228,-231,-233,-242],
  scl [-226,-228,-231,-233,-243],
  scl [-226,-228,-231,-235,-237],
  scl [-226,-228,-231,-235,-238],
  scl [-226,-228,-231,-235,-243],
  scl [-226,-228,-231,-237,-243],
  scl [-226,-228,-232,-233,-235],
  scl [-226,-228,-232,-233,-237],
  scl [-226,-228,-232,-233,-242],
  scl [-226,-228,-232,-233,-243],
  scl [-226,-228,-232,-235,-237],
  scl [-226,-228,-232,-235,-238]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-226,-228,-232,-235,-240],
  scl [-226,-228,-232,-237,-240],
  scl [-226,-228,-232,-237,-242],
  scl [-226,-228,-233,-235,-237],
  scl [-226,-228,-233,-237,-240],
  scl [-226,-228,-233,-237,-242],
  scl [-226,-228,-233,-240,-243],
  scl [-226,-228,-235,-237,-240],
  scl [-226,-229,-230,-232,-233],
  scl [-226,-229,-231,-232,-233],
  scl [-226,-229,-232,-233,-242],
  scl [-226,-229,-232,-233,-243],
  scl [-226,-230,-231,-232,-233],
  scl [-226,-230,-231,-233,-242],
  scl [-226,-230,-231,-233,-243],
  scl [-226,-230,-232,-233,-235],
  scl [-226,-230,-232,-233,-242],
  scl [-226,-230,-232,-233,-243],
  scl [-226,-231,-232,-233,-235],
  scl [-226,-231,-232,-233,-242]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-226,-231,-235,-238,-243],
  scl [-226,-231,-235,-242,-243],
  scl [-226,-231,-237,-242,-243],
  scl [-226,-232,-233,-235,-238],
  scl [-226,-232,-233,-235,-243],
  scl [-226,-232,-233,-238,-243],
  scl [-226,-232,-237,-242,-243],
  scl [-228,-229,-230,-233,-237],
  scl [-228,-229,-232,-233,-237],
  scl [-228,-230,-231,-232,-233],
  scl [-228,-230,-231,-232,-237],
  scl [-228,-230,-231,-232,-240],
  scl [-228,-230,-231,-233,-237],
  scl [-228,-230,-231,-237,-240],
  scl [-228,-230,-232,-233,-237],
  scl [-228,-230,-233,-237,-240],
  scl [-228,-231,-232,-233,-237],
  scl [-228,-231,-232,-233,-240],
  scl [-228,-231,-232,-233,-242],
  scl [-228,-231,-232,-237,-240]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-228,-231,-232,-237,-242],
  scl [-228,-231,-232,-240,-242],
  scl [-228,-231,-233,-237,-243],
  scl [-228,-232,-233,-237,-240],
  scl [-228,-232,-233,-237,-242],
  scl [-228,-232,-233,-237,-243],
  scl [-228,-233,-237,-240,-242],
  scl [-228,-233,-237,-242,-243],
  scl [-229,-230,-231,-232,-233],
  scl [1],
  scl [7],
  scl [12],
  scl [19]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [19,17], ⟨0, 0, [(17,-1),(19,1)]⟩),
  (scl [22,7], ⟨0, 0, [(7,-1),(22,1)]⟩),
  (scl [43,26,12,7], ⟨0, 0, [(7,1),(26,-1),(43,-1)]⟩),
  (scl [43,31,21,12,7], ⟨0, 0, [(12,1),(21,-1),(31,1),(43,-1)]⟩),
  (scl [1,28,21,19,16,12,7,-133], ⟨133, 1, [(1,1),(7,2),(12,1),(16,1),(19,1),(21,1),(28,1)]⟩),
  (scl [-54,1,28,19,16,12,7], ⟨54, 1, [(1,-1),(7,-1),(12,1),(16,1),(19,1),(28,-1)]⟩),
  (scl [1,28,7,-128], ⟨128, 1, [(1,1),(7,1),(28,1)]⟩),
  (scl [1,28,12,7,-130], ⟨130, 1, [(1,1),(7,2),(12,1),(28,1)]⟩),
  (scl [1,28,7,-129], ⟨129, 1, [(1,1),(7,2),(28,1)]⟩),
  (scl [1,28,16,12,7,-131], ⟨131, 1, [(1,1),(7,2),(12,1),(16,1),(28,1)]⟩),
  (scl [1,28,19,16,12,7,-132], ⟨132, 1, [(1,1),(7,2),(12,1),(16,1),(19,1),(28,1)]⟩),
  (scl [28,7,-127], ⟨127, 1, [(7,1),(28,1)]⟩),
  (scl [128,1,7,-28], ⟨28, 1, [(1,-1),(7,-1),(128,1)]⟩),
  (scl [70,1,19,16,7,-28], ⟨28, 1, [(1,-1),(7,-1),(16,1),(19,1),(70,1)]⟩),
  (scl [129,1,7,-28], ⟨28, 1, [(1,-1),(7,-2),(129,1)]⟩),
  (scl [51,21,7,-28], ⟨28, 1, [(7,-1),(21,1),(51,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [49,19,7,-28], ⟨28, 1, [(7,-1),(19,1),(49,1)]⟩),
  (scl [41,24,19,12,7], ⟨0, 0, [(7,1),(19,-1),(24,-1),(41,1)]⟩),
  (scl [-60,1,24,19,7], ⟨60, 1, [(1,1),(7,1),(19,-1),(24,-1)]⟩),
  (scl [-67,1,24,21,19,12,7], ⟨67, 1, [(1,1),(7,1),(12,1),(19,-1),(21,-1),(24,-1)]⟩),
  (scl [1,24,16,12,7,-136], ⟨136, 1, [(1,1),(7,2),(12,2),(16,2),(24,-1)]⟩),
  (scl [-55,1,24,21,19,7], ⟨55, 1, [(1,-1),(7,-1),(19,1),(21,1),(24,1)]⟩),
  (scl [24,16,12,7,-140], ⟨140, 1, [(7,1),(12,1),(16,1),(24,-1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [32,12], ⟨0, 0, [(12,-1),(32,1)]⟩),
  (scl [46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [-91,1,33,23,19], ⟨91, 1, [(1,1),(19,-1),(23,1),(33,-1)]⟩),
  (scl [-54,1,33,19], ⟨54, 1, [(1,-1),(19,1),(33,1)]⟩),
  (scl [-70,1,33,19,12], ⟨70, 1, [(1,1),(12,1),(19,-1),(33,-1)]⟩),
  (scl [33,16,12,-127], ⟨127, 1, [(12,1),(16,1),(33,-1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [1,33,28,19,16,12,-132], ⟨132, 1, [(1,1),(12,3),(16,3),(19,1),(28,-1),(33,-2)]⟩),
  (scl [1,33,28,16,12,-131], ⟨131, 1, [(1,1),(12,3),(16,3),(28,-1),(33,-2)]⟩),
  (scl [19,7,-101], ⟨101, 1, [(7,1),(19,-1)]⟩),
  (scl [-60,1,34], ⟨60, 1, [(1,1),(34,-1)]⟩),
  (scl [1,34,19,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(19,1),(34,-1)]⟩),
  (scl [1,34,19,16,12,7,-135], ⟨135, 1, [(1,1),(7,1),(12,2),(16,2),(19,2),(34,-1)]⟩),
  (scl [1,34,19,16,12,7,-137], ⟨137, 1, [(1,1),(7,1),(12,2),(16,1),(19,1),(34,-1)]⟩),
  (scl [1,34,19,16,12,7,-136], ⟨136, 1, [(1,1),(7,1),(12,2),(16,2),(19,1),(34,-1)]⟩),
  (scl [16,7,-92], ⟨92, 1, [(7,1),(16,-1)]⟩),
  (scl [34,19,7,-24], ⟨24, 1, [(7,1),(19,-1),(34,1)]⟩),
  (scl [-70,1,37,19,16,12], ⟨70, 1, [(1,1),(12,1),(16,-1),(19,-1),(37,1)]⟩),
  (scl [-75,1,37,21,19,12], ⟨75, 1, [(1,1),(12,1),(19,-1),(21,-1),(37,1)]⟩),
  (scl [1,37,23,12,-129], ⟨129, 1, [(1,1),(12,1),(23,1),(37,2)]⟩),
  (scl [1,37,12,-128], ⟨128, 1, [(1,1),(12,1),(37,1)]⟩),
  (scl [23,12,-28], ⟨28, 1, [(12,1),(23,-1)]⟩),
  (scl [1,38,16,12,7,-138], ⟨138, 1, [(1,1),(7,1),(12,1),(16,1),(38,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [-67,1,38,21,19,12], ⟨67, 1, [(1,1),(12,1),(19,-1),(21,-1),(38,1)]⟩),
  (scl [-60,1,38,19], ⟨60, 1, [(1,1),(19,-1),(38,1)]⟩),
  (scl [1,38,16,12,7,-136], ⟨136, 1, [(1,1),(7,1),(12,2),(16,2),(38,1)]⟩),
  (scl [1,38,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(38,1)]⟩),
  (scl [1,38,16,12,7,-137], ⟨137, 1, [(1,1),(7,1),(12,2),(16,1),(38,1)]⟩),
  (scl [1,38,19,16,12,7,-135], ⟨135, 1, [(1,1),(7,1),(12,2),(16,2),(19,1),(38,1)]⟩),
  (scl [38,7,-24], ⟨24, 1, [(7,1),(38,-1)]⟩),
  (scl [43,27,12,7], ⟨0, 0, [(27,1),(43,-1)]⟩),
  (scl [48,30,21,19,12,7], ⟨0, 0, [(7,1),(12,1),(19,-1),(21,-1),(30,1),(48,-1)]⟩),
  (scl [-75,47,1], ⟨75, 1, [(1,1),(47,-1)]⟩),
  (scl [70,127,1,12,7,-132], ⟨132, 1, [(1,2),(7,1),(12,1),(70,-1),(127,2)]⟩),
  (scl [64,43,1,21,19], ⟨0, 0, [(43,1),(64,1)]⟩),
  (scl [128,45,1,19], ⟨0, 0, [(1,1),(19,1),(45,1),(128,-1)]⟩),
  (scl [128,-47,1,21,19], ⟨47, 1, [(1,1),(19,1),(21,1),(128,-1)]⟩),
  (scl [-69,40,1], ⟨69, 1, [(1,1),(40,-1)]⟩),
  (scl [-91,1,19,16,7], ⟨91, 1, [(1,1),(7,1),(16,-1),(19,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [-71,1,16], ⟨71, 1, [(1,1),(16,-1)]⟩),
  (scl [-44,128,1,16], ⟨44, 1, [(1,-1),(16,-1),(128,1)]⟩),
  (scl [50,48,19], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [36,27], ⟨0, 0, [(27,1),(36,-1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [35,31,21], ⟨0, 0, [(21,-1),(31,1),(35,1)]⟩),
  (scl [72,1,19], ⟨0, 0, [(1,-1),(19,1),(72,1)]⟩),
  (scl [-65,40,1,19], ⟨65, 1, [(1,-1),(19,1),(40,1)]⟩),
  (scl [-61,1,12], ⟨61, 1, [(1,1),(12,-1)]⟩),
  (scl [127,40,1,21,19,12,7,-134], ⟨134, 1, [(1,1),(7,1),(12,1),(19,1),(21,1),(40,1),(127,2)]⟩),
  (scl [127,40,1,12,7,-136], ⟨136, 1, [(1,1),(7,1),(12,1),(40,1),(127,2)]⟩),
  (scl [127,40,1,19,12,7,-135], ⟨135, 1, [(1,1),(7,1),(12,1),(19,1),(40,1),(127,2)]⟩),
  (scl [75,-47,1], ⟨47, 1, [(1,1),(75,-1)]⟩),
  (scl [47,44,1,16,12,7,-133], ⟨133, 1, [(1,1),(7,1),(12,1),(16,3),(44,2),(47,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [19,18], ⟨0, 0, [(18,-1),(19,1)]⟩),
  (scl [102,50,1,7], ⟨0, 0, [(50,-1),(102,1)]⟩),
  (scl [127,50,1,19,16,12,7,-134], ⟨134, 1, [(1,1),(7,1),(12,1),(16,1),(19,1),(50,1),(127,2)]⟩),
  (scl [140,48,1,16,12,7,-134], ⟨134, 1, [(1,1),(7,1),(12,1),(16,1),(48,-1),(140,2)]⟩),
  (scl [41,26,12,7], ⟨0, 0, [(26,-1),(41,1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [67,41,1], ⟨0, 0, [(1,-1),(41,1),(67,1)]⟩),
  (scl [-70,41,1], ⟨70, 1, [(1,1),(41,-1)]⟩),
  (scl [74,140,1,16,12,7,-168], ⟨168, 1, [(1,2),(7,1),(12,1),(16,1),(74,1),(140,2)]⟩),
  (scl [60,70,12], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [81,140,48,16,12,7,-135], ⟨135, 1, [(7,1),(12,1),(16,1),(48,-1),(81,1),(140,2)]⟩),
  (scl [140,12,7,-29], ⟨29, 1, [(7,-1),(12,-1),(140,1)]⟩),
  (scl [45,12,-34], ⟨34, 1, [(12,1),(45,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [81,140,21,12,7,-137], ⟨137, 1, [(7,1),(12,1),(21,1),(81,1),(140,1)]⟩),
  (scl [139,12,7,-137], ⟨137, 1, [(7,1),(12,1),(139,1)]⟩),
  (scl [136,16,12,7,-139], ⟨139, 1, [(7,-1),(12,-1),(16,-1),(136,1)]⟩),
  (scl [-86,56,140,12,7], ⟨86, 1, [(7,1),(12,1),(56,1),(140,-1)]⟩),
  (scl [42,21,12,-34], ⟨34, 1, [(12,1),(21,-1),(42,1)]⟩),
  (scl [55,140,16,12,7,-97], ⟨97, 1, [(7,1),(12,1),(16,1),(55,-1),(140,-1)]⟩),
  (scl [153,19,16,12,7,-149], ⟨149, 1, [(7,1),(12,1),(16,1),(19,1),(153,1)]⟩),
  (scl [60,19,16,12,7,-138], ⟨138, 1, [(7,1),(12,1),(16,1),(19,1),(60,1)]⟩),
  (scl [138,7,-139], ⟨139, 1, [(7,-1),(138,1)]⟩),
  (scl [152,21,19,16,12,-148], ⟨148, 1, [(12,1),(16,1),(19,1),(21,1),(152,1)]⟩),
  (scl [105,78,140,-55,16,12,7], ⟨55, 1, [(7,1),(12,1),(16,1),(78,-1),(105,-1),(140,-1)]⟩),
  (scl [79,116,12,7], ⟨0, 0, [(79,-1),(116,1)]⟩),
  (scl [79,117,12,7], ⟨0, 0, [(7,1),(79,-1),(117,-1)]⟩),
  (scl [79,118,140,12,7], ⟨0, 0, [(7,-1),(12,-1),(79,1),(118,1),(140,1)]⟩),
  (scl [79,119,139,12,7], ⟨0, 0, [(7,-1),(12,-1),(79,1),(119,1),(139,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [80,103,7], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [80,102,7], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [116,50,1,12,7], ⟨0, 0, [(50,-1),(116,1)]⟩),
  (scl [117,50,1,12,7], ⟨0, 0, [(12,1),(50,-1),(117,-1)]⟩),
  (scl [80,149,139,-194], ⟨194, 1, [(80,-1),(139,1),(149,1)]⟩),
  (scl [80,19,7,-96], ⟨96, 1, [(7,1),(19,-1),(80,1)]⟩),
  (scl [80,139,136,19,-168], ⟨168, 1, [(19,1),(80,-1),(136,1),(139,1)]⟩),
  (scl [79,139,136,19,-194], ⟨194, 1, [(19,1),(79,1),(136,1),(139,1)]⟩),
  (scl [51,149,140,-168], ⟨168, 1, [(51,-1),(140,1),(149,1)]⟩),
  (scl [121,102,139,136,7], ⟨0, 0, [(102,-1),(121,1)]⟩),
  (scl [122,102,139,136,7], ⟨0, 0, [(7,-1),(102,-2),(122,-2),(136,1),(139,-1)]⟩),
  (scl [102,139,140,136,7,123], ⟨0, 0, [(7,1),(102,1),(123,1),(136,-1),(140,2)]⟩),
  (scl [124,102,139,136,7], ⟨0, 0, [(102,1),(124,1),(136,-1),(139,2)]⟩),
  (scl [125,102,139,136,7], ⟨0, 0, [(102,1),(125,1),(136,-1),(139,2)]⟩),
  (scl [126,102,139,136,12,7], ⟨0, 0, [(102,1),(126,1),(136,-1),(139,2)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [103,117,12], ⟨0, 0, [(103,1),(117,-1)]⟩),
  (scl [103,118,140,12], ⟨0, 0, [(12,-1),(103,-1),(118,1),(140,1)]⟩),
  (scl [103,119,139,12], ⟨0, 0, [(12,-1),(103,-1),(119,1),(139,1)]⟩),
  (scl [116,103,12], ⟨0, 0, [(103,1),(116,1)]⟩),
  (scl [104,118,12], ⟨0, 0, [(104,1),(118,-1)]⟩),
  (scl [104,-51,139,140,7], ⟨51, 1, [(7,-1),(104,1),(139,-1),(140,2)]⟩),
  (scl [70,55,12], ⟨0, 0, [(12,1),(55,-1),(70,-1)]⟩),
  (scl [150,16,12,7,-153], ⟨153, 1, [(7,-1),(12,-1),(16,-1),(150,1)]⟩),
  (scl [66,-85,7], ⟨85, 1, [(7,1),(66,-1)]⟩),
  (scl [61,64,30,12,7], ⟨0, 0, [(30,1),(64,1)]⟩),
  (scl [61,104,50,29], ⟨0, 0, [(29,1),(50,1),(61,-1),(104,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [74,55,12], ⟨0, 0, [(55,-1),(74,1)]⟩),
  (scl [53,25,7], ⟨0, 0, [(25,-1),(53,1)]⟩),
  (scl [69,24,12,7], ⟨0, 0, [(7,1),(24,-1),(69,-1)]⟩),
  (scl [60,64,12], ⟨0, 0, [(60,1),(64,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [127,12,7,-23], ⟨23, 1, [(7,1),(12,1),(127,-1)]⟩),
  (scl [127,12,-37], ⟨37, 1, [(12,-1),(127,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [-74,96,7], ⟨74, 1, [(7,1),(96,-1)]⟩),
  (scl [64,24,7], ⟨0, 0, [(24,-1),(64,1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [40,26,12,7], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [41,30,19], ⟨0, 0, [(19,-1),(30,1),(41,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [40,34,19], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [44,19,-41], ⟨41, 1, [(19,1),(44,-1)]⟩),
  (scl [49,44,19,-16], ⟨16, 1, [(19,1),(44,-1),(49,1)]⟩),
  (scl [-44,41,19], ⟨44, 1, [(19,1),(41,-1)]⟩),
  (scl [40,25,19], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [47,21,19,-127], ⟨127, 1, [(19,1),(21,1),(47,-1)]⟩),
  (scl [41,19,16,-127], ⟨127, 1, [(16,1),(19,1),(41,-1)]⟩),
  (scl [81,42,21,19,16,-139], ⟨139, 1, [(16,1),(19,1),(21,2),(42,-1),(81,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,21,19,16,-140], ⟨140, 1, [(16,1),(19,1),(21,1),(42,-1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [51,103,1], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [127,1,-128], ⟨128, 1, [(1,1),(127,1)]⟩),
  (scl [51,127,101,1,-97], ⟨97, 1, [(1,1),(51,1),(101,1),(127,-1)]⟩),
  (scl [51,42,19], ⟨0, 0, [(19,1),(42,-1),(51,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [79,48,1], ⟨0, 0, [(48,1),(79,1)]⟩),
  (scl [103,47,1,7], ⟨0, 0, [(1,1),(47,-1),(103,-1)]⟩),
  (scl [74,43,1], ⟨0, 0, [(43,1),(74,1)]⟩),
  (scl [127,45,19], ⟨0, 0, [(19,1),(45,1),(127,-1)]⟩),
  (scl [61,69,30,7], ⟨0, 0, [(30,1),(69,-1)]⟩),
  (scl [70,30,19,7], ⟨0, 0, [(7,1),(19,-1),(30,1),(70,-1)]⟩),
  (scl [60,69,19], ⟨0, 0, [(60,1),(69,-1)]⟩),
  (scl [69,34,19], ⟨0, 0, [(19,1),(34,-1),(69,-1)]⟩),
  (scl [41,27,12,7], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [51,102,7], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [116,51,12,7], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [51,117,12,7], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [28,12,-23], ⟨23, 1, [(12,1),(28,-1)]⟩),
  (scl [54,-70,12], ⟨70, 1, [(12,1),(54,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [48,35,12], ⟨0, 0, [(12,1),(35,-1),(48,-1)]⟩),
  (scl [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (scl [88,45,1,7], ⟨0, 0, [(45,1),(88,-1)]⟩),
  (scl [82,45,1,7], ⟨0, 0, [(45,1),(82,1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [64,1,39], ⟨0, 0, [(39,1),(64,1)]⟩),
  (scl [69,1,39], ⟨0, 0, [(39,1),(69,-1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [69,45,1], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [83,41,1,7], ⟨0, 0, [(41,-1),(83,1)]⟩),
  (scl [89,41,1,7], ⟨0, 0, [(1,1),(41,-1),(89,-1)]⟩),
  (scl [74,82,50,41,1,7], ⟨0, 0, [(41,-1),(82,1)]⟩),
  (scl [74,88,50,41,1,7], ⟨0, 0, [(1,1),(41,-1),(88,-1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [81,50,1], ⟨0, 0, [(1,-1),(50,1),(81,1)]⟩),
  (scl [-67,42,1], ⟨67, 1, [(1,1),(42,-1)]⟩),
  (scl [67,1,-42], ⟨42, 1, [(1,1),(67,-1)]⟩),
  (scl [93,19,7], ⟨0, 0, [(7,-1),(19,1),(93,1)]⟩),
  (scl [84,55,7], ⟨0, 0, [(55,-1),(84,1)]⟩),
  (scl [79,66,19], ⟨0, 0, [(66,-1),(79,1)]⟩),
  (scl [80,66,19], ⟨0, 0, [(19,1),(66,-1),(80,-1)]⟩),
  (scl [39,29,19,7], ⟨0, 0, [(7,-1),(19,1),(29,-1),(39,1)]⟩),
  (scl [69,1,31,19,7], ⟨0, 0, [(31,1),(69,-1)]⟩),
  (scl [69,1,25,19,7], ⟨0, 0, [(7,1),(25,-1),(69,-1)]⟩),
  (scl [68,1,19], ⟨0, 0, [(1,-1),(19,1),(68,1)]⟩),
  (scl [83,45,1,7], ⟨0, 0, [(45,1),(83,1)]⟩),
  (scl [89,45,1,7], ⟨0, 0, [(45,1),(89,-1)]⟩),
  (scl [35,29,21,19,7], ⟨0, 0, [(7,-1),(19,1),(21,1),(29,-1),(35,-1)]⟩),
  (scl [36,29,21,19,7], ⟨0, 0, [(7,-1),(21,1),(29,-1),(36,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [66,1,31,21,7], ⟨0, 0, [(21,-1),(31,1),(66,1)]⟩),
  (scl [66,1,30,21,19,7], ⟨0, 0, [(1,1),(19,-1),(21,-1),(30,1),(66,1)]⟩),
  (scl [87,21,19,7], ⟨0, 0, [(7,-1),(21,1),(87,1)]⟩),
  (scl [86,1,21,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,1),(21,1),(86,1)]⟩),
  (scl [66,43,1], ⟨0, 0, [(43,1),(66,1)]⟩),
  (scl [79,42,1,19], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [48,42,1,30,12,7,-152], ⟨152, 1, [(1,1),(7,2),(12,1),(30,1),(42,1),(48,1)]⟩),
  (scl [48,42,1,30,12,7,-151], ⟨151, 1, [(1,1),(7,2),(12,2),(30,1),(42,1),(48,1)]⟩),
  (scl [-91,48,42,1,19,7], ⟨91, 1, [(1,1),(7,1),(19,-1),(42,-1),(48,-1)]⟩),
  (scl [48,42,1,30,12,7,-153], ⟨153, 1, [(1,1),(7,1),(12,1),(30,1),(42,1),(48,1)]⟩),
  (scl [48,42,1,30,12,7,-168], ⟨168, 1, [(1,1),(7,3),(12,3),(30,2),(42,3),(48,2)]⟩),
  (scl [48,42,1,30,19,12,7,-149], ⟨149, 1, [(1,1),(7,2),(12,2),(19,1),(30,1),(42,2),(48,2)]⟩),
  (scl [48,42,1,30,12,7,-150], ⟨150, 1, [(1,1),(7,2),(12,2),(30,1),(42,2),(48,2)]⟩),
  (scl [-55,42,1,12], ⟨55, 1, [(1,-1),(12,1),(42,1)]⟩),
  (scl [48,42,30,12,7,-154], ⟨154, 1, [(7,1),(12,1),(30,1),(42,1),(48,1)]⟩),
  (scl [104,48,1,31,16,12], ⟨0, 0, [(1,-1),(12,1),(31,1),(48,-1),(104,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [105,48,31,16,12], ⟨0, 0, [(31,1),(48,-1),(105,1)]⟩),
  (scl [81,48,1,19,7,-138], ⟨138, 1, [(1,2),(7,1),(19,1),(48,1),(81,-1)]⟩),
  (scl [81,48,1,19,-140], ⟨140, 1, [(1,1),(19,1),(48,1),(81,-1)]⟩),
  (scl [81,149,1,-148], ⟨148, 1, [(1,1),(81,-1),(149,1)]⟩),
  (scl [1,29,12,7,-137], ⟨137, 1, [(1,1),(7,2),(12,2),(29,1)]⟩),
  (scl [1,29,16,12,7,-136], ⟨136, 1, [(1,1),(7,2),(12,2),(16,1),(29,1)]⟩),
  (scl [-81,42,1,29,19,16,12,7], ⟨81, 1, [(1,1),(7,-1),(12,-1),(16,1),(19,1),(29,-1),(42,-1)]⟩),
  (scl [40,1,29,19,12,7,-169], ⟨169, 1, [(1,1),(7,3),(12,3),(19,1),(29,2),(40,1)]⟩),
  (scl [40,1,29,12,7,-170], ⟨170, 1, [(1,1),(7,3),(12,3),(29,2),(40,1)]⟩),
  (scl [40,1,29,21,19,12,7,-168], ⟨168, 1, [(1,1),(7,3),(12,3),(19,1),(21,1),(29,2),(40,1)]⟩),
  (scl [126,-91,1,21,19,7], ⟨91, 1, [(1,1),(7,1),(19,-1),(21,-1),(126,-1)]⟩),
  (scl [122,1,29,21,12,7], ⟨0, 0, [(7,1),(21,-1),(29,1),(122,-1)]⟩),
  (scl [33,19,12,-41], ⟨41, 1, [(12,-1),(19,1),(33,1)]⟩),
  (scl [1,33,29,19,12,7,-149], ⟨149, 1, [(1,1),(7,3),(12,2),(19,1),(29,2),(33,1)]⟩),
  (scl [-81,1,21], ⟨81, 1, [(1,1),(21,-1)]⟩),
  (scl [97,1,19,7,-21], ⟨21, 1, [(1,1),(7,1),(19,-1),(97,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [48,1,29,12,-97], ⟨97, 1, [(1,1),(12,-1),(29,-1),(48,1)]⟩),
  (scl [150,19,-149], ⟨149, 1, [(19,1),(150,1)]⟩),
  (scl [153,7,-152], ⟨152, 1, [(7,1),(153,1)]⟩),
  (scl [153,1,-154], ⟨154, 1, [(1,-1),(153,1)]⟩),
  (scl [60,138,139,-135], ⟨135, 1, [(60,-1),(138,1),(139,1)]⟩),
  (scl [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (scl [1,39,19,16,12,-153], ⟨153, 1, [(1,1),(12,1),(16,1),(19,1),(39,1)]⟩),
  (scl [91,1,19,7,-16], ⟨16, 1, [(1,1),(7,1),(19,-1),(91,-1)]⟩),
  (scl [71,1,-16], ⟨16, 1, [(1,1),(71,-1)]⟩),
  (scl [66,48,1,24,19,12,7,-169], ⟨169, 1, [(1,3),(7,2),(12,2),(19,1),(24,-1),(48,2),(66,2)]⟩),
  (scl [66,48,1,24,12,7,-153], ⟨153, 1, [(1,2),(7,1),(12,1),(24,-1),(48,1),(66,1)]⟩),
  (scl [66,48,1,24,12,7,-151], ⟨151, 1, [(1,2),(7,2),(12,2),(24,-1),(48,1),(66,1)]⟩),
  (scl [66,48,1,24,12,7,-170], ⟨170, 1, [(1,3),(7,2),(12,2),(24,-1),(48,2),(66,2)]⟩),
  (scl [66,48,1,24,12,7,-194], ⟨194, 1, [(1,4),(7,3),(12,3),(24,-2),(48,2),(66,3)]⟩),
  (scl [127,104,-80,7], ⟨80, 1, [(7,-1),(104,1),(127,1)]⟩),
  (scl [74,-50,1,19], ⟨50, 1, [(1,1),(19,-1),(74,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [74,127,136,1,-148], ⟨148, 1, [(1,1),(74,1),(127,1),(136,1)]⟩),
  (scl [127,103,136,1,19,7,-168], ⟨168, 1, [(1,1),(7,1),(19,1),(103,-1),(127,1),(136,1)]⟩),
  (scl [105,118,1,12], ⟨0, 0, [(105,1),(118,-1)]⟩),
  (scl [127,105,117,1,12], ⟨0, 0, [(105,1),(117,-1)]⟩),
  (scl [116,127,105,1,12], ⟨0, 0, [(105,1),(116,1)]⟩),
  (scl [79,127,136,1,19,-168], ⟨168, 1, [(1,1),(19,1),(79,1),(127,1),(136,1)]⟩),
  (scl [50,1,19,7,-96], ⟨96, 1, [(1,1),(7,1),(19,-1),(50,-1)]⟩),
  (scl [50,27,19,12,7], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [40,36,19,12], ⟨0, 0, [(36,1),(40,1)]⟩),
  (scl [40,35,19,12], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [105,139,47,1,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,-1),(47,1),(105,1),(139,1)]⟩),
  (scl [121,170,139,47,1,19], ⟨0, 0, [(1,1),(19,1),(47,-1),(121,1),(139,-1),(170,1)]⟩),
  (scl [122,170,139,47,1,19], ⟨0, 0, [(1,1),(19,1),(47,-1),(122,-1),(139,-1),(170,1)]⟩),
  (scl [128,136,1,12,7,-40], ⟨40, 1, [(1,1),(7,-1),(12,-1),(128,-2),(136,1)]⟩),
  (scl [128,90,1,12,7,-136], ⟨136, 1, [(1,1),(7,2),(12,1),(90,-1),(128,1)]⟩),
  (scl [69,128,12,7,-136], ⟨136, 1, [(7,1),(12,1),(69,-1),(128,2)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [53,128,7,-136], ⟨136, 1, [(7,1),(53,1),(128,2)]⟩),
  (scl [128,89,19,12,7,-136], ⟨136, 1, [(7,2),(12,1),(19,-1),(89,-1),(128,2)]⟩),
  (scl [126,64,50,1], ⟨0, 0, [(50,-1),(64,1),(126,-1)]⟩),
  (scl [124,64,50,1,12,7], ⟨0, 0, [(50,-1),(64,1),(124,-1)]⟩),
  (scl [64,50,1,12,7,123], ⟨0, 0, [(50,-1),(64,1),(123,-1)]⟩),
  (scl [121,64,128,50,1,12,7], ⟨0, 0, [(50,-1),(64,1),(121,1)]⟩),
  (scl [125,64,50,1,12], ⟨0, 0, [(50,-1),(64,1),(125,-1)]⟩),
  (scl [64,122,128,50,1,12,7], ⟨0, 0, [(50,-1),(64,1),(122,-1)]⟩),
  (scl [51,66,1,19,-16], ⟨16, 1, [(1,1),(19,-1),(51,1),(66,1)]⟩),
  (scl [51,81,1,33,12,-16], ⟨16, 1, [(1,1),(12,-1),(33,1),(51,1),(81,-1)]⟩),
  (scl [70,1,19,12,-33], ⟨33, 1, [(1,1),(12,1),(19,-1),(70,-1)]⟩),
  (scl [51,104,1,7,-139], ⟨139, 1, [(1,2),(7,1),(51,1),(104,-1)]⟩),
  (scl [101,1,33,29,19,12,-150], ⟨150, 1, [(1,1),(12,2),(19,3),(29,2),(33,1),(101,3)]⟩),
  (scl [101,1,29,19,12,-138], ⟨138, 1, [(1,1),(12,1),(19,2),(29,1),(101,2)]⟩),
  (scl [101,1,29,19,12,-139], ⟨139, 1, [(1,1),(12,1),(19,1),(29,1),(101,1)]⟩),
  (scl [51,101,1,33,29,19,12,-168], ⟨168, 1, [(1,1),(12,3),(19,5),(29,3),(33,1),(51,-1),(101,4)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [101,29,19,12,-140], ⟨140, 1, [(12,1),(19,1),(29,1),(101,1)]⟩),
  (scl [102,139,47,29,19,12], ⟨0, 0, [(12,-1),(19,1),(29,-1),(47,-1),(102,1),(139,1)]⟩),
  (scl [139,47,1,29,16,-148], ⟨148, 1, [(1,-2),(16,1),(29,-1),(47,1),(139,3)]⟩),
  (scl [105,47,24,19,12], ⟨0, 0, [(12,1),(19,-1),(24,-1),(47,1),(105,1)]⟩),
  (scl [120,-81,1,12], ⟨81, 1, [(1,1),(12,-1),(120,1)]⟩),
  (scl [127,64,47,1,28,12,-148], ⟨148, 1, [(1,2),(12,1),(28,-1),(47,1),(64,1),(127,4)]⟩),
  (scl [127,64,1,28,19,12,-149], ⟨149, 1, [(1,2),(12,1),(19,1),(28,-1),(64,1),(127,3)]⟩),
  (scl [65,1,19,-40], ⟨40, 1, [(1,1),(19,-1),(65,1)]⟩),
  (scl [-71,140,1,34,19,12], ⟨71, 1, [(1,1),(12,1),(19,1),(34,-1),(140,-1)]⟩),
  (scl [127,-71,1,33,12], ⟨71, 1, [(1,1),(12,1),(33,-1),(127,-1)]⟩),
  (scl [127,-49,19], ⟨49, 1, [(19,-1),(127,1)]⟩),
  (scl [92,140,1,21,19,16,12,-134], ⟨134, 1, [(1,1),(12,1),(16,2),(19,1),(21,1),(92,1),(140,1)]⟩),
  (scl [92,140,1,19,16,12,-135], ⟨135, 1, [(1,1),(12,1),(16,2),(19,1),(92,1),(140,1)]⟩),
  (scl [92,42,1,21,19,7,-138], ⟨138, 1, [(1,1),(7,2),(19,1),(21,1),(42,-1),(92,-1)]⟩),
  (scl [-91,92,1,19], ⟨91, 1, [(1,1),(19,-1),(92,1)]⟩),
  (scl [90,42,1,21,19,7,-152], ⟨152, 1, [(1,2),(7,2),(19,1),(21,1),(42,-1),(90,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [90,42,1,24,21,19,7,-168], ⟨168, 1, [(1,3),(7,2),(19,3),(21,3),(24,1),(42,-2),(90,-2)]⟩),
  (scl [90,42,1,24,21,19,7,-169], ⟨169, 1, [(1,3),(7,2),(19,3),(21,2),(24,1),(42,-2),(90,-2)]⟩),
  (scl [90,42,1,24,21,19,7,-170], ⟨170, 1, [(1,3),(7,2),(19,2),(21,2),(24,1),(42,-2),(90,-2)]⟩),
  (scl [90,42,1,21,19,7,-153], ⟨153, 1, [(1,2),(7,1),(19,1),(21,1),(42,-1),(90,-1)]⟩),
  (scl [90,42,1,24,21,19,7,-151], ⟨151, 1, [(1,2),(7,1),(19,2),(21,2),(24,1),(42,-2),(90,-1)]⟩),
  (scl [69,43,1,21,19], ⟨0, 0, [(43,1),(69,-1)]⟩),
  (scl [64,1,31,19,12,7], ⟨0, 0, [(31,1),(64,1)]⟩),
  (scl [122,90,1,25,21,19,12,7], ⟨0, 0, [(7,1),(21,-1),(90,-1),(122,-1)]⟩),
  (scl [122,1,33,21,7], ⟨0, 0, [(1,1),(21,-1),(122,-1)]⟩),
  (scl [85,43,1,7], ⟨0, 0, [(43,1),(85,-1)]⟩),
  (scl [43,1,21,19,16,7,-152], ⟨152, 1, [(1,1),(7,1),(16,1),(19,1),(21,1),(43,1)]⟩),
  (scl [119,43,25], ⟨0, 0, [(25,1),(43,1),(119,-1)]⟩),
  (scl [-67,45,1,21], ⟨67, 1, [(1,1),(21,-1),(45,1)]⟩),
  (scl [61,152,1,-151], ⟨151, 1, [(1,1),(61,-1),(152,1)]⟩),
  (scl [1,31,19,16,12,7,-169], ⟨169, 1, [(1,1),(7,2),(12,2),(16,2),(19,2),(31,1)]⟩),
  (scl [1,31,19,16,12,7,-172], ⟨172, 1, [(1,1),(7,2),(12,1),(16,1),(19,1),(31,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [1,31,19,16,12,7,-173], ⟨173, 1, [(1,1),(7,2),(12,2),(16,1),(19,1),(31,1)]⟩),
  (scl [1,31,21,19,16,12,7,-168], ⟨168, 1, [(1,1),(7,2),(12,2),(16,2),(19,2),(21,1),(31,1)]⟩),
  (scl [1,31,19,16,12,7,-171], ⟨171, 1, [(1,1),(7,1),(12,1),(16,1),(19,1),(31,1)]⟩),
  (scl [1,31,19,16,12,7,-170], ⟨170, 1, [(1,1),(7,2),(12,2),(16,2),(19,1),(31,1)]⟩),
  (scl [31,19,16,12,7,-174], ⟨174, 1, [(7,1),(12,1),(16,1),(19,1),(31,1)]⟩),
  (scl [169,1,19,16,12,7,-31], ⟨31, 1, [(1,-1),(7,-2),(12,-2),(16,-2),(19,-2),(169,1)]⟩),
  (scl [36,21,7,-31], ⟨31, 1, [(7,-1),(21,1),(36,1)]⟩),
  (scl [56,1,21,7,-25], ⟨25, 1, [(1,1),(7,1),(21,-1),(56,-1)]⟩),
  (scl [35,21,7,-25], ⟨25, 1, [(7,1),(21,-1),(35,1)]⟩),
  (scl [1,27,21,19,16,12,7,-199], ⟨199, 1, [(1,1),(7,2),(12,2),(16,1),(19,1),(21,1),(27,1)]⟩),
  (scl [1,27,21,19,16,12,7,-195], ⟨195, 1, [(1,1),(7,2),(12,2),(16,2),(19,2),(21,1),(27,1)]⟩),
  (scl [1,27,21,19,16,12,7,-198], ⟨198, 1, [(1,1),(7,2),(12,1),(16,1),(19,1),(21,1),(27,1)]⟩),
  (scl [1,27,21,19,16,12,7,-194], ⟨194, 1, [(1,1),(7,2),(12,2),(16,2),(19,2),(21,2),(27,1)]⟩),
  (scl [1,27,21,19,16,12,7,-197], ⟨197, 1, [(1,1),(7,1),(12,1),(16,1),(19,1),(21,1),(27,1)]⟩),
  (scl [1,27,21,19,16,12,7,-200], ⟨200, 1, [(1,1),(7,2),(12,2),(16,2),(19,1),(21,1),(27,1)]⟩),
  (scl [27,21,19,16,12,7,-196], ⟨196, 1, [(7,1),(12,1),(16,1),(19,1),(21,1),(27,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [1,26,21,19,16,12,7,-169], ⟨169, 1, [(1,1),(7,2),(12,2),(16,2),(19,2),(21,1),(26,-1)]⟩),
  (scl [115,1,25,19,16,7,-150], ⟨150, 1, [(1,1),(7,2),(16,2),(19,3),(25,-1),(115,2)]⟩),
  (scl [152,1,7,-154], ⟨154, 1, [(1,-1),(7,-1),(152,1)]⟩),
  (scl [29,19,16,7,-34], ⟨34, 1, [(7,-1),(16,1),(19,1),(29,-1)]⟩),
  (scl [-51,129,1,21,7], ⟨51, 1, [(1,-1),(7,-1),(21,-1),(129,1)]⟩),
  (scl [43,1,21,19,16,-153], ⟨153, 1, [(1,1),(16,1),(19,1),(21,1),(43,1)]⟩),
  (scl [-56,43,1,12], ⟨56, 1, [(1,1),(12,-1),(43,1)]⟩),
  (scl [128,1,12,-37], ⟨37, 1, [(1,-1),(12,-1),(128,1)]⟩),
  (scl [92,1,30,16,12,-150], ⟨150, 1, [(1,1),(12,2),(16,4),(30,1),(92,2)]⟩),
  (scl [-91,1,34,29], ⟨91, 1, [(1,1),(29,-1),(34,-1)]⟩),
  (scl [-78,92,1,34,29], ⟨78, 1, [(1,1),(29,-1),(34,-1),(92,-1)]⟩),
  (scl [34,12,-45], ⟨45, 1, [(12,1),(34,-1)]⟩),
  (scl [91,39,19,16,12,-152], ⟨152, 1, [(12,1),(16,2),(19,2),(39,1),(91,1)]⟩),
  (scl [83,1,39,12], ⟨0, 0, [(39,1),(83,1)]⟩),
  (scl [82,1,39,19,12], ⟨0, 0, [(39,1),(82,1)]⟩),
  (scl [89,1,39,12], ⟨0, 0, [(39,1),(89,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [88,1,35,25,21,19,12], ⟨0, 0, [(1,1),(25,-1),(88,-1)]⟩),
  (scl [49,1,19,-128], ⟨128, 1, [(1,1),(19,1),(49,1)]⟩),
  (scl [80,56,19,16,12], ⟨0, 0, [(56,1),(80,-1)]⟩),
  (scl [30,21,19,12,7,-43], ⟨43, 1, [(7,1),(12,1),(19,-1),(21,-1),(30,1)]⟩),
  (scl [55,21,19,16,12,-139], ⟨139, 1, [(12,1),(16,1),(19,1),(21,1),(55,-1)]⟩),
  (scl [55,21,19,16,12,7,-136], ⟨136, 1, [(7,1),(12,2),(16,2),(19,1),(21,1),(55,-1)]⟩),
  (scl [127,86,-55,12,7], ⟨55, 1, [(7,1),(12,1),(86,-1),(127,-1)]⟩),
  (scl [67,-55,12], ⟨55, 1, [(12,1),(67,-1)]⟩),
  (scl [30,21,19,7,-35], ⟨35, 1, [(7,-1),(19,1),(21,1),(30,-1)]⟩),
  (scl [39,19,7,-30], ⟨30, 1, [(7,-1),(19,1),(39,1)]⟩),
  (scl [25,7,-39], ⟨39, 1, [(7,1),(25,-1)]⟩),
  (scl [56,104,30,19], ⟨0, 0, [(30,-1),(56,1),(104,-1)]⟩),
  (scl [39,19,16,12,-154], ⟨154, 1, [(12,1),(16,1),(19,1),(39,1)]⟩),
  (scl [-60,139,19,16,12], ⟨60, 1, [(12,-1),(16,-1),(19,-1),(139,1)]⟩),
  (scl [138,12,-137], ⟨137, 1, [(12,1),(138,1)]⟩),
  (scl [138,16,12,-136], ⟨136, 1, [(12,1),(16,1),(138,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [139,1,-140], ⟨140, 1, [(1,-1),(139,1)]⟩),
  (scl [154,1,16,12,7,-150], ⟨150, 1, [(1,1),(7,1),(12,1),(16,1),(154,1)]⟩),
  (scl [91,41,1,-28], ⟨28, 1, [(1,1),(41,-1),(91,-1)]⟩),
  (scl [69,42,21], ⟨0, 0, [(21,1),(42,-1),(69,-1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [70,139,12,7,-149], ⟨149, 1, [(7,1),(12,1),(70,-1),(139,2)]⟩),
  (scl [139,7,-138], ⟨138, 1, [(7,1),(139,1)]⟩),
  (scl [70,139,21,12,7,-148], ⟨148, 1, [(7,1),(12,1),(21,1),(70,-1),(139,2)]⟩),
  (scl [70,149,12,7,-139], ⟨139, 2, [(7,-1),(12,-1),(70,1),(149,1)]⟩),
  (scl [44,16,7,-28], ⟨28, 1, [(7,-1),(16,1),(44,1)]⟩),
  (scl [70,61,41,29,7,-149], ⟨149, 1, [(7,3),(29,2),(41,5),(61,-3),(70,4)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [82,1,24,12,7], ⟨0, 0, [(24,-1),(82,1)]⟩),
  (scl [51,26,12], ⟨0, 0, [(12,1),(26,-1),(51,-1)]⟩),
  (scl [54,69,19], ⟨0, 0, [(19,1),(54,-1),(69,-1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [40,31,19], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [24,7,-38], ⟨38, 1, [(7,1),(24,-1)]⟩),
  (scl [60,67,24,21,19,7,-45], ⟨45, 1, [(7,1),(19,-1),(21,1),(24,-1),(60,-1),(67,1)]⟩),
  (scl [60,1,19,-38], ⟨38, 1, [(1,-1),(19,1),(60,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [128,7,-129], ⟨129, 1, [(7,1),(128,1)]⟩),
  (scl [129,7,-128], ⟨128, 1, [(7,-1),(129,1)]⟩),
  (scl [140,38,12,-16], ⟨16, 1, [(12,-1),(38,-1),(140,1)]⟩),
  (scl [85,55,12,7], ⟨0, 0, [(12,1),(55,-1),(85,-1)]⟩),
  (scl [48,21,19,12,7,-29], ⟨29, 1, [(7,-1),(12,-1),(19,1),(21,1),(48,1)]⟩),
  (scl [101,-71,1,33,28,19,12], ⟨71, 1, [(1,1),(12,1),(19,-1),(28,-1),(33,-1),(101,-1)]⟩),
  (scl [91,1,38,19,-29], ⟨29, 1, [(1,1),(19,-1),(38,1),(91,-1)]⟩),
  (scl [127,122,1,21,12,7], ⟨0, 0, [(12,1),(21,-1),(122,-1)]⟩),
  (scl [1,21,12,7,123], ⟨0, 0, [(7,1),(21,-1),(123,-1)]⟩),
  (scl [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (scl [124,21,12,7], ⟨0, 0, [(12,1),(21,-1),(124,-1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [127,82,1,12,7,-170], ⟨170, 1, [(1,2),(7,2),(12,1),(82,1),(127,2)]⟩),
  (scl [127,82,1,21,19,12,7,-168], ⟨168, 1, [(1,2),(7,2),(12,1),(19,1),(21,1),(82,1),(127,2)]⟩),
  (scl [127,82,1,19,12,7,-169], ⟨169, 1, [(1,2),(7,2),(12,1),(19,1),(82,1),(127,2)]⟩),
  (scl [127,83,1,19,12,7,-150], ⟨150, 1, [(1,2),(7,2),(12,1),(19,-1),(83,1),(127,2)]⟩),
  (scl [84,-53,21,19,12,7], ⟨53, 1, [(7,1),(12,1),(19,-1),(21,-1),(84,1)]⟩),
  (scl [88,-83,19], ⟨83, 1, [(19,1),(88,-1)]⟩),
  (scl [44,37,12,-16], ⟨16, 1, [(12,1),(37,1),(44,-1)]⟩),
  (scl [75,-49,1,21], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  (scl [138,140,33,-150], ⟨150, 1, [(33,1),(138,1),(140,1)]⟩),
  (scl [122,1,24,21], ⟨0, 0, [(1,1),(21,-1),(122,-1)]⟩),
  (scl [121,1,21,12,7], ⟨0, 0, [(21,-1),(121,1)]⟩),
  (scl [64,128,130,-150], ⟨150, 1, [(64,1),(128,1),(130,1)]⟩),
  (scl [81,1,-21], ⟨21, 1, [(1,1),(81,-1)]⟩),
  (scl [51,126,40], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [54,126,-75,12], ⟨75, 1, [(12,1),(54,-1),(126,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [125,105,16,12,7], ⟨0, 0, [(7,-1),(12,1),(105,1),(125,-1)]⟩),
  (scl [124,105,16,12], ⟨0, 0, [(105,1),(124,-1)]⟩),
  (scl [75,105,-70,16,7], ⟨70, 1, [(7,1),(16,-1),(75,1),(105,-1)]⟩),
  (scl [103,50,7], ⟨0, 0, [(7,1),(50,-1),(103,-1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [19,12,-115], ⟨115, 1, [(12,1),(19,-1)]⟩),
  (scl [60,89,12], ⟨0, 0, [(60,1),(89,-1)]⟩),
  (scl [60,83,12], ⟨0, 0, [(60,1),(83,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [51,137,34,19,16,12,-148], ⟨148, 1, [(12,1),(16,2),(19,2),(34,-1),(51,-1),(137,1)]⟩),
  (scl [51,27,12], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [75,66,24,12,7,-140], ⟨140, 1, [(7,1),(12,1),(24,-1),(66,1),(75,1)]⟩),
  (scl [75,51,139,-66,24,19,12,7], ⟨66, 1, [(7,-1),(12,-1),(19,-1),(24,1),(51,1),(75,-2),(139,1)]⟩),
  (scl [71,153,47,12,7,-194], ⟨194, 1, [(7,1),(12,1),(47,1),(71,-1),(153,2)]⟩),
  (scl [23,7,-37], ⟨37, 1, [(7,1),(23,-1)]⟩),
  (scl [105,47,44,33,29,19], ⟨0, 0, [(19,-1),(29,1),(47,1),(105,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [69,45,19], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [79,43,1,19,16], ⟨0, 0, [(43,1),(79,1)]⟩),
  (scl [79,127,1,23,19,16,-148], ⟨148, 1, [(1,2),(16,1),(19,1),(23,1),(79,1),(127,3)]⟩),
  (scl [127,103,130,1,19,16,7,-148], ⟨148, 1, [(1,1),(7,1),(16,1),(19,1),(103,-1),(127,1),(130,1)]⟩),
  (scl [127,102,130,1,19,16,7,-168], ⟨168, 1, [(1,1),(7,1),(16,1),(19,1),(102,1),(127,1),(130,1)]⟩),
  (scl [79,1,35,19,16], ⟨0, 0, [(35,-1),(79,1)]⟩),
  (scl [104,50,45,1,19,16,7], ⟨0, 0, [(1,-1),(7,-1),(16,1),(45,1),(50,1),(104,1)]⟩),
  (scl [45,1,19,16,7,-138], ⟨138, 1, [(1,1),(7,1),(16,1),(19,1),(45,1)]⟩),
  (scl [80,104,-70,1,19,16,7], ⟨70, 1, [(1,1),(7,1),(16,-1),(19,-1),(80,1),(104,-1)]⟩),
  (scl [80,105,1,7], ⟨0, 0, [(1,1),(7,-1),(80,-1),(105,1)]⟩),
  (scl [121,105,128,16,12], ⟨0, 0, [(105,1),(121,1)]⟩),
  (scl [127,105,128,16,12,123], ⟨0, 0, [(105,1),(123,-1)]⟩),
  (scl [105,122,128,16,12], ⟨0, 0, [(105,1),(122,-1)]⟩),
  (scl [117,19,-107], ⟨107, 1, [(19,1),(117,-1)]⟩),
  (scl [128,117,19,16,12,7,-168], ⟨168, 1, [(7,2),(12,2),(16,1),(19,1),(117,-1),(128,2)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [127,118,-79,12,7], ⟨79, 1, [(7,1),(12,1),(118,-1),(127,-1)]⟩),
  (scl [124,119,16], ⟨0, 0, [(119,1),(124,-1)]⟩),
  (scl [-74,128,119,19,12,7], ⟨74, 1, [(7,1),(12,1),(19,1),(119,-1),(128,-1)]⟩),
  (scl [116,128,19,16,12,7,-194], ⟨194, 1, [(7,2),(12,2),(16,1),(19,1),(116,1),(128,2)]⟩),
  (scl [79,119,153,152,12], ⟨0, 0, [(12,-1),(79,1),(119,1),(152,-1),(153,2)]⟩),
  (scl [79,118,154,153,152,12], ⟨0, 0, [(12,-1),(79,1),(118,1),(152,-1),(154,2)]⟩),
  (scl [79,1,36,19,16,12], ⟨0, 0, [(36,1),(79,1)]⟩),
  (scl [103,42,1,19,16,7], ⟨0, 0, [(1,1),(42,-1),(103,-1)]⟩),
  (scl [153,42,1,12,7,-168], ⟨168, 1, [(1,-1),(7,1),(12,1),(42,1),(153,2)]⟩),
  (scl [103,43,1,19,16,7], ⟨0, 0, [(43,1),(103,-1)]⟩),
  (scl [102,43,1,19,16,7], ⟨0, 0, [(43,1),(102,1)]⟩),
  (scl [116,43,1,19,16,12,7], ⟨0, 0, [(43,1),(116,1)]⟩),
  (scl [107,43,1,16,12,7], ⟨0, 0, [(43,1),(107,1)]⟩),
  (scl [171,43,1,12,7,-194], ⟨194, 1, [(1,-1),(7,1),(12,1),(43,-1),(171,2)]⟩),
  (scl [119,153,50,1,12,7], ⟨0, 0, [(1,-1),(7,-1),(12,-1),(50,1),(119,1),(153,1)]⟩),
  (scl [118,153,50,1,12,7], ⟨0, 0, [(1,-2),(7,-1),(12,-1),(50,1),(118,1),(153,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [50,26,19,12,7], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [127,150,50,19,-168], ⟨168, 1, [(19,1),(50,1),(127,1),(150,1)]⟩),
  (scl [85,50,1,19,7], ⟨0, 0, [(1,-1),(7,-1),(19,1),(50,1),(85,1)]⟩),
  (scl [127,87,50,19,7], ⟨0, 0, [(7,-1),(50,1),(87,1)]⟩),
  (scl [127,170,50,123], ⟨0, 0, [(50,-1),(123,-1),(127,-2),(170,1)]⟩),
  (scl [127,122,170,50], ⟨0, 0, [(50,-1),(122,-1),(127,-1),(170,1)]⟩),
  (scl [124,127,170,50,1], ⟨0, 0, [(1,-1),(50,-3),(124,-3),(127,-4),(170,1)]⟩),
  (scl [121,127,170,50], ⟨0, 0, [(50,-1),(121,1)]⟩),
  (scl [-91,84,50], ⟨91, 1, [(50,1),(84,-1)]⟩),
  (scl [125,127,170,50,1,7], ⟨0, 0, [(1,-1),(7,-1),(50,-1),(125,-1),(127,-2),(170,1)]⟩),
  (scl [126,127,170,50,1,12,7], ⟨0, 0, [(1,-1),(7,-1),(12,-1),(50,-1),(126,-1),(127,-2),(170,1)]⟩),
  (scl [87,50,24,19,12,7], ⟨0, 0, [(24,-1),(50,1),(87,1)]⟩),
  (scl [86,50,1,24,19,12], ⟨0, 0, [(1,-1),(12,1),(24,-1),(50,1),(86,1)]⟩),
  (scl [104,90,50,24,12,7], ⟨0, 0, [(24,-1),(50,1),(90,-1),(104,1)]⟩),
  (scl [87,50,33,19,12,7], ⟨0, 0, [(7,-1),(50,1),(87,1)]⟩),
  (scl [86,50,1,33,19,12,7], ⟨0, 0, [(1,-1),(7,-1),(19,1),(50,1),(86,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [104,90,50,33,12], ⟨0, 0, [(33,-1),(50,1),(90,-1),(104,1)]⟩),
  (scl [102,42,1,19,7], ⟨0, 0, [(42,-1),(102,1)]⟩),
  (scl [80,42,1,19], ⟨0, 0, [(1,1),(42,-1),(80,-1)]⟩),
  (scl [128,1,-127], ⟨127, 1, [(1,-1),(128,1)]⟩),
  (scl [40,27,19,12], ⟨0, 0, [(27,1),(40,1)]⟩),
  (scl [61,51,69,40,7,123], ⟨0, 0, [(40,1),(51,1),(123,-1)]⟩),
  (scl [61,51,124,69,40,7], ⟨0, 0, [(40,1),(51,1),(124,-1)]⟩),
  (scl [61,51,125,69,40], ⟨0, 0, [(40,1),(51,1),(125,-1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [51,35,19], ⟨0, 0, [(19,1),(35,-1),(51,-1)]⟩),
  (scl [80,127,-50,128], ⟨50, 1, [(80,-1),(127,-1),(128,1)]⟩),
  (scl [79,128,135,-168], ⟨168, 1, [(79,1),(128,1),(135,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [61,51,37,28,21,-130], ⟨130, 1, [(21,4),(28,-1),(37,-2),(51,4),(61,1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [128,102,135,7,-194], ⟨194, 1, [(7,1),(102,1),(128,1),(135,1)]⟩),
  (scl [79,127,149,1,-194], ⟨194, 1, [(1,1),(79,1),(127,1),(149,1)]⟩),
  (scl [127,135,50,-148], ⟨148, 1, [(50,1),(127,1),(135,1)]⟩),
  (scl [105,50,7], ⟨0, 0, [(7,-1),(50,1),(105,1)]⟩),
  (scl [128,83,12,7,-149], ⟨149, 1, [(7,2),(12,1),(83,1),(128,2)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-17],[133,134]),
  (scl [-22],[131,135]),
  (scl [-43,-26],[132,131,136]),
  (scl [-43,-31,-21],[132,131,137]),
  (scl [-28,-21,-16,133],[130,133,132,131,138]),
  (scl [54,-28,-16],[130,133,132,131,139]),
  (scl [-28,128],[130,131,140]),
  (scl [-28,130],[130,132,131,141]),
  (scl [-28,129],[130,131,142]),
  (scl [-28,-16,131],[130,132,131,143]),
  (scl [-28,-16,132],[130,133,132,131,144]),
  (scl [-28,127],[131,145]),
  (scl [-128,28],[130,131,146]),
  (scl [-70,-16,28],[130,133,131,147]),
  (scl [-129,28],[130,131,148]),
  (scl [-51,-21,28],[131,149]),
  (scl [-49,28],[133,131,150]),
  (scl [-41,-24],[133,132,131,151]),
  (scl [60,-24],[130,133,131,152]),
  (scl [67,-24,-21],[130,133,132,131,153]),
  (scl [-24,-16,136],[130,132,131,154]),
  (scl [55,-24,-21],[130,133,131,155]),
  (scl [-24,-16,140],[132,131,156]),
  (scl [-32],[132,158]),
  (scl [-46],[133,159]),
  (scl [91,-33,-23],[130,133,160]),
  (scl [54,-33],[130,133,161]),
  (scl [70,-33],[130,133,132,162])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-33,-16,127],[132,163]),
  (scl [-33,-28,-16,132],[130,133,132,166]),
  (scl [-33,-28,-16,131],[130,132,167]),
  (scl [101],[133,131,168]),
  (scl [60,-34],[130,169]),
  (scl [-34,-16,139],[130,133,132,170]),
  (scl [-34,-16,135],[130,133,132,131,171]),
  (scl [-34,-16,137],[130,133,132,131,172]),
  (scl [-34,-16,136],[130,133,132,131,173]),
  (scl [-16,92],[131,174]),
  (scl [-34,24],[133,131,175]),
  (scl [70,-37,-16],[130,133,132,176]),
  (scl [75,-37,-21],[130,133,132,177]),
  (scl [-37,-23,129],[130,132,178]),
  (scl [-37,128],[130,132,179]),
  (scl [-23,28],[132,180]),
  (scl [-38,-16,138],[130,132,131,181]),
  (scl [67,-38,-21],[130,133,132,182]),
  (scl [60,-38],[130,133,183]),
  (scl [-38,-16,136],[130,132,131,184]),
  (scl [-38,-16,139],[130,132,185]),
  (scl [-38,-16,137],[130,132,131,186]),
  (scl [-38,-16,135],[130,133,132,131,187]),
  (scl [-38,24],[131,188]),
  (scl [-43,-27],[132,131,189]),
  (scl [-48,-30,-21],[133,132,131,190]),
  (scl [75,-47],[130,191]),
  (scl [-70,-127,132],[130,132,131,192])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-64,-43,-21],[130,133,193]),
  (scl [-128,-45],[130,133,194]),
  (scl [-128,47,-21],[130,133,195]),
  (scl [69,-40],[130,196]),
  (scl [91,-16],[130,133,131,197]),
  (scl [71,-16],[130,198]),
  (scl [44,-128,-16],[130,199]),
  (scl [-50,-48],[133,200]),
  (scl [-72],[130,133,205]),
  (scl [65,-40],[130,133,206]),
  (scl [61],[130,132,207]),
  (scl [-127,-40,-21,134],[130,133,132,131,208]),
  (scl [-127,-40,136],[130,132,131,209]),
  (scl [-127,-40,135],[130,133,132,131,210]),
  (scl [-75,47],[130,211]),
  (scl [-47,-44,-16,133],[130,132,131,212]),
  (scl [-18],[133,214]),
  (scl [-102,-50],[130,131,215]),
  (scl [-127,-50,-16,134],[130,133,132,131,216]),
  (scl [-140,-48,-16,134],[130,132,131,217]),
  (scl [-41,-26],[132,131,218]),
  (scl [-67,-41],[130,222]),
  (scl [70,-41],[130,223]),
  (scl [-74,-140,-16,168],[130,132,131,224]),
  (scl [-60,-70],[132,225]),
  (scl [-81,-140,-48,-16,135],[132,131,227]),
  (scl [-140,29],[132,131,228]),
  (scl [-45,34],[132,229])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-81,-140,-21,137],[132,131,231]),
  (scl [-139,137],[132,131,232]),
  (scl [-136,-16,139],[132,131,233]),
  (scl [86,-56,-140],[132,131,234]),
  (scl [-42,-21,34],[132,235]),
  (scl [-55,-140,-16,97],[132,131,236]),
  (scl [-153,-16,149],[133,132,131,237]),
  (scl [-60,-16,138],[133,132,131,238]),
  (scl [-138,139],[131,239]),
  (scl [-152,-21,-16,148],[133,132,240]),
  (scl [-105,-78,-140,55,-16],[132,131,241]),
  (scl [-79,-116],[132,131,242]),
  (scl [-79,-117],[132,131,243]),
  (scl [-79,-118,-140],[132,131,244]),
  (scl [-79,-119,-139],[132,131,245]),
  (scl [-80,-103],[131,246]),
  (scl [-80,-102],[131,247]),
  (scl [-116,-50],[130,132,131,249]),
  (scl [-117,-50],[130,132,131,250]),
  (scl [-80,96],[133,131,252]),
  (scl [-80,-139,-136,168],[133,253]),
  (scl [-79,-139,-136,194],[133,254]),
  (scl [-121,-102,-139,-136],[131,256]),
  (scl [-122,-102,-139,-136],[131,257]),
  (scl [-102,-139,-140,-136,-123],[131,258]),
  (scl [-124,-102,-139,-136],[131,259]),
  (scl [-125,-102,-139,-136],[131,260]),
  (scl [-126,-102,-139,-136],[132,131,261])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-103,-117],[132,262]),
  (scl [-103,-118,-140],[132,263]),
  (scl [-103,-119,-139],[132,264]),
  (scl [-116,-103],[132,265]),
  (scl [-104,-118],[132,266]),
  (scl [-104,51,-139,-140],[131,267]),
  (scl [-70,-55],[132,268]),
  (scl [-150,-16,153],[132,131,269]),
  (scl [-66,85],[131,270]),
  (scl [-64,-30],[733,132,131,271]),
  (scl [-104,-50,-29],[733,272]),
  (scl [-74,-55],[132,274]),
  (scl [-53,-25],[131,275]),
  (scl [-69,-24],[132,131,276]),
  (scl [-60,-64],[132,277]),
  (scl [-127,23],[132,131,280]),
  (scl [-127,37],[132,281]),
  (scl [74,-96],[131,283]),
  (scl [-64,-24],[131,284]),
  (scl [-40,-26],[132,131,298]),
  (scl [-41,-30],[133,301]),
  (scl [-40,-34],[133,308]),
  (scl [-44,41],[133,310]),
  (scl [-49,-44,16],[133,311]),
  (scl [44,-41],[133,312]),
  (scl [-40,-25],[133,313]),
  (scl [-47,-21,127],[133,315]),
  (scl [-41,-16,127],[133,316])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-81,-42,-21,-16,139],[133,317]),
  (scl [-42,-21,-16,140],[133,319]),
  (scl [-51,-103],[130,322]),
  (scl [-127,128],[130,323]),
  (scl [-51,-127,97],[698,130,324]),
  (scl [-51,-42],[133,325]),
  (scl [-79,-48],[130,328]),
  (scl [-103,-47],[130,131,329]),
  (scl [-74,-43],[130,330]),
  (scl [-127,-45],[133,331]),
  (scl [-69,-30],[733,131,332]),
  (scl [-70,-30],[133,131,333]),
  (scl [-60,-69],[133,334]),
  (scl [-69,-34],[133,335]),
  (scl [-41,-27],[132,131,336]),
  (scl [-51,-102],[131,337]),
  (scl [-116,-51],[132,131,338]),
  (scl [-51,-117],[132,131,339]),
  (scl [-28,23],[132,340]),
  (scl [-54,70],[132,341]),
  (scl [-48,-35],[132,342]),
  (scl [-105,-119],[132,343]),
  (scl [-88,-45],[130,131,344]),
  (scl [-82,-45],[130,131,345]),
  (scl [-64,-39],[130,348]),
  (scl [-69,-39],[130,349]),
  (scl [-69,-45],[130,352]),
  (scl [-83,-41],[130,131,354])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-89,-41],[130,131,355]),
  (scl [-74,-82,-50,-41],[130,131,356]),
  (scl [-74,-88,-50,-41],[130,131,357]),
  (scl [-81,-50],[130,359]),
  (scl [67,-42],[130,360]),
  (scl [-67,42],[130,361]),
  (scl [-93],[133,131,362]),
  (scl [-84,-55],[131,363]),
  (scl [-79,-66],[133,364]),
  (scl [-80,-66],[133,365]),
  (scl [-39,-29],[133,131,366]),
  (scl [-69,-31],[130,133,131,367]),
  (scl [-69,-25],[130,133,131,368]),
  (scl [-68],[130,133,369]),
  (scl [-83,-45],[130,131,370]),
  (scl [-89,-45],[130,131,371]),
  (scl [-35,-29,-21],[133,131,372]),
  (scl [-36,-29,-21],[133,131,373]),
  (scl [-66,-31,-21],[130,131,374]),
  (scl [-66,-30,-21],[130,133,131,375]),
  (scl [-87,-21],[133,131,376]),
  (scl [-86,-21],[130,133,131,377]),
  (scl [-66,-43],[130,378]),
  (scl [-79,-42],[130,133,379]),
  (scl [-48,-42,-30,152],[130,132,131,380]),
  (scl [-48,-42,-30,151],[130,132,131,381]),
  (scl [91,-48,-42],[130,133,131,382]),
  (scl [-48,-42,-30,153],[130,132,131,383])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-48,-42,-30,168],[130,132,131,384]),
  (scl [-48,-42,-30,149],[130,133,132,131,385]),
  (scl [-48,-42,-30,150],[130,132,131,386]),
  (scl [55,-42],[130,132,387]),
  (scl [-48,-42,-30,154],[132,131,388]),
  (scl [-104,-48,-31,-16],[130,132,389]),
  (scl [-105,-48,-31,-16],[132,390]),
  (scl [-81,-48,138],[130,133,131,391]),
  (scl [-81,-48,140],[130,133,392]),
  (scl [-81,-149,148],[130,393]),
  (scl [-29,137],[130,132,131,394]),
  (scl [-29,-16,136],[130,132,131,395]),
  (scl [81,-42,-29,-16],[130,133,132,131,396]),
  (scl [-40,-29,169],[130,133,132,131,397]),
  (scl [-40,-29,170],[130,132,131,398]),
  (scl [-40,-29,-21,168],[130,133,132,131,399]),
  (scl [-126,91,-21],[130,133,131,400]),
  (scl [-122,-29,-21],[130,132,131,401]),
  (scl [-33,41],[133,132,402]),
  (scl [-33,-29,149],[130,133,132,131,403]),
  (scl [81,-21],[130,404]),
  (scl [-97,21],[130,133,131,405]),
  (scl [-48,-29,97],[130,132,406]),
  (scl [-150,149],[133,407]),
  (scl [-153,152],[131,408]),
  (scl [-153,154],[130,409]),
  (scl [-39,-16,153],[130,133,132,412]),
  (scl [-91,16],[130,133,131,413])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-71,16],[130,414]),
  (scl [-66,-48,-24,169],[130,133,132,131,415]),
  (scl [-66,-48,-24,153],[130,132,131,416]),
  (scl [-66,-48,-24,151],[130,132,131,417]),
  (scl [-66,-48,-24,170],[130,132,131,418]),
  (scl [-66,-48,-24,194],[130,132,131,419]),
  (scl [-127,-104,80],[131,420]),
  (scl [-74,50],[130,133,421]),
  (scl [-74,-127,-136,148],[130,422]),
  (scl [-127,-103,-136,168],[130,133,131,423]),
  (scl [-105,-118],[130,132,424]),
  (scl [-127,-105,-117],[130,132,425]),
  (scl [-116,-127,-105],[130,132,426]),
  (scl [-79,-127,-136,168],[130,133,427]),
  (scl [-50,96],[130,133,131,428]),
  (scl [-50,-27],[133,132,131,429]),
  (scl [-40,-36],[133,132,430]),
  (scl [-40,-35],[133,132,431]),
  (scl [-105,-139,-47],[130,133,131,432]),
  (scl [-121,-170,-139,-47],[130,133,433]),
  (scl [-122,-170,-139,-47],[130,133,434]),
  (scl [-128,-136,40],[130,132,131,435]),
  (scl [-128,-90,136],[130,132,131,436]),
  (scl [-69,-128,136],[132,131,437]),
  (scl [-53,-128,136],[131,438]),
  (scl [-128,-89,136],[133,132,131,439]),
  (scl [-126,-64,-50],[130,440]),
  (scl [-124,-64,-50],[130,132,131,441])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-64,-50,-123],[130,132,131,442]),
  (scl [-121,-64,-128,-50],[130,132,131,443]),
  (scl [-125,-64,-50],[130,132,444]),
  (scl [-64,-122,-128,-50],[130,132,131,445]),
  (scl [-51,-66,16],[130,133,446]),
  (scl [-51,-81,-33,16],[130,132,447]),
  (scl [-70,33],[130,133,132,448]),
  (scl [-51,-104,139],[130,131,449]),
  (scl [-33,-29,150],[698,130,133,132,450]),
  (scl [-29,138],[698,130,133,132,451]),
  (scl [-29,139],[698,130,133,132,452]),
  (scl [-51,-33,-29,168],[698,130,133,132,453]),
  (scl [-29,140],[698,133,132,454]),
  (scl [-102,-139,-47,-29],[133,132,455]),
  (scl [-139,-47,-29,-16,148],[130,456]),
  (scl [-105,-47,-24],[133,132,457]),
  (scl [-120,81],[130,132,458]),
  (scl [-127,-64,-47,-28,148],[130,132,459]),
  (scl [-127,-64,-28,149],[130,133,132,460]),
  (scl [-65,40],[130,133,461]),
  (scl [71,-140,-34],[130,133,132,462]),
  (scl [-127,71,-33],[130,132,463]),
  (scl [-127,49],[133,464]),
  (scl [-92,-140,-21,-16,134],[130,133,132,465]),
  (scl [-92,-140,-16,135],[130,133,132,466]),
  (scl [-92,-42,-21,138],[130,133,131,467]),
  (scl [91,-92],[130,133,468]),
  (scl [-90,-42,-21,152],[130,133,131,469])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-90,-42,-24,-21,168],[130,133,131,470]),
  (scl [-90,-42,-24,-21,169],[130,133,131,471]),
  (scl [-90,-42,-24,-21,170],[130,133,131,472]),
  (scl [-90,-42,-21,153],[130,133,131,473]),
  (scl [-90,-42,-24,-21,151],[130,133,131,474]),
  (scl [-69,-43,-21],[130,133,475]),
  (scl [-64,-31],[130,133,132,131,476]),
  (scl [-122,-90,-25,-21],[130,133,132,131,477]),
  (scl [-122,-33,-21],[130,131,478]),
  (scl [-85,-43],[130,131,479]),
  (scl [-43,-21,-16,152],[130,133,131,480]),
  (scl [67,-45,-21],[130,482]),
  (scl [-152,151],[733,130,483]),
  (scl [-31,-16,169],[130,133,132,131,484]),
  (scl [-31,-16,172],[130,133,132,131,485]),
  (scl [-31,-16,173],[130,133,132,131,486]),
  (scl [-31,-21,-16,168],[130,133,132,131,487]),
  (scl [-31,-16,171],[130,133,132,131,488]),
  (scl [-31,-16,170],[130,133,132,131,489]),
  (scl [-31,-16,174],[133,132,131,490]),
  (scl [-169,-16,31],[130,133,132,131,491]),
  (scl [-36,-21,31],[131,492]),
  (scl [-56,-21,25],[130,131,493]),
  (scl [-35,-21,25],[131,494]),
  (scl [-27,-21,-16,199],[130,133,132,131,495]),
  (scl [-27,-21,-16,195],[130,133,132,131,496]),
  (scl [-27,-21,-16,198],[130,133,132,131,497]),
  (scl [-27,-21,-16,194],[130,133,132,131,498])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-27,-21,-16,197],[130,133,132,131,499]),
  (scl [-27,-21,-16,200],[130,133,132,131,500]),
  (scl [-27,-21,-16,196],[133,132,131,501]),
  (scl [-26,-21,-16,169],[130,133,132,131,502]),
  (scl [-115,-25,-16,150],[130,133,131,503]),
  (scl [-152,154],[130,131,504]),
  (scl [-29,-16,34],[133,131,505]),
  (scl [51,-129,-21],[130,131,506]),
  (scl [-43,-21,-16,153],[130,133,507]),
  (scl [56,-43],[130,132,508]),
  (scl [-128,37],[130,132,509]),
  (scl [-92,-30,-16,150],[130,132,510]),
  (scl [91,-34,-29],[130,511]),
  (scl [78,-92,-34,-29],[130,512]),
  (scl [-34,45],[132,513]),
  (scl [-91,-39,-16,152],[133,132,514]),
  (scl [-83,-39],[130,132,515]),
  (scl [-82,-39],[130,133,132,516]),
  (scl [-89,-39],[130,132,517]),
  (scl [-88,-35,-25,-21],[130,133,132,518]),
  (scl [-49,128],[130,133,519]),
  (scl [-80,-56,-16],[133,132,520]),
  (scl [-30,-21,43],[133,132,131,521]),
  (scl [-55,-21,-16,139],[133,132,522]),
  (scl [-55,-21,-16,136],[133,132,131,523]),
  (scl [-127,-86,55],[132,131,524]),
  (scl [-67,55],[132,525]),
  (scl [-30,-21,35],[133,131,526])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-39,30],[133,131,527]),
  (scl [-25,39],[131,528]),
  (scl [-56,-104,-30],[133,529]),
  (scl [-39,-16,154],[133,132,530]),
  (scl [60,-139,-16],[133,132,531]),
  (scl [-138,137],[132,532]),
  (scl [-138,-16,136],[132,533]),
  (scl [-139,140],[130,535]),
  (scl [-154,-16,150],[130,132,131,536]),
  (scl [-91,-41,28],[130,537]),
  (scl [-70,-139,149],[132,131,540]),
  (scl [-139,138],[131,541]),
  (scl [-70,-139,-21,148],[132,131,542]),
  (scl [-70,-149,139],[132,131,543]),
  (scl [-44,-16,28],[131,544]),
  (scl [-70,-41,-29,149],[733,131,545]),
  (scl [-82,-24],[130,132,131,547]),
  (scl [-51,-26],[132,548]),
  (scl [-54,-69],[133,549]),
  (scl [-40,-31],[133,550]),
  (scl [-24,38],[131,551]),
  (scl [-60,-67,-24,-21,45],[133,131,552]),
  (scl [-60,38],[130,133,553]),
  (scl [-128,129],[131,555]),
  (scl [-129,128],[131,556]),
  (scl [-140,-38,16],[132,557]),
  (scl [-85,-55],[132,131,558]),
  (scl [-48,-21,29],[133,132,131,559])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [71,-33,-28],[698,130,133,132,560]),
  (scl [-91,-38,29],[130,133,561]),
  (scl [-127,-122,-21],[130,132,131,562]),
  (scl [-21,-123],[130,132,131,563]),
  (scl [-125,-21],[132,564]),
  (scl [-124,-21],[132,131,565]),
  (scl [-127,-82,170],[130,132,131,566]),
  (scl [-127,-82,-21,168],[130,133,132,131,567]),
  (scl [-127,-82,169],[130,133,132,131,568]),
  (scl [-127,-83,150],[130,133,132,131,569]),
  (scl [-84,53,-21],[133,132,131,570]),
  (scl [-88,83],[133,571]),
  (scl [-44,-37,16],[132,572]),
  (scl [-75,49,-21],[130,573]),
  (scl [-122,-24,-21],[130,575]),
  (scl [-121,-21],[130,132,131,576]),
  (scl [-81,21],[130,578]),
  (scl [-54,-126,75],[132,581]),
  (scl [-125,-105,-16],[132,131,582]),
  (scl [-124,-105,-16],[132,583]),
  (scl [-75,-105,70,-16],[131,584]),
  (scl [-103,-50],[131,585]),
  (scl [115],[133,132,587]),
  (scl [-60,-89],[132,588]),
  (scl [-60,-83],[132,589]),
  (scl [-51,-137,-34,-16,148],[133,132,591]),
  (scl [-51,-27],[132,592]),
  (scl [-75,-66,-24,140],[132,131,593])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-75,-51,-139,66,-24],[133,132,131,594]),
  (scl [-71,-153,-47,194],[132,131,595]),
  (scl [-23,37],[131,596]),
  (scl [-105,-47,-44,-33,-29],[133,597]),
  (scl [-69,-45],[133,598]),
  (scl [-79,-43,-16],[130,133,600]),
  (scl [-79,-127,-23,-16,148],[130,133,601]),
  (scl [-127,-103,-130,-16,148],[130,133,131,602]),
  (scl [-127,-102,-130,-16,168],[130,133,131,603]),
  (scl [-79,-35,-16],[130,133,604]),
  (scl [-104,-50,-45,-16],[130,133,131,605]),
  (scl [-45,-16,138],[130,133,131,606]),
  (scl [-80,-104,70,-16],[130,133,131,607]),
  (scl [-80,-105],[130,131,608]),
  (scl [-121,-105,-128,-16],[132,609]),
  (scl [-127,-105,-128,-16,-123],[132,610]),
  (scl [-105,-122,-128,-16],[132,611]),
  (scl [-117,107],[133,612]),
  (scl [-128,-117,-16,168],[133,132,131,613]),
  (scl [-127,-118,79],[132,131,614]),
  (scl [74,-128,-119],[133,132,131,616]),
  (scl [-116,-128,-16,194],[133,132,131,617]),
  (scl [-79,-119,-153,-152],[132,618]),
  (scl [-79,-118,-154,-153,-152],[132,619]),
  (scl [-79,-36,-16],[130,133,132,620]),
  (scl [-103,-42,-16],[130,133,131,621]),
  (scl [-153,-42,168],[130,132,131,622]),
  (scl [-103,-43,-16],[130,133,131,623])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-102,-43,-16],[130,133,131,624]),
  (scl [-116,-43,-16],[130,133,132,131,625]),
  (scl [-107,-43,-16],[130,132,131,626]),
  (scl [-171,-43,194],[130,132,131,627]),
  (scl [-119,-153,-50],[130,132,131,628]),
  (scl [-118,-153,-50],[130,132,131,629]),
  (scl [-50,-26],[133,132,131,630]),
  (scl [-127,-150,-50,168],[133,631]),
  (scl [-85,-50],[130,133,131,632]),
  (scl [-127,-87,-50],[133,131,633]),
  (scl [-124,-127,-170,-50],[130,636]),
  (scl [-125,-127,-170,-50],[130,131,639]),
  (scl [-126,-127,-170,-50],[130,132,131,640]),
  (scl [-87,-50,-24],[133,132,131,641]),
  (scl [-86,-50,-24],[130,133,132,642]),
  (scl [-104,-90,-50,-24],[132,131,643]),
  (scl [-87,-50,-33],[133,132,131,644]),
  (scl [-86,-50,-33],[130,133,132,131,645]),
  (scl [-104,-90,-50,-33],[132,646]),
  (scl [-102,-42],[130,133,131,647]),
  (scl [-80,-42],[130,133,648]),
  (scl [-128,127],[130,649]),
  (scl [-40,-27],[133,132,650]),
  (scl [-51,-69,-40,-123],[733,131,651]),
  (scl [-51,-124,-69,-40],[733,131,652]),
  (scl [-51,-125,-69,-40],[733,653]),
  (scl [-51,-35],[133,655]),
  (scl [-51,-37,-28,-21,130],[733,659])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-128,-102,-135,194],[131,662]),
  (scl [-79,-127,-149,194],[130,663]),
  (scl [-105,-50],[131,665]),
  (scl [-128,-83,149],[132,131,666]),
  (scl [-16,-128,-28,-21],[678,675,674,671,676,677,1]),
  (scl [-129,-130,-16,97,233],[681,1027,678,676,677,811,2,36,741]),
  (scl [-50,49,232],[691,730,221,35]),
  (scl [-51,237,81],[248,273,38]),
  (scl [-48,-21,-16],[883,230,870,871,807,1008,1009,742,748,4]),
  (scl [49,48,-21,232],[691,941,35,805]),
  (scl [-136,-134,-49],[683,678,675,674,995,912,3,736]),
  (scl [-64,-47,-128,-28],[678,675,674,936,937,577,7]),
  (scl [-150,-49,-81],[683,678,675,674,995,886,872,7]),
  (scl [69,235,64,70,66,71,67],[731,848,726,37,938]),
  (scl [-136,-49,-21],[683,678,995,912,1125,734]),
  (scl [-49,-21,-242,-243],[739,667,883,683,297,300,309,995,675,678,840,725,985,1119,982,30,891,923,924,1043,351,925,1126,1129,914,735,1128,34,102]),
  (scl [41,45,42,43,231,40],[801,34]),
  (scl [16,-235,40,-21,-233,-242,-243],[739,667,1130,883,30,890,102,105,1124,299,861,870,871,1030,840,759,1008,958,1131,745,925,1013,1015,927,9]),
  (scl [-43,-16,-21],[957,983,760,959,980,757,10,1011]),
  (scl [31,27,229,29,24,-16,28,-21],[668,1133,997,1003,1004,710,967,32,978]),
  (scl [-31,-16,-21],[960,961,962,963,964,965,966,20]),
  (scl [-27,-16,-21],[971,972,973,974,975,976,977,29]),
  (scl [-16,136,40,49,-21,-233],[690,1044,707,941,678,1123,695,806,687,703,714,874,1124,750,755,1133,997,1131,1003,1004,970,1135,968,1136,33,1134,129]),
  (scl [30,24,31,230,229,29,27,37,28,-21],[668,690,718,705,968,710,1003,1004,970,32,33,590]),
  (scl [24,31,230,229,29,27,235,71,69,37,28,-21],[705,755,840,1138,788,818,854,1128]),
  (scl [-24,238,91,-21],[841,945,856,855,685,686,688,1019,1024,1054,1055,840,842,1029,829,39,946,947,948,949,950,951,980,19]),
  (scl [29,27,16,69,-21,-233,-242,-243],[667,739,726,1132,891,890,30,1130,1044,707,941,678,1030,1124,106,91,97,100,1140,705,1139,750,755,670,302,539,34]),
  (scl [-33,-29,-21],[931,929,928,873,694,882,927,1015,9])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-29,16,40,37,-21,-233,-242],[667,739,690,890,30,856,845,851,852,931,987,1028,754,750,755,984,1142,925,33,745,94,801,34]),
  (scl [16,69,-21,-233,-242,-243],[739,667,690,726,1130,1044,707,30,1143,1030,1141,1124,202,203,285,286,288,295,97,33]),
  (scl [69,-21,-233,-242,-243],[1130,726,1144,704,1137,753,752,1007,1010,1014,410,942,4]),
  (scl [-16,60,49,-21,-233],[157,1137,1007,753]),
  (scl [-21,-233,-242,-243],[690,739,667,883,1130,1044,707,1145,290,819,820,832,350,833,846,847,952,538,1021,803,968,970,693,33,1146,30,97,94,1124,1131,870,871,1030,759,1008,876,877,878,17]),
  (scl [-40,-69,230,237,81],[690,1021,693,350,832,820,907,908,33,709,679,1026,1108,914,674,736,6,12,657,664,38,656]),
  (scl [-128,40,-69],[914,912]),
  (scl [49,232,237,81],[691,1121,898,796,770,38,226,813,35]),
  (scl [-40,230,237,81],[726,1148]),
  (scl [-42,237,81],[858,1107,38]),
  (scl [-49,-79,-41],[745,925,803,683,995,802,674,675,678,825,696,697,1065,5]),
  (scl [49,-41,237,81,-228,-233,-242],[739,667,941,1150,806,77,30]),
  (scl [-41,237,81,-228,-233,-242],[745,803,925,1154,683,995,802,1153,674,675,678,696,697,38,2,656,741]),
  (scl [-43,237,81,-228,-233,-242],[739,667,300,815,1150,796,77,770,30,38,1064]),
  (scl [-231,237,81,-228,-233,-242],[739,667,1155,119,69,1150,30,546]),
  (scl [-45,237,81,-228,-233,-242],[739,667,750,297,705,1150,77,30,1070,700,701,702,703,689,15,24,771,772,38]),
  (scl [-233,-242,-243],[667,739,1147,31,1047,128,1152,1155,1156,1157,1158,1131,157,1151,30,59]),
  (scl [49,-40,-50,237,81],[667,739,668,157,30,1151,1022,314,804,289,1117,1093,1052,906,740,883,31,941,1150,678,43,57,710,32,40,789]),
  (scl [-40,-50,237,81],[905,796,726,1160,683,995,674,675,678,914,736,899,6]),
  (scl [-49,40,-50,42,21,233,-243],[739,667,731,848,938,1095,787,353,840,884,31,683,297,995,674,675,678,825,1149,1120,30,890,891,351,692,1131,925,73,37,937,577,1094,13]),
  (scl [-150,-168,-70],[886,1016,752,1010,1014,16]),
  (scl [-229,-33,91,88,82,89,83,-226,-232,-50,-228],[841,1104,1103,638,945,1117,1095,1052,740,49,48,40,39,1105]),
  (scl [-41,-226,28,-232,-80,-50,-228],[668,710,905,796,1093,906,684,745,799,302,326,834,835,836,837,1012,925,1164,32,873,928,929,931,1018,927,251,25]),
  (scl [91,-24,89,83,82,88,64,70,-226,69,-232,67,-50,-228],[841,1101,1100,1095,787,1117,1052,740,727,945,638,891,1128,80,81,39,40,1102]),
  (scl [-226,69,28,-232,40,-80,-50,42,-228,-243],[353,840,66,1165,881,1131,925,750,292,829,830,849,850,705,1166,890,1070,700,701,702,703,689,15,771]),
  (scl [-16,-232,127,40,-80,105,103,43,102,42,-228,-242],[678,806,680,1071,40,122,1131,750,1070,705,700,701,702,703,689,15,771]),
  (scl [237,81,-242,-243],[739,667,883,31,1159,1122,1152,36,740,282,353,1052,1117,38,1161,1162,941,1150,678,1168,30,66,1165,1167,1131,1063]),
  (scl [-50,49,-237,-228,-242],[739,667,941,353,358,905,1121,796,83,121,30,157,806,1131,750,1070,705,700,701,702,703,689,15,746])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-45,-16,-51],[750,1070,705,700,701,702,703,689,8,1056]),
  (scl [-16,-51,49,-237,-228,-242],[691,690,658,1113,822,327,812,809,220,941,1108,709,678,157,704,727,728,695,806,680,1171,989,1131,981,121,749,1032,35,1010,721,926,1051,40,114,33,889,990,1003,1006,757,1060,959,986,26]),
  (scl [41,45,230,231,36,35,43,42,37],[690,989,881,1131,293,347,33]),
  (scl [-41,229,-51,28],[668,1057,1020,710,684,745,799,302,326,925,32,930,927,1163]),
  (scl [49,81,-242,-243],[739,667,691,1169,883,31,1159,941,678,1108,709,1170,36,220,809,812,327,822,1113,658,840,1172,30,891,923,103,107,52,61,35,721,1174,881,1173,925,750,292,833,1128,705,88,934,1059,40,926]),
  (scl [81,-242,-243],[1159,883,884,1175,683,995,674,675,678,811,36,358,905,1162,796,735,736,899,6]),
  (scl [-242,-243],[1159,1176,838,1047,36,1130,682,941,678]),
  (scl [-40,127,-51,-243],[739,667,690,678,682,1047,1122,31,1108,709,658,1113,157,293,307,800,347,30,33,62]),
  (scl [70,231,-226,40,-237,-228,49,-51],[691,812,840,822,327,809,220,745,1131,750,292,833,1171,705,891,923,939,1128,1010,88,79,926,40,35,934]),
  (scl [-105,120,-51,242],[824,823,828,901,41]),
  (scl [-226,127,-51,-243],[1177,678,682,1047,935,1180,1178,1122,31,1108,709,683,658,1113,822,327,812,809,62,74,1179,291,925,1173,1174,51,40,926,752,1010,1014,1013,574,255,16]),
  (scl [127,-51,-243],[739,667,691,690,658,1113,822,327,812,809,220,1177,678,1108,683,682,709,31,1047,935,1122,1178,1180,1181,30,704,727,728,695,806,1017,1171,34,989,981,749,1032,1010,926,40,120,114,35,33,889,990,1003,1006,757,1060,959,986,26]),
  (scl [-51,-243],[739,667,841,812,327,840,1182,794,795,810,816,941,580,710,708,1114,725,1119,1129,855,856,883,1126,30,890,891,923,924,351,913,914,915,916,735,1127,945,320,925,1131,1041,1040,1128,1042,101,39,1037,1038,1039,14]),
  (scl [42,41,-226,40,-127,-243],[1183,534,31,941,300,816,1131,70,36,1162]),
  (scl [-105,-42,120,-127,242],[810,586,1079,858,1078,902,903,41]),
  (scl [-42,-226,-127,-243],[1183,534,1047,935,31,810,1177,358,858,586,1106,1107,1152,36,1078,1079,897,85,1185,40,779,782,41]),
  (scl [-41,120,-127,242],[794,710,674,795,708,941,810,745,351,1153,722,676,1078,11,21,2,1077,1080,741,41,898,1079]),
  (scl [-127,-243],[739,667,1183,1177,794,795,810,941,534,710,708,31,1047,674,935,1187,546,30,1186,1184,735,736,6,12,22,664,899,900,904,1115,36,656,1079,1078,87,897,40,902,903,41]),
  (scl [81,-40,-243],[667,739,690,907,1188,1108,709,800,293,307,908,347,33,157,30,678,683,1183,883,31,62,1150,1161,78,36]),
  (scl [-40,-243],[739,667,690,691,1188,1108,709,678,683,1183,157,293,307,800,347,907,908,30,33,1189,838,1047,36,805,98,35,870,871,1030,759,1008,876,877,878,17]),
  (scl [-230,-81,-226,-243],[691,1188,1047,805,1183,838,36,1190,678,683,98,95,35,299,1030,1123,1142,890,925,987,861,745,750,1131]),
  (scl [-48,230,-81,37],[690,1047,720,827,871,554,1030,1123,1003,1028,1142,890,33,987]),
  (scl [-29,33,24,230,-21,37],[690,718,705,845,851,852,33]),
  (scl [35,36,33,24,230,-21,37],[690,718,705,1002,33,1003]),
  (scl [-35,29,24,71,235,229,230,-21,127],[1108,709,678,203,204,970,1139,847]),
  (scl [33,24,71,235,229,230,-21,127],[705,755,840,1108,709,925,1193,1195,1194,968,846,853,953,1128]),
  (scl [16,235,229,238,230,-21,127],[1108,709,678,890,891,1140,1196,693,294,295,1142,1021,1139]),
  (scl [-81,-226,-243],[1190,1188,1108,709,678,683,1183,838,1047,36,1191,1192,1124,106,92,105,1197,704,1137,1146,753,758,410,752,1010,4,942])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-16,-232,230,-226,-243],[1183,1198,883,31,78,36,1117,661,660,1052,358,353,282,740,66,1190,1188,1108,709,678,806,1173,833,1069,1167,40,38,82]),
  (scl [41,235,69,71,66,36,35,42,43,231,230,-243],[731,848,840,1190,938,1188,1108,709,881,1173,925,292,37]),
  (scl [69,-232,230,-226,-243],[668,1199,891,1183,1198,883,31,78,36,1095,787,1117,661,660,1093,1052,906,358,353,282,740,66,1190,1188,678,710,1167,38,47,79,82,40,789,1200,684,799,302,326,32]),
  (scl [-232,230,-226,-243],[1198,883,31,1190,1183,78,66,36,353,358,1201,290,833,803,34]),
  (scl [-43,232,49],[691,201,299,35]),
  (scl [71,-75,69,64,-34,70,67,235],[705,1128,939,1058]),
  (scl [-47,70,-45,67,235],[750,705,833,292,721,1204,891,1070,700,701,702,703,689,318,933,8]),
  (scl [-66,-48,-24],[892,893,894,895,896,887,888,27]),
  (scl [41,42,235,231,232,-243],[691,840,1188,678,683,1203,1190,881,1131,925,750,292,833,705,1205,35,230,891,1128,1206]),
  (scl [-29,240,232,97,-243],[691,1188,678,683,1183,885,929,931,35,784,909,932,814,40]),
  (scl [-41,24,29,229,28],[668,710,743,799,302,326,821,32]),
  (scl [-30,-48,-42],[859,860,862,863,864,865,867,18]),
  (scl [24,29,229,231,232,230,-243],[690,691,1188,678,683,1203,1190,1108,709,705,718,750,1209,881,1131,303,304,305,33,35,1003,1210]),
  (scl [230,-226,-243],[691,1198,883,884,31,1188,678,683,1183,1202,1150,1121,74,36,87,50,84,1208,1211,684,1023,1207,1032,305,861,35]),
  (scl [-226,-243],[1190,1188,678,683,1183,1198,883,31,1212,62,1152,1150,78,66,36,282,353,38,1167,1165,290,833,34]),
  (scl [-45,-80,-16],[750,1070,705,700,702,701,703,689,15,771]),
  (scl [-153,-50,242],[838,935,769,768,1091,1092,41]),
  (scl [45,-240,-50,-228,42,-243],[667,739,690,1213,30,1177,1215,889,1188,678,683,1121,661,660,353,806,695,727,1190,1108,709,989,1131,981,112,1032,33]),
  (scl [-45,-74,-16],[750,1070,705,700,702,701,703,689,15,746]),
  (scl [-50,-228,42,-243],[667,739,690,1188,678,1213,30,680,806,695,727,1190,1108,709,683,1177,740,282,353,838,905,1052,660,661,1117,1121,796,1215,889,1217,989,1131,1216,981,40,1032,1071,33,38,111]),
  (scl [-231,39,34,80,-233,-228,-243],[667,739,690,1188,678,683,1213,30,727,981,1032,1025,1146,1047,695,1108,709,123,1150,38,110,1068,1083,33]),
  (scl [-43,81,80,-233,-228,-243],[667,739,1213,30,1188,678,683,1203,1064,126,38]),
  (scl [45,-228,42,-243],[667,739,1218,898,796,770,1183,36,1188,1213,30,806,727,1190,678,683,1177,989,981,1032,1025,1146,1047,935,1220,1131,123,1219,38,889,1006,990,762,763,1081,1082,41]),
  (scl [-228,42,-243],[667,739,691,1213,30,230,840,1188,678,683,1183,1218,898,36,796,770,1221,750,958,1070,705,700,702,701,703,1047,318,689,8,24,772,933,38,35,126]),
  (scl [42,-243],[667,739,1213,30,1188,678,683,1183,840,1222,31,213,712,36,1025,1146]),
  (scl [-21,-243],[667,739,1223,866,1213,30,704,883,808,944,998,999,751,942,943,4]),
  (scl [-243],[739,667,691,690,668,1183,1188,678,1108,683,710,709,1213,30,727,695,1223,303,304,305,321,346,358,866,1106,1084,36,1224,31,884,1047,756,875,1152,1010,689,1032,126,700,35,1210,1003,1004,33,108,116,32,869,868,40]),
  (scl [150,21,-42,-228,-16],[1053,690,691,668,866,884,756,1010,700,727,1047,875,1032,689,1152,785,706,1061,826,672,839,744,546,881,219,358,36,1084,1106,346,321,305,304,303,704,1011,979,986,1006,33,115,108,116,35,32,869,868,40])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-150,-42,-16],[786,886,411,887,888,1085,18]),
  (scl [-42,-228,-16],[704,866,1227,1226,883,808,944,998,999,751,942,943,4]),
  (scl [-49,-21,-16],[683,995,1119]),
  (scl [-21,67,-16],[213,712,1025,1229,941,1146,678,36,682]),
  (scl [-51,38,49,-228,-16],[691,690,1023,705,750,1025,1007,941,1108,709,806,695,1228,840,1230,1047,935,230,728,727,704,157,809,327,822,1113,658,1122,926,1131,1172,1180,40,120,114,35,33,1003,889,1006,990,986,757,1060,959,26]),
  (scl [-242,-231,-232,105,103,43,79,102,127,-228,-16],[1228,840,1230,1047,157,1168,121,38]),
  (scl [38,49,233,-228,-16],[690,941,1108,709,678,680,806,695,1228,840,1230,1047,157,1023,705,750,1231,36,740,282,353,1052,660,661,1117,1121,1131,1232,1215,889,33,111,112,38,40,1071]),
  (scl [-38,233,-16],[727,718,1032,715,716,711,714,717,689,981,8,15,1056,746,36,796,905]),
  (scl [233,-228,-16],[1228,840,1230,884,1234,1233,683,674,675,1120]),
  (scl [-49,-228,-16],[1225,1235,1228,840,1230,1047,935,683,995,546,674,675,678,672,676,677,729,1187,1,5,2,11,1155,738,1066,741,1067,127,737,656,1048,897,40,1049,1050,1073,1074,1075,42]),
  (scl [-34,-105,97,-16],[704,705,318,689,988,756,761]),
  (scl [-105,-237,-228,-16],[691,1236,941,678,1017,680,806,1235,1228,840,1230,1047,935,884,230,157,828,901,1051,721,35,117,125,1237,750,34,1088,1089,41,1076]),
  (scl [-232,242,34,-237,-228,-16],[668,981,318,750,1238,1236,941,678,1017,710,806,1235,1228,840,1230,1047,935,157,117,124,109,34,669,719,984,1086,1087,1088,1089,40,1076,783,1005,41,481,32,960,961,962,964,965,966,1090,28]),
  (scl [232,34,-237,-228,-16],[691,690,727,981,1032,750,1236,941,1108,709,806,695,1235,1228,230,728,704,157,1203,35,1131,306,654,113,33,1003,889,1006,990,986,757,1060,959,26]),
  (scl [34,-237,-228,-16],[1235,1240,125,1239]),
  (scl [-119,240,104,-140,-136,-139,105,-16],[1225,781,615,40,773,774,775,777,778,42]),
  (scl [-102,-140,-136,-139],[1225,773,774,775,776,777,778,42]),
  (scl [-237,148,-228,-16],[691,1236,1235,1228,840,1230,1047,935,230,1238,1241,705,700,702,703,1056,318,689,933,784,35,125,124,1242,1243,40,779,780,782,41]),
  (scl [-34,-79,-16],[699,705,700,702,701,703,758,689,24,772]),
  (scl [237,80,-228,-16],[690,1236,941,1108,709,806,695,1235,1228,840,1230,1047,935,727,157,1150,38,762,763,1064,1068,1083,1245,750,981,1131,1032,119,110,33,889,1006,990,1081,1082,41]),
  (scl [-237,-228,-16],[1241,1244,699,705,700,702,701,703,758,689,8]),
  (scl [-228,-16],[157,1228,840,1230,1047,1235,1236,941,678,806,680,1247,1150,1246,766,767,1072,996,1071,1214,984,40,1131,118]),
  (scl [-16],[704,1248,31,883,1230,840,1001,808,944,807,999,751,942,943,4]),
  (scl [226],[1249,667,739,30]),
  (scl [-91],[1249,890]),
  (scl [-71],[1249,891]),
  (scl [-92],[1251,945]),
  (scl [-231,-21],[691,1225,1251,1250,1252,213,1034,1035,1036,879,1046,42,1033,678,682,36,880,1030,683,805,35,1045,955,99,90,93,1196])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [40,-21],[691,1225,731,1252,848,1250,841,1251,1253,1254,1034,1035,1036,879,1046,42,1045,705,755,840,213,1033,678,682,36,955,925,745,801,750,880,1030,683,805,35,1108,709,856,855,938,34,723,287,857,952,956,984,37,969,96,104,791,1004,954,1194,1041,991,992,993,994,39]),
  (scl [-21],[1251,1225,691,668,690,1250,213,1034,1035,1036,1046,879,42,880,955,1033,1045,1030,678,1108,805,705,718,683,710,682,709,35,36,1255,289,798,804,347,907,908,1022,1109,32,33,89]),
  (scl [228],[1256,31]),
  (scl [-97],[1256,884]),
  (scl [-81],[1256,1047]),
  (scl [-120],[1259,935]),
  (scl [-29,-79,242],[1260,763,762,929,931,765,764,41]),
  (scl [-31,66,70,235,67],[1252,846,953,1128]),
  (scl [-30,66,70,65,235,67],[731,1252,848,788,817,37]),
  (scl [70,24,40,235,231,229,242,237],[1259,668,705,750,938,1152,840,745,1131,669,719,300,815,857,941,796,678,770,710,38,1261,1262,1263,1003,32,1004]),
  (scl [24,40,237,235,231,229,242],[1259,1252,1264,925,881,1031,1209,873,928,929,931,882,927,1261,25,38,251]),
  (scl [-66,237],[1259,843,844,38]),
  (scl [-232,24,40,235,-233,237],[1257,1250,77,46,63,1265]),
  (scl [69,-79,70,235,-233,237],[1252,1259,1266,1152,840,726,1128,797,1267,1150,683,995,674,675,678,577,937,23,1116]),
  (scl [40,-69,235,-233,237],[1259,792,1149,1267,995,1150]),
  (scl [-79,70,237,235,-233],[1259,1250,1257,1268,1269,1151,55,1150,683,995,674,675,678,914,904,736,12]),
  (scl [70,235,-233,237],[1252,1259,1225,1266,1152,840,1270,38,770,796,898,1161,1269,1128,797,917,918,919,921,1267,1150,995,922,920,42]),
  (scl [235,-233,237],[1259,1249,1271,747,925,685,307,881,1267,351,1150]),
  (scl [-233,237],[1257,1250,1249,1259,1152,1272,67,75,1150,683,297,300,995,351,674,675,678,1131,735,736,1161,12,656,904,38]),
  (scl [-170,-127,-50],[1225,634,635,1097,637,1098,1099,42]),
  (scl [83,82,238,89,90,86,87,-50],[841,1251,1253,638,1095,1042,39]),
  (scl [-49,-235,237],[1259,1249,1257,1250,1122,1273,36,905,796,790,1161,353,1152,683,297,995,351,674,675,678,912,1131,1096,1000,913,916,72,1274,1037,1275,1040,1118,1094,13]),
  (scl [-235,237],[1259,1257,1251,1250,1122,1273,36,282,38,1161,353,1152,840,1276,941,1150,678,64,1165,881,1131,925,750,292,829,830,833,849,850,705,1166]),
  (scl [-45,70,237],[1259,731,1252,848,1277,1122,1273,36,1161,938,1266,1152,840,292,833,37]),
  (scl [127,237],[1259,1250,1257,690,1252,1277,1122,1273,36,1161,938,282,38,661,660,353,1266,1152,840,678,1108,683,709,1150,1165,881,925,1263,1003,1278,989,1131,53,33,713,350,793,1128]),
  (scl [237],[1259,1252,1225,1152,1122,840,1266,1273,36,1161,1277,1279,810,940,1149,925,1128,917,918,919,921,922,920,42]),
  (scl [-50,-64,232],[1225,1121,917,918,919,921,995,922,920,42]),
  (scl [-64,34,33,-231],[1250,1257,1280,1256,690,65,54,68,793,831,713,1281,36,1113,658,580,33,1108,709])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-66,233],[1249,787,923,1095,36]),
  (scl [34,67,33,40,-231,235],[1250,1280,1257,1252,690,925,938,68,1283,1263,1003,65,54,1282,1128,350,1149,709,995,1121,36,1113,658,33]),
  (scl [67,33,40,-231,235],[1250,1280,1257,731,1252,848,925,938,68,1283,1284,699,820,793,37]),
  (scl [-42,233],[812,358,36]),
  (scl [-33,-231],[1250,1257,1280,1252,1249,45,65,68,881,1031,351,1174,1121,36]),
  (scl [-231,235],[1280,1257,1250,690,1258,68,54,1286,840,1287,1285,726,293,800,347,907,908,33,709,679,1026,1108,914,674,811,736,36,6,664]),
  (scl [-28,-40,-74],[726,673,674,675,678,914,736,899,6]),
  (scl [-40,33,-50],[690,1280,1257,1250,905,796,661,660,293,800,347,1289,679,683,709,1121,33,56]),
  (scl [33,-50,67,235],[1252,1095,787,353,839,1288,925,745,1290,1131,292,833,1128]),
  (scl [-50,67,235],[1252,1251,1249,1280,1257,1250,668,740,906,1052,1093,1117,1291,164,165,294,296,881,1031,692,351,1121,82,47,40,32,789]),
  (scl [-232,-33,50],[1252,1280,1257,1250,1031,881,76,47,36,1174]),
  (scl [229,-33,50],[1252,1251,1249,668,1258,691,1280,1257,1250,1293,881,351,803,692,1031,590,296,295,294,165,164,32,1174,885,929,931,36,35,784,85,814,1062,932,40]),
  (scl [-33,50],[1280,1257,1250,1260,694,1294,52,50,51,36,809,822,1180,40,926,752,1010,1014,1013,574,255,16]),
  (scl [-229,67,235],[1280,1257,1250,1256,691,1292,1295,925,745,839,1288,50,44,47,36,220,327,1113,658,580,678,1108,683,709,35,1173,1205]),
  (scl [233,67,235],[1256,668,690,1280,1257,1250,691,1225,1296,1292,1295,925,1288,1283,36,1262,220,1020,1057,1113,658,580,678,1108,683,710,709,1179,726,289,293,800,804,314,347,1111,1112,579,1110,32,33,877,929,56,35,910,911,42]),
  (scl [-47,28,67,235],[1280,1250,1257,1297,76,683,1203,679,709,58,1292,1295,925,745,839,1288,306,654,1205,1173]),
  (scl [28,67,235],[1250,1257,1280,691,731,1252,848,1297,58,76,1292,1295,925,745,839,1288,679,683,709,1203,1298,35,827,554,1173,750,292,833,599,705,37,1206]),
  (scl [67,235],[1280,1257,1250,1260,1288,839,1292,898,796,770,1295,925,745,1297,86,85,1299,673,674,675,678,724,1079,941,897,300,1131,735,736,12,22,1115,900,904,40,1078,902,903,41]),
  (scl [-67],[1251,1280,1257,1250,691,1260,278,279,840,721,858,1106,1107,861,1286,76,86,85,35,683,995,678,1079,1185,897,1078,40,779,782,41]),
  (scl [-42],[1301,839]),
  (scl [235],[1301,1300]),
  (scl [-232],[1303,1250,1257,1280,79]),
  (scl [-233],[1303,1280,1250,1257,84]),
  (scl [-231],[1303,1250,1280,1257,71]),
  (scl [-230],[1303,1250,1257,1280,60]),
  (scl [-28,70],[1258,1305,1306,1302,745,694,673,678,724,811,941,36,300,1290,1131]),
  (scl [70],[1304,1305,1280,1257,1250,1302,1307,1306,745,1308,679,683,709,1121,1203,36,1113,658,1179,1173,732,599]),
  (scl [33],[1309,925])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [41],[1310,881]),
  (scl [50],[1310,1295]),
  (scl [-49],[1311,1249,351]),
  ([],[1313,1312,1304,1121])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L1111
namespace FLTrial.K9L1111
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,3,4,5,6,7,8] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨132,-1⟩,⟨133,-1⟩],
  .ray [0,1,2,3,4,5,6,7,9] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨132,-1⟩,⟨134,-1⟩],
  .ray [0,1,2,3,4,5,7,8,9] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨134,-1⟩],
  .ray [0,1,3,4,5,6,7,8,9] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨134,-1⟩],
  .ray [0,1,2,3,4,5,6,7,10] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨132,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,4,5,7,8,10] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,4,5,8,9,10] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,3,4,5,6,7,8,10] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨148,-1⟩],
  .ray [0,1,3,4,5,6,8,9,10] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,4,5,6,7,8,9,10] [⟨154,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,4,5,6,7,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨132,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,5,7,8,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,5,8,9,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,5,9,10,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,4,5,6,7,8,11] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,4,5,6,8,9,11] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨168,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .ray [0,1,3,4,5,6,9,10,11] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,4,5,6,7,8,9,11] [⟨154,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,4,5,6,7,9,10,11] [⟨154,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,5,6,7,8,9,10,11] [⟨174,-1⟩,⟨171,-1⟩,⟨172,-1⟩,⟨173,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,5,6,7,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨132,-1⟩,⟨194,-1⟩],
  .ray [0,1,2,3,4,5,7,8,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨194,-1⟩],
  .ray [0,1,2,3,4,5,8,9,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨194,-1⟩],
  .ray [0,1,3,4,5,6,7,8,12] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨194,-1⟩],
  .ray [0,1,3,4,5,6,8,9,12] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨194,-1⟩],
  .ray [0,1,4,5,6,7,8,9,12] [⟨154,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨194,-1⟩],
  .ray [0,1,4,5,6,7,9,10,12] [⟨154,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨194,-1⟩],
  .ray [0,1,5,6,7,8,9,10,12] [⟨174,-1⟩,⟨171,-1⟩,⟨172,-1⟩,⟨173,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨194,-1⟩],
  .ray [0,1,6,7,8,9,10,11,12] [⟨196,-1⟩,⟨197,-1⟩,⟨198,-1⟩,⟨199,-1⟩,⟨200,-1⟩,⟨195,-1⟩,⟨194,-1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [3,5,6,7,9],
  .capacity [3,5,6,7,14],
  .capacity [3,5,6,8,14],
  .capacity [3,5,6,9,10],
  .capacity [3,5,6,9,14],
  .capacity [3,5,6,9,15]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [3,5,6,9,17],
  .capacity [3,5,6,10,14],
  .capacity [3,5,6,14,17],
  .capacity [3,5,6,14,19],
  .capacity [3,5,7,8,9],
  .capacity [3,5,7,8,14],
  .capacity [3,5,7,9,10],
  .capacity [3,5,7,9,14],
  .capacity [3,5,7,9,17],
  .capacity [3,5,7,10,14],
  .capacity [3,5,7,10,19],
  .capacity [3,5,7,12,14],
  .capacity [3,5,7,14,19],
  .capacity [3,5,7,14,20],
  .capacity [3,5,8,9,10],
  .capacity [3,5,8,9,12]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [3,5,8,9,14],
  .capacity [3,5,8,9,20],
  .capacity [3,5,8,10,12],
  .capacity [3,5,8,10,14],
  .capacity [3,5,8,10,19],
  .capacity [3,5,8,10,20],
  .capacity [3,5,8,12,14],
  .capacity [3,5,8,12,15],
  .capacity [3,5,8,12,20],
  .capacity [3,5,8,14,20],
  .capacity [3,5,9,10,12],
  .capacity [3,5,9,10,14],
  .capacity [3,5,9,10,19],
  .capacity [3,5,9,10,20],
  .capacity [3,5,9,12,14],
  .capacity [3,5,9,12,15]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [3,5,9,12,17],
  .capacity [3,5,9,14,17],
  .capacity [3,5,9,14,19],
  .capacity [3,5,10,12,14],
  .capacity [3,5,10,14,17],
  .capacity [3,5,10,14,19],
  .capacity [3,5,10,17,20],
  .capacity [3,5,12,14,17],
  .capacity [3,6,7,9,10],
  .capacity [3,6,8,9,10],
  .capacity [3,6,9,10,19],
  .capacity [3,6,9,10,20],
  .capacity [3,7,8,9,10],
  .capacity [3,7,8,10,19],
  .capacity [3,7,8,10,20],
  .capacity [3,7,9,10,12]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [3,7,9,10,19],
  .capacity [3,7,9,10,20],
  .capacity [3,8,9,10,12],
  .capacity [3,8,9,10,19],
  .capacity [3,8,12,15,20],
  .capacity [3,8,12,19,20],
  .capacity [3,8,14,19,20],
  .capacity [3,9,10,12,15],
  .capacity [3,9,10,12,20],
  .capacity [3,9,10,15,20],
  .capacity [3,9,14,19,20],
  .capacity [5,6,7,10,14],
  .capacity [5,6,9,10,14],
  .capacity [5,7,8,9,10],
  .capacity [5,7,8,9,14],
  .capacity [5,7,8,9,17]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [5,7,8,10,14],
  .capacity [5,7,8,14,17],
  .capacity [5,7,9,10,14],
  .capacity [5,7,10,14,17],
  .capacity [5,8,9,10,14],
  .capacity [5,8,9,10,17],
  .capacity [5,8,9,10,19],
  .capacity [5,8,9,14,17],
  .capacity [5,8,9,14,19],
  .capacity [5,8,9,17,19],
  .capacity [5,8,10,14,20],
  .capacity [5,9,10,14,17],
  .capacity [5,9,10,14,19],
  .capacity [5,9,10,14,20],
  .capacity [5,10,14,17,19],
  .capacity [5,10,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [6,7,8,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource5 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource6 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource7 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource8 s hm)
noncomputable def units : List Lit := scl [1,7,12,19]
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

end FLTrial.K9L1111

namespace FLTrial.K9RefinedL00101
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
  scl [-141,-142,-143,-158,-157,-156,-155],
  scl [-141,-142,-143,-158,-157,-156,-175],
  scl [-141,-142,-143,-158,-157,-156,-201],
  scl [-141,-142,-143,-158,-177,-176,-201],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [240,102,103,104,105],
  scl [241,106,107,108,109,110,111,112,113,114,115]
]
noncomputable def baseTableC1 : List Clause := [
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-223,-224,-226,-227,-228],
  scl [-223,-224,-226,-227,-233],
  scl [-223,-224,-226,-228,-230],
  scl [-223,-224,-226,-228,-231],
  scl [-223,-224,-226,-228,-232],
  scl [-223,-224,-226,-228,-233],
  scl [-223,-224,-226,-228,-242],
  scl [-223,-224,-227,-228,-230],
  scl [-223,-224,-227,-228,-231],
  scl [-223,-224,-227,-228,-232],
  scl [-223,-224,-227,-228,-233],
  scl [-223,-224,-227,-228,-234],
  scl [-223,-224,-227,-228,-235],
  scl [-223,-224,-227,-228,-236],
  scl [-223,-224,-227,-228,-237],
  scl [-223,-224,-227,-228,-238],
  scl [-223,-224,-227,-228,-241],
  scl [-223,-224,-227,-228,-243]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-224,-227,-230,-233],
  scl [-223,-224,-227,-231,-233],
  scl [-223,-224,-227,-232,-233],
  scl [-223,-224,-227,-233,-234],
  scl [-223,-224,-227,-233,-235],
  scl [-223,-224,-227,-233,-236],
  scl [-223,-224,-227,-233,-237],
  scl [-223,-224,-227,-233,-240],
  scl [-223,-224,-228,-230,-232],
  scl [-223,-224,-228,-230,-233],
  scl [-223,-224,-228,-230,-242],
  scl [-223,-224,-228,-231,-232],
  scl [-223,-224,-228,-231,-233],
  scl [-223,-224,-228,-232,-233],
  scl [-223,-224,-228,-232,-234],
  scl [-223,-224,-228,-232,-236],
  scl [-223,-224,-228,-232,-237],
  scl [-223,-224,-228,-232,-242],
  scl [-223,-224,-228,-233,-237],
  scl [-223,-224,-228,-233,-242]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-224,-228,-233,-243],
  scl [-223,-224,-228,-235,-237],
  scl [-223,-224,-228,-236,-237],
  scl [-223,-224,-228,-237,-242],
  scl [-223,-224,-237,-242,-243],
  scl [-224,-226,-227,-228,-233],
  scl [-224,-226,-227,-228,-237],
  scl [-224,-226,-227,-228,-242],
  scl [-224,-226,-227,-230,-233],
  scl [-224,-226,-227,-231,-233],
  scl [-224,-226,-227,-232,-233],
  scl [-224,-226,-227,-233,-236],
  scl [-224,-226,-227,-233,-237],
  scl [-224,-226,-227,-233,-243],
  scl [-224,-226,-228,-230,-233],
  scl [-224,-226,-228,-230,-242],
  scl [-224,-226,-228,-231,-242],
  scl [-224,-226,-228,-232,-233],
  scl [-224,-226,-228,-232,-242],
  scl [-224,-226,-228,-232,-243]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-224,-226,-228,-233,-237],
  scl [-224,-226,-228,-233,-240],
  scl [-224,-226,-228,-233,-242],
  scl [-224,-226,-228,-237,-242],
  scl [-224,-226,-228,-242,-243],
  scl [-224,-226,-230,-233,-243],
  scl [-224,-226,-232,-233,-243],
  scl [-224,-226,-233,-240,-243],
  scl [-224,-227,-228,-230,-233],
  scl [-224,-227,-228,-230,-237],
  scl [-224,-227,-228,-230,-242],
  scl [-224,-227,-228,-230,-243],
  scl [-224,-227,-228,-231,-233],
  scl [-224,-227,-228,-231,-237],
  scl [-224,-227,-228,-231,-242],
  scl [-224,-227,-228,-231,-243],
  scl [-224,-227,-228,-232,-233],
  scl [-224,-227,-228,-232,-237],
  scl [-224,-227,-228,-232,-242],
  scl [-224,-227,-228,-233,-236]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-224,-227,-228,-233,-237],
  scl [-224,-227,-228,-233,-240],
  scl [-224,-227,-228,-233,-242],
  scl [-224,-227,-228,-233,-243],
  scl [-224,-227,-228,-236,-242],
  scl [-224,-227,-228,-237,-242],
  scl [-224,-227,-228,-237,-243],
  scl [-224,-227,-230,-231,-233],
  scl [-224,-227,-230,-232,-233],
  scl [-224,-227,-230,-233,-236],
  scl [-224,-227,-230,-233,-243],
  scl [-224,-227,-231,-232,-233],
  scl [-224,-227,-232,-233,-243],
  scl [-224,-227,-232,-242,-243],
  scl [-224,-227,-233,-237,-243],
  scl [-224,-227,-233,-240,-243],
  scl [-224,-227,-233,-242,-243],
  scl [-224,-227,-237,-242,-243],
  scl [-224,-228,-230,-232,-233],
  scl [-224,-228,-230,-232,-242]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-228,-230,-233,-237],
  scl [-224,-228,-230,-233,-240],
  scl [-224,-228,-230,-233,-242],
  scl [-224,-228,-230,-237,-242],
  scl [-224,-228,-230,-242,-243],
  scl [-224,-228,-231,-233,-237],
  scl [-224,-228,-231,-237,-242],
  scl [-224,-228,-231,-242,-243],
  scl [-224,-228,-232,-233,-237],
  scl [-224,-228,-232,-233,-242],
  scl [-224,-228,-232,-237,-242],
  scl [-224,-228,-233,-237,-240],
  scl [-224,-228,-233,-237,-242],
  scl [-224,-228,-233,-237,-243],
  scl [-1],
  scl [-7],
  scl [12],
  scl [-19],
  scl [28]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [12,8], ⟨0, 0, [(8,-1),(12,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [32,12], ⟨0, 0, [(12,-1),(32,1)]⟩),
  (scl [33,16,12,-127], ⟨127, 1, [(12,1),(16,1),(33,-1)]⟩),
  (scl [-7,37,28,12], ⟨7, 1, [(12,1),(28,-1),(37,1)]⟩),
  (scl [12,9], ⟨0, 0, [(9,-1),(12,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [41,36,12], ⟨0, 0, [(36,1),(41,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [49,36,16,12], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [46,36,16,12], ⟨0, 0, [(36,1),(46,1)]⟩),
  (scl [49,35,16,12], ⟨0, 0, [(16,1),(35,-1),(49,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [75,55,16,12], ⟨0, 0, [(12,1),(55,-1),(75,-1)]⟩),
  (scl [57,68,12], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [78,55,50,16,12], ⟨0, 0, [(50,1),(55,-1),(78,-1)]⟩),
  (scl [60,70,12], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [72,63,12], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [63,78,16,12], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [45,12,-34], ⟨34, 1, [(12,1),(45,-1)]⟩),
  (scl [81,-60,48,45,16,12], ⟨60, 1, [(12,-1),(16,1),(45,2),(48,-1),(81,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [81,-1,48,45,16], ⟨1, 1, [(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [21,16,-126], ⟨126, 1, [(16,1),(21,-1)]⟩),
  (scl [60,66,21,12], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [75,62,41,21,16,12], ⟨0, 0, [(16,2),(21,-1),(41,-1),(62,1),(75,-1)]⟩),
  (scl [76,63,21,16,12], ⟨0, 0, [(16,1),(21,-1),(63,1),(76,-1)]⟩),
  (scl [42,21,12,-34], ⟨34, 1, [(12,1),(21,-1),(42,1)]⟩),
  (scl [77,55,16,12], ⟨0, 0, [(16,1),(55,-1),(77,-1)]⟩),
  (scl [70,56,12], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [72,57,12], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [80,55,16,12], ⟨0, 0, [(12,1),(55,-1),(80,-1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [56,81,41,12], ⟨0, 0, [(41,1),(56,1),(81,-1)]⟩),
  (scl [52,12], ⟨0, 0, [(12,-1),(52,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [72,62,17,12], ⟨0, 0, [(12,1),(17,-1),(62,1),(72,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [71,56,42,17,12], ⟨0, 0, [(12,1),(17,-2),(42,1),(56,1),(71,-1)]⟩),
  (scl [74,55,12], ⟨0, 0, [(55,-1),(74,1)]⟩),
  (scl [75,55,12], ⟨0, 0, [(12,1),(55,-1),(75,-1)]⟩),
  (scl [74,56,12], ⟨0, 0, [(56,1),(74,1)]⟩),
  (scl [60,64,12], ⟨0, 0, [(60,1),(64,1)]⟩),
  (scl [60,73,12], ⟨0, 0, [(60,1),(73,1)]⟩),
  (scl [60,77,12], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [63,78,12], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [75,63,42,17,12], ⟨0, 0, [(12,1),(42,-1),(63,1),(75,-1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩),
  (scl [62,66,50,17,12], ⟨0, 0, [(12,1),(17,-1),(50,-1),(62,1),(66,1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [67,78,50], ⟨0, 0, [(50,1),(67,1),(78,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [51,56,78,12], ⟨0, 0, [(51,-1),(56,1),(78,-1)]⟩),
  (scl [51,78,55,12], ⟨0, 0, [(12,1),(51,-1),(55,-1),(78,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [56,78,50,12], ⟨0, 0, [(50,1),(56,1),(78,-1)]⟩),
  (scl [75,63,50,12], ⟨0, 0, [(12,1),(50,-1),(63,1),(75,-1)]⟩),
  (scl [75,63,51,12], ⟨0, 0, [(51,1),(63,1),(75,-1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [127,12,-37], ⟨37, 1, [(12,-1),(127,1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [12,11], ⟨0, 0, [(11,-1),(12,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [54,34], ⟨0, 0, [(34,-1),(54,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [51,55,-61,17], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩),
  (scl [60,39], ⟨0, 0, [(39,1),(60,-1)]⟩),
  (scl [68,81,17], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [57,81,17], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [51,66,17], ⟨0, 0, [(17,-1),(51,1),(66,1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [41,18], ⟨0, 0, [(18,-1),(41,1)]⟩),
  (scl [12,10], ⟨0, 0, [(10,-1),(12,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [18,6], ⟨0, 0, [(6,-1),(18,1)]⟩),
  (scl [55,36], ⟨0, 0, [(36,1),(55,1)]⟩),
  (scl [55,35], ⟨0, 0, [(35,-1),(55,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [2,28,-142], ⟨142, 1, [(2,1),(28,1)]⟩),
  (scl [97,2,18], ⟨0, 0, [(2,1),(18,-1),(97,-1)]⟩),
  (scl [51,78,142,18], ⟨0, 0, [(18,-1),(51,-1),(78,-1),(142,1)]⟩),
  (scl [44,35,12], ⟨0, 0, [(12,1),(35,-1),(44,-1)]⟩),
  (scl [2,35,23,18], ⟨0, 0, [(2,-1),(18,1),(23,1),(35,-1)]⟩),
  (scl [66,18], ⟨0, 0, [(18,-1),(66,1)]⟩),
  (scl [4,12], ⟨0, 0, [(4,-1),(12,1)]⟩),
  (scl [3,12], ⟨0, 0, [(3,-1),(12,1)]⟩),
  (scl [5,12], ⟨0, 0, [(5,-1),(12,1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [47,45,21], ⟨0, 0, [(21,-1),(45,1),(47,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [56,78,33,21], ⟨0, 0, [(33,1),(56,1),(78,-1)]⟩),
  (scl [73,47,21], ⟨0, 0, [(47,-1),(73,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [77,47,21], ⟨0, 0, [(21,1),(47,-1),(77,-1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (scl [59,-61,42,20], ⟨61, 1, [(20,-1),(42,1),(59,1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (scl [53,33], ⟨0, 0, [(33,-1),(53,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [51,49,38,20,16], ⟨0, 0, [(16,1),(20,-1),(38,2),(49,-1),(51,-1)]⟩),
  (scl [51,126,49,20,16], ⟨0, 0, [(16,1),(20,-1),(126,-1)]⟩),
  (scl [62,78,49,33], ⟨0, 0, [(33,1),(49,1),(62,1),(78,-1)]⟩),
  (scl [60,78,33], ⟨0, 0, [(33,1),(60,1),(78,-1)]⟩),
  (scl [65,49,16], ⟨0, 0, [(16,-1),(49,1),(65,1)]⟩),
  (scl [54,-61,47,21,16], ⟨61, 1, [(16,1),(21,-1),(47,1),(54,-1)]⟩),
  (scl [47,34,21,16], ⟨0, 0, [(16,1),(21,-1),(34,-1),(47,1)]⟩),
  (scl [65,47,21,16], ⟨0, 0, [(16,-1),(21,1),(47,-1),(65,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [73,46], ⟨0, 0, [(46,-1),(73,1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [114,49,23], ⟨0, 0, [(23,1),(49,1),(114,-1)]⟩),
  (scl [81,86,41,28], ⟨0, 0, [(28,1),(41,1),(81,-1),(86,1)]⟩),
  (scl [81,84,41], ⟨0, 0, [(41,-1),(81,1),(84,1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [60,81,41,21], ⟨0, 0, [(21,-1),(41,1),(60,1),(81,-1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [81,2,21], ⟨0, 0, [(2,-1),(21,1),(81,1)]⟩),
  (scl [2,39,23], ⟨0, 0, [(2,-1),(23,1),(39,1)]⟩),
  (scl [116,42,2,17], ⟨0, 0, [(42,-1),(116,1)]⟩),
  (scl [117,42,2,17], ⟨0, 0, [(17,1),(42,-1),(117,-1)]⟩),
  (scl [17,6], ⟨0, 0, [(6,-1),(17,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [159,2,-127], ⟨127, 1, [(2,-1),(159,1)]⟩),
  (scl [93,41,28], ⟨0, 0, [(28,1),(41,1),(93,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [104,2,34,23,18], ⟨0, 0, [(2,1),(18,-1),(104,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,36,21], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [79,104,28], ⟨0, 0, [(28,1),(79,1),(104,1)]⟩),
  (scl [79,102,141,28], ⟨0, 0, [(79,-1),(102,1)]⟩),
  (scl [79,103,141,28], ⟨0, 0, [(28,1),(79,1),(103,1),(141,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [79,67,17], ⟨0, 0, [(17,-1),(67,1),(79,1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [80,67,17], ⟨0, 0, [(67,1),(80,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [141,142,23,21,17,-175], ⟨175, 1, [(17,2),(21,2),(23,2),(141,1),(142,2)]⟩),
  (scl [54,35], ⟨0, 0, [(35,-1),(54,1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [79,105,143,142], ⟨0, 0, [(79,2),(105,2),(142,1),(143,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [78,142,44,18], ⟨0, 0, [(18,-1),(44,-1),(78,-1),(142,1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [81,142,50], ⟨0, 0, [(50,1),(81,1),(142,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [60,91,23], ⟨0, 0, [(23,1),(60,1),(91,-1)]⟩),
  (scl [62,91,49,23], ⟨0, 0, [(23,1),(49,1),(62,1),(91,-1)]⟩),
  (scl [77,56,16,12], ⟨0, 0, [(56,1),(77,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [73,56,16,12], ⟨0, 0, [(56,1),(73,1)]⟩),
  (scl [60,69,12], ⟨0, 0, [(60,1),(69,-1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [48,44,20,17], ⟨0, 0, [(17,-1),(20,1),(44,-1),(48,1)]⟩),
  (scl [57,81,16,12], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [66,33,20,12], ⟨0, 0, [(12,1),(20,-1),(33,-1),(66,1)]⟩),
  (scl [62,65,49,12], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [121,51,49,23,20,16], ⟨0, 0, [(16,1),(20,-3),(23,1),(121,1)]⟩),
  (scl [116,51,49,28,20,12], ⟨0, 0, [(12,1),(20,-2),(116,1)]⟩),
  (scl [60,75,20,17,12], ⟨0, 0, [(12,1),(20,-1),(60,1),(75,-1)]⟩),
  (scl [28,12,-23], ⟨23, 1, [(12,1),(28,-1)]⟩),
  (scl [54,49,28,17,12,-157], ⟨157, 1, [(12,2),(17,2),(28,-1),(49,1),(54,-1)]⟩),
  (scl [54,-2,28,17,12], ⟨2, 1, [(12,1),(17,1),(28,-1),(54,-1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [60,76,51,49,20,17,12], ⟨0, 0, [(12,1),(20,-1),(49,-1),(60,1),(76,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [58,-2,28,12], ⟨2, 1, [(12,1),(28,-1),(58,1)]⟩),
  (scl [51,49,2,20,-143], ⟨143, 1, [(2,2),(20,1),(49,1),(51,1)]⟩),
  (scl [49,2,20,17,12,-155], ⟨155, 1, [(2,1),(12,1),(17,1),(20,1),(49,1)]⟩),
  (scl [49,2,17,12,-157], ⟨157, 1, [(2,1),(12,1),(17,1),(49,1)]⟩),
  (scl [51,49,2,20,17,12,-156], ⟨156, 1, [(2,2),(12,2),(17,2),(20,1),(49,1),(51,1)]⟩),
  (scl [2,20,-97], ⟨97, 1, [(2,1),(20,-1)]⟩),
  (scl [51,49,2,20,12,-158], ⟨158, 1, [(2,2),(12,2),(20,1),(49,1),(51,1)]⟩),
  (scl [51,53,20,17,12], ⟨0, 0, [(12,-1),(17,-1),(20,1),(51,1),(53,1)]⟩),
  (scl [58,12,-142], ⟨142, 1, [(12,1),(58,1)]⟩),
  (scl [118,142,49,20,12], ⟨0, 0, [(12,1),(20,-1),(118,-1)]⟩),
  (scl [116,85,17,12], ⟨0, 0, [(12,1),(17,-2),(85,1),(116,1)]⟩),
  (scl [51,117,49,28,20,12], ⟨0, 0, [(12,1),(20,-1),(117,-1)]⟩),
  (scl [60,71,49,12], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [116,157,142,28,20,17,12], ⟨0, 0, [(12,1),(20,-1),(116,1),(142,-1)]⟩),
  (scl [157,2,33,12,-158], ⟨158, 1, [(2,1),(12,2),(33,-1),(157,1)]⟩),
  (scl [157,2,33,17,12,-156], ⟨156, 1, [(2,1),(12,2),(17,2),(33,-1),(157,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [157,2,33,-143], ⟨143, 1, [(2,1),(33,-1),(157,1)]⟩),
  (scl [157,2,33,-141], ⟨141, 1, [(2,-1),(33,-1),(157,1)]⟩),
  (scl [157,-49,2,17,12], ⟨49, 1, [(2,-1),(12,-1),(17,-1),(157,1)]⟩),
  (scl [142,36,17,12], ⟨0, 0, [(12,1),(36,1),(142,-1)]⟩),
  (scl [48,35,12], ⟨0, 0, [(12,1),(35,-1),(48,-1)]⟩),
  (scl [78,119,2,20,12], ⟨0, 0, [(12,1),(20,-1),(119,-1)]⟩),
  (scl [48,2,20,-159], ⟨159, 1, [(2,1),(20,1),(48,1)]⟩),
  (scl [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (scl [104,2,20], ⟨0, 0, [(2,1),(20,-1),(104,-1)]⟩),
  (scl [66,38,20,12], ⟨0, 0, [(12,1),(20,-2),(38,1),(66,1)]⟩),
  (scl [142,35,20,12], ⟨0, 0, [(12,1),(20,1),(35,-1),(142,-1)]⟩),
  (scl [142,38,12], ⟨0, 0, [(12,1),(38,1),(142,-1)]⟩),
  (scl [71,142,2,33,17,12,-156], ⟨156, 1, [(2,2),(12,3),(17,2),(33,-1),(71,-1),(142,1)]⟩),
  (scl [71,142,2,12,-157], ⟨157, 1, [(2,1),(12,1),(71,-1),(142,1)]⟩),
  (scl [142,-54,17,12], ⟨54, 1, [(12,1),(17,1),(142,-1)]⟩),
  (scl [-78,142,33,17,12], ⟨78, 1, [(12,-1),(17,-1),(33,1),(142,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [81,-71,20,17], ⟨71, 1, [(17,-1),(20,1),(81,1)]⟩),
  (scl [62,78,17,12], ⟨0, 0, [(12,1),(17,-1),(62,1),(78,-1)]⟩),
  (scl [59,78,49,33,17,12], ⟨0, 0, [(17,-1),(33,1),(59,1),(78,-1)]⟩),
  (scl [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (scl [120,20,12], ⟨0, 0, [(12,1),(20,-1),(120,-1)]⟩),
  (scl [105,-85,142,17], ⟨85, 1, [(17,-1),(105,1),(142,1)]⟩),
  (scl [102,142,28,20], ⟨0, 0, [(20,-1),(102,1)]⟩),
  (scl [142,36,20], ⟨0, 0, [(20,1),(36,1),(142,-1)]⟩),
  (scl [103,49,2,20], ⟨0, 0, [(2,1),(20,-1),(103,-1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩),
  (scl [65,17], ⟨0, 0, [(17,-1),(65,1)]⟩),
  (scl [143,2,-141], ⟨141, 1, [(2,-2),(143,1)]⟩),
  (scl [78,-75,42,17], ⟨75, 1, [(17,1),(42,-1),(78,1)]⟩),
  (scl [105,-78,2,20], ⟨78, 1, [(2,1),(20,-1),(105,-1)]⟩),
  (scl [51,39,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-2),(39,1),(51,-1)]⟩),
  (scl [20,6], ⟨0, 0, [(6,-1),(20,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [67,142,20], ⟨0, 0, [(20,1),(67,1),(142,-1)]⟩),
  (scl [72,62,49,38], ⟨0, 0, [(38,1),(49,-1),(62,-1),(72,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [142,-75,20], ⟨75, 1, [(20,-1),(142,1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [141,143,142,49,20,-105], ⟨105, 2, [(20,-2),(49,-2),(141,1),(142,-2),(143,1)]⟩),
  (scl [81,49,20,-142], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [141,49,42,20,-17], ⟨17, 1, [(20,-1),(42,1),(49,-1),(141,1)]⟩),
  (scl [40,35,20], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [51,117,142,23], ⟨0, 0, [(23,1),(51,1),(117,-1),(142,-1)]⟩),
  (scl [116,51,142,23], ⟨0, 0, [(23,1),(51,1),(116,1),(142,-2)]⟩),
  (scl [122,2,20], ⟨0, 0, [(2,1),(20,-1),(122,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [73,34,16,12], ⟨0, 0, [(34,-1),(73,1)]⟩),
  (scl [2,34,23,16], ⟨0, 0, [(2,-1),(16,1),(23,1),(34,-1)]⟩),
  (scl [51,34,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-1),(34,-1),(51,-1)]⟩),
  (scl [41,38,20,12], ⟨0, 0, [(12,1),(20,-2),(38,1),(41,1)]⟩),
  (scl [78,117,142,2,20,12], ⟨0, 0, [(12,1),(20,-1),(117,-1)]⟩),
  (scl [116,78,142,2,20,12], ⟨0, 0, [(12,1),(20,-2),(116,1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [51,125,49,20,16], ⟨0, 0, [(16,1),(20,-1),(49,-1),(51,1),(125,-2)]⟩),
  (scl [142,-69,16], ⟨69, 1, [(16,-1),(142,1)]⟩),
  (scl [158,49,20,16,123], ⟨0, 0, [(16,1),(20,-1),(123,-1)]⟩),
  (scl [51,45,20,16], ⟨0, 0, [(16,1),(20,-1),(45,1),(51,-1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [75,47,2], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  (scl [75,142,2,-97], ⟨97, 1, [(2,1),(75,1),(142,-1)]⟩),
  (scl [71,81,50,44], ⟨0, 0, [(44,1),(50,1),(71,-1),(81,1)]⟩),
  (scl [70,81,50,49,44], ⟨0, 0, [(44,1),(49,1),(50,1),(70,-1),(81,1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [68,78,21], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [102,2,18], ⟨0, 0, [(2,1),(18,-2),(102,1)]⟩),
  (scl [60,71,47,21], ⟨0, 0, [(21,-1),(47,1),(60,1),(71,-1)]⟩),
  (scl [49,36,21,12], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [34,12,-45], ⟨45, 1, [(12,1),(34,-1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [74,63,21,16,12], ⟨0, 0, [(21,-1),(63,1),(74,1)]⟩),
  (scl [67,-55,12], ⟨55, 1, [(12,1),(67,-1)]⟩),
  (scl [68,-63,21,12], ⟨63, 1, [(12,-1),(21,1),(68,1)]⟩),
  (scl [62,81,21,16,12], ⟨0, 0, [(12,1),(21,-1),(62,1),(81,-1)]⟩),
  (scl [61,-1,12], ⟨1, 1, [(12,1),(61,1)]⟩),
  (scl [51,113,-108], ⟨108, 1, [(51,1),(113,1)]⟩),
  (scl [92,38,28], ⟨0, 0, [(28,-1),(38,1),(92,-1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [60,72,16,-33], ⟨33, 1, [(16,1),(60,-1),(72,1)]⟩),
  (scl [2,38,23,16], ⟨0, 0, [(2,-2),(16,1),(23,1),(38,1)]⟩),
  (scl [53,44,12], ⟨0, 0, [(12,-1),(44,1),(53,1)]⟩),
  (scl [44,16,12,-37], ⟨37, 1, [(12,-1),(16,1),(44,1)]⟩),
  (scl [51,21,12,-37], ⟨37, 1, [(12,-1),(21,1),(51,1)]⟩),
  (scl [69,34,12], ⟨0, 0, [(12,1),(34,-1),(69,-1)]⟩),
  (scl [80,45,21,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(80,-1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [75,63,38,21,16,12], ⟨0, 0, [(12,1),(21,-1),(63,1),(75,-1)]⟩),
  (scl [142,35,21,16,12], ⟨0, 0, [(12,1),(16,1),(21,1),(35,-1),(142,-2)]⟩),
  (scl [78,142,41,2,16,-143], ⟨143, 1, [(2,2),(16,1),(41,-1),(78,-1),(142,1)]⟩),
  (scl [78,142,2,21,16,12,-201], ⟨201, 1, [(2,1),(12,1),(16,1),(21,1),(78,-1),(142,1)]⟩),
  (scl [78,142,2,16,12,-176], ⟨176, 1, [(2,1),(12,1),(16,1),(78,-1),(142,1)]⟩),
  (scl [78,142,41,2,16,12,-177], ⟨177, 1, [(2,2),(12,2),(16,3),(41,-1),(78,-1),(142,1)]⟩),
  (scl [78,142,41,2,16,12,-158], ⟨158, 1, [(2,2),(12,2),(16,1),(41,-1),(78,-1),(142,1)]⟩),
  (scl [109,81,49,23], ⟨0, 0, [(23,1),(49,1),(81,1),(109,-1)]⟩),
  (scl [70,62,41,16], ⟨0, 0, [(16,1),(41,-1),(62,1),(70,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [122,47,2,17,12], ⟨0, 0, [(12,1),(47,-1),(122,-1)]⟩),
  (scl [124,142,47,2,17,12], ⟨0, 0, [(12,1),(17,1),(47,-1),(124,-1),(142,-1)]⟩),
  (scl [121,47,2,17,12], ⟨0, 0, [(2,-1),(12,1),(47,-1),(121,1)]⟩),
  (scl [125,142,47,17,12], ⟨0, 0, [(12,1),(17,1),(47,-1),(125,-1),(142,-1)]⟩),
  (scl [142,47,2,17,12,123], ⟨0, 0, [(12,1),(17,1),(47,-1),(123,-1),(142,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [142,48,21], ⟨0, 0, [(21,1),(48,1),(142,-1)]⟩),
  (scl [122,157,21], ⟨0, 0, [(21,-3),(122,-3),(157,1)]⟩),
  (scl [124,157,142,21], ⟨0, 0, [(21,-2),(124,-2),(142,-1),(157,1)]⟩),
  (scl [157,44,2,21,12,123], ⟨0, 0, [(12,1),(21,-1),(123,-1)]⟩),
  (scl [121,157,21], ⟨0, 0, [(21,-1),(121,1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩),
  (scl [60,63], ⟨0, 0, [(60,-1),(63,1)]⟩),
  (scl [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [62,66,47,12], ⟨0, 0, [(47,-1),(62,1),(66,1)]⟩),
  (scl [59,66,47,33,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(59,1),(66,1)]⟩),
  (scl [75,62,47,33,21,17,12], ⟨0, 0, [(12,1),(47,-1),(62,1),(75,-1)]⟩),
  (scl [75,63,47,17,12], ⟨0, 0, [(12,1),(47,-1),(63,1),(75,-1)]⟩),
  (scl [70,59,47,33,21,17,12], ⟨0, 0, [(12,1),(17,-1),(59,1),(70,-1)]⟩),
  (scl [71,59,47,33,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(47,1),(59,1),(71,-1)]⟩),
  (scl [59,102,47,28,17,12], ⟨0, 0, [(12,1),(17,-1),(28,-1),(47,-1),(59,1),(102,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [59,103,47,28,17,12], ⟨0, 0, [(12,1),(28,-1),(47,-1),(59,1),(103,-1)]⟩),
  (scl [60,72,47,33,21,17,12], ⟨0, 0, [(17,-1),(33,1),(60,1),(72,-1)]⟩),
  (scl [47,38,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(38,1),(47,1)]⟩),
  (scl [75,142,21], ⟨0, 0, [(21,1),(75,1),(142,-1)]⟩),
  (scl [2,33,21,123], ⟨0, 0, [(21,-1),(33,1),(123,-1)]⟩),
  (scl [124,142,2,33,21], ⟨0, 0, [(21,-1),(33,1),(124,-1)]⟩),
  (scl [122,2,33,21], ⟨0, 0, [(21,-1),(33,1),(122,-1)]⟩),
  (scl [121,2,33,21], ⟨0, 0, [(2,-1),(21,-1),(33,1),(121,1)]⟩),
  (scl [126,142,33,21,12], ⟨0, 0, [(12,1),(21,1),(33,-1),(126,1),(142,-1)]⟩),
  (scl [47,2,21,17,12,-157], ⟨157, 1, [(2,1),(12,1),(17,1),(21,1),(47,-1)]⟩),
  (scl [105,92,47,33,21,17,12], ⟨0, 0, [(17,-1),(21,1),(92,-1),(105,1)]⟩),
  (scl [76,2,21], ⟨0, 0, [(2,-1),(21,1),(76,1)]⟩),
  (scl [40,36,21,12], ⟨0, 0, [(36,1),(40,1)]⟩),
  (scl [21,6], ⟨0, 0, [(6,-1),(21,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [54,126,-75,12], ⟨75, 1, [(12,1),(54,-1),(126,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [124,105,16,12], ⟨0, 0, [(105,1),(124,-1)]⟩),
  (scl [75,62,42,12], ⟨0, 0, [(12,1),(42,-1),(62,1),(75,-1)]⟩),
  (scl [105,78,142,48,34,28,18,12], ⟨0, 0, [(28,-1),(48,1),(105,-1)]⟩),
  (scl [81,103,141,28], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [81,102,141,28], ⟨0, 0, [(81,1),(102,1),(141,-1)]⟩),
  (scl [104,81,141,28], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [81,120,141,142,12], ⟨0, 0, [(12,1),(81,1),(120,-1),(142,-1)]⟩),
  (scl [81,118,141,28,12], ⟨0, 0, [(12,1),(81,1),(118,-1),(141,-1)]⟩),
  (scl [81,117,141,28,12], ⟨0, 0, [(12,1),(81,1),(117,-1),(141,-1)]⟩),
  (scl [104,81,142,48,33,28,17,12], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [79,142,48,33,17,12], ⟨0, 0, [(12,-1),(17,-1),(33,1),(48,2),(79,1)]⟩),
  (scl [81,102,142,48,33,28,17,12], ⟨0, 0, [(12,-1),(17,-1),(28,-1),(33,1),(48,3),(102,1)]⟩),
  (scl [81,85,142,48,33,28,17,12], ⟨0, 0, [(12,1),(28,-1),(33,-1),(48,1),(85,-1)]⟩),
  (scl [51,118,28,12], ⟨0, 0, [(28,-1),(51,1),(118,-1)]⟩),
  (scl [156,141,50,-201], ⟨201, 2, [(50,2),(141,1),(156,1)]⟩),
  (scl [51,111,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(111,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [110,51,49,33,28,18,12], ⟨0, 0, [(12,1),(18,-1),(110,-1)]⟩),
  (scl [51,115,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(115,-1)]⟩),
  (scl [51,141,142,49,33,28,-155], ⟨155, 1, [(28,-1),(33,1),(49,-1),(51,-1),(141,2),(142,1)]⟩),
  (scl [51,120,142,12], ⟨0, 0, [(12,1),(51,1),(120,-1),(142,-1)]⟩),
  (scl [51,87,41,38,28,16,12], ⟨0, 0, [(28,1),(38,1),(41,1),(51,-1),(87,1)]⟩),
  (scl [62,82,38,28,16,12], ⟨0, 0, [(28,-1),(38,2),(62,1),(82,1)]⟩),
  (scl [88,38,28,16,12], ⟨0, 0, [(28,-1),(38,2),(88,-1)]⟩),
  (scl [60,82,41,38,28,16,12], ⟨0, 0, [(28,-1),(38,2),(41,1),(60,1),(82,1)]⟩),
  (scl [49,38,17,12], ⟨0, 0, [(12,1),(17,-1),(38,1),(49,-1)]⟩),
  (scl [77,34,12], ⟨0, 0, [(12,1),(34,-1),(77,-1)]⟩),
  (scl [51,28,12,6], ⟨0, 0, [(6,-1),(12,1)]⟩),
  (scl [50,28,12,6], ⟨0, 0, [(6,-1),(50,1)]⟩),
  (scl [62,66,50,41,38], ⟨0, 0, [(38,1),(41,1),(50,1),(62,-1),(66,-1)]⟩),
  (scl [60,66,50,38,16], ⟨0, 0, [(38,1),(50,1),(60,-1),(66,-1)]⟩),
  (scl [72,62,51,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(62,1),(72,-1)]⟩),
  (scl [71,57,51,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(57,1),(71,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [57,51,65,49,33,18,12], ⟨0, 0, [(12,1),(18,-2),(57,1),(65,1)]⟩),
  (scl [112,51,54,49,33,28,18,12], ⟨0, 0, [(12,1),(18,-1),(112,-1)]⟩),
  (scl [51,54,106,49,33,28,18,12], ⟨0, 0, [(12,1),(18,-2),(106,1)]⟩),
  (scl [51,54,108,49,33,28,18,12], ⟨0, 0, [(12,1),(18,-1),(108,-1)]⟩),
  (scl [51,54,107,49,33,28,18,12], ⟨0, 0, [(12,1),(18,-2),(107,1)]⟩),
  (scl [75,51,59,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(59,1),(75,-1)]⟩),
  (scl [51,59,78,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(51,-1),(59,1),(78,-1)]⟩),
  (scl [75,51,59,49,33,17,12], ⟨0, 0, [(17,-1),(33,1),(51,1),(59,1),(75,-1)]⟩),
  (scl [60,72,49,33,17,12], ⟨0, 0, [(12,1),(17,-1),(49,-1),(60,1),(72,-1)]⟩),
  (scl [60,66,50,49,33,17,12], ⟨0, 0, [(12,1),(17,-1),(49,-1),(50,-1),(60,1),(66,1)]⟩),
  (scl [75,59,50,49,33,17,12], ⟨0, 0, [(33,-1),(50,1),(59,-1),(75,1)]⟩),
  (scl [74,59,50,49,33,17,12], ⟨0, 0, [(17,-1),(33,1),(50,-1),(59,1),(74,1)]⟩),
  (scl [60,75,51,33], ⟨0, 0, [(33,1),(51,1),(60,1),(75,-1)]⟩),
  (scl [57,66,12], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [60,105,97,33], ⟨0, 0, [(33,1),(60,1),(97,-1),(105,1)]⟩),
  (scl [62,90,12], ⟨0, 0, [(62,1),(90,-1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [62,89,49,12], ⟨0, 0, [(49,1),(62,1),(89,-1)]⟩),
  (scl [62,83,49,12], ⟨0, 0, [(49,1),(62,1),(83,1)]⟩),
  (scl [60,90,49,12], ⟨0, 0, [(49,-1),(60,1),(90,-1)]⟩),
  (scl [60,89,12], ⟨0, 0, [(60,1),(89,-1)]⟩),
  (scl [60,83,12], ⟨0, 0, [(60,1),(83,1)]⟩),
  (scl [51,47,41,38,12], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [51,49,42,38,12], ⟨0, 0, [(12,1),(38,1),(42,-1),(49,-1),(51,-1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [16,6], ⟨0, 0, [(6,-1),(16,1)]⟩),
  (scl [59,104,47,44,23,21,17], ⟨0, 0, [(21,-1),(23,1),(59,1),(104,-1)]⟩),
  (scl [-91,2,17], ⟨91, 1, [(2,1),(17,-1)]⟩),
  (scl [62,66,49,21,12], ⟨0, 0, [(21,-1),(49,1),(62,1),(66,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [59,104,49,44,28,21,17,12], ⟨0, 0, [(12,1),(21,-1),(44,-1),(59,1),(104,-1)]⟩),
  (scl [59,102,49,28,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(59,1),(102,1)]⟩),
  (scl [105,49,44,28,21,17], ⟨0, 0, [(17,-1),(21,1),(28,1),(44,-1),(105,1)]⟩),
  (scl [59,103,49,28,21,17,12], ⟨0, 0, [(12,1),(21,-1),(59,1),(103,-1)]⟩),
  (scl [63,66,49,44,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(63,1),(66,1)]⟩),
  (scl [48,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [72,62,41,38], ⟨0, 0, [(38,1),(41,1),(62,-1),(72,1)]⟩),
  (scl [70,62,47,21,12], ⟨0, 0, [(21,1),(47,-1),(62,1),(70,-1)]⟩),
  (scl [60,80,47,41,38,12], ⟨0, 0, [(38,1),(41,2),(47,-1),(60,1),(80,-1)]⟩),
  (scl [60,-61,34,12], ⟨61, 1, [(12,-1),(34,1),(60,1)]⟩),
  (scl [78,55,33,21], ⟨0, 0, [(33,1),(55,-1),(78,-1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [44,28,-92], ⟨92, 1, [(28,-1),(44,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [80,142,-21], ⟨21, 1, [(80,-1),(142,1)]⟩),
  (scl [78,103,142,48,28], ⟨0, 0, [(28,-1),(48,2),(103,-1)]⟩),
  (scl [73,51,47], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [2,36,23,18], ⟨0, 0, [(2,-1),(23,1),(36,1)]⟩),
  (scl [2,38,23], ⟨0, 0, [(2,-1),(23,1),(38,1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [77,142,17], ⟨0, 0, [(17,-1),(77,-1),(142,1)]⟩),
  (scl [73,142,17], ⟨0, 0, [(17,-1),(73,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-8],[137,142]),
  (scl [-32],[137,144]),
  (scl [-33,-16,127],[137,145]),
  (scl [-37],[136,139,137,146]),
  (scl [-9],[137,147]),
  (scl [-41,-36],[137,155]),
  (scl [-49,-36,-16],[137,156]),
  (scl [-46,-36,-16],[137,157]),
  (scl [-49,-35,-16],[137,158]),
  (scl [-75,-55,-16],[137,162]),
  (scl [-57,-68],[137,163]),
  (scl [-78,-55,-50,-16],[137,164]),
  (scl [-60,-70],[137,165]),
  (scl [-72,-63],[137,166]),
  (scl [-63,-78,-16],[137,167]),
  (scl [-45,34],[137,169]),
  (scl [-81,60,-48,-45,-16],[137,170]),
  (scl [-81,-48,-45,-16],[135,172]),
  (scl [-60,-66,-21],[137,174]),
  (scl [-75,-62,-41,-21,-16],[137,175]),
  (scl [-76,-63,-21,-16],[137,176]),
  (scl [-42,-21,34],[137,177]),
  (scl [-77,-55,-16],[137,178]),
  (scl [-70,-56],[137,179]),
  (scl [-72,-57],[137,181]),
  (scl [-80,-55,-16],[137,182]),
  (scl [-56,-81,-41],[137,184]),
  (scl [-52],[137,185])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-72,-62,-17],[137,187]),
  (scl [-71,-56,-42,-17],[137,188]),
  (scl [-74,-55],[137,189]),
  (scl [-75,-55],[137,190]),
  (scl [-74,-56],[137,191]),
  (scl [-60,-64],[137,192]),
  (scl [-60,-73],[137,193]),
  (scl [-60,-77],[137,194]),
  (scl [-63,-78],[137,195]),
  (scl [-75,-63,-42,-17],[137,196]),
  (scl [-62,-66,-50,-17],[137,198]),
  (scl [-51,-56,-78],[137,202]),
  (scl [-51,-78,-55],[137,203]),
  (scl [-56,-78,-50],[137,204]),
  (scl [-75,-63,-50],[137,205]),
  (scl [-75,-63,-51],[137,206]),
  (scl [-127],[137,602,211]),
  (scl [-80,-50],[135,212]),
  (scl [-11],[137,215]),
  (scl [-10],[137,228]),
  (scl [224],[646,136,599,603,645,6]),
  (scl [-2,142],[139,241]),
  (scl [-44,-35],[137,244]),
  (scl [-4],[137,247]),
  (scl [-3],[137,248]),
  (scl [-5],[137,249]),
  (scl [-34,-17],[602,270]),
  (scl [-81,-86,-41],[139,287])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-159,-2],[643,300]),
  (scl [-93,-41],[139,301]),
  (scl [-79,-104],[139,307]),
  (scl [-79,-102,-141],[139,308]),
  (scl [-79,-103,-141],[139,309]),
  (scl [-51,-119],[139,323]),
  (scl [-77,-56,-16],[137,331]),
  (scl [-73,-56,-16],[137,332]),
  (scl [-60,-69],[137,333]),
  (scl [-57,-81,-16],[137,336]),
  (scl [-66,-33,-20],[137,337]),
  (scl [-62,-65,-49],[137,338]),
  (scl [-116,-51,-49,-20],[139,137,341]),
  (scl [-60,-75,-20,-17],[137,342]),
  (scl [23],[139,137,343]),
  (scl [-54,-49,-17,157],[139,137,344]),
  (scl [-54,2,-17],[139,137,345]),
  (scl [-60,-76,-51,-49,-20,-17],[137,347]),
  (scl [-58,2],[139,137,348]),
  (scl [-49,-2,-20,-17,155],[137,350]),
  (scl [-49,-2,-17,157],[137,351]),
  (scl [-51,-49,-2,-20,-17,156],[137,352]),
  (scl [-51,-49,-2,-20,158],[137,354]),
  (scl [-51,-53,-20,-17],[137,355]),
  (scl [-58,142],[137,356]),
  (scl [-118,-142,-49,-20],[137,357]),
  (scl [-116,-85,-17],[137,358]),
  (scl [-51,-117,-49,-20],[139,137,359])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-60,-71,-49],[137,360]),
  (scl [-116,-157,-142,-20,-17],[139,137,361]),
  (scl [-157,-2,-33,158],[137,362]),
  (scl [-157,-2,-33,-17,156],[137,363]),
  (scl [-157,49,-2,-17],[137,366]),
  (scl [-142,-36,-17],[137,367]),
  (scl [-48,-35],[137,368]),
  (scl [-78,-119,-2,-20],[137,369]),
  (scl [-105,-119],[137,371]),
  (scl [-66,-38,-20],[137,373]),
  (scl [-142,-35,-20],[137,374]),
  (scl [-142,-38],[137,375]),
  (scl [-71,-142,-2,-33,-17,156],[137,376]),
  (scl [-71,-142,-2,157],[137,377]),
  (scl [-142,54,-17],[137,378]),
  (scl [78,-142,-33,-17],[137,379]),
  (scl [-62,-78,-17],[137,381]),
  (scl [-59,-78,-49,-33,-17],[137,382]),
  (scl [-120,-20],[137,384]),
  (scl [-102,-142,-20],[139,386]),
  (scl [-51,-39,-20,-16],[137,394]),
  (scl [-51,-117,-142],[669,409]),
  (scl [-116,-51,-142],[669,410]),
  (scl [-73,-34,-16],[137,413]),
  (scl [-2,-34,-16],[669,414]),
  (scl [-51,-34,-20,-16],[137,415]),
  (scl [-41,-38,-20],[137,416]),
  (scl [-78,-117,-142,-2,-20],[137,417])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-116,-78,-142,-2,-20],[137,418]),
  (scl [-49,-36,-21],[137,440]),
  (scl [-34,45],[137,441]),
  (scl [-74,-63,-21,-16],[137,444]),
  (scl [-67,55],[137,445]),
  (scl [-68,63,-21],[137,446]),
  (scl [-62,-81,-21,-16],[137,447]),
  (scl [-61],[135,137,448]),
  (scl [-92,-38],[139,450]),
  (scl [-71,-16],[135,451]),
  (scl [-2,-38,-16],[669,453]),
  (scl [-53,-44],[137,454]),
  (scl [-44,-16],[137,602,455]),
  (scl [-51,-21],[137,602,456]),
  (scl [-69,-34],[137,457]),
  (scl [-75,-63,-38,-21,-16],[137,461]),
  (scl [-142,-35,-21,-16],[137,462]),
  (scl [-78,-142,-2,-21,-16,201],[137,464]),
  (scl [-78,-142,-2,-16,176],[137,465]),
  (scl [-78,-142,-41,-2,-16,177],[137,466]),
  (scl [-78,-142,-41,-2,-16,158],[137,467]),
  (scl [-109,-81,-49],[669,468]),
  (scl [-122,-47,-2,-17],[137,471]),
  (scl [-124,-142,-47,-2,-17],[137,472]),
  (scl [-121,-47,-2,-17],[137,473]),
  (scl [-125,-142,-47,-17],[137,474]),
  (scl [-142,-47,-2,-17,-123],[137,475]),
  (scl [-157,-44,-2,-21,-123],[137,479])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-125,-21],[137,483]),
  (scl [-62,-66,-47],[137,485]),
  (scl [-59,-66,-47,-33,-21,-17],[137,486]),
  (scl [-75,-62,-47,-33,-21,-17],[137,487]),
  (scl [-75,-63,-47,-17],[137,488]),
  (scl [-70,-59,-47,-33,-21,-17],[137,489]),
  (scl [-71,-59,-47,-33,-21,-17],[137,490]),
  (scl [-59,-102,-47,-17],[139,137,491]),
  (scl [-59,-103,-47,-17],[139,137,492]),
  (scl [-60,-72,-47,-33,-21,-17],[137,493]),
  (scl [-47,-38,-21,-17],[137,494]),
  (scl [-126,-142,-33,-21],[137,500]),
  (scl [-47,-2,-21,-17,157],[137,501]),
  (scl [-105,-92,-47,-33,-21,-17],[137,502]),
  (scl [-40,-36,-21],[137,504]),
  (scl [-54,-126,75],[137,507]),
  (scl [-124,-105,-16],[137,508]),
  (scl [-75,-62,-42],[137,509]),
  (scl [-105,-78,-142,-48,-34,-18],[139,137,510]),
  (scl [-81,-103,-141],[139,511]),
  (scl [-81,-102,-141],[139,512]),
  (scl [-104,-81,-141],[139,513]),
  (scl [-81,-120,-141,-142],[137,514]),
  (scl [-81,-118,-141],[139,137,515]),
  (scl [-81,-117,-141],[139,137,516]),
  (scl [-104,-81,-142,-48,-33,-17],[139,137,517]),
  (scl [-79,-142,-48,-33,-17],[137,518]),
  (scl [-81,-102,-142,-48,-33,-17],[139,137,519])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-81,-85,-142,-48,-33,-17],[139,137,520]),
  (scl [-51,-118],[139,137,521]),
  (scl [-51,-111,-49,-33,-18],[137,523]),
  (scl [-110,-51,-49,-33,-18],[139,137,524]),
  (scl [-51,-115,-49,-33,-18],[137,525]),
  (scl [-51,-141,-142,-49,-33,155],[139,526]),
  (scl [-51,-120,-142],[137,527]),
  (scl [-51,-87,-41,-38,-16],[139,137,528]),
  (scl [-62,-82,-38,-16],[139,137,529]),
  (scl [-88,-38,-16],[139,137,530]),
  (scl [-60,-82,-41,-38,-16],[139,137,531]),
  (scl [-49,-38,-17],[137,532]),
  (scl [-77,-34],[137,533]),
  (scl [-51,-6],[139,137,534]),
  (scl [-50,-6],[139,137,535]),
  (scl [-72,-62,-51,-49,-33,-18],[137,538]),
  (scl [-71,-57,-51,-49,-33,-18],[137,539]),
  (scl [-57,-51,-65,-49,-33,-18],[137,540]),
  (scl [-112,-51,-54,-49,-33,-18],[139,137,541]),
  (scl [-51,-54,-106,-49,-33,-18],[139,137,542]),
  (scl [-51,-54,-108,-49,-33,-18],[139,137,543]),
  (scl [-51,-54,-107,-49,-33,-18],[139,137,544]),
  (scl [-75,-51,-59,-49,-33,-18],[137,545]),
  (scl [-51,-59,-78,-49,-33,-18],[137,546]),
  (scl [-75,-51,-59,-49,-33,-17],[137,547]),
  (scl [-60,-72,-49,-33,-17],[137,548]),
  (scl [-60,-66,-50,-49,-33,-17],[137,549]),
  (scl [-75,-59,-50,-49,-33,-17],[137,550])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-74,-59,-50,-49,-33,-17],[137,551]),
  (scl [-57,-66],[137,553]),
  (scl [-62,-90],[137,555]),
  (scl [-62,-89,-49],[137,556]),
  (scl [-62,-83,-49],[137,557]),
  (scl [-60,-90,-49],[137,558]),
  (scl [-60,-89],[137,559]),
  (scl [-60,-83],[137,560]),
  (scl [-51,-47,-41,-38],[137,561]),
  (scl [-51,-49,-42,-38],[137,562]),
  (scl [-59,-104,-47,-44,-21,-17],[669,569]),
  (scl [-62,-66,-49,-21],[137,571]),
  (scl [-59,-104,-49,-44,-21,-17],[139,137,572]),
  (scl [-59,-102,-49,-21,-17],[139,137,573]),
  (scl [-105,-49,-44,-21,-17],[139,574]),
  (scl [-59,-103,-49,-21,-17],[139,137,575]),
  (scl [-63,-66,-49,-44,-21,-17],[137,576]),
  (scl [-70,-62,-47,-21],[137,581]),
  (scl [-60,-80,-47,-41,-38],[137,582]),
  (scl [-60,-34],[718,137,583]),
  (scl [-44,92],[139,587]),
  (scl [-78,-103,-142,-48],[139,589]),
  (scl [-2,-36,-18],[669,592]),
  (scl [-2,-38],[669,593]),
  (scl [-21,-242,-243],[138,647,141,151,724,8,13,117]),
  (scl [-50,237,223],[652,650,651,135,644,213,781,17,5,324,648]),
  (scl [-75,16,33,-2,-81,-51,226,230],[669,602,600,818,296,648,578,236,430,713,242,10,7,257,346]),
  (scl [-35,16,-2,-51,226],[669,245,257,7,346])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-18,76,-2,-51,236,232],[648,159,208,250,321,594,242,243,12,430,16,269]),
  (scl [-16,75,-49,-81],[470,291]),
  (scl [75,-49,18,-2,-81,-51,226,230],[669,602,600,251,713,818,296,648,578,824,822,7,10,346,698,392]),
  (scl [16,-49,18,-2,-81,-51,226,230],[825,648,7,821,675,686,685,364,365,1,772]),
  (scl [-49,18,-2,-81,-51,226,230],[669,643,602,600,818,296,578,251,713,826,601,607,10]),
  (scl [-16,-2,-51,231,230],[669,643,602,600,818,296,578,305,143,601,723,707,154,10,614,419,11]),
  (scl [-227,-242,-243],[647,652,650,651,135,819,9,85,128,125,104,40,114,118,105,820,13,159,183,186,780,17,5,214,823,827,828,7,153,294,12]),
  (scl [49,-2,-51,-17,-20,-228,-242],[647,648,186,159,328,326,275,12,687,131,696,17,380]),
  (scl [-2,-51,-17,-20,-228,-242],[346,648,830,271,349,674,676,677,675,1]),
  (scl [-51,-17,-242,-243],[138,652,650,651,135,647,829,8,395,328,326,275,819,9,159,186,831,5,671,65,58,697,17,12,405]),
  (scl [-17,-242,-243],[138,647,652,650,651,135,669,602,600,829,8,395,328,275,152,819,9,125,653,832,13,60,130,5,648,296,655,818,370,693,387,12,10,674,675,685,364,365,686,1]),
  (scl [-233,48,-16,6,46,47,230,-228,-242],[643,647,652,650,651,135,669,602,600,601,60,130,5,12,296,818,707,605,607,10]),
  (scl [-228,-242,-243],[600,602,643,138,647,125,128,85,829,8,152,255,275,328,395,833,7,143,601,723,406,171,834,13,305,703,708,423,578,11,709,419,10]),
  (scl [-242,-243],[819,9,835]),
  (scl [-35,-20,-51,-16,-228],[652,650,651,135,647,423,328,275,154,305,159,568,723,143,607,693,419,12,648,11,5,52]),
  (scl [-38,-20,-51,-16,-228],[652,650,651,135,647,423,328,275,154,305,159,568,723,143,709,721,276,11,5,12,52]),
  (scl [-49,-20,-51,242],[701,768,660,667,682,21]),
  (scl [-20,-51,-16,-228,242],[643,602,600,647,652,650,651,135,578,768,660,159,568,601,275,328,701,703,708,837,838,10,839,12,49,5,648,704,705,21]),
  (scl [-51,-16,-228,-243],[138,647,652,650,651,135,568,836,840,8,40,92,96,5,828]),
  (scl [-227,51,-228,-243],[647,104,40,107,13,820]),
  (scl [-16,-228,-243],[643,138,652,650,651,135,669,602,600,647,836,601,723,568,841,842,8,152,275,328,701,406,13,171,61,5,648,296,818,372,707,693,702,387,10,119,122,12,388,680,19,691,393,710,711,21]),
  (scl [-230,51,-228,-243],[135,651,650,652,138,647,842,8,395,152,13,61,5,648,702,372,655,370,701,328,275,255,843,836,86,119,122,7,12,388,680,675,19,684,691,393,21,710]),
  (scl [78,103,-33,-2,-233,-20,16,-243],[647,648,702,372,255,393,698,19,7,88]),
  (scl [-49,-33,-2,-233,-20,16,-243],[648,701,836,388,680,845,710,711,21,690]),
  (scl [51,21,-228,-243],[138,652,650,651,135,669,602,600,647,843,842,8,152,255,275,326,328,395,13,134,61,5,648,296,655,818,370,588,693,387,401,17,236,713,844,10,846,12,87,7,380,687,696]),
  (scl [-2,-17,120,-51,242],[346,768,660,297,298,21]),
  (scl [-20,-51,-228,-243],[652,650,651,135,647,718,626,780,186,183,159,843,836,255,275,327,328,701,839,12,80,7,678,346,220,406,272,848,673,5,671,57,55,56,17,214,380,223,628,216,217,14,633,634,231,668,16]),
  (scl [-51,-228,-243],[138,647,652,650,651,135,836,660,768,780,849,8,40,5,648,704,705,773,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [51,-228,-243],[138,842,847,8,141]),
  (scl [-228,-243],[850,851]),
  (scl [49,-17,-2,-243],[647,138,153,852,9,648,476,141,8,724,151,13,113,12,687,751]),
  (scl [-17,-2,-243],[138,647,602,600,669,852,9,433,724,151,13,141,8,115,295,17,579,818,296,648,111,653,697,317,10,853,675,685,364,365,686,2,316]),
  (scl [-2,-243],[647,138,669,643,602,600,852,9,141,8,724,151,13,74,115,111,433,140,648,296,818,295,17,579,854,7,601,707,727,10]),
  (scl [-39,48,-243],[647,138,852,9,141,8,724,151,13,113,260,396,567,12]),
  (scl [47,49,34,-16,-243],[135,651,650,652,647,138,852,9,620,171,614,723,143,724,151,13,141,8,505,855,5,42,113,292,12,11,427]),
  (scl [-78,60,66,55,59,69,53,-41,54,65,-16,-243],[135,651,650,652,647,138,718,626,715,459,720,852,9,724,151,13,141,8,505,855,5,45,44,673,613,232,435,15,622,320,469,14]),
  (scl [-80,-38,-41,-47,-16,-243],[135,651,650,652,647,138,718,626,460,399,389,852,9,281,283,268,267,264,459,720,724,151,13,141,8,505,855,5,46,45,44,673,310,624,210,813,715,858,16,618,234,726,566,14,623,320,15]),
  (scl [-47,34,-16,-243],[135,651,650,652,647,138,643,602,600,718,626,852,9,620,171,856,614,723,601,143,724,151,13,141,8,505,855,5,42,44,673,115,111,433,148,261,281,565,11,10,389,460,859,17,717,664,290,291,625,289,14,726]),
  (scl [34,-16,-243],[852,9,860,292,857,470]),
  (scl [-16,-243],[647,138,852,9,141,8,724,151,13,113,115,433,861,282,285,713,506,814,458,12,615,17]),
  (scl [-48,-243],[135,651,650,652,647,138,852,9,140,141,8,724,151,13,74,862,7,653,620,614,150,149,505,855,5,42,253,577,11]),
  (scl [-78,60,57,-49,-243],[600,602,135,651,650,652,647,138,718,626,852,9,140,141,8,724,151,13,74,862,7,150,149,653,614,505,855,5,42,620,254,11,722,863,856,712,111,263,778,10,671,44,673,635,266,278,584,700,14]),
  (scl [-59,-49,-243],[135,651,650,652,647,138,852,9,140,141,8,724,151,13,74,862,7,150,149,653,614,505,855,5,42,620,254,11,809,116,807,808,810,19]),
  (scl [-62,-81,-49,-243],[135,651,650,652,647,138,852,9,140,141,8,724,151,13,74,862,7,150,149,653,614,505,855,5,42,620,254,11,233,222,229,219,390,45,627,217,339,806,15]),
  (scl [-63,-81,-49,-243],[135,651,650,652,647,138,852,9,140,141,8,724,151,13,74,862,7,150,149,653,614,505,855,5,42,620,254,11,233,222,229,219,390,45,612,216,811,596,15]),
  (scl [60,-81,-49,-243],[135,651,650,652,647,138,718,626,867,866,852,9,140,141,8,724,151,13,74,862,7,223,214,865,150,149,653,614,505,855,5,42,620,254,11,722,442,269,265,671,46,44,673,864,16,630,234,14]),
  (scl [-81,-49,-243],[600,602,135,651,650,652,647,138,852,9,140,141,8,724,151,13,74,862,7,150,149,653,614,505,855,5,42,620,254,11,229,219,863,856,712,111,263,778,10,390,45,222,233,868,611,617,683,792,15]),
  (scl [-49,-243],[135,651,650,652,647,138,718,626,852,9,140,141,8,724,151,13,74,862,7,653,620,614,855,671,150,149,505,5,42,44,673,115,433,254,11,722,865,869,17,437,617,318,434,796,806,811,14]),
  (scl [-66,60,-243],[600,602,135,651,650,652,647,138,718,626,852,9,140,141,8,724,151,13,74,862,7,150,149,653,614,505,855,5,42,620,153,113,863,870,12,148,11,722,856,565,111,261,749,10,671,44,673,314,318,434,740,796,741,14]),
  (scl [-55,76,-243],[135,651,650,652,600,602,647,138,863,856,852,9,140,141,8,724,151,13,74,862,7,153,113,870,12,565,653,111,261,749,10,268,267,264,505,855,5,46,630,584,16]),
  (scl [-56,76,-243],[135,651,650,652,600,602,647,138,863,856,852,9,140,141,8,724,151,13,74,862,7,153,113,870,12,565,653,111,261,749,10,268,267,264,505,855,5,46,234,266,16]),
  (scl [-59,-243],[135,651,650,652,600,602,647,138,852,9,140,141,8,724,151,13,74,862,7,863,856,153,113,870,12,565,653,111,261,749,10,150,149,614,505,855,5,42,620,148,11,815,752,116,746,747,805,19]),
  (scl [-62,66,-243],[135,651,650,652,647,138,852,9,140,141,8,724,151,13,74,862,7,150,149,653,614,505,855,5,42,620,153,113,863,870,12,148,11,433,115,437,17,233,222,229,219,390,45,627,217,812,15]),
  (scl [60,-243],[135,651,650,652,647,138,718,626,874,852,9,140,141,8,724,151,13,74,862,7,150,149,653,614,505,855,5,42,620,153,113,863,870,12,148,11,722,229,219,671,390,45,44,673,115,433,871,437,17,214,222,223,233,872,873,875,14,612,216,596,15]),
  (scl [-243],[138,652,650,651,135,647,602,600,852,9,140,141,151,433,724,505,8,13,111,115,74,113,855,5,45,42,862,7,149,150,153,653,390,614,620,863,856,870,12,148,261,749,565,11,10,219,229,876,611,617,439,482,748,437,716,15,17,233]),
  (scl [-79,-228,-223],[138,647,183,213,326,13,8,33])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-44,-51,-20,236,232,75,-17,-60],[327,275,153,634,633,231,335,16,12,672]),
  (scl [-51,-20,-60,236,232,75,-17],[879,346,406]),
  (scl [-68,80,-17,-60],[669,135,651,650,652,647,138,299,329,570,5,482,222,716,566,9,878,17,37,57,59,63,8,152,13,880]),
  (scl [-20,-51,71,80,-223,-17],[647,724,9,294,183,159,153,380,17,64,57,839,12]),
  (scl [-51,-72,71,80,-17,-60],[669,135,651,650,652,138,647,602,600,299,329,570,5,153,814,221,159,724,578,294,346,9,257,882,8,30,32,12,778,792,10]),
  (scl [-228,232,-227,51,-72,-17,-60],[669,135,651,650,652,647,602,600,299,329,570,5,153,814,221,30,33,13,160,161,585,586,12,778,792,10]),
  (scl [-49,230,-21,-72,-17,-60],[602,600,814,221,263,712,778,792,10]),
  (scl [-48,231,42,-21,-17,45],[150,149,253,577,11]),
  (scl [232,-227,51,-72,-17,-60],[669,135,651,650,652,647,602,600,299,329,570,5,153,814,614,221,884,9,151,620,13,41,42,885,886,12,261,749,565,748,10]),
  (scl [-227,51,-72,-17,-60],[669,135,651,650,652,647,299,329,570,5,887,32,43,9,13,151]),
  (scl [-72,71,80,-17,-60],[669,135,651,650,652,138,647,299,329,570,5,883,888,8,141,152,326,380,9,13,17,59]),
  (scl [-228,-235,71,80,-223,-17],[647,138,35,878,62,8,17,380]),
  (scl [-235,71,-17,80,-223],[647,138,890,9,141,151,724,8,13,45]),
  (scl [71,66,-17,67,-60],[669,135,651,650,652,437,881,299,329,570,5,663,312,632,611,889,15,891]),
  (scl [-21,-235,-223],[138,647,141,151,724,8,13,45]),
  (scl [-51,-20,-228,49,80,-17,-60],[669,135,651,650,652,647,668,327,275,299,329,570,5,878,153,634,633,159,346,12,392,57,56,16,17,214]),
  (scl [-20,-228,49,80,-17,-60],[669,135,651,650,652,647,299,329,570,5,153,150,149,814,614,152,275,894,13,54,53,12,253,335,383,11]),
  (scl [-50,232,49,46],[160,161,12]),
  (scl [-228,49,80,-17,-60],[669,135,651,650,652,138,647,299,329,570,5,153,895,8,32,33,896,13,159,294,12]),
  (scl [66,-17,67,-60],[669,135,651,650,652,138,647,299,329,570,5,153,814,614,437,892,683,897,9,141,151,724,620,439,8,13,43,42,12,886]),
  (scl [-227,-66,-17,-60],[669,135,651,650,652,647,602,600,617,9,315,224,299,329,570,5,153,814,221,30,32,33,13,586,896,778,793,10]),
  (scl [-17,67,-60],[669,652,650,651,135,138,647,602,600,814,614,329,221,149,150,299,570,5,898,617,180,224,315,9,899,8,152,665,692,403,13,50,53,10,11,225]),
  (scl [-233,-20,-228,-223,17,-60],[647,643,602,600,328,275,255,814,221,28,50,54,7,601,723,406,171,12,470,607,605,709,10]),
  (scl [-35,-51,-20,-228,-223,17,45],[647,305,255,649,257,408,419,837,11,7,26]),
  (scl [-230,-51,-20,-228,-223,17],[647,255,51,25,840,7]),
  (scl [-38,-51,-20,-228,-223,17,45],[647,305,255,230,240,273,709,838,11,7,26]),
  (scl [-20,-228,-223,17,-60],[602,600,643,647,814,614,221,152,255,275,328,901,13,159,578,902,903,904,10,601,7,29,27,839,12]),
  (scl [-33,233,226,237,236,79,17,-60],[643,634,633,601,279,7,208,209,13,186,552,17,16,214])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-18,33,233,231,230,-60],[602,600,814,614,221,197,209,227,252,13,305,578,11,230,649,10]),
  (scl [-51,-16,33,238,231,232,230,237,79,-60],[669,602,600,723,143,814,614,802,801,329,221,159,186,305,578,293,154,17,11,288,654,656,302,419,10,719,776,774,803,777,18,12,800]),
  (scl [-228,-223,67,-60],[138,647,602,600,900,814,614,663,312,221,632,611,878,905,8,35,36,37,30,32,23,31,33,38,906,907,7,143,720,723,452,908,13,644,425,426,585,586,17,11,10,291,537,566,15]),
  (scl [-223,67,-60],[138,647,643,900,482,663,312,632,611,909,9,140,141,151,724,617,716,893,8,13,24,7,601,720,452,15]),
  (scl [-35,232,48,-21],[261,263,591,12]),
  (scl [-21,67,-60],[138,652,650,651,135,647,602,600,877,910,900,814,663,221,140,141,151,433,724,739,505,8,13,5,648,818,295,476,421,7,71,73,69,17,579,911,10,750,496,498,499,497,22]),
  (scl [-33,236,237,226,67,-60],[643,652,650,651,135,912,910,900,634,633,601,279,7,208,237,5,648,242,588,430,16,214,325,17]),
  (scl [-142,33,230,226,67,-60],[652,650,651,135,669,602,600,910,900,814,663,221,694,421,7,237,5,245,817,10]),
  (scl [-233,-227,67,-60],[647,652,650,651,135,912,9,910,900,66,101,100,89,913,914,648,5,237,568,7]),
  (scl [-6,226,17],[237,568,7]),
  (scl [226,33,-227,67,-60],[652,650,651,135,647,915,912,9,910,900,663,916,5,648,421,914,7,91,209,13,660,768,704,705,773,21]),
  (scl [-226,233,-227,-228,223],[647,652,650,651,135,68,67,820,13,660,768,780,5,648,704,705,773,21]),
  (scl [-227,67,-60],[652,650,651,135,643,647,912,9,910,900,915,918,916,917,5,601,648,7,209,13,183,660,768,704,705,773,21,106,105,906]),
  (scl [-51,67,-60],[135,651,650,652,138,602,600,647,919,8,255,900,663,910,395,5,648,421,7,401,387,693,818,701,912,9,814,221,660,768,552,704,705,10,21,76]),
  (scl [67,-60],[138,652,650,651,135,647,602,600,814,663,221,900,910,912,9,919,8,152,255,275,328,395,5,648,655,818,353,370,372,421,693,702,387,7,920,13,78,82,75,12,10,388,554,19]),
  (scl [-233,-228,-226,-67],[647,138,652,650,651,135,28,66,8,395,397,5,648]),
  (scl [223,2,233,-228,-226],[652,650,651,135,138,918,5,8,395]),
  (scl [-223,-228,-226,-60],[647,138,718,921,922,715,23,8,152,905,13,220]),
  (scl [-228,-226,-60],[138,921,922,924,918,923,8,648,397]),
  (scl [-226,-60],[138,647,652,650,651,135,602,600,921,715,239,238,201,199,814,221,634,633,925,9,141,151,724,505,8,13,24,72,69,5,818,503,10,16,279]),
  (scl [-2,18,-60],[669,926,663,329,648,570,421,7]),
  (scl [-16,-21,-60],[135,651,650,652,647,138,141,8,151,724,13,505,140,927,5,42,43,47,814,620,433,921,715,199,614,143,723,171,624,17,290,824,11,148,427,12]),
  (scl [-21,-60],[138,652,650,651,135,647,926,921,814,614,140,141,151,433,724,505,620,8,13,927,5,47,43,42,928,7,149,150,153,313,886,17,233,11,148,254,12]),
  (scl [-81,-17,-60],[718,669,135,651,650,652,138,647,929,9,921,313,897,683,299,329,570,5,715,220,201,199,634,633,214,380,8,36,33,16,13,200]),
  (scl [-17,-60],[669,718,652,650,651,135,647,138,929,9,921,715,329,299,220,570,311,313,5,930,17,37,59,8,13,152]),
  (scl [-223,-237,-60],[647,138,931,929,9,905,37,8]),
  (scl [-237,-60],[652,650,651,135,138,647,926,931,916,929,9,921,932,5,648,927,397,209,8,101,106,13,660,768,704,705,773,21]),
  (scl [-51,-2,-60],[138,647,921,648,397,8,929,588,927,933,9,183,660,768,704,705,773,17,21,214,99,105,823])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [223,-60],[652,650,651,135,138,647,602,600,933,926,931,916,929,9,921,715,239,238,201,199,814,221,634,633,5,820,648,818,588,397,8,934,13,100,89,10,279,16,214,325,17]),
  (scl [-60],[138,647,633,634,921,199,201,715,926,929,9,931,933,935,878,905,8,36,30,31,33,906,484,907,16,7,610,639,13]),
  (scl [-73,-50,232],[265,284,896]),
  (scl [-67,76,-50,232,236,226],[937,209,199,201,715,200,16,621,269,7,896,153]),
  (scl [-77,-50,231,232,226],[426,425,209,269,563,896,153,302,7,143,723,11]),
  (scl [-46,-50,231,226],[426,425,209,153,302,303,7,143,723,11]),
  (scl [-74,71,70,53,69,64,-33,57,68,54,-17,-49,67,58,-50,235,234],[718,936,626,390,629,631,436,795,15,612,627,14]),
  (scl [75,-49,77,67,73,-81,-50,235,231,230,236,226,234],[602,600,718,936,626,251,713,396,324,679,648,214,586,585,426,425,209,824,7,402,150,390,671,222,223,778,11,10,219,229,722,432,431,941,16,635,640,232,278,700,15,14,318]),
  (scl [-17,-75,-49,67,-81,-50,235,231,230,234],[602,600,718,936,626,566,234,641,630,251,713,396,324,679,648,586,585,426,425,149,150,390,671,223,778,11,10,219,229,722,432,431,794,14,627,637,15]),
  (scl [-50,235,231,232,230,236,226,234,79,237],[643,602,600,718,936,626,209,644,585,586,17,214,324,679,937,938,939,940,896,251,396,713,942,630,641,234,566,943,7,601,720,459,664,470,280,443,10,389,399,460,14,339,398,536,15]),
  (scl [-38,-75,-49,-81,-51,238,231,234],[718,936,626,669,234,642,630,251,305,230,240,694,389,719,460,804,11,679,656,402,288,654,774,664,443,776,14,330,775,797,798,799,293,18]),
  (scl [-35,17,-49,43,231,226],[251,649,257,419,607,11,7,252]),
  (scl [-62,69,-18,-33,68,67,-49,-51,235],[246,481,217,666,339,782,15]),
  (scl [-57,69,-18,-33,68,67,-49,-51,235],[246,481,623,320,783,784,15]),
  (scl [-75,17,-49,-81,-51,235,241,238,231,232,230,236,226,234],[669,602,600,643,718,936,626,305,946,251,713,732,396,286,214,578,630,199,642,234,566,945,10,601,262,274,7,402,197,823,769,770,771,789,11,673,229,947,948,14,786,787,788,785,449,20]),
  (scl [-54,-33,-18,109,-49,-51,241],[669,771,770,769,286,786,787,788,785,449,20]),
  (scl [17,-49,-81,-51,235,241,238,231,232,230,236,226,234],[602,600,718,936,626,251,713,732,396,269,265,214,578,305,946,949,824,7,402,197,208,252,823,11,16,673,229,230,722,233,635,639,638,10,278,790,950,14,609,948]),
  (scl [-56,74,77,73,76,-51,236],[638,234,16]),
  (scl [-59,-33,-17,-49,76,-51,236],[207,269,265,700,791,16]),
  (scl [-63,-42,74,-17,77,73,76,236],[635,636,16]),
  (scl [-49,-81,-51,235,241,238,231,232,230,236,226,234],[602,600,718,936,626,214,578,251,265,269,396,713,951,220,223,778,207,346,197,257,827,10,673,671,274,952,953,954,14,278,756,16]),
  (scl [-17,49,-51,232],[159,153,294,12]),
  (scl [75,-16,73,74,42,-81,-51,231,236],[723,143,214,305,291,11,563,564,16]),
  (scl [-47,17,-81,-51,231,230,236,226],[643,602,600,578,305,250,259,261,264,590,7,143,601,723,957,236,713,11,226,803,10]),
  (scl [-227,-223,237,-228],[647,878,34,23,36,30,32,31,33,38,39,35,944,13,159,186,305,17,955,956,958,12,302,303,321,428,7,143,723,11]),
  (scl [-16,230,-51,-20,-228],[643,602,600,578,601,703,708,837,838,10]),
  (scl [-226,-51,-20,-223,-228],[647,159,328,275,29,27,839,12]),
  (scl [17,-51,-20,-223,-228],[961,255,903,7,960])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-232,62,63,56,59,53,57,-17,-51,120,-223,-228],[647,718,936,626,220,58,55,848,673,671,14]),
  (scl [-51,-223,237,-228],[138,718,959,8,701,328,275,878,159,186,17,962,223,346,882,678,272,628,216,217,963,12,839,405,697,671,831]),
  (scl [-81,-49,-17,230,-20],[602,600,778,396,653,380,405,697,688,693,671,670,10,674,695,685,364,365,1]),
  (scl [-49,-17,231,230,-20,79,237],[653,614,150,149,254,965,17,437,180,403,11]),
  (scl [-17,231,232,230,-20,79,237],[328,275,149,150,653,614,966,12,253,335,383,11]),
  (scl [-223,237,-228],[138,647,643,602,600,878,959,8,152,255,275,328,964,13,28,50,54,53,967,7,601,723,406,171,12,254,396,946,470,285,605,10,709]),
  (scl [-233,-226,-49,-2,-20,-228],[647,648,680,388,702,372,701,82,83,19,691,393,710,711,21]),
  (scl [-33,-49,45,-2,-20,17,50,-228],[643,647,648,401,235,255,601,262,7,402,969,13,349,839,391,77,407,403,11]),
  (scl [-51,-230,-49,-2,-20,17,-228],[647,669,877,411,648,255,349,677,839,391,76,404,7,755,277,340,420,422,22]),
  (scl [-49,45,-2,-20,17,50,-228],[669,602,600,647,713,648,387,702,693,372,818,296,701,388,680,970,10,971,13,122,123,19,691,393,710,711,21]),
  (scl [-233,-232,34,36,35,38,39,18,17,-228],[647,602,600,643,119,78,10,7,601]),
  (scl [-20,17,237,-228],[652,650,651,135,669,647,968,820,141,255,275,326,328,701,395,5,648,296,655,818,588,693,387,401,370,17,236,713,972,12,973,13,660,768,704,705,21,120,79,960,7]),
  (scl [233,17,237,-228],[138,652,650,651,135,647,974,8,968,820,13,918,183,186,660,768,780,17,5,214,648,773,704,705,21,99,105,91,95,823,828,7]),
  (scl [-35,49,232],[261,689,591,12]),
  (scl [-16,35,-2,231,230],[669,643,602,600,818,296,143,601,723,707,614,10,604,225,256,11]),
  (scl [-76,80,237],[214,325,17]),
  (scl [49,-2,226,231,230,240,236,232,17,237],[669,648,976,977,7,140,197,208,227,250,252,321,594,242,438,588,12,430,253,595,978,16,322,816,11,614,304,757,19]),
  (scl [17,237,-228],[138,647,652,650,651,135,968,974,8,975,97,100,102,89,93,66,916,5,648,979,251,254,265,269,946,977,7,402,140,197,208,252,242,588,11,430,978,322,16]),
  (scl [78,75,236,76,237,-228],[669,135,651,650,652,138,602,600,647,968,980,299,5,648,401,8,697,317,688,598,597,818,296,653,820,698,16,10,207,89,13]),
  (scl [-105,-141,-143,242,80,-142,-17,237],[319,691,385,17,681,761,762,763,21]),
  (scl [-81,105,-141,240],[758,759,760,19]),
  (scl [-157,-33,242,240,80,-2,-17,237],[648,364,365,982,983,17,657,658,659,19]),
  (scl [-79,49,-33,232,-142,-17],[153,168,765,12]),
  (scl [-48,-81,-33,240,-78,-142,-17],[766,816,767,764,385,19]),
  (scl [75,236,80,237,-228],[669,135,651,650,652,138,647,602,600,877,978,980,968,299,5,648,697,317,688,818,296,653,153,820,401,754,8,981,392,346,13,97,102,89,103,10,984,675,985,17,986,12,734,733,735,737,736,22]),
  (scl [-227,-233,-75,80,237,-228],[669,135,651,650,652,647,602,600,968,980,299,5,429,334,648,697,317,688,818,296,653,153,97,102,89,103,12,10,675,984]),
  (scl [-233,-75,80,237,-228],[135,651,650,652,138,647,968,980,299,5,648,988,8,326,701,372,702,17,380,696,684,687,965,388,680,122,123,19,691,393,21,710]),
  (scl [-75,80,237,-228],[135,651,650,652,138,647,968,980,299,5,648,153,820,334,429,430,242,989,13,183,773,848,17,831,8,918,99,91,12,827])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [80,237,-228],[135,651,650,652,138,647,968,980,299,5,648,820,990,401,987,8,100,105,13,773,848]),
  (scl [237,-228],[877,600,602,647,138,669,135,651,650,652,968,820,980,653,299,5,648,296,818,697,688,317,991,186,588,13,141,739,495,8,754,89,10,496,498,499,497,22]),
  (scl [-233,-228,-237],[135,651,650,652,138,647,101,81,59,132,133,129,121,126,8,255,275,328,701,395,5,648,655,372,693,702,370,977,12,7,675,388,680,684,19,691,393,21,710]),
  (scl [-2,-20,-228],[647,992,993,152,13,768,660,701,255,648,704,705,21,831,127,124,84,7,828]),
  (scl [-20,-228],[652,650,651,135,647,992,993,152,395,13,994,5,64,57,962,839,956]),
  (scl [-6,226],[299,916]),
  (scl [-50,17,-228],[135,651,650,652,138,647,992,995,8,37,67,996,5,94,90,209,585,7,977]),
  (scl [-51,-228],[135,651,650,652,138,647,992,995,8,37,67,996,5,648,106,660,768,773,704,705,21]),
  (scl [-228,-237],[600,602,669,135,651,650,652,647,138,993,995,8,67,37,98,90,94,996,5,648,296,818,998,13,160,161,585,586,940,997,12,653,675,10,685,364,365,686,522,3]),
  (scl [-228],[992,999]),
  (scl [21],[1000,9]),
  (scl [-18],[1001,140]),
  (scl [-20],[1001,141]),
  (scl [-50],[1001,151]),
  (scl [-79],[1001,433]),
  (scl [-51],[1001,724]),
  (scl [-125],[1001,739]),
  (scl [-6],[1001,505]),
  (scl [227],[1003,138,8]),
  (scl [233],[1006,1004,13]),
  (scl [-33,126,-2,-142],[1001,1007,877,496,498,499,497,22]),
  (scl [-121,232,-17,-2,48],[1001,153,735,480,12,675]),
  (scl [-122,232,-17,-2,48],[1001,153,733,477,12,675]),
  (scl [-123,-17,-2,-142],[600,669,602,647,1009,1010,1001,653,694,296,697,317,688,495,754,1011,10,109,108,620,614,153,150,149,476,737,12,254,675,11,738]),
  (scl [-17,-2,-142],[669,602,600,1010,1009,647,1007,877,1001,296,495,476,694,153,653,697,688,317,754,1011,10,109,1012,1013,1014,22,478,734,675,12]),
  (scl [126,-2,-142],[669,1002,1009,1010,647,1005,602,600,1001,1015,295,296,476,694,173,1011,7,69,71,73,911,17,579,10,713,506,251,258,12]),
  (scl [-36,-46,17],[1001,1002,1010,1009,647,428,427,303,302,606,306,753,7,11,70]),
  (scl [-46,35,33,17,39,38],[602,600,1009,1010,647,1002,302,303,427,428,506,1017,10,108,69,7,143,723,11])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [232,49,-2,-142],[669,602,600,1009,1010,647,1002,1001,1016,750,1015,503,296,495,476,694,911,1018,12,148,258,259,264,267,268,565,713,10,108,110,69,16,7,728,729,143,723,11,463,730,731,391,4]),
  (scl [-232,-2,-142],[1010,1009,647,1002,1001,1015,71,109,112,7,977,727]),
  (scl [-2,-142],[669,602,600,1009,1010,647,1002,1001,495,476,694,296,503,1015,1016,750,1020,911,1019,251,265,269,712,442,713,10,110,69,16,7,728,729,470,463,730,731,391,4]),
  (scl [-49,-16,-142],[135,651,650,652,1008,647,1010,1009,643,1001,602,600,421,725,601,476,1021,5,43,911,41,694,396,712,10]),
  (scl [39,17,-142],[1001,643,135,651,650,652,1008,647,1009,1010,1002,602,600,1021,5,24,7,1022,421,725,601,476,43,911,41,694,1018,10,12,565]),
  (scl [17,-142],[135,651,650,652,1008,647,1010,1009,1002,1001,1021,5,43,24,476,7,1022,1023,260,567,12]),
  (scl [-142],[1021,1024,697,671]),
  (scl [-2],[1025,648]),
  (scl [-58],[1025,679]),
  (scl [223],[1026,135,651,650,652,1008,5]),
  (scl [-235],[1028,1001,893]),
  (scl [-226],[1028,647,1009,1010,24]),
  (scl [-237],[1028,647,1010,1009,47]),
  (scl [-234],[1028,647,1009,1010,44]),
  (scl [-232],[1028,647,1010,1009,43]),
  (scl [-240],[1028,647,1010,1009,48]),
  (scl [-230],[1028,647,1010,1009,41]),
  (scl [-231],[1028,647,1010,1009,42]),
  (scl [-236],[1028,647,1010,1009,46]),
  (scl [-66,-47,-17],[1026,600,1033,602,1035,1036,1001,718,936,1032,1027,626,150,149,653,614,620,148,11,722,749,260,886,911,565,10,671,314,318,434,740,796,741,14]),
  (scl [-78,-47,-17],[1026,600,1033,602,1035,1005,1031,1036,718,936,1032,1027,626,1001,1029,150,149,653,614,620,148,11,1038,437,17,233,223,222,722,229,219,749,260,886,911,565,10,671,390,635,232,699,584,266,14,744,745,15]),
  (scl [-47,-17],[1026,1033,1036,1035,602,600,1031,1005,1037,718,936,1032,1027,626,1001,1034,653,620,614,886,911,671,150,149,148,260,264,267,268,749,565,11,10,722,815,752,1038,437,978,17,223,1039,16,630,234,743,742,14,746,747,805,19]),
  (scl [-59,-17],[1033,1036,1001,1034,653,620,614,886,153,1040,12,150,149,254,11,809,808,810,807,19]),
  (scl [-55,76,-17],[600,602,1033,1036,1035,1001,1037,653,620,614,886,153,1040,12,778,396,911,712,10,442,269,265,630,584,16]),
  (scl [-56,76,-17],[600,602,1033,1036,1035,1001,1037,653,620,614,886,153,1040,12,778,396,911,712,10,442,269,265,234,266,16]),
  (scl [-63,66,-17],[1005,1031,1033,1001,1036,1029,150,149,653,614,620,886,153,1040,12,254,11,437,17,233,222,229,219,390,612,216,596,15]),
  (scl [66,-17],[1026,1033,1001,1036,1031,1005,718,936,1032,1027,626,1029,1041,150,149,653,614,620,886,153,1040,12,254,11,722,229,219,671,390,437,978,17,222,223,233,1042,1043,1044,14,627,217,339,15]),
  (scl [-17],[1026,1033,1036,1001,718,936,1032,1027,626,149,150,153,653,671,614,620,886,1040,12,254,11,722,1041,1045,318,434,796,806,811,14])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [16],[1046,1030,1002,7]),
  (scl [-40],[1047,143]),
  (scl [-33],[1047,643,601]),
  (scl [-71],[1047,720]),
  (scl [-44],[1047,723]),
  (scl [-64],[1047,459]),
  (scl [34,-55],[1005,1031,1001,1047,1048,1036,1051,1033,608,624,17,291,824,614,620,171,11,148,427,12]),
  (scl [-55],[1031,1005,1001,1047,1033,608,624,17,824,1053,282,713,506,616,12]),
  (scl [-67],[1054,715]),
  (scl [47,49,34],[1047,1001,1033,1048,1036,1051,620,171,614,292,12,11,427]),
  (scl [-47,-53],[1047,1033,1001,1035,602,1049,600,412,620,171,911,389,260,565,10]),
  (scl [-53],[1001,1047,412,1057,292,1056,470]),
  (scl [-49,34,-56,68],[1033,1001,1047,1035,602,1049,600,1031,1005,1029,1055,1052,1050,1037,620,171,911,434,400,662,661,234,631,622,396,712,824,10,17,399,310,15,16,232]),
  (scl [34,-56,68],[1033,1001,1048,1036,1051,1035,602,1049,600,1047,1031,1005,1029,1055,1052,1050,1037,434,400,662,661,234,631,622,614,620,171,911,1059,1056,148,260,565,11,10,291,399,17,15,310,232,16]),
  (scl [-56,68],[1005,1031,1001,1047,1060,713,424,458,17]),
  (scl [-47,34,36,66,70,72,68],[1033,1047,1001,1035,602,1049,600,1029,1055,1052,1050,620,171,911,260,283,10,15,399]),
  (scl [34,68,36,66,70,72],[1047,1001,1062,292,1056,470]),
  (scl [63,62,54,59],[1058,718,1054,936,1032,1027,626,1031,1005,1047,1001,716,1061,14,623,320,664,796,17,579,458,713,1063]),
  (scl [47,34],[1001,1047,292,1056,470]),
  (scl [34,-63],[1033,1035,602,1049,600,1037,1047,1001,714,619,613,620,171,911,1065,260,267,268,565,10,16,726]),
  (scl [-63],[1001,1047,1037,1033,613,619,714,1066,282,285,706,506,779,16,12,334]),
  (scl [-68],[1067,1001,716]),
  (scl [-62],[1031,1005,1047,1001,1048,1036,1051,1035,602,1049,600,1068,717,17,579,210,458,713,620,1065,148,260,261,812,11,10,1063,580]),
  (scl [-54],[1001,1047,718,218,281,1065]),
  (scl [59],[1070,1067,1069,1064]),
  (scl [-38],[1071,460]),
  (scl [34],[1001,1035,1072,602,1049,600,1065,260,261,565,10]),
  (scl [-47],[1073,1001,1047,282])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-49],[1073,1047,285]),
  (scl [45],[1073,713]),
  (scl [-46],[1073,506]),
  (scl [-80],[1076,1001,1047,458]),
  (scl [48],[1077,1074,1033,1075,12]),
  (scl [81],[1078,1005,1031,17]),
  ([],[1079,1080,936,1076,1047,615])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL00101
namespace FLTrial.K9RefinedL00101
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,4,5,7,8,9,10] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨155,-2⟩],
  .ray [0,2,3,4,5,7,8,9,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨175,-1⟩],
  .ray [0,2,3,4,5,7,8,9,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨201,-2⟩],
  .ray [0,2,3,4,5,7,9,10,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨158,-1⟩,⟨177,-1⟩,⟨176,-2⟩,⟨201,-2⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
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
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,3,4,5],
  .capacity [0,1,3,4,10],
  .capacity [0,1,3,5,7],
  .capacity [0,1,3,5,8],
  .capacity [0,1,3,5,9],
  .capacity [0,1,3,5,10],
  .capacity [0,1,3,5,19],
  .capacity [0,1,4,5,7],
  .capacity [0,1,4,5,8],
  .capacity [0,1,4,5,9]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,4,5,10],
  .capacity [0,1,4,5,11],
  .capacity [0,1,4,5,12],
  .capacity [0,1,4,5,13],
  .capacity [0,1,4,5,14],
  .capacity [0,1,4,5,15],
  .capacity [0,1,4,5,18],
  .capacity [0,1,4,5,20],
  .capacity [0,1,4,7,10],
  .capacity [0,1,4,8,10],
  .capacity [0,1,4,9,10],
  .capacity [0,1,4,10,11],
  .capacity [0,1,4,10,12],
  .capacity [0,1,4,10,13],
  .capacity [0,1,4,10,14],
  .capacity [0,1,4,10,17]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,1,5,7,9],
  .capacity [0,1,5,7,10],
  .capacity [0,1,5,7,19],
  .capacity [0,1,5,8,9],
  .capacity [0,1,5,8,10],
  .capacity [0,1,5,9,10],
  .capacity [0,1,5,9,11],
  .capacity [0,1,5,9,13],
  .capacity [0,1,5,9,14],
  .capacity [0,1,5,9,19],
  .capacity [0,1,5,10,14],
  .capacity [0,1,5,10,19],
  .capacity [0,1,5,10,20],
  .capacity [0,1,5,12,14],
  .capacity [0,1,5,13,14],
  .capacity [0,1,5,14,19]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,1,14,19,20],
  .capacity [1,3,4,5,10],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,19],
  .capacity [1,3,4,7,10],
  .capacity [1,3,4,8,10],
  .capacity [1,3,4,9,10],
  .capacity [1,3,4,10,13],
  .capacity [1,3,4,10,14],
  .capacity [1,3,4,10,20],
  .capacity [1,3,5,7,10],
  .capacity [1,3,5,7,19],
  .capacity [1,3,5,8,19],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,9,19],
  .capacity [1,3,5,9,20]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [1,3,5,10,14],
  .capacity [1,3,5,10,17],
  .capacity [1,3,5,10,19],
  .capacity [1,3,5,14,19],
  .capacity [1,3,5,19,20],
  .capacity [1,3,7,10,20],
  .capacity [1,3,9,10,20],
  .capacity [1,3,10,17,20],
  .capacity [1,4,5,7,10],
  .capacity [1,4,5,7,14],
  .capacity [1,4,5,7,19],
  .capacity [1,4,5,7,20],
  .capacity [1,4,5,8,10],
  .capacity [1,4,5,8,14],
  .capacity [1,4,5,8,19],
  .capacity [1,4,5,8,20]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,4,5,9,10],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,9,19],
  .capacity [1,4,5,10,13],
  .capacity [1,4,5,10,14],
  .capacity [1,4,5,10,17],
  .capacity [1,4,5,10,19],
  .capacity [1,4,5,10,20],
  .capacity [1,4,5,13,19],
  .capacity [1,4,5,14,19],
  .capacity [1,4,5,14,20],
  .capacity [1,4,7,8,10],
  .capacity [1,4,7,9,10],
  .capacity [1,4,7,10,13],
  .capacity [1,4,7,10,20],
  .capacity [1,4,8,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,4,9,10,20],
  .capacity [1,4,9,19,20],
  .capacity [1,4,10,14,20],
  .capacity [1,4,10,17,20],
  .capacity [1,4,10,19,20],
  .capacity [1,4,14,19,20],
  .capacity [1,5,7,9,10],
  .capacity [1,5,7,9,19],
  .capacity [1,5,7,10,14],
  .capacity [1,5,7,10,17],
  .capacity [1,5,7,10,19],
  .capacity [1,5,7,14,19],
  .capacity [1,5,7,19,20],
  .capacity [1,5,8,10,14],
  .capacity [1,5,8,14,19],
  .capacity [1,5,8,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,5,9,10,14],
  .capacity [1,5,9,10,19],
  .capacity [1,5,9,14,19],
  .capacity [1,5,10,14,17],
  .capacity [1,5,10,14,19],
  .capacity [1,5,10,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource5 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource6 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource7 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource8 s hm)
noncomputable def units : List Lit := scl [-1,-7,12,-19,28]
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

end FLTrial.K9RefinedL00101

namespace FLTrial.K9L000011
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
  scl [-141,-142,-143,-144,-157,-156,-175],
  scl [-127,-160,-159,-158,-177,-176,-201],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [227,19,20],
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
  scl [242,116,117,118,119,120],
  scl [-223,-224,-225,-227,-229],
  scl [-223,-224,-225,-227,-230],
  scl [-223,-224,-225,-227,-231]
]
noncomputable def baseTableC1 : List Clause := [
  scl [-223,-224,-225,-227,-232],
  scl [-223,-224,-225,-227,-233],
  scl [-223,-224,-225,-227,-234],
  scl [-223,-224,-225,-227,-235],
  scl [-223,-224,-225,-227,-236],
  scl [-223,-224,-225,-227,-237],
  scl [-223,-224,-225,-227,-240],
  scl [-223,-224,-225,-227,-242],
  scl [-223,-225,-227,-229,-230],
  scl [-223,-225,-227,-229,-232],
  scl [-223,-225,-227,-229,-233],
  scl [-223,-225,-227,-230,-231],
  scl [-223,-225,-227,-230,-232],
  scl [-223,-225,-227,-230,-233],
  scl [-223,-225,-227,-230,-237],
  scl [-223,-225,-227,-231,-232],
  scl [-223,-225,-227,-231,-233],
  scl [-223,-225,-227,-232,-233],
  scl [-223,-225,-227,-232,-237],
  scl [-223,-225,-227,-232,-240]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-225,-227,-233,-234],
  scl [-223,-225,-227,-233,-235],
  scl [-223,-225,-227,-233,-236],
  scl [-223,-225,-227,-233,-237],
  scl [-224,-225,-227,-229,-230],
  scl [-224,-225,-227,-229,-232],
  scl [-224,-225,-227,-229,-233],
  scl [-224,-225,-227,-229,-237],
  scl [-224,-225,-227,-230,-231],
  scl [-224,-225,-227,-230,-232],
  scl [-224,-225,-227,-230,-233],
  scl [-224,-225,-227,-230,-237],
  scl [-224,-225,-227,-231,-232],
  scl [-224,-225,-227,-231,-233],
  scl [-224,-225,-227,-232,-233],
  scl [-224,-225,-227,-232,-237],
  scl [-224,-225,-227,-233,-234],
  scl [-224,-225,-227,-233,-235],
  scl [-224,-225,-227,-233,-236],
  scl [-224,-225,-227,-233,-237]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-225,-227,-229,-230,-237],
  scl [-225,-227,-229,-231,-233],
  scl [-225,-227,-229,-232,-233],
  scl [-225,-227,-229,-232,-237],
  scl [-225,-227,-229,-233,-237],
  scl [-225,-227,-230,-231,-233],
  scl [-225,-227,-230,-231,-237],
  scl [-225,-227,-230,-232,-233],
  scl [-225,-227,-230,-232,-237],
  scl [-225,-227,-230,-233,-235],
  scl [-225,-227,-230,-233,-236],
  scl [-225,-227,-230,-233,-237],
  scl [-225,-227,-230,-235,-237],
  scl [-225,-227,-230,-236,-237],
  scl [-225,-227,-231,-232,-233],
  scl [-225,-227,-231,-232,-237],
  scl [-225,-227,-231,-233,-236],
  scl [-225,-227,-231,-233,-237],
  scl [-225,-227,-232,-233,-236],
  scl [-225,-227,-232,-233,-237]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-225,-227,-232,-235,-237],
  scl [-225,-227,-233,-235,-237],
  scl [-225,-227,-233,-236,-237],
  scl [-1],
  scl [-7],
  scl [-12],
  scl [-19],
  scl [16],
  scl [21]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [21,11], ⟨0, 0, [(11,-1),(21,1)]⟩),
  (scl [21,15], ⟨0, 0, [(15,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,29,16], ⟨0, 0, [(16,-1),(29,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [23,8], ⟨0, 0, [(8,-1),(23,1)]⟩),
  (scl [22,8], ⟨0, 0, [(8,-1),(22,1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩),
  (scl [38,24,8], ⟨0, 0, [(8,-1),(24,1),(38,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [32,24,16], ⟨0, 0, [(24,-1),(32,1)]⟩),
  (scl [38,29,16,8], ⟨0, 0, [(8,-1),(16,1),(29,-1),(38,1)]⟩),
  (scl [38,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(38,1)]⟩),
  (scl [16,9], ⟨0, 0, [(9,-1),(16,1)]⟩),
  (scl [16,14], ⟨0, 0, [(14,-1),(16,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [46,25,8], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [51,127,81,-71,16], ⟨71, 1, [(16,-1),(51,-1),(81,1),(127,1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [72,51,56], ⟨0, 0, [(51,-1),(56,1),(72,-1)]⟩),
  (scl [61,28,8,-144], ⟨144, 1, [(8,2),(28,1),(61,1)]⟩),
  (scl [61,-2,8], ⟨2, 1, [(8,1),(61,1)]⟩),
  (scl [61,28,8,-142], ⟨142, 1, [(8,1),(28,1),(61,1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩),
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [62,69,28,8], ⟨0, 0, [(62,1),(69,-1)]⟩),
  (scl [16,10], ⟨0, 0, [(10,-1),(16,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [60,78,37], ⟨0, 0, [(37,-1),(60,1),(78,-1)]⟩),
  (scl [69,25,8], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [3,8], ⟨0, 0, [(3,-1),(8,1)]⟩),
  (scl [-61,2,8], ⟨61, 1, [(2,1),(8,-1)]⟩),
  (scl [78,-49,2,37,8], ⟨49, 1, [(2,-1),(8,1),(37,1),(78,1)]⟩),
  (scl [78,-70,24,8], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩),
  (scl [2,28,-142], ⟨142, 1, [(2,1),(28,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [39,24,8], ⟨0, 0, [(8,-1),(24,1),(39,1)]⟩),
  (scl [69,2,39,8], ⟨0, 0, [(39,1),(69,-1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [51,26,8], ⟨0, 0, [(8,1),(26,-1),(51,-1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [2,22], ⟨0, 0, [(2,-1),(22,1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [42,39,21], ⟨0, 0, [(21,-1),(39,1),(42,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [45,35,21], ⟨0, 0, [(21,1),(35,-1),(45,-1)]⟩),
  (scl [47,45,21], ⟨0, 0, [(21,-1),(45,1),(47,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [41,36,21], ⟨0, 0, [(36,1),(41,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [52,32], ⟨0, 0, [(32,-1),(52,1)]⟩),
  (scl [56,68,32], ⟨0, 0, [(32,1),(56,1),(68,-1)]⟩),
  (scl [56,78,33,21], ⟨0, 0, [(33,1),(56,1),(78,-1)]⟩),
  (scl [73,47,21], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [32,23], ⟨0, 0, [(23,-1),(32,1)]⟩),
  (scl [77,47,21], ⟨0, 0, [(21,1),(47,-1),(77,-1)]⟩),
  (scl [53,33], ⟨0, 0, [(33,-1),(53,1)]⟩),
  (scl [53,37,16], ⟨0, 0, [(16,-1),(37,1),(53,1)]⟩),
  (scl [52,33,16], ⟨0, 0, [(33,-1),(52,1)]⟩),
  (scl [58,33,16], ⟨0, 0, [(16,1),(33,-1),(58,-1)]⟩),
  (scl [63,51,68,32], ⟨0, 0, [(32,1),(51,1),(63,1),(68,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [54,78,32,16], ⟨0, 0, [(32,1),(54,-1),(78,-1)]⟩),
  (scl [51,54,66,32], ⟨0, 0, [(32,1),(51,1),(54,-1),(66,1)]⟩),
  (scl [54,-61,47,21,16], ⟨61, 1, [(16,1),(21,-1),(47,1),(54,-1)]⟩),
  (scl [61,78,47,32,21], ⟨0, 0, [(32,1),(47,-1),(61,1),(78,-1)]⟩),
  (scl [51,120,32], ⟨0, 0, [(32,1),(51,1),(120,-1)]⟩),
  (scl [116,51,78,47,32,28,21], ⟨0, 0, [(21,-1),(32,1),(116,1)]⟩),
  (scl [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩),
  (scl [51,38,21,16], ⟨0, 0, [(16,1),(21,-1),(38,1),(51,-1)]⟩),
  (scl [47,34,21,16], ⟨0, 0, [(16,1),(21,-1),(34,-1),(47,1)]⟩),
  (scl [51,-12,33,21,16], ⟨12, 1, [(16,-1),(21,1),(33,1),(51,1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [116,51,53,32,28,21,16], ⟨0, 0, [(32,1),(51,1),(116,1)]⟩),
  (scl [63,51,66,32,21], ⟨0, 0, [(21,-1),(63,1),(66,1)]⟩),
  (scl [116,51,58,32,28,21], ⟨0, 0, [(32,1),(51,1),(116,1)]⟩),
  (scl [57,51,66,32,21], ⟨0, 0, [(32,1),(57,1),(66,1)]⟩),
  (scl [51,69,21,16], ⟨0, 0, [(16,-1),(21,1),(51,1),(69,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [65,47,21,16], ⟨0, 0, [(16,-1),(21,1),(47,-1),(65,1)]⟩),
  (scl [60,75,51,32,16], ⟨0, 0, [(32,1),(51,1),(60,1),(75,-1)]⟩),
  (scl [75,51,55,32,21,16], ⟨0, 0, [(32,1),(55,-1),(75,-1)]⟩),
  (scl [75,59,47,32,16], ⟨0, 0, [(32,1),(47,-1),(59,1),(75,-1)]⟩),
  (scl [75,62,51,47,32,21,16], ⟨0, 0, [(16,1),(47,-1),(62,1),(75,-1)]⟩),
  (scl [75,61,51,47,32,21], ⟨0, 0, [(32,1),(47,-1),(61,1),(75,-1)]⟩),
  (scl [75,57,51,32,21,16], ⟨0, 0, [(32,1),(57,1),(75,-1)]⟩),
  (scl [75,63,51,32,21,16], ⟨0, 0, [(32,1),(51,1),(63,1),(75,-1)]⟩),
  (scl [75,81,46], ⟨0, 0, [(46,1),(75,1),(81,-1)]⟩),
  (scl [51,78,81,46], ⟨0, 0, [(46,1),(51,1),(78,1),(81,-1)]⟩),
  (scl [73,46], ⟨0, 0, [(46,-1),(73,1)]⟩),
  (scl [77,59,46,32,16], ⟨0, 0, [(32,1),(46,-1),(59,1),(77,-1)]⟩),
  (scl [51,102,22,21], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩),
  (scl [51,103,22,21], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [51,104,22], ⟨0, 0, [(22,1),(51,1),(104,-1)]⟩),
  (scl [51,117,32,28,21], ⟨0, 0, [(21,-1),(32,1),(117,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [51,118,32,28,21], ⟨0, 0, [(21,-1),(32,1),(118,-1)]⟩),
  (scl [77,51,55,32,21,16], ⟨0, 0, [(32,1),(55,-1),(77,-1)]⟩),
  (scl [77,62,51,46,32,21,16], ⟨0, 0, [(16,1),(46,-1),(62,1),(77,-1)]⟩),
  (scl [74,62,51,46,32,16], ⟨0, 0, [(32,1),(46,-1),(51,1),(62,1),(74,1)]⟩),
  (scl [57,51,65,32,21], ⟨0, 0, [(32,1),(57,1),(65,1)]⟩),
  (scl [74,51,55,32,21,16], ⟨0, 0, [(32,1),(55,-1),(74,1)]⟩),
  (scl [60,74,51,32,16], ⟨0, 0, [(32,1),(51,1),(60,1),(74,1)]⟩),
  (scl [60,77,51,32,21,16], ⟨0, 0, [(32,1),(60,1),(77,-1)]⟩),
  (scl [74,59,46,32,21,16], ⟨0, 0, [(21,-1),(32,1),(46,-1),(59,1),(74,1)]⟩),
  (scl [74,61,51,46,32], ⟨0, 0, [(32,1),(46,-1),(51,1),(61,1),(74,1)]⟩),
  (scl [77,61,51,46,32,21], ⟨0, 0, [(32,1),(46,-1),(61,1),(77,-1)]⟩),
  (scl [77,51,54,32,21,16], ⟨0, 0, [(32,1),(54,-1),(77,-1)]⟩),
  (scl [74,51,54,32,16], ⟨0, 0, [(32,1),(51,1),(54,-1),(74,1)]⟩),
  (scl [60,78,32,16], ⟨0, 0, [(32,1),(60,1),(78,-1)]⟩),
  (scl [46,36,21,16], ⟨0, 0, [(36,1),(46,1)]⟩),
  (scl [59,-71,33,16], ⟨71, 1, [(16,-1),(33,1),(59,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [80,127,21], ⟨0, 0, [(21,-1),(80,-1),(127,1)]⟩),
  (scl [51,3,28,21], ⟨0, 0, [(3,-1),(21,1),(28,-1),(51,1)]⟩),
  (scl [3,23], ⟨0, 0, [(3,-1),(23,1)]⟩),
  (scl [81,2,21], ⟨0, 0, [(2,-1),(21,1),(81,1)]⟩),
  (scl [3,37,-163], ⟨163, 1, [(3,1),(37,1)]⟩),
  (scl [3,45,25], ⟨0, 0, [(3,-1),(25,1),(45,1)]⟩),
  (scl [3,42,25,21], ⟨0, 0, [(3,-1),(21,1),(25,1),(42,-1)]⟩),
  (scl [29,8,-127], ⟨127, 1, [(8,1),(29,1)]⟩),
  (scl [127,2,-159], ⟨159, 1, [(2,1),(127,1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [37,28,8,-141], ⟨141, 1, [(8,1),(28,1),(37,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [77,142,46,37,28,8], ⟨0, 0, [(46,1),(77,1),(142,-1)]⟩),
  (scl [3,43,25], ⟨0, 0, [(3,-1),(25,1),(43,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [3,22], ⟨0, 0, [(3,-1),(22,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [44,36,21], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [158,8,-160], ⟨160, 1, [(8,-2),(158,1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [66,8,201,-160], ⟨160, 1, [(8,-1),(66,-1),(201,1)]⟩),
  (scl [56,96,8], ⟨0, 0, [(56,1),(96,-1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [69,30,8], ⟨0, 0, [(30,1),(69,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [127,160,159,-70,34,8], ⟨70, 1, [(8,1),(34,-1),(127,-1),(159,-1),(160,1)]⟩),
  (scl [127,159,34,-176], ⟨176, 1, [(34,1),(127,1),(159,1)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [54,49,28,16,8,-144], ⟨144, 1, [(8,2),(16,1),(28,1),(49,-1),(54,-1)]⟩),
  (scl [54,49,28,16,8,-157], ⟨157, 1, [(8,2),(16,2),(28,1),(49,-1),(54,-1)]⟩),
  (scl [75,57,28,16,8], ⟨0, 0, [(8,-1),(16,1),(57,1),(75,-1)]⟩),
  (scl [157,2,33,-143], ⟨143, 1, [(2,1),(33,-1),(157,1)]⟩),
  (scl [141,2,33,-157], ⟨157, 1, [(2,1),(33,1),(141,1)]⟩),
  (scl [141,28,8,-37], ⟨37, 1, [(8,-1),(28,-1),(141,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [144,142,43,35,28], ⟨0, 0, [(28,-1),(35,1),(43,2),(142,1),(144,-1)]⟩),
  (scl [3,29,-142], ⟨142, 1, [(3,1),(29,1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩),
  (scl [43,8,-26], ⟨26, 1, [(8,1),(43,-1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [3,32], ⟨0, 0, [(3,-1),(32,1)]⟩),
  (scl [3,38,24], ⟨0, 0, [(3,-1),(24,1),(38,1)]⟩),
  (scl [143,2,-141], ⟨141, 1, [(2,-2),(143,1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [32,31], ⟨0, 0, [(31,1),(32,1)]⟩),
  (scl [2,34,23,16], ⟨0, 0, [(2,-1),(16,1),(23,1),(34,-1)]⟩),
  (scl [59,142,16], ⟨0, 0, [(16,1),(59,1),(142,-1)]⟩),
  (scl [142,-69,16], ⟨69, 1, [(16,-1),(142,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [157,142,-8,16], ⟨8, 1, [(16,-1),(142,-1),(157,1)]⟩),
  (scl [158,16,-177], ⟨177, 1, [(16,2),(158,1)]⟩),
  (scl [5,16], ⟨0, 0, [(5,-1),(16,1)]⟩),
  (scl [63,69,41,16], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [69,58,32,16], ⟨0, 0, [(16,-1),(32,1),(58,1),(69,-1)]⟩),
  (scl [53,69,32], ⟨0, 0, [(32,1),(53,-1),(69,-1)]⟩),
  (scl [72,2,16], ⟨0, 0, [(2,-1),(16,1),(72,1)]⟩),
  (scl [70,176,8,-158], ⟨158, 1, [(8,1),(70,1),(176,1)]⟩),
  (scl [63,78,141,28,16,8], ⟨0, 0, [(16,1),(63,1),(78,-1),(141,-1)]⟩),
  (scl [78,41,2,30,8], ⟨0, 0, [(2,-1),(30,1),(41,1),(78,1)]⟩),
  (scl [41,27,8], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [-54,41,2,8], ⟨54, 1, [(2,-1),(8,1),(41,1)]⟩),
  (scl [75,47,2], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [60,66,21], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [60,67,21,8], ⟨0, 0, [(8,-1),(21,1),(60,-1),(67,1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [68,78,21], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [74,142,46,21], ⟨0, 0, [(21,1),(46,1),(74,-1),(142,-1)]⟩),
  (scl [54,65], ⟨0, 0, [(54,-1),(65,1)]⟩),
  (scl [65,42,21], ⟨0, 0, [(42,-1),(65,1)]⟩),
  (scl [70,42,21], ⟨0, 0, [(21,1),(42,-1),(70,-1)]⟩),
  (scl [51,142,21], ⟨0, 0, [(21,1),(51,1),(142,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [32,26,21,16], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [37,26,21,16], ⟨0, 0, [(16,1),(26,-1),(37,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [41,26,21], ⟨0, 0, [(26,-1),(41,1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [60,72,16,-33], ⟨33, 1, [(16,1),(60,-1),(72,1)]⟩),
  (scl [4,16], ⟨0, 0, [(4,-1),(16,1)]⟩),
  (scl [3,38,28,16], ⟨0, 0, [(3,-1),(16,1),(28,-1),(38,1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [65,-81,46,21,16], ⟨81, 1, [(16,1),(21,-1),(46,1),(65,-1)]⟩),
  (scl [51,28,21,8], ⟨0, 0, [(8,-1),(21,1),(28,-1),(51,1)]⟩),
  (scl [80,45,21,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(80,-1)]⟩),
  (scl [62,67,42,16], ⟨0, 0, [(16,1),(42,-1),(62,1),(67,-1)]⟩),
  (scl [69,42,21], ⟨0, 0, [(21,1),(42,-1),(69,-1)]⟩),
  (scl [42,34,21,8], ⟨0, 0, [(8,-1),(21,1),(34,1),(42,-1)]⟩),
  (scl [63,67,38,21,16], ⟨0, 0, [(16,1),(21,-1),(38,1),(63,1),(67,-1)]⟩),
  (scl [52,67,21,16,8], ⟨0, 0, [(8,-1),(52,1)]⟩),
  (scl [67,55,8], ⟨0, 0, [(8,-1),(55,1),(67,1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [58,38,16], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [60,75,141,33,21], ⟨0, 0, [(21,-1),(33,1),(60,1),(75,-1)]⟩),
  (scl [54,141,41,33,21,16,8,-175], ⟨175, 1, [(8,2),(16,-2),(21,2),(33,2),(41,4),(54,-2),(141,3)]⟩),
  (scl [75,62,141,41,33,21,16], ⟨0, 0, [(16,2),(21,-1),(41,-1),(62,1),(75,-1)]⟩),
  (scl [57,69,141,41,33,21,16], ⟨0, 0, [(21,1),(57,1),(69,-1),(141,-1)]⟩),
  (scl [75,55,141,33], ⟨0, 0, [(33,1),(55,-1),(75,-1)]⟩),
  (scl [62,67,141,41,33,21], ⟨0, 0, [(21,1),(33,-1),(41,1),(62,-1),(67,1),(141,-1)]⟩),
  (scl [3,42,34,21], ⟨0, 0, [(3,-1),(21,1),(34,1),(42,-1)]⟩),
  (scl [67,42,2], ⟨0, 0, [(2,-1),(42,1),(67,1)]⟩),
  (scl [56,142,41,32,21], ⟨0, 0, [(21,1),(32,1),(41,1),(56,1),(142,-3)]⟩),
  (scl [55,142,41,32,21], ⟨0, 0, [(21,1),(32,1),(41,1),(55,-1),(142,-2)]⟩),
  (scl [62,142,32,16], ⟨0, 0, [(16,1),(32,1),(62,1),(142,-2)]⟩),
  (scl [61,142,2,-144], ⟨144, 1, [(2,1),(61,-1),(142,1)]⟩),
  (scl [61,142,41,2,37,-156], ⟨156, 1, [(2,2),(37,1),(41,2),(61,-3),(142,3)]⟩),
  (scl [62,142,37,16], ⟨0, 0, [(16,1),(62,1),(142,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [57,142,41,21], ⟨0, 0, [(21,1),(41,1),(57,1),(142,-2)]⟩),
  (scl [51,30,21,16], ⟨0, 0, [(16,1),(21,-1),(30,1),(51,-1)]⟩),
  (scl [41,27,21], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [46,25,16], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [47,25,21,16], ⟨0, 0, [(16,1),(21,-1),(25,-1),(47,1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [44,26,21], ⟨0, 0, [(21,1),(26,-1),(44,-1)]⟩),
  (scl [2,35,24,21], ⟨0, 0, [(2,-1),(21,1),(24,1),(35,-1)]⟩),
  (scl [78,142,41,2,16,-143], ⟨143, 1, [(2,2),(16,1),(41,-1),(78,-1),(142,1)]⟩),
  (scl [72,74,44,21,16], ⟨0, 0, [(21,-1),(72,1),(74,1)]⟩),
  (scl [80,44,21,16], ⟨0, 0, [(16,1),(21,-1),(44,1),(80,-1)]⟩),
  (scl [70,62,41,16], ⟨0, 0, [(16,1),(41,-1),(62,1),(70,-1)]⟩),
  (scl [62,66,41,21,16], ⟨0, 0, [(16,1),(21,-1),(41,-1),(62,1),(66,1)]⟩),
  (scl [69,2,33,16,8,-143], ⟨143, 1, [(2,1),(8,1),(16,2),(33,-1),(69,1)]⟩),
  (scl [42,33,21,8], ⟨0, 0, [(8,-1),(21,1),(33,1),(42,-1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [70,127,159,47,21,16], ⟨0, 0, [(16,1),(21,-1),(47,1),(70,1),(127,1),(159,-1)]⟩),
  (scl [70,127,159,46,16], ⟨0, 0, [(16,1),(46,1),(70,1),(127,2),(159,-2)]⟩),
  (scl [127,66,159,46,21,16], ⟨0, 0, [(16,1),(21,1),(46,1),(66,-1),(127,2),(159,-2)]⟩),
  (scl [68,2,21,16], ⟨0, 0, [(2,-2),(16,1),(21,1),(68,1)]⟩),
  (scl [67,159,21,16], ⟨0, 0, [(16,1),(21,1),(67,1),(159,-1)]⟩),
  (scl [176,21,-201], ⟨201, 1, [(21,1),(176,1)]⟩),
  (scl [80,2,38,21,16,8], ⟨0, 0, [(16,1),(21,-1),(38,1),(80,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [80,2,29,21], ⟨0, 0, [(2,1),(21,-1),(29,1),(80,-1)]⟩),
  (scl [65,55,21], ⟨0, 0, [(55,-1),(65,1)]⟩),
  (scl [53,69,8], ⟨0, 0, [(8,-1),(53,1),(69,1)]⟩),
  (scl [54,66,21,8], ⟨0, 0, [(8,-1),(21,1),(54,1),(66,-1)]⟩),
  (scl [69,59], ⟨0, 0, [(59,1),(69,-1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [54,67,21,8], ⟨0, 0, [(8,-2),(21,1),(54,1),(67,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [38,26,21], ⟨0, 0, [(21,1),(26,-1),(38,-1)]⟩),
  (scl [75,142,21], ⟨0, 0, [(21,1),(75,1),(142,-1)]⟩),
  (scl [76,2,21], ⟨0, 0, [(2,-1),(21,1),(76,1)]⟩),
  (scl [32,25], ⟨0, 0, [(25,-1),(32,1)]⟩),
  (scl [21,6], ⟨0, 0, [(6,-1),(21,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [70,77,16], ⟨0, 0, [(70,1),(77,-1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩),
  (scl [70,54,-12], ⟨12, 1, [(54,1),(70,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [81,163,21], ⟨0, 0, [(21,1),(81,1),(163,-1)]⟩),
  (scl [47,2,-96], ⟨96, 1, [(2,1),(47,-1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [80,163,21], ⟨0, 0, [(21,1),(80,1),(163,-1)]⟩),
  (scl [80,2,21,-28], ⟨28, 1, [(2,-1),(21,1),(80,1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [78,55,33,21], ⟨0, 0, [(33,1),(55,-1),(78,-1)]⟩),
  (scl [73,48,21], ⟨0, 0, [(48,1),(73,1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [46,27,16], ⟨0, 0, [(27,1),(46,1)]⟩),
  (scl [46,26,16], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [-56,2,26], ⟨56, 1, [(2,1),(26,-1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-11],[89,90]),
  (scl [-15],[89,91]),
  (scl [-20],[89,92]),
  (scl [227],[424,87,6]),
  (scl [-13],[88,93]),
  (scl [-40],[88,94]),
  (scl [-33,-29],[88,96]),
  (scl [-32,-24],[88,106]),
  (scl [-38,-29,-8],[88,107]),
  (scl [-38,-28,-8],[88,108]),
  (scl [-9],[88,109]),
  (scl [-14],[88,110]),
  (scl [225],[433,86,426,423,5]),
  (scl [-50],[89,111]),
  (scl [-51,-42],[88,113]),
  (scl [-48,42],[88,116]),
  (scl [-80,-66],[88,120]),
  (scl [-51,-127,-81,71],[88,122]),
  (scl [-10],[88,140]),
  (scl [-42,-39],[89,163]),
  (scl [-45,-35],[89,167]),
  (scl [-47,-45],[89,168]),
  (scl [-47,-39],[89,170]),
  (scl [-41,-36],[89,172]),
  (scl [-56,-78,-33],[89,177]),
  (scl [-73,-47],[89,178]),
  (scl [-77,-47],[89,180]),
  (scl [-53,-37],[88,182])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-52,-33],[88,183]),
  (scl [-58,-33],[88,184]),
  (scl [-54,-78,-32],[88,186]),
  (scl [-54,61,-47],[89,88,188]),
  (scl [-61,-78,-47,-32],[89,189]),
  (scl [-116,-51,-78,-47,-32,-28],[89,191]),
  (scl [-51,-38],[89,88,193]),
  (scl [-47,-34],[89,88,194]),
  (scl [-51,-33],[86,89,88,195]),
  (scl [-37,33],[88,196]),
  (scl [-116,-51,-53,-32,-28],[89,88,197]),
  (scl [-63,-51,-66,-32],[89,198]),
  (scl [-116,-51,-58,-32,-28],[89,199]),
  (scl [-57,-51,-66,-32],[89,200]),
  (scl [-51,-69],[89,88,201]),
  (scl [-65,-47],[89,88,202]),
  (scl [-60,-75,-51,-32],[88,203]),
  (scl [-75,-51,-55,-32],[89,88,204]),
  (scl [-75,-59,-47,-32],[88,205]),
  (scl [-75,-62,-51,-47,-32],[89,88,206]),
  (scl [-75,-61,-51,-47,-32],[89,207]),
  (scl [-75,-57,-51,-32],[89,88,208]),
  (scl [-75,-63,-51,-32],[89,88,209]),
  (scl [-77,-59,-46,-32],[88,213]),
  (scl [-51,-102,-22],[89,214]),
  (scl [-51,-103,-22],[89,215]),
  (scl [-51,-117,-32,-28],[89,217]),
  (scl [-51,-118,-32,-28],[89,218])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-77,-51,-55,-32],[89,88,219]),
  (scl [-77,-62,-51,-46,-32],[89,88,220]),
  (scl [-74,-62,-51,-46,-32],[88,221]),
  (scl [-57,-51,-65,-32],[89,222]),
  (scl [-74,-51,-55,-32],[89,88,223]),
  (scl [-60,-74,-51,-32],[88,224]),
  (scl [-60,-77,-51,-32],[89,88,225]),
  (scl [-74,-59,-46,-32],[89,88,226]),
  (scl [-77,-61,-51,-46,-32],[89,228]),
  (scl [-77,-51,-54,-32],[89,88,229]),
  (scl [-74,-51,-54,-32],[88,230]),
  (scl [-60,-78,-32],[88,231]),
  (scl [-46,-36],[89,88,232]),
  (scl [-59,71,-33],[88,233]),
  (scl [-33,37],[88,234]),
  (scl [-81,75,-41],[88,235]),
  (scl [47,-41],[89,88,236]),
  (scl [-24,29],[88,237]),
  (scl [-80,-127],[89,238]),
  (scl [-51,-3,-28],[89,239]),
  (scl [-81,-2],[89,241]),
  (scl [-3,-42,-25],[89,244]),
  (scl [-44,-35],[89,257]),
  (scl [-44,-36],[89,258]),
  (scl [-54,-49,-28,-8,144],[88,276]),
  (scl [-54,-49,-28,-8,157],[88,277]),
  (scl [-75,-57,-28,-8],[88,278]),
  (scl [-2,-34,-23],[88,295])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-59,-142],[88,296]),
  (scl [-142,69],[88,297]),
  (scl [-157,-142,8],[88,298]),
  (scl [-158,177],[88,299]),
  (scl [-5],[88,300]),
  (scl [-63,-69,-41],[88,301]),
  (scl [-69,-58,-32],[88,302]),
  (scl [-72,-2],[88,304]),
  (scl [-63,-78,-141,-28,-8],[88,306]),
  (scl [-60,-66],[89,314]),
  (scl [-79],[89,315]),
  (scl [-60,-67,-8],[89,316]),
  (scl [-68,-78],[89,318]),
  (scl [-74,-142,-46],[89,321]),
  (scl [-65,-42],[89,323]),
  (scl [-70,-42],[89,324]),
  (scl [-51,-142],[89,325]),
  (scl [-29,24],[88,326]),
  (scl [-127,51],[89,327]),
  (scl [-32,-26],[89,88,328]),
  (scl [-37,-26],[89,88,329]),
  (scl [-41,-26],[89,330]),
  (scl [-71],[84,88,331]),
  (scl [-60,-72,33],[88,332]),
  (scl [-4],[88,333]),
  (scl [-3,-38,-28],[88,334]),
  (scl [44,-127],[88,335]),
  (scl [-65,81,-46],[89,88,336])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-51,-28,-8],[89,337]),
  (scl [-80,-45],[89,88,338]),
  (scl [-62,-67,-42],[88,339]),
  (scl [-69,-42],[89,340]),
  (scl [-42,-34,-8],[89,341]),
  (scl [-63,-67,-38],[89,88,342]),
  (scl [-52,-67,-8],[89,88,343]),
  (scl [-64],[88,345]),
  (scl [-58,-38],[88,346]),
  (scl [-60,-75,-141,-33],[89,348]),
  (scl [-54,-141,-41,-33,-8,175],[89,88,349]),
  (scl [-75,-62,-141,-41,-33],[89,88,350]),
  (scl [-57,-69,-141,-41,-33],[89,88,351]),
  (scl [-62,-67,-141,-41,-33],[89,353]),
  (scl [-3,-42,-34],[89,354]),
  (scl [-56,-142,-41,-32],[89,356]),
  (scl [-55,-142,-41,-32],[89,357]),
  (scl [-62,-142,-32],[88,358]),
  (scl [-62,-142,-37],[88,361]),
  (scl [-57,-142,-41],[89,362]),
  (scl [-51,-30],[89,88,363]),
  (scl [-41,-27],[89,364]),
  (scl [-46,-25],[88,366]),
  (scl [-47,-25],[89,88,367]),
  (scl [-44,-27],[89,368]),
  (scl [-44,-26],[89,369]),
  (scl [-2,-35,-24],[89,370]),
  (scl [-78,-142,-41,-2,143],[88,371])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-72,-74,-44],[89,88,372]),
  (scl [-80,-44],[89,88,373]),
  (scl [-70,-62,-41],[88,374]),
  (scl [-62,-66,-41],[89,88,375]),
  (scl [-69,-2,-33,-8,143],[88,376]),
  (scl [-42,-33,-8],[89,377]),
  (scl [-70,-127,-159,-47],[89,88,378]),
  (scl [-70,-127,-159,-46],[88,379]),
  (scl [-127,-66,-159,-46],[89,88,380]),
  (scl [-68,-2],[89,88,381]),
  (scl [-67,-159],[89,88,382]),
  (scl [-176,201],[89,383]),
  (scl [-80,-2,-38,-8],[89,88,384]),
  (scl [-49,41],[88,385]),
  (scl [-80,-2,-29],[89,386]),
  (scl [-65,-55],[89,387]),
  (scl [-54,-66,-8],[89,389]),
  (scl [-54,-67,-8],[89,393]),
  (scl [-38,-26],[89,394]),
  (scl [-75,-142],[89,395]),
  (scl [-76,-2],[89,396]),
  (scl [-6],[89,398]),
  (scl [-70,-77],[88,401]),
  (scl [-70,-54],[86,403]),
  (scl [-81,-163],[89,407]),
  (scl [-80,-163],[89,410]),
  (scl [-80,-2,28],[89,411]),
  (scl [-78,-55,-33],[89,413])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-73,-48],[89,414]),
  (scl [-46,-27],[88,416]),
  (scl [-46,-26],[88,417]),
  (scl [-47,37,39,36,38,32,230],[492,171,457,8]),
  (scl [47,42,48,231,44,45,232],[427,494,9,575,310,10]),
  (scl [-2,-142,-41,-37,-69,-8,-80],[459,149,588,566,312,360,359,249,544,280,1]),
  (scl [-142,-41,-37,-47,-69,-8,-80],[435,583,510,530,84,434,425,511,459,134,133,448,447,174,390,388,148,118,11,259,552,581,553,595,3,131,41,43,453,14,144,446,589,12]),
  (scl [-78,57,62,54,234,61,63,-37,59,53],[459,134,133,144,446,589,12]),
  (scl [2,-41,-37,-47,-69,24,29,-8,-233,76],[583,510,530,84,434,425,511,526,252,459,162,134,133,448,447,174,390,388,267,145,148,100,99,3,131,41,43,31,453,7,139,249,546,597,14,147,543,352,12]),
  (scl [-41,-37,-47,-69,-8,-80],[435,563,286,496,245,118,11,259,596,598,588,152]),
  (scl [-37,-28,-2,-46,236,49,-8,76],[152,519,581,212,150,250,14]),
  (scl [-2,142,-80],[588,152]),
  (scl [48,47,231,44,45,232],[494,575,10,594,311]),
  (scl [-38,54,55,52,62,60,-67,234,61],[248,125,284,542,347,539,12]),
  (scl [38,39,34,32,230,36,33,35],[8,459]),
  (scl [-48,236,235,234,61,69,-8,36,76,66,230],[528,541,135,437,275,391,590,418,441,166,520,521,538,14,143,518,13,517,536,540,344,579,603,567,604]),
  (scl [-67,55,60,62,-141,-28,59,58,52,53,54,77,73,74,236,234,61,-8,76],[119,125,248,14,12,514]),
  (scl [-68,77,73,74,236,76],[518,405,14]),
  (scl [-70,55,60,62,-33,54,234,61],[528,491,451,450,181,269,293,421,12]),
  (scl [55,60,62,-141,-28,-33,54,65,77,73,74,236,235,234,61,69,-8,76,66],[528,541,491,451,450,181,607,606,608,13,123,143,264,12,14,147]),
  (scl [-55,-141,-33,77,73,74,236,76],[352,589,14]),
  (scl [-60,-141,-37,-33,77,73,74,236,76],[144,543,14]),
  (scl [38,-41,-47,229,236,235,234,61,69,24,29,-8,36,76,66,230],[528,541,174,447,448,607,527,308,164,453,557,465,457,171,444,135,100,99,604,593,95,7,249,610,611,609,545,547,564,14,13,143]),
  (scl [-38,25,229,-8],[100,99,102,105,430,431,136,138,580,7]),
  (scl [-47,66,69,61,76,231,229,236,235,234,-8,230],[427,135,98,443,169,444,171,457,557,404,613,604,428,97,402,612,9]),
  (scl [-48,66,69,61,76,236,235,234,-8,230],[392,605]),
  (scl [66,69,61,76,231,229,236,235,234,-8,230,232],[135,614,494,575,615,10,255,112,490,399,406,415,602,402,97,613,604]),
  (scl [-44,34,35,-8,230],[135,142,153,501,402,604,97])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-66,-81,231,229,234,-8,230,232],[427,528,498,131,135,100,99,115,117,266,268,515,317,319,578,437,617,532,286,602,245,98,444,557,404,265,9,613,164,308,527,493,565,593,604,133,134,156,449,491,12,7,504]),
  (scl [-223,-8,-233,80,230,232],[434,425,516,427,135,41,42,43,44,31,37,15,121,498,131,618,616,141,145,291,537,532,286,274,437,245,602,98,444,404,593,9,598]),
  (scl [-47,231,229,236,-2,-8,230],[427,149,582,135,100,99,98,443,169,444,171,174,447,448,457,557,404,313,408,617,613,14,263,532,286,9,593,604,307,419,245,164,308,312,150,7,502,503,132,249,279,360,544,1]),
  (scl [-42,235,-2],[528,541,571,513,117,520,521,537,355,13]),
  (scl [-46,28,22,-237,36,30,33,38,230],[422,440,432,85,434,425,556,399,406,415,591,592,604,104,429,135,179,294,4,7,48]),
  (scl [47,46,48,232],[494,10,575]),
  (scl [-2,-237,36,30,142,33,38,48,230,232],[422,440,432,85,434,425,459,161,152,622,623,444,557,593,104,429,135,179,294,525,420,4,7,48]),
  (scl [-237,223,-51,230,232],[583,510,530,84,458,459,409,554,522,456,114,624,3,254,287,497,622,623,444,593]),
  (scl [-47,32,37,36,38,230],[444,593]),
  (scl [32,36,33,38,48,230,232],[459,626,623,399,406,415,604]),
  (scl [-22,240,-51],[192,474,475,216,16]),
  (scl [-61,-81,-46,-32,-51],[84,530,510,583,434,425,85,432,440,422,135,4,287,498,3,25,211,210,121,212,227,486,14]),
  (scl [-74,-68,61,58,53,234,-46,-32,-51],[185,176,124,175,480,482,483,485,488,12]),
  (scl [-68,61,58,53,236,234,78,75,76,-46,-32,-51],[212,175,124,176,185,630,14,473,478,479,484,487,12]),
  (scl [-70,61,58,53,236,234,78,75,76,-46,-32,-51],[212,175,247,269,293,584,585,421,14,480,482,485,12]),
  (scl [-72,61,58,53,-44,236,234,78,75,76,-46,-32,-51],[212,175,458,123,129,264,529,562,14,473,478,479,487,12]),
  (scl [-77,-65,61,58,53,234,-46,-32,-51],[481,577,322,292,290,261,175,473,479,12]),
  (scl [-65,61,58,53,236,234,78,75,76,-46,-32,-51],[212,175,261,290,292,322,577,481,634,14,480,485,12]),
  (scl [-81,47,-32,-51,232,242],[85,432,440,422,583,510,530,84,425,434,528,541,114,623,255,212,135,4,190,420,397,525,294,287,179,175,429,104,554,464,121,498,210,211,3,27,18,20,23,24,25,602,146,628,7,271,476,477,17,460,462,629,631,632,633,635,13,268,515,317,320,187,461,463,14,473,479,12]),
  (scl [-237,-51,230,232],[85,432,440,422,425,434,114,456,458,409,627,135,4,26,625]),
  (scl [-47,29,-8,229,231,-51],[427,495,402,534,159,100,99,554,256,436,443,557,9,164,308,7]),
  (scl [-223,127,-51,-230,232],[434,425,422,440,432,85,114,32,19,29,4,245,495,402,638,623,602,255]),
  (scl [47,229,231,29,28,22,23,-51,232],[495,554,114,623,255,556,591,592,602,7,365]),
  (scl [-44,25,229,29,28,22,23,30],[495,365,558,559,7]),
  (scl [-3,-51,-230,232],[422,440,432,85,434,425,427,554,522,256,436,148,240,254,497,283,4,495,49,45,640,443,557,641,9,164,527,555,7]),
  (scl [-224,3,80,-230],[434,425,583,510,530,84,516,19,52,3,15,498]),
  (scl [-47,229,236,231,-2,-8,-51],[582,174,447,448,313,638,14,245,523,151,246,568]),
  (scl [-2,-51,-230,232],[85,432,440,422,516,434,425,528,541,118,642,643,4,534,100,99,464,114,498,513,571,15,67,73,74,61,644,623,640,533,245,246,569,572,570,13])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-51,-230,232],[583,510,530,84,434,425,516,528,118,642,645,3,35,639,15,439]),
  (scl [-158,-176,-159,-127,-8],[573,260,509,2]),
  (scl [-45,34,32,230,-51],[409,458,456,127,442,604]),
  (scl [-230,3,-51],[434,425,516,583,510,530,84,118,646,69,33,15,3,498]),
  (scl [-237,-232,229,230,-51,29,34],[434,425,422,440,432,85,427,256,436,495,56,76,4,638,135,402,494,648,9]),
  (scl [-232,229,3,-51,29,34],[516,583,510,530,84,434,425,422,440,432,85,427,649,256,118,436,495,650,15,498,3,21,36,4,638,135,402,494,648,9]),
  (scl [229,28,3,-51,29,34],[516,422,440,432,85,583,510,530,84,425,434,649,409,554,458,456,118,114,495,651,627,637,135,294,525,397,420,15,4,179,498,7,3,628,27]),
  (scl [232,-229,3,-51],[516,422,440,432,85,425,434,583,510,530,84,649,409,458,456,118,114,627,637,135,15,4,498,18,3]),
  (scl [-229,3,-51],[434,425,516,583,510,530,84,118,653,64,30,15,3,498]),
  (scl [3,-51,29,34],[516,422,440,432,85,583,510,530,84,425,434,409,522,458,456,118,114,649,654,651,652,627,637,534,271,152,476,477,175,190,15,4,3,121,28,23,25,636,17,174,447,448,460,462,455,14,147,466,467,468,469,470,472,471,12,453]),
  (scl [232,32,-51],[409,458,456,114,646,627]),
  (scl [-51,29,34],[422,440,432,85,434,425,427,436,456,458,256,409,459,655,148,287,4,656,50,53,626,648,494,9,153,500,604]),
  (scl [33,38,36,232,230,32,34],[627,437,441,166,604]),
  (scl [-163,237],[516,586,587,15]),
  (scl [-38,231,229,-3,29],[427,254,240,495,102,136,138,142,531,580,7,253,243,499,251,9]),
  (scl [-3,29,34],[435,422,440,432,85,434,425,427,657,11,148,287,4,47,51,54,55,60,659,242,492,660,658,137,165,445,501,309,9]),
  (scl [-224,3,-233],[434,425,583,510,530,84,516,427,22,47,51,54,55,57,58,59,60,3,498,582,621,15,437,535,563,412,601,602,506,507,581,98,174,447,448,620,291,14,9,508,561,553,511,289,280,627,175,551,549,512,303,452,454,489,550,12]),
  (scl [-80,-28,229,-41,-47,231,-37,230,232,3,-233],[85,432,440,422,583,510,530,84,434,425,662,4,438,259,599,507,152,132,3,41,42,43,616]),
  (scl [229,231,-33,230,232,3,-233,29],[427,85,432,440,422,583,510,530,84,516,434,425,662,4,400,285,495,402,160,274,567,9,437,602,492,158,157,95,100,99,7,663,619,3,498,620,15,83]),
  (scl [231,-33,230,232,3,-233,29],[85,432,440,422,427,434,425,583,510,530,84,516,662,4,400,285,567,437,160,274,492,495,402,602,9,664,65,31,3,498,15,599,601,507]),
  (scl [-33,230,232,3,-233,29],[85,432,440,422,434,425,583,510,530,84,516,662,4,100,99,495,95,157,158,160,492,567,400,437,665,77,78,37,62,3,7,498,582,152,15,507,581,595,575,150,600,623,174,447,448,14]),
  (scl [-231,-38,3,-233],[85,432,440,422,434,425,583,510,530,84,516,662,4,78,37,3,498,574,15]),
  (scl [-80,-38,230,232,3,-233],[85,432,440,422,583,510,530,84,434,425,667,291,662,4,431,438,259,588,3,131,31,41,42,43,616]),
  (scl [-38,230,232,3,-233,29],[85,432,440,422,583,510,530,84,516,434,425,662,4,100,99,495,102,431,136,138,580,667,668,619,3,498,15,65,82,83,7,621,620,112,437,623]),
  (scl [-36,232],[490,392,404,623]),
  (scl [230,232,29,34],[435,85,432,440,422,670,657,11,661,662,4,135,666,669,658]),
  (scl [232,29,34],[435,85,432,440,422,434,425,583,510,530,84,516,427,495,657,11,661,662,4,402,671,70,71,72,34,66,3,498,582,621,15,437,535,588,601,602,507,581,98,174,447,448,9,14,595,561,281,289]),
  (scl [29,34],[435,422,440,432,85,434,425,583,510,530,84,516,427,495,657,11,661,662,4,135,402,672,79,80,38,63,68,75,3,498,149,620,15,494,535,412,588,574,601,130,507,537,155,9,285,282,400,604])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-233,3,230,-232,34],[434,425,422,440,432,85,583,510,530,84,673,523,55,38,4,3,286,560,617]),
  (scl [-8,-51,230,34],[409,456,673,523,104,428,154,286,604,500]),
  (scl [3,230,34,-232],[516,84,530,510,583,425,434,85,432,440,422,435,674,11,118,675,4,21,56,3,15,498]),
  (scl [-3,-232,-29],[422,440,432,85,434,425,435,148,283,4,522,55,11]),
  (scl [3,-232,34],[435,425,434,676,649,68,11]),
  (scl [-232,34],[673,677,678]),
  (scl [34],[435,422,440,432,85,434,425,673,428,104,523,679,656,670,11,524,245,4,51,662,658,288]),
  (scl [-25],[680,101]),
  (scl [-31],[680,103]),
  (scl [-27],[680,126]),
  (scl [-26],[680,128]),
  (scl [-41],[680,173]),
  (scl [-47],[680,457]),
  (scl [-65],[680,270]),
  (scl [-46],[680,399]),
  (scl [-48],[435,680,422,440,432,85,114,437,11,538,548,4,662]),
  (scl [232],[689,688,686,623]),
  (scl [-233,-29,3],[690,434,425,583,510,530,84,516,80,38,3,498,576,15]),
  (scl [-2,69,80,-29],[516,690,434,425,422,440,432,85,680,528,687,541,498,513,571,15,56,81,4,245,246,273,572,573,647,305,272,13,262]),
  (scl [-29,3],[528,85,432,440,422,516,434,425,690,84,530,510,583,435,691,11,118,464,692,3,39,21,15,4,439,245]),
  (scl [-223,29],[690,434,425,435,422,440,432,85,684,683,682,681,495,38,40,21,30,11,628,4,554,99,534,7]),
  (scl [-51,3],[84,530,510,583,680,684,683,682,681,693,694,3,505,161,495,522,554,654,152,7]),
  (scl [3],[435,690,434,425,422,440,432,85,684,681,680,685,427,693,495,695,11,55,75,4,402,285,274,538,9]),
  (scl [-8],[696,148]),
  (scl [-23],[696,240]),
  (scl [-22],[696,254]),
  (scl [-29],[696,690,677]),
  (scl [224],[697,85,432,440,422,4])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-24],[700,495]),
  (scl [-233],[701,425,434,690,55]),
  (scl [-229],[701,425,434,690,46]),
  (scl [51],[703,435,11]),
  (scl [-30],[705,554]),
  (scl [-28],[705,696,497]),
  ([],[707,706,681,704,682,683,700,684,702,698,699,7])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L000011
namespace FLTrial.K9L000011
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,4,5,6,8,9,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨157,-2⟩,⟨156,-1⟩,⟨175,-1⟩],
  .ray [0,2,4,5,6,7,9,10,12] [⟨127,-2⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨177,-1⟩,⟨176,-2⟩,⟨201,-2⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .capacity [0,1,2,4,6],
  .capacity [0,1,2,4,7],
  .capacity [0,1,2,4,8],
  .capacity [0,1,2,4,9],
  .capacity [0,1,2,4,10],
  .capacity [0,1,2,4,11],
  .capacity [0,1,2,4,12],
  .capacity [0,1,2,4,13],
  .capacity [0,1,2,4,14],
  .capacity [0,1,2,4,17],
  .capacity [0,1,2,4,19],
  .capacity [0,2,4,6,7],
  .capacity [0,2,4,6,9],
  .capacity [0,2,4,6,10],
  .capacity [0,2,4,7,8]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,2,4,7,9],
  .capacity [0,2,4,7,10],
  .capacity [0,2,4,7,14],
  .capacity [0,2,4,8,9],
  .capacity [0,2,4,8,10],
  .capacity [0,2,4,9,10],
  .capacity [0,2,4,9,14],
  .capacity [0,2,4,9,17],
  .capacity [0,2,4,10,11],
  .capacity [0,2,4,10,12],
  .capacity [0,2,4,10,13],
  .capacity [0,2,4,10,14],
  .capacity [1,2,4,6,7],
  .capacity [1,2,4,6,9],
  .capacity [1,2,4,6,10],
  .capacity [1,2,4,6,14]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [1,2,4,7,8],
  .capacity [1,2,4,7,9],
  .capacity [1,2,4,7,10],
  .capacity [1,2,4,7,14],
  .capacity [1,2,4,8,9],
  .capacity [1,2,4,8,10],
  .capacity [1,2,4,9,10],
  .capacity [1,2,4,9,14],
  .capacity [1,2,4,10,11],
  .capacity [1,2,4,10,12],
  .capacity [1,2,4,10,13],
  .capacity [1,2,4,10,14],
  .capacity [2,4,6,7,14],
  .capacity [2,4,6,8,10],
  .capacity [2,4,6,9,10],
  .capacity [2,4,6,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [2,4,6,10,14],
  .capacity [2,4,7,8,10],
  .capacity [2,4,7,8,14],
  .capacity [2,4,7,9,10],
  .capacity [2,4,7,9,14],
  .capacity [2,4,7,10,12],
  .capacity [2,4,7,10,13],
  .capacity [2,4,7,10,14],
  .capacity [2,4,7,12,14],
  .capacity [2,4,7,13,14],
  .capacity [2,4,8,9,10],
  .capacity [2,4,8,9,14],
  .capacity [2,4,8,10,13],
  .capacity [2,4,8,10,14],
  .capacity [2,4,9,10,13],
  .capacity [2,4,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [2,4,9,12,14],
  .capacity [2,4,10,12,14],
  .capacity [2,4,10,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource5 s hm)
noncomputable def units : List Lit := scl [-1,-7,-12,-19,16,21]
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

end FLTrial.K9L000011

namespace FLTrial.K9RefinedL11101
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
  scl [-127,-128,-129,-130,-131,-135,-134],
  scl [-127,-128,-129,-130,-131,-135,-148],
  scl [-127,-128,-129,-130,-131,-149,-148],
  scl [-127,-128,-129,-130,-136,-149,-148],
  scl [-127,-128,-129,-130,-131,-135,-168],
  scl [-127,-128,-129,-130,-131,-149,-168],
  scl [-127,-128,-129,-130,-131,-169,-168],
  scl [-127,-128,-129,-130,-136,-149,-168],
  scl [-127,-128,-129,-130,-136,-169,-168],
  scl [-127,-128,-129,-130,-150,-169,-168],
  scl [-127,-128,-129,-130,-131,-135,-194],
  scl [-127,-128,-129,-130,-131,-149,-194],
  scl [-127,-128,-129,-130,-131,-169,-194],
  scl [-127,-128,-129,-130,-131,-195,-194],
  scl [-127,-128,-129,-130,-136,-149,-194],
  scl [-127,-128,-129,-130,-136,-169,-194],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [231,40,41,42,43,44,45]
]
noncomputable def baseTableC1 : List Clause := [
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-226,-227,-228,-231,-232],
  scl [-226,-227,-228,-231,-233],
  scl [-226,-227,-228,-231,-235],
  scl [-226,-227,-228,-231,-236],
  scl [-226,-227,-228,-231,-237],
  scl [-226,-227,-228,-231,-243],
  scl [-226,-227,-228,-232,-233],
  scl [-226,-227,-228,-232,-236],
  scl [-226,-227,-228,-232,-237],
  scl [-226,-227,-228,-232,-239]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-226,-227,-228,-232,-242],
  scl [-226,-227,-228,-232,-243],
  scl [-226,-227,-228,-233,-236],
  scl [-226,-227,-228,-233,-237],
  scl [-226,-227,-228,-233,-242],
  scl [-226,-227,-228,-233,-243],
  scl [-226,-227,-228,-236,-243],
  scl [-226,-227,-228,-240,-243],
  scl [-226,-227,-231,-232,-243],
  scl [-226,-227,-231,-235,-243],
  scl [-226,-227,-231,-242,-243],
  scl [-226,-227,-232,-236,-243],
  scl [-226,-227,-232,-242,-243],
  scl [-227,-228,-232,-233,-236],
  scl [-227,-228,-232,-233,-237],
  scl [-227,-228,-232,-236,-237],
  scl [-227,-228,-232,-236,-239],
  scl [-227,-228,-232,-236,-243],
  scl [-227,-228,-232,-237,-240],
  scl [-227,-228,-232,-237,-243]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-227,-228,-233,-236,-237],
  scl [-227,-228,-233,-236,-242],
  scl [-227,-228,-233,-237,-240],
  scl [-227,-228,-233,-237,-242],
  scl [-227,-228,-233,-237,-243],
  scl [-227,-228,-233,-240,-243],
  scl [-227,-228,-236,-240,-243],
  scl [-227,-232,-236,-239,-241],
  scl [-227,-232,-236,-239,-242],
  scl [-227,-232,-236,-239,-243],
  scl [-227,-232,-236,-242,-243],
  scl [-227,-232,-237,-242,-243],
  scl [-228,-233,-237,-240,-242],
  scl [-228,-233,-237,-242,-243],
  scl [1],
  scl [7],
  scl [12],
  scl [-19],
  scl [128]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [1,28,12,7,-130], ⟨130, 1, [(1,1),(7,2),(12,1),(28,1)]⟩),
  (scl [1,28,7,-129], ⟨129, 1, [(1,1),(7,2),(28,1)]⟩),
  (scl [1,28,16,12,7,-131], ⟨131, 1, [(1,1),(7,2),(12,1),(16,1),(28,1)]⟩),
  (scl [28,7,-127], ⟨127, 1, [(7,1),(28,1)]⟩),
  (scl [128,1,7,-28], ⟨28, 1, [(1,-1),(7,-1),(128,1)]⟩),
  (scl [128,130,1,-23], ⟨23, 1, [(1,1),(128,-2),(130,1)]⟩),
  (scl [-44,128,1,16], ⟨44, 1, [(1,-1),(16,-1),(128,1)]⟩),
  (scl [-61,1,12], ⟨61, 1, [(1,1),(12,-1)]⟩),
  (scl [127,40,1,12,7,-136], ⟨136, 1, [(1,1),(7,1),(12,1),(40,1),(127,2)]⟩),
  (scl [75,-47,1], ⟨47, 1, [(1,1),(75,-1)]⟩),
  (scl [46,44,1,16,12,7,-135], ⟨135, 1, [(1,1),(7,1),(12,1),(16,3),(44,2),(46,1)]⟩),
  (scl [127,48,21], ⟨0, 0, [(21,1),(48,1),(127,-1)]⟩),
  (scl [51,127,20], ⟨0, 0, [(20,-1),(51,-1),(127,1)]⟩),
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [127,105,50,7], ⟨0, 0, [(7,-1),(50,1),(105,1)]⟩),
  (scl [102,50,1,7], ⟨0, 0, [(50,-1),(102,1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [116,50,1,12,7], ⟨0, 0, [(50,-1),(116,1)]⟩),
  (scl [117,50,1,12,7], ⟨0, 0, [(12,1),(50,-1),(117,-1)]⟩),
  (scl [80,117,12,7], ⟨0, 0, [(80,1),(117,-1)]⟩),
  (scl [103,117,12], ⟨0, 0, [(103,1),(117,-1)]⟩),
  (scl [116,103,12], ⟨0, 0, [(103,1),(116,1)]⟩),
  (scl [105,20,7], ⟨0, 0, [(7,1),(20,-1),(105,-1)]⟩),
  (scl [74,55,12], ⟨0, 0, [(55,-1),(74,1)]⟩),
  (scl [73,61,127,17,12], ⟨0, 0, [(12,1),(17,-3),(61,1),(73,1),(127,1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [75,61,50,12], ⟨0, 0, [(12,-1),(50,1),(61,-1),(75,1)]⟩),
  (scl [76,61,127,50,12], ⟨0, 0, [(12,-2),(50,1),(61,-2),(76,2),(127,1)]⟩),
  (scl [74,61,50,17,12], ⟨0, 0, [(12,1),(17,-1),(50,-1),(61,1),(74,1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (scl [51,127,18], ⟨0, 0, [(18,-1),(51,-1),(127,1)]⟩),
  (scl [73,80,127,50,16,12,7,-168], ⟨168, 1, [(7,1),(12,1),(16,1),(50,3),(73,1),(80,2),(127,3)]⟩),
  (scl [127,12,-37], ⟨37, 1, [(12,-1),(127,1)]⟩),
  (scl [77,127,7,-100], ⟨100, 1, [(7,1),(77,1),(127,-1)]⟩),
  (scl [127,49,7,-101], ⟨101, 1, [(7,1),(49,1),(127,-1)]⟩),
  (scl [80,127,84,-49,16,7], ⟨49, 1, [(7,-1),(16,1),(80,-1),(84,-1),(127,1)]⟩),
  (scl [80,127,96,-49,7], ⟨49, 1, [(7,-1),(80,-1),(96,1),(127,1)]⟩),
  (scl [74,95,7], ⟨0, 0, [(74,-1),(95,1)]⟩),
  (scl [74,127,94,50,7], ⟨0, 0, [(50,1),(74,-1),(94,1)]⟩),
  (scl [74,100,50,7], ⟨0, 0, [(50,1),(74,-1),(100,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [74,127,99,50,7], ⟨0, 0, [(50,1),(74,-1),(99,-1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,51,127,130,12,7], ⟨0, 0, [(7,1),(12,1),(51,-1),(76,1),(127,2),(130,-1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [74,-84,16,7], ⟨84, 1, [(7,-1),(16,1),(74,1)]⟩),
  (scl [74,51,127,81,16,12,7,-135], ⟨135, 1, [(7,1),(12,1),(16,1),(51,-1),(74,1),(81,2),(127,3)]⟩),
  (scl [74,51,127,81,16,12,7,-134], ⟨134, 1, [(7,1),(12,1),(16,1),(51,-2),(74,1),(81,2),(127,4)]⟩),
  (scl [-74,96,7], ⟨74, 1, [(7,1),(96,-1)]⟩),
  (scl [51,-74,100,7], ⟨74, 1, [(7,1),(51,-1),(100,-1)]⟩),
  (scl [73,51,127,81,16,12,7,-149], ⟨149, 1, [(7,1),(12,1),(16,1),(51,-2),(73,1),(81,2),(127,4)]⟩),
  (scl [73,51,127,81,16,12,7,-148], ⟨148, 1, [(7,1),(12,1),(16,1),(51,-3),(73,1),(81,2),(127,5)]⟩),
  (scl [61,81,50,23,7], ⟨0, 0, [(23,-1),(50,1),(61,-1),(81,1)]⟩),
  (scl [51,98,28], ⟨0, 0, [(28,1),(51,-1),(98,1)]⟩),
  (scl [80,1,18], ⟨0, 0, [(1,1),(18,-1),(80,-1)]⟩),
  (scl [79,1,18], ⟨0, 0, [(1,1),(18,-2),(79,1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [127,100,1,28,17], ⟨0, 0, [(1,1),(17,-2),(28,-1),(100,-1),(127,1)]⟩),
  (scl [127,94,1,28,17], ⟨0, 0, [(1,1),(17,-4),(28,-1),(94,1),(127,2)]⟩),
  (scl [127,99,1,28,17], ⟨0, 0, [(1,1),(17,-3),(28,-1),(99,-1),(127,2)]⟩),
  (scl [77,127,1,17], ⟨0, 0, [(1,1),(17,-2),(77,-1),(127,1)]⟩),
  (scl [51,127,97,1,-101], ⟨101, 1, [(1,-1),(51,-1),(97,1),(127,1)]⟩),
  (scl [127,81,95,28,17], ⟨0, 0, [(17,-3),(28,-1),(81,1),(95,1),(127,2)]⟩),
  (scl [104,20,7], ⟨0, 0, [(7,1),(20,-1),(104,-1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [70,46,1], ⟨0, 0, [(1,-1),(46,1),(70,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [127,43,21], ⟨0, 0, [(21,1),(43,1),(127,-1)]⟩),
  (scl [68,1,21], ⟨0, 0, [(1,-1),(21,1),(68,1)]⟩),
  (scl [74,45,1,21], ⟨0, 0, [(21,-1),(45,1),(74,1)]⟩),
  (scl [73,45,1], ⟨0, 0, [(45,1),(73,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [73,42,1,21], ⟨0, 0, [(42,-1),(73,1)]⟩),
  (scl [74,41,1,21], ⟨0, 0, [(1,1),(21,-1),(41,-1),(74,1)]⟩),
  (scl [73,41,1], ⟨0, 0, [(41,-1),(73,1)]⟩),
  (scl [80,48,1], ⟨0, 0, [(48,1),(80,-1)]⟩),
  (scl [79,48,1], ⟨0, 0, [(48,1),(79,1)]⟩),
  (scl [103,47,1,7], ⟨0, 0, [(1,1),(47,-1),(103,-1)]⟩),
  (scl [127,104,47,1,7], ⟨0, 0, [(1,1),(7,1),(47,-1),(104,-1),(127,-1)]⟩),
  (scl [74,43,1], ⟨0, 0, [(43,1),(74,1)]⟩),
  (scl [74,97,28], ⟨0, 0, [(28,1),(74,1),(97,1)]⟩),
  (scl [95,50,1,17,7], ⟨0, 0, [(1,1),(7,1),(17,-2),(50,-1),(95,1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [74,80,17], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  (scl [80,127,20], ⟨0, 0, [(20,-1),(80,-1),(127,1)]⟩),
  (scl [127,103,20], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  (scl [127,102,129,48], ⟨0, 0, [(48,4),(102,1),(127,-4),(129,1)]⟩),
  (scl [127,103,129,48], ⟨0, 0, [(48,3),(103,-1),(127,-3),(129,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [116,127,20,7], ⟨0, 0, [(7,1),(20,-3),(116,1),(127,1)]⟩),
  (scl [127,117,20,7], ⟨0, 0, [(7,1),(20,-2),(117,-1),(127,1)]⟩),
  (scl [98,21,7], ⟨0, 0, [(7,-1),(21,1),(98,1)]⟩),
  (scl [127,98,50,7], ⟨0, 0, [(7,-2),(50,1),(98,2),(127,1)]⟩),
  (scl [127,128,97,50,7], ⟨0, 0, [(7,-1),(50,1),(97,1),(127,2),(128,-1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [127,102,20,7], ⟨0, 0, [(7,1),(20,-3),(102,1),(127,1)]⟩),
  (scl [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (scl [128,119,129,20,12], ⟨0, 0, [(12,1),(20,-2),(119,-1),(128,-1),(129,1)]⟩),
  (scl [120,20,12], ⟨0, 0, [(12,1),(20,-1),(120,-1)]⟩),
  (scl [81,1,20], ⟨0, 0, [(1,1),(20,-1),(81,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [67,1,-42], ⟨42, 1, [(1,1),(67,-1)]⟩),
  (scl [72,127,128,46], ⟨0, 0, [(46,1),(72,2),(127,3),(128,-2)]⟩),
  (scl [127,66,128,50,46], ⟨0, 0, [(46,1),(50,1),(66,-1),(127,1),(128,-1)]⟩),
  (scl [127,68,128,50,46], ⟨0, 0, [(46,1),(50,1),(68,1),(128,-1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [-53,40,1,12], ⟨53, 1, [(1,-1),(12,1),(40,1)]⟩),
  (scl [-81,1,21], ⟨81, 1, [(1,1),(21,-1)]⟩),
  (scl [71,1,-16], ⟨16, 1, [(1,1),(71,-1)]⟩),
  (scl [127,104,-80,7], ⟨80, 1, [(7,-1),(104,1),(127,1)]⟩),
  (scl [74,127,136,1,-148], ⟨148, 1, [(1,1),(74,1),(127,1),(136,1)]⟩),
  (scl [127,103,119,1,12], ⟨0, 0, [(12,-1),(103,-1),(119,1),(127,1)]⟩),
  (scl [127,105,117,1,12], ⟨0, 0, [(105,1),(117,-1)]⟩),
  (scl [116,127,105,1,12], ⟨0, 0, [(105,1),(116,1)]⟩),
  (scl [128,136,1,12,7,-40], ⟨40, 1, [(1,1),(7,-1),(12,-1),(128,-2),(136,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [69,128,12,7,-136], ⟨136, 1, [(7,1),(12,1),(69,-1),(128,2)]⟩),
  (scl [126,64,50,1], ⟨0, 0, [(50,-1),(64,1),(126,-1)]⟩),
  (scl [124,64,50,1,12,7], ⟨0, 0, [(50,-1),(64,1),(124,-1)]⟩),
  (scl [64,50,1,12,7,123], ⟨0, 0, [(50,-1),(64,1),(123,-1)]⟩),
  (scl [121,64,128,50,1,12,7], ⟨0, 0, [(50,-1),(64,1),(121,1)]⟩),
  (scl [125,64,50,1,12], ⟨0, 0, [(50,-1),(64,1),(125,-1)]⟩),
  (scl [64,122,128,50,1,12,7], ⟨0, 0, [(50,-1),(64,1),(122,-1)]⟩),
  (scl [120,-81,1,12], ⟨81, 1, [(1,1),(12,-1),(120,1)]⟩),
  (scl [97,1,21,-101], ⟨101, 1, [(1,-1),(21,1),(97,1)]⟩),
  (scl [-51,129,1,21,7], ⟨51, 1, [(1,-1),(7,-1),(21,-1),(129,1)]⟩),
  (scl [78,1,-19], ⟨19, 1, [(1,1),(78,-1)]⟩),
  (scl [-74,46,1,21], ⟨74, 1, [(1,-1),(21,1),(46,1)]⟩),
  (scl [72,127,-55,21,12], ⟨55, 1, [(12,1),(21,1),(72,-1),(127,-1)]⟩),
  (scl [77,1,-46], ⟨46, 1, [(1,1),(77,-1)]⟩),
  (scl [114,1,12,-100], ⟨100, 1, [(1,1),(12,-1),(114,1)]⟩),
  (scl [51,109,21,16,12,-89], ⟨89, 1, [(12,-1),(16,-1),(21,2),(51,1),(109,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [107,129,21,16,12,-169], ⟨169, 1, [(12,2),(16,1),(21,-1),(107,1),(129,2)]⟩),
  (scl [106,129,21,16,12,-194], ⟨194, 1, [(12,2),(16,1),(21,1),(106,1),(129,2)]⟩),
  (scl [106,129,16,12,-195], ⟨195, 1, [(12,2),(16,1),(106,1),(129,2)]⟩),
  (scl [169,21,-168], ⟨168, 1, [(21,1),(169,1)]⟩),
  (scl [51,108,-73,129,1,21,12], ⟨73, 1, [(1,-1),(12,1),(21,-2),(51,-1),(108,-1),(129,1)]⟩),
  (scl [51,113,-108], ⟨108, 1, [(51,1),(113,1)]⟩),
  (scl [112,129,16,12,-169], ⟨169, 1, [(12,2),(16,1),(112,-1),(129,2)]⟩),
  (scl [111,21,12], ⟨0, 0, [(12,-1),(21,1),(111,1)]⟩),
  (scl [89,21,16,-96], ⟨96, 1, [(16,1),(21,-1),(89,1)]⟩),
  (scl [-112,94,12], ⟨112, 1, [(12,1),(94,-1)]⟩),
  (scl [51,99,-73,129,1,21], ⟨73, 1, [(1,-1),(21,-1),(51,-1),(99,-1),(129,1)]⟩),
  (scl [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩),
  (scl [101,7,-19], ⟨19, 1, [(7,1),(101,-1)]⟩),
  (scl [127,47,21,7,-101], ⟨101, 1, [(7,1),(21,1),(47,-1),(127,-1)]⟩),
  (scl [127,115,-47,21,12], ⟨47, 1, [(12,1),(21,1),(115,-1),(127,-1)]⟩),
  (scl [110,21,7,-115], ⟨115, 1, [(7,-1),(21,1),(110,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [-44,51,65,46,1,21], ⟨44, 1, [(1,-1),(21,1),(46,1),(51,1),(65,-1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [127,122,1,21,12,7], ⟨0, 0, [(12,1),(21,-1),(122,-1)]⟩),
  (scl [1,21,12,7,123], ⟨0, 0, [(7,1),(21,-1),(123,-1)]⟩),
  (scl [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (scl [124,21,12,7], ⟨0, 0, [(12,1),(21,-1),(124,-1)]⟩),
  (scl [121,127,1,21,12,7], ⟨0, 0, [(21,-1),(121,1)]⟩),
  (scl [74,1,28,21,17], ⟨0, 0, [(1,1),(17,-1),(21,-1),(74,1)]⟩),
  (scl [44,37,12,-16], ⟨16, 1, [(12,1),(37,1),(44,-1)]⟩),
  (scl [75,-49,1,21], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  (scl [74,98,1,23,12], ⟨0, 0, [(23,-1),(74,1),(98,1)]⟩),
  (scl [74,1,21,-46], ⟨46, 1, [(1,1),(21,-1),(74,1)]⟩),
  (scl [64,128,130,46,1,-169], ⟨169, 1, [(1,-1),(46,1),(64,1),(128,2),(130,1)]⟩),
  (scl [64,128,130,-150], ⟨150, 1, [(64,1),(128,1),(130,1)]⟩),
  (scl [-44,126,128,1,21], ⟨44, 1, [(1,-1),(21,-1),(126,-1),(128,1)]⟩),
  (scl [73,127,40,1,28,12,-169], ⟨169, 1, [(1,2),(12,1),(28,-1),(40,1),(73,1),(127,4)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [81,1,-21], ⟨21, 1, [(1,1),(81,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [80,116,127,28,12], ⟨0, 0, [(80,1),(116,1)]⟩),
  (scl [103,50,7], ⟨0, 0, [(7,1),(50,-1),(103,-1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [127,118,-79,12,7], ⟨79, 1, [(7,1),(12,1),(118,-1),(127,-1)]⟩),
  (scl [80,127,136,1,123], ⟨0, 0, [(1,-1),(80,4),(123,-4),(127,-5),(136,1)]⟩),
  (scl [80,127,122,136,1], ⟨0, 0, [(80,1),(122,-1)]⟩),
  (scl [80,121,127,136,1], ⟨0, 0, [(1,-1),(80,1),(121,1),(127,-1),(136,1)]⟩),
  (scl [61,105,-70,47,44,37,7], ⟨70, 1, [(7,1),(37,-1),(44,1),(47,-1),(61,1),(105,-1)]⟩),
  (scl [127,65,1,12,7,-135], ⟨135, 1, [(1,2),(7,1),(12,1),(65,1),(127,2)]⟩),
  (scl [-44,127,65,46,1], ⟨44, 1, [(1,-1),(46,1),(65,-1),(127,1)]⟩),
  (scl [127,136,46,-149], ⟨149, 1, [(46,1),(127,1),(136,1)]⟩),
  (scl [127,136,50,46,-168], ⟨168, 1, [(46,1),(50,1),(127,2),(136,1)]⟩),
  (scl [74,50,46,1], ⟨0, 0, [(1,-1),(46,1),(50,1),(74,-1)]⟩),
  (scl [80,127,-50,128], ⟨50, 1, [(80,-1),(127,-1),(128,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [79,128,135,-168], ⟨168, 1, [(79,1),(128,1),(135,1)]⟩),
  (scl [61,51,44,37,28,21,-131], ⟨131, 1, [(21,5),(28,-1),(37,-2),(44,-1),(51,5),(61,1)]⟩),
  (scl [70,1,33,12,-19], ⟨19, 1, [(1,1),(12,1),(33,-1),(70,-1)]⟩),
  (scl [128,102,135,7,-194], ⟨194, 1, [(7,1),(102,1),(128,1),(135,1)]⟩),
  (scl [79,127,149,1,-194], ⟨194, 1, [(1,1),(79,1),(127,1),(149,1)]⟩),
  (scl [127,102,129,47], ⟨0, 0, [(47,-1),(102,1)]⟩),
  (scl [127,135,50,-148], ⟨148, 1, [(50,1),(127,1),(135,1)]⟩),
  (scl [53,124,50,1,7], ⟨0, 0, [(50,-1),(53,1),(124,-1)]⟩),
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩),
  (scl [73,128,131,-149], ⟨149, 1, [(73,1),(128,1),(131,1)]⟩),
  (scl [128,149,-73,131], ⟨73, 1, [(128,-1),(131,-1),(149,1)]⟩),
  (scl [128,99,131,7,-149], ⟨149, 1, [(7,1),(99,-1),(128,1),(131,1)]⟩),
  (scl [80,128,95,23,12,7,-100], ⟨100, 1, [(7,-1),(12,-1),(23,1),(80,-1),(95,-1),(128,1)]⟩),
  (scl [80,128,169,-194], ⟨194, 1, [(80,-1),(128,1),(169,1)]⟩),
  (scl [128,100,131,-65,23,12,7], ⟨65, 1, [(7,-1),(12,-2),(23,1),(100,-1),(128,-1),(131,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-28,130],[75,77,76,82]),
  (scl [-28,129],[75,76,83]),
  (scl [-28,-16,131],[75,77,76,84]),
  (scl [-28,127],[76,85]),
  (scl [28],[79,75,76,86]),
  (scl [130],[291,287]),
  (scl [129],[291,288]),
  (scl [127],[291,290]),
  (scl [23],[79,292,75,87]),
  (scl [44,-16],[79,75,88]),
  (scl [61],[75,77,89]),
  (scl [-40,136],[294,75,77,76,90]),
  (scl [-75,47],[75,91]),
  (scl [-46,-44,-16,135],[75,77,76,92]),
  (scl [-48,-21],[294,93]),
  (scl [-51,-20],[294,94]),
  (scl [-105,-50],[294,76,97]),
  (scl [-102,-50],[75,76,98]),
  (scl [-116,-50],[75,77,76,103]),
  (scl [-117,-50],[75,77,76,104]),
  (scl [-80,-117],[77,76,105]),
  (scl [-103,-117],[77,106]),
  (scl [-116,-103],[77,107]),
  (scl [-105,-20],[76,108]),
  (scl [-74,-55],[77,109]),
  (scl [-73,-17],[297,294,77,110]),
  (scl [-75,-50],[297,77,112]),
  (scl [-76,-50],[297,294,77,113])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-74,-50,-17],[297,77,114]),
  (scl [-51,-18],[294,118]),
  (scl [-73,-80,-50,-16,168],[294,77,76,119]),
  (scl [37],[294,77,120]),
  (scl [-77,100],[294,76,121]),
  (scl [-49,101],[294,76,122]),
  (scl [-80,-84,49,-16],[294,76,123]),
  (scl [-80,-96,49],[294,76,124]),
  (scl [-74,-95],[76,125]),
  (scl [-74,-94,-50],[294,76,126]),
  (scl [-74,-100,-50],[76,127]),
  (scl [-74,-99,-50],[294,76,128]),
  (scl [-76,-51],[294,292,77,76,130]),
  (scl [-74,84,-16],[76,132]),
  (scl [-74,-51,-81,-16,135],[294,77,76,133]),
  (scl [-74,-51,-81,-16,134],[294,77,76,134]),
  (scl [74,-96],[76,135]),
  (scl [-51,74,-100],[76,136]),
  (scl [-73,-51,-81,-16,149],[294,77,76,137]),
  (scl [-73,-51,-81,-16,148],[294,77,76,138]),
  (scl [-81,-50],[297,295,76,139]),
  (scl [-51,-98],[291,140]),
  (scl [-80,-18],[75,141]),
  (scl [-79,-18],[75,142]),
  (scl [-16,33],[318,144]),
  (scl [-100,-17],[294,75,291,145]),
  (scl [-94,-17],[294,75,291,146]),
  (scl [-99,-17],[294,75,291,147])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-77,-17],[294,75,148]),
  (scl [-51,-97,101],[294,75,149]),
  (scl [-81,-95,-17],[294,291,150]),
  (scl [-104,-20],[76,151]),
  (scl [-70,-46],[75,154]),
  (scl [-43,-21],[294,156]),
  (scl [-68,-21],[75,157]),
  (scl [-74,-45,-21],[75,158]),
  (scl [-73,-45],[75,159]),
  (scl [-73,-42,-21],[75,160]),
  (scl [-74,-41,-21],[75,161]),
  (scl [-73,-41],[75,162]),
  (scl [-80,-48],[75,163]),
  (scl [-79,-48],[75,164]),
  (scl [-103,-47],[75,76,165]),
  (scl [-104,-47],[294,75,76,166]),
  (scl [-74,-43],[75,167]),
  (scl [-74,-97],[291,168]),
  (scl [-95,-50,-17],[75,76,169]),
  (scl [-80,-20],[294,172]),
  (scl [-103,-20],[294,173]),
  (scl [-102,-48],[294,293,174]),
  (scl [-103,-48],[294,293,175]),
  (scl [-116,-20],[294,76,176]),
  (scl [-117,-20],[294,76,177]),
  (scl [-98,-21],[76,178]),
  (scl [-98,-50],[294,76,179]),
  (scl [-97,-50],[294,79,76,180])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-102,-20],[294,76,185]),
  (scl [-105,-119],[77,186]),
  (scl [-119,-20],[79,293,77,187]),
  (scl [-120,-20],[77,188]),
  (scl [-81,-20],[75,189]),
  (scl [-67,42],[75,194]),
  (scl [-72,-46],[294,79,195]),
  (scl [-66,-50,-46],[294,79,196]),
  (scl [-68,-50,-46],[294,79,197]),
  (scl [53,-40],[75,77,199]),
  (scl [81,-21],[75,200]),
  (scl [-71,16],[75,201]),
  (scl [-104,80],[294,76,202]),
  (scl [-74,-136,148],[294,75,203]),
  (scl [-103,-119],[294,75,77,204]),
  (scl [-105,-117],[294,75,77,205]),
  (scl [-116,-105],[294,75,77,206]),
  (scl [-136,40],[79,75,77,76,207]),
  (scl [-69,136],[79,77,76,208]),
  (scl [-126,-64,-50],[75,209]),
  (scl [-124,-64,-50],[75,77,76,210]),
  (scl [-64,-50,-123],[75,77,76,211]),
  (scl [-121,-64,-50],[79,75,77,76,212]),
  (scl [-125,-64,-50],[75,77,213]),
  (scl [-64,-122,-50],[79,75,77,76,214]),
  (scl [-120,81],[75,77,215]),
  (scl [-97,-21,101],[75,216]),
  (scl [51,-21],[293,75,76,217])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-78],[75,78,218]),
  (scl [74,-46,-21],[75,219]),
  (scl [-72,55,-21],[294,77,220]),
  (scl [-77,46],[75,221]),
  (scl [-114,100],[75,77,222]),
  (scl [-51,-109,-21,-16,89],[77,223]),
  (scl [-107,-21,-16,169],[293,77,224]),
  (scl [-106,-21,-16,194],[293,77,225]),
  (scl [-106,-16,195],[293,77,226]),
  (scl [-51,-108,73,-21],[293,75,77,228]),
  (scl [-112,-16,169],[293,77,230]),
  (scl [-111,-21],[77,231]),
  (scl [112,-94],[77,233]),
  (scl [-51,-99,73,-21],[293,75,234]),
  (scl [-101],[76,78,236]),
  (scl [-49],[413,320]),
  (scl [-47,-21],[294,76,413,237]),
  (scl [-115,47,-21],[294,77,238]),
  (scl [-110,-21,115],[76,239]),
  (scl [44,-51,-65,-46,-21],[75,240]),
  (scl [-122,-21],[294,75,77,76,242]),
  (scl [-21,-123],[75,77,76,243]),
  (scl [-125,-21],[77,244]),
  (scl [-124,-21],[77,76,245]),
  (scl [-121,-21],[294,75,77,76,246]),
  (scl [-74,-21,-17],[75,291,247]),
  (scl [-44,16],[318,77,248]),
  (scl [-75,-21],[414,75,249])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-74,-98],[75,295,77,250]),
  (scl [-74,-21,46],[75,251]),
  (scl [-64,-46,169],[79,292,75,252]),
  (scl [-64,150],[79,292,253]),
  (scl [44,-126,-21],[79,75,254]),
  (scl [-73,-40,169],[294,75,291,77,255]),
  (scl [-81,21],[75,256]),
  (scl [-51,21],[294,257]),
  (scl [-80,-116],[294,291,77,258]),
  (scl [-103,-50],[76,259]),
  (scl [-118,79],[294,77,76,261]),
  (scl [-80,-136,-123],[294,75,262]),
  (scl [-80,-122,-136],[294,75,263]),
  (scl [-80,-121,-136],[294,75,264]),
  (scl [-105,70,-47,-44],[297,318,76,265]),
  (scl [-65,135],[294,75,77,76,266]),
  (scl [44,-65,-46],[294,75,267]),
  (scl [-136,-46,149],[294,268]),
  (scl [-136,-50,-46,168],[294,269]),
  (scl [-74,-50,-46],[75,270]),
  (scl [-80,50],[294,79,271]),
  (scl [-79,-135,168],[79,272]),
  (scl [-51,-44,-21,131],[297,318,291,273]),
  (scl [-70,-33],[75,77,78,274]),
  (scl [-102,-135,194],[79,76,275]),
  (scl [-79,-149,194],[294,75,276]),
  (scl [-102,-47],[294,293,277]),
  (scl [-135,-50,148],[294,278])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-53,-124,-50],[75,76,279]),
  (scl [-73,-131,149],[79,281]),
  (scl [-149,73,-131],[79,282]),
  (scl [-99,-131,149],[79,76,283]),
  (scl [-80,-95,100],[79,295,77,76,284]),
  (scl [-80,-169,194],[79,285]),
  (scl [-100,-131,65],[79,295,77,76,286]),
  (scl [-20,-228,-242],[302,95,310,346,362,363,183,371,375,22,27,25,73]),
  (scl [-46,-79,226],[291,294,293,292,79,338,96,17,289,296,300,5,448]),
  (scl [-79,236,226],[399,291,294,293,292,79,102,338,182,280,299,463,402,24,312,17,289,456,12,452]),
  (scl [-16,77,-131,-80,236],[414,399,294,293,292,79,447,313,170,321,328,24,317,456,6]),
  (scl [77,-131,-80,236,226],[399,447,313,170,337,465,17,312,171,24]),
  (scl [-131,-80,236,226],[294,293,292,79,447,466,319,461,442,2,454]),
  (scl [-233,81,-228,-242,-243],[78,291,399,462,18,74,45,62,464,25,337,170,447,313,467,289,17,312,343,171,24]),
  (scl [-17,-80,-50,-227,-242],[414,413,399,322,370,369,314,313,101,100,96,312,340,341,342,343,171,361,21,26,24,69]),
  (scl [226,-80,-50,-227,-242,-243],[291,414,294,293,292,79,469,117,101,100,17,289,296,467,71,21,300,2,454]),
  (scl [-16,-46,-50],[291,294,293,292,79,289,296,300,2,454]),
  (scl [-226,-50,-227,-242,-243],[414,294,293,292,79,191,190,101,100,51,53,21,152,153,471,425,20,298,444,445,8]),
  (scl [51,-228,-242,-243],[78,414,462,18,398,433,468,22,100,101,117,129,472,470,25,72,21,96,471,17]),
  (scl [-46,16,-228,-242,-243],[78,294,293,292,79,425,473,434,155,316,462,18,96,152,153,193,400,17,51,20,298,384,444,4]),
  (scl [16,-228,-242,-243],[78,414,399,473,434,426,415,327,316,99,462,18,474,402,428,21,71,41,24,17,312]),
  (scl [-73,-16,-51],[291,294,293,292,79,289,434,381,333,334,3]),
  (scl [74,-228,-242,-243],[78,414,399,473,475,476,434,426,415,327,99,462,18,332,400,319,21,24,71]),
  (scl [-228,-242,-243],[79,292,293,294,291,473,434,381,475,289,477,329,330,1]),
  (scl [-16,-74,-21],[291,294,293,292,79,398,381,289,329,330,1]),
  (scl [-74,-242,-243],[78,294,293,292,79,478,19,81,18,398,348,80,115,350,353,428,260,479,425,17,51,20,298,384,444,4]),
  (scl [-242,-243],[399,414,78,478,19,80,81,301,381,398,415,426,18,131,480,332,400,319,21,71,53,24,312,476,17]),
  (scl [-17,-51,74,-243],[78,414,399,413,99,434,415,400,21,332,319,426,381,302,18,344,336,327,331,312,341,342,345,24,26,70])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [16,-51,74,-243],[78,414,399,294,293,292,79,482,99,434,415,400,21,332,319,426,302,18,155,327,316,425,17,52,49,24,351,352,354,20,298,432,9,227]),
  (scl [-51,74,-243],[78,414,291,399,413,294,293,292,79,331,302,99,327,336,344,434,332,18,415,426,400,319,21,483,289,476,412,24,235,70,26,411,409,227,7]),
  (scl [-48,-227,51,-243],[398,433,19,101,355,356,22,25,65]),
  (scl [-47,240,-16],[339,450,296,357,358,453,441,27]),
  (scl [-236,-227,-16,51,-243],[414,485,398,433,19,58,67,47,486,21,463,471,22,447,65,25]),
  (scl [-46,-227,-16,51,-243],[291,294,293,292,79,296,289,398,433,19,471,300,22,447,5,65,448,25]),
  (scl [-47,-227,-16,51,-243],[398,19,100,486,22,66]),
  (scl [-227,-16,51,-243],[291,414,289,398,433,19,485,487,488,402,465,489,21,60,42,25,464]),
  (scl [-20,120,242],[366,367,183,373,29,437]),
  (scl [-116,79,51,-243],[78,481,398,433,396,491,18,19,305,435,22,25,65]),
  (scl [-117,79,51,-243],[78,481,398,433,396,491,18,19,306,307,22,25,65]),
  (scl [80,79,51,-243],[78,414,492,437,398,433,396,481,493,29,385,372,491,18,490,485,19,383,25,65,60,22,304,100,117,27,21,48,96,17]),
  (scl [-46,-80,51,-243],[78,294,293,292,79,447,191,190,337,481,398,433,396,491,18,490,425,19,96,152,153,17,36,20,298,444,445,8]),
  (scl [-80,74,-243],[78,414,399,484,481,398,433,396,491,18,490,485,19,337,170,447,100,313,495,402,21,58,42,24,17,312]),
  (scl [74,-243],[78,414,481,484,398,19,433,396,491,18,485,496,494,102,129,22,46,464,463,58,21]),
  (scl [51,-228,-243],[78,414,497,184,18,280,241,143,116,494,490,495,171,21,17,42]),
  (scl [-228,-243],[78,294,293,292,79,497,184,18,260,359,116,498,434,115,350,353,428,479,17,425,36,20,298,384,444,4]),
  (scl [-136,-243],[294,293,292,79,497,499,19,428,384,444,4]),
  (scl [-243],[78,294,293,292,79,497,311,111,116,359,184,198,260,18,499,19,349,398,350,353,424,428,479,401,17,347,382,425,418,500,298,389,20,50,23,429,430,227,10]),
  (scl [-21,-74],[501,419,420,421,422,423,479,30,425,431]),
  (scl [-105,242,-74],[502,433,396,280,437,372,386,387,29]),
  (scl [-103,242,-74],[502,433,396,280,437,308,309,385,29]),
  (scl [-46,-74],[78,291,294,293,292,79,502,434,433,19,184,18,280,116,96,446,447,383,25,22,64,63,44,17,289,503,504,296,300,27,11,451]),
  (scl [-233,-74],[78,414,291,143,241,505,21,502,433,19,184,18,280,116,37,55,54,25,171,467,17,289]),
  (scl [-80,-74],[78,414,413,291,502,434,506,22,326,325,324,315,143,241,505,21,19,184,18,427,360,323,116,322,26,40,57,17,467,289]),
  (scl [-74],[78,414,143,184,241,280,18,502,19,433,434,505,21,506,22,303,304,436,507,383,25,27,59]),
  (scl [-96],[508,331]),
  (scl [-232,51,104,-237,-227,-228],[55,59,22,303,304,436,27])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-50,232,-16],[414,100,101,471,21]),
  (scl [-105,242,120,118],[372,386,387,29]),
  (scl [-102,47,232,-16],[291,414,294,293,292,79,296,289,364,21,300,11,451]),
  (scl [81,118,104,-16,-237,-227,-228],[381,396,434,510,511,22,63,64,486,512,513,27,308,309,385,29]),
  (scl [-81,-16,-237,-227,-228],[414,399,508,131,433,301,398,415,426,400,476,402,21,24,56]),
  (scl [104,226,-16,-237,-227,-228],[414,515,381,434,514,437,510,102,356,463,21]),
  (scl [226,-16,-237,-227,-228],[291,289,516,383,447,467,511,56]),
  (scl [-16,-237,-228,-227],[515,381,434,517,44,39,22,511]),
  (scl [-50,231,232,44],[414,294,293,292,79,100,101,190,191,21,152,153,20,298,444,445,8]),
  (scl [-51,232],[508,414,99,434,415,400,21]),
  (scl [-48,105,240,104],[364,365,27]),
  (scl [-46,226,16],[96,181,17]),
  (scl [50,232,-237,-227,-228],[414,520,398,433,396,518,447,22,383,63,44,64,61,464,437,512,521,522,21,357,453,27]),
  (scl [232,-237,-227,-228],[414,518,425,523,100,101,519,21,35,522]),
  (scl [-50,75,226,236,16],[399,508,522,402,314,117,24,17,312]),
  (scl [75,226,236,233,16],[399,508,522,402,525,22,316,327,17,24,312]),
  (scl [226,16,236,233],[526,313,426,22,434]),
  (scl [-237,-227,-228],[518,524,55,56,39,527]),
  (scl [-21,44],[501,419,420,421,422,423,431,30]),
  (scl [236,226,16,237],[425,529,433,464,25,447,313,525]),
  (scl [-50,226,16,-227,-228],[414,413,509,528,530,522,100,101,117,369,370,21,17,57,340,341,342,361,26]),
  (scl [226,16,-227,-228],[414,425,529,434,433,528,522,530,531,447,22,25,54,102,356,21]),
  (scl [-236,16,-227,-228],[532,425,529,434,38,43,34,22,519]),
  (scl [-121,65,68,66,72,70,235,-80,-50,71],[191,376,393,440,23,389]),
  (scl [-122,65,68,66,72,70,235,-80,-50,71],[191,376,395,439,23,389]),
  (scl [-123,65,68,66,72,70,235,-80,-50,71],[191,376,392,438,23,389]),
  (scl [-124,65,68,66,72,70,235,-50,71],[191,376,391,455,23,380,389,388]),
  (scl [-136,-46,-50],[294,293,292,79,444,445,8])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [232,-50,16,-227,-228],[414,501,191,376,528,425,529,433,129,25,101,100,532,382,519,21,33,347,377,378,379,443,534,535,536,537,538,389,23,390,394,30]),
  (scl [-46,231,-50,44],[191,190,152,153,538,20,298]),
  (scl [-50,16,-227,-228],[399,508,294,293,292,79,533,532,425,529,433,528,313,314,129,190,191,25,539,31,540,402,24,351,354,20,298,432,16,460]),
  (scl [16,-227,-228],[414,294,293,292,79,528,425,529,433,434,532,541,447,22,25,37,32,102,356,21,152,153,192,193,20,298,444,15,452]),
  (scl [-46,80,-16,237],[291,508,294,293,292,79,296,289,400,300,433,5,25,448]),
  (scl [81,50,-227,-228],[414,528,542,447,543,381,25,434,102,356,22,21,54,37,464]),
  (scl [50,-227,-228],[291,414,399,508,413,509,294,293,292,79,542,289,528,447,543,402,544,131,433,301,368,397,398,415,426,21,332,476,412,24,235,57,26,411,409,227,7]),
  (scl [-168,239,-80,97,98,-16],[291,294,293,292,79,413,509,289,5,6,7,442,458,409,461,411,459,26]),
  (scl [100,94,99,239,-80,97,98],[413,509,459,26]),
  (scl [-135,-50,-131],[294,293,292,79,454,2]),
  (scl [-227,-228],[79,292,293,294,291,528,542,289,545,129,335,369,370,471,511,25,402,465,57,546,317,457,458,548,442,461,547,411,409,460,13]),
  (scl [-228],[78,549,18,374,462,491]),
  (scl [21],[550,19]),
  (scl [-20],[551,81]),
  (scl [-48],[551,301]),
  (scl [-98],[551,368]),
  (scl [81],[551,381]),
  (scl [-97],[551,413,397]),
  (scl [51],[551,398]),
  (scl [-111],[551,410]),
  (scl [-47],[551,415]),
  (scl [-75],[551,426]),
  (scl [-46],[551,508,400]),
  (scl [-115],[551,559,416]),
  (scl [-110],[551,562,417]),
  (scl [44],[551,529]),
  (scl [227],[552,78,18]),
  (scl [232],[553,559,561,414,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-76],[555,131]),
  (scl [-100],[557,508,332]),
  (scl [-77],[561,402]),
  (scl [16],[564,425]),
  (scl [131],[564,551,557,449]),
  (scl [-114],[568,403]),
  (scl [-89],[570,551,509,232]),
  (scl [-73],[570,557,476]),
  (scl [-109],[573,551,557,570,404]),
  (scl [-99],[574,557,551,412]),
  (scl [236],[574,508,567,569,560,399,24]),
  (scl [-108],[574,557,551,408]),
  (scl [-95],[576,551,235]),
  (scl [-113],[578,557,229]),
  (scl [-169],[551,571,294,293,292,79,227,7]),
  (scl [-112],[581,570,409]),
  (scl [-107],[581,551,570,405]),
  (scl [-94],[582,411]),
  (scl [239],[584,568,509,579,556,554,576,413,26]),
  (scl [-241],[585,565,577,566,68]),
  (scl [106],[586,572,578,575,583,558,582,580,563,562,28]),
  (scl [194],[587,551,570,406]),
  (scl [195],[587,570,407]),
  ([],[589,588,79,292,293,294,571,14])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL11101
namespace FLTrial.K9RefinedL11101
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,3,4,5,6,8,9] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨135,-1⟩,⟨134,-1⟩],
  .ray [0,1,2,3,4,5,6,8,10] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨135,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,4,5,6,9,10] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,4,5,7,9,10] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,4,5,6,8,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨135,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,5,6,9,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,5,6,10,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,5,7,9,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,5,7,10,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨136,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,5,8,10,11] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,4,5,6,8,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨135,-1⟩,⟨194,-1⟩],
  .ray [0,1,2,3,4,5,6,9,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨149,-1⟩,⟨194,-1⟩],
  .ray [0,1,2,3,4,5,6,10,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨169,-1⟩,⟨194,-1⟩],
  .ray [0,1,2,3,4,5,6,11,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨195,-1⟩,⟨194,-1⟩],
  .ray [0,1,2,3,4,5,7,9,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨194,-1⟩],
  .ray [0,1,2,3,4,5,7,10,12] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨136,-1⟩,⟨169,-1⟩,⟨194,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [3,4,5,8,9],
  .capacity [3,4,5,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [3,4,5,8,12],
  .capacity [3,4,5,8,13],
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,20],
  .capacity [3,4,5,9,10],
  .capacity [3,4,5,9,13],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,16],
  .capacity [3,4,5,9,19],
  .capacity [3,4,5,9,20],
  .capacity [3,4,5,10,13],
  .capacity [3,4,5,10,14],
  .capacity [3,4,5,10,19],
  .capacity [3,4,5,10,20],
  .capacity [3,4,5,13,20],
  .capacity [3,4,5,17,20]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [3,4,8,9,20],
  .capacity [3,4,8,12,20],
  .capacity [3,4,8,19,20],
  .capacity [3,4,9,13,20],
  .capacity [3,4,9,19,20],
  .capacity [4,5,9,10,13],
  .capacity [4,5,9,10,14],
  .capacity [4,5,9,13,14],
  .capacity [4,5,9,13,16],
  .capacity [4,5,9,13,20],
  .capacity [4,5,9,14,17],
  .capacity [4,5,9,14,20],
  .capacity [4,5,10,13,14],
  .capacity [4,5,10,13,19],
  .capacity [4,5,10,14,17],
  .capacity [4,5,10,14,19]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [4,5,10,14,20],
  .capacity [4,5,10,17,20],
  .capacity [4,5,13,17,20],
  .capacity [4,9,13,16,18],
  .capacity [4,9,13,16,19],
  .capacity [4,9,13,16,20],
  .capacity [4,9,13,19,20],
  .capacity [4,9,14,19,20],
  .capacity [5,10,14,17,19],
  .capacity [5,10,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
noncomputable def units : List Lit := scl [1,7,12,-19,128]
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

end FLTrial.K9RefinedL11101

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L1111_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1111_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1111_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1111_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00101_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00101_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00101_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00101_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00101_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000011_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000011_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000011_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000011_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000011_16 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 16 = true ↔ a 1 + a 5 = a 6 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(5,1),(6,-1)] (by decide) ⟨16,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000011_21 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 21 = true ↔ a 1 + a 7 = a 8 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(7,1),(8,-1)] (by decide) ⟨21,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL11101_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL11101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL11101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL11101_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL11101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL11101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL11101_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL11101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL11101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL11101_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL11101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL11101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL11101_128 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL11101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 128 = true ↔ 3 * a 1 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL11101.rows 222 a h0
    (flagAssign a 9 222) [(1,3),(3,-1)] (by decide) ⟨128,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_P1 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 4 = a 2 + a 3) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 5 = a 6 ∧ a 1 + a 7 = a 8) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ 3 * a 1 = a 3)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  rcases hb with h0 | h1 | h2 | h3
  · obtain ⟨c0, c1, c2, c3⟩ := h0
    apply FLTrial.K9L1111.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,true), (7,true), (12,true), (19,true)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact (br_K9L1111_1 a h0).2 c0
    · exact (br_K9L1111_7 a h0).2 c1
    · exact (br_K9L1111_12 a h0).2 c2
    · exact (br_K9L1111_19 a h0).2 c3
  · obtain ⟨c0, c1, c2, c3, c4⟩ := h1
    apply FLTrial.K9RefinedL00101.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,false), (7,false), (12,true), (19,false), (28,true)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL00101_1 a h0).1 h))
    · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL00101_7 a h0).1 h))
    · exact (br_K9RefinedL00101_12 a h0).2 c2
    · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL00101_19 a h0).1 h))
    · exact (br_K9RefinedL00101_28 a h0).2 c4
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := h2
    apply FLTrial.K9L000011.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,false), (7,false), (12,false), (19,false), (16,true), (21,true)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9L000011_1 a h0).1 h))
    · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9L000011_7 a h0).1 h))
    · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9L000011_12 a h0).1 h))
    · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9L000011_19 a h0).1 h))
    · exact (br_K9L000011_16 a h0).2 c4
    · exact (br_K9L000011_21 a h0).2 c5
  · obtain ⟨c0, c1, c2, c3, c4⟩ := h3
    apply FLTrial.K9RefinedL11101.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,true), (7,true), (12,true), (19,false), (128,true)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact (br_K9RefinedL11101_1 a h0).2 c0
    · exact (br_K9RefinedL11101_7 a h0).2 c1
    · exact (br_K9RefinedL11101_12 a h0).2 c2
    · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL11101_19 a h0).1 h))
    · exact (br_K9RefinedL11101_128 a h0).2 c4

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1.H1 := FLTrial.Step.S9_P1
