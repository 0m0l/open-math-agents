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
namespace FLTrial.K9RefinedL000000001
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
  [(127,false),(160,false),(159,false),(158,false),(157,false),(156,false),(155,false)],
  [(127,false),(160,false),(159,false),(158,false),(157,false),(176,false),(175,false)],
  [(180,false),(128,false),(179,false),(178,false),(177,false),(176,false),(175,false)],
  [(161,false),(162,false),(185,false),(184,false),(183,false),(182,false),(181,false)],
  [(186,false),(142,false),(185,false),(184,false),(183,false),(182,false),(181,false)],
  [(127,false),(160,false),(159,false),(158,false),(157,false),(156,false),(201,false)],
  [(127,false),(160,false),(159,false),(158,false),(157,false),(202,false),(201,false)],
  [(140,false),(205,false),(129,false),(203,false),(204,false),(202,false),(201,false)],
  [(161,false),(162,false),(185,false),(184,false),(183,false),(182,false),(206,false)],
  [(186,false),(142,false),(185,false),(184,false),(183,false),(207,false),(206,false)],
  [(127,false),(209,false),(210,false),(144,false),(208,false),(207,false),(206,false)],
  [(141,false),(215,false),(163,false),(213,false),(214,false),(212,false),(211,false)],
  [(223,true),(1,true),(2,true),(3,true),(4,true),(5,true),(6,true)],
  [(224,true),(7,true),(8,true),(9,true),(10,true),(11,true)],
  [(225,true),(12,true),(13,true),(14,true),(15,true)],
  [(226,true),(16,true),(17,true),(18,true)],
  [(227,true),(19,true),(20,true)],
  [(228,true),(21,true)],
  [(229,true),(22,true),(23,true),(24,true),(25,true),(26,true),(27,true),(28,true),(29,true),(30,true),(31,true)],
  [(230,true),(32,true),(33,true),(34,true),(35,true),(36,true),(37,true),(38,true),(39,true)]
]
noncomputable def baseTableC1 : List Clause := [
  [(231,true),(40,true),(41,true),(42,true),(43,true),(44,true),(45,true)],
  [(232,true),(46,true),(47,true),(48,true),(49,true)],
  [(233,true),(50,true),(51,true)],
  [(234,true),(52,true),(53,true),(54,true),(55,true),(56,true),(57,true),(58,true),(59,true),(60,true),(61,true),(62,true),(63,true)],
  [(236,true),(73,true),(74,true),(75,true),(76,true),(77,true),(78,true)],
  [(237,true),(79,true),(80,true),(81,true)],
  [(239,true),(94,true),(95,true),(96,true),(97,true),(98,true),(99,true),(100,true),(101,true)],
  [(240,true),(102,true),(103,true),(104,true),(105,true)],
  [(241,true),(106,true),(107,true),(108,true),(109,true),(110,true),(111,true),(112,true),(113,true),(114,true),(115,true)],
  [(242,true),(116,true),(117,true),(118,true),(119,true),(120,true)],
  [(243,true),(121,true),(122,true),(123,true),(124,true),(125,true),(126,true)],
  [(223,false),(224,false),(225,false),(227,false),(228,false)],
  [(223,false),(224,false),(225,false),(228,false),(233,false)],
  [(223,false),(224,false),(226,false),(228,false),(233,false)],
  [(223,false),(224,false),(227,false),(228,false),(231,false)],
  [(223,false),(224,false),(227,false),(228,false),(232,false)],
  [(223,false),(224,false),(227,false),(228,false),(233,false)],
  [(223,false),(224,false),(227,false),(228,false),(237,false)],
  [(223,false),(224,false),(227,false),(228,false),(243,false)],
  [(223,false),(224,false),(228,false),(229,false),(233,false)]
]
noncomputable def baseTableC2 : List Clause := [
  [(223,false),(224,false),(228,false),(230,false),(233,false)],
  [(223,false),(224,false),(228,false),(231,false),(233,false)],
  [(223,false),(224,false),(228,false),(232,false),(233,false)],
  [(223,false),(224,false),(228,false),(233,false),(236,false)],
  [(223,false),(224,false),(228,false),(233,false),(237,false)],
  [(223,false),(224,false),(228,false),(233,false),(239,false)],
  [(223,false),(224,false),(228,false),(233,false),(240,false)],
  [(223,false),(224,false),(228,false),(233,false),(243,false)],
  [(223,false),(225,false),(226,false),(227,false),(228,false)],
  [(223,false),(225,false),(226,false),(228,false),(233,false)],
  [(223,false),(225,false),(227,false),(228,false),(231,false)],
  [(223,false),(225,false),(227,false),(228,false),(232,false)],
  [(223,false),(225,false),(227,false),(228,false),(233,false)],
  [(223,false),(225,false),(228,false),(229,false),(233,false)],
  [(223,false),(225,false),(228,false),(230,false),(233,false)],
  [(223,false),(225,false),(228,false),(231,false),(233,false)],
  [(223,false),(225,false),(228,false),(232,false),(233,false)],
  [(223,false),(225,false),(228,false),(233,false),(234,false)],
  [(223,false),(225,false),(228,false),(233,false),(237,false)],
  [(223,false),(225,false),(228,false),(233,false),(243,false)]
]
noncomputable def baseTableC3 : List Clause := [
  [(223,false),(226,false),(227,false),(228,false),(231,false)],
  [(223,false),(226,false),(227,false),(228,false),(232,false)],
  [(223,false),(226,false),(227,false),(228,false),(233,false)],
  [(223,false),(226,false),(227,false),(228,false),(237,false)],
  [(223,false),(226,false),(228,false),(230,false),(233,false)],
  [(223,false),(226,false),(228,false),(231,false),(233,false)],
  [(223,false),(226,false),(228,false),(232,false),(233,false)],
  [(223,false),(226,false),(228,false),(233,false),(234,false)],
  [(223,false),(226,false),(228,false),(233,false),(237,false)],
  [(223,false),(226,false),(228,false),(233,false),(242,false)],
  [(223,false),(226,false),(228,false),(233,false),(243,false)],
  [(223,false),(227,false),(228,false),(229,false),(231,false)],
  [(223,false),(227,false),(228,false),(230,false),(232,false)],
  [(223,false),(227,false),(228,false),(230,false),(233,false)],
  [(223,false),(227,false),(228,false),(231,false),(232,false)],
  [(223,false),(227,false),(228,false),(231,false),(233,false)],
  [(223,false),(227,false),(228,false),(231,false),(242,false)],
  [(223,false),(227,false),(228,false),(231,false),(243,false)],
  [(223,false),(227,false),(228,false),(232,false),(233,false)],
  [(223,false),(227,false),(228,false),(232,false),(234,false)]
]
noncomputable def baseTableC4 : List Clause := [
  [(223,false),(227,false),(228,false),(232,false),(236,false)],
  [(223,false),(227,false),(228,false),(232,false),(237,false)],
  [(223,false),(227,false),(228,false),(233,false),(234,false)],
  [(223,false),(227,false),(228,false),(233,false),(236,false)],
  [(223,false),(227,false),(228,false),(233,false),(237,false)],
  [(223,false),(227,false),(228,false),(233,false),(242,false)],
  [(223,false),(227,false),(228,false),(233,false),(243,false)],
  [(223,false),(227,false),(228,false),(237,false),(243,false)],
  [(223,false),(227,false),(232,false),(242,false),(243,false)],
  [(223,false),(228,false),(229,false),(231,false),(233,false)],
  [(223,false),(228,false),(230,false),(231,false),(233,false)],
  [(223,false),(228,false),(230,false),(232,false),(233,false)],
  [(223,false),(228,false),(231,false),(232,false),(233,false)],
  [(223,false),(228,false),(232,false),(233,false),(234,false)],
  [(223,false),(228,false),(232,false),(233,false),(236,false)],
  [(223,false),(228,false),(232,false),(233,false),(237,false)],
  [(223,false),(228,false),(233,false),(234,false),(236,false)],
  [(223,false),(228,false),(233,false),(234,false),(237,false)],
  [(223,false),(228,false),(233,false),(236,false),(243,false)],
  [(224,false),(225,false),(226,false),(227,false),(228,false)]
]
noncomputable def baseTableC5 : List Clause := [
  [(224,false),(225,false),(226,false),(228,false),(233,false)],
  [(224,false),(225,false),(227,false),(228,false),(231,false)],
  [(224,false),(225,false),(227,false),(228,false),(232,false)],
  [(224,false),(225,false),(227,false),(228,false),(233,false)],
  [(224,false),(225,false),(227,false),(228,false),(237,false)],
  [(224,false),(225,false),(228,false),(229,false),(233,false)],
  [(224,false),(225,false),(228,false),(230,false),(233,false)],
  [(224,false),(225,false),(228,false),(231,false),(233,false)],
  [(224,false),(225,false),(228,false),(232,false),(233,false)],
  [(224,false),(225,false),(228,false),(233,false),(237,false)],
  [(224,false),(225,false),(228,false),(233,false),(240,false)],
  [(224,false),(225,false),(228,false),(233,false),(241,false)],
  [(224,false),(225,false),(228,false),(233,false),(242,false)],
  [(224,false),(225,false),(228,false),(233,false),(243,false)],
  [(224,false),(226,false),(227,false),(228,false),(231,false)],
  [(224,false),(226,false),(227,false),(228,false),(232,false)],
  [(224,false),(226,false),(227,false),(228,false),(233,false)],
  [(224,false),(226,false),(227,false),(228,false),(237,false)],
  [(224,false),(226,false),(227,false),(228,false),(243,false)],
  [(224,false),(226,false),(228,false),(229,false),(233,false)]
]
noncomputable def baseTableC6 : List Clause := [
  [(224,false),(226,false),(228,false),(230,false),(233,false)],
  [(224,false),(226,false),(228,false),(231,false),(233,false)],
  [(224,false),(226,false),(228,false),(232,false),(233,false)],
  [(224,false),(226,false),(228,false),(233,false),(234,false)],
  [(224,false),(226,false),(228,false),(233,false),(236,false)],
  [(224,false),(226,false),(228,false),(233,false),(237,false)],
  [(224,false),(226,false),(228,false),(233,false),(241,false)],
  [(224,false),(226,false),(228,false),(233,false),(242,false)],
  [(224,false),(226,false),(228,false),(237,false),(243,false)],
  [(224,false),(227,false),(228,false),(229,false),(233,false)],
  [(224,false),(227,false),(228,false),(230,false),(233,false)],
  [(224,false),(227,false),(228,false),(230,false),(237,false)],
  [(224,false),(227,false),(228,false),(231,false),(232,false)],
  [(224,false),(227,false),(228,false),(231,false),(233,false)],
  [(224,false),(227,false),(228,false),(231,false),(243,false)],
  [(224,false),(227,false),(228,false),(232,false),(233,false)],
  [(224,false),(227,false),(228,false),(232,false),(237,false)],
  [(224,false),(227,false),(228,false),(233,false),(236,false)],
  [(224,false),(227,false),(228,false),(233,false),(237,false)],
  [(224,false),(227,false),(228,false),(233,false),(240,false)]
]
noncomputable def baseTableC7 : List Clause := [
  [(224,false),(227,false),(228,false),(233,false),(242,false)],
  [(224,false),(227,false),(228,false),(233,false),(243,false)],
  [(224,false),(227,false),(228,false),(237,false),(242,false)],
  [(224,false),(227,false),(228,false),(237,false),(243,false)],
  [(224,false),(228,false),(229,false),(233,false),(242,false)],
  [(224,false),(228,false),(229,false),(233,false),(243,false)],
  [(224,false),(228,false),(230,false),(232,false),(233,false)],
  [(224,false),(228,false),(231,false),(232,false),(233,false)],
  [(224,false),(228,false),(231,false),(242,false),(243,false)],
  [(224,false),(228,false),(232,false),(233,false),(242,false)],
  [(224,false),(228,false),(233,false),(236,false),(240,false)],
  [(225,false),(226,false),(227,false),(228,false),(229,false)],
  [(225,false),(226,false),(227,false),(228,false),(230,false)],
  [(225,false),(226,false),(227,false),(228,false),(231,false)],
  [(225,false),(226,false),(227,false),(228,false),(232,false)],
  [(225,false),(226,false),(227,false),(228,false),(233,false)],
  [(225,false),(226,false),(227,false),(228,false),(237,false)],
  [(225,false),(226,false),(227,false),(228,false),(242,false)],
  [(225,false),(226,false),(227,false),(228,false),(243,false)],
  [(225,false),(226,false),(228,false),(229,false),(233,false)]
]
noncomputable def baseTableC8 : List Clause := [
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
  [(225,false),(227,false),(228,false),(229,false),(237,false)],
  [(225,false),(227,false),(228,false),(230,false),(231,false)],
  [(225,false),(227,false),(228,false),(230,false),(232,false)],
  [(225,false),(227,false),(228,false),(230,false),(233,false)],
  [(225,false),(227,false),(228,false),(230,false),(237,false)],
  [(225,false),(227,false),(228,false),(231,false),(232,false)],
  [(225,false),(227,false),(228,false),(231,false),(233,false)],
  [(225,false),(227,false),(228,false),(231,false),(237,false)],
  [(225,false),(227,false),(228,false),(231,false),(242,false)],
  [(225,false),(227,false),(228,false),(231,false),(243,false)]
]
noncomputable def baseTableC9 : List Clause := [
  [(225,false),(227,false),(228,false),(232,false),(233,false)],
  [(225,false),(227,false),(228,false),(232,false),(237,false)],
  [(225,false),(227,false),(228,false),(232,false),(242,false)],
  [(225,false),(227,false),(228,false),(232,false),(243,false)],
  [(225,false),(227,false),(228,false),(233,false),(234,false)],
  [(225,false),(227,false),(228,false),(233,false),(236,false)],
  [(225,false),(227,false),(228,false),(233,false),(237,false)],
  [(225,false),(227,false),(228,false),(233,false),(240,false)],
  [(225,false),(227,false),(228,false),(233,false),(242,false)],
  [(225,false),(227,false),(228,false),(233,false),(243,false)],
  [(225,false),(227,false),(228,false),(237,false),(242,false)],
  [(225,false),(227,false),(228,false),(237,false),(243,false)],
  [(225,false),(228,false),(229,false),(230,false),(233,false)],
  [(225,false),(228,false),(229,false),(231,false),(233,false)],
  [(225,false),(228,false),(229,false),(232,false),(233,false)],
  [(225,false),(228,false),(229,false),(233,false),(236,false)],
  [(225,false),(228,false),(229,false),(233,false),(237,false)],
  [(225,false),(228,false),(229,false),(233,false),(240,false)],
  [(225,false),(228,false),(229,false),(233,false),(242,false)],
  [(225,false),(228,false),(230,false),(231,false),(233,false)]
]
noncomputable def baseTableC10 : List Clause := [
  [(225,false),(228,false),(230,false),(232,false),(233,false)],
  [(225,false),(228,false),(230,false),(233,false),(234,false)],
  [(225,false),(228,false),(230,false),(233,false),(236,false)],
  [(225,false),(228,false),(230,false),(233,false),(237,false)],
  [(225,false),(228,false),(230,false),(233,false),(243,false)],
  [(225,false),(228,false),(230,false),(242,false),(243,false)],
  [(225,false),(228,false),(231,false),(232,false),(233,false)],
  [(225,false),(228,false),(231,false),(233,false),(234,false)],
  [(225,false),(228,false),(231,false),(233,false),(236,false)],
  [(225,false),(228,false),(231,false),(233,false),(237,false)],
  [(225,false),(228,false),(231,false),(233,false),(243,false)],
  [(225,false),(228,false),(232,false),(233,false),(237,false)],
  [(225,false),(228,false),(232,false),(233,false),(240,false)],
  [(225,false),(228,false),(232,false),(233,false),(242,false)],
  [(225,false),(228,false),(232,false),(233,false),(243,false)],
  [(225,false),(228,false),(233,false),(236,false),(240,false)],
  [(225,false),(228,false),(233,false),(236,false),(243,false)],
  [(225,false),(228,false),(233,false),(237,false),(243,false)],
  [(226,false),(227,false),(228,false),(229,false),(231,false)],
  [(226,false),(227,false),(228,false),(229,false),(232,false)]
]
noncomputable def baseTableC11 : List Clause := [
  [(226,false),(227,false),(228,false),(229,false),(233,false)],
  [(226,false),(227,false),(228,false),(229,false),(237,false)],
  [(226,false),(227,false),(228,false),(229,false),(243,false)],
  [(226,false),(227,false),(228,false),(230,false),(231,false)],
  [(226,false),(227,false),(228,false),(230,false),(232,false)],
  [(226,false),(227,false),(228,false),(230,false),(233,false)],
  [(226,false),(227,false),(228,false),(230,false),(237,false)],
  [(226,false),(227,false),(228,false),(231,false),(232,false)],
  [(226,false),(227,false),(228,false),(231,false),(233,false)],
  [(226,false),(227,false),(228,false),(231,false),(236,false)],
  [(226,false),(227,false),(228,false),(231,false),(237,false)],
  [(226,false),(227,false),(228,false),(231,false),(243,false)],
  [(226,false),(227,false),(228,false),(232,false),(233,false)],
  [(226,false),(227,false),(228,false),(232,false),(237,false)],
  [(226,false),(227,false),(228,false),(232,false),(243,false)],
  [(226,false),(227,false),(228,false),(233,false),(236,false)],
  [(226,false),(227,false),(228,false),(233,false),(237,false)],
  [(226,false),(227,false),(228,false),(233,false),(239,false)],
  [(226,false),(227,false),(228,false),(233,false),(240,false)],
  [(226,false),(227,false),(228,false),(233,false),(242,false)]
]
noncomputable def baseTableC12 : List Clause := [
  [(226,false),(227,false),(228,false),(233,false),(243,false)],
  [(226,false),(227,false),(228,false),(237,false),(239,false)],
  [(226,false),(227,false),(228,false),(237,false),(242,false)],
  [(226,false),(228,false),(229,false),(230,false),(233,false)],
  [(226,false),(228,false),(229,false),(231,false),(233,false)],
  [(226,false),(228,false),(229,false),(232,false),(233,false)],
  [(226,false),(228,false),(229,false),(233,false),(236,false)],
  [(226,false),(228,false),(229,false),(233,false),(237,false)],
  [(226,false),(228,false),(230,false),(231,false),(233,false)],
  [(226,false),(228,false),(230,false),(232,false),(233,false)],
  [(226,false),(228,false),(230,false),(233,false),(236,false)],
  [(226,false),(228,false),(230,false),(233,false),(237,false)],
  [(226,false),(228,false),(230,false),(233,false),(240,false)],
  [(226,false),(228,false),(230,false),(233,false),(242,false)],
  [(226,false),(228,false),(230,false),(237,false),(243,false)],
  [(226,false),(228,false),(231,false),(232,false),(233,false)],
  [(226,false),(228,false),(231,false),(233,false),(236,false)],
  [(226,false),(228,false),(231,false),(233,false),(237,false)],
  [(226,false),(228,false),(231,false),(233,false),(240,false)],
  [(226,false),(228,false),(231,false),(233,false),(242,false)]
]
noncomputable def baseTableC13 : List Clause := [
  [(226,false),(228,false),(231,false),(233,false),(243,false)],
  [(226,false),(228,false),(232,false),(233,false),(236,false)],
  [(226,false),(228,false),(232,false),(233,false),(237,false)],
  [(226,false),(228,false),(232,false),(233,false),(240,false)],
  [(226,false),(228,false),(232,false),(233,false),(242,false)],
  [(226,false),(228,false),(232,false),(233,false),(243,false)],
  [(226,false),(228,false),(233,false),(236,false),(240,false)],
  [(226,false),(228,false),(233,false),(236,false),(242,false)],
  [(226,false),(228,false),(233,false),(240,false),(243,false)],
  [(227,false),(228,false),(229,false),(230,false),(233,false)],
  [(227,false),(228,false),(229,false),(231,false),(232,false)],
  [(227,false),(228,false),(229,false),(231,false),(233,false)],
  [(227,false),(228,false),(229,false),(232,false),(233,false)],
  [(227,false),(228,false),(229,false),(233,false),(237,false)],
  [(227,false),(228,false),(229,false),(233,false),(243,false)],
  [(227,false),(228,false),(230,false),(231,false),(232,false)],
  [(227,false),(228,false),(230,false),(231,false),(233,false)],
  [(227,false),(228,false),(230,false),(232,false),(233,false)],
  [(227,false),(228,false),(230,false),(232,false),(242,false)],
  [(227,false),(228,false),(230,false),(233,false),(236,false)]
]
noncomputable def baseTableC14 : List Clause := [
  [(227,false),(228,false),(230,false),(233,false),(237,false)],
  [(227,false),(228,false),(230,false),(233,false),(242,false)],
  [(227,false),(228,false),(230,false),(233,false),(243,false)],
  [(227,false),(228,false),(231,false),(232,false),(233,false)],
  [(227,false),(228,false),(231,false),(232,false),(237,false)],
  [(227,false),(228,false),(231,false),(232,false),(240,false)],
  [(227,false),(228,false),(231,false),(233,false),(236,false)],
  [(227,false),(228,false),(231,false),(233,false),(237,false)],
  [(227,false),(228,false),(231,false),(233,false),(240,false)],
  [(227,false),(228,false),(231,false),(233,false),(242,false)],
  [(227,false),(228,false),(231,false),(237,false),(242,false)],
  [(227,false),(228,false),(231,false),(237,false),(243,false)],
  [(227,false),(228,false),(232,false),(233,false),(234,false)],
  [(227,false),(228,false),(232,false),(233,false),(236,false)],
  [(227,false),(228,false),(232,false),(233,false),(237,false)],
  [(227,false),(228,false),(232,false),(233,false),(240,false)],
  [(227,false),(228,false),(232,false),(236,false),(243,false)],
  [(227,false),(228,false),(232,false),(237,false),(242,false)],
  [(227,false),(228,false),(232,false),(237,false),(243,false)],
  [(227,false),(228,false),(233,false),(236,false),(240,false)]
]
noncomputable def baseTableC15 : List Clause := [
  [(227,false),(228,false),(233,false),(236,false),(242,false)],
  [(227,false),(228,false),(233,false),(237,false),(242,false)],
  [(227,false),(228,false),(233,false),(237,false),(243,false)],
  [(227,false),(228,false),(233,false),(240,false),(243,false)],
  [(227,false),(232,false),(237,false),(242,false),(243,false)],
  [(228,false),(229,false),(231,false),(232,false),(233,false)],
  [(228,false),(229,false),(231,false),(233,false),(242,false)],
  [(228,false),(230,false),(231,false),(232,false),(233,false)],
  [(228,false),(230,false),(232,false),(233,false),(236,false)],
  [(228,false),(231,false),(232,false),(233,false),(242,false)],
  [(228,false),(232,false),(233,false),(237,false),(243,false)],
  [(228,false),(233,false),(237,false),(242,false),(243,false)],
  [(1,false)],
  [(7,false)],
  [(12,false)],
  [(19,false)],
  [(16,false)],
  [(21,false)],
  [(28,false)],
  [(51,false)]
]
noncomputable def baseTableC16 : List Clause := [
  [(71,true)]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12,baseTableC13,baseTableC14,baseTableC15,baseTableC16].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  ([(10,true),(9,true)], ⟨0, 0, [(9,1),(10,-1)]⟩),
  ([(33,true),(30,true)], ⟨0, 0, [(30,1),(33,1)]⟩),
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
  ([(36,true),(26,true),(8,true)], ⟨0, 0, [(8,-1),(26,1),(36,1)]⟩),
  ([(35,true),(26,true)], ⟨0, 0, [(26,-1),(35,1)]⟩),
  ([(38,true),(30,true)], ⟨0, 0, [(30,1),(38,-1)]⟩),
  ([(39,true),(31,true)], ⟨0, 0, [(31,1),(39,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  ([(34,true),(31,true)], ⟨0, 0, [(31,1),(34,1)]⟩),
  ([(32,true),(29,true)], ⟨0, 0, [(29,1),(32,1)]⟩),
  ([(40,true),(13,true)], ⟨0, 0, [(13,-1),(40,1)]⟩),
  ([(41,true),(17,true)], ⟨0, 0, [(17,-1),(41,1)]⟩),
  ([(40,true),(17,true)], ⟨0, 0, [(17,-1),(40,1)]⟩),
  ([(17,true),(14,true)], ⟨0, 0, [(14,-1),(17,1)]⟩),
  ([(17,true),(10,true)], ⟨0, 0, [(10,-1),(17,1)]⟩),
  ([(47,true),(27,true),(13,true)], ⟨0, 0, [(27,1),(47,1)]⟩),
  ([(47,true),(26,true),(13,true)], ⟨0, 0, [(26,-1),(47,1)]⟩),
  ([(17,true),(15,true)], ⟨0, 0, [(15,-1),(17,1)]⟩),
  ([(50,true),(20,true)], ⟨0, 0, [(20,-1),(50,1)]⟩),
  ([(20,true),(11,true)], ⟨0, 0, [(11,-1),(20,1)]⟩),
  ([(49,true),(25,true),(13,true)], ⟨0, 0, [(13,1),(25,-1),(49,-1)]⟩),
  ([(35,true),(30,true),(20,true)], ⟨0, 0, [(20,-1),(30,1),(35,1)]⟩),
  ([(49,true),(29,true),(17,true),(13,true)], ⟨0, 0, [(13,1),(17,-1),(29,1),(49,-1)]⟩),
  ([(49,true),(26,true),(8,true)], ⟨0, 0, [(8,1),(26,-1),(49,-1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  ([(46,true),(17,true)], ⟨0, 0, [(17,-1),(46,1)]⟩),
  ([(37,true),(31,true),(17,true)], ⟨0, 0, [(31,1),(37,-1)]⟩),
  ([(50,true),(47,true)], ⟨0, 0, [(47,-1),(50,1)]⟩),
  ([(50,true),(48,true)], ⟨0, 0, [(48,1),(50,1)]⟩),
  ([(79,true),(47,true)], ⟨0, 0, [(47,-1),(79,1)]⟩),
  ([(66,true),(42,true)], ⟨0, 0, [(42,-1),(66,1)]⟩),
  ([(42,true),(18,true)], ⟨0, 0, [(18,-1),(42,1)]⟩),
  ([(75,true),(67,true)], ⟨0, 0, [(67,1),(75,-1)]⟩),
  ([(74,true),(18,true)], ⟨0, 0, [(18,-1),(74,1)]⟩),
  ([(50,true),(18,true)], ⟨0, 0, [(18,-1),(50,1)]⟩),
  ([(80,true),(1,false),(50,true)], ⟨1, 1, [(50,1),(80,1)]⟩),
  ([(79,true),(50,true)], ⟨0, 0, [(50,-1),(79,1)]⟩),
  ([(76,true),(81,true)], ⟨0, 0, [(76,1),(81,-1)]⟩),
  ([(71,true),(63,true)], ⟨0, 0, [(63,1),(71,-1)]⟩),
  ([(71,true),(62,true)], ⟨0, 0, [(62,1),(71,-1)]⟩),
  ([(39,true),(27,true)], ⟨0, 0, [(27,1),(39,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  ([(34,true),(27,true)], ⟨0, 0, [(27,1),(34,1)]⟩),
  ([(37,true),(27,true),(17,true)], ⟨0, 0, [(27,1),(37,-1)]⟩),
  ([(45,true),(30,true),(17,true),(13,true)], ⟨0, 0, [(13,1),(17,-1),(30,1),(45,-1)]⟩),
  ([(45,true),(39,true)], ⟨0, 0, [(39,1),(45,-1)]⟩),
  ([(45,true),(26,true),(8,true)], ⟨0, 0, [(8,1),(26,-1),(45,-1)]⟩),
  ([(34,true),(26,true)], ⟨0, 0, [(26,-1),(34,1)]⟩),
  ([(44,true),(36,true),(17,true),(13,true)], ⟨0, 0, [(36,1),(44,-1)]⟩),
  ([(54,true),(34,true)], ⟨0, 0, [(34,-1),(54,1)]⟩),
  ([(61,true),(81,true),(50,true),(34,true),(17,true)], ⟨0, 0, [(34,-1),(50,1),(61,-1),(81,1)]⟩),
  ([(34,true),(29,true),(17,true)], ⟨0, 0, [(17,-1),(29,1),(34,1)]⟩),
  ([(52,true),(29,true)], ⟨0, 0, [(29,1),(52,1)]⟩),
  ([(58,true),(29,true)], ⟨0, 0, [(29,1),(58,-1)]⟩),
  ([(13,true),(8,true),(92,false)], ⟨92, 1, [(8,1),(13,-1)]⟩),
  ([(61,true),(2,false),(8,true)], ⟨2, 1, [(8,1),(61,1)]⟩),
  ([(44,true),(13,true),(8,true),(28,false)], ⟨28, 1, [(8,-1),(13,1),(44,1)]⟩),
  ([(71,true),(61,true),(34,true),(17,true),(13,true),(8,true),(28,false)], ⟨28, 1, [(8,-1),(13,1),(17,1),(34,-1),(61,-1),(71,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  ([(61,true),(101,true),(34,true),(13,true),(8,true),(142,false)], ⟨142, 1, [(8,1),(13,1),(34,-1),(61,1),(101,-1)]⟩),
  ([(59,true),(13,true),(8,true),(144,false)], ⟨144, 1, [(8,1),(13,1),(59,1)]⟩),
  ([(55,true),(75,false),(13,true)], ⟨75, 1, [(13,1),(55,-1)]⟩),
  ([(49,false),(34,true),(13,true)], ⟨49, 1, [(13,1),(34,-1)]⟩),
  ([(58,true),(37,true)], ⟨0, 0, [(37,1),(58,-1)]⟩),
  ([(52,true),(37,true)], ⟨0, 0, [(37,1),(52,1)]⟩),
  ([(60,true),(39,true)], ⟨0, 0, [(39,1),(60,-1)]⟩),
  ([(58,true),(39,true),(17,true)], ⟨0, 0, [(39,1),(58,-1)]⟩),
  ([(54,true),(39,true)], ⟨0, 0, [(39,1),(54,1)]⟩),
  ([(58,true),(25,true),(17,true)], ⟨0, 0, [(17,1),(25,-1),(58,-1)]⟩),
  ([(54,true),(25,true)], ⟨0, 0, [(25,-1),(54,1)]⟩),
  ([(52,true),(25,true),(17,true)], ⟨0, 0, [(25,-1),(52,1)]⟩),
  ([(57,true),(81,true),(17,true)], ⟨0, 0, [(57,1),(81,-1)]⟩),
  ([(53,true),(13,true)], ⟨0, 0, [(13,-1),(53,1)]⟩),
  ([(75,true),(102,true),(23,true),(17,true),(13,true)], ⟨0, 0, [(13,-2),(23,1),(75,1),(102,1)]⟩),
  ([(13,true),(10,true)], ⟨0, 0, [(10,-1),(13,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  ([(32,true),(8,true)], ⟨0, 0, [(8,-1),(32,1)]⟩),
  ([(38,true),(31,true)], ⟨0, 0, [(31,1),(38,-1)]⟩),
  ([(43,true),(36,true)], ⟨0, 0, [(36,1),(43,-1)]⟩),
  ([(41,true),(39,true)], ⟨0, 0, [(39,1),(41,1)]⟩),
  ([(41,true),(18,true)], ⟨0, 0, [(18,-1),(41,1)]⟩),
  ([(38,true),(27,true)], ⟨0, 0, [(27,1),(38,-1)]⟩),
  ([(37,true),(25,true),(17,true)], ⟨0, 0, [(17,1),(25,-1),(37,-1)]⟩),
  ([(77,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(77,-1)]⟩),
  ([(14,true),(10,true)], ⟨0, 0, [(10,-1),(14,1)]⟩),
  ([(18,true),(15,true)], ⟨0, 0, [(15,-1),(18,1)]⟩),
  ([(22,true),(9,true)], ⟨0, 0, [(9,-1),(22,1)]⟩),
  ([(40,true),(30,true)], ⟨0, 0, [(30,1),(40,1)]⟩),
  ([(23,true),(9,true)], ⟨0, 0, [(9,-1),(23,1)]⟩),
  ([(32,true),(9,true)], ⟨0, 0, [(9,-1),(32,1)]⟩),
  ([(45,true),(25,true),(9,true)], ⟨0, 0, [(9,-1),(25,1),(45,1)]⟩),
  ([(18,true),(9,true),(110,false)], ⟨110, 1, [(9,1),(18,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  ([(49,false),(25,true),(9,true)], ⟨49, 1, [(9,1),(25,-1)]⟩),
  ([(59,true),(9,true),(163,false)], ⟨163, 1, [(9,1),(59,1)]⟩),
  ([(61,true),(44,true),(9,true),(163,false)], ⟨163, 1, [(9,1),(44,1),(61,1)]⟩),
  ([(24,true),(9,true)], ⟨0, 0, [(9,-1),(24,1)]⟩),
  ([(34,true),(14,true)], ⟨0, 0, [(14,-1),(34,1)]⟩),
  ([(44,true),(38,true)], ⟨0, 0, [(38,1),(44,-1)]⟩),
  ([(54,true),(14,true)], ⟨0, 0, [(14,-1),(54,1)]⟩),
  ([(14,true),(11,true)], ⟨0, 0, [(11,-1),(14,1)]⟩),
  ([(49,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(49,-1)]⟩),
  ([(71,true),(2,true),(37,true),(25,true)], ⟨0, 0, [(2,1),(25,-1),(37,-1),(71,-1)]⟩),
  ([(44,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(44,-1)]⟩),
  ([(33,true),(14,true)], ⟨0, 0, [(14,-1),(33,1)]⟩),
  ([(75,true),(81,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(75,-1),(81,1)]⟩),
  ([(81,true),(102,true),(37,true),(8,true)], ⟨0, 0, [(8,-1),(81,1),(102,1)]⟩),
  ([(81,true),(103,true),(37,true),(8,true)], ⟨0, 0, [(81,1),(103,-1)]⟩),
  ([(70,true),(45,true)], ⟨0, 0, [(45,1),(70,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  ([(75,true),(56,true)], ⟨0, 0, [(56,1),(75,-1)]⟩),
  ([(75,true),(43,true)], ⟨0, 0, [(43,1),(75,-1)]⟩),
  ([(75,true),(81,true),(45,true)], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  ([(3,true),(8,true)], ⟨0, 0, [(3,-1),(8,1)]⟩),
  ([(4,true),(8,true)], ⟨0, 0, [(4,-1),(8,1)]⟩),
  ([(5,true),(8,true)], ⟨0, 0, [(5,-1),(8,1)]⟩),
  ([(8,true),(6,true)], ⟨0, 0, [(6,-1),(8,1)]⟩),
  ([(61,false),(2,true),(8,true)], ⟨61, 1, [(2,1),(8,-1)]⟩),
  ([(78,true),(49,false),(2,true),(37,true),(8,true)], ⟨49, 1, [(2,-1),(8,1),(37,1),(78,1)]⟩),
  ([(78,true),(2,true),(37,true),(24,true),(14,true),(8,true),(162,false)], ⟨162, 1, [(2,1),(8,1),(14,2),(24,-2),(37,1),(78,2)]⟩),
  ([(78,true),(2,true),(37,true),(24,true),(14,true),(8,true),(184,false)], ⟨184, 1, [(2,1),(8,4),(14,2),(24,-2),(37,1),(78,2)]⟩),
  ([(78,true),(2,true),(37,true),(24,true),(14,true),(8,true),(185,false)], ⟨185, 1, [(2,2),(8,2),(14,1),(24,-1),(37,2),(78,1)]⟩),
  ([(78,true),(70,false),(24,true),(8,true)], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩),
  ([(78,true),(37,true),(14,true),(8,true),(183,false)], ⟨183, 1, [(8,1),(14,1),(37,1),(78,1)]⟩),
  ([(75,true),(18,true),(8,true),(183,false)], ⟨183, 1, [(8,1),(18,1),(75,1)]⟩),
  ([(71,true),(2,true),(24,true),(37,false)], ⟨37, 1, [(2,1),(24,-1),(71,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  ([(18,true),(6,true)], ⟨0, 0, [(6,-1),(18,1)]⟩),
  ([(55,true),(35,true)], ⟨0, 0, [(35,-1),(55,1)]⟩),
  ([(40,true),(38,true)], ⟨0, 0, [(38,1),(40,1)]⟩),
  ([(163,true),(61,false),(44,true),(9,true)], ⟨61, 1, [(9,-1),(44,-1),(163,1)]⟩),
  ([(163,true),(14,true),(166,false)], ⟨166, 1, [(14,1),(163,1)]⟩),
  ([(163,true),(3,true),(37,false)], ⟨37, 1, [(3,-1),(163,1)]⟩),
  ([(161,true),(2,true),(37,true),(184,false)], ⟨184, 1, [(2,3),(37,-3),(161,2)]⟩),
  ([(161,true),(2,true),(14,true),(182,false)], ⟨182, 1, [(2,3),(14,3),(161,1)]⟩),
  ([(161,true),(2,true),(37,true),(18,true),(181,false)], ⟨181, 1, [(2,3),(18,3),(37,-3),(161,2)]⟩),
  ([(62,false),(2,true),(9,true)], ⟨62, 1, [(2,1),(9,-1)]⟩),
  ([(161,true),(2,true),(185,false)], ⟨185, 1, [(2,3),(161,1)]⟩),
  ([(2,true),(185,true),(161,false)], ⟨161, 1, [(2,-3),(185,1)]⟩),
  ([(66,true),(2,true),(26,true)], ⟨0, 0, [(26,-1),(66,1)]⟩),
  ([(67,true),(2,true),(26,true)], ⟨0, 0, [(2,1),(26,-1),(67,-1)]⟩),
  ([(40,true),(14,true)], ⟨0, 0, [(14,-1),(40,1)]⟩),
  ([(44,true),(39,true)], ⟨0, 0, [(39,1),(44,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  ([(76,true),(2,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(2,-1),(8,1),(14,-1),(18,1),(76,1)]⟩),
  ([(71,true),(105,true),(78,true),(2,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(2,1),(18,-1),(78,-1),(105,-1)]⟩),
  ([(71,true),(78,true),(103,true),(2,true),(39,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(18,-1),(39,1),(103,-1)]⟩),
  ([(35,true),(29,true),(18,true)], ⟨0, 0, [(18,-1),(29,1),(35,1)]⟩),
  ([(38,true),(26,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(18,1),(26,-1),(38,-1)]⟩),
  ([(36,true),(24,true),(18,true),(14,true),(8,true)], ⟨0, 0, [(8,-1),(24,1),(36,1)]⟩),
  ([(73,true),(2,true),(37,true),(24,true),(14,true),(8,true)], ⟨0, 0, [(14,-1),(73,1)]⟩),
  ([(71,true),(2,true),(35,true),(25,true),(18,true)], ⟨0, 0, [(2,1),(18,-1),(25,-1),(35,1),(71,-1)]⟩),
  ([(105,true),(37,true),(24,true),(18,true)], ⟨0, 0, [(18,-1),(24,1),(37,1),(105,-1)]⟩),
  ([(101,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(101,-1)]⟩),
  ([(99,true),(2,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(99,-1)]⟩),
  ([(94,true),(2,true),(25,true),(8,true)], ⟨0, 0, [(25,-1),(94,1)]⟩),
  ([(37,true),(26,true),(18,true)], ⟨0, 0, [(18,1),(26,-1),(37,-1)]⟩),
  ([(73,true),(2,true),(26,true),(13,true)], ⟨0, 0, [(26,-1),(73,1)]⟩),
  ([(77,true),(2,true),(18,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(8,-1),(13,1),(18,-1),(77,-1)]⟩),
  ([(2,true),(13,true),(183,true)], ⟨0, 0, [(2,1),(13,1),(183,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  ([(79,true),(2,true),(18,true),(13,true),(8,true)], ⟨0, 0, [(18,-1),(79,1)]⟩),
  ([(37,true),(30,true)], ⟨0, 0, [(30,1),(37,-1)]⟩),
  ([(34,true),(30,true),(18,true)], ⟨0, 0, [(18,-1),(30,1),(34,1)]⟩),
  ([(33,true),(31,true)], ⟨0, 0, [(31,1),(33,1)]⟩),
  ([(33,true),(27,true)], ⟨0, 0, [(27,1),(33,1)]⟩),
  ([(34,true),(29,true),(18,true)], ⟨0, 0, [(18,-1),(29,1),(34,1)]⟩),
  ([(2,true),(36,true),(29,true),(18,true)], ⟨0, 0, [(2,-1),(18,1),(29,-1),(36,1)]⟩),
  ([(33,true),(25,true)], ⟨0, 0, [(25,-1),(33,1)]⟩),
  ([(25,true),(10,true)], ⟨0, 0, [(10,-1),(25,1)]⟩),
  ([(44,true),(30,true)], ⟨0, 0, [(30,1),(44,-1)]⟩),
  ([(44,true),(23,true),(10,true)], ⟨0, 0, [(10,-1),(23,1)]⟩),
  ([(44,true),(22,true),(10,true)], ⟨0, 0, [(10,-1),(22,1)]⟩),
  ([(18,true),(11,true)], ⟨0, 0, [(11,-1),(18,1)]⟩),
  ([(35,true),(30,true),(18,true)], ⟨0, 0, [(18,-1),(30,1),(35,1)]⟩),
  ([(2,true),(35,true),(23,true),(18,true)], ⟨0, 0, [(2,-1),(18,1),(23,1),(35,-1)]⟩),
  ([(2,true),(22,true)], ⟨0, 0, [(2,-1),(22,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  ([(2,true),(37,true),(23,true)], ⟨0, 0, [(2,-1),(23,1),(37,1)]⟩),
  ([(37,true),(31,true)], ⟨0, 0, [(31,1),(37,-1)]⟩),
  ([(5,true),(14,true)], ⟨0, 0, [(5,-1),(14,1)]⟩),
  ([(4,true),(22,true)], ⟨0, 0, [(4,-1),(22,1)]⟩),
  ([(4,true),(23,true)], ⟨0, 0, [(4,-1),(23,1)]⟩),
  ([(4,true),(44,true),(190,false)], ⟨190, 1, [(4,1),(44,1)]⟩),
  ([(77,true),(61,true),(44,true),(37,true),(14,true),(187,false)], ⟨187, 1, [(14,1),(37,2),(44,1),(61,-1),(77,1)]⟩),
  ([(81,true),(61,false),(18,true),(14,true)], ⟨61, 1, [(14,-1),(18,1),(81,1)]⟩),
  ([(47,true),(18,true)], ⟨0, 0, [(18,-1),(47,1)]⟩),
  ([(49,true),(45,true)], ⟨0, 0, [(45,1),(49,-1)]⟩),
  ([(40,true),(18,true)], ⟨0, 0, [(18,-1),(40,1)]⟩),
  ([(127,true),(48,true),(18,true)], ⟨0, 0, [(18,-1),(48,-1),(127,1)]⟩),
  ([(127,true),(49,true),(18,true)], ⟨0, 0, [(18,-1),(49,-1),(127,1)]⟩),
  ([(26,true),(24,true)], ⟨0, 0, [(24,1),(26,-1)]⟩),
  ([(48,true),(43,true)], ⟨0, 0, [(43,1),(48,-1)]⟩),
  ([(43,true),(26,true),(9,true)], ⟨0, 0, [(9,-1),(26,1),(43,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  ([(49,true),(29,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(29,1),(49,-1)]⟩),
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
  ([(41,true),(34,true)], ⟨0, 0, [(34,-1),(41,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  ([(74,true),(47,true)], ⟨0, 0, [(47,-1),(74,1)]⟩),
  ([(73,true),(49,true)], ⟨0, 0, [(49,1),(73,1)]⟩),
  ([(40,true),(24,true)], ⟨0, 0, [(24,-1),(40,1)]⟩),
  ([(44,true),(32,true),(24,true)], ⟨0, 0, [(24,-1),(32,1)]⟩),
  ([(32,true),(23,true)], ⟨0, 0, [(23,-1),(32,1)]⟩),
  ([(77,true),(49,true)], ⟨0, 0, [(49,1),(77,-1)]⟩),
  ([(101,true),(49,true),(22,true)], ⟨0, 0, [(22,1),(49,1),(101,-1)]⟩),
  ([(34,true),(17,true),(37,false)], ⟨37, 1, [(17,1),(34,-1)]⟩),
  ([(49,true),(42,true),(20,true),(17,true),(141,false)], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  ([(59,true),(61,false),(42,true),(20,true)], ⟨61, 1, [(20,-1),(42,1),(59,1)]⟩),
  ([(37,true),(17,true),(34,false)], ⟨34, 1, [(17,1),(37,-1)]⟩),
  ([(49,true),(37,true),(17,true),(13,false)], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  ([(47,true),(20,true)], ⟨0, 0, [(20,-1),(47,1)]⟩),
  ([(98,true),(49,true),(44,true),(22,true),(20,true),(17,true)], ⟨0, 0, [(20,-1),(22,1),(98,-1)]⟩),
  ([(44,true),(35,true),(20,true)], ⟨0, 0, [(20,1),(35,-1),(44,-1)]⟩),
  ([(71,true),(94,true),(49,true),(44,true),(17,true)], ⟨0, 0, [(17,-1),(94,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  ([(71,true),(96,true),(49,true),(20,true),(17,true)], ⟨0, 0, [(17,1),(20,-1),(49,1),(71,1),(96,-1)]⟩),
  ([(70,true),(95,true),(49,true),(44,true),(22,true),(20,true),(17,true)], ⟨0, 0, [(20,-2),(22,1),(95,1)]⟩),
  ([(70,true),(99,true),(49,true),(22,true),(17,true)], ⟨0, 0, [(17,-1),(22,1),(99,-1)]⟩),
  ([(53,true),(35,true),(20,true)], ⟨0, 0, [(35,-1),(53,1)]⟩),
  ([(73,true),(46,true)], ⟨0, 0, [(46,-1),(73,1)]⟩),
  ([(114,true),(49,true),(23,true)], ⟨0, 0, [(23,1),(49,1),(114,-1)]⟩),
  ([(49,true),(44,true),(37,true),(14,true),(161,false)], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  ([(61,true),(49,true),(44,true),(37,true),(14,true),(162,false)], ⟨162, 1, [(14,2),(37,-1),(44,2),(49,2),(61,3)]⟩),
  ([(105,true),(37,true),(18,true),(14,true),(28,false)], ⟨28, 1, [(14,1),(18,-1),(37,1),(105,-1)]⟩),
  ([(61,true),(102,true),(49,true),(44,true),(37,true),(18,true),(14,true)], ⟨0, 0, [(18,-1),(102,1)]⟩),
  ([(61,true),(104,true),(18,true),(14,true)], ⟨0, 0, [(14,1),(18,-1),(61,1),(104,-1)]⟩),
  ([(61,true),(103,true),(49,true),(44,true),(37,true),(18,true),(14,true)], ⟨0, 0, [(14,1),(18,-1),(37,1),(103,-1)]⟩),
  ([(32,true),(14,true)], ⟨0, 0, [(14,-1),(32,1)]⟩),
  ([(41,true),(14,true)], ⟨0, 0, [(14,-1),(41,1)]⟩),
  ([(46,true),(14,true)], ⟨0, 0, [(14,-1),(46,1)]⟩),
  ([(59,true),(13,true),(142,false)], ⟨142, 1, [(13,1),(59,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  ([(59,true),(70,false),(17,true),(13,true)], ⟨70, 1, [(13,1),(17,-1),(59,1)]⟩),
  ([(24,true),(13,true),(28,false)], ⟨28, 1, [(13,1),(24,-1)]⟩),
  ([(61,true),(44,true),(13,true),(142,false)], ⟨142, 1, [(13,1),(44,1),(61,1)]⟩),
  ([(54,true),(49,true),(13,true)], ⟨0, 0, [(13,-1),(49,1),(54,1)]⟩),
  ([(49,true),(31,true),(13,true)], ⟨0, 0, [(31,1),(49,-1)]⟩),
  ([(49,true),(13,true),(34,false)], ⟨34, 1, [(13,1),(49,-1)]⟩),
  ([(4,true),(13,true)], ⟨0, 0, [(4,-1),(13,1)]⟩),
  ([(142,true),(3,true),(37,true)], ⟨0, 0, [(3,-1),(37,-1),(142,1)]⟩),
  ([(70,true),(2,true),(17,true),(28,false)], ⟨28, 1, [(2,-1),(17,1),(70,1)]⟩),
  ([(5,true),(13,true)], ⟨0, 0, [(5,-1),(13,1)]⟩),
  ([(3,true),(23,true)], ⟨0, 0, [(3,-1),(23,1)]⟩),
  ([(71,true),(2,true),(38,true),(13,true),(8,true),(158,false)], ⟨158, 1, [(2,1),(8,1),(13,3),(38,2),(71,1)]⟩),
  ([(71,true),(2,true),(38,true),(17,true),(13,true),(8,true),(156,false)], ⟨156, 1, [(2,1),(8,1),(13,3),(17,2),(38,2),(71,1)]⟩),
  ([(2,true),(38,true),(13,true),(159,false)], ⟨159, 1, [(2,1),(13,1),(38,1)]⟩),
  ([(2,true),(38,true),(13,true),(157,false)], ⟨157, 1, [(2,1),(13,2),(38,1)]⟩),
  ([(38,true),(17,true),(13,true),(45,false)], ⟨45, 1, [(13,1),(17,-1),(38,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  ([(38,true),(13,true),(127,false)], ⟨127, 1, [(13,1),(38,1)]⟩),
  ([(142,true),(39,true),(13,true)], ⟨0, 0, [(13,1),(39,1),(142,-1)]⟩),
  ([(2,true),(39,true),(25,true)], ⟨0, 0, [(2,-1),(25,1),(39,1)]⟩),
  ([(32,true),(13,true)], ⟨0, 0, [(13,-1),(32,1)]⟩),
  ([(81,true),(119,true),(144,true),(142,true)], ⟨0, 0, [(81,1),(119,-1),(142,-2),(144,1)]⟩),
  ([(3,true),(37,true),(163,false)], ⟨163, 1, [(3,1),(37,1)]⟩),
  ([(3,true),(13,true),(90,false)], ⟨90, 1, [(3,1),(13,-1)]⟩),
  ([(70,true),(163,true),(17,true)], ⟨0, 0, [(17,1),(70,1),(163,-1)]⟩),
  ([(3,true),(45,true),(25,true)], ⟨0, 0, [(3,-1),(25,1),(45,1)]⟩),
  ([(42,true),(27,true)], ⟨0, 0, [(27,1),(42,1)]⟩),
  ([(3,true),(45,true),(29,true),(17,true)], ⟨0, 0, [(3,-1),(17,1),(29,-1),(45,1)]⟩),
  ([(45,true),(31,true)], ⟨0, 0, [(31,1),(45,-1)]⟩),
  ([(17,true),(6,true)], ⟨0, 0, [(6,-1),(17,1)]⟩),
  ([(127,true),(159,true),(23,true),(13,true)], ⟨0, 0, [(13,-1),(23,1),(127,2),(159,-1)]⟩),
  ([(29,true),(17,true),(25,false)], ⟨25, 1, [(17,1),(29,-1)]⟩),
  ([(127,true),(8,false),(29,true)], ⟨8, 1, [(29,-1),(127,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  ([(127,true),(78,true),(157,true),(17,true),(29,false)], ⟨29, 1, [(17,1),(78,1),(127,2),(157,-1)]⟩),
  ([(25,true),(17,true),(29,false)], ⟨29, 1, [(17,1),(25,-1)]⟩),
  ([(101,true),(159,true),(17,true),(13,true),(8,true),(160,false)], ⟨160, 1, [(8,-1),(13,1),(17,-1),(101,-1),(159,2)]⟩),
  ([(101,true),(159,true),(17,true),(13,true),(8,true),(158,false)], ⟨158, 1, [(8,1),(13,1),(17,-1),(101,-1),(159,2)]⟩),
  ([(101,true),(159,true),(17,true),(13,true),(8,true),(156,false)], ⟨156, 1, [(8,1),(13,1),(17,1),(101,-1),(159,2)]⟩),
  ([(159,true),(2,true),(127,false)], ⟨127, 1, [(2,-1),(159,1)]⟩),
  ([(60,true),(17,true),(8,true),(159,false)], ⟨159, 1, [(8,1),(17,1),(60,1)]⟩),
  ([(157,true),(13,true),(159,false)], ⟨159, 1, [(13,-1),(157,1)]⟩),
  ([(29,true),(8,true),(127,false)], ⟨127, 1, [(8,1),(29,1)]⟩),
  ([(127,true),(2,true),(159,false)], ⟨159, 1, [(2,1),(127,1)]⟩),
  ([(127,true),(78,false),(159,true),(17,true),(13,true),(8,true)], ⟨78, 1, [(8,-1),(13,1),(17,-1),(127,-1),(159,1)]⟩),
  ([(127,true),(13,true),(38,false)], ⟨38, 1, [(13,-1),(127,1)]⟩),
  ([(127,true),(81,true),(102,true)], ⟨0, 0, [(81,1),(102,1)]⟩),
  ([(104,true),(81,true),(101,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(81,1),(104,-1)]⟩),
  ([(75,true),(103,true),(23,true),(17,true),(13,true)], ⟨0, 0, [(13,-1),(23,1),(75,1),(103,-1)]⟩),
  ([(70,true),(59,false),(17,true),(13,true)], ⟨59, 1, [(13,-1),(17,1),(70,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  ([(75,true),(61,false),(42,true),(13,true)], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩),
  ([(78,true),(61,false),(17,true),(13,true)], ⟨61, 1, [(13,-1),(17,1),(78,1)]⟩),
  ([(71,true),(70,false),(37,true),(17,true),(13,true)], ⟨70, 1, [(13,1),(17,-1),(37,1),(71,1)]⟩),
  ([(44,true),(27,true),(20,true)], ⟨0, 0, [(27,1),(44,-1)]⟩),
  ([(96,true),(160,true),(20,true)], ⟨0, 0, [(20,-3),(96,-3),(160,1)]⟩),
  ([(92,true),(160,true),(17,true),(13,true),(156,false)], ⟨156, 1, [(13,2),(17,2),(92,2),(160,1)]⟩),
  ([(142,true),(2,true),(28,false)], ⟨28, 1, [(2,-1),(142,1)]⟩),
  ([(3,true),(43,true),(25,true)], ⟨0, 0, [(3,-1),(25,1),(43,1)]⟩),
  ([(13,true),(6,true)], ⟨0, 0, [(6,-1),(13,1)]⟩),
  ([(37,true),(27,true)], ⟨0, 0, [(27,1),(37,-1)]⟩),
  ([(41,true),(25,true)], ⟨0, 0, [(25,-1),(41,1)]⟩),
  ([(46,true),(25,true),(13,true)], ⟨0, 0, [(25,-1),(46,1)]⟩),
  ([(3,true),(22,true)], ⟨0, 0, [(3,-1),(22,1)]⟩),
  ([(46,true),(41,true)], ⟨0, 0, [(41,-1),(46,1)]⟩),
  ([(46,true),(45,true)], ⟨0, 0, [(45,1),(46,1)]⟩),
  ([(43,true),(35,true),(13,true)], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  ([(17,true),(11,true)], ⟨0, 0, [(11,-1),(17,1)]⟩),
  ([(48,true),(27,true),(8,true)], ⟨0, 0, [(27,1),(48,-1)]⟩),
  ([(48,true),(42,true),(13,true)], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  ([(79,true),(56,true),(17,true)], ⟨0, 0, [(17,-1),(56,1),(79,1)]⟩),
  ([(80,true),(116,true),(8,true)], ⟨0, 0, [(8,-1),(80,1),(116,1)]⟩),
  ([(80,true),(117,true),(8,true)], ⟨0, 0, [(80,1),(117,-1)]⟩),
  ([(76,true),(80,true)], ⟨0, 0, [(76,1),(80,-1)]⟩),
  ([(20,true),(8,true),(110,false)], ⟨110, 1, [(8,1),(20,-1)]⟩),
  ([(98,true),(35,true),(23,true)], ⟨0, 0, [(23,1),(35,-1),(98,-1)]⟩),
  ([(101,true),(35,true),(23,true),(20,true),(17,true)], ⟨0, 0, [(23,1),(35,-1),(101,-1)]⟩),
  ([(159,true),(20,true),(13,true),(155,false)], ⟨155, 1, [(13,1),(20,1),(159,1)]⟩),
  ([(71,true),(57,true),(20,true)], ⟨0, 0, [(57,1),(71,-1)]⟩),
  ([(80,true),(127,true),(20,true)], ⟨0, 0, [(20,-1),(80,-1),(127,1)]⟩),
  ([(81,true),(118,true),(8,true)], ⟨0, 0, [(81,1),(118,-1)]⟩),
  ([(127,true),(81,true),(156,true),(17,true),(8,true),(155,false)], ⟨155, 1, [(8,-1),(17,-1),(81,-1),(127,-1),(156,1)]⟩),
  ([(48,true),(26,true),(13,true)], ⟨0, 0, [(13,1),(26,-1),(48,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  ([(73,true),(56,true),(13,true)], ⟨0, 0, [(13,-1),(56,1),(73,1)]⟩),
  ([(127,true),(58,true),(13,true)], ⟨0, 0, [(13,-1),(58,-1),(127,1)]⟩),
  ([(77,true),(56,true),(13,true)], ⟨0, 0, [(56,1),(77,-1)]⟩),
  ([(127,true),(103,true),(20,true)], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  ([(61,true),(100,true),(17,true),(13,true)], ⟨0, 0, [(13,1),(17,-1),(61,1),(100,-1)]⟩),
  ([(61,true),(127,true),(97,true),(23,true),(20,true)], ⟨0, 0, [(20,-2),(23,1),(61,1),(97,-1),(127,1)]⟩),
  ([(61,true),(127,true),(99,true),(17,true),(13,true)], ⟨0, 0, [(17,-1),(99,-1),(127,1)]⟩),
  ([(61,true),(127,true),(95,true),(23,true),(20,true)], ⟨0, 0, [(20,-4),(23,1),(61,1),(95,1),(127,2)]⟩),
  ([(127,true),(159,true),(47,true),(13,true),(201,false)], ⟨201, 1, [(13,1),(47,1),(127,1),(159,1)]⟩),
  ([(79,true),(127,true),(159,true),(48,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(8,-1),(48,1),(79,1)]⟩),
  ([(80,true),(105,true),(160,true),(159,true)], ⟨0, 0, [(80,-3),(105,3),(159,-3),(160,2)]⟩),
  ([(79,true),(105,true),(160,true),(159,true)], ⟨0, 0, [(79,1),(105,1),(159,-5),(160,3)]⟩),
  ([(80,true),(127,true),(104,true),(160,true),(159,true)], ⟨0, 0, [(80,-1),(104,1),(127,2),(159,-1)]⟩),
  ([(79,true),(102,true),(160,true),(159,true)], ⟨0, 0, [(79,-1),(102,1)]⟩),
  ([(79,true),(103,true),(160,true),(159,true)], ⟨0, 0, [(79,1),(103,1),(159,-2),(160,1)]⟩),
  ([(79,true),(127,true),(104,true),(160,true),(159,true)], ⟨0, 0, [(79,1),(104,1),(127,4),(159,-1),(160,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  ([(74,true),(127,true),(81,true),(17,true)], ⟨0, 0, [(17,-2),(74,1),(81,1),(127,1)]⟩),
  ([(129,true),(13,true),(204,false)], ⟨204, 1, [(13,1),(129,1)]⟩),
  ([(48,true),(13,true),(35,false)], ⟨35, 1, [(13,1),(48,-1)]⟩),
  ([(127,true),(120,true),(81,false),(159,true),(8,true)], ⟨81, 1, [(8,-1),(120,1),(127,-1),(159,1)]⟩),
  ([(118,true),(159,true),(48,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(8,2),(13,-1),(17,1),(48,1),(118,-1),(159,-1)]⟩),
  ([(127,true),(119,true),(48,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(8,1),(48,1),(119,-1),(127,-1)]⟩),
  ([(127,true),(20,true),(13,true),(35,false)], ⟨35, 1, [(13,1),(20,1),(127,-1)]⟩),
  ([(71,true),(73,true),(127,true),(17,true)], ⟨0, 0, [(17,-2),(73,1),(127,1)]⟩),
  ([(56,true),(127,true),(81,true),(17,true)], ⟨0, 0, [(17,1),(56,1),(81,-1),(127,-1)]⟩),
  ([(56,true),(20,true),(17,true),(13,true),(8,true),(176,false)], ⟨176, 1, [(8,1),(13,1),(17,1),(20,1),(56,1)]⟩),
  ([(56,true),(101,true),(20,true),(17,true),(13,true),(8,true),(179,false)], ⟨179, 1, [(8,1),(13,1),(17,1),(20,2),(56,2),(101,1)]⟩),
  ([(176,true),(17,true),(8,true),(128,false)], ⟨128, 1, [(8,-1),(17,-1),(176,1)]⟩),
  ([(127,true),(176,true),(1,false),(17,true),(8,true)], ⟨1, 1, [(8,-1),(17,-1),(127,-1),(176,1)]⟩),
  ([(71,true),(76,true),(61,true),(20,true),(13,true)], ⟨0, 0, [(13,-1),(20,1),(61,-1),(71,-1),(76,2)]⟩),
  ([(71,true),(61,true),(127,true),(13,true),(160,false)], ⟨160, 1, [(13,1),(61,1),(71,1),(127,2)]⟩),
  ([(75,true),(35,true),(13,true)], ⟨0, 0, [(13,1),(35,-1),(75,-1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  ([(80,true),(55,true),(13,true)], ⟨0, 0, [(13,1),(55,-1),(80,-1)]⟩),
  ([(50,true),(26,true),(17,true)], ⟨0, 0, [(26,-1),(50,1)]⟩),
  ([(127,true),(81,true),(159,true),(50,true)], ⟨0, 0, [(50,1),(81,1),(127,1),(159,-1)]⟩),
  ([(116,true),(127,true),(160,true),(50,true),(8,true)], ⟨0, 0, [(50,-1),(116,1)]⟩),
  ([(127,true),(117,true),(160,true),(50,true),(8,true)], ⟨0, 0, [(8,1),(50,-1),(117,-1)]⟩),
  ([(127,true),(118,true),(160,true),(50,true),(8,true)], ⟨0, 0, [(8,-3),(50,2),(118,2),(127,4),(160,-1)]⟩),
  ([(127,true),(119,true),(50,true),(8,true)], ⟨0, 0, [(8,-2),(50,1),(119,1),(127,1)]⟩),
  ([(66,true),(35,true)], ⟨0, 0, [(35,-1),(66,1)]⟩),
  ([(95,true),(48,true),(2,true)], ⟨0, 0, [(2,-1),(48,1),(95,1)]⟩),
  ([(96,true),(48,true),(2,true)], ⟨0, 0, [(48,1),(96,-1)]⟩),
  ([(71,true),(45,true),(2,true),(17,true),(13,true),(8,true),(160,false)], ⟨160, 1, [(2,1),(8,-1),(13,1),(17,2),(45,2),(71,1)]⟩),
  ([(71,true),(45,true),(2,true),(17,true),(13,true),(8,true),(158,false)], ⟨158, 1, [(2,1),(8,1),(13,1),(17,2),(45,2),(71,1)]⟩),
  ([(45,true),(2,true),(17,true),(13,true),(157,false)], ⟨157, 1, [(2,1),(13,1),(17,1),(45,1)]⟩),
  ([(54,true),(45,true),(13,true)], ⟨0, 0, [(13,-1),(45,1),(54,1)]⟩),
  ([(71,true),(79,true),(35,true),(17,true),(13,true)], ⟨0, 0, [(35,-1),(79,1)]⟩),
  ([(54,true),(35,true)], ⟨0, 0, [(35,-1),(54,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  ([(58,true),(35,true),(17,true)], ⟨0, 0, [(17,1),(35,-1),(58,-1)]⟩),
  ([(176,true),(2,true),(39,true),(179,false)], ⟨179, 1, [(2,1),(39,1),(176,1)]⟩),
  ([(176,true),(2,true),(39,true),(180,false)], ⟨180, 1, [(2,-1),(39,1),(176,1)]⟩),
  ([(128,true),(2,true),(20,true),(13,true),(26,false)], ⟨26, 1, [(2,1),(13,1),(20,1),(128,-1)]⟩),
  ([(128,true),(8,true),(178,false)], ⟨178, 1, [(8,1),(128,1)]⟩),
  ([(2,true),(39,true),(180,true),(176,false)], ⟨176, 1, [(2,1),(39,-1),(180,1)]⟩),
  ([(101,true),(2,true),(39,true),(13,true),(128,false)], ⟨128, 1, [(2,1),(13,1),(39,1),(101,-1)]⟩),
  ([(52,true),(13,true)], ⟨0, 0, [(13,-1),(52,1)]⟩),
  ([(79,true),(144,true),(142,true),(18,true),(13,true)], ⟨0, 0, [(18,-1),(79,1)]⟩),
  ([(70,true),(57,true)], ⟨0, 0, [(57,1),(70,-1)]⟩),
  ([(58,true),(35,true),(18,true)], ⟨0, 0, [(18,1),(35,-1),(58,-1)]⟩),
  ([(45,true),(44,true)], ⟨0, 0, [(44,-1),(45,1)]⟩),
  ([(61,true),(78,true),(18,true),(13,true)], ⟨0, 0, [(13,1),(18,-1),(61,1),(78,-1)]⟩),
  ([(57,true),(78,true),(13,true)], ⟨0, 0, [(57,1),(78,-1)]⟩),
  ([(46,true),(18,true)], ⟨0, 0, [(18,-1),(46,1)]⟩),
  ([(78,true),(142,true),(44,true),(18,true)], ⟨0, 0, [(18,-1),(44,-1),(78,-1),(142,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  ([(71,true),(56,true),(35,true),(25,true),(18,true),(13,true),(8,true)], ⟨0, 0, [(18,-1),(35,1),(56,1),(71,-1)]⟩),
  ([(78,true),(120,true),(142,true),(35,true),(25,true),(18,true),(13,true),(8,true)], ⟨0, 0, [(18,-2),(35,1),(78,-1),(120,-1),(142,1)]⟩),
  ([(61,true),(94,true),(35,true),(20,true),(17,true),(13,true)], ⟨0, 0, [(17,-1),(94,1)]⟩),
  ([(35,true),(20,true),(13,true),(127,false)], ⟨127, 1, [(13,1),(20,1),(35,-1)]⟩),
  ([(61,true),(74,false),(50,true),(17,true),(13,true)], ⟨74, 1, [(13,-1),(17,1),(50,1),(61,-1)]⟩),
  ([(110,true),(55,true),(59,false),(8,true)], ⟨59, 1, [(8,1),(55,-1),(110,-1)]⟩),
  ([(81,true),(142,true),(50,true)], ⟨0, 0, [(50,1),(81,1),(142,-1)]⟩),
  ([(60,true),(71,true),(34,true),(13,true)], ⟨0, 0, [(13,-1),(34,1),(60,1),(71,-1)]⟩),
  ([(76,true),(79,true)], ⟨0, 0, [(76,1),(79,1)]⟩),
  ([(34,true),(30,true),(20,true)], ⟨0, 0, [(20,-1),(30,1),(34,1)]⟩),
  ([(127,true),(160,true),(42,true),(8,true),(175,false)], ⟨175, 1, [(8,2),(42,2),(127,2),(160,1)]⟩),
  ([(127,true),(159,true),(34,true),(176,false)], ⟨176, 1, [(34,1),(127,1),(159,1)]⟩),
  ([(127,true),(41,true),(20,true),(13,true)], ⟨0, 0, [(13,-1),(20,-1),(41,1),(127,1)]⟩),
  ([(45,true),(8,true),(25,false)], ⟨25, 1, [(8,1),(45,-1)]⟩),
  ([(60,true),(2,false),(45,true),(8,true)], ⟨2, 1, [(8,1),(45,-1),(60,1)]⟩),
  ([(60,false),(45,true),(2,true),(8,true)], ⟨60, 1, [(2,1),(8,-1),(45,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  ([(61,true),(97,true),(42,true),(22,true),(13,true)], ⟨0, 0, [(22,1),(42,-1),(97,-1)]⟩),
  ([(79,true),(20,true)], ⟨0, 0, [(20,-1),(79,1)]⟩),
  ([(74,true),(20,true)], ⟨0, 0, [(20,-1),(74,1)]⟩),
  ([(46,true),(20,true)], ⟨0, 0, [(20,-1),(46,1)]⟩),
  ([(48,true),(45,true),(20,true),(14,true)], ⟨0, 0, [(14,-1),(20,1),(45,-1),(48,1)]⟩),
  ([(75,true),(48,true)], ⟨0, 0, [(48,1),(75,-1)]⟩),
  ([(48,true),(44,true),(20,true),(17,true)], ⟨0, 0, [(17,-1),(20,1),(44,-1),(48,1)]⟩),
  ([(71,true),(81,true),(20,true),(14,true)], ⟨0, 0, [(14,-1),(20,1),(71,-1),(81,1)]⟩),
  ([(2,true),(20,true),(97,false)], ⟨97, 1, [(2,1),(20,-1)]⟩),
  ([(35,true),(31,true),(20,true)], ⟨0, 0, [(20,-1),(31,1),(35,1)]⟩),
  ([(55,false),(2,true),(24,true),(20,true)], ⟨55, 1, [(2,-1),(20,1),(24,1)]⟩),
  ([(48,true),(2,true),(20,true),(159,false)], ⟨159, 1, [(2,1),(20,1),(48,1)]⟩),
  ([(104,true),(2,true),(20,true)], ⟨0, 0, [(2,1),(20,-1),(104,-1)]⟩),
  ([(2,true),(38,true),(24,true)], ⟨0, 0, [(2,-1),(24,1),(38,1)]⟩),
  ([(38,true),(26,true),(20,true)], ⟨0, 0, [(20,1),(26,-1),(38,-1)]⟩),
  ([(71,true),(104,true),(20,true),(17,true)], ⟨0, 0, [(17,1),(20,-1),(71,1),(104,-1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  ([(48,true),(42,true),(17,true)], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  ([(71,true),(141,true),(142,true),(54,false),(33,true),(17,true)], ⟨54, 1, [(17,1),(33,1),(71,1),(141,1),(142,-2)]⟩),
  ([(142,true),(70,false),(17,true)], ⟨70, 1, [(17,-1),(142,1)]⟩),
  ([(142,true),(20,true),(9,true),(206,false)], ⟨206, 1, [(9,1),(20,1),(142,1)]⟩),
  ([(85,true),(142,true),(8,false),(20,true),(13,true)], ⟨8, 1, [(13,1),(20,1),(85,1),(142,-1)]⟩),
  ([(105,true),(85,false),(142,true),(17,true)], ⟨85, 1, [(17,-1),(105,1),(142,1)]⟩),
  ([(20,true),(183,true),(206,false)], ⟨206, 1, [(20,1),(183,1)]⟩),
  ([(100,true),(142,true),(44,true),(17,true)], ⟨0, 0, [(17,-1),(44,-1),(100,-1),(142,1)]⟩),
  ([(142,true),(36,true),(20,true)], ⟨0, 0, [(20,1),(36,1),(142,-1)]⟩),
  ([(44,true),(36,true),(20,true)], ⟨0, 0, [(36,1),(44,-1)]⟩),
  ([(4,true),(24,true)], ⟨0, 0, [(4,-1),(24,1)]⟩),
  ([(103,true),(49,true),(2,true),(20,true)], ⟨0, 0, [(2,1),(20,-1),(103,-1)]⟩),
  ([(39,true),(30,true),(17,true),(9,true)], ⟨0, 0, [(9,-1),(17,1),(30,-1),(39,1)]⟩),
  ([(49,true),(31,true),(9,true)], ⟨0, 0, [(31,1),(49,-1)]⟩),
  ([(2,true),(36,true),(26,true)], ⟨0, 0, [(2,-1),(26,1),(36,1)]⟩),
  ([(39,true),(26,true),(20,true),(17,true),(9,true)], ⟨0, 0, [(9,-1),(17,1),(20,-1),(26,1),(39,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  ([(61,true),(3,true),(35,true),(29,true),(20,true),(9,true),(184,false)], ⟨184, 1, [(3,4),(9,1),(20,1),(29,2),(35,-1),(61,-1)]⟩),
  ([(3,true),(29,true),(9,true),(183,false)], ⟨183, 1, [(3,1),(9,1),(29,1)]⟩),
  ([(61,true),(3,true),(35,true),(29,true),(20,true),(9,true),(185,false)], ⟨185, 1, [(3,2),(9,2),(20,2),(29,1),(35,-2),(61,1)]⟩),
  ([(3,true),(29,true),(142,false)], ⟨142, 1, [(3,1),(29,1)]⟩),
  ([(61,true),(3,true),(35,true),(29,true),(20,true),(17,true),(9,true),(207,false)], ⟨207, 1, [(3,4),(9,1),(17,3),(20,1),(29,2),(35,-1),(61,-1)]⟩),
  ([(61,true),(3,true),(35,true),(29,true),(20,true),(9,true),(186,false)], ⟨186, 1, [(3,1),(9,1),(20,1),(29,2),(35,-1),(61,-1)]⟩),
  ([(3,true),(29,true),(20,true),(9,true),(35,false),(184,true),(185,true)], ⟨35, 3, [(3,6),(9,3),(20,3),(29,3),(184,-1),(185,-1)]⟩),
  ([(3,true),(184,true),(186,false)], ⟨186, 1, [(3,-3),(184,1)]⟩),
  ([(3,true),(186,true),(184,false)], ⟨184, 1, [(3,3),(186,1)]⟩),
  ([(53,true),(38,true)], ⟨0, 0, [(38,1),(53,1)]⟩),
  ([(142,true),(39,true),(17,true)], ⟨0, 0, [(17,1),(39,1),(142,-1)]⟩),
  ([(49,true),(30,true),(17,true),(8,true)], ⟨0, 0, [(8,1),(17,-1),(30,1),(49,-1)]⟩),
  ([(49,true),(31,true),(8,true)], ⟨0, 0, [(31,1),(49,-1)]⟩),
  ([(71,true),(2,true),(31,true),(17,true),(13,true),(8,true),(202,false)], ⟨202, 1, [(2,1),(8,3),(13,1),(17,4),(31,2),(71,1)]⟩),
  ([(2,true),(31,true),(20,true),(17,true),(13,true),(8,true),(201,false)], ⟨201, 1, [(2,1),(8,1),(13,1),(17,1),(20,1),(31,1)]⟩),
  ([(2,true),(31,true),(17,true),(8,true),(129,false)], ⟨129, 1, [(2,1),(8,1),(17,1),(31,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  ([(71,true),(2,true),(31,true),(17,true),(13,true),(8,true),(203,false)], ⟨203, 1, [(2,1),(8,3),(13,1),(17,2),(31,2),(71,1)]⟩),
  ([(71,true),(2,true),(31,true),(17,true),(13,true),(8,true),(205,false)], ⟨205, 1, [(2,1),(8,1),(13,1),(17,2),(31,2),(71,1)]⟩),
  ([(31,true),(17,true),(8,true),(140,false)], ⟨140, 1, [(8,1),(17,1),(31,1)]⟩),
  ([(43,true),(8,true),(26,false)], ⟨26, 1, [(8,1),(43,-1)]⟩),
  ([(43,true),(39,true),(20,true),(17,true),(13,true),(180,false)], ⟨180, 1, [(13,1),(17,1),(20,1),(39,1),(43,1)]⟩),
  ([(127,true),(38,true),(13,false)], ⟨13, 1, [(38,-1),(127,1)]⟩),
  ([(102,true),(159,true),(20,true)], ⟨0, 0, [(20,-1),(102,1)]⟩),
  ([(59,true),(35,true),(20,true)], ⟨0, 0, [(20,1),(35,-1),(59,-1)]⟩),
  ([(71,true),(77,true),(2,true),(24,true),(17,true),(8,true),(185,false)], ⟨185, 1, [(2,3),(8,2),(17,1),(24,-2),(71,-1),(77,1)]⟩),
  ([(71,true),(2,true),(17,true),(101,false)], ⟨101, 1, [(2,1),(17,-1),(71,-1)]⟩),
  ([(77,true),(17,true),(8,true),(183,false)], ⟨183, 1, [(8,1),(17,1),(77,1)]⟩),
  ([(44,false),(24,true),(8,true)], ⟨44, 1, [(8,1),(24,-1)]⟩),
  ([(42,true),(26,true)], ⟨0, 0, [(26,-1),(42,1)]⟩),
  ([(52,true),(3,true),(30,true),(9,true)], ⟨0, 0, [(3,-1),(52,1)]⟩),
  ([(53,true),(30,true)], ⟨0, 0, [(30,1),(53,1)]⟩),
  ([(54,true),(3,true),(30,true),(17,true),(9,true)], ⟨0, 0, [(17,-1),(30,1),(54,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  ([(58,true),(3,true),(30,true),(9,true)], ⟨0, 0, [(30,1),(58,-1)]⟩),
  ([(60,true),(78,true),(30,true)], ⟨0, 0, [(30,1),(60,-1),(78,1)]⟩),
  ([(61,true),(78,true),(17,true),(9,true)], ⟨0, 0, [(9,-1),(17,1),(61,-1),(78,1)]⟩),
  ([(53,true),(26,true),(20,true)], ⟨0, 0, [(26,-1),(53,1)]⟩),
  ([(52,true),(3,true),(26,true),(20,true),(9,true)], ⟨0, 0, [(9,-1),(20,1),(26,-1),(52,1)]⟩),
  ([(54,true),(3,true),(26,true),(20,true),(17,true),(9,true)], ⟨0, 0, [(26,-1),(54,1)]⟩),
  ([(58,true),(3,true),(26,true),(20,true),(9,true)], ⟨0, 0, [(20,1),(26,-1),(58,-1)]⟩),
  ([(60,true),(78,true),(26,true),(20,true)], ⟨0, 0, [(20,1),(26,-1),(60,-1),(78,1)]⟩),
  ([(45,true),(27,true),(20,true),(17,true)], ⟨0, 0, [(27,1),(45,-1)]⟩),
  ([(45,true),(35,true),(8,true),(105,false)], ⟨105, 1, [(8,1),(35,-1),(45,-1)]⟩),
  ([(71,true),(78,true),(26,true),(20,true),(17,true),(8,true),(180,false)], ⟨180, 1, [(8,2),(17,1),(20,2),(26,-2),(71,-1),(78,1)]⟩),
  ([(78,true),(2,true),(17,true),(8,true),(13,false)], ⟨13, 1, [(2,-1),(8,1),(17,1),(78,1)]⟩),
  ([(127,true),(78,true),(176,true),(119,true),(20,true),(17,true)], ⟨0, 0, [(17,-1),(20,-2),(78,-1),(119,-2),(127,-1),(176,1)]⟩),
  ([(127,true),(78,true),(176,true),(117,true),(24,true),(20,true),(17,true)], ⟨0, 0, [(17,-2),(20,-1),(24,1),(117,-1),(127,2)]⟩),
  ([(116,true),(127,true),(78,true),(176,true),(24,true),(20,true),(17,true)], ⟨0, 0, [(17,-3),(20,-1),(24,1),(116,1),(127,2)]⟩),
  ([(71,true),(127,true),(111,true),(159,true),(33,true),(23,true),(20,true)], ⟨0, 0, [(20,-3),(23,1),(33,1),(71,1),(111,-2),(127,3),(159,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  ([(127,true),(106,true),(159,true),(33,true),(17,true)], ⟨0, 0, [(17,-4),(33,1),(106,1),(127,2)]⟩),
  ([(71,true),(127,true),(107,true),(159,true),(33,true),(23,true),(20,true)], ⟨0, 0, [(20,-4),(23,1),(107,1),(127,2)]⟩),
  ([(71,true),(127,true),(108,true),(159,true),(33,true),(23,true),(20,true)], ⟨0, 0, [(20,-3),(23,1),(108,-1),(127,2)]⟩),
  ([(112,true),(127,true),(159,true),(33,true),(17,true)], ⟨0, 0, [(17,-1),(33,1),(112,-1),(127,4),(159,-2)]⟩),
  ([(113,true),(159,true),(33,true),(17,true)], ⟨0, 0, [(17,-3),(33,1),(113,-1),(159,1)]⟩),
  ([(71,true),(127,true),(114,true),(159,true),(33,true),(23,true),(17,true)], ⟨0, 0, [(17,-2),(23,1),(114,-2),(127,1)]⟩),
  ([(127,true),(115,true),(33,true),(17,true)], ⟨0, 0, [(17,-2),(33,1),(115,-1),(127,1)]⟩),
  ([(71,true),(127,true),(109,true),(159,true),(33,true),(23,true),(20,true)], ⟨0, 0, [(20,-2),(23,1),(109,-1),(127,1)]⟩),
  ([(110,true),(127,true),(23,true),(20,true)], ⟨0, 0, [(20,-2),(23,1),(110,-1),(127,1)]⟩),
  ([(5,true),(17,true)], ⟨0, 0, [(5,-1),(17,1)]⟩),
  ([(3,true),(32,true)], ⟨0, 0, [(3,-1),(32,1)]⟩),
  ([(71,true),(3,true),(24,true)], ⟨0, 0, [(3,-1),(24,1),(71,1)]⟩),
  ([(44,true),(26,true),(20,true)], ⟨0, 0, [(20,1),(26,-1),(44,-1)]⟩),
  ([(71,true),(90,true)], ⟨0, 0, [(71,1),(90,-1)]⟩),
  ([(71,true),(53,true),(142,true),(3,true)], ⟨0, 0, [(3,-2),(53,1),(71,1),(142,1)]⟩),
  ([(71,true),(56,true),(141,true),(20,true)], ⟨0, 0, [(20,1),(56,2),(71,-2),(141,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  ([(61,true),(141,true),(142,true),(3,true)], ⟨0, 0, [(3,-1),(61,-1),(141,-1),(142,2)]⟩),
  ([(3,true),(45,true),(34,true)], ⟨0, 0, [(3,-1),(34,1),(45,1)]⟩),
  ([(71,true),(53,true),(29,true)], ⟨0, 0, [(29,1),(53,1),(71,1)]⟩),
  ([(32,true),(26,true),(20,true)], ⟨0, 0, [(26,-1),(32,1)]⟩),
  ([(4,true),(36,true),(26,true)], ⟨0, 0, [(4,-1),(26,1),(36,1)]⟩),
  ([(33,true),(9,true)], ⟨0, 0, [(9,-1),(33,1)]⟩),
  ([(45,true),(35,true),(20,true),(17,true),(9,true)], ⟨0, 0, [(9,-1),(17,1),(20,-1),(35,1),(45,1)]⟩),
  ([(45,true),(38,true),(17,true),(9,true)], ⟨0, 0, [(9,-1),(17,1),(38,-1),(45,1)]⟩),
  ([(52,true),(141,true),(3,true),(42,true),(20,true),(9,true)], ⟨0, 0, [(3,-1),(52,1)]⟩),
  ([(58,true),(141,true),(3,true),(42,true),(20,true),(9,true)], ⟨0, 0, [(3,1),(9,-3),(20,-3),(42,3),(58,-1),(141,2)]⟩),
  ([(161,true),(2,true),(37,true),(8,true),(162,false)], ⟨162, 1, [(2,3),(8,-3),(37,-3),(161,2)]⟩),
  ([(73,true),(2,true),(37,true),(17,true),(8,true)], ⟨0, 0, [(17,-1),(73,1)]⟩),
  ([(2,true),(13,true),(180,true),(177,false)], ⟨177, 1, [(2,2),(13,2),(180,1)]⟩),
  ([(105,true),(2,true),(17,true),(8,true),(180,true),(175,false)], ⟨175, 1, [(2,2),(8,2),(17,2),(105,-2),(180,1)]⟩),
  ([(103,true),(2,true),(26,true),(17,true),(8,true)], ⟨0, 0, [(17,1),(26,-1),(103,-1)]⟩),
  ([(102,true),(2,true),(26,true),(17,true),(8,true)], ⟨0, 0, [(26,-1),(102,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  ([(78,true),(42,true),(2,true),(20,true),(17,true),(28,false)], ⟨28, 1, [(2,-1),(17,1),(20,1),(42,-1),(78,1)]⟩),
  ([(105,true),(78,false),(2,true),(20,true)], ⟨78, 1, [(2,1),(20,-1),(105,-1)]⟩),
  ([(176,true),(128,true),(8,false),(17,true)], ⟨8, 1, [(17,-1),(128,-1),(176,1)]⟩),
  ([(40,true),(39,true)], ⟨0, 0, [(39,1),(40,1)]⟩),
  ([(20,true),(6,true)], ⟨0, 0, [(6,-1),(20,1)]⟩),
  ([(3,true),(39,true),(25,true)], ⟨0, 0, [(3,-1),(25,1),(39,1)]⟩),
  ([(77,true),(39,true)], ⟨0, 0, [(39,1),(77,-1)]⟩),
  ([(49,true),(39,true)], ⟨0, 0, [(39,1),(49,-1)]⟩),
  ([(37,true),(26,true),(20,true)], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  ([(48,true),(29,true),(20,true),(9,true)], ⟨0, 0, [(9,-1),(20,1),(29,-1),(48,1)]⟩),
  ([(52,true),(35,true),(20,true)], ⟨0, 0, [(35,-1),(52,1)]⟩),
  ([(60,true),(3,true),(25,true)], ⟨0, 0, [(3,-1),(25,1),(60,1)]⟩),
  ([(58,true),(3,true),(38,true),(9,true)], ⟨0, 0, [(38,1),(58,-1)]⟩),
  ([(78,true),(3,true),(14,true),(92,false)], ⟨92, 1, [(3,1),(14,-1),(78,-1)]⟩),
  ([(49,true),(34,true),(9,true)], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩),
  ([(52,true),(3,true),(38,true),(9,true)], ⟨0, 0, [(9,-1),(38,1),(52,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  ([(44,false),(78,true),(3,true),(25,true)], ⟨44, 1, [(3,1),(25,-1),(78,-1)]⟩),
  ([(70,false),(3,true),(25,true)], ⟨70, 1, [(3,1),(25,-1)]⟩),
  ([(49,true),(29,true),(14,true),(9,true)], ⟨0, 0, [(9,1),(14,-1),(29,1),(49,-1)]⟩),
  ([(70,true),(56,true)], ⟨0, 0, [(56,1),(70,-1)]⟩),
  ([(34,true),(10,true)], ⟨0, 0, [(10,-1),(34,1)]⟩),
  ([(5,true),(10,true)], ⟨0, 0, [(5,-1),(10,1)]⟩),
  ([(127,true),(160,true),(158,true),(25,true),(17,false)], ⟨17, 2, [(25,2),(127,2),(158,-1),(160,1)]⟩),
  ([(142,true),(75,false),(20,true)], ⟨75, 1, [(20,-1),(142,1)]⟩),
  ([(49,true),(41,true),(16,false)], ⟨16, 1, [(41,1),(49,1)]⟩),
  ([(44,true),(20,true),(42,false)], ⟨42, 1, [(20,1),(44,-1)]⟩),
  ([(81,true),(49,true),(20,true),(142,false)], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  ([(44,false),(42,true),(20,true)], ⟨44, 1, [(20,1),(42,-1)]⟩),
  ([(40,true),(35,true),(20,true)], ⟨0, 0, [(35,-1),(40,1)]⟩),
  ([(80,true),(118,true),(49,true),(2,true),(37,true),(20,true),(8,true)], ⟨0, 0, [(8,1),(20,-1),(118,-1)]⟩),
  ([(80,true),(120,true),(49,true),(2,true),(37,true),(20,true),(8,true)], ⟨0, 0, [(37,1),(80,-1),(120,1)]⟩),
  ([(118,true),(161,true),(44,true),(20,true),(182,true)], ⟨0, 0, [(20,-5),(44,3),(118,-5),(161,-2),(182,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  ([(119,true),(161,true),(44,true),(2,true),(37,true),(24,true),(20,true),(182,true)], ⟨0, 0, [(2,-3),(20,-3),(24,3),(37,3),(44,6),(119,-3),(161,-4),(182,1)]⟩),
  ([(120,true),(161,true),(44,true),(2,true),(20,true),(182,true)], ⟨0, 0, [(2,3),(20,3),(120,3),(161,1),(182,-1)]⟩),
  ([(117,true),(161,true),(44,true),(20,true),(182,true)], ⟨0, 0, [(20,-15),(44,6),(117,-15),(161,1),(182,2)]⟩),
  ([(116,true),(161,true),(44,true),(20,true),(182,true)], ⟨0, 0, [(20,-1),(116,1)]⟩),
  ([(43,true),(30,true),(20,true),(9,true)], ⟨0, 0, [(9,-1),(20,1),(30,-1),(43,1)]⟩),
  ([(43,true),(29,true),(20,true),(9,true)], ⟨0, 0, [(9,-1),(20,1),(29,-1),(43,1)]⟩),
  ([(128,true),(2,true),(13,true),(30,false)], ⟨30, 1, [(2,-1),(13,-1),(128,1)]⟩),
  ([(119,true),(20,true),(8,true)], ⟨0, 0, [(8,1),(20,-1),(119,-1)]⟩),
  ([(71,true),(2,true),(26,true),(20,true),(13,true),(8,true),(175,false)], ⟨175, 1, [(2,3),(8,1),(13,3),(20,4),(26,-2),(71,-1)]⟩),
  ([(127,true),(25,true),(8,true),(17,false)], ⟨17, 1, [(8,-1),(25,1),(127,1)]⟩),
  ([(127,true),(41,true),(20,true),(8,true),(123,true)], ⟨0, 0, [(8,-1),(20,-1),(41,1),(123,-1),(127,1)]⟩),
  ([(125,true),(127,true),(159,true),(41,true),(20,true),(8,true)], ⟨0, 0, [(8,-1),(20,-1),(41,1),(125,-1),(127,1)]⟩),
  ([(124,true),(127,true),(41,true),(20,true),(8,true)], ⟨0, 0, [(8,-1),(20,-1),(41,1),(124,-1),(127,1)]⟩),
  ([(121,true),(127,true),(41,true),(20,true),(8,true)], ⟨0, 0, [(8,-3),(20,-1),(41,1),(121,1),(127,2)]⟩),
  ([(122,true),(2,true),(20,true)], ⟨0, 0, [(2,1),(20,-1),(122,-1)]⟩),
  ([(2,true),(36,true),(29,true),(20,true)], ⟨0, 0, [(2,-1),(20,1),(29,-1),(36,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  ([(36,true),(25,true),(9,true)], ⟨0, 0, [(9,-1),(25,1),(36,1)]⟩),
  ([(56,true),(49,true),(2,true),(13,true)], ⟨0, 0, [(2,-1),(13,1),(49,-1),(56,1)]⟩),
  ([(107,true),(44,true),(2,true),(20,true),(13,true)], ⟨0, 0, [(20,-1),(107,1)]⟩),
  ([(108,true),(44,true),(2,true),(20,true),(13,true)], ⟨0, 0, [(2,1),(20,-1),(108,-1)]⟩),
  ([(71,true),(111,true),(44,true),(2,true),(23,true),(20,true),(13,true)], ⟨0, 0, [(13,-1),(20,1),(111,1)]⟩),
  ([(71,true),(112,true),(44,true),(2,true),(34,true),(23,true),(13,true)], ⟨0, 0, [(2,-1),(23,2),(34,-1),(112,-1)]⟩),
  ([(71,true),(113,true),(44,true),(2,true),(34,true),(23,true),(13,true)], ⟨0, 0, [(2,-1),(23,2),(34,-1),(113,-1)]⟩),
  ([(71,true),(109,true),(44,true),(2,true),(23,true),(20,true),(13,true)], ⟨0, 0, [(20,-1),(23,1),(109,-1)]⟩),
  ([(71,true),(110,true),(44,true),(2,true),(23,true),(20,true),(13,true)], ⟨0, 0, [(20,-1),(23,1),(110,-1)]⟩),
  ([(71,true),(115,true),(44,true),(2,true),(34,true),(23,true),(13,true)], ⟨0, 0, [(2,-1),(13,1),(23,1),(34,-1),(115,-1)]⟩),
  ([(106,true),(44,true),(2,true),(34,true),(23,true),(13,true)], ⟨0, 0, [(2,-2),(13,-1),(23,3),(34,-1),(106,1)]⟩),
  ([(127,true),(67,true),(45,true),(2,true),(25,true),(20,true),(13,true),(158,false)], ⟨158, 1, [(2,1),(13,1),(20,1),(25,1),(45,1),(67,1),(127,1)]⟩),
  ([(127,true),(67,true),(45,true),(2,true),(25,true),(20,true),(13,true),(160,false)], ⟨160, 1, [(2,1),(13,1),(20,1),(25,-1),(45,-1),(67,1),(127,1)]⟩),
  ([(101,true),(67,false),(45,true),(2,true),(20,true)], ⟨67, 1, [(2,1),(20,-1),(45,1),(101,-1)]⟩),
  ([(120,true),(67,false),(2,true),(25,true)], ⟨67, 1, [(2,1),(25,-1),(120,1)]⟩),
  ([(127,true),(118,true),(45,true),(2,true),(25,true),(20,true),(13,true)], ⟨0, 0, [(2,1),(20,-1),(118,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  ([(127,true),(119,true),(45,true),(2,true),(25,true),(20,true),(13,true)], ⟨0, 0, [(13,-1),(20,-1),(25,1),(119,-1),(127,1)]⟩),
  ([(71,true),(116,true),(127,true),(157,true),(155,true),(25,true)], ⟨0, 0, [(116,2),(127,3),(155,-2),(157,1)]⟩),
  ([(55,true),(3,true),(20,true),(9,true),(37,false)], ⟨37, 1, [(3,-1),(9,1),(20,1),(55,-1)]⟩),
  ([(4,true),(45,true),(25,true)], ⟨0, 0, [(4,-1),(25,1),(45,1)]⟩),
  ([(127,true),(78,true),(81,true),(97,true),(22,true),(20,true)], ⟨0, 0, [(20,-1),(22,2),(78,1),(81,1),(97,-2)]⟩),
  ([(127,true),(78,true),(81,true),(95,true),(22,true),(20,true)], ⟨0, 0, [(20,-4),(22,1),(95,1),(127,2)]⟩),
  ([(127,true),(101,true),(22,true),(20,true)], ⟨0, 0, [(20,-2),(22,1),(101,-1),(127,1)]⟩),
  ([(163,true),(48,true),(20,true)], ⟨0, 0, [(20,1),(48,1),(163,-1)]⟩),
  ([(163,true),(162,true),(161,true),(14,true),(25,false)], ⟨25, 3, [(14,3),(161,-1),(162,-1),(163,3)]⟩),
  ([(41,true),(35,true)], ⟨0, 0, [(35,-1),(41,1)]⟩),
  ([(41,true),(38,true),(20,true)], ⟨0, 0, [(20,-1),(38,1),(41,1)]⟩),
  ([(40,true),(9,true)], ⟨0, 0, [(9,-1),(40,1)]⟩),
  ([(142,true),(190,true)], ⟨0, 0, [(142,1),(190,-1)]⟩),
  ([(41,true),(2,true),(36,true),(8,true)], ⟨0, 0, [(2,-1),(36,1),(41,1)]⟩),
  ([(41,true),(30,true),(20,true),(8,true)], ⟨0, 0, [(20,-1),(30,1),(41,1)]⟩),
  ([(41,true),(27,true),(8,true)], ⟨0, 0, [(27,1),(41,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  ([(24,true),(10,true)], ⟨0, 0, [(10,-1),(24,1)]⟩),
  ([(80,true),(163,true),(25,true),(20,true),(9,true),(28,false)], ⟨28, 1, [(9,1),(20,1),(25,-1),(80,1),(163,-1)]⟩),
  ([(80,true),(20,true),(9,true),(166,false)], ⟨166, 1, [(9,1),(20,1),(80,1)]⟩),
  ([(4,true),(48,true),(29,true),(20,true)], ⟨0, 0, [(4,-1),(20,1),(29,-1),(48,1)]⟩),
  ([(35,true),(11,true)], ⟨0, 0, [(11,-1),(35,1)]⟩),
  ([(74,true),(35,true),(13,true)], ⟨0, 0, [(35,-1),(74,1)]⟩),
  ([(71,true),(79,true),(78,true),(2,true),(35,true),(13,true),(8,true)], ⟨0, 0, [(35,-1),(79,1)]⟩),
  ([(71,true),(78,true),(117,true),(2,true),(35,true),(13,true)], ⟨0, 0, [(2,1),(35,-1),(117,-1)]⟩),
  ([(78,true),(117,true),(35,true),(13,true),(8,true)], ⟨0, 0, [(13,1),(35,-1),(117,-1)]⟩),
  ([(116,true),(78,true),(35,true),(13,true),(8,true)], ⟨0, 0, [(35,-1),(116,1)]⟩),
  ([(78,true),(2,true),(13,true),(8,true),(17,false)], ⟨17, 1, [(2,1),(8,-1),(13,1),(78,-1)]⟩),
  ([(45,true),(36,true)], ⟨0, 0, [(36,1),(45,-1)]⟩),
  ([(50,true),(43,true)], ⟨0, 0, [(43,1),(50,1)]⟩),
  ([(50,true),(42,true)], ⟨0, 0, [(42,-1),(50,1)]⟩),
  ([(46,true),(43,true)], ⟨0, 0, [(43,1),(46,1)]⟩),
  ([(46,true),(42,true)], ⟨0, 0, [(42,-1),(46,1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  ([(74,true),(81,true),(34,true),(13,true)], ⟨0, 0, [(34,-1),(74,1),(81,1)]⟩),
  ([(13,true),(11,true)], ⟨0, 0, [(11,-1),(13,1)]⟩),
  ([(71,true),(100,true),(2,true),(34,true),(30,true),(13,true),(8,true)], ⟨0, 0, [(2,-1),(30,1),(34,1),(100,1)]⟩),
  ([(71,true),(96,true),(42,true),(2,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(42,-1),(96,-1)]⟩),
  ([(97,true),(42,true),(2,true),(30,true),(8,true)], ⟨0, 0, [(2,-1),(30,1),(42,1),(97,1)]⟩),
  ([(71,true),(95,true),(42,true),(2,true),(13,true),(8,true)], ⟨0, 0, [(42,-1),(95,1)]⟩),
  ([(98,true),(42,true),(2,true),(30,true),(8,true)], ⟨0, 0, [(2,-1),(30,1),(42,1),(98,2)]⟩),
  ([(127,true),(160,true),(41,true),(8,true),(202,false)], ⟨202, 1, [(8,2),(41,2),(127,2),(160,1)]⟩),
  ([(75,true),(47,true),(2,true)], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  ([(73,true),(35,true),(13,true)], ⟨0, 0, [(35,-1),(73,1)]⟩),
  ([(77,true),(35,true),(13,true)], ⟨0, 0, [(13,1),(35,-1),(77,-1)]⟩),
  ([(50,true),(26,true),(13,true)], ⟨0, 0, [(26,-1),(50,1)]⟩),
  ([(71,true),(81,true),(50,true),(44,true)], ⟨0, 0, [(44,1),(50,1),(71,-1),(81,1)]⟩),
  ([(75,true),(66,true),(13,true)], ⟨0, 0, [(13,-1),(66,1),(75,1)]⟩),
  ([(56,true),(66,true)], ⟨0, 0, [(56,1),(66,1)]⟩),
  ([(80,true),(66,false),(17,true)], ⟨66, 1, [(17,1),(80,-1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  ([(102,true),(2,true),(18,true)], ⟨0, 0, [(2,1),(18,-2),(102,1)]⟩),
  ([(103,true),(44,true),(2,true),(34,true),(18,true),(13,true)], ⟨0, 0, [(2,1),(18,-1),(103,-1)]⟩),
  ([(71,true),(105,true),(44,true),(2,true),(34,true),(23,true),(18,true),(13,true)], ⟨0, 0, [(2,1),(18,-1),(71,-1),(105,-1)]⟩),
  ([(104,true),(44,true),(2,true),(34,true),(18,true),(13,true)], ⟨0, 0, [(2,1),(18,-1),(104,-1)]⟩),
  ([(73,true),(2,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(17,-1),(73,1)]⟩),
  ([(105,true),(47,true),(39,true),(30,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(8,-1),(13,1),(17,-1),(47,1),(105,1)]⟩),
  ([(103,true),(47,true),(2,true),(39,true),(30,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(2,1),(47,-1),(103,-1)]⟩),
  ([(104,true),(47,true),(2,true),(39,true),(13,true)], ⟨0, 0, [(2,-1),(39,1),(47,1),(104,1)]⟩),
  ([(102,true),(47,true),(2,true),(39,true),(30,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(30,1),(39,-1),(47,-1),(102,1)]⟩),
  ([(71,true),(81,true),(2,true),(35,true),(30,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(17,-1),(30,1),(35,1),(71,-1),(81,1)]⟩),
  ([(81,true),(140,true),(2,true),(35,true),(17,true),(8,true)], ⟨0, 0, [(2,-1),(8,-1),(17,-1),(35,1),(81,1),(140,1)]⟩),
  ([(2,true),(30,true),(13,true),(128,false)], ⟨128, 1, [(2,1),(13,1),(30,1)]⟩),
  ([(2,true),(30,true),(17,true),(13,true),(8,true),(176,false)], ⟨176, 1, [(2,1),(8,1),(13,1),(17,1),(30,1)]⟩),
  ([(81,true),(50,true),(2,true),(30,true),(13,true),(180,true)], ⟨0, 0, [(2,-2),(50,2),(81,2),(180,1)]⟩),
  ([(79,true),(176,true),(42,true),(8,true),(180,true)], ⟨0, 0, [(8,-5),(42,-2),(79,2),(176,2),(180,-1)]⟩),
  ([(176,true),(81,true),(42,true),(8,true),(180,true)], ⟨0, 0, [(42,1),(81,1),(176,-1),(180,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  ([(98,true),(48,true),(22,true)], ⟨0, 0, [(22,1),(48,1),(98,-1)]⟩),
  ([(44,true),(31,true)], ⟨0, 0, [(31,1),(44,-1)]⟩),
  ([(71,true),(127,true),(59,true),(8,true)], ⟨0, 0, [(8,-1),(59,-1),(71,1),(127,1)]⟩),
  ([(74,true),(48,true)], ⟨0, 0, [(48,1),(74,1)]⟩),
  ([(48,true),(36,true)], ⟨0, 0, [(36,1),(48,-1)]⟩),
  ([(76,true),(55,true),(33,false)], ⟨33, 1, [(55,1),(76,1)]⟩),
  ([(32,true),(25,true)], ⟨0, 0, [(25,-1),(32,1)]⟩),
  ([(5,true),(40,true)], ⟨0, 0, [(5,-1),(40,1)]⟩),
  ([(40,true),(25,true)], ⟨0, 0, [(25,-1),(40,1)]⟩),
  ([(40,true),(31,true)], ⟨0, 0, [(31,1),(40,1)]⟩),
  ([(126,true),(48,true),(41,true)], ⟨0, 0, [(41,1),(48,1),(126,-1)]⟩),
  ([(40,true),(10,true)], ⟨0, 0, [(10,-1),(40,1)]⟩),
  ([(33,true),(10,true)], ⟨0, 0, [(10,-1),(33,1)]⟩),
  ([(74,true),(42,true)], ⟨0, 0, [(42,-1),(74,1)]⟩),
  ([(66,true),(48,true),(17,true)], ⟨0, 0, [(17,-1),(48,1),(66,1)]⟩),
  ([(33,true),(26,true)], ⟨0, 0, [(26,-1),(33,1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  ([(99,true),(49,true),(2,true)], ⟨0, 0, [(49,1),(99,-1)]⟩),
  ([(4,true),(33,true)], ⟨0, 0, [(4,-1),(33,1)]⟩),
  ([(61,true),(45,true),(2,true),(34,true)], ⟨0, 0, [(2,-1),(34,1),(45,1),(61,1)]⟩),
  ([(77,true),(45,true)], ⟨0, 0, [(45,1),(77,-1)]⟩),
  ([(71,true),(53,true),(37,true)], ⟨0, 0, [(37,1),(53,1),(71,1)]⟩),
  ([(80,true),(102,true)], ⟨0, 0, [(80,1),(102,1)]⟩),
  ([(80,true),(103,true)], ⟨0, 0, [(80,1),(103,-1)]⟩),
  ([(44,true),(8,true),(24,false)], ⟨24, 1, [(8,1),(44,-1)]⟩),
  ([(70,true),(54,true),(12,false)], ⟨12, 1, [(54,1),(70,1)]⟩),
  ([(47,true),(36,true)], ⟨0, 0, [(36,1),(47,1)]⟩),
  ([(75,true),(3,true),(26,true)], ⟨0, 0, [(3,1),(26,-1),(75,-1)]⟩),
  ([(15,true),(6,true)], ⟨0, 0, [(6,-1),(15,1)]⟩),
  ([(15,true),(11,true)], ⟨0, 0, [(11,-1),(15,1)]⟩),
  ([(50,true),(15,true)], ⟨0, 0, [(15,-1),(50,1)]⟩),
  ([(46,true),(15,true)], ⟨0, 0, [(15,-1),(46,1)]⟩),
  ([(47,true),(15,true)], ⟨0, 0, [(15,-1),(47,1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  ([(49,true),(26,true),(9,true)], ⟨0, 0, [(9,1),(26,-1),(49,-1)]⟩),
  ([(103,true),(25,true),(15,true)], ⟨0, 0, [(15,-1),(25,1),(103,-1)]⟩),
  ([(105,true),(25,true),(15,true)], ⟨0, 0, [(15,-1),(25,1),(105,-1)]⟩),
  ([(49,true),(29,true),(15,true),(9,true)], ⟨0, 0, [(9,1),(15,-1),(29,1),(49,-1)]⟩),
  ([(74,true),(49,true),(2,true),(15,true),(10,true)], ⟨0, 0, [(15,-1),(74,1)]⟩),
  ([(78,true),(2,true),(10,true)], ⟨0, 0, [(2,1),(10,-1),(78,-1)]⟩),
  ([(164,true),(3,true),(161,false)], ⟨161, 1, [(3,-3),(164,1)]⟩),
  ([(49,true),(2,true),(30,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(30,1),(49,-1)]⟩),
  ([(46,true),(39,true)], ⟨0, 0, [(39,1),(46,1)]⟩),
  ([(142,true),(49,true),(3,true),(18,true),(9,true)], ⟨0, 0, [(3,-1),(9,1),(18,-1),(49,-1),(142,1)]⟩),
  ([(70,false),(49,true),(3,true),(9,true)], ⟨70, 1, [(3,1),(9,-1),(49,1)]⟩),
  ([(75,true),(36,true)], ⟨0, 0, [(36,1),(75,-1)]⟩),
  ([(4,true),(32,true)], ⟨0, 0, [(4,-1),(32,1)]⟩),
  ([(163,true),(161,true),(49,true),(3,true),(44,true),(14,false)], ⟨14, 1, [(3,1),(44,-1),(49,-1),(161,1),(163,-1)]⟩),
  ([(79,true),(3,true),(18,true),(14,true)], ⟨0, 0, [(18,-1),(79,1)]⟩),
  ([(48,true),(39,true),(18,true),(14,true)], ⟨0, 0, [(14,1),(18,-1),(39,1),(48,-1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  ([(80,true),(38,true),(18,true),(14,true)], ⟨0, 0, [(14,1),(18,-1),(38,1),(80,-1)]⟩),
  ([(166,true),(3,true),(14,true),(37,false)], ⟨37, 1, [(3,-1),(14,-1),(166,1)]⟩),
  ([(3,true),(35,true),(18,true),(14,true),(166,false)], ⟨166, 1, [(3,1),(14,1),(18,1),(35,-1)]⟩),
  ([(61,true),(142,true),(3,true),(38,true),(18,true),(9,true),(181,false)], ⟨181, 1, [(3,2),(9,1),(18,3),(38,1),(61,-1),(142,2)]⟩),
  ([(61,true),(142,true),(3,true),(38,true),(9,true),(186,false)], ⟨186, 1, [(3,-1),(9,1),(38,1),(61,-1),(142,2)]⟩),
  ([(142,true),(3,true),(18,true),(26,false)], ⟨26, 1, [(3,1),(18,1),(142,-1)]⟩),
  ([(61,true),(142,true),(3,true),(38,true),(9,true),(185,false)], ⟨185, 1, [(3,1),(9,2),(38,2),(61,1),(142,1)]⟩),
  ([(61,true),(142,true),(3,true),(38,true),(14,true),(9,true),(182,false)], ⟨182, 1, [(3,1),(9,2),(14,3),(38,2),(61,1),(142,1)]⟩),
  ([(142,true),(3,true),(29,false)], ⟨29, 1, [(3,-1),(142,1)]⟩),
  ([(48,true),(3,true),(18,true),(9,true),(142,false)], ⟨142, 1, [(3,1),(9,-1),(18,1),(48,1)]⟩),
  ([(59,true),(2,false),(44,true),(8,true)], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  ([(80,true),(36,true)], ⟨0, 0, [(36,1),(80,-1)]⟩),
  ([(41,true),(10,true)], ⟨0, 0, [(10,-1),(41,1)]⟩),
  ([(40,true),(34,true)], ⟨0, 0, [(34,-1),(40,1)]⟩),
  ([(75,true),(55,true),(14,true)], ⟨0, 0, [(14,-1),(55,1),(75,1)]⟩),
  ([(25,true),(14,true),(28,false)], ⟨28, 1, [(14,1),(25,-1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  ([(48,true),(42,true),(14,true)], ⟨0, 0, [(14,-1),(42,1),(48,1)]⟩),
  ([(37,true),(18,true),(35,false)], ⟨35, 1, [(18,1),(37,-1)]⟩),
  ([(35,true),(15,true)], ⟨0, 0, [(15,-1),(35,1)]⟩),
  ([(42,true),(15,true)], ⟨0, 0, [(15,-1),(42,1)]⟩),
  ([(50,true),(35,true)], ⟨0, 0, [(35,-1),(50,1)]⟩),
  ([(50,true),(36,true)], ⟨0, 0, [(36,1),(50,1)]⟩),
  ([(10,true),(6,true)], ⟨0, 0, [(6,-1),(10,1)]⟩),
  ([(48,true),(26,true),(10,true)], ⟨0, 0, [(10,-1),(26,1),(48,1)]⟩),
  ([(80,true),(142,true),(21,false)], ⟨21, 1, [(80,-1),(142,1)]⟩),
  ([(75,true),(142,true),(42,true),(38,true)], ⟨0, 0, [(38,1),(42,1),(75,1),(142,-1)]⟩),
  ([(48,true),(35,true),(14,true)], ⟨0, 0, [(14,-1),(35,1),(48,1)]⟩),
  ([(81,true),(9,true),(123,true)], ⟨0, 0, [(81,1),(123,-1)]⟩),
  ([(80,true),(166,true),(9,true),(20,false)], ⟨20, 1, [(9,-1),(80,-1),(166,1)]⟩),
  ([(79,true),(35,true),(14,true)], ⟨0, 0, [(35,-1),(79,1)]⟩),
  ([(80,true),(35,true),(14,true)], ⟨0, 0, [(14,1),(35,-1),(80,-1)]⟩),
  ([(41,true),(15,true)], ⟨0, 0, [(15,-1),(41,1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  ([(73,true),(3,true),(45,true),(9,true)], ⟨0, 0, [(9,-1),(45,1),(73,1)]⟩),
  ([(34,true),(15,true)], ⟨0, 0, [(15,-1),(34,1)]⟩),
  ([(11,true),(6,true)], ⟨0, 0, [(6,-1),(11,1)]⟩),
  ([(110,true),(167,true),(9,true),(164,false)], ⟨164, 1, [(9,-3),(110,3),(167,1)]⟩),
  ([(110,true),(9,true),(181,true),(184,false)], ⟨184, 1, [(9,-3),(110,3),(181,1)]⟩),
  ([(3,true),(35,true),(18,true),(163,false)], ⟨163, 1, [(3,1),(18,1),(35,-1)]⟩),
  ([(71,true),(142,true),(49,true),(14,true)], ⟨0, 0, [(14,-1),(49,-1),(71,-1),(142,1)]⟩),
  ([(71,true),(3,true),(9,false)], ⟨9, 1, [(3,1),(71,-1)]⟩),
  ([(14,true),(6,true)], ⟨0, 0, [(6,-1),(14,1)]⟩),
  ([(94,true),(49,true),(2,true)], ⟨0, 0, [(2,-1),(49,1),(94,1)]⟩),
  ([(71,true),(49,true),(14,true),(190,true)], ⟨0, 0, [(14,1),(49,1),(71,1),(190,-1)]⟩),
  ([(33,true),(15,true)], ⟨0, 0, [(15,-1),(33,1)]⟩),
  ([(26,true),(15,true),(28,false)], ⟨28, 1, [(15,1),(26,-1)]⟩),
  ([(4,true),(48,true),(29,true),(18,true)], ⟨0, 0, [(4,-1),(18,1),(29,-1),(48,1)]⟩),
  ([(71,true),(48,true),(45,true),(2,true),(38,true),(29,true),(18,true),(14,true)], ⟨0, 0, [(2,1),(18,-1),(29,1),(48,-1),(71,-1)]⟩),
  ([(73,true),(45,true),(2,true),(38,true),(29,true)], ⟨0, 0, [(2,-1),(45,1),(73,1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  ([(71,true),(48,true),(45,true),(2,true),(38,true),(26,true),(18,true),(14,true)], ⟨0, 0, [(2,1),(26,-1),(48,-1),(71,-1)]⟩),
  ([(4,true),(48,true),(26,true)], ⟨0, 0, [(4,-1),(26,1),(48,1)]⟩),
  ([(60,false),(3,true),(26,true),(18,true),(14,true)], ⟨60, 1, [(3,1),(14,-1),(18,1),(26,-1)]⟩),
  ([(36,true),(29,true),(18,true),(190,true)], ⟨0, 0, [(18,1),(29,-1),(36,2),(190,-1)]⟩),
  ([(2,true),(36,true),(23,true),(18,true)], ⟨0, 0, [(2,-1),(23,1),(36,1)]⟩),
  ([(78,true),(118,true),(48,true),(2,true),(34,true),(24,true),(17,true)], ⟨0, 0, [(17,-1),(34,1),(48,1),(118,-1)]⟩),
  ([(78,true),(120,true),(48,true),(2,true),(34,true),(24,true),(17,true)], ⟨0, 0, [(17,-1),(34,1),(48,1),(120,-1)]⟩),
  ([(71,true),(49,true),(2,true),(29,true),(17,true)], ⟨0, 0, [(2,1),(17,-1),(29,1),(49,-1),(71,-1)]⟩),
  ([(2,true),(38,true),(23,true)], ⟨0, 0, [(2,-1),(23,1),(38,1)]⟩),
  ([(32,true),(24,true)], ⟨0, 0, [(24,-1),(32,1)]⟩),
  ([(56,true),(48,true),(3,true),(9,true)], ⟨0, 0, [(3,-1),(9,1),(48,-1),(56,1)]⟩),
  ([(142,true),(3,true),(45,true),(38,true),(14,true),(9,true),(182,false)], ⟨182, 1, [(3,1),(9,2),(14,2),(38,2),(45,-1),(142,2)]⟩),
  ([(142,true),(3,true),(45,true),(38,true),(14,true),(9,true),(185,false)], ⟨185, 1, [(3,1),(9,2),(14,-1),(38,2),(45,-1),(142,2)]⟩),
  ([(142,true),(3,true),(45,true),(38,true),(14,true),(9,true),(184,false)], ⟨184, 1, [(3,2),(9,1),(14,1),(38,1),(45,1),(142,1)]⟩),
  ([(142,true),(48,true),(3,true),(45,true),(38,true),(14,true),(9,true),(181,false)], ⟨181, 1, [(3,-1),(9,4),(14,1),(38,1),(45,1),(48,-3),(142,4)]⟩),
  ([(48,true),(29,true),(15,true),(9,true)], ⟨0, 0, [(9,1),(15,-1),(29,1),(48,-1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  ([(73,true),(48,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(2,-1),(48,1),(73,1)]⟩),
  ([(71,true),(101,true),(48,true),(2,true),(38,true),(25,true),(15,true),(8,true)], ⟨0, 0, [(8,1),(15,-1),(101,-1)]⟩),
  ([(71,true),(98,true),(48,true),(2,true),(38,true),(15,true),(8,true)], ⟨0, 0, [(8,1),(15,-1),(98,-1)]⟩),
  ([(71,true),(100,true),(48,true),(2,true),(38,true),(25,true),(15,true),(8,true)], ⟨0, 0, [(2,1),(25,-1),(38,-1),(100,-1)]⟩),
  ([(97,true),(48,true),(2,true),(38,true),(15,true)], ⟨0, 0, [(2,1),(15,-1),(97,-1)]⟩),
  ([(73,true),(67,true),(48,true),(25,true),(8,true)], ⟨0, 0, [(25,-1),(73,1)]⟩),
  ([(73,true),(18,true)], ⟨0, 0, [(18,-1),(73,1)]⟩),
  ([(71,true),(105,true),(48,true),(2,true),(38,true),(25,true),(18,true),(8,true)], ⟨0, 0, [(2,1),(18,-1),(71,-1),(105,-1)]⟩),
  ([(71,true),(104,true),(48,true),(2,true),(38,true),(25,true),(18,true),(8,true)], ⟨0, 0, [(8,-1),(25,1),(48,1),(71,1),(104,-1)]⟩),
  ([(103,true),(2,true),(25,true),(18,true),(8,true)], ⟨0, 0, [(2,1),(8,1),(18,-1),(25,-1),(103,-1)]⟩),
  ([(77,true),(48,true)], ⟨0, 0, [(48,1),(77,-1)]⟩),
  ([(104,true),(81,true),(162,true),(185,true)], ⟨0, 0, [(81,3),(104,-3),(162,-2),(185,1)]⟩),
  ([(105,true),(81,true),(162,true),(161,true),(185,true)], ⟨0, 0, [(81,3),(105,-3),(162,-2),(185,1)]⟩),
  ([(81,true),(47,true),(2,true),(24,true),(14,true),(187,true)], ⟨0, 0, [(2,-1),(14,-1),(24,1),(47,1),(81,1)]⟩),
  ([(80,true),(47,true),(2,true),(24,true),(14,true),(187,true)], ⟨0, 0, [(2,-1),(14,-1),(24,1),(47,1),(80,1)]⟩),
  ([(79,true),(96,true),(161,true),(24,true),(14,true)], ⟨0, 0, [(14,1),(24,-3),(79,3),(96,3),(161,-1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  ([(79,true),(95,true),(161,true),(24,true),(14,true)], ⟨0, 0, [(14,-1),(24,1),(79,-1),(95,1)]⟩),
  ([(79,true),(98,true),(162,true),(161,true),(24,true),(14,true)], ⟨0, 0, [(24,-1),(79,1),(98,1)]⟩),
  ([(79,true),(97,true),(24,true),(14,true)], ⟨0, 0, [(24,-1),(79,1),(97,1)]⟩),
  ([(80,true),(118,true),(161,true),(8,true)], ⟨0, 0, [(8,1),(80,1),(118,-1),(161,-1)]⟩),
  ([(80,true),(120,true),(161,true),(2,true),(8,true)], ⟨0, 0, [(2,1),(8,-1),(80,-1),(120,1)]⟩),
  ([(80,true),(119,true),(162,true),(8,true)], ⟨0, 0, [(8,2),(80,2),(119,-2),(162,-1)]⟩),
  ([(103,true),(2,true),(35,true),(14,true)], ⟨0, 0, [(2,1),(35,-1),(103,-1)]⟩),
  ([(105,true),(35,true),(24,true)], ⟨0, 0, [(24,1),(35,-1),(105,-1)]⟩),
  ([(74,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(15,-1),(74,1)]⟩),
  ([(95,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(15,-1),(95,1)]⟩),
  ([(81,true),(98,true),(49,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(8,1),(15,-1),(98,-1)]⟩),
  ([(79,true),(49,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(15,-1),(79,1)]⟩),
  ([(80,true),(98,true),(49,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(8,1),(15,-1),(98,-1)]⟩),
  ([(81,true),(96,true),(49,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(49,1),(81,1),(96,-1)]⟩),
  ([(80,true),(96,true),(49,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(8,1),(15,-1),(96,-1)]⟩),
  ([(81,true),(97,true),(49,true),(2,true),(24,true),(15,true)], ⟨0, 0, [(2,1),(15,-1),(97,-1)]⟩)
]
noncomputable def conflictTableC49 : List (Clause × Conflict) := [
  ([(80,true),(97,true),(49,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(8,1),(15,-1),(97,-1)]⟩),
  ([(81,true),(100,true),(49,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(2,1),(8,-1),(37,-1),(49,1),(100,-1)]⟩),
  ([(80,true),(100,true),(49,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(2,1),(8,-1),(37,-1),(49,1),(100,-1)]⟩),
  ([(81,true),(101,true),(49,true),(2,true),(24,true),(15,true)], ⟨0, 0, [(2,1),(15,-1),(81,-1),(101,-1)]⟩),
  ([(80,true),(101,true),(49,true),(2,true),(37,true),(24,true),(15,true),(8,true)], ⟨0, 0, [(2,1),(15,-1),(80,-1),(101,-1)]⟩),
  ([(127,true),(49,true),(2,true),(15,true),(8,true)], ⟨0, 0, [(15,-1),(49,-1),(127,1)]⟩),
  ([(104,true),(49,true),(2,true),(24,true),(18,true),(8,true)], ⟨0, 0, [(2,1),(18,-1),(104,-1)]⟩),
  ([(103,true),(49,true),(2,true),(24,true),(18,true),(8,true)], ⟨0, 0, [(2,1),(18,-1),(103,-1)]⟩),
  ([(44,true),(27,true),(18,true),(9,true)], ⟨0, 0, [(27,1),(44,-1)]⟩),
  ([(48,true),(35,true),(9,true)], ⟨0, 0, [(9,-1),(35,1),(48,1)]⟩),
  ([(56,false),(2,true),(26,true)], ⟨56, 1, [(2,1),(26,-1)]⟩),
  ([(45,true),(38,true),(26,true),(18,true),(14,true),(9,true),(186,false)], ⟨186, 1, [(9,1),(14,1),(18,1),(26,-1),(38,1),(45,1)]⟩),
  ([(76,true),(2,true),(38,true),(26,false)], ⟨26, 1, [(2,1),(38,-1),(76,-1)]⟩),
  ([(45,true),(27,true)], ⟨0, 0, [(27,1),(45,-1)]⟩),
  ([(47,true),(26,true),(9,true)], ⟨0, 0, [(26,-1),(47,1)]⟩),
  ([(75,true),(3,true),(44,true),(18,true),(9,true),(167,false)], ⟨167, 1, [(3,2),(9,1),(18,4),(44,2),(75,1)]⟩)
]
noncomputable def conflictTableC50 : List (Clause × Conflict) := [
  ([(126,true),(75,false),(3,true),(25,true)], ⟨75, 1, [(3,1),(25,-1),(126,1)]⟩),
  ([(124,true),(44,true),(25,true),(18,true)], ⟨0, 0, [(18,-1),(25,1),(124,-1)]⟩),
  ([(122,true),(81,true),(3,true),(44,true),(25,true),(18,true),(9,true)], ⟨0, 0, [(81,1),(122,-1)]⟩),
  ([(121,true),(81,true),(3,true),(44,true),(25,true),(18,true),(9,true)], ⟨0, 0, [(9,-1),(81,1),(121,1)]⟩),
  ([(125,true),(81,true),(163,true),(3,true),(44,true),(25,true),(18,true),(9,true)], ⟨0, 0, [(3,-1),(9,1),(81,1),(125,-1)]⟩),
  ([(80,true),(120,true),(163,true),(3,true),(44,true),(25,true),(18,true),(9,true)], ⟨0, 0, [(3,-1),(80,-1),(120,1),(163,1)]⟩),
  ([(80,true),(117,true),(3,true),(44,true),(25,true),(18,true),(9,true)], ⟨0, 0, [(9,1),(18,-1),(117,-1)]⟩),
  ([(80,true),(116,true),(3,true),(44,true),(25,true),(18,true),(9,true)], ⟨0, 0, [(3,-1),(80,1),(116,1)]⟩),
  ([(80,true),(118,true),(3,true),(25,true),(18,true)], ⟨0, 0, [(18,-1),(25,1),(118,-1)]⟩),
  ([(80,true),(119,true),(3,true),(44,true),(25,true),(18,true),(9,true)], ⟨0, 0, [(9,1),(18,-1),(119,-1)]⟩),
  ([(79,true),(3,true),(44,true),(25,true),(18,true),(9,true)], ⟨0, 0, [(18,-1),(79,1)]⟩),
  ([(81,true),(102,true),(163,true),(3,true),(44,true),(25,true),(15,true),(9,true)], ⟨0, 0, [(9,1),(15,-2),(102,1)]⟩),
  ([(104,true),(81,true),(163,true),(25,true),(15,true)], ⟨0, 0, [(15,-1),(25,1),(104,-1)]⟩),
  ([(80,true),(104,true),(163,true),(3,true),(44,true),(25,true),(15,true),(9,true)], ⟨0, 0, [(15,-1),(44,-1),(104,-1),(163,1)]⟩),
  ([(79,true),(163,true),(3,true),(44,true),(25,true),(15,true),(9,true)], ⟨0, 0, [(15,-1),(79,1)]⟩),
  ([(78,true),(3,true),(44,true),(26,true)], ⟨0, 0, [(3,1),(26,-1),(44,-1),(78,-1)]⟩)
]
noncomputable def conflictTableC51 : List (Clause × Conflict) := [
  ([(73,true),(166,true),(3,true),(44,true),(26,true),(9,true)], ⟨0, 0, [(3,1),(73,1),(166,-1)]⟩),
  ([(120,true),(3,true),(26,true),(9,true),(182,true),(183,true),(185,false)], ⟨185, 1, [(3,3),(9,3),(26,-3),(120,-3),(182,1),(183,-3)]⟩),
  ([(119,true),(3,true),(26,true),(9,true),(182,true),(183,true)], ⟨0, 0, [(3,1),(9,2),(26,-1),(119,-1),(183,-1)]⟩),
  ([(116,true),(3,true),(26,true),(9,true)], ⟨0, 0, [(26,-1),(116,1)]⟩),
  ([(3,true),(9,true),(29,false),(183,true)], ⟨29, 1, [(3,-1),(9,-1),(183,1)]⟩),
  ([(92,true),(3,true),(38,true),(9,true),(183,false)], ⟨183, 1, [(3,1),(9,1),(38,1),(92,-1)]⟩),
  ([(81,true),(47,true),(3,true),(45,true),(9,true)], ⟨0, 0, [(3,-1),(45,1),(47,1),(81,1)]⟩),
  ([(78,true),(120,true),(163,true),(48,true),(3,true),(45,true),(14,true),(9,true)], ⟨0, 0, [(3,1),(48,1),(120,-1),(163,-1)]⟩),
  ([(78,true),(117,true),(163,true),(48,true),(3,true),(45,true),(14,true),(9,true)], ⟨0, 0, [(48,1),(117,-1)]⟩),
  ([(78,true),(118,true),(163,true),(48,true),(3,true),(45,true),(14,true),(9,true)], ⟨0, 0, [(3,1),(14,-1),(45,-1),(48,1),(118,-1)]⟩),
  ([(78,true),(119,true),(163,true),(48,true),(3,true),(45,true),(14,true)], ⟨0, 0, [(3,1),(48,1),(119,-1),(163,-1)]⟩),
  ([(78,true),(117,true),(142,true),(48,true),(3,true),(45,true),(9,true)], ⟨0, 0, [(48,1),(117,-1)]⟩),
  ([(78,true),(118,true),(142,true),(48,true),(3,true),(45,true),(9,true)], ⟨0, 0, [(3,1),(48,1),(118,-1),(142,-1)]⟩),
  ([(78,true),(142,true),(3,true),(45,true),(9,true),(184,false)], ⟨184, 1, [(3,2),(9,1),(45,1),(78,-1),(142,2)]⟩),
  ([(78,true),(142,true),(3,true),(45,true),(9,true),(182,false)], ⟨182, 1, [(3,1),(9,2),(45,-1),(78,-2),(142,4)]⟩),
  ([(36,true),(29,true),(15,true),(190,true)], ⟨0, 0, [(15,1),(36,1),(190,-1)]⟩)
]
noncomputable def conflictTableC52 : List (Clause × Conflict) := [
  ([(71,true),(4,true),(78,true),(45,true),(29,true),(212,false)], ⟨212, 1, [(4,7),(29,3),(45,1),(71,2),(78,-5)]⟩),
  ([(71,true),(4,true),(78,true),(45,true),(29,true),(213,false)], ⟨213, 1, [(4,5),(29,1),(45,3),(71,2),(78,-3)]⟩),
  ([(4,true),(78,true),(45,true),(29,true),(214,false)], ⟨214, 1, [(4,3),(29,1),(45,1),(78,-1)]⟩),
  ([(4,true),(78,true),(45,true),(29,true),(141,false)], ⟨141, 1, [(4,1),(29,1),(45,1),(78,-1)]⟩),
  ([(4,true),(38,true),(163,false)], ⟨163, 1, [(4,1),(38,1)]⟩),
  ([(4,true),(38,true),(15,true),(211,false)], ⟨211, 1, [(4,1),(15,1),(38,1)]⟩),
  ([(71,true),(4,true),(78,true),(45,true),(29,true),(215,false)], ⟨215, 1, [(4,3),(29,3),(45,1),(71,2),(78,-1)]⟩),
  ([(71,true),(18,true),(9,true),(186,true),(181,false)], ⟨181, 1, [(9,3),(18,3),(71,3),(186,1)]⟩),
  ([(71,true),(3,false),(9,true)], ⟨3, 1, [(9,1),(71,1)]⟩),
  ([(40,true),(26,true),(8,true)], ⟨0, 0, [(26,-1),(40,1)]⟩),
  ([(46,true),(26,true),(9,true)], ⟨0, 0, [(26,-1),(46,1)]⟩),
  ([(47,true),(44,true),(26,true)], ⟨0, 0, [(26,-1),(47,1)]⟩),
  ([(32,true),(27,true)], ⟨0, 0, [(27,1),(32,1)]⟩),
  ([(23,true),(11,true)], ⟨0, 0, [(11,-1),(23,1)]⟩),
  ([(25,true),(11,true)], ⟨0, 0, [(11,-1),(25,1)]⟩),
  ([(26,true),(11,true)], ⟨0, 0, [(11,-1),(26,1)]⟩)
]
noncomputable def conflictTableC53 : List (Clause × Conflict) := [
  ([(75,true),(50,true),(49,true),(2,true)], ⟨0, 0, [(2,-1),(50,1),(75,1)]⟩),
  ([(44,true),(32,true),(10,true)], ⟨0, 0, [(10,-1),(32,1)]⟩),
  ([(4,true),(78,false),(10,true)], ⟨78, 1, [(4,1),(10,-1)]⟩),
  ([(102,true),(97,true),(49,true)], ⟨0, 0, [(97,1),(102,1)]⟩),
  ([(60,true),(71,true),(49,true)], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  ([(49,true),(27,true),(9,true)], ⟨0, 0, [(27,1),(49,-1)]⟩),
  ([(70,true),(49,true),(2,true),(24,true),(14,true),(8,true),(182,false)], ⟨182, 1, [(2,4),(8,1),(14,4),(24,-2),(49,2),(70,-1)]⟩),
  ([(98,true),(162,true),(161,true),(50,true),(49,true),(2,true)], ⟨0, 0, [(2,-1),(50,1),(98,1)]⟩),
  ([(96,true),(161,true),(50,true),(49,true),(2,true)], ⟨0, 0, [(2,-1),(50,1),(96,1)]⟩),
  ([(95,true),(161,true),(50,true),(49,true),(2,true)], ⟨0, 0, [(2,1),(49,1),(50,-1),(95,1),(161,-1)]⟩),
  ([(100,true),(161,true),(49,true),(2,true)], ⟨0, 0, [(2,1),(49,3),(100,-3),(161,-1)]⟩),
  ([(97,true),(161,true),(50,true),(49,true),(2,true)], ⟨0, 0, [(2,-1),(50,1),(97,1)]⟩),
  ([(80,true),(56,true),(14,true)], ⟨0, 0, [(56,1),(80,-1)]⟩),
  ([(78,true),(55,true),(3,true),(30,true),(18,true),(14,true),(9,true)], ⟨0, 0, [(18,-1),(30,1),(55,1)]⟩),
  ([(57,true),(3,true),(18,true)], ⟨0, 0, [(3,-1),(18,1),(57,1)]⟩),
  ([(3,true),(30,true),(18,true),(9,true),(206,false)], ⟨206, 1, [(3,1),(9,1),(18,1),(30,1)]⟩)
]
noncomputable def conflictTableC54 : List (Clause × Conflict) := [
  ([(61,true),(78,true),(3,true),(30,true),(14,true),(9,true),(210,false)], ⟨210, 1, [(3,2),(9,4),(14,-1),(30,3),(61,2),(78,-1)]⟩),
  ([(3,true),(30,true),(9,true),(144,false)], ⟨144, 1, [(3,1),(9,1),(30,1)]⟩),
  ([(61,true),(78,true),(3,true),(30,true),(14,true),(9,true),(207,false)], ⟨207, 1, [(3,2),(9,4),(14,2),(30,3),(61,2),(78,-1)]⟩),
  ([(61,true),(78,true),(3,true),(30,true),(14,true),(9,true),(209,false)], ⟨209, 1, [(3,1),(9,2),(14,1),(30,3),(61,1),(78,1)]⟩),
  ([(61,true),(78,true),(3,true),(30,true),(14,true),(9,true),(208,false)], ⟨208, 1, [(3,1),(9,5),(14,1),(30,3),(61,1),(78,1)]⟩),
  ([(30,true),(9,true),(127,false)], ⟨127, 1, [(9,1),(30,1)]⟩),
  ([(60,true),(127,true),(14,true)], ⟨0, 0, [(14,-1),(60,-1),(127,1)]⟩),
  ([(50,true),(26,true),(14,true)], ⟨0, 0, [(26,-1),(50,1)]⟩),
  ([(54,true),(3,true),(38,true),(17,true),(9,true)], ⟨0, 0, [(17,-1),(38,1),(54,1)]⟩),
  ([(81,true),(50,true),(45,true),(2,true),(17,true)], ⟨0, 0, [(2,-1),(45,1),(50,1),(81,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48,conflictTableC49,conflictTableC50,conflictTableC51,conflictTableC52,conflictTableC53,conflictTableC54].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  ([(228,true)],[318,18]),
  ([(80,false),(50,false)],[313,364]),
  ([(63,false)],[321,367]),
  ([(62,false)],[321,368]),
  ([(44,false),(13,false),(8,false)],[319,384]),
  ([(61,false),(34,false),(17,false),(13,false),(8,false)],[321,319,385]),
  ([(2,false),(37,false),(25,false)],[321,427]),
  ([(2,false),(24,false),(37,true)],[321,449]),
  ([(2,false),(9,false)],[1199,459]),
  ([(105,false),(78,false),(2,false),(18,false),(14,false),(8,false)],[321,467]),
  ([(78,false),(103,false),(2,false),(39,false),(18,false),(14,false),(8,false)],[321,468]),
  ([(2,false),(35,false),(25,false),(18,false)],[321,473]),
  ([(94,false),(49,false),(44,false),(17,false)],[321,545]),
  ([(96,false),(49,false),(20,false),(17,false)],[321,546]),
  ([(105,false),(37,false),(18,false),(14,false)],[319,554]),
  ([(24,false),(13,false)],[319,563]),
  ([(70,false),(2,false),(17,false)],[319,570]),
  ([(2,false),(38,false),(13,false),(8,false),(158,true)],[321,573]),
  ([(2,false),(38,false),(17,false),(13,false),(8,false),(156,true)],[321,574]),
  ([(70,true),(37,false),(17,false),(13,false)],[321,612]),
  ([(142,false),(2,false)],[319,616]),
  ([(57,false),(20,false)],[321,637]),
  ([(73,false),(127,false),(17,false)],[321,665]),
  ([(127,false),(176,false),(17,false),(8,false)],[313,670]),
  ([(76,false),(61,false),(20,false),(13,false)],[321,671]),
  ([(61,false),(127,false),(13,false),(160,true)],[321,672]),
  ([(45,false),(2,false),(17,false),(13,false),(8,false),(160,true)],[321,684]),
  ([(45,false),(2,false),(17,false),(13,false),(8,false),(158,true)],[321,685])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  ([(79,false),(35,false),(17,false),(13,false)],[321,688]),
  ([(56,false),(35,false),(25,false),(18,false),(13,false),(8,false)],[321,706]),
  ([(60,false),(34,false),(13,false)],[321,713]),
  ([(81,false),(20,false),(14,false)],[321,729]),
  ([(104,false),(20,false),(17,false)],[321,737]),
  ([(141,false),(142,false),(54,true),(33,false),(17,false)],[321,739]),
  ([(2,false),(31,false),(17,false),(13,false),(8,false),(202,true)],[321,767]),
  ([(2,false),(31,false),(17,false),(13,false),(8,false),(203,true)],[321,770]),
  ([(2,false),(31,false),(17,false),(13,false),(8,false),(205,true)],[321,771]),
  ([(77,false),(2,false),(24,false),(17,false),(8,false),(185,true)],[321,778]),
  ([(2,false),(17,false),(101,true)],[321,779]),
  ([(78,false),(26,false),(20,false),(17,false),(8,false),(180,true)],[321,796]),
  ([(127,false),(111,false),(159,false),(33,false),(23,false),(20,false)],[321,801]),
  ([(127,false),(107,false),(159,false),(33,false),(23,false),(20,false)],[321,803]),
  ([(127,false),(108,false),(159,false),(33,false),(23,false),(20,false)],[321,804]),
  ([(127,false),(114,false),(159,false),(33,false),(23,false),(17,false)],[321,807]),
  ([(127,false),(109,false),(159,false),(33,false),(23,false),(20,false)],[321,809]),
  ([(3,false),(24,false)],[321,813]),
  ([(90,false)],[321,815]),
  ([(53,false),(142,false),(3,false)],[321,816]),
  ([(56,false),(141,false),(20,false)],[321,817]),
  ([(53,false),(29,false)],[321,820]),
  ([(78,false),(42,false),(2,false),(20,false),(17,false)],[319,834]),
  ([(49,false),(41,false)],[317,858]),
  ([(2,false),(26,false),(20,false),(13,false),(8,false),(175,true)],[321,874]),
  ([(111,false),(44,false),(2,false),(23,false),(20,false),(13,false)],[321,886]),
  ([(112,false),(44,false),(2,false),(34,false),(23,false),(13,false)],[321,887]),
  ([(113,false),(44,false),(2,false),(34,false),(23,false),(13,false)],[321,888])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  ([(109,false),(44,false),(2,false),(23,false),(20,false),(13,false)],[321,889]),
  ([(110,false),(44,false),(2,false),(23,false),(20,false),(13,false)],[321,890]),
  ([(115,false),(44,false),(2,false),(34,false),(23,false),(13,false)],[321,891]),
  ([(116,false),(127,false),(157,false),(155,false),(25,false)],[321,899]),
  ([(80,false),(163,false),(25,false),(20,false),(9,false)],[319,915]),
  ([(79,false),(78,false),(2,false),(35,false),(13,false),(8,false)],[321,920]),
  ([(78,false),(117,false),(2,false),(35,false),(13,false)],[321,921]),
  ([(100,false),(2,false),(34,false),(30,false),(13,false),(8,false)],[321,932]),
  ([(96,false),(42,false),(2,false),(13,false),(8,false)],[321,933]),
  ([(95,false),(42,false),(2,false),(13,false),(8,false)],[321,935]),
  ([(81,false),(50,false),(44,false)],[321,942]),
  ([(105,false),(44,false),(2,false),(34,false),(23,false),(18,false),(13,false)],[321,948]),
  ([(81,false),(2,false),(35,false),(30,false),(17,false),(13,false),(8,false)],[321,955]),
  ([(127,false),(59,false),(8,false)],[321,964]),
  ([(53,false),(37,false)],[321,982]),
  ([(70,false),(54,false)],[315,986]),
  ([(25,false),(14,false)],[319,1025]),
  ([(80,false),(142,false)],[318,1034]),
  ([(142,false),(49,false),(14,false)],[321,1048]),
  ([(3,false),(9,true)],[321,1049]),
  ([(49,false),(14,false),(190,false)],[321,1052]),
  ([(26,false),(15,false)],[319,1054]),
  ([(48,false),(45,false),(2,false),(38,false),(29,false),(18,false),(14,false)],[321,1056]),
  ([(48,false),(45,false),(2,false),(38,false),(26,false),(18,false),(14,false)],[321,1058]),
  ([(49,false),(2,false),(29,false),(17,false)],[321,1065]),
  ([(101,false),(48,false),(2,false),(38,false),(25,false),(15,false),(8,false)],[321,1075]),
  ([(98,false),(48,false),(2,false),(38,false),(15,false),(8,false)],[321,1076]),
  ([(100,false),(48,false),(2,false),(38,false),(25,false),(15,false),(8,false)],[321,1077])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  ([(105,false),(48,false),(2,false),(38,false),(25,false),(18,false),(8,false)],[321,1081]),
  ([(104,false),(48,false),(2,false),(38,false),(25,false),(18,false),(8,false)],[321,1082]),
  ([(4,false),(78,false),(45,false),(29,false),(212,true)],[321,1154]),
  ([(4,false),(78,false),(45,false),(29,false),(213,true)],[321,1155]),
  ([(4,false),(78,false),(45,false),(29,false),(215,true)],[321,1160]),
  ([(18,false),(9,false),(186,false),(181,true)],[321,1161]),
  ([(3,true),(9,false)],[321,1162]),
  ([(60,false),(49,false)],[321,1174]),
  ([(17,false),(231,true),(232,true),(44,true),(50,false)],[927,926,357,356,341,342,354,21,22,507]),
  ([(40,false),(225,true),(15,true)],[315,340,464,15]),
  ([(41,false),(232,true),(50,false)],[357,356,623,1247,22]),
  ([(45,false),(232,true),(50,false)],[357,356,507,624,22]),
  ([(231,false),(13,false),(17,false),(50,false),(242,false),(243,false)],[316,1242,314,313,1196,319,584,581,568,1211,329,327,675,811,626,590,354,344,348,17,1031,1030,365,1197,357,356,149,291,77,14,26,13,328,330,441,1195,1212,378,710,577,1215,567,658,22,602,279,271,595,20,337,369,19,958,959,692]),
  ([(232,false),(13,false),(17,false),(50,false),(242,false),(243,false)],[316,1242,313,1292,584,568,811,590,342,341,348,17,927,926,365,1197,305,89,26,13,1262,1195,21]),
  ([(13,false),(17,false),(50,false),(242,false),(243,false)],[316,314,1196,626,344,348,17,365,1197,327,1292,1293,1288,1262,1200,26,14,143]),
  ([(17,false),(50,false),(242,false),(243,false)],[316,315,1196,348,17,991,365,1197,343,1294,15,179,183,191,1288,26,1262]),
  ([(50,false),(242,false),(243,false)],[316,317,1196,348,363,1197,365,926,927,991,17,1295,16,158,232,235,243,1289,1290,1291,26,21,1262]),
  ([(81,false),(17,true),(20,false),(232,true),(236,true),(225,true),(224,true),(223,true)],[315,1242,314,313,838,725,724,542,521,349,366,1227,15,327,401,568,571,584,14,13,1216,924,860,22,660,727,1084,939,25]),
  ([(13,false),(103,true),(102,true),(17,true),(20,false),(240,true),(224,true),(223,true)],[1242,314,313,838,349,327,401,568,571,584,14,13,924,734,835,28]),
  ([(44,true),(43,true),(45,true),(41,true),(40,true),(20,false),(231,true)],[861,21]),
  ([(9,true),(56,true),(35,true),(14,false),(36,true),(103,true),(102,true),(127,true),(40,true),(20,false),(232,true),(231,true),(230,true),(240,true),(224,true),(223,true)],[314,313,1268,559,558,500,429,422,410,838,725,542,349,1271,14,438,719,13,734,599,1116,28,733,773,835,22,841,1299,423,985,20,446,447,443,444,445,552,1176,744,9]),
  ([(17,true),(20,false),(232,true),(231,true),(230,true),(240,true),(236,true),(225,true),(224,true),(223,true),(237,true)],[315,521,1289,725,723,542,1297,26,638,983,984,1021,1298,15,559,1268,1040,1182,1300,1286,916,1011,583,905,22,507,519,1299,453,552,553,906]),
  ([(226,false),(242,false),(243,false)],[320,1196,316,315,1242,314,313,1296,23,312,70,128,166,268,269,240,254,260,265,17,349,521,542,725,838,1289,1301,341,343,344,811,15,327,568,584,14,13,1200,1216,1234,441,386,567,22,512,660,733,1299,709,596,597,598,636,686,1]),
  ([(2,false),(8,false),(45,false),(13,false),(17,false),(20,false)],[719,595,602,605,1222,1223,686,603,1214,636,1]),
  ([(8,false),(45,false),(13,false),(20,false),(242,false),(243,false)],[320,317,1242,313,1196,981,584,568,1302,520,16,811,838,724,723,1296,23,312,719,595,602,638,664,1218,26,673,366,1303,13,383,99,611,25]),
  ([(45,false),(13,false),(20,false),(242,false),(243,false)],[320,317,1242,314,1196,313,319,584,568,1211,327,1302,520,16,811,344,838,725,542,349,1296,23,507,589,794,372,1304,14,48,145,150,13,22,497,1234,641,660,635,709,593,595,19]),
  ([(180,false),(178,false),(128,false),(179,false),(176,false),(175,false),(2,false),(13,false)],[3,830]),
  ([(2,false),(26,false),(8,false),(34,true),(232,false),(35,true),(75,true),(36,true),(38,true),(13,false),(17,false),(20,false),(233,false)],[1196,540,581,329,724,1234,950,481,441,1248,1116,780,1220,667,668,669,694,1306,692,1235,20,25,309])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  ([(43,false),(13,false),(20,false),(242,false),(243,false)],[320,1242,317,314,313,1196,1198,1199,1302,520,16,1305,577,697,584,581,568,399,329,327,811,344,838,725,724,723,1217,542,349,1296,23,312,404,435,512,519,625,388,857,22,389,561,150,540,14,773,1307,13,383,99,94,92,611,20,392,393,394,840,24,642,944,25,945,366,26]),
  ([(44,false),(13,false),(20,false),(242,false),(243,false)],[320,1242,317,314,1196,313,1302,520,16,1305,577,605,709,660,584,568,327,811,344,838,725,723,542,349,1296,23,312,859,1200,359,14,945,48,150,26,13,22,1216,860]),
  ([(13,false),(20,false),(242,false),(243,false)],[320,317,1196,314,319,1302,520,16,344,342,341,725,542,349,1296,23,327,1211,1305,577,605,1308,709,660,1309,1299,310,149,307,22,14,352,567,350,566,765,353,328,330,370,19]),
  ([(49,false),(45,true),(2,false),(8,false),(231,true),(229,true),(13,true),(17,false),(20,false)],[319,330,328,342,341,519,541,426,766,765,1276,353,1299,1203,19,613]),
  ([(45,true),(2,false),(8,false),(232,true),(231,true),(229,true),(13,true),(17,false),(20,false)],[342,341,725,542,1311,22,512,728,1299]),
  ([(8,false),(232,true),(231,true),(229,true),(230,true),(223,true),(13,true),(17,false),(20,false)],[313,811,838,402,437,438,13,797,441,835,1312,373,925,719,980,795,408,489,595,20,602,775]),
  ([(45,false),(9,false),(230,true),(17,false),(20,false)],[1286,823,415,373,824,925,825,819,540,20]),
  ([(39,false),(9,false),(229,true),(17,false),(20,false)],[319,1286,421,414,412,337,369,750,753,764,839,19,757]),
  ([(36,false),(45,true),(231,true),(40,true),(41,true),(20,false)],[404,747,1299]),
  ([(43,false),(232,true),(46,true),(47,true)],[512,519,22]),
  ([(37,true),(35,true),(38,true),(36,true),(39,true),(33,true),(32,true),(230,true),(17,false)],[537,20]),
  ([(20,false),(242,false),(243,false)],[320,317,315,1196,314,1302,1296,23,349,520,521,542,725,16,341,342,343,344,1310,15,60,114,206,199,211,214,1313,14,415,823,1314,1315,1316,1317,1299,423,544,728,1318,22,541]),
  ([(17,false),(44,false),(225,true),(224,true)],[315,314,343,344,347,626,15,327,1200,14]),
  ([(10,false),(15,true),(225,true)],[315,401,410,15]),
  ([(9,true),(18,false),(44,false),(240,true),(225,true),(224,true),(223,true)],[314,313,315,411,1321,494,450,1271,14,438,439,1200,985,13,15,1203,441,946,474,1027,556,28,1096]),
  ([(37,false),(25,true),(27,true),(24,true),(23,true),(22,true),(18,false),(31,true),(30,true),(229,true)],[319,325,478,19]),
  ([(44,false),(230,true),(229,true),(240,true),(225,true),(224,true),(223,true),(226,true),(237,true)],[317,315,423,465,491,963,1320,16,411,1322,327,412,414,415,421,823,1286,1114,15,1008,422,1268,1323,455,420,1047,505,20,26,1021]),
  ([(27,false),(35,true),(37,true),(36,true),(34,true),(9,false),(230,true)],[823,415,369,407,20]),
  ([(61,true),(77,true),(30,false),(59,true),(234,true),(75,true),(18,false),(14,false),(9,false),(236,true),(237,true)],[1198,1199,1191,1192,1286,786,783,784,1184,1008,1080,362,424,505,26,632,1182,25,24,1183]),
  ([(78,false),(61,false),(206,false),(30,false),(14,false),(9,false)],[1191,1286,1187,1186,1188,1189,1190,11]),
  ([(76,false),(79,true),(237,true)],[366,632,26]),
  ([(38,false),(27,true),(29,true),(26,true),(25,true),(9,false),(229,true)],[319,421,414,412,336,403,19]),
  ([(37,true),(234,true),(29,true),(26,true),(75,true),(36,true),(18,false),(14,false),(9,false),(230,true),(229,true),(236,true),(237,true)],[319,1286,1008,1328,1080,362,1268,422,823,421,415,414,412,455,419,1047,1325,1329,20,337,840,19,1326,25,1185,1327]),
  ([(14,false),(9,false),(45,true),(44,true),(231,true),(230,true),(229,true),(236,true),(227,false),(226,true),(237,true),(233,false)],[317,1196,909,421,414,412,343,559,560,1268,16,360,506,21,404,435,513,517,1317,293,1330,483,499,619,1323]),
  ([(15,false),(226,true)],[317,347,411,16]),
  ([(26,false),(39,true),(37,true),(38,true),(17,false),(8,false),(32,true),(33,true),(230,true)],[334,335,1318]),
  ([(27,false),(37,true),(38,true),(17,false),(13,false),(230,true)],[581,329,331,332,369,1318]),
  ([(39,true),(37,true),(38,true),(17,false),(8,false),(32,true),(33,true),(45,true),(40,true),(44,true),(231,true),(230,true)],[341,1333,773,21,523,524,1318])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  ([(42,false),(180,false),(176,false),(17,false),(8,false),(237,true)],[359,961,960,945,26]),
  ([(30,false),(39,false),(17,false),(2,false),(8,false),(13,false),(45,true),(40,true),(44,true),(231,true),(240,true),(237,true)],[1234,341,957,958,694,691,692,1306,831,1336,21,773,462,832,833,1116,945,28,629,26,607]),
  ([(17,false),(2,false),(8,false),(13,false),(45,true),(40,true),(44,true),(231,true),(230,true),(240,true),(237,true)],[581,329,577,1234,1212,1215,1335,1337,696,872]),
  ([(13,false),(45,true),(10,true),(40,true),(44,true),(231,true),(230,true),(240,true),(236,true),(224,true),(223,true),(226,true),(237,true)],[1242,314,313,317,327,568,571,584,618,931,14,13,481,1338,16,924,362,1080,480,482,448,25,1328]),
  ([(45,true),(231,true),(230,true),(229,true),(240,true),(236,true),(225,true),(224,true),(223,true),(227,false),(226,true),(237,true),(233,false)],[315,317,314,313,1332,1321,1289,1324,1339,15,343,422,425,429,500,558,559,1050,1331,16,1271,14,360,362,1080,438,21,13,404,435,773,441,466,946,335,470,478,556,20,840,25,1205,1206,28]),
  ([(38,false),(92,false),(9,false),(14,false),(18,false),(45,false),(237,true)],[1286,1008,1010,1143,26,1142,505,757,1013,1014,1016,1017,1071,5]),
  ([(37,true),(38,true),(3,false),(32,true),(33,true),(34,true),(18,false),(36,true),(39,true),(230,true)],[455,20,1047]),
  ([(37,false),(24,true),(23,true),(22,true),(25,true),(18,false),(27,true),(31,true),(229,true)],[483,1323]),
  ([(14,false),(18,false),(45,false),(10,true),(230,true),(229,true),(236,true),(224,true),(237,true)],[314,1080,494,362,1119,981,925,589,373,422,429,558,1268,719,14,412,414,421,1286,1008,1328,1343,1342,1010,1341,26,847,436,25]),
  ([(18,false),(45,false),(15,true),(230,true),(229,true),(236,true),(225,true),(224,true),(223,true),(237,true)],[315,1242,314,313,981,1321,362,450,494,1080,1344,15,327,568,571,584,14,13,481,441,482,448,1328,702,25]),
  ([(80,false),(127,false),(159,false),(160,false),(240,true)],[983,984,654,652,28]),
  ([(233,false),(242,false),(243,false)],[313,314,1242,315,317,1196,316,312,1302,1319,17,86,141,189,301,304,275,282,290,1332,1321,1340,1345,16,343,590,626,811,15,327,568,584,14,13,382,719,1222,1223,721,686,595,615,600,602,1,640,1346,26,653,655,656,657,28]),
  ([(242,false),(243,false)],[320,1296,23,1347]),
  ([(79,false),(2,false),(8,false),(13,false),(240,true),(226,true),(45,false)],[317,721,719,482,16,1222,595,600,653,655,656,602,28,657]),
  ([(127,false),(79,true),(25,false),(2,false),(8,false),(13,false),(237,true),(240,true)],[441,605,875,603,1221,1346,1213,1214,576,1,26,640]),
  ([(13,false),(10,true),(237,true),(230,true),(240,true),(226,true),(224,true),(223,true),(45,false)],[1242,314,313,317,925,507,373,327,329,568,571,581,584,618,931,389,14,13,719,1202,1349,1350,578,602,20,595,1207,16]),
  ([(227,false),(45,false),(233,false),(243,false)],[315,317,314,1196,1119,925,624,589,507,373,87,142,190,241,304,275,283,303,1332,1321,1351,15,343,422,425,429,558,1268,16,719,506,1344,14,297,412,414,421,1286,22,1343,1019,1342,1015,1018,1069,1070,1071,1072,1117,755,5]),
  ([(226,false),(13,true),(45,false),(233,false),(243,false)],[316,1196,315,1352,17,542,521,624,507,167,266,15,22,726]),
  ([(13,true),(45,false),(233,false),(243,false)],[316,317,315,1196,314,313,1352,17,838,724,723,542,521,520,349,981,624,507,1353,16,343,344,811,15,60,114,217,205,215,218,1314,22,1328,1271,14,727,438,719,13,595,797,602,25,1218]),
  ([(8,false),(17,false),(45,false),(233,false),(243,false)],[316,1242,313,1198,1199,1196,433,1354,562,687,697,584,571,568,399,1352,17,838,724,723,1217,981,719,633,1303,395,595,711,13,383,720,602,99,611,1218,664,1219,673,667,25,24,1328,98]),
  ([(17,false),(45,false),(233,false),(243,false)],[316,1242,314,1196,313,319,1354,584,571,568,1211,401,327,1352,17,838,349,1119,589,372,1355,14,48,146,13,497,1234,686,895,601,463,599,591,593,595,19]),
  ([(45,false),(233,false),(243,false)],[316,1242,317,313,1196,319,1348,507,589,624,1119,1352,17,520,542,838,1354,1211,568,571,584,1356,16,71,269,266,13,22,497,734,641,660,733,709,351,636,776,591,605,645,1298,28,576,146,835,924,1258,593,19,898,897,1255,30,896,893,894,856]),
  ([(25,false),(232,true),(231,true),(20,false),(13,false),(45,true)],[542,725,1317,340,350,620,22,1299,660,544]),
  ([(35,false),(43,true),(231,true),(20,false),(40,true),(45,true)],[524,544,907,21]),
  ([(23,false),(241,true),(44,false),(49,false),(2,false),(20,false),(13,false)],[885,884,567,551,1254,1253,1249,1252,1250,892,1251,29]),
  ([(224,false),(226,false),(20,false),(13,false),(233,false),(243,false)],[313,1242,1196,1198,1199,319,571,584,618,568,71,13,1216,542,725,266,1317,340,261,1357,1359,660,22,1247,1299,564,567,715,375,370,860,883,566,565,1287,1358,561,497,723,1217,697,1211,399,129,124,127,146,26,674,24,1360,381,19]),
  ([(20,false),(17,true),(13,false),(233,false),(243,false)],[1242,317,1196,313,618,584,571,568,340,1357,520,542,725,16,71,269,261,266,13,1317,730,1359,660,22,749,1173,1361,1298]),
  ([(17,true),(13,false),(233,false),(243,false)],[1242,316,313,314,317,1196,931,618,584,571,568,401,340,327,1357,1362,17,87,142,190,241,304,275,283,303,13,14,16,1324,481,482,924,480,360,362,406,506,704,1080,448,1328,25,297,287,1317,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  ([(18,false),(236,true),(77,true),(73,true),(8,false),(2,false),(237,true),(13,false)],[441,481,362,482,448,702,1328,25]),
  ([(74,false),(49,true),(232,true),(46,true)],[530,965,22]),
  ([(75,false),(49,true),(232,true),(2,false),(46,true)],[727,938,22]),
  ([(48,false),(79,true),(27,true),(29,true),(8,false),(2,false),(237,true),(229,true),(17,false),(13,false)],[319,595,328,497,1211,641,660,976,945,26,1264,956,19,772]),
  ([(47,false),(8,false),(2,false),(230,true),(229,true),(240,true),(38,true),(17,false),(13,false)],[319,1212,1215,1334,605,602,595,1216,441,1234,386,328,497,581,1211,329,346,527,987,20,337,953,19,951,952,954,28]),
  ([(227,false),(13,false),(233,false),(243,false)],[1242,313,314,1196,1357,1363,577,605,354,931,618,584,571,568,401,340,327,87,142,190,304,275,283,303,13,14,1320,1216,1234,1212,441,602,1338,386,1215,284,567,1334,1368,22,660,1367,1224]),
  ([(232,true),(13,false),(233,false),(243,false)],[1242,316,313,314,319,1196,1357,1363,577,605,1369,17,709,660,542,354,341,931,618,584,571,568,1211,401,340,327,1317,22,352,567,350,566,370,375,537,715,1215,1212,13,48,60,14,1320,328,330,1299,19,90]),
  ([(49,false),(13,false),(233,false),(243,false)],[1242,316,313,1196,1370,215,1369,17,1363,341,618,584,571,568,340,1357,519,567,537,1215,1212,13,48,93,1320,1299]),
  ([(2,true),(13,false),(233,false),(243,false)],[1242,316,313,1196,314,1198,1199,1363,1371,389,540,1369,17,723,1370,311,1328,215,724,1217,1357,577,341,931,697,618,584,581,571,568,401,399,340,329,327,13,99,48,93,94,92,14,1320,383,1335,1299,611,392,393,394,579,840,435,561,388,25,24,642]),
  ([(231,true),(44,true),(8,false),(2,false),(34,true),(232,false),(20,false),(17,false),(13,false),(45,true),(233,false)],[577,605,709,341,340,1316,1299,435,773,1307]),
  ([(26,false),(75,true),(8,false),(2,false),(34,true),(232,false),(20,false),(38,true),(17,false),(13,false),(233,false)],[605,709,334,1307]),
  ([(31,false),(8,false),(2,false),(20,false),(17,false),(13,false)],[1230,768,769,1231,1232,772,659,8]),
  ([(26,true),(31,true),(27,true),(229,true),(25,true),(29,true),(23,true),(2,false),(20,false),(13,false)],[319,497,1211,693,19,957]),
  ([(224,true),(2,false),(34,true),(225,true),(232,false),(20,false),(17,false),(13,false),(45,true),(233,false)],[314,1196,540,577,605,931,401,327,14,1320,328,602,595,1373,306,308,1334,1375,1376,1116,1374,434]),
  ([(13,false),(233,false),(243,false)],[316,1196,1357,329,340,581,1363,341,577,605,1369,17,709,1370,215,1371,389,540,1372,1234,1377,147,148,1316,20,465,696,1373,1299,836,774,695]),
  ([(17,false),(233,false),(243,false)],[315,1196,316,313,1378,1357,341,342,343,347,354,590,811,15,60,190,205,211,215,218,17,1316,542,723,1317,1359,1299,423,465,728,859,22,359,538,541,945,26,860,1216,740,910,1267,503,1229,13,1318,812]),
  ([(20,false),(2,true),(233,false),(243,false)],[317,315,313,319,1196,1379,1378,1357,520,521,542,725,838,16,71,167,269,261,266,1289,15,1317,500,559,1268,1299,491,613,814,859,963,1026,22,1270,1272,503,13,572,622,1241,757,19,146,244,247,248,1301]),
  ([(3,false),(49,false),(14,false),(18,false),(229,true)],[319,1287,1270,510,1268,572,622,1241,1271,757,1060,1191,751,1175,19]),
  ([(3,true),(5,true),(11,true),(6,true),(10,true),(224,true),(223,true),(2,true)],[313,314,1286,13,14,438]),
  ([(48,false),(3,false),(14,false),(18,false),(237,true),(230,true)],[1271,417,1008,558,429,422,966,1009,1019,569,1269,1018,1342,26,755,505,1013,1014,1016,1017,1046,5]),
  ([(2,true),(233,false),(243,false)],[316,317,315,1196,1379,1378,1357,1380,17,87,142,190,241,304,275,283,303,1332,16,1321,15,450,494,506,704,500,1382,1381,1383,22,294,284,1340]),
  ([(232,false),(237,true),(230,true),(229,true),(240,true),(226,true),(224,true),(223,true),(227,false),(225,true),(45,true),(233,false)],[1196,294,284,1340]),
  ([(18,false),(15,true),(225,true),(49,true),(233,false),(243,false)],[315,316,1196,314,319,1378,15,1268,560,558,429,425,422,1321,1384,497,1204,1357,506,520,17,87,142,241,304,275,283,303,14,1322,328,781,1385,22,509,627,966,1009,1036,602,1027,20,336,403,470,19]),
  ([(15,true),(225,true),(49,true),(233,false),(243,false)],[315,317,1196,316,1379,1378,1357,1289,15,559,560,1386,16,241,261,266,17,542,1317,22,1299,1026,859]),
  ([(15,false),(233,false),(243,false)],[316,1196,521,1332,17,241]),
  ([(225,false),(233,false),(243,false)],[1196,317,316,1379,167,190,16,17,520]),
  ([(8,false),(78,false),(44,false),(20,false),(14,false),(49,false),(2,false)],[985,441,1203,446,1176,553,447,552,444,445,744,9]),
  ([(20,false),(233,false),(243,false)],[315,317,314,1196,319,1388,1378,1389,15,1268,558,429,425,422,1387,1247,841,519,1321,1289,1384,497,1204,1379,1357,1348,520,730,734,749,16,1173,269,261,28,1299,1359,1316,835,423,491,613,814,963,1390,14,146,121,20,325,552,498,457,865,868,19,869,867,866,30])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  ([(233,false),(243,false)],[319,317,314,1196,316,315,1378,1379,1384,1204,497,1388,1389,1387,1321,15,841,422,425,429,558,1268,1391,17,87,142,241,304,275,283,14,16,1322,328,781,353,514,766,1001,19,331,332,407,619,20]),
  ([(9,true),(161,false),(37,false),(223,true),(239,true),(4,true),(224,true),(14,false),(49,false),(50,false)],[314,313,1050,500,425,410,1271,14,13,475,828,1051,978,1178,1179,1180,1181,1177,27]),
  ([(14,false),(49,false),(243,false)],[320,316,317,1196,319,1247,841,507,1392,23,348,17,1031,1030,927,926,365,1197,363,343,422,429,464,558,1268,1193,1272,16,119,223,232,21,423,491,963,1262,503,26,242,255,88,20,325,619,552,1393,412,414,421,19]),
  ([(44,false),(14,true),(243,false)],[320,316,1196,315,314,1392,23,348,17,991,365,1197,1262,26,144,192,1321,15,327,931,1200,14]),
  ([(225,true),(9,true),(224,true),(49,false),(243,false)],[320,316,315,1196,313,314,317,1271,1394,1395,1247,507,1392,23,348,17,991,927,926,363,1289,1321,15,21,568,571,618,931,567,232,78,13,14,16,441,1201]),
  ([(225,false),(44,true),(243,false)],[320,316,1196,317,1392,23,348,17,363,159,180,184,16,1288]),
  ([(49,false),(243,false)],[320,316,315,1196,1392,23,348,17,991,927,926,507,1247,1394,1395,1397,1289,15,21,327,135,1396]),
  ([(231,false),(225,true),(243,false)],[316,320,317,315,1242,1196,314,313,319,1392,23,991,1321,1398,348,17,1031,1030,365,1197,363,357,356,292,232,78,135,26,16,343,354,590,626,811,675,15,22,327,329,1211,568,581,584,389,286,271,276,14,13,540,1351,328,330,577,605,20,1334,602,337,580,19,958,959,692]),
  ([(41,false),(243,false)],[320,316,317,1196,1392,23,348,17,363,341,1290,16,235]),
  ([(44,true),(243,false)],[320,316,317,315,1242,313,1196,314,1198,1199,1400,1392,23,348,17,1031,1030,991,927,926,365,1197,363,1397,1289,1321,1399,21,373,433,1291,299,235,26,16,1195,436,343,590,626,811,398,15,327,329,399,568,581,584,697,687,562,1215,388,13,73,80,39,1318,14,578,720,383,643,666,24]),
  ([(243,false)],[320,316,1196,1392,23,348,356,357,1197,365,17,1398,1401,1262,1395,26,560,299,22]),
  ([(14,false),(232,true),(230,true),(229,true),(239,true),(224,true),(223,true),(50,false),(44,false)],[319,1031,1030,357,356,963,491,465,423,422,429,558,560,1268,1193,20,22,325,619,552,1272,503,1393,412,414,421,19]),
  ([(50,false),(226,false),(44,false),(227,false)],[1196,315,314,1197,365,991,1262,26,64,118,157,242,222,227,234,1321,1403,15,327,931,1200,14]),
  ([(15,true),(9,true),(14,true),(224,true),(225,true),(44,false)],[315,314,1321,15,931,1200,14]),
  ([(13,false),(11,true),(9,true),(224,true),(44,false)],[314,401,1200,14]),
  ([(49,true),(76,true),(2,false),(24,false),(8,false),(15,false),(232,true),(236,true)],[1203,1098,993,992,1366,22,442,1084,1074,25]),
  ([(81,false),(49,false),(2,false),(24,false),(8,false),(15,false),(239,true)],[978,1051,1203,1099,1109,1105,1107,1103,1100,27]),
  ([(79,true),(2,false),(24,false),(8,false),(15,false),(232,true),(239,true),(236,true),(237,true)],[1203,1099,1328,1407,1051,978,1408,26,1106,1110,1102,1104,1108,27]),
  ([(8,false),(15,false),(3,true),(223,true),(232,true),(239,true),(236,true),(237,true),(44,false)],[313,989,438,439,985,13,1203,1409,714,1101,1407]),
  ([(37,false),(22,true),(23,true),(24,true),(25,true),(26,true),(229,true),(44,false)],[319,963,491,325,619,19]),
  ([(76,false),(237,true)],[714,1328]),
  ([(10,false),(36,true),(26,true),(33,true),(34,true),(35,true),(230,true),(229,true),(44,false)],[465,423,490,914,492,493,1171,1411,20]),
  ([(32,false),(10,true),(11,true),(224,true)],[314,402,415,14]),
  ([(9,true),(10,true),(15,false),(224,true),(223,true),(232,true),(239,true),(236,true),(237,true),(44,false)],[314,990,1271,14,1410]),
  ([(15,false),(73,false),(224,true),(223,true),(232,true),(230,true),(229,true),(239,true),(236,true),(237,true),(44,false)],[550,531,465,423,990,993,1028,1043,1053,1273,22,966,1413,1414,20,1415,412,414,421,418,1411]),
  ([(9,false),(34,true),(35,true),(33,true),(36,true),(26,true),(49,true),(230,true),(229,true),(44,false)],[465,423,412,414,415,421,418,1411,20]),
  ([(34,true),(35,true),(33,true),(36,true),(26,true),(15,true),(73,false),(224,true),(223,true),(230,true),(229,true),(225,true),(44,false)],[314,1321,531,465,423,1417,1271,1405,425,500,558,1050,14,1382,20,985,472]),
  ([(34,false),(15,true),(49,true),(225,true)],[315,389,422,15])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  ([(35,false),(15,true),(73,false),(232,true),(225,true)],[315,550,531,527,939,22,15,1036]),
  ([(33,false),(15,true),(225,true)],[315,329,429,15]),
  ([(36,false),(73,false),(232,true)],[550,531,966,987,22]),
  ([(73,false),(224,true),(223,true),(232,true),(230,true),(229,true),(239,true),(236,true),(225,true),(237,true),(44,false)],[314,315,465,423,531,550,1416,1321,1419,1420,1421,1422,1418,511,1169,1165,985,1414,22,14,20,641,1286,1138,15,583,454]),
  ([(26,false),(73,true),(76,true),(224,true),(232,true),(236,true),(225,true),(44,false)],[314,511,1273,1169,1165,985,1321,14,1286,994,1164,988,1137,1365,22,25,1084]),
  ([(14,true),(15,true),(224,true),(225,true),(44,false)],[315,15,1405,327]),
  ([(77,false),(34,true),(49,true),(14,false),(33,true),(10,true),(26,true),(224,true),(223,true),(232,true),(230,true),(229,true),(237,true),(44,false)],[314,1050,560,558,500,425,465,423,1084,22,358,527,987,20,1417,1271,14,1382,985,441,504,1087,1088,26]),
  ([(9,true),(78,false),(49,true),(6,true),(5,true),(11,true),(10,true),(224,true),(223,true),(44,false)],[314,1271,14,1382,985,442,1203]),
  ([(47,false),(9,false),(34,true),(49,true),(33,true),(26,true),(230,true),(229,true),(44,false)],[527,987,1417]),
  ([(9,false),(34,true),(49,true),(14,false),(33,true),(26,true),(232,true),(230,true),(229,true),(44,false)],[1268,560,558,465,423,412,414,421,1411,1428,22,966,1036,20]),
  ([(49,true),(15,true),(73,true),(224,true),(223,true),(232,true),(230,true),(229,true),(236,true),(225,true),(237,true),(44,false)],[1425,1050,560,500,425,1421,1321,1412,1424,1419,1426,1365,1429,1271,1427,1382,25,1366]),
  ([(81,false),(185,false),(161,false),(162,false),(37,false),(8,false),(240,true)],[431,432,1085,1086,28]),
  ([(79,false),(100,true),(161,false),(162,false),(99,true),(94,true),(101,true),(24,false),(14,false),(239,true)],[1092,1091,1089,1090,27]),
  ([(9,true),(49,false),(14,false),(10,true),(224,true),(223,true),(239,true),(242,true),(237,true),(240,true),(44,false)],[314,1050,500,425,1271,14,1382,985,475,441,1051,978,1203,553,552,460,1180,1431,1432,26,630,631,1095,1093,1094,30]),
  ([(15,true),(224,true),(223,true),(232,true),(230,true),(229,true),(239,true),(236,true),(225,true),(242,true),(237,true),(240,true),(44,false)],[319,1412,1423,1424,963,491,1321,1425,1268,1430,1433,412,414,421,1175,852,19]),
  ([(80,false),(163,false),(25,false),(9,false),(15,false),(240,true),(44,false)],[996,995,1286,983,1135,28]),
  ([(9,false),(24,true),(49,false),(15,false),(26,true),(230,true),(229,true),(237,true),(240,true),(44,false)],[319,1053,1043,1028,963,491,465,423,412,414,415,1286,1175,997,19,882,995,996,20,583,1136,1435,26,1133,1134,28]),
  ([(24,true),(49,false),(15,false),(26,true),(73,true),(224,true),(223,true),(232,true),(230,true),(229,true),(239,true),(236,true),(237,true),(240,true),(44,false)],[319,313,535,1053,1043,1028,989,1412,963,491,1436,1271,1415,490,855,492,493,1413,331,1005,19,1153,503,13,999,998,25]),
  ([(24,false),(15,false),(224,true),(223,true),(232,true),(239,true),(236,true),(237,true),(44,false)],[421,914,1415]),
  ([(226,false),(44,false),(227,false)],[1196,320,1404,23,239,237,240,156,236,238,221,226,233,63,117,1412,1423,1424,1434,992,993,1028,1043,1053,1438,1437,22,966,1413,1417,1415]),
  ([(229,true),(237,true),(9,false),(24,true),(18,false),(14,false),(33,true),(233,false),(44,false),(227,false)],[1196,1286,1008,1114,414,412,506,1268,560,558,422,963,465,423,1381,1343,1011,455,1012,420,505,26,1021,1269,20,1019,278,22]),
  ([(37,false),(49,false),(9,false),(14,false),(44,false)],[1286,1268,552,583,453,906,553]),
  ([(237,true),(9,false),(24,true),(18,false),(14,false),(33,true),(233,false),(44,false),(227,false)],[1196,1286,1008,506,560,558,422,465,423,1440,270,273,1383,22,1441,455,1342,420,1021,505,26]),
  ([(24,true),(225,true),(224,true),(233,false),(44,false),(227,false)],[317,314,1196,1439,1320,16,506,1332,1425,1268,560,558,425,422,1421,1321,963,465,423,985,14,412,414,1286,1114,1442,274,281,295,1381,1343,22,1342,966]),
  ([(35,true),(230,true),(36,true),(32,true),(34,true),(18,false),(33,true),(44,false)],[465,423,1027,20]),
  ([(2,true),(35,false),(8,false),(3,true),(4,true),(18,false),(14,false),(233,false),(227,false)],[313,1196,1040,1039,1050,500,13,383,85,505,26]),
  ([(49,false),(35,false),(8,false),(24,false),(18,false),(14,false),(233,false),(44,false),(227,false)],[1196,748,1241,1445,466,946,1203,441,1097,1080,362,535,1112,1113,553,552,28,458,456,457,460,300,4,448,447,25]),
  ([(35,false),(8,false),(24,false),(18,false),(14,false),(233,false),(44,false),(227,false)],[1196,1241,748,506,560,1036,1097,1445,441,946,1446,1096,556,22,28,296])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  ([(225,true),(224,true),(233,false),(44,false),(227,false)],[317,314,1196,313,1439,1332,1321,1421,1320,1425,16,422,425,500,558,1050,1443,421,748,1241,14,471,1447,1027,1444,1203,74,13]),
  ([(81,false),(126,true),(163,false),(25,false),(9,false),(18,false),(44,false)],[1402,1123,1286,1037,1126,1124,1125,31]),
  ([(9,false),(225,false),(18,false),(14,true),(32,true),(36,true),(34,true),(33,true),(230,true),(44,false)],[1196,320,316,319,520,17,363,23,187,189,181,170,1444,469,335,332,704,506,963,491,465,423,412,414,421,1286,417,1115,19,1342,583,22,1132,1007,1000,1045,1121,1122,1449,26,1130,1128,1129,1131,1127,30]),
  ([(225,false),(18,false),(8,true),(14,true),(32,true),(36,true),(34,true),(33,true),(230,true),(44,false)],[320,316,1196,314,319,1444,469,335,332,520,17,363,23,494,963,491,170,104,1450,14,490,914,492,493,19]),
  ([(18,false),(8,true),(14,true),(32,true),(36,true),(34,true),(33,true),(230,true),(44,false)],[320,316,315,1196,1242,313,319,963,491,363,411,450,520,1444,23,17,332,335,469,1451,1425,15,130,37,1211,568,571,584,13,497,496,1207,19]),
  ([(225,true),(34,false),(226,false),(53,true),(58,true),(52,true),(44,false)],[316,320,315,1196,1242,313,1198,1199,422,377,1439,17,348,23,859,838,1217,521,1425,15,1419,124,34,568,571,584,1226,13,1216,883,564,561,610,24,388]),
  ([(34,false),(226,false),(29,false),(8,true),(44,false)],[316,320,1196,314,1439,17,348,23,725,542,349,1245,381,380,854,1453,101,163,14,848,843,22]),
  ([(33,false),(233,false),(15,true),(11,true),(226,false),(8,true)],[314,1196,823,974,1421,14,101]),
  ([(26,true),(27,true),(22,true),(23,true),(25,true),(24,true),(229,true),(18,true),(44,false)],[319,317,316,320,1196,314,985,963,491,465,423,1411,19,339,592,16,1439,17,348,349,521,542,725,544,747,859,23,1454,1455,20,250,121,161,1321,1425,14,1026,852,22]),
  ([(24,true),(25,true),(10,true),(229,true),(26,true),(27,true),(11,true),(224,true),(18,true),(44,false)],[314,985,14,412,414,1456]),
  ([(224,true),(233,false),(225,true),(230,false),(18,true),(44,false)],[316,317,1196,314,1448,1320,17,16,349,521,542,723,725,838,613,814,859,250,251,252,253,65,244,1321,1425,1297,500,1268,1026,26,22,983,984,1457,421,1241,14,1382,734,1390,28,835]),
  ([(233,false),(225,true),(34,true),(230,false),(18,true),(44,false)],[1196,316,317,315,1458,131,121,147,17,1332,16,542,725,343,728,15,22,567]),
  ([(225,true),(34,true),(44,false),(230,false),(18,true)],[317,1196,316,320,1459,23,348,1197,365,1262,17,26,1439,132,16,1320]),
  ([(50,false),(225,false),(230,false),(44,false)],[316,1196,348,1197,365,1262,17,26,175]),
  ([(225,false),(230,false),(18,true),(44,false)],[320,1196,316,317,1198,1199,1461,23,174,161,201,202,204,55,107,17,16,349,542,1217,723,725,838,859,344,811,728,359,22,945,1287,538,26,1244,860,1216,740,1382,585,1267,1271,569,826,827,1243,818,419,900,24]),
  ([(233,false),(13,false),(224,false),(34,false),(230,false),(18,true)],[1242,1196,313,317,618,584,571,568,41,121,13,16,1212,537,1215]),
  ([(225,true),(230,false),(44,false),(18,true)],[1196,316,320,315,1460,422,1043,1425,15,1463,23,348,1197,365,1262,17,26,132]),
  ([(230,false),(18,true),(44,false)],[1462,1464]),
  ([(50,false),(18,true),(225,true),(230,true),(44,false)],[316,317,315,1196,1242,313,465,423,348,1197,365,991,1030,1031,1262,17,1421,26,1439,16,343,590,811,1320,15,38,568,581,584,13,1318,1212,1215]),
  ([(227,false),(13,false),(33,true),(224,false),(233,false),(18,true),(230,true),(44,false)],[1242,1196,317,313,618,584,581,571,568,465,423,1439,138,139,37,16,1412,13,376,1216,1212,564,1215,611,537,20,919,939,673,940,25]),
  ([(102,false),(229,true),(239,true),(100,true),(75,false),(49,false),(37,false),(17,false),(20,false),(13,false),(44,false)],[1208,1209,1215,408,814,1211,400,1173,1411,536,543,547,548,27]),
  ([(17,false),(237,true),(20,false),(13,false),(15,true),(224,false),(233,false),(225,true),(230,true),(44,false)],[1242,313,1196,859,359,814,747,544,723,1200,618,584,581,571,568,1211,1421,465,423,1228,1318,945,408,540,1215,26,1419,1212,609,1209,1208,860,13,539,857,745,742,46,47,40,743,1468,28,608,1411,536,543,722,547,548,27]),
  ([(226,false),(20,false),(13,false),(224,false),(233,false),(18,true),(44,false)],[1242,1196,313,544,660,814,613,725,542,618,584,571,568,1211,701,127,34,120,122,123,13,1358,22,497,1360,1456]),
  ([(13,false),(15,true),(224,false),(18,true),(225,true),(230,true),(44,false)],[320,1242,316,317,1196,313,1421,1466,23,465,423,568,571,581,584,618,1467,17,544,747,1470,16,1318,1469,1215,45,1212,13]),
  ([(15,true),(224,false),(18,true),(225,true),(230,true),(44,false)],[320,315,317,1196,316,313,1466,23,465,423,1421,1471,15,343,422,500,558,560,1268,1050,16,1439,128,34,120,123,17,542,544,747,814,859,20,1026,22,1272,1441,552,503,1271,13,497,498,457,1411,869,867,865,868,866,30]),
  ([(15,false),(44,false)],[316,521,1332,17,1439]),
  ([(49,false),(76,true),(73,true),(8,false),(2,false),(226,false),(20,false),(14,false),(233,false),(44,false)],[1196,985,732,1024,734,730,724,535,749,1390,1173,835,25,28,267]),
  ([(3,true),(223,true),(18,true),(225,true),(44,false)],[317,320,316,314,1196,1473,1465,1472,1425,1466,23,1448,17,859,1026,423,465,544,422,558,1421,747,20,1227,723,542,1050,560,500,425,1320,16,1321,1286,1382,14,734,985,732,472,967,1474,22,1427,263,264,835,26,983,984,28])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  ([(3,false),(48,true),(37,false),(26,true),(27,true),(47,true),(226,false),(14,false),(233,false),(224,true),(18,true),(10,true),(44,false)],[1196,1268,560,425,1241,1271,1457,1441,246,22]),
  ([(18,true),(225,true),(44,false)],[320,316,317,314,1196,1198,1199,1473,1421,1321,465,423,1465,1466,1472,23,1448,1320,1425,17,16,422,424,425,558,560,542,1217,723,544,613,747,814,859,1227,20,1026,390,391,1266,1476,1286,1475,14,67,68,69,633,22,1412,26,531,1287,1474,1182,383,1020,711,24]),
  ([(37,false),(14,false),(225,true),(44,false)],[1196,316,320,1477,363,23,520,17,1448,140,139,136,704,506,1210,1027,1039,1040,1036,26,22,505,556,555,557,28]),
  ([(35,false),(24,true),(2,false),(25,true),(225,true),(44,false)],[1196,316,320,319,497,1477,363,23,520,17,1448,130,963,491,332,335,469,496,19]),
  ([(2,false),(14,false),(225,true),(44,false)],[1196,316,320,319,1478,1268,558,422,1477,363,23,520,17,1448,131,130,1473,1421,963,491,497,1203,1479,1444,331,488,752,1062,19]),
  ([(48,false),(14,false),(225,true),(44,false)],[1196,316,320,1478,558,422,1477,363,23,520,17,1448,131,1473,1421,465,423,966,1036,20]),
  ([(14,false),(225,true),(44,false)],[316,1196,320,313,1477,363,23,520,17,1448,37,130,136,704,506,450,500,1480,1481,22,1272,1381,503,13]),
  ([(49,false),(225,true),(44,false)],[1242,313,316,1196,320,315,319,1477,1473,1482,15,571,568,450,363,23,520,17,1448,37,584,13,946,497,1211,140,130,963,491,567,350,370,375,487,949,947,19,28,1263]),
  ([(225,true),(44,false)],[320,316,1196,315,1473,1421,1477,363,506,520,704,23,17,1448,136,131,1482,15,581,1200,1483,1419,22,1452,966]),
  ([(8,false),(49,true),(9,true),(18,false),(44,false)],[316,1196,320,1484,363,23,520,17,186,187,1412,1080,704,181,506,22,1084,362,727,25,104,53,494,450,439,985,1427,914]),
  ([(49,true),(9,true),(18,false),(44,false)],[316,1196,320,314,363,23,1484,520,17,174,104,181,704,506,494,22,966,1485,14,410,974,1171,1452,854]),
  ([(8,false),(9,true),(18,false),(44,false)],[316,1196,320,313,1486,1271,1484,363,23,520,17,188,53,450,438,439,985,13,1203,946,1112,1113,474,28]),
  ([(9,true),(18,false),(44,false)],[316,1196,320,314,313,319,1484,363,23,520,17,187,1412,170,174,104,53,186,1080,494,450,362,963,491,1271,1486,535,1487,14,410,490,854,855,914,974,492,493,1171,1452,331,1005,25,999,13,503,822,1061,19]),
  ([(49,false),(18,false),(44,false)],[1196,320,316,319,520,17,363,23,1488,823,1484,187,421,1442,985,1114,1286,415,414,412,170,174,963,491,848,994,1003,1452,757,882,19]),
  ([(18,false),(44,false)],[320,316,1196,1484,362,363,506,520,704,1080,23,17,186,181,187,1412,1488,1286,1489,22,727,1084,1019,25,705]),
  ([(142,false),(25,true),(9,false),(44,false)],[317,316,421,985,1286,823,415,1490,1465,465,423,569,1018,592,16,1439,1454,17,544,747,20]),
  ([(20,false),(49,true),(9,false),(44,false)],[320,319,1196,317,1286,418,1491,757,421,414,412,1490,1484,963,491,348,542,725,613,814,23,19,195,160,22,16,728]),
  ([(48,false),(49,true),(9,false),(44,false)],[316,317,320,1196,1490,1492,17,1439,16,418,823,421,415,414,412,1465,1484,465,423,357,966,1115,23,1318,170,540,1411,375]),
  ([(47,false),(49,true),(9,false),(44,false)],[316,317,320,1196,1490,1492,17,1439,16,418,823,421,415,414,412,1465,1484,465,423,356,527,987,1120,23,1318,170,1411]),
  ([(49,true),(9,false),(44,false)],[316,317,1196,320,1490,1484,1492,17,1439,16,354,1493,1494,22,181,182,23,1197,365,1262,26]),
  ([(50,false),(17,false),(9,false),(44,false)],[327,1495,541,823,415,1490,1465,465,423,1030,1031,1318]),
  ([(35,false),(17,false),(9,false),(44,false)],[320,316,1196,1198,1199,1496,23,1286,1495,1004,585,420,419,626,1267,853,699,1175,994,1287,421,322,1490,1484,451,544,690,17,185,104,170,1457,397,595,24,1245]),
  ([(17,false),(9,false),(44,false)],[320,316,1196,1495,1175,994,823,421,415,414,412,327,1490,1465,1484,465,423,541,1496,23,1497,1318,747,882,17,1456,170]),
  ([(9,false),(44,false)],[317,316,320,1196,1490,1465,1484,465,423,322,415,421,823,1286,1495,848,994,1175,1498,16,1439,17,348,349,723,544,747,23,20,160,101,164,569,583,1457,860,1256,26]),
  ([(25,false),(226,false),(44,false)],[316,320,1196,314,1484,1439,17,348,23,101,349,1499,428,490,14]),
  ([(10,true),(37,false),(226,false),(44,false)],[316,320,1196,314,313,1500,1484,1439,17,348,23,163,50,164,101,166,160,814,613,838,725,723,542,349,1499,1271,1490,14,1457,438,439,633,873,13,1216,732,711,1265,599,733,22,860,26,630,631,863,864,30]),
  ([(10,true),(226,false),(44,false)],[316,320,1196,314,313,1500,1484,1439,17,348,23,50,101,160,814,613,838,349,1499,1271,1490,14,1457,1501,438,439,1203,13]),
  ([(226,false),(44,false)],[316,320,1196,1490,1465,1484,1439,17,348,544,747,814,23,160,1502,854,974,1413])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  ([(223,false),(224,false),(225,false)],[316,320,1196,33,32,23,17,348]),
  ([(32,false),(26,true),(229,true),(44,false)],[317,319,313,1490,1503,16,811,626,590,344,1499,1271,1484,963,491,339,533,534,968,1006,1166,1414,19,497,13,1504]),
  ([(4,false),(24,true),(37,false),(26,true),(229,true),(44,false)],[317,1490,1503,16,408,371,501,502,1456]),
  ([(24,true),(223,true),(37,false),(26,true),(229,true),(44,false)],[317,313,1490,1503,16,408,371,811,590,1499,1271,1506,13,497,498,1456]),
  ([(20,false),(49,true),(224,false),(44,false)],[317,320,1196,1490,1503,16,354,1484,348,542,728,23,22,109]),
  ([(224,false),(37,false),(26,true),(229,true),(44,false)],[317,316,1196,320,1490,1503,16,354,1484,1504,1507,1211,541,1508,17,104,103,23,356,357,22]),
  ([(50,false),(227,false),(49,true),(44,false)],[317,1196,1490,1503,16,354,1484,356,357,1197,365,1262,22,26,182]),
  ([(227,false),(24,false),(224,true),(37,false),(44,false)],[314,317,320,1196,1490,1503,16,1499,626,1406,541,344,14,811,590,354,1271,1484,1510,23,186,181,188,189,53,187,1365,1382,1427,1412,829,1366,25,1233,1084,461,22,828,358,1431,26,630,631,1095,1093,1094,30]),
  ([(37,false),(26,true),(229,true),(44,false)],[317,314,316,320,1196,1490,1503,16,811,626,590,354,344,1499,1271,1484,371,408,1509,1406,14,1457,541,1511,17,348,542,723,859,1228,728,23,359,22,945,57,213,212,26,1382,1427,432,431,835,28]),
  ([(35,false),(37,true),(44,false)],[317,316,320,1196,314,1490,1503,16,811,626,590,344,1499,1271,1484,544,1030,17,23,104,53,14,1382,985,1203]),
  ([(36,false),(37,true),(44,false)],[317,316,320,1196,314,1490,1503,16,811,626,590,344,1499,1271,1484,747,1031,17,23,104,53,14,1382,985,1203]),
  ([(227,false),(224,false),(44,false)],[1196,320,1484,104,105,23,1197,365,1262,26]),
  ([(26,true),(229,true),(44,false)],[317,313,316,320,1196,1490,1503,16,811,626,590,344,1499,1271,1465,1484,465,423,1505,1512,1513,1514,1318,324,486,489,979,1457,1504,13,1515,17,348,859,1228,1508,730,23,1246,749,1173,111,835,28]),
  ([(26,false),(44,false)],[317,316,320,314,1196,1490,1503,16,626,344,1499,1484,511,814,675,985,17,23,14,104]),
  ([(227,false),(44,false)],[1196,320,1517,1516,1484,170,171,23,1197,365,1262,26]),
  ([(44,false)],[317,316,320,1196,1484,1490,1499,1271,1503,16,344,354,590,626,811,1517,1516,1518,17,348,542,723,859,728,23,359,195,197,54,106,945,22,26,1382,860,1216]),
  ([(229,false),(20,false),(225,false)],[320,1196,317,1519,314,348,23,838,725,724,542,520,349,193,160,194,195,196,197,198,54,106,16,1317,1412,341,342,344,811,1299,507,981,1314,1351,22,1271,14,727,1382,719,1234,797,895,25,1079]),
  ([(78,true),(2,false),(102,true),(75,true),(103,true),(73,true),(77,true),(104,true),(76,true),(20,false),(225,false)],[320,1196,348,23,724,835,25,28,216]),
  ([(2,false),(102,true),(75,true),(127,false),(77,true),(8,false),(17,false),(76,true),(20,false),(225,false)],[645,1218,1228,1521,797,605,1303,577]),
  ([(25,false),(9,true),(17,false),(10,true),(224,true),(237,true),(20,false),(225,false)],[320,314,1196,1198,1199,1519,349,14,633,1271,811,342,341,1412,348,23,861,838,725,723,1217,542,396,397,395,595,409,602,1245,1265,638,711,26,430,666,606,1522,1382,383,58,56,57,24,1317,720,21]),
  ([(223,false),(45,true),(17,false),(20,false),(225,false)],[320,1196,1519,342,341,348,23,861,725,542,56,57,21,1317]),
  ([(159,false),(77,true),(75,true),(2,false),(8,false),(17,false),(76,true),(20,false),(225,false)],[599,776,1522]),
  ([(77,true),(75,true),(232,true),(2,false),(25,true),(8,false),(17,false),(76,true),(20,false),(225,false)],[1519,1196,320,319,348,23,719,341,861,342,542,725,1317,21,200,209,592,781,330,328,1520,724,1525,733,22,531,353,765,766,25,19,797,371,407,1334]),
  ([(77,false),(232,true),(20,false)],[725,542,535,1084,22]),
  ([(232,true),(2,false),(25,true),(8,false),(17,false),(32,true),(76,true),(20,false),(225,false)],[320,1519,1196,319,592,719,781,330,328,342,341,1520,348,23,861,725,542,1317,21,200,1527,1526,434,1005,1366,1116,841,765,766,19,332,371,407,486,1318]),
  ([(9,true),(17,false),(10,true),(224,true),(237,true),(20,false),(225,false)],[320,314,1196,1519,1228,811,342,341,349,1414,1412,348,23,861,838,1271,14,1523,719,1524,1382,1528,201,207,213,21,1338,773,797,832,833,835,28]),
  ([(27,false),(36,true),(230,true),(9,false),(17,false)],[332,370,371,1325]),
  ([(38,false),(27,true),(29,true),(25,true),(9,false),(229,true),(20,false)],[736,1329])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  ([(25,true),(26,true),(38,false),(27,true),(9,false),(17,false),(229,true)],[592,1329]),
  ([(35,true),(36,true),(37,true),(27,true),(230,true),(32,true),(9,false),(17,false),(20,false),(225,false)],[320,1519,1196,1198,1199,1286,455,419,900,537,1314,1520,1315,823,342,341,348,23,861,1217,20,736,763,846,849,1194,1532,851,617,845,595,853,21,757,208,24,1014,1016,762,760]),
  ([(25,false),(81,false),(35,false),(37,true),(45,true),(9,false),(17,false),(20,false),(225,false)],[320,1519,1196,1198,1199,690,844,689,549,1286,455,419,900,342,341,348,23,861,1217,418,851,617,845,595,860,853,21,755,741,208,24,754,756,758,759,10]),
  ([(35,false),(37,true),(27,true),(45,true),(9,false),(237,true),(17,false),(20,false),(225,false)],[319,421,414,412,1520,723,335,681,731,351,945,26,1534,592,19]),
  ([(36,false),(45,true),(237,true),(17,false),(20,false),(225,false)],[320,1196,342,341,348,23,725,723,542,966,1021,1316,746,26,207,860,22]),
  ([(37,true),(230,true),(9,false),(237,true),(17,false),(20,false),(225,false)],[1314,1536,1530,415,1535,1533]),
  ([(230,true),(9,false),(237,true),(17,false),(20,false),(225,false)],[319,421,414,412,1520,1314,1536,1530,1537,325,355,408,483,842,19]),
  ([(30,false),(59,true),(78,false),(55,true),(56,true),(234,true),(9,false),(17,false),(57,true)],[1198,1199,788,1286,784,783,785,786,787,24]),
  ([(9,false),(237,true),(17,false),(20,false),(225,false)],[320,1196,1519,319,1198,1199,1412,342,341,1520,348,23,861,725,724,1217,542,412,414,421,1286,1538,200,201,202,203,1317,1527,21,507,589,1119,416,588,1042,819,22,540,727,905,1068,900,25,419,788,1539,19,790,792,789,793,791,24]),
  ([(231,false),(9,true),(17,false),(20,false),(225,false)],[320,1196,344,348,23,210,108,1529]),
  ([(45,false),(33,true),(32,true),(38,true),(35,true),(34,true),(37,true),(230,true)],[373,925,20]),
  ([(232,false),(9,true),(17,false),(20,false),(225,false)],[320,1196,344,348,23,109,212,1529]),
  ([(26,false),(34,true),(37,true),(230,true),(45,false),(20,false)],[925,373,335,736,821,977,20]),
  ([(33,false),(26,true),(241,true),(223,true),(27,true),(48,false),(31,true),(3,true),(17,false),(229,true),(20,false)],[313,319,811,838,323,324,489,979,592,13,497,733,19,599,806,1236,802,1237,1238,805,1239,1240,810,808,29]),
  ([(38,false),(13,true),(223,true),(48,false),(3,true),(5,true),(20,false)],[313,905,838,775,1158,13,733,599]),
  ([(32,false),(26,true),(223,true),(27,true),(31,true),(3,true),(5,true),(229,true),(6,true)],[319,313,339,525,534,968,1006,1067,19,13,497]),
  ([(33,false),(26,true),(9,true),(45,false),(17,false),(20,false)],[320,314,1196,1271,1119,589,507,344,348,23,725,542,521,349,489,1421,719,1520,1543,14,22,1504,112,1545]),
  ([(225,false),(38,false),(35,true),(9,true),(49,true),(17,false),(20,false)],[320,1196,1271,811,344,348,23,725,542,1543,22,660,1546,1504,59,1529]),
  ([(38,false),(35,true),(9,true),(49,true),(17,false),(20,false)],[315,343,521,1549,15,664,578]),
  ([(32,false),(26,true),(3,true),(45,false),(17,false),(20,false)],[320,315,1196,1119,589,811,344,343,348,23,838,521,349,581,1414,15,106,1504,1547]),
  ([(35,true),(37,true),(230,true),(45,false),(17,false),(20,false)],[1314,1271,537,1544,1551,1548,507,1550,1542]),
  ([(2,false),(127,true),(48,false),(20,false)],[733,599]),
  ([(25,true),(4,false),(229,true),(30,true),(26,true),(45,false),(17,false)],[319,748,502,501,1119,589,592,19]),
  ([(4,false),(229,true),(17,false),(30,true),(26,true),(45,false)],[1554,901]),
  ([(223,true),(13,true),(225,false),(37,true),(230,true),(45,false),(17,false),(20,false)],[313,319,537,1544,1552,351,1520,1555,725,542,507,1314,1543,22,1541,1271,1119,589,811,838,1313,13,497,1234,1203,1553,635,593,595,19]),
  ([(223,false),(225,false),(9,true),(17,false),(20,false)],[320,1196,344,348,23,1504,59,1529]),
  ([(225,false),(38,true),(37,true),(230,true),(45,false),(17,false),(20,false)],[313,1552,351,537,1544,1314,1271,507,811,838,725,542,1520,1543,22,1555,1557,13,1556,1553,605]),
  ([(38,true),(37,true),(230,true),(45,false),(17,false),(20,false)],[315,1552,343,521,1558,15,605,709])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  ([(2,true),(4,true),(223,true),(6,true),(3,true),(5,true)],[313,13]),
  ([(8,true),(224,true),(9,true),(11,true),(10,true)],[314,14]),
  ([(13,true),(225,true),(15,true),(14,true)],[315,15]),
  ([(226,true),(17,true),(18,true)],[317,16]),
  ([(227,true),(20,true)],[316,17]),
  ([(25,true),(29,true),(31,true),(26,true),(27,true),(30,true),(24,true),(229,true),(22,true),(23,true)],[319,19]),
  ([(45,true),(43,true),(40,true),(42,true),(41,true),(231,true)],[1519,21]),
  ([(233,true),(50,true)],[320,23]),
  ([(61,true),(60,true),(59,true),(56,true),(52,true),(54,true),(58,true),(53,true),(234,true),(55,true),(57,true)],[1199,1198,24]),
  ([(121,true),(125,true),(122,true),(124,true),(123,true),(126,true)],[1402,31]),
  ([(224,false),(226,false),(223,false),(233,false)],[1196,34]),
  ([(231,false),(223,false),(224,false),(227,false)],[1196,35]),
  ([(232,false),(223,false),(224,false),(227,false)],[1196,36]),
  ([(223,false),(227,false),(224,false),(233,false)],[1196,37]),
  ([(223,false),(224,false),(229,false),(233,false)],[1196,40]),
  ([(231,false),(223,false),(224,false),(233,false)],[1196,42]),
  ([(223,false),(232,false),(224,false),(233,false)],[1196,43]),
  ([(236,false),(223,false),(224,false),(233,false)],[1196,44]),
  ([(223,false),(237,false),(224,false),(233,false)],[1196,45]),
  ([(239,false),(223,false),(224,false),(233,false)],[1196,46]),
  ([(223,false),(226,false),(225,false),(227,false)],[1196,49]),
  ([(223,false),(226,false),(225,false),(233,false)],[1196,50]),
  ([(231,false),(223,false),(225,false),(227,false)],[1196,51]),
  ([(232,false),(223,false),(225,false),(227,false)],[1196,52]),
  ([(223,false),(227,false),(225,false),(233,false)],[1196,53]),
  ([(231,false),(223,false),(227,false),(226,false)],[1196,61]),
  ([(232,false),(223,false),(227,false),(226,false)],[1196,62]),
  ([(226,false),(227,false),(223,false),(233,false)],[1196,63])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  ([(231,false),(223,false),(226,false),(233,false)],[1196,66]),
  ([(223,false),(232,false),(226,false),(233,false)],[1196,67]),
  ([(237,false),(223,false),(233,false),(226,false)],[1196,69]),
  ([(231,false),(223,false),(227,false),(229,false)],[1196,72]),
  ([(231,false),(232,false),(227,false),(223,false)],[1196,75]),
  ([(231,false),(223,false),(227,false),(233,false)],[1196,76]),
  ([(232,false),(223,false),(227,false),(233,false)],[1196,79]),
  ([(236,false),(232,false),(227,false),(223,false)],[1196,81]),
  ([(237,false),(232,false),(227,false),(223,false)],[1196,82]),
  ([(234,false),(223,false),(233,false),(227,false)],[1196,83]),
  ([(236,false),(223,false),(233,false),(227,false)],[1196,84]),
  ([(237,false),(223,false),(233,false),(227,false)],[1196,85]),
  ([(242,false),(223,false),(233,false),(227,false)],[1196,86]),
  ([(231,false),(223,false),(229,false),(233,false)],[1196,90]),
  ([(231,false),(223,false),(230,false),(233,false)],[1196,91]),
  ([(232,false),(230,false),(223,false),(233,false)],[1196,92]),
  ([(231,false),(232,false),(223,false),(233,false)],[1196,93]),
  ([(234,false),(232,false),(233,false),(223,false)],[1196,94]),
  ([(236,false),(232,false),(233,false),(223,false)],[1196,95]),
  ([(232,false),(237,false),(233,false),(223,false)],[1196,96]),
  ([(234,false),(236,false),(233,false),(223,false)],[1196,97]),
  ([(234,false),(237,false),(233,false),(223,false)],[1196,98]),
  ([(226,false),(227,false),(225,false),(224,false)],[1196,100]),
  ([(224,false),(226,false),(225,false),(233,false)],[1196,101]),
  ([(231,false),(227,false),(225,false),(224,false)],[1196,102]),
  ([(232,false),(227,false),(225,false),(224,false)],[1196,103]),
  ([(227,false),(224,false),(225,false),(233,false)],[1196,104]),
  ([(224,false),(230,false),(233,false),(225,false)],[1196,107])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  ([(237,false),(224,false),(225,false),(233,false)],[1196,110]),
  ([(242,false),(224,false),(225,false),(233,false)],[1196,113]),
  ([(231,false),(224,false),(227,false),(226,false)],[1196,115]),
  ([(232,false),(224,false),(227,false),(226,false)],[1196,116]),
  ([(226,false),(227,false),(233,false),(224,false)],[1196,117]),
  ([(224,false),(229,false),(226,false),(233,false)],[1196,120]),
  ([(231,false),(224,false),(226,false),(233,false)],[1196,122]),
  ([(232,false),(224,false),(226,false),(233,false)],[1196,123]),
  ([(236,false),(224,false),(233,false),(226,false)],[1196,125]),
  ([(237,false),(224,false),(233,false),(226,false)],[1196,126]),
  ([(242,false),(224,false),(233,false),(226,false)],[1196,128]),
  ([(224,false),(227,false),(229,false),(233,false)],[1196,130]),
  ([(224,false),(227,false),(230,false),(233,false)],[1196,131]),
  ([(232,false),(231,false),(227,false),(224,false)],[1196,133]),
  ([(227,false),(224,false),(233,false),(231,false)],[1196,134]),
  ([(232,false),(224,false),(227,false),(233,false)],[1196,136]),
  ([(237,false),(232,false),(227,false),(224,false)],[1196,137]),
  ([(236,false),(227,false),(233,false),(224,false)],[1196,138]),
  ([(237,false),(227,false),(233,false),(224,false)],[1196,139]),
  ([(232,false),(224,false),(230,false),(233,false)],[1196,147]),
  ([(231,false),(232,false),(224,false),(233,false)],[1196,148]),
  ([(236,false),(240,false),(233,false),(224,false)],[1196,151]),
  ([(226,false),(227,false),(229,false),(225,false)],[1196,152]),
  ([(227,false),(226,false),(230,false),(225,false)],[1196,153]),
  ([(231,false),(227,false),(226,false),(225,false)],[1196,154]),
  ([(226,false),(227,false),(232,false),(225,false)],[1196,155]),
  ([(226,false),(227,false),(225,false),(233,false)],[1196,156]),
  ([(226,false),(230,false),(233,false),(225,false)],[1196,161])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  ([(231,false),(226,false),(225,false),(233,false)],[1196,162]),
  ([(232,false),(226,false),(225,false),(233,false)],[1196,163]),
  ([(240,false),(226,false),(233,false),(225,false)],[1196,165]),
  ([(231,false),(227,false),(229,false),(225,false)],[1196,168]),
  ([(232,false),(227,false),(229,false),(225,false)],[1196,169]),
  ([(227,false),(229,false),(233,false),(225,false)],[1196,170]),
  ([(231,false),(227,false),(225,false),(230,false)],[1196,172]),
  ([(232,false),(227,false),(225,false),(230,false)],[1196,173]),
  ([(227,false),(230,false),(225,false),(233,false)],[1196,174]),
  ([(232,false),(231,false),(227,false),(225,false)],[1196,176]),
  ([(231,false),(227,false),(225,false),(233,false)],[1196,177]),
  ([(231,false),(237,false),(227,false),(225,false)],[1196,178]),
  ([(232,false),(227,false),(225,false),(233,false)],[1196,181]),
  ([(232,false),(237,false),(227,false),(225,false)],[1196,182]),
  ([(236,false),(227,false),(233,false),(225,false)],[1196,186]),
  ([(237,false),(227,false),(233,false),(225,false)],[1196,187]),
  ([(240,false),(227,false),(233,false),(225,false)],[1196,188]),
  ([(242,false),(227,false),(233,false),(225,false)],[1196,189]),
  ([(237,false),(230,false),(225,false),(233,false)],[1196,204]),
  ([(231,false),(237,false),(233,false),(225,false)],[1196,210]),
  ([(237,false),(232,false),(233,false),(225,false)],[1196,212]),
  ([(229,false),(231,false),(226,false),(227,false)],[1196,219]),
  ([(229,false),(232,false),(226,false),(227,false)],[1196,220]),
  ([(229,false),(226,false),(227,false),(233,false)],[1196,221]),
  ([(226,false),(230,false),(231,false),(227,false)],[1196,224]),
  ([(232,false),(226,false),(230,false),(227,false)],[1196,225]),
  ([(226,false),(227,false),(233,false),(230,false)],[1196,226]),
  ([(232,false),(231,false),(226,false),(227,false)],[1196,228])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  ([(226,false),(227,false),(231,false),(233,false)],[1196,229]),
  ([(231,false),(226,false),(236,false),(227,false)],[1196,230]),
  ([(231,false),(237,false),(226,false),(227,false)],[1196,231]),
  ([(232,false),(226,false),(227,false),(233,false)],[1196,233]),
  ([(232,false),(237,false),(226,false),(227,false)],[1196,234]),
  ([(236,false),(226,false),(227,false),(233,false)],[1196,236]),
  ([(237,false),(226,false),(233,false),(227,false)],[1196,237]),
  ([(239,false),(226,false),(227,false),(233,false)],[1196,238]),
  ([(240,false),(226,false),(233,false),(227,false)],[1196,239]),
  ([(242,false),(226,false),(233,false),(227,false)],[1196,240]),
  ([(231,false),(226,false),(229,false),(233,false)],[1196,245]),
  ([(232,false),(226,false),(229,false),(233,false)],[1196,246]),
  ([(226,false),(230,false),(231,false),(233,false)],[1196,249]),
  ([(232,false),(226,false),(230,false),(233,false)],[1196,250]),
  ([(232,false),(231,false),(226,false),(233,false)],[1196,256]),
  ([(236,false),(231,false),(233,false),(226,false)],[1196,257]),
  ([(237,false),(231,false),(233,false),(226,false)],[1196,258]),
  ([(240,false),(231,false),(233,false),(226,false)],[1196,259]),
  ([(236,false),(232,false),(233,false),(226,false)],[1196,262]),
  ([(237,false),(226,false),(233,false),(232,false)],[1196,263]),
  ([(232,false),(231,false),(227,false),(229,false)],[1196,271]),
  ([(231,false),(229,false),(227,false),(233,false)],[1196,272]),
  ([(232,false),(229,false),(227,false),(233,false)],[1196,273]),
  ([(232,false),(231,false),(227,false),(230,false)],[1196,276]),
  ([(231,false),(227,false),(233,false),(230,false)],[1196,277]),
  ([(232,false),(227,false),(233,false),(230,false)],[1196,278]),
  ([(236,false),(227,false),(233,false),(230,false)],[1196,280]),
  ([(237,false),(230,false),(227,false),(233,false)],[1196,281])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  ([(242,false),(227,false),(233,false),(230,false)],[1196,282]),
  ([(232,false),(227,false),(231,false),(233,false)],[1196,284]),
  ([(231,false),(237,false),(227,false),(232,false)],[1196,285]),
  ([(231,false),(236,false),(233,false),(227,false)],[1196,287]),
  ([(231,false),(237,false),(233,false),(227,false)],[1196,288]),
  ([(231,false),(240,false),(233,false),(227,false)],[1196,289]),
  ([(236,false),(232,false),(233,false),(227,false)],[1196,294]),
  ([(237,false),(232,false),(233,false),(227,false)],[1196,295]),
  ([(240,false),(232,false),(233,false),(227,false)],[1196,296]),
  ([(242,false),(237,false),(227,false),(232,false)],[1196,298]),
  ([(237,false),(242,false),(233,false),(227,false)],[1196,302]),
  ([(3,false),(13,false)],[1242,584]),
  ([(24,false),(8,false)],[1519,781]),
  ([(25,false),(78,false),(3,false)],[1519,850]),
  ([(42,false),(20,false)],[1519,861]),
  ([(17,false),(232,true),(231,true),(50,false)],[1519,1288]),
  ([(240,true),(224,true),(45,true),(40,true),(230,true),(10,true),(231,true),(236,true),(13,false),(223,true),(226,true),(237,true)],[1519,1339]),
  ([(13,false),(8,false),(2,false),(34,true),(231,true),(20,false),(17,false),(232,false),(45,true),(233,false)],[1519,1373]),
  ([(2,false),(75,true),(73,true),(13,false),(38,false),(26,true),(9,true),(45,false),(17,false),(20,false)],[578,645,981,1228,344,348,1567,724,349,1303,576,1118,575,1561,593,594,776,835,25,28,1637]),
  ([(22,false),(96,true),(94,true),(100,true),(99,true),(78,false),(81,false),(48,false),(239,true),(127,false),(20,false)],[903,962,904,902,27]),
  ([(224,false),(223,false),(2,true),(127,false),(13,false),(35,false),(26,true),(45,false),(17,false),(20,false)],[673,939,1211,681,945,351,1119,981,589,507,348,1567,725,724,723,542,1574,1576,1579,1577,1578,22,1412,26,25,611,383,648,646,1221,708,593,614,595,1719,1565,635,634,647,649,27]),
  ([(13,false),(38,false),(35,false),(26,true),(9,true),(45,false),(17,false),(20,false)],[690,844,777,689,549,451,1271,981,811,344,348,1567,838,724,1217,349,568,939,673,578,1718,1560,1720,1561,383,720,1219,611,667,1568,1608,1609,25,1412]),
  ([(37,true),(230,true),(45,false),(17,false),(20,false)],[1314,343,521,537,1544,1552,1559,1721,1562,1556,1557]),
  ([(230,true),(45,false),(17,false),(20,false)],[1119,981,589,507,1228,811,344,348,1567,838,725,542,521,349,1314,1271,1722,325,483,408,540,842,719,1419,1561,1520,1543,1557,1616,1617,1555,22,1560,1412,727,733,497,498,1553,776,1565,1218,645,717,1521,1063,1064,798,799,800,30]),
  ([(225,false),(230,false),(17,false),(20,false)],[344,348,1567,1662,1615,1540,1529]),
  ([(45,false),(26,true),(223,true),(17,false),(20,false)],[811,343,838,521,1723,1724,1562,327,568,1711,1560,1234,686,895,601,361,599,1218,605,1718]),
  ([(2,false),(230,false),(45,true),(17,false),(20,false)],[343,521,1724,1562,577,605,709,660,348,1567,725,542,1212,1215,537,567,22,1377,1635]),
  ([(230,false),(45,true),(17,false),(20,false)],[811,343,342,341,348,1567,1714,838,725,542,521,1724,1562,568,1711,1726,1560,1602,1603,1566,1317])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  ([(232,true),(223,false),(13,false),(45,true),(17,false),(20,false)],[577,605,709,660,1211,327,344,342,341,348,1567,1714,725,542,349,1317,22,1566,350,567,566,352,1575,1601,370,375,715,1561,328,330,1565]),
  ([(61,true),(58,true),(77,true),(54,true),(60,true),(75,true),(76,true),(234,true),(236,true),(13,false),(17,false),(20,false)],[857,561,388,697,399,724,1217,611,1568,25,642]),
  ([(223,false),(225,true),(45,true),(17,false),(20,false)],[343,521,1562,577,605,709,581,327,1421,1727,344,342,341,348,1567,1714,349,1728,1576,1607,1606,1604,1605,1561,1412,1566,1316,435,519,773,1419,842,1318,392,394,840,393,1729,1377,383]),
  ([(225,true),(45,true),(17,false),(20,false)],[1727,811,343,342,341,348,1567,1714,838,725,542,521,1421,1562,568,581,1711,577,605,709,660,1730,1560,1234,1212,1215,537,567,22,1377,1636,1566,1316,1717,1318,774,696,695,836]),
  ([(9,true),(225,false),(17,false),(20,false)],[1724,1723,342,341,1714,725,542,1541,1543,1566,1317]),
  ([(225,false),(17,false),(20,false)],[342,341,348,1567,1714,725,542,1724,1723,1732,1540,1663,1664,1566,1317]),
  ([(48,false),(17,false),(20,false)],[343,521,1733,1562,327,1731,660,641,709,1721,605]),
  ([(17,false),(20,false)],[348,1567,725,542,521,349,343,344,1733,1562,1731,327,507,1723,1734,22,1603,1635,1725,1561,374]),
  ([(9,true),(45,false),(232,false),(20,false)],[348,1567,520,1735,1563,1645,521,507,1419,925,373,1321,349,1623,1414,1421,1589,1685,838,1271,1561,438,439,719,1560,1268,875,1202,1562,578,709,20]),
  ([(45,false),(232,false),(20,false)],[520,1735,1563,348,1567,1691,1683,1645,723,521,589,1119,1736,327,412,414,421,1286,416,1562,1227,26,1269,638,916,757,1191,1011,1565,842]),
  ([(9,false),(232,false),(20,false)],[1737,521,348,1567,520,1735,1563,1645,1289,1686,1691,1683,1714,723,327,412,414,421,1286,1562,559,1268,1227,1566,26,513,870,871,916,1011,499,619,1565]),
  ([(14,false),(232,false),(20,false)],[521,348,1567,520,1735,1563,1645,1321,349,1623,1738,1561,439,1271,838,1589,438,1560,1737,1289,1686,1691,1714,723,559,1227,1566,26,773,1182,1116]),
  ([(26,false),(78,true),(13,false),(2,false),(76,true),(236,true),(74,true)],[479,1116,434,644,25]),
  ([(232,false),(20,false)],[520,1735,1563,348,1567,1714,838,724,521,349,1645,1589,1683,1691,1623,1686,1690,1289,1321,1412,1737,1738,1271,1561,328,438,439,1560,1739,1562,924,1740,773,1566,522,620,718,913,1376,602]),
  ([(231,true),(45,true),(13,false),(20,false)],[340,542,725,1741,1317,1714,1566,1359,1247,660,22]),
  ([(231,false),(236,true),(223,true),(105,true),(104,true),(237,true),(225,true),(20,false)],[1741,520,1735,1563,348,1567,723,1689,1622,1297,26,983,984,28]),
  ([(45,false),(105,true),(8,false),(13,false),(20,false)],[1741,725,542,507,795,22,660]),
  ([(2,false),(8,false),(237,true),(225,true),(13,false),(20,false)],[520,1735,1563,348,1567,734,924,835,1744,1742,1588,1687,1743]),
  ([(8,false),(237,true),(225,true),(13,false),(20,false)],[1711,571,568,1741,520,1735,1563,348,1567,838,725,542,1745,1560,1588,1742,507,719,22,875,660,709]),
  ([(237,true),(26,true),(225,true),(13,false),(20,false)],[1711,571,568,401,327,1741,1527,520,1735,1563,348,1567,838,725,724,542,349,1412,1746,1561,1570,1624,1626,1621,1622,1560,1742,507,589,1119,22,1366,660,1553,733,939,605,593,636,591,25,576,1376,1255,1258,898,897,30,896,893,894,856]),
  ([(237,false),(13,false),(20,false)],[1711,571,568,401,327,520,1735,1563,348,1567,838,349,1590,1625,1688,1560,1561,1742,924,1744,835]),
  ([(26,false),(13,false),(20,false)],[1741,725,542,375,641,567,22]),
  ([(13,false),(20,false)],[520,1735,1563,348,1567,838,349,327,401,568,571,1711,1748,1749,1747,1644,1611,1581,1742,1561,1560,1744,924,835]),
  ([(2,false),(45,false),(225,false),(20,false)],[725,542,1741,507,22,520,1735,1563,348,1567,1646,1611,349,1204,734,1553,733,645,776,28,835,999,1561,719,875]),
  ([(8,false),(2,true),(223,true),(6,true)],[437,438,439,1560]),
  ([(3,true),(45,false),(26,true),(225,false),(20,false)],[520,1735,1563,521,349,348,1567,838,1581,1751,1752,1455,725,542,1741,507,22,1119,589,1611,1643,1520,1750,1286,1561,490,854,855,914,1547,1546,1560,501,502,917,1565,483,351,1542]),
  ([(45,false),(26,true),(225,false),(20,false)],[348,1567,520,1735,1563,1581,1643,1520,1741,838,725,542,521,349,373,507,925,1119,22,727,905,857,1751,1752,1455,1753,812,1271,586,819,583,757,1115,1531,20]),
  ([(3,false),(33,true),(45,true),(225,false),(20,false)],[348,1567,520,1735,1563,1644,1643,542,725,1741,1317,1714,812,1271,909,1566,1359,405,529,1247,908,22,966,905,20,583])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  ([(10,false),(45,true),(231,true),(20,false)],[542,725,1741,1317,1714,973,1022,1566]),
  ([(8,true),(45,true),(225,false),(20,false)],[348,1567,520,1735,1563,1644,1756,1611,521,349,1455,1561,1755,1286]),
  ([(40,true),(33,true),(26,true),(225,false),(20,false)],[838,348,1567,520,1735,1563,1581,1754,1757,1752,1712,330,328,1611,349,1644,1756,1414,1643,1520,542,725,1741,1317,1714,1566,1359,405,522,529,620,908,911,912,913,20,1565,325]),
  ([(37,false),(40,false),(24,true),(22,true),(23,true),(26,true),(229,true)],[971,970,413,325,619,1565]),
  ([(33,true),(26,true),(225,false),(20,false)],[838,348,1567,520,1735,1563,1581,1754,1757,1752,1712,330,328,1611,349,1644,1756,1414,1643,1520,1758,413,452,837,970,971,1023,862,1759,20,331,881,1565]),
  ([(26,true),(225,false),(20,false)],[348,1567,520,1735,1563,1581,1644,1520,542,725,1741,1317,1714,838,1754,1757,328,330,1712,1752,880,1760,323,485,486,489,528,1565,1566,602,1247,876,878,879,603,22,877,972,1569]),
  ([(225,false),(20,false)],[542,725,1741,1317,520,1735,1563,348,1567,1714,1643,1644,1761,335,375,977,736,821,842,1544,1757,1163,334,1566,20,405]),
  ([(8,false),(26,false),(20,false)],[1750,521,1762,1562,1227,559,1289,542,725,1741,1317,520,1735,1563,348,1567,1714,838,723,374,353,1566,22,1588,1688,1752,26,1553,638]),
  ([(231,false),(26,false),(20,false)],[1763,842,1750,521,1762,1562,1227,1321,520,1735,1563,348,1567,723,349,1622,1688,1561,26,1286,916,1011]),
  ([(45,false),(20,false)],[1750,521,1762,1562,1741,725,542,507,726,22]),
  ([(9,false),(49,false),(20,false)],[1750,521,1762,1562,1227,723,520,1735,1563,348,1567,559,542,725,1741,1317,1714,1289,1765,1566,1688,26,638,1764,1682,1268,412,414,421,1191,1175,751,852,1565]),
  ([(49,false),(20,false)],[1750,521,1762,1562,1227,723,520,1735,1563,348,1567,559,542,725,1741,1317,1714,1289,1765,1566,1688,26,1040,638,1021,1764,1682,1684,1622,1588,1268,558,500,422,1421,1321,838,349,841,1766,1271,1561,1382,328,330,1712,602,766,1001,1565,407,619,20]),
  ([(20,false)],[348,349,520,521,542,723,725,838,1714,1567,1735,1563,1741,1317,1750,1762,1289,1321,1562,500,559,1227,1765,1566,1588,1622,1688,26,638,1767,22,905,1553,1752,1382,1561,583,916,1011]),
  ([(227,true)],[1768,1564]),
  ([(29,true),(30,true),(9,false),(26,true),(48,false),(14,false)],[1769,1286,421,414,412,357,1567,1026,512,1268,559,464,343,1018,1019,1563,1672,1667,1566,589,1119,1565]),
  ([(29,false),(9,false),(26,true),(48,false),(14,false)],[1769,1286,357,1567,1036,1026,966,512,559,558,464,429,422,343,325,516,757,755,1015,1563,1670,1672,20,1566,1069,1070,1071,1072,5,761]),
  ([(9,false),(26,true),(48,false),(14,false)],[1769,357,1567,1036,1026,512,559,558,464,429,422,343,1286,1771,1018,1770,1019,336,483,1563,1670,1672,1542,1566]),
  ([(22,false),(223,true),(3,true),(14,false)],[1050,500,497,501,1560]),
  ([(24,false),(38,false),(223,true),(3,true),(14,false)],[1050,500,748,735,1560]),
  ([(23,false),(38,false),(223,true),(3,true),(14,false)],[1050,500,502,1066,1560]),
  ([(224,false),(26,true),(48,false),(14,false)],[1769,1772,1271,357,1567,1036,1026,512,1050,1268,559,558,500,464,429,422,343,1573,1620,1627,1630,1628,1563,1566,1027,589,1119,1542,336,1773,1774,1775,1565,1055,1274,1560]),
  ([(26,true),(48,false),(14,false)],[1769,357,1567,1036,1026,966,512,1268,559,558,464,429,425,422,410,343,1772,1776,1561,328,330,1712,719,627,1566,1672,1696,1693,1563,509,1009,1027,602,20,336,403,1565]),
  ([(8,false),(48,false),(14,false)],[1769,1777,357,1567,1036,1026,966,512,559,558,464,429,422,343,374,1566,1672,1696,1563,1009,1027,470,20]),
  ([(231,false),(3,false),(48,false),(14,false)],[1769,357,1567,343,1672,1704,1696,1563,1383]),
  ([(18,false),(230,true),(9,false),(48,false),(14,false)],[559,512,1026,464,1286,1779,1566,373,1777,1036,966,558,429,422,1019,1027,1018,1342,755,1069,1070,1071,1117,1072,5]),
  ([(38,false),(78,false),(9,false),(48,false),(14,false)],[1286,847,559,512,1026,464,1779,1566,1143,1142,757,1151,1152,1070,1072,761,5]),
  ([(230,true),(9,false),(48,false),(14,false)],[1769,1286,559,512,1026,464,1779,1566,1042,373,1777,1141,357,1567,1036,1084,966,965,727,558,429,422,343,1780,1563,1677,1678,1681,1412,25,1781,20,583,1146,1148,1147,1145,30]),
  ([(9,false),(48,false),(14,false)],[1769,1777,357,1567,1026,1084,965,727,512,559,464,343,1286,1141,1779,1566,1042,1782,1670,1698,1699,1700,1563,1412,1019,25,1018,1150,1151,1152,1149,755,761,1140,1285,5,30,1139])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  ([(48,false),(14,false)],[1769,1050,559,558,500,464,429,425,422,410,343,357,512,966,1026,1036,1567,1777,1059,1778,1783,1271,1561,1573,1620,1630,1628,1560,1563,1566,1275,1009,1027,20]),
  ([(18,false),(224,false),(49,true),(14,false)],[1769,1784,560,363,506,1567,22,1631]),
  ([(45,false),(9,true),(14,false)],[1769,1268,425,410,343,507,719,1561,1785,1563,1620,1619,1567,1291]),
  ([(226,false),(224,false),(45,true),(14,false)],[1769,559,464,1620,1618,1567,926,927,1566]),
  ([(224,false),(45,true),(14,false)],[1769,559,464,343,1787,1563,360,363,1785,1567,519,1630,1566]),
  ([(232,false),(233,false),(226,true),(224,true),(45,true)],[1769,1656,1697,1594,1694,1708,1707,1385]),
  ([(226,true),(9,true),(14,false)],[1769,410,425,1786,1788,1561,1712,330,328,1271,1784,1050,1268,560,559,558,500,464,429,422,343,1563,360,363,506,1567,1789,1317,22,1566,841,518,353,766,1696,1593,1693,1382,1001,1565,331,332,407,619,20]),
  ([(42,false),(2,false),(229,true),(232,true),(8,false),(14,false)],[1712,330,328,1784,1268,560,526,587,782,22,514,766,1001,1565]),
  ([(233,false),(9,true),(14,false)],[1769,1790,410,425,1786,1788,1561,1271,1050,560,559,500,464,1672,1587,1675,1667,1382,1791,1566,326,1317]),
  ([(9,true),(14,false)],[1769,1784,1050,1268,560,559,558,500,464,429,425,422,410,1271,1786,1788,1561,328,330,1712,1790,1792,1567,356,926,927,1030,1031,1193,1566,1671,1585,1665,1668,22,1382,841,514,766,1001,1565,407,619,20]),
  ([(50,false),(226,false),(45,true),(14,false)],[1769,1793,421,414,412,1784,1268,560,559,464,356,926,927,1193,1566,1671,1665,22,1175,515,751,852,1565]),
  ([(42,false),(229,true),(232,true),(14,false)],[1793,421,414,412,1784,1268,560,526,587,782,22,515,751,852,1565]),
  ([(226,false),(45,true),(14,false)],[1769,560,559,464,1794,1567,1672,1675,1667,1795,1566,326,1317]),
  ([(45,true),(14,false)],[1769,1793,1286,1784,560,559,464,343,1788,1796,1563,360,363,506,1567,1789,1317,22,1566,1381,1693]),
  ([(18,false),(14,false)],[1769,1797,507,1784,560,410,363,506,1785,1567,22,1697,1694,1706,1707,1344]),
  ([(233,false),(14,false)],[1769,1768,343,1798,1563,1797,1119,925,507,373,1793,1286,1784,1268,560,558,429,422,1670,1675,1678,1667,22,358,527,1120,1144,26,1269,1038,757,454,1329,583,20]),
  ([(14,false)],[1769,343,422,429,558,1268,1793,412,414,421,1286,1797,373,589,925,1119,1798,1563,1799,1567,1197,365,1030,1193,1291,1669,1666,1676,26,712,757,1329,1565,20,483]),
  ([(50,false),(226,false),(45,false)],[1769,1800,507,1197,365,991,1030,1291,1641,1669,1586,1676,1619,1321,1421,1562,1419,26,327,571,581,1711,618,931,1561,1382,719,1195,875,1202,578,1542]),
  ([(15,false),(38,false),(8,false),(25,false),(226,false),(45,false)],[1769,440,1801,1567,1587,1752,476,477,1679,1675,624,507,993,22,682,683,1078,1277,1278,1279,27]),
  ([(35,true),(8,false),(25,false),(226,false),(45,false)],[1769,1800,440,1801,1567,1587,1752,1202,968,489,333,1680,1678,1675,1670,1642,624,507,1542,1802,1562,660,578,1350,22,358]),
  ([(25,false),(9,true),(226,false),(45,false)],[1769,1800,1801,1567,1678,1412,507,624,1675,1365,1680,1677,1587,1642,1620,981,490,1168,1561,440,1752,1366,1803,1028,1420,1562,25,1257,924,1350,595,602]),
  ([(35,false),(8,true),(9,true),(225,true),(224,true)],[918,1028,1561,1321]),
  ([(29,false),(73,false),(2,false),(32,true),(33,true),(34,true),(35,true),(230,true),(45,false)],[325,1057,1542]),
  ([(38,false),(29,true),(2,false),(26,true),(24,true),(25,true),(229,true),(45,false)],[497,1119,589,336,1066,1565]),
  ([(2,false),(32,true),(10,false),(9,true),(226,false),(45,false)],[1769,624,507,1801,1567,1675,1642,1321,993,22,727,1273,974,914,854,1620,1804,719,1805,1678,1412,1365,1667,1677,1670,1119,981,925,589,373,497,999,25,1806,1807,20,483,498,1565]),
  ([(30,false),(32,true),(33,true),(34,true),(35,true),(230,true),(45,false)],[925,373,336,483,20]),
  ([(10,false),(3,true),(226,false),(45,false)],[1769,1801,1567,1620,1642,1286,1804,719,1805,1667,1587,1670,1119,589,854,855,914,974,1032,1321,1273,1547,1808,1560,501,502,1172,1809,1565,325,1282,1283,1156,1157,1284,1542,1159,1158,12]),
  ([(11,false),(225,true)],[1800,931,990,1562])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  ([(9,true),(226,false),(45,false)],[1769,1801,1567,1642,1811,1620,1271,1804,1810,719,1561]),
  ([(226,false),(45,false)],[1769,1800,1119,624,589,507,1801,1567,1642,1670,1675,1667,1812,327,412,414,415,421,823,1286,416,1562,819,993,1028,1273,1809,22,1565,1073]),
  ([(29,false),(233,false),(9,false),(45,false)],[1800,1769,1813,1332,327,1562,1659,1412,507,624,1656,1365,1661,1658,1286,1042,416,981,592,757,755,1563,506,1015,22,1141,988,25,1150,1151,1152,1149,761,1140,1285,5,30,1139]),
  ([(35,true),(233,false),(9,false),(45,false)],[1769,1800,1286,1814,1018,1813,1332,327,1562,1656,1649,1652,819,416,823,421,415,414,412,1119,925,624,589,507,373,1809,1565,1120,22,1019,1563,540,1318,825]),
  ([(233,false),(9,false),(45,false)],[1800,1769,1813,1332,327,1562,624,507,1656,1815,527,1115,22]),
  ([(9,false),(45,false)],[1800,1769,1813,1332,1119,925,373,327,415,823,1286,416,1562,819,1816,1567,363,1030,1291,1563,1651,1648,675,540,1318,1532]),
  ([(225,false),(50,false),(45,false)],[1769,1813,363,1563,811,626,590,344,1291,365,1197,1817,1271,1613,1657,1583,1382,26,1195]),
  ([(2,false),(8,false),(50,false),(45,false)],[1800,1769,1813,363,1563,719,595,602,680,1332,1818,1562,1291,365,1197,1195,1222,603,26,678,677,679,661,1709,30]),
  ([(224,true),(50,false),(45,false)],[1800,1769,1813,1332,1818,1562,363,1563,811,626,590,344,1291,365,1197,1817,1271,981,1561,719,595,602,1218,1819,1382,383,1595,1596,611,1412,26,436,658,25]),
  ([(50,false),(45,false)],[1800,1769,1817,1271,1813,1332,363,1197,365,1291,1563,590,811,1818,1562,568,1820,1632,1572,26,1560,1195]),
  ([(232,false),(45,false)],[1769,1800,1821,1567,1813,1332,1656,1697,1594,1631,1708,1707,1321,1562,1351]),
  ([(17,false),(2,false),(8,false),(13,false),(237,true),(45,false)],[721,719,1822,624,507,1234,1222,1223,686,595,600,598,602,1,6,640,650,22,976,651,945,26]),
  ([(13,false),(237,true),(223,true),(224,true),(45,false)],[1822,1817,1271,1813,624,507,401,571,618,931,1561,1382,719,1823,1563,506,1207,22,660]),
  ([(18,false),(10,true),(225,false),(223,true),(224,true),(45,false)],[1769,1821,1567,1660,1652,1822,1817,624,507,450,494,506,1561,1414,22,719,1752,333,489,1207,1083,1202,946,1542,1281,1280,28]),
  ([(10,true),(237,true),(223,true),(224,true),(45,false)],[1800,1769,1821,1567,1813,1332,1824,1562,1658,1412,507,624,1822,1365,1817,1271,981,1825,1563,590,626,811,1561,1382,719,1366,797,595,25,602,1218]),
  ([(237,true),(223,true),(224,true),(45,false)],[1800,1769,507,624,1822,1365,1821,1567,1817,1271,1813,1332,1119,981,589,1412,1824,1562,1652,1649,1658,1826,344,490,854,855,914,974,1032,1563,506,1080,22,727,1033,25,1547,999,1560,501,502,1055,1565,495,1809]),
  ([(18,false),(2,false),(25,false),(13,false),(45,false)],[1822,624,507,506,1207,22,660]),
  ([(223,true),(224,true),(45,false)],[1769,1800,1822,1821,1567,1817,1813,1332,624,507,1827,1659,1710,1811,1321,1562,1561,618,719,1752,721,1828,1563,595,1234,1222,1223,686,600,602,598,604,1,6,640,650,661,22,660,662,663,922,923,30]),
  ([(17,false),(224,true),(45,false)],[1800,1769,1813,1332,1821,1567,1829,1584,1321,1817,1811,1561,719,1599,1412,1562,1598,507,624,1822,1365,981,595,1823,602,383,1218,611,25,727,436,943,22,945,358,26]),
  ([(224,true),(45,false)],[1769,1800,507,624,1822,1365,1821,1567,1817,1813,1332,981,1829,1584,1599,1597,1598,1600,1811,1321,1562,1412,1561,399,697,687,719,1830,1563,506,1080,1828,22,383,720,727,660,388,25,922,923,700,1225,703,1568,561,387,1269,707,698,26,639,582,30]),
  ([(18,false),(45,false)],[1800,1769,1821,1567,1831,1573,1813,1332,1614,1562,571,618,1817,1271,568,1560,497,1211,1627,1822,1119,624,589,507,506,1828,22,660,641,469,495,496,1565]),
  ([(45,false)],[1769,1800,507,624,981,1813,1332,1817,1271,1821,1567,1822,1365,1831,1614,1573,1634,1633,1562,1412,568,571,618,1560,1366,1832,1563,1823,686,601,599,1218,593,25,594]),
  ([(47,true),(29,true),(2,false),(17,false),(13,false),(232,true)],[1833,1769,1212,1215,537,567,354,341,931,401,340,327,22,1317,357,628,660,1566,1567,332,1224,1630,1704,1693,1367,1561]),
  ([(47,false),(2,false),(17,false),(13,false)],[1833,1769,577,341,931,401,340,327,326,356,526,1566,1567,1630,1696,1705,1693,1561,1368]),
  ([(2,false),(17,false),(13,false),(232,true)],[1833,1769,577,605,354,341,340,327,1212,1215,537,567,1835,22,1317,1834,357,628,660,1566,602,1567,1654,1630,1805]),
  ([(29,false),(47,true),(17,false),(13,false),(232,true)],[1833,1769,568,571,618,1711,1836,1560,577,605,354,931,401,327,602,352,1561,22,1573,357,1567]),
  ([(224,false),(223,false),(17,false),(232,true)],[1769,1573,1571,1567,1715]),
  ([(50,false),(47,true),(17,false),(13,false),(232,true)],[1769,1837,595,401,327,931,568,571,618,1711,1836,1560,1838,1561,330,328,354,1211,357,1715,941,22,1591,567,566,765,1565,370])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  ([(47,true),(17,false),(13,false),(232,true)],[1769,1833,1836,401,327,931,568,571,618,1711,1560,1838,1561,383,611,354,341,340,1317,1839,1567,1593,1599,1598,1566,1412,975,738,610,22,531,535,25]),
  ([(17,false),(13,false),(232,true)],[1833,1769,618,1711,571,568,340,341,1836,1560,1840,326,356,526,1567,1566,1593]),
  ([(223,false),(233,false),(13,false),(232,true)],[1769,1833,1841,340,1587,1593,1563,360,406,506,704,1566,1317]),
  ([(43,false),(47,true),(232,true)],[928,1317]),
  ([(30,false),(8,false),(99,true),(94,true),(34,false),(239,true),(42,false),(2,false),(13,false)],[1216,441,386,1261,1260,934,1259,936,27]),
  ([(42,false),(46,true),(47,true),(233,false),(13,false),(232,true)],[1769,568,571,618,1711,1842,1560,497,1841,931,1211,401,327,360,587,782,628,1563,22,1620,1667,1679,350,567,566,1051,978,1561,328,441,1844,1565,602,605,603,717,1221,1213,576,2,716]),
  ([(46,true),(47,true),(231,true),(233,false),(13,false),(232,true)],[1833,1843,340,1845,1566,1247,907,22,660]),
  ([(47,true),(231,true),(233,false),(13,false),(232,true)],[1833,340,1843,1846,623,929,1566]),
  ([(29,false),(8,false),(230,true),(41,false),(47,false),(2,false),(13,false)],[441,529,405,987,527,581,329,325,602,20,603,1221,1213,576,650,937,7]),
  ([(231,true),(233,false),(13,false),(232,true)],[1833,1769,568,571,618,1711,1842,1560,497,1841,931,581,1211,401,340,329,327,1847,326,506,526,527,987,345,346,1563,1566,1620,1670,1667,405,522,529,620,1561,328,1848,1565,336,483,20]),
  ([(233,false),(13,false),(232,true)],[1769,1841,931,618,1711,571,568,401,327,1842,1560,1849,1630,1703,1704,1672,1561,1563,1080,480,1364]),
  ([(37,false),(25,true),(29,true),(22,true),(23,true),(229,true),(26,true),(24,true)],[483,499,619,1565]),
  ([(34,true),(29,true),(13,false),(232,true)],[1833,1769,401,327,931,1841,1850,1567,363,1563,926,927,340,1290,1566,1618,1561,330,328,1668,1665,941,1031,1030,357,356,581,1211,329,567,22,1002,621,1851,20,336,403,407,1565]),
  ([(127,false),(81,false),(2,false),(50,false)],[603,676]),
  ([(13,false),(232,true)],[1833,1769,327,340,401,568,571,1711,618,931,1841,1850,1567,363,1197,365,926,927,991,1290,1563,1566,1640,1618,1585,1674,1673,1561,1560,1412,26,924,1853,602,1852,1419,930,535,531,1170,25]),
  ([(231,false),(34,true),(50,false),(8,false),(29,true),(232,true)],[1800,1769,1854,991,1562,1031,1030,363,357,356,1712,402,330,328,1650,1640,1647,1563,354,595,675,540,22,841,766,765,1565,407,486,1318]),
  ([(34,true),(50,false),(8,false),(29,true),(232,true)],[1800,1833,1769,1854,991,1562,1290,1031,1030,927,926,363,1712,402,330,328,1855,1715,1566,1563,452,528,837,970,1163,1639,1638,20,1851]),
  ([(50,false),(8,false),(29,true),(232,true)],[1800,1833,1769,1712,330,328,1854,363,926,927,991,1290,1562,1856,333,375,1023,1566,1640,1647,1563,1851,537]),
  ([(34,false),(233,false),(24,true),(22,true),(23,true),(29,true),(13,true)],[1800,1769,333,338,370,375,1043,1562,1642,1649,1851,1565,537,484,1563]),
  ([(18,false),(231,true),(232,true)],[1833,360,406,506,508,1843,1566]),
  ([(42,false),(226,true),(8,false),(29,true),(232,true)],[1800,1769,1857,1567,1854,1332,1562,1654,1859,1563,595,354,1649,1712,330,328,526,587,782,738,22,766,765,1565]),
  ([(226,true),(8,false),(29,true),(232,true)],[1800,1769,1833,1857,1567,1854,1332,1562,1654,1859,1563,341,342,354,1860,1566,326,1317]),
  ([(8,false),(29,true),(232,true)],[1769,1800,1833,1854,328,330,402,1712,1857,1567,1858,1861,1672,1642,1670,1667,1562,993,1028,1029,1041,1053,1273,1843,1566,413,452,837,970,971,1759,1565,20,331]),
  ([(225,true),(40,false),(226,false),(8,true),(13,true)],[1800,1769,973,909,1811,1562,1561,991,1620,1567]),
  ([(22,true),(26,true),(23,true),(36,true),(35,true),(229,true),(230,true),(40,false),(29,true)],[1023,971,970,837,532,528,452,413,1759,1565,20,1166]),
  ([(40,false),(226,false),(8,true),(29,true),(13,true)],[1769,909,969,973,1271,1863,1642,1610,1580,1639,1638,1567,1561,1030,1031,1044,1167,1169,1864,497,501,1560]),
  ([(42,false),(226,false),(13,true)],[1800,1769,927,1029,1567,1562,1642]),
  ([(43,false),(232,true)],[326,928,1317])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  ([(41,false),(226,false),(232,true)],[1800,1769,1854,1041,1290,1562,1567,1642]),
  ([(226,false),(29,true),(232,true)],[1833,1769,1800,1862,1867,1854,1865,1866,1868,1566,1672,1640,1567,1562,991]),
  ([(231,false),(29,true),(232,true)],[1800,1769,1854,1869,1332,1562,1862,1647,1654,1612,1650,1567,356,357,363,1030,1031,1563,344,354,626,595,675,22,1561,1414,841,848,1175,541,823,1329,20]),
  ([(42,false),(29,true),(232,true)],[1769,1800,1869,1870,1859,1563,344,626,1862,1854,1332,1562,1715,1567,1614,1561,823,1414,1649,1652,595,354,523,524,526,587,782,738,22,841,848,541,1329,20]),
  ([(29,true),(232,true)],[1833,1867,1869,1870,1859,1563,341,1871,342,1566]),
  ([(17,false),(231,true),(232,true)],[1833,1800,1769,1872,339,325,1867,1854,341,342,344,347,354,590,626,811,1715,592,379,1566,1562,1567,489,523,524,526,975,738,1652,1614,1658,1584,1659,22,1412,531,535,841,1276,20,1382,757,1713,1035,25]),
  ([(36,false),(46,true),(47,true),(231,true),(232,true)],[1833,1769,1800,1854,1859,1873,1563,1866,1867,1868,1566,1872,966,1031,22,1567,1587,1642,1562,1863,989,602,1752,1111]),
  ([(230,false),(226,false),(13,true)],[1769,1800,1670,1639,1567,1562,991]),
  ([(35,false),(226,false),(13,true)],[1800,1769,1028,1030,1562,1567,1642]),
  ([(231,true),(232,true)],[1833,1769,1800,1872,339,325,1867,1854,1859,1873,1563,1866,1868,1566,452,528,837,1023,1875,1876,20,1031,1567,1642,1562,987,1874,992]),
  ([(233,false),(232,true)],[1769,1800,1877,1854,1672,1654,1332,1562]),
  ([(232,true)],[1800,1769,1854,1872,1877,1878,1567,356,357,363,1197,365,991,1562,1640,1582,1655,1612,1563,26,344,354,590,626,811,712,22,757,1276,1382]),
  ([(225,false)],[1879,1769,1833,1641,1653,1656,1567,363,926,927,1563,341,342,1566]),
  ([(11,false)],[1880,1811]),
  ([(15,false)],[1879,1769,991,1332,1567,1675]),
  ([(13,true)],[1882,1880,1800,1562]),
  ([(40,false)],[1882,1880,1289]),
  ([(10,false)],[1882,1880,1321]),
  ([(33,false)],[1882,1880,1421]),
  ([(9,false)],[1883,327]),
  ([(24,false)],[1883,1211]),
  ([(4,false)],[1883,568]),
  ([(5,false)],[1883,571]),
  ([(32,false)],[1883,581]),
  ([(3,false)],[1883,1711]),
  ([(6,false)],[1883,618]),
  ([(233,false)],[1769,1879,1883,1833,1885,1884,1675,1697,1594,1701,1631,1708,1706,1707,1716]),
  ([(50,true)],[1894,1567])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  ([(18,false)],[1895,363]),
  ([(80,false)],[1895,1197]),
  ([(79,false)],[1895,365]),
  ([(43,false)],[1895,926]),
  ([(42,false)],[1895,927]),
  ([(35,false)],[1895,1030]),
  ([(36,false)],[1895,1031]),
  ([(26,false)],[1895,1883,941]),
  ([(17,false)],[1900,1899,1833,1884,1879,1769,1889,1890,1893,1892,1885,1887,1881,1897,1898,1902,1886,1901,1891,1903,1888,1883,1895,341,577,1566,605,1592,1629,1695,1702,1692,1560,1561,26,497,441,1212,328,602,378,1215,595,20,1334,337,1565,958,959,692]),
  ([(226,true)],[1904,1896,1563]),
  ([(230,false)],[1905,1769,1879,1669]),
  ([(223,false)],[1905,1879,1769,1586]),
  ([(229,false)],[1905,1879,1769,1666]),
  ([(231,false)],[1905,1879,1769,1671]),
  ([(237,false)],[1905,1879,1769,1676]),
  ([(224,false)],[1905,1879,1769,1619]),
  ([(2,true)],[1907,1892,1893,1890,1889,1560]),
  ([(41,true)],[1909,1884,1833,1899,1900,1566]),
  ([(81,true)],[1910,1898,1897,26]),
  ([(8,true)],[1911,1881,1887,1885,1561]),
  ([(22,false)],[1912,497]),
  ([(127,false)],[1912,1914,1895,1853]),
  ([(39,false)],[1913,405]),
  ([(34,false)],[1913,529]),
  ([(25,false)],[1913,620]),
  ([(23,false)],[1915,328]),
  ([(29,false)],[1915,1917,602]),
  ([(38,false)],[1917,1883,578])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  ([(37,true)],[1918,1891,1919,1901,1906,1886,1902,1923,20]),
  ([],[1924,1920,1922,1903,1921,1916,1908,1888,1851])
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
end FLTrial.K9RefinedL000000001
namespace FLTrial.K9RefinedL000000001
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,4,5,6,7,8,9,10] [⟨127,-2⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨155,-2⟩],
  .ray [0,2,4,5,6,7,8,10,11] [⟨127,-2⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,5,6,7,8,9,10,11] [⟨180,-1⟩,⟨128,-2⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,3,4,5,7,8,9,10,11] [⟨161,-1⟩,⟨162,-1⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨181,-1⟩],
  .ray [0,3,5,6,7,8,9,10,11] [⟨186,-1⟩,⟨142,-3⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨181,-1⟩],
  .ray [0,2,4,5,6,7,8,9,12] [⟨127,-2⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨201,-2⟩],
  .ray [0,2,4,5,6,7,8,11,12] [⟨127,-2⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨202,-1⟩,⟨201,-2⟩],
  .ray [0,2,6,7,8,9,10,11,12] [⟨140,-2⟩,⟨205,-1⟩,⟨129,-2⟩,⟨203,-1⟩,⟨204,-2⟩,⟨202,-1⟩,⟨201,-2⟩],
  .ray [0,3,4,5,7,8,9,10,12] [⟨161,-1⟩,⟨162,-1⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨206,-3⟩],
  .ray [0,3,5,6,7,8,9,11,12] [⟨186,-1⟩,⟨142,-3⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨207,-1⟩,⟨206,-3⟩],
  .ray [0,3,6,7,8,9,10,11,12] [⟨127,-3⟩,⟨209,-1⟩,⟨210,-1⟩,⟨144,-3⟩,⟨208,-1⟩,⟨207,-1⟩,⟨206,-3⟩],
  .ray [0,4,6,7,8,9,10,11,12] [⟨141,-2⟩,⟨215,-1⟩,⟨163,-4⟩,⟨213,-1⟩,⟨214,-2⟩,⟨212,-1⟩,⟨211,-4⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,2,4,5]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,2,5,10],
  .capacity [0,1,3,5,10],
  .capacity [0,1,4,5,8],
  .capacity [0,1,4,5,9],
  .capacity [0,1,4,5,10],
  .capacity [0,1,4,5,14],
  .capacity [0,1,4,5,20],
  .capacity [0,1,5,6,10],
  .capacity [0,1,5,7,10],
  .capacity [0,1,5,8,10],
  .capacity [0,1,5,9,10],
  .capacity [0,1,5,10,13],
  .capacity [0,1,5,10,14],
  .capacity [0,1,5,10,16],
  .capacity [0,1,5,10,17],
  .capacity [0,1,5,10,20]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,2,3,4,5],
  .capacity [0,2,3,5,10],
  .capacity [0,2,4,5,8],
  .capacity [0,2,4,5,9],
  .capacity [0,2,4,5,10],
  .capacity [0,2,5,6,10],
  .capacity [0,2,5,7,10],
  .capacity [0,2,5,8,10],
  .capacity [0,2,5,9,10],
  .capacity [0,2,5,10,11],
  .capacity [0,2,5,10,14],
  .capacity [0,2,5,10,20],
  .capacity [0,3,4,5,8],
  .capacity [0,3,4,5,9],
  .capacity [0,3,4,5,10],
  .capacity [0,3,4,5,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,3,5,7,10],
  .capacity [0,3,5,8,10],
  .capacity [0,3,5,9,10],
  .capacity [0,3,5,10,11],
  .capacity [0,3,5,10,14],
  .capacity [0,3,5,10,19],
  .capacity [0,3,5,10,20],
  .capacity [0,4,5,6,8],
  .capacity [0,4,5,7,9],
  .capacity [0,4,5,7,10],
  .capacity [0,4,5,8,9],
  .capacity [0,4,5,8,10],
  .capacity [0,4,5,8,19],
  .capacity [0,4,5,8,20],
  .capacity [0,4,5,9,10],
  .capacity [0,4,5,9,11]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,4,5,9,13],
  .capacity [0,4,5,9,14],
  .capacity [0,4,5,10,11],
  .capacity [0,4,5,10,13],
  .capacity [0,4,5,10,14],
  .capacity [0,4,5,10,19],
  .capacity [0,4,5,10,20],
  .capacity [0,4,5,14,20],
  .capacity [0,4,9,19,20],
  .capacity [0,5,6,8,10],
  .capacity [0,5,7,8,10],
  .capacity [0,5,7,9,10],
  .capacity [0,5,8,9,10],
  .capacity [0,5,9,10,11],
  .capacity [0,5,9,10,13],
  .capacity [0,5,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,5,10,11,13],
  .capacity [0,5,10,11,14],
  .capacity [0,5,10,13,20],
  .capacity [1,2,3,4,5],
  .capacity [1,2,3,5,10],
  .capacity [1,2,4,5,8],
  .capacity [1,2,4,5,9],
  .capacity [1,2,4,5,10],
  .capacity [1,2,4,5,14],
  .capacity [1,2,5,6,10],
  .capacity [1,2,5,7,10],
  .capacity [1,2,5,8,10],
  .capacity [1,2,5,9,10],
  .capacity [1,2,5,10,14],
  .capacity [1,2,5,10,17],
  .capacity [1,2,5,10,18]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,2,5,10,19],
  .capacity [1,2,5,10,20],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,10],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,20],
  .capacity [1,3,5,6,10],
  .capacity [1,3,5,7,10],
  .capacity [1,3,5,8,10],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,10,11],
  .capacity [1,3,5,10,13],
  .capacity [1,3,5,10,14],
  .capacity [1,3,5,10,18],
  .capacity [1,3,5,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,3,5,14,20],
  .capacity [1,4,5,6,10],
  .capacity [1,4,5,7,10],
  .capacity [1,4,5,7,14],
  .capacity [1,4,5,8,9],
  .capacity [1,4,5,8,10],
  .capacity [1,4,5,8,20],
  .capacity [1,4,5,9,10],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,10,13],
  .capacity [1,4,5,10,14],
  .capacity [1,4,5,10,17],
  .capacity [1,4,5,10,19],
  .capacity [1,4,5,10,20],
  .capacity [1,4,5,14,19],
  .capacity [1,4,5,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,5,6,10,19],
  .capacity [1,5,6,10,20],
  .capacity [1,5,7,9,10],
  .capacity [1,5,8,9,10],
  .capacity [1,5,8,19,20],
  .capacity [1,5,9,10,19],
  .capacity [1,5,10,13,17],
  .capacity [2,3,4,5,6],
  .capacity [2,3,4,5,7],
  .capacity [2,3,4,5,8],
  .capacity [2,3,4,5,9],
  .capacity [2,3,4,5,10],
  .capacity [2,3,4,5,14],
  .capacity [2,3,4,5,19],
  .capacity [2,3,4,5,20],
  .capacity [2,3,5,6,10]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [2,3,5,7,10],
  .capacity [2,3,5,8,10],
  .capacity [2,3,5,9,10],
  .capacity [2,3,5,10,14],
  .capacity [2,3,5,10,17],
  .capacity [2,3,5,10,19],
  .capacity [2,3,5,10,20],
  .capacity [2,4,5,6,8],
  .capacity [2,4,5,6,9],
  .capacity [2,4,5,6,10],
  .capacity [2,4,5,6,14],
  .capacity [2,4,5,7,8],
  .capacity [2,4,5,7,9],
  .capacity [2,4,5,7,10],
  .capacity [2,4,5,7,14],
  .capacity [2,4,5,8,9]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,4,5,8,10],
  .capacity [2,4,5,8,14],
  .capacity [2,4,5,8,19],
  .capacity [2,4,5,8,20],
  .capacity [2,4,5,9,10],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,9,19],
  .capacity [2,4,5,9,20],
  .capacity [2,4,5,10,11],
  .capacity [2,4,5,10,13],
  .capacity [2,4,5,10,14],
  .capacity [2,4,5,10,17],
  .capacity [2,4,5,10,19],
  .capacity [2,4,5,10,20],
  .capacity [2,4,5,14,19],
  .capacity [2,4,5,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,5,6,7,10],
  .capacity [2,5,6,8,10],
  .capacity [2,5,6,9,10],
  .capacity [2,5,6,10,13],
  .capacity [2,5,6,10,14],
  .capacity [2,5,6,10,17],
  .capacity [2,5,6,10,19],
  .capacity [2,5,7,8,10],
  .capacity [2,5,7,9,10],
  .capacity [2,5,7,10,11],
  .capacity [2,5,7,10,13],
  .capacity [2,5,7,10,14],
  .capacity [2,5,7,10,20],
  .capacity [2,5,7,19,20],
  .capacity [2,5,8,9,10],
  .capacity [2,5,8,10,11]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [2,5,8,10,13],
  .capacity [2,5,8,10,14],
  .capacity [2,5,8,10,20],
  .capacity [2,5,9,10,14],
  .capacity [2,5,9,10,17],
  .capacity [2,5,9,10,19],
  .capacity [2,5,9,10,20],
  .capacity [2,5,10,13,17],
  .capacity [2,5,10,13,20],
  .capacity [2,5,10,14,20],
  .capacity [3,4,5,6,8],
  .capacity [3,4,5,6,9],
  .capacity [3,4,5,6,10],
  .capacity [3,4,5,6,14],
  .capacity [3,4,5,6,20],
  .capacity [3,4,5,7,8]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [3,4,5,7,9],
  .capacity [3,4,5,7,10],
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,8,9],
  .capacity [3,4,5,8,10],
  .capacity [3,4,5,8,13],
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,20],
  .capacity [3,4,5,9,10],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,20],
  .capacity [3,4,5,10,13],
  .capacity [3,4,5,10,14],
  .capacity [3,4,5,10,16],
  .capacity [3,4,5,10,17],
  .capacity [3,4,5,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [3,4,5,10,20],
  .capacity [3,4,5,14,16],
  .capacity [3,4,5,14,19],
  .capacity [3,5,6,7,10],
  .capacity [3,5,6,8,10],
  .capacity [3,5,6,9,10],
  .capacity [3,5,6,10,13],
  .capacity [3,5,6,10,14],
  .capacity [3,5,7,8,10],
  .capacity [3,5,7,9,10],
  .capacity [3,5,7,10,13],
  .capacity [3,5,7,10,14],
  .capacity [3,5,7,10,17],
  .capacity [3,5,7,10,19],
  .capacity [3,5,7,14,20],
  .capacity [3,5,8,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource15 : source15.all checkSource = true := by decide +kernel
noncomputable def source16 : List Source := [
  .capacity [3,5,8,10,13],
  .capacity [3,5,8,10,14],
  .capacity [3,5,8,10,17],
  .capacity [3,5,8,10,19],
  .capacity [3,5,8,10,20],
  .capacity [3,5,9,10,13],
  .capacity [3,5,9,10,14],
  .capacity [3,5,9,10,17],
  .capacity [3,5,9,10,19],
  .capacity [3,5,9,10,20],
  .capacity [3,5,10,13,17],
  .capacity [3,5,10,13,19],
  .capacity [3,5,10,17,20],
  .capacity [4,5,6,7,10],
  .capacity [4,5,6,8,9],
  .capacity [4,5,6,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource16 : source16.all checkSource = true := by decide +kernel
noncomputable def source17 : List Source := [
  .capacity [4,5,6,9,10],
  .capacity [4,5,6,10,14],
  .capacity [4,5,6,10,20],
  .capacity [4,5,7,8,9],
  .capacity [4,5,7,8,10],
  .capacity [4,5,7,9,10],
  .capacity [4,5,7,9,19],
  .capacity [4,5,7,10,13],
  .capacity [4,5,7,10,14],
  .capacity [4,5,7,10,19],
  .capacity [4,5,7,10,20],
  .capacity [4,5,8,9,10],
  .capacity [4,5,8,9,14],
  .capacity [4,5,8,9,17],
  .capacity [4,5,8,10,13],
  .capacity [4,5,8,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource17 : source17.all checkSource = true := by decide +kernel
noncomputable def source18 : List Source := [
  .capacity [4,5,8,10,17],
  .capacity [4,5,8,10,19],
  .capacity [4,5,8,14,19],
  .capacity [4,5,8,14,20],
  .capacity [4,5,9,10,11],
  .capacity [4,5,9,10,13],
  .capacity [4,5,9,10,14],
  .capacity [4,5,9,10,17],
  .capacity [4,5,9,13,20],
  .capacity [4,5,9,14,19],
  .capacity [4,5,9,14,20],
  .capacity [4,5,10,13,17],
  .capacity [4,5,10,13,19],
  .capacity [4,5,10,14,19],
  .capacity [4,5,10,14,20],
  .capacity [4,5,10,17,20]
]
set_option maxHeartbeats 0 in
theorem oksource18 : source18.all checkSource = true := by decide +kernel
noncomputable def source19 : List Source := [
  .capacity [4,9,14,19,20],
  .capacity [5,6,8,9,10],
  .capacity [5,6,8,10,19],
  .capacity [5,7,8,9,10],
  .capacity [5,7,9,10,13],
  .capacity [5,8,9,10,19],
  .capacity [5,9,10,14,20],
  .capacity [5,10,14,19,20]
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
noncomputable def units : List Lit := [(1,false),(7,false),(12,false),(19,false),(16,false),(21,false),(28,false),(51,false),(71,true)]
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

end FLTrial.K9RefinedL000000001

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL000000001_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000001_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000001_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000001_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000001_16 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 16 = true ↔ a 1 + a 5 = a 6 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(5,1),(6,-1)] (by decide) ⟨16,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000001_21 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 21 = true ↔ a 1 + a 7 = a 8 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(7,1),(8,-1)] (by decide) ⟨21,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000001_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000001_51 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 51 = true ↔ a 1 + a 8 = a 2 + a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(7,-1),(8,1)] (by decide) ⟨51,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000001_71 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 71 = true ↔ a 2 + a 6 = a 3 + a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000001.rows 222 a h0
    (flagAssign a 9 222) [(2,1),(3,-1),(5,-1),(6,1)] (by decide) ⟨71,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL000000001 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ ¬ (a 1 + a 4 = a 2 + a 3) ∧ ¬ (a 1 + a 8 = a 2 + a 7) ∧ a 2 + a 6 = a 3 + a 5)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hb
  apply FLTrial.K9RefinedL000000001.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,false), (19,false), (16,false), (21,false), (28,false), (51,false), (71,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL000000001_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL000000001_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL000000001_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL000000001_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL000000001_16 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c5 ((br_K9RefinedL000000001_21 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c6 ((br_K9RefinedL000000001_28 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c7 ((br_K9RefinedL000000001_51 a h0).1 h))
  · exact (br_K9RefinedL000000001_71 a h0).2 c8

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1.H2 := FLTrial.Step.S9_K9RefinedL000000001
