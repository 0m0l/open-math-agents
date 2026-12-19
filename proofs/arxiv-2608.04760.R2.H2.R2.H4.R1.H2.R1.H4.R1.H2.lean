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
namespace FLTrial.K9L1001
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
  scl [-127,-128,-138,-151,-150,-149,-148],
  scl [-141,-160,-159,-158,-157,-176,-175],
  scl [-141,-160,-159,-158,-157,-176,-201],
  scl [-127,-128,-179,-178,-177,-202,-201],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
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
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105]
]
noncomputable def baseTableC1 : List Clause := [
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-224,-225,-226,-228,-229],
  scl [-224,-225,-226,-228,-230],
  scl [-224,-225,-226,-228,-231],
  scl [-224,-225,-226,-228,-232],
  scl [-224,-225,-226,-228,-233],
  scl [-224,-225,-226,-228,-237],
  scl [-224,-225,-226,-228,-241],
  scl [-224,-225,-226,-229,-230],
  scl [-224,-225,-226,-229,-233],
  scl [-224,-225,-226,-229,-240],
  scl [-224,-225,-226,-229,-242],
  scl [-224,-225,-226,-230,-231],
  scl [-224,-225,-226,-230,-233],
  scl [-224,-225,-226,-230,-240],
  scl [-224,-225,-226,-230,-243],
  scl [-224,-225,-226,-231,-233],
  scl [-224,-225,-226,-231,-235]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-224,-225,-226,-231,-240],
  scl [-224,-225,-226,-231,-242],
  scl [-224,-225,-226,-232,-233],
  scl [-224,-225,-226,-233,-237],
  scl [-224,-225,-226,-233,-239],
  scl [-224,-225,-226,-233,-240],
  scl [-224,-225,-226,-233,-242],
  scl [-224,-225,-226,-240,-242],
  scl [-224,-225,-226,-242,-243],
  scl [-224,-225,-228,-229,-230],
  scl [-224,-225,-228,-229,-232],
  scl [-224,-225,-228,-229,-233],
  scl [-224,-225,-228,-229,-237],
  scl [-224,-225,-228,-229,-238],
  scl [-224,-225,-228,-229,-240],
  scl [-224,-225,-228,-229,-241],
  scl [-224,-225,-228,-230,-232],
  scl [-224,-225,-228,-230,-233],
  scl [-224,-225,-228,-230,-234],
  scl [-224,-225,-228,-230,-237]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-224,-225,-228,-230,-238],
  scl [-224,-225,-228,-230,-240],
  scl [-224,-225,-228,-230,-241],
  scl [-224,-225,-228,-230,-242],
  scl [-224,-225,-228,-231,-232],
  scl [-224,-225,-228,-231,-237],
  scl [-224,-225,-228,-232,-233],
  scl [-224,-225,-228,-232,-237],
  scl [-224,-225,-228,-232,-238],
  scl [-224,-225,-228,-232,-239],
  scl [-224,-225,-228,-232,-240],
  scl [-224,-225,-228,-232,-243],
  scl [-224,-225,-228,-233,-237],
  scl [-224,-225,-228,-233,-240],
  scl [-224,-225,-228,-233,-242],
  scl [-224,-225,-228,-233,-243],
  scl [-224,-225,-228,-237,-240],
  scl [-224,-225,-228,-237,-241],
  scl [-224,-225,-228,-237,-242],
  scl [-224,-225,-228,-237,-243]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-224,-225,-228,-241,-243],
  scl [-224,-225,-229,-230,-240],
  scl [-224,-225,-229,-232,-233],
  scl [-224,-225,-229,-233,-240],
  scl [-224,-225,-229,-239,-240],
  scl [-224,-225,-229,-242,-243],
  scl [-224,-225,-230,-232,-233],
  scl [-224,-225,-230,-233,-240],
  scl [-224,-225,-230,-234,-240],
  scl [-224,-225,-230,-239,-240],
  scl [-224,-225,-230,-240,-241],
  scl [-224,-225,-231,-232,-233],
  scl [-224,-225,-232,-233,-238],
  scl [-224,-225,-232,-233,-239],
  scl [-224,-225,-232,-233,-240],
  scl [-224,-225,-232,-242,-243],
  scl [-224,-225,-233,-239,-240],
  scl [-224,-225,-233,-240,-241],
  scl [-224,-225,-233,-240,-242],
  scl [-224,-225,-237,-242,-243]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-224,-225,-240,-242,-243],
  scl [-224,-225,-241,-242,-243],
  scl [-224,-226,-228,-229,-232],
  scl [-224,-226,-228,-229,-237],
  scl [-224,-226,-228,-230,-232],
  scl [-224,-226,-228,-230,-237],
  scl [-224,-226,-228,-231,-232],
  scl [-224,-226,-228,-231,-235],
  scl [-224,-226,-228,-231,-237],
  scl [-224,-226,-228,-232,-233],
  scl [-224,-226,-228,-232,-236],
  scl [-224,-226,-228,-232,-237],
  scl [-224,-226,-228,-232,-238],
  scl [-224,-226,-228,-232,-241],
  scl [-224,-226,-228,-233,-237],
  scl [-224,-226,-228,-237,-240],
  scl [-224,-226,-228,-242,-243],
  scl [-224,-226,-229,-231,-235],
  scl [-224,-226,-229,-232,-233],
  scl [-224,-226,-230,-232,-233]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-226,-231,-232,-233],
  scl [-224,-226,-231,-233,-235],
  scl [-224,-226,-231,-233,-242],
  scl [-224,-226,-231,-235,-240],
  scl [-224,-226,-232,-233,-235],
  scl [-224,-226,-232,-233,-237],
  scl [-224,-226,-232,-233,-239],
  scl [-224,-226,-232,-233,-240],
  scl [-224,-226,-232,-233,-241],
  scl [-224,-226,-232,-233,-242],
  scl [-224,-226,-240,-242,-243],
  scl [-224,-226,-241,-242,-243],
  scl [-225,-226,-228,-229,-232],
  scl [-225,-226,-228,-229,-237],
  scl [-225,-226,-228,-230,-231],
  scl [-225,-226,-228,-230,-232],
  scl [-225,-226,-228,-230,-233],
  scl [-225,-226,-228,-230,-234],
  scl [-225,-226,-228,-230,-237],
  scl [-225,-226,-228,-231,-232]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-225,-226,-228,-231,-233],
  scl [-225,-226,-228,-231,-235],
  scl [-225,-226,-228,-231,-237],
  scl [-225,-226,-228,-232,-233],
  scl [-225,-226,-228,-232,-234],
  scl [-225,-226,-228,-232,-235],
  scl [-225,-226,-228,-232,-237],
  scl [-225,-226,-228,-232,-238],
  scl [-225,-226,-228,-232,-242],
  scl [-225,-226,-228,-233,-237],
  scl [-225,-226,-228,-234,-237],
  scl [-225,-226,-228,-235,-237],
  scl [-225,-226,-228,-237,-238],
  scl [-225,-226,-228,-237,-240],
  scl [-225,-226,-229,-231,-233],
  scl [-225,-226,-229,-232,-233],
  scl [-225,-226,-229,-233,-240],
  scl [-225,-226,-230,-231,-233],
  scl [-225,-226,-230,-231,-240],
  scl [-225,-226,-230,-232,-233]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-225,-226,-230,-234,-240],
  scl [-225,-226,-230,-242,-243],
  scl [-225,-226,-231,-232,-233],
  scl [-225,-226,-231,-233,-235],
  scl [-225,-226,-231,-233,-237],
  scl [-225,-226,-231,-233,-240],
  scl [-225,-226,-231,-239,-240],
  scl [-225,-226,-231,-242,-243],
  scl [-225,-226,-232,-233,-234],
  scl [-225,-226,-232,-233,-235],
  scl [-225,-226,-232,-233,-237],
  scl [-225,-226,-232,-233,-240],
  scl [-225,-226,-232,-242,-243],
  scl [-225,-226,-233,-239,-240],
  scl [-225,-226,-233,-242,-243],
  scl [-225,-226,-237,-242,-243],
  scl [-225,-226,-240,-242,-243],
  scl [-225,-226,-241,-242,-243],
  scl [-225,-228,-229,-231,-232],
  scl [-225,-228,-229,-231,-237]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-225,-228,-229,-233,-237],
  scl [-225,-228,-229,-237,-241],
  scl [-225,-228,-230,-231,-232],
  scl [-225,-228,-230,-231,-237],
  scl [-225,-228,-230,-232,-233],
  scl [-225,-228,-230,-232,-234],
  scl [-225,-228,-230,-232,-237],
  scl [-225,-228,-230,-233,-234],
  scl [-225,-228,-230,-233,-237],
  scl [-225,-228,-230,-233,-240],
  scl [-225,-228,-230,-233,-243],
  scl [-225,-228,-230,-234,-237],
  scl [-225,-228,-230,-234,-240],
  scl [-225,-228,-230,-234,-241],
  scl [-225,-228,-230,-234,-243],
  scl [-225,-228,-230,-237,-243],
  scl [-225,-228,-230,-241,-243],
  scl [-225,-228,-230,-242,-243],
  scl [-225,-228,-231,-232,-233],
  scl [-225,-228,-231,-232,-237]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-225,-228,-231,-232,-243],
  scl [-225,-228,-231,-233,-237],
  scl [-225,-228,-231,-237,-240],
  scl [-225,-228,-231,-237,-243],
  scl [-225,-228,-232,-233,-234],
  scl [-225,-228,-232,-233,-237],
  scl [-225,-228,-232,-233,-241],
  scl [-225,-228,-232,-233,-242],
  scl [-225,-228,-232,-233,-243],
  scl [-225,-228,-232,-237,-243],
  scl [-225,-228,-232,-239,-242],
  scl [-225,-228,-233,-237,-241],
  scl [-225,-228,-233,-237,-243],
  scl [-225,-228,-237,-240,-243],
  scl [-225,-228,-241,-242,-243],
  scl [-225,-229,-231,-232,-233],
  scl [-225,-229,-232,-233,-240],
  scl [-225,-230,-231,-232,-233],
  scl [-225,-230,-232,-233,-234],
  scl [-225,-230,-232,-233,-240]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-225,-230,-232,-233,-242],
  scl [-225,-230,-233,-239,-240],
  scl [-225,-230,-234,-239,-240],
  scl [-225,-230,-239,-240,-242],
  scl [-225,-231,-232,-233,-240],
  scl [-225,-231,-232,-233,-242],
  scl [-225,-233,-241,-242,-243],
  scl [-225,-240,-241,-242,-243],
  scl [-226,-228,-229,-231,-232],
  scl [-226,-228,-229,-231,-235],
  scl [-226,-228,-229,-231,-237],
  scl [-226,-228,-229,-232,-233],
  scl [-226,-228,-229,-232,-237],
  scl [-226,-228,-229,-233,-237],
  scl [-226,-228,-230,-231,-232],
  scl [-226,-228,-230,-231,-237],
  scl [-226,-228,-230,-232,-233],
  scl [-226,-228,-230,-232,-235],
  scl [-226,-228,-230,-232,-237],
  scl [-226,-228,-230,-232,-239]
]
noncomputable def baseTableC12 : List Clause := [
  scl [-226,-228,-230,-233,-237],
  scl [-226,-228,-230,-233,-242],
  scl [-226,-228,-230,-235,-237],
  scl [-226,-228,-230,-237,-242],
  scl [-226,-228,-231,-232,-233],
  scl [-226,-228,-231,-232,-235],
  scl [-226,-228,-231,-232,-243],
  scl [-226,-228,-231,-233,-235],
  scl [-226,-228,-231,-233,-237],
  scl [-226,-228,-231,-233,-242],
  scl [-226,-228,-231,-235,-237],
  scl [-226,-228,-231,-235,-240],
  scl [-226,-228,-232,-233,-235],
  scl [-226,-228,-232,-233,-237],
  scl [-226,-228,-232,-233,-240],
  scl [-226,-228,-232,-233,-242],
  scl [-226,-228,-232,-237,-239],
  scl [-226,-228,-232,-239,-242],
  scl [-226,-228,-233,-235,-237],
  scl [-226,-228,-233,-237,-239]
]
noncomputable def baseTableC13 : List Clause := [
  scl [-226,-228,-233,-240,-243],
  scl [-226,-228,-241,-242,-243],
  scl [-226,-229,-230,-232,-233],
  scl [-226,-229,-231,-232,-233],
  scl [-226,-230,-231,-232,-233],
  scl [-226,-230,-232,-233,-235],
  scl [-226,-230,-232,-233,-239],
  scl [-226,-230,-232,-233,-240],
  scl [-226,-230,-232,-233,-242],
  scl [-226,-231,-232,-233,-240],
  scl [-226,-231,-232,-233,-242],
  scl [-226,-231,-233,-235,-240],
  scl [-226,-231,-233,-235,-242],
  scl [-226,-231,-235,-239,-240],
  scl [-226,-231,-235,-242,-243],
  scl [-226,-231,-237,-242,-243],
  scl [-226,-232,-237,-242,-243],
  scl [-226,-233,-241,-242,-243],
  scl [-226,-240,-241,-242,-243],
  scl [-228,-233,-237,-242,-243]
]
noncomputable def baseTableC14 : List Clause := [
  scl [1],
  scl [-7],
  scl [-12],
  scl [19]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12,baseTableC13,baseTableC14].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [2,1], ⟨0, 0, [(1,1),(2,-1)]⟩),
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [19,17], ⟨0, 0, [(17,-1),(19,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [-54,1,33,19], ⟨54, 1, [(1,-1),(19,1),(33,1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [-60,1,34], ⟨60, 1, [(1,1),(34,-1)]⟩),
  (scl [-55,1,34,21], ⟨55, 1, [(1,-1),(21,1),(34,1)]⟩),
  (scl [-91,1,37,23,19,16], ⟨91, 1, [(1,1),(16,-1),(19,-1),(23,1),(37,1)]⟩),
  (scl [-59,1,37,16], ⟨59, 1, [(1,1),(16,-1),(37,1)]⟩),
  (scl [-54,1,37,19,16], ⟨54, 1, [(1,-1),(16,1),(19,1),(37,-1)]⟩),
  (scl [37,25,19,16], ⟨0, 0, [(19,1),(25,-1),(37,-1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [-55,1,38,21,19], ⟨55, 1, [(1,-1),(19,1),(21,1),(38,-1)]⟩),
  (scl [-60,1,38,19], ⟨60, 1, [(1,1),(19,-1),(38,1)]⟩),
  (scl [-75,47,1], ⟨75, 1, [(1,1),(47,-1)]⟩),
  (scl [64,43,1,21,19], ⟨0, 0, [(43,1),(64,1)]⟩),
  (scl [128,45,1,19], ⟨0, 0, [(1,1),(19,1),(45,1),(128,-1)]⟩),
  (scl [128,-47,1,21,19], ⟨47, 1, [(1,1),(19,1),(21,1),(128,-1)]⟩),
  (scl [-69,40,1], ⟨69, 1, [(1,1),(40,-1)]⟩),
  (scl [19,14], ⟨0, 0, [(14,-1),(19,1)]⟩),
  (scl [115,128,1,32,19], ⟨0, 0, [(19,-1),(32,1),(115,-1)]⟩),
  (scl [128,120,1,32,21], ⟨0, 0, [(21,-1),(32,1),(120,-1)]⟩),
  (scl [-58,1,32], ⟨58, 1, [(1,1),(32,-1)]⟩),
  (scl [-71,1,16], ⟨71, 1, [(1,1),(16,-1)]⟩),
  (scl [-44,128,1,16], ⟨44, 1, [(1,-1),(16,-1),(128,1)]⟩),
  (scl [-12,128,1,37], ⟨12, 1, [(1,-1),(37,-1),(128,1)]⟩),
  (scl [50,48,19], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [129,47,1,21,19,9], ⟨0, 0, [(1,-1),(9,-1),(19,-1),(21,-1),(47,1),(129,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [127,44,13], ⟨0, 0, [(13,-1),(44,-1),(127,1)]⟩),
  (scl [23,8], ⟨0, 0, [(8,-1),(23,1)]⟩),
  (scl [49,37,19,8], ⟨0, 0, [(8,-1),(19,1),(37,-1),(49,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [22,8], ⟨0, 0, [(8,-1),(22,1)]⟩),
  (scl [36,27], ⟨0, 0, [(27,1),(36,-1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [39,25,8], ⟨0, 0, [(8,-1),(25,1),(39,1)]⟩),
  (scl [35,25,21,8], ⟨0, 0, [(8,-1),(21,1),(25,1),(35,-1)]⟩),
  (scl [38,25,19], ⟨0, 0, [(19,1),(25,-1),(38,-1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [36,26,8], ⟨0, 0, [(8,-1),(26,1),(36,1)]⟩),
  (scl [39,26,21], ⟨0, 0, [(21,1),(26,-1),(39,-1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [38,26,21,19], ⟨0, 0, [(19,1),(26,-1),(38,-1)]⟩),
  (scl [39,30,19,8], ⟨0, 0, [(8,-1),(19,1),(30,-1),(39,1)]⟩),
  (scl [35,30,21,19,8], ⟨0, 0, [(8,-1),(19,1),(21,1),(30,-1),(35,-1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [36,31,21,8], ⟨0, 0, [(8,-1),(21,1),(31,-1),(36,1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [35,31,21], ⟨0, 0, [(21,-1),(31,1),(35,1)]⟩),
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩),
  (scl [32,24,16], ⟨0, 0, [(24,-1),(32,1)]⟩),
  (scl [39,28,19,16,8], ⟨0, 0, [(8,-2),(16,1),(19,1),(28,-1),(39,1)]⟩),
  (scl [35,28,21,19,16,8], ⟨0, 0, [(8,-2),(16,1),(19,1),(21,1),(28,-1),(35,-1)]⟩),
  (scl [38,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(38,1)]⟩),
  (scl [16,9], ⟨0, 0, [(9,-1),(16,1)]⟩),
  (scl [72,1,19], ⟨0, 0, [(1,-1),(19,1),(72,1)]⟩),
  (scl [127,67,1,21,19], ⟨0, 0, [(1,-1),(19,1),(21,1),(67,1),(127,-1)]⟩),
  (scl [-65,40,1,19], ⟨65, 1, [(1,-1),(19,1),(40,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [75,-47,1], ⟨47, 1, [(1,1),(75,-1)]⟩),
  (scl [128,1,30,13], ⟨0, 0, [(1,1),(13,1),(30,1),(128,-1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [49,25,13], ⟨0, 0, [(13,1),(25,-1),(49,-1)]⟩),
  (scl [19,15], ⟨0, 0, [(15,-1),(19,1)]⟩),
  (scl [19,18], ⟨0, 0, [(18,-1),(19,1)]⟩),
  (scl [80,47,1,19], ⟨0, 0, [(1,1),(47,-1),(80,-1)]⟩),
  (scl [-67,48,1,16], ⟨67, 1, [(1,1),(16,-1),(48,1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [-70,41,1], ⟨70, 1, [(1,1),(41,-1)]⟩),
  (scl [-66,47,1,16], ⟨66, 1, [(1,-1),(16,1),(47,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [80,42,19,16], ⟨0, 0, [(16,1),(42,-1),(80,-1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [67,78,50], ⟨0, 0, [(50,1),(67,1),(78,-1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [58,29], ⟨0, 0, [(29,1),(58,-1)]⟩),
  (scl [13,8,-92], ⟨92, 1, [(8,1),(13,-1)]⟩),
  (scl [44,13,8,-28], ⟨28, 1, [(8,-1),(13,1),(44,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [51,-91,55,8], ⟨91, 1, [(8,1),(51,-1),(55,-1)]⟩),
  (scl [-85,55,8], ⟨85, 1, [(8,1),(55,-1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [70,25,8], ⟨0, 0, [(8,1),(25,-1),(70,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [54,39], ⟨0, 0, [(39,1),(54,1)]⟩),
  (scl [54,25], ⟨0, 0, [(25,-1),(54,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩),
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [62,69,28,8], ⟨0, 0, [(62,1),(69,-1)]⟩),
  (scl [60,1,25], ⟨0, 0, [(1,1),(25,-1),(60,-1)]⟩),
  (scl [22,9], ⟨0, 0, [(9,-1),(22,1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [23,9], ⟨0, 0, [(9,-1),(23,1)]⟩),
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [-49,25,9], ⟨49, 1, [(9,1),(25,-1)]⟩),
  (scl [59,9,-163], ⟨163, 1, [(9,1),(59,1)]⟩),
  (scl [24,9], ⟨0, 0, [(9,-1),(24,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [53,28,9], ⟨0, 0, [(9,-1),(53,1)]⟩),
  (scl [69,25,8], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩),
  (scl [81,102,37,8], ⟨0, 0, [(8,-1),(81,1),(102,1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [44,37,28,9,-161], ⟨161, 1, [(9,1),(28,1),(37,1),(44,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [39,24,8], ⟨0, 0, [(8,-1),(24,1),(39,1)]⟩),
  (scl [70,26,8], ⟨0, 0, [(8,1),(26,-1),(70,-1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [43,24,8], ⟨0, 0, [(8,-1),(24,1),(43,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [44,1,9,-144], ⟨144, 1, [(1,1),(9,1),(44,1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [51,104,1,28], ⟨0, 0, [(28,-1),(51,1),(104,-1)]⟩),
  (scl [116,51,1,8], ⟨0, 0, [(1,1),(8,-2),(51,1),(116,1)]⟩),
  (scl [51,117,1,8], ⟨0, 0, [(1,1),(8,-1),(51,1),(117,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [53,144,1,37,9], ⟨0, 0, [(1,1),(9,-2),(53,1)]⟩),
  (scl [62,1,9], ⟨0, 0, [(1,1),(9,-1),(62,-1)]⟩),
  (scl [163,1], ⟨0, 0, [(1,1),(163,-1)]⟩),
  (scl [42,39,21], ⟨0, 0, [(21,-1),(39,1),(42,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [32,30], ⟨0, 0, [(30,1),(32,1)]⟩),
  (scl [45,35,21], ⟨0, 0, [(21,1),(35,-1),(45,-1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [40,34,19], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [40,35,21,19], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [44,34,19], ⟨0, 0, [(19,1),(34,-1),(44,-1)]⟩),
  (scl [111,47,37], ⟨0, 0, [(37,1),(47,1),(111,1)]⟩),
  (scl [44,19,-41], ⟨41, 1, [(19,1),(44,-1)]⟩),
  (scl [-7,47,28,21,19], ⟨7, 1, [(19,1),(21,1),(28,-1),(47,-1)]⟩),
  (scl [49,44,19,-16], ⟨16, 1, [(19,1),(44,-1),(49,1)]⟩),
  (scl [-44,41,19], ⟨44, 1, [(19,1),(41,-1)]⟩),
  (scl [115,49,32], ⟨0, 0, [(32,1),(49,1),(115,-1)]⟩),
  (scl [44,25,19], ⟨0, 0, [(19,1),(25,-1),(44,-1)]⟩),
  (scl [40,26,21,19], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [40,25,19], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [47,21,19,-127], ⟨127, 1, [(19,1),(21,1),(47,-1)]⟩),
  (scl [32,23], ⟨0, 0, [(23,-1),(32,1)]⟩),
  (scl [65,44,19], ⟨0, 0, [(19,-1),(44,1),(65,1)]⟩),
  (scl [124,49,40,23,21,19], ⟨0, 0, [(21,-1),(40,1),(124,-1)]⟩),
  (scl [51,125,33], ⟨0, 0, [(33,1),(51,1),(125,-1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [51,125,37,16], ⟨0, 0, [(37,-1),(51,1),(125,-1)]⟩),
  (scl [54,-61,47,21,16], ⟨61, 1, [(16,1),(21,-1),(47,1),(54,-1)]⟩),
  (scl [51,120,32], ⟨0, 0, [(32,1),(51,1),(120,-1)]⟩),
  (scl [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [51,104,22], ⟨0, 0, [(22,1),(51,1),(104,-1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [51,59,33,23,16,123], ⟨0, 0, [(23,1),(51,1),(123,-1)]⟩),
  (scl [51,124,23,16], ⟨0, 0, [(23,1),(51,1),(124,-1)]⟩),
  (scl [-12,49,33,19,16], ⟨12, 1, [(16,-1),(19,1),(33,1),(49,1)]⟩),
  (scl [41,19,16,-127], ⟨127, 1, [(16,1),(19,1),(41,-1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [-7,41,28,19,16], ⟨7, 1, [(16,1),(19,1),(28,-1),(41,-1)]⟩),
  (scl [127,39,19,16], ⟨0, 0, [(19,1),(39,1),(127,-1)]⟩),
  (scl [57,81,19,16], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [81,41,21,19,16,-128], ⟨128, 1, [(16,1),(19,1),(21,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [128,81,34,21,19,16], ⟨0, 0, [(16,1),(19,1),(21,1),(34,-1),(81,1),(128,-1)]⟩),
  (scl [81,42,21,19,16,-139], ⟨139, 1, [(16,1),(19,1),(21,2),(42,-1),(81,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,21,19,16,-140], ⟨140, 1, [(16,1),(19,1),(21,1),(42,-1)]⟩),
  (scl [51,44,21,13], ⟨0, 0, [(13,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [-8,44,28,13], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩),
  (scl [24,13,-28], ⟨28, 1, [(13,1),(24,-1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [51,102,37,23], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [49,31,13], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [-62,1,13], ⟨62, 1, [(1,1),(13,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [94,49,1], ⟨0, 0, [(49,1),(94,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [127,102,1,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [105,21,8], ⟨0, 0, [(8,-1),(21,1),(105,1)]⟩),
  (scl [105,92,21,13], ⟨0, 0, [(13,-1),(21,1),(92,-1),(105,1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (scl [127,-8,29], ⟨8, 1, [(29,-1),(127,1)]⟩),
  (scl [51,103,1], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [127,1,-128], ⟨128, 1, [(1,1),(127,1)]⟩),
  (scl [127,1,8,-178], ⟨178, 1, [(1,1),(8,1),(127,1)]⟩),
  (scl [51,127,97,1,-101], ⟨101, 1, [(1,-1),(51,-1),(97,1),(127,1)]⟩),
  (scl [51,127,119,129,1], ⟨0, 0, [(1,-1),(51,1),(119,-1),(127,-2),(129,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [116,51,127,129], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [51,127,117,129], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [51,127,118,129], ⟨0, 0, [(51,2),(118,-2),(127,-3),(129,1)]⟩),
  (scl [29,8,-127], ⟨127, 1, [(8,1),(29,1)]⟩),
  (scl [127,13,-38], ⟨38, 1, [(13,-1),(127,1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [51,105,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(105,-1)]⟩),
  (scl [62,141,37,28,13,-158], ⟨158, 1, [(13,2),(28,-2),(37,-2),(62,2),(141,3)]⟩),
  (scl [62,141,28,13,-157], ⟨157, 1, [(13,2),(28,-1),(62,1),(141,1)]⟩),
  (scl [90,160,37,13], ⟨0, 0, [(13,-3),(37,-2),(90,-3),(160,1)]⟩),
  (scl [115,141,37,19], ⟨0, 0, [(19,1),(37,1),(115,1),(141,-1)]⟩),
  (scl [45,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(45,1)]⟩),
  (scl [37,28,8,-141], ⟨141, 1, [(8,1),(28,1),(37,1)]⟩),
  (scl [55,47,37,13,8,-157], ⟨157, 1, [(8,1),(13,2),(37,1),(47,1),(55,-1)]⟩),
  (scl [51,55,47,37,13,8,-176], ⟨176, 1, [(8,1),(13,2),(37,1),(47,2),(51,1),(55,-1)]⟩),
  (scl [55,47,37,28,13,8,-158], ⟨158, 1, [(8,3),(13,2),(28,1),(37,1),(47,2),(55,-2)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [55,47,37,28,13,8,-175], ⟨175, 1, [(8,3),(13,4),(28,1),(37,3),(47,4),(55,-2)]⟩),
  (scl [55,47,37,28,13,8,-160], ⟨160, 1, [(8,1),(13,2),(28,1),(37,1),(47,2),(55,-2)]⟩),
  (scl [-55,47,1,13], ⟨55, 1, [(1,-1),(13,1),(47,1)]⟩),
  (scl [51,42,19], ⟨0, 0, [(19,1),(42,-1),(51,-1)]⟩),
  (scl [43,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(43,1)]⟩),
  (scl [37,25,19], ⟨0, 0, [(19,1),(25,-1),(37,-1)]⟩),
  (scl [99,141,1,22,19], ⟨0, 0, [(1,1),(19,-1),(22,1),(99,-1),(141,-1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [70,51,-55,44,13], ⟨55, 1, [(13,1),(44,1),(51,-1),(70,-1)]⟩),
  (scl [51,27,13], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [70,47,1,21,13], ⟨0, 0, [(1,1),(13,-1),(21,1),(47,-1),(70,-1)]⟩),
  (scl [127,69,1,13], ⟨0, 0, [(1,1),(13,-2),(69,-1),(127,1)]⟩),
  (scl [51,69,1,21,13], ⟨0, 0, [(1,1),(13,-2),(21,1),(51,1),(69,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [43,35,13], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [80,48,1], ⟨0, 0, [(48,1),(80,-1)]⟩),
  (scl [79,48,1], ⟨0, 0, [(48,1),(79,1)]⟩),
  (scl [43,39,21,13], ⟨0, 0, [(13,-1),(21,1),(39,-1),(43,1)]⟩),
  (scl [88,44,1], ⟨0, 0, [(44,1),(88,-1)]⟩),
  (scl [82,44,1], ⟨0, 0, [(44,1),(82,1)]⟩),
  (scl [96,47,1], ⟨0, 0, [(1,1),(47,-1),(96,-1)]⟩),
  (scl [141,1,-160], ⟨160, 1, [(1,2),(141,1)]⟩),
  (scl [95,47,1], ⟨0, 0, [(47,-1),(95,1)]⟩),
  (scl [119,23,21], ⟨0, 0, [(21,-1),(23,1),(119,-1)]⟩),
  (scl [120,21,13], ⟨0, 0, [(13,-1),(21,1),(120,1)]⟩),
  (scl [48,27,8], ⟨0, 0, [(27,1),(48,-1)]⟩),
  (scl [102,1,30,21,13], ⟨0, 0, [(1,1),(13,-1),(21,-1),(30,1),(102,1)]⟩),
  (scl [103,1,21], ⟨0, 0, [(1,1),(21,-1),(103,-1)]⟩),
  (scl [48,42,13], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  (scl [-56,48,1,13], ⟨56, 1, [(1,1),(13,-1),(48,1)]⟩),
  (scl [96,48,1], ⟨0, 0, [(48,1),(96,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [95,48,1], ⟨0, 0, [(48,1),(95,1)]⟩),
  (scl [-86,42,1,28], ⟨86, 1, [(1,1),(28,-1),(42,-1)]⟩),
  (scl [80,120,141,1,28,8], ⟨0, 0, [(1,1),(8,-1),(80,-1),(120,1)]⟩),
  (scl [80,116,8], ⟨0, 0, [(8,-1),(80,1),(116,1)]⟩),
  (scl [80,117,8], ⟨0, 0, [(80,1),(117,-1)]⟩),
  (scl [80,118,141,8], ⟨0, 0, [(8,1),(80,2),(118,-2),(141,-1)]⟩),
  (scl [80,119,141,1,8], ⟨0, 0, [(1,1),(8,-1),(80,-1),(119,1)]⟩),
  (scl [79,104,28], ⟨0, 0, [(28,1),(79,1),(104,1)]⟩),
  (scl [79,102,141,28], ⟨0, 0, [(79,-1),(102,1)]⟩),
  (scl [79,103,141,28], ⟨0, 0, [(28,1),(79,1),(103,1),(141,-1)]⟩),
  (scl [79,105,1,28], ⟨0, 0, [(28,1),(79,1),(105,1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [87,35,29], ⟨0, 0, [(29,1),(35,1),(87,1)]⟩),
  (scl [128,1,29,-178], ⟨178, 1, [(1,-1),(29,-1),(128,2)]⟩),
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [57,65,28,8], ⟨0, 0, [(8,-1),(57,1),(65,1)]⟩),
  (scl [128,8,-178], ⟨178, 1, [(8,1),(128,1)]⟩),
  (scl [36,25,8], ⟨0, 0, [(8,-1),(25,1),(36,1)]⟩),
  (scl [36,30,19,8], ⟨0, 0, [(8,-1),(19,1),(30,-1),(36,1)]⟩),
  (scl [69,30,8], ⟨0, 0, [(30,1),(69,-1)]⟩),
  (scl [60,66,47,28,19,8], ⟨0, 0, [(8,-1),(19,1),(28,-1),(47,-1),(60,1),(66,1)]⟩),
  (scl [60,69,19], ⟨0, 0, [(60,1),(69,-1)]⟩),
  (scl [60,71,127,19], ⟨0, 0, [(19,1),(60,1),(71,-1),(127,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [71,55,47], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [71,55,50,19], ⟨0, 0, [(50,1),(55,-1),(71,-1)]⟩),
  (scl [127,69,55,50,19], ⟨0, 0, [(50,1),(55,-1),(69,-1)]⟩),
  (scl [69,34,19], ⟨0, 0, [(19,1),(34,-1),(69,-1)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [60,-2,45,8], ⟨2, 1, [(8,1),(45,-1),(60,1)]⟩),
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [62,65,49], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  (scl [121,51,16,8], ⟨0, 0, [(8,-2),(16,1),(51,1),(121,1)]⟩),
  (scl [141,28,8,-37], ⟨37, 1, [(8,-1),(28,-1),(141,1)]⟩),
  (scl [43,8,-26], ⟨26, 1, [(8,1),(43,-1)]⟩),
  (scl [127,38,-13], ⟨13, 1, [(38,-1),(127,1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [55,26], ⟨0, 0, [(26,-1),(55,1)]⟩),
  (scl [71,90], ⟨0, 0, [(71,1),(90,-1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [69,1,39], ⟨0, 0, [(39,1),(69,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [64,9], ⟨0, 0, [(9,-1),(64,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [32,31], ⟨0, 0, [(31,1),(32,1)]⟩),
  (scl [69,45,1], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [67,1,35], ⟨0, 0, [(1,1),(35,-1),(67,-1)]⟩),
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [78,87,50,1,23,13], ⟨0, 0, [(1,1),(13,-1),(23,-1),(50,1),(78,-1),(87,1)]⟩),
  (scl [78,86,50,23,13], ⟨0, 0, [(23,-1),(50,1),(78,-1),(86,1)]⟩),
  (scl [74,87,1,23,13], ⟨0, 0, [(1,1),(13,-1),(23,-1),(74,1),(87,1)]⟩),
  (scl [74,86,23,13], ⟨0, 0, [(23,-1),(74,1),(86,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [51,104,1,23,13], ⟨0, 0, [(1,1),(13,-2),(23,1),(51,1),(104,-1)]⟩),
  (scl [81,50,1], ⟨0, 0, [(1,-1),(50,1),(81,1)]⟩),
  (scl [50,26,13], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [67,1,-42], ⟨42, 1, [(1,1),(67,-1)]⟩),
  (scl [104,1,21], ⟨0, 0, [(1,1),(21,-1),(104,-1)]⟩),
  (scl [60,66,21], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [128,99,19], ⟨0, 0, [(19,-2),(99,-2),(128,1)]⟩),
  (scl [100,1,19], ⟨0, 0, [(1,1),(19,-1),(100,-1)]⟩),
  (scl [51,95,1,19], ⟨0, 0, [(19,-1),(51,1),(95,1)]⟩),
  (scl [51,96,1,19], ⟨0, 0, [(1,1),(19,-1),(51,1),(96,-1)]⟩),
  (scl [101,19,8], ⟨0, 0, [(8,-1),(19,1),(101,1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [79,66,19], ⟨0, 0, [(66,-1),(79,1)]⟩),
  (scl [80,66,19], ⟨0, 0, [(19,1),(66,-1),(80,-1)]⟩),
  (scl [128,95,42,34,19,178], ⟨0, 0, [(19,-1),(34,1),(42,-1),(95,1),(128,3),(178,-2)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [96,42,1], ⟨0, 0, [(1,1),(42,-1),(96,-1)]⟩),
  (scl [127,98,42,1,34,19,178], ⟨0, 0, [(1,1),(19,1),(98,1),(127,1),(178,-1)]⟩),
  (scl [127,97,42,34,19,178,-177], ⟨177, 1, [(19,-1),(34,1),(42,1),(97,1),(127,3),(178,1)]⟩),
  (scl [127,97,42,34,19,178,-179], ⟨179, 1, [(19,1),(34,-1),(42,1),(97,1),(127,1),(178,1)]⟩),
  (scl [127,97,42,34,19,178,-202], ⟨202, 1, [(19,1),(34,1),(42,1),(97,1),(127,3),(178,1)]⟩),
  (scl [127,42,178,-201], ⟨201, 1, [(42,1),(127,1),(178,1)]⟩),
  (scl [117,102,141,37], ⟨0, 0, [(37,1),(102,1),(117,1),(141,-1)]⟩),
  (scl [116,102,141,37], ⟨0, 0, [(102,-1),(116,1)]⟩),
  (scl [102,118,37], ⟨0, 0, [(37,1),(102,1),(118,1)]⟩),
  (scl [159,1,28,-141], ⟨141, 1, [(1,-1),(28,1),(159,1)]⟩),
  (scl [120,47,1,19,8,-159], ⟨159, 1, [(1,1),(8,1),(19,1),(47,-1),(120,-1)]⟩),
  (scl [118,47,1,28,19], ⟨0, 0, [(19,1),(28,-1),(47,-1),(118,-1)]⟩),
  (scl [44,36,19], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [83,160,141,23,19,13], ⟨0, 0, [(13,-2),(19,-2),(23,2),(83,2),(141,-3),(160,1)]⟩),
  (scl [89,160,141,23,19,13], ⟨0, 0, [(13,-6),(19,-6),(23,2),(89,-6),(141,1),(160,3)]⟩),
  (scl [93,141,23,19,13], ⟨0, 0, [(13,1),(19,2),(23,-2),(93,2),(141,-1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [85,160,50,23,19,13], ⟨0, 0, [(13,1),(19,2),(23,-2),(50,2),(85,2),(160,-1)]⟩),
  (scl [94,160,141,22,19], ⟨0, 0, [(19,-2),(22,2),(94,2),(141,-5),(160,1)]⟩),
  (scl [106,160,141,37,22,19], ⟨0, 0, [(19,-2),(22,2),(106,2),(141,-5),(160,1)]⟩),
  (scl [107,160,141,50,37,22,19], ⟨0, 0, [(19,-2),(22,2),(50,-2),(107,2),(141,-3),(160,1)]⟩),
  (scl [108,160,141,50,37,22,19], ⟨0, 0, [(19,-2),(22,2),(50,-2),(108,-2),(141,-1),(160,1)]⟩),
  (scl [111,50,37,19], ⟨0, 0, [(37,1),(50,1),(111,1)]⟩),
  (scl [112,160,141,37,22,19], ⟨0, 0, [(19,-2),(22,2),(112,-2),(141,-3),(160,1)]⟩),
  (scl [113,160,141,37,22,19], ⟨0, 0, [(19,-2),(22,2),(113,-2),(141,-3),(160,1)]⟩),
  (scl [109,160,50,37,22,19], ⟨0, 0, [(19,-3),(22,3),(37,-2),(50,-3),(109,-3),(160,1)]⟩),
  (scl [110,141,50,37,22,19], ⟨0, 0, [(19,1),(22,-1),(37,1),(50,1),(110,1),(141,-1)]⟩),
  (scl [114,141,37,22,19], ⟨0, 0, [(19,-1),(22,1),(114,-1)]⟩),
  (scl [98,50,28,19], ⟨0, 0, [(28,1),(50,1),(98,1)]⟩),
  (scl [97,50,1,28,19], ⟨0, 0, [(1,-1),(28,1),(50,1),(97,1)]⟩),
  (scl [96,50,1,19,8], ⟨0, 0, [(1,-1),(8,-1),(19,1),(50,1),(96,1)]⟩),
  (scl [99,1,28,19], ⟨0, 0, [(1,1),(19,-1),(99,-1)]⟩),
  (scl [94,1,28,19], ⟨0, 0, [(19,-1),(94,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [95,50,1,28,19], ⟨0, 0, [(1,1),(19,-1),(50,-1),(95,1)]⟩),
  (scl [106,160,141,23,19], ⟨0, 0, [(19,-2),(23,2),(106,2),(141,-5),(160,1)]⟩),
  (scl [107,160,141,23,21,19], ⟨0, 0, [(19,-2),(21,-2),(23,2),(107,2),(141,-3),(160,1)]⟩),
  (scl [108,160,141,23,21,19], ⟨0, 0, [(19,-2),(21,-2),(23,2),(108,-2),(141,-1),(160,1)]⟩),
  (scl [111,21,19,13], ⟨0, 0, [(13,-2),(19,1),(21,1),(111,1)]⟩),
  (scl [112,160,141,23,19], ⟨0, 0, [(19,-2),(23,2),(112,-2),(141,-3),(160,1)]⟩),
  (scl [113,160,23,19], ⟨0, 0, [(19,-1),(23,1),(113,-1)]⟩),
  (scl [109,160,23,21,19], ⟨0, 0, [(19,-3),(21,-3),(23,3),(109,-3),(160,1)]⟩),
  (scl [110,141,23,21,19], ⟨0, 0, [(19,1),(21,1),(23,-1),(110,1),(141,-1)]⟩),
  (scl [114,141,23,19], ⟨0, 0, [(19,-1),(23,1),(114,-1)]⟩),
  (scl [96,160,141,22,21,19], ⟨0, 0, [(19,-2),(21,-2),(22,2),(96,-2),(141,-1),(160,1)]⟩),
  (scl [95,160,141,22,21,19], ⟨0, 0, [(19,-2),(21,-2),(22,2),(95,2),(141,-3),(160,1)]⟩),
  (scl [73,19], ⟨0, 0, [(19,-1),(73,1)]⟩),
  (scl [127,19,13,-34], ⟨34, 1, [(13,1),(19,1),(127,-1)]⟩),
  (scl [60,71,47,21], ⟨0, 0, [(21,-1),(47,1),(60,1),(71,-1)]⟩),
  (scl [60,81,42,21,8], ⟨0, 0, [(8,-1),(21,2),(42,-1),(60,-1),(81,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [54,81,42,21,8], ⟨0, 0, [(8,-2),(21,2),(42,-1),(54,1),(81,1)]⟩),
  (scl [68,1,19], ⟨0, 0, [(1,-1),(19,1),(68,1)]⟩),
  (scl [98,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(98,1)]⟩),
  (scl [99,1,25,13,8], ⟨0, 0, [(1,1),(25,-1),(99,-1)]⟩),
  (scl [97,1,21,19,8], ⟨0, 0, [(1,-1),(8,-1),(19,1),(21,1),(97,1)]⟩),
  (scl [94,1,25,19,13], ⟨0, 0, [(1,1),(13,-1),(25,-1),(94,1)]⟩),
  (scl [66,1,26,8], ⟨0, 0, [(1,1),(8,-1),(26,-1),(66,1)]⟩),
  (scl [42,37,21,19,13], ⟨0, 0, [(13,-1),(19,1),(21,1),(37,-1),(42,-1)]⟩),
  (scl [56,69,21,19], ⟨0, 0, [(56,1),(69,-1)]⟩),
  (scl [66,43,1], ⟨0, 0, [(43,1),(66,1)]⟩),
  (scl [79,42,1,19], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [48,37,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(37,-1),(48,1)]⟩),
  (scl [48,44,37,24,21,19], ⟨0, 0, [(19,1),(24,-1),(37,-1),(44,-1),(48,1)]⟩),
  (scl [48,37,19,8], ⟨0, 0, [(8,-1),(19,1),(37,-1),(48,1)]⟩),
  (scl [19,10], ⟨0, 0, [(10,-1),(19,1)]⟩),
  (scl [61,-12,1], ⟨12, 1, [(1,1),(61,-1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [81,48,1,19,-140], ⟨140, 1, [(1,1),(19,1),(48,1),(81,-1)]⟩),
  (scl [-81,1,21], ⟨81, 1, [(1,1),(21,-1)]⟩),
  (scl [105,-12,48,29,19], ⟨12, 1, [(19,1),(29,-1),(48,1),(105,-1)]⟩),
  (scl [118,48,1,23,19], ⟨0, 0, [(23,1),(48,1),(118,-1)]⟩),
  (scl [-12,55,48,1,16], ⟨12, 1, [(1,1),(16,-1),(48,1),(55,1)]⟩),
  (scl [106,151,19], ⟨0, 0, [(19,-1),(106,1),(151,1)]⟩),
  (scl [112,150,19,16], ⟨0, 0, [(16,-1),(19,-6),(112,-6),(150,1)]⟩),
  (scl [150,19,-149], ⟨149, 1, [(19,1),(150,1)]⟩),
  (scl [115,140,32,19], ⟨0, 0, [(19,-1),(32,1),(115,-1),(140,1)]⟩),
  (scl [153,1,-154], ⟨154, 1, [(1,-1),(153,1)]⟩),
  (scl [120,48,37,19], ⟨0, 0, [(37,-1),(48,1),(120,-1)]⟩),
  (scl [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (scl [71,1,-16], ⟨16, 1, [(1,1),(71,-1)]⟩),
  (scl [51,66,1,19,-16], ⟨16, 1, [(1,1),(19,-1),(51,1),(66,1)]⟩),
  (scl [105,98,19], ⟨0, 0, [(98,1),(105,-1)]⟩),
  (scl [51,127,105,1,-129], ⟨129, 1, [(1,1),(51,-1),(105,1),(127,2)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [97,1,19,-105], ⟨105, 1, [(1,-1),(19,1),(97,1)]⟩),
  (scl [127,93,1,19,16,-138], ⟨138, 1, [(1,1),(16,1),(19,1),(93,1),(127,1)]⟩),
  (scl [51,102,1,22], ⟨0, 0, [(22,1),(51,1),(102,1)]⟩),
  (scl [87,98,16], ⟨0, 0, [(87,1),(98,-1)]⟩),
  (scl [138,140,-7,1], ⟨7, 1, [(1,-1),(138,1),(140,-1)]⟩),
  (scl [121,65,128,47,23], ⟨0, 0, [(47,-1),(65,1),(121,1)]⟩),
  (scl [65,122,128,47,23], ⟨0, 0, [(47,-1),(65,1),(122,-1)]⟩),
  (scl [102,47,1,28,19], ⟨0, 0, [(47,-1),(102,1)]⟩),
  (scl [65,1,19,-40], ⟨40, 1, [(1,1),(19,-1),(65,1)]⟩),
  (scl [98,48,22], ⟨0, 0, [(22,1),(48,1),(98,-1)]⟩),
  (scl [140,1,-139], ⟨139, 1, [(1,1),(140,1)]⟩),
  (scl [105,140,28,21], ⟨0, 0, [(21,-1),(28,-1),(105,-1),(140,1)]⟩),
  (scl [140,1,28,-152], ⟨152, 1, [(1,1),(28,-1),(140,2)]⟩),
  (scl [102,139,21], ⟨0, 0, [(21,-1),(102,1),(139,1)]⟩),
  (scl [102,1,28,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [127,-49,19], ⟨49, 1, [(19,-1),(127,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [105,140,22,21], ⟨0, 0, [(21,-1),(22,1),(105,-1),(140,1)]⟩),
  (scl [94,140,1,19], ⟨0, 0, [(19,-1),(94,1),(140,1)]⟩),
  (scl [92,1,21,19,16,-97], ⟨97, 1, [(1,1),(16,1),(19,-1),(21,-1),(92,1)]⟩),
  (scl [91,1,19,-92], ⟨92, 1, [(1,-1),(19,1),(91,1)]⟩),
  (scl [92,140,1,16,-138], ⟨138, 1, [(1,1),(16,1),(92,1),(140,1)]⟩),
  (scl [105,87,19,16], ⟨0, 0, [(87,1),(105,-1)]⟩),
  (scl [105,86,1,19,16], ⟨0, 0, [(1,-1),(16,1),(86,1),(105,-1)]⟩),
  (scl [86,1,21,-93], ⟨93, 1, [(1,-1),(21,1),(86,1)]⟩),
  (scl [99,140,1,19], ⟨0, 0, [(19,-1),(99,-1),(140,1)]⟩),
  (scl [97,1,21,-101], ⟨101, 1, [(1,-1),(21,1),(97,1)]⟩),
  (scl [101,120,140,23,21,19], ⟨0, 0, [(19,-1),(21,-1),(23,1),(101,-1),(120,-1),(140,1)]⟩),
  (scl [-91,92,1,19], ⟨91, 1, [(1,1),(19,-1),(92,1)]⟩),
  (scl [69,43,1,21,19], ⟨0, 0, [(43,1),(69,-1)]⟩),
  (scl [70,43,1,21], ⟨0, 0, [(43,1),(70,-1)]⟩),
  (scl [53,115,44,1,19], ⟨0, 0, [(19,-1),(44,1),(53,1),(115,-1)]⟩),
  (scl [59,40,1], ⟨0, 0, [(1,-1),(40,1),(59,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [43,1,30,21,19,16,-150], ⟨150, 1, [(1,1),(16,2),(19,2),(21,2),(30,-1),(43,2)]⟩),
  (scl [43,1,25,21,19,16,-150], ⟨150, 1, [(1,1),(16,2),(19,1),(21,2),(25,1),(43,2)]⟩),
  (scl [-67,45,1,21], ⟨67, 1, [(1,1),(21,-1),(45,1)]⟩),
  (scl [111,120,19], ⟨0, 0, [(111,1),(120,-1)]⟩),
  (scl [59,1,-33], ⟨33, 1, [(1,1),(59,-1)]⟩),
  (scl [52,1,39,19,16], ⟨0, 0, [(39,1),(52,1)]⟩),
  (scl [58,1,-32], ⟨32, 1, [(1,1),(58,-1)]⟩),
  (scl [75,1,21,16,-41], ⟨41, 1, [(1,1),(16,1),(21,-1),(75,-1)]⟩),
  (scl [44,1,16,-128], ⟨128, 1, [(1,1),(16,1),(44,1)]⟩),
  (scl [53,1,25], ⟨0, 0, [(25,-1),(53,1)]⟩),
  (scl [52,43,1,21,19,16,8], ⟨0, 0, [(1,1),(8,-2),(52,1)]⟩),
  (scl [53,43,1,21,19,8], ⟨0, 0, [(1,1),(8,-4),(19,1),(21,1),(43,1),(53,1)]⟩),
  (scl [56,43,1,8], ⟨0, 0, [(1,1),(8,-1),(43,1),(56,-1)]⟩),
  (scl [54,43,1,21,8], ⟨0, 0, [(1,1),(8,-3),(21,1),(43,1),(54,1)]⟩),
  (scl [43,1,21,19,16,-153], ⟨153, 1, [(1,1),(16,1),(19,1),(21,1),(43,1)]⟩),
  (scl [92,22,16], ⟨0, 0, [(16,-1),(22,1),(92,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [-78,92,1,34,29], ⟨78, 1, [(1,1),(29,-1),(34,-1),(92,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [105,21,16,-92], ⟨92, 1, [(16,-1),(21,1),(105,1)]⟩),
  (scl [87,35,30,16], ⟨0, 0, [(30,1),(35,1),(87,1)]⟩),
  (scl [87,35,25,19,16], ⟨0, 0, [(25,-1),(35,1),(87,1)]⟩),
  (scl [154,152,-7,1], ⟨7, 1, [(1,-1),(152,1),(154,-1)]⟩),
  (scl [101,154,1,19,-152], ⟨152, 1, [(1,1),(19,1),(101,1),(154,1)]⟩),
  (scl [49,38,19,16], ⟨0, 0, [(16,1),(19,-1),(38,1),(49,-1)]⟩),
  (scl [92,49,19,16,-28], ⟨28, 1, [(16,-1),(19,1),(49,1),(92,-1)]⟩),
  (scl [49,1,19,-128], ⟨128, 1, [(1,1),(19,1),(49,1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [53,39,19], ⟨0, 0, [(39,1),(53,1)]⟩),
  (scl [102,93,153,21,19,16], ⟨0, 0, [(21,-1),(102,1),(153,1)]⟩),
  (scl [83,153,19,16], ⟨0, 0, [(16,-1),(19,-1),(83,1),(153,1)]⟩),
  (scl [82,153,16], ⟨0, 0, [(16,-1),(82,1),(153,1)]⟩),
  (scl [88,153,16], ⟨0, 0, [(16,-4),(88,-4),(153,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [85,153,21,19,16], ⟨0, 0, [(16,-1),(19,-1),(21,-1),(85,-1),(153,1)]⟩),
  (scl [89,153,19,16], ⟨0, 0, [(16,-1),(19,-1),(89,-1),(153,1)]⟩),
  (scl [84,153,21,19,16], ⟨0, 0, [(16,-1),(19,-1),(21,-1),(84,1),(153,1)]⟩),
  (scl [104,86,19,16], ⟨0, 0, [(86,1),(104,-1)]⟩),
  (scl [-86,127,128,98,16], ⟨86, 1, [(16,-1),(98,1),(127,-1),(128,1)]⟩),
  (scl [51,1,21,-128], ⟨128, 1, [(1,1),(21,1),(51,1)]⟩),
  (scl [77,1,-46], ⟨46, 1, [(1,1),(77,-1)]⟩),
  (scl [-70,49,1,16], ⟨70, 1, [(1,1),(16,-1),(49,1)]⟩),
  (scl [51,113,-108], ⟨108, 1, [(51,1),(113,1)]⟩),
  (scl [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [102,1,22,21], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩),
  (scl [92,45,28], ⟨0, 0, [(28,-1),(45,1),(92,-1)]⟩),
  (scl [94,153,39,23,16], ⟨0, 0, [(23,1),(39,1),(94,1),(153,1)]⟩),
  (scl [99,153,39,23,16], ⟨0, 0, [(23,1),(39,1),(99,-1),(153,1)]⟩),
  (scl [87,39,29,21], ⟨0, 0, [(29,1),(39,-1),(87,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [87,153,151,1,39,21], ⟨0, 0, [(1,-1),(21,3),(39,-1),(87,3),(151,-3),(153,4)]⟩),
  (scl [94,153,35,23,21,16], ⟨0, 0, [(23,1),(35,-1),(94,1),(153,1)]⟩),
  (scl [99,153,35,23,21,16], ⟨0, 0, [(23,1),(35,-1),(99,-1),(153,1)]⟩),
  (scl [87,38,23,21,19], ⟨0, 0, [(21,1),(23,-1),(38,-1),(87,1)]⟩),
  (scl [117,152,139,1,33,21,16], ⟨0, 0, [(1,-1),(16,-1),(21,-1),(33,1),(117,-1),(139,1),(152,1)]⟩),
  (scl [116,152,139,1,33,21,16], ⟨0, 0, [(1,-1),(16,-1),(21,-1),(33,1),(116,1),(139,1),(152,1)]⟩),
  (scl [119,152,1,33,21,16], ⟨0, 0, [(1,-1),(16,-1),(21,-4),(33,1),(119,-4),(152,1)]⟩),
  (scl [111,139,1,32,21,19], ⟨0, 0, [(1,-1),(19,-1),(21,-1),(32,1),(111,-1),(139,1)]⟩),
  (scl [106,152,139,1,32,19], ⟨0, 0, [(1,-1),(19,-1),(32,1),(106,1),(139,1),(152,1)]⟩),
  (scl [108,152,139,1,32,21,19], ⟨0, 0, [(1,-1),(19,-1),(21,-1),(32,1),(108,-1),(139,1),(152,1)]⟩),
  (scl [113,152,32,19], ⟨0, 0, [(19,-1),(32,1),(113,-1),(152,1)]⟩),
  (scl [110,152,1,32,21,19], ⟨0, 0, [(1,-1),(19,-4),(21,-4),(32,4),(110,-4),(152,1)]⟩),
  (scl [107,152,139,1,32,21,19], ⟨0, 0, [(1,-1),(19,-1),(21,-1),(32,1),(107,1),(139,1),(152,1)]⟩),
  (scl [114,152,1,32,19], ⟨0, 0, [(19,-1),(32,1),(114,-1)]⟩),
  (scl [112,152,139,1,32,19], ⟨0, 0, [(1,-1),(19,-1),(32,1),(112,-1),(139,1),(152,1)]⟩),
  (scl [32,26,21,16], ⟨0, 0, [(26,-1),(32,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [91,41,1,-28], ⟨28, 1, [(1,1),(41,-1),(91,-1)]⟩),
  (scl [101,41,16,-28], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  (scl [37,26,21,16], ⟨0, 0, [(16,1),(26,-1),(37,-1)]⟩),
  (scl [141,41,1,21,8,-201], ⟨201, 1, [(1,1),(8,1),(21,1),(41,1),(141,1)]⟩),
  (scl [141,41,1,8,-176], ⟨176, 1, [(1,1),(8,1),(41,1),(141,1)]⟩),
  (scl [141,1,28,-159], ⟨159, 1, [(1,1),(28,-1),(141,1)]⟩),
  (scl [52,128,178], ⟨0, 0, [(52,1),(128,4),(178,-3)]⟩),
  (scl [53,128,16,178], ⟨0, 0, [(16,-1),(53,1),(128,3),(178,-2)]⟩),
  (scl [128,102,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [111,-58,49,1,21], ⟨58, 1, [(1,1),(21,-1),(49,1),(111,-1)]⟩),
  (scl [128,-7,1,28], ⟨7, 1, [(1,-1),(28,-1),(128,1)]⟩),
  (scl [128,1,31,16], ⟨0, 0, [(1,1),(16,1),(31,1),(128,-1)]⟩),
  (scl [128,117,1,32,21], ⟨0, 0, [(21,-1),(32,1),(117,-1)]⟩),
  (scl [128,118,1,32,22,21], ⟨0, 0, [(21,-1),(22,1),(32,1),(118,-1)]⟩),
  (scl [116,128,1,32,22,21], ⟨0, 0, [(21,-1),(22,1),(32,1),(116,1)]⟩),
  (scl [128,119,1,32,22,21], ⟨0, 0, [(21,-1),(22,1),(32,1),(119,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [114,128,151,49,1], ⟨0, 0, [(1,4),(49,4),(114,-4),(128,-5),(151,1)]⟩),
  (scl [108,128,49,22,21], ⟨0, 0, [(21,-1),(22,1),(49,1),(108,-1)]⟩),
  (scl [106,128,49,22], ⟨0, 0, [(22,1),(49,1),(106,1)]⟩),
  (scl [110,53,128,49,22,21,16], ⟨0, 0, [(21,-1),(22,1),(49,1),(110,-1)]⟩),
  (scl [53,109,128,49,1,22,21,16], ⟨0, 0, [(16,-1),(21,-1),(22,1),(49,1),(53,1),(109,-1)]⟩),
  (scl [53,107,128,49,22,21,16], ⟨0, 0, [(16,-1),(21,-1),(22,1),(49,1),(53,1),(107,1)]⟩),
  (scl [53,114,128,49,22,16], ⟨0, 0, [(16,-1),(22,1),(49,1),(53,1),(114,-1)]⟩),
  (scl [112,53,128,49,22,16], ⟨0, 0, [(16,-1),(22,1),(49,1),(53,1),(112,-1)]⟩),
  (scl [110,52,128,49,22,21], ⟨0, 0, [(21,-1),(22,1),(49,1),(110,-1)]⟩),
  (scl [52,109,128,49,1,22,21], ⟨0, 0, [(21,-1),(22,1),(49,1),(52,1),(109,-1)]⟩),
  (scl [52,107,128,49,22,21], ⟨0, 0, [(21,-1),(22,1),(49,1),(52,1),(107,1)]⟩),
  (scl [52,114,128,49,22], ⟨0, 0, [(22,1),(49,1),(114,-1)]⟩),
  (scl [52,112,128,49,22], ⟨0, 0, [(22,1),(49,1),(52,1),(112,-1)]⟩),
  (scl [52,115,49,1], ⟨0, 0, [(49,1),(52,1),(115,-1)]⟩),
  (scl [67,109,28,16], ⟨0, 0, [(28,-1),(67,1),(109,-1)]⟩),
  (scl [59,67,118,28,21,19,16], ⟨0, 0, [(16,1),(21,-1),(28,-1),(59,1),(118,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [127,138,32,16,-150], ⟨150, 1, [(16,1),(32,1),(127,1),(138,1)]⟩),
  (scl [127,138,32,21,19,16,-148], ⟨148, 1, [(16,1),(19,1),(21,1),(32,1),(127,1),(138,1)]⟩),
  (scl [49,25,16], ⟨0, 0, [(16,1),(25,-1),(49,-1)]⟩),
  (scl [49,30,19,16], ⟨0, 0, [(16,1),(19,-1),(30,1),(49,-1)]⟩),
  (scl [49,31,16], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [52,25,16], ⟨0, 0, [(25,-1),(52,1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [47,25,21,16], ⟨0, 0, [(16,1),(21,-1),(25,-1),(47,1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [44,26,21], ⟨0, 0, [(21,1),(26,-1),(44,-1)]⟩),
  (scl [42,33,21,8], ⟨0, 0, [(8,-1),(21,1),(33,1),(42,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [48,45,21,9], ⟨0, 0, [(9,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [69,55,21,19], ⟨0, 0, [(21,1),(55,-1),(69,-1)]⟩),
  (scl [71,127,55,21,19], ⟨0, 0, [(19,1),(21,1),(55,-1),(71,-1),(127,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [57,127,69,21,19], ⟨0, 0, [(57,1),(69,-1)]⟩),
  (scl [53,65,19,8], ⟨0, 0, [(8,-1),(19,1),(53,1),(65,-1)]⟩),
  (scl [70,53,19,8], ⟨0, 0, [(8,-2),(19,1),(53,1),(70,1)]⟩),
  (scl [63,127,69,19], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [71,54,127,19,8], ⟨0, 0, [(8,-1),(19,-1),(54,1),(71,1),(127,1)]⟩),
  (scl [54,69,19], ⟨0, 0, [(19,1),(54,-1),(69,-1)]⟩),
  (scl [71,127,59,8], ⟨0, 0, [(8,-1),(59,-1),(71,1),(127,1)]⟩),
  (scl [40,31,19], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [125,127,40,21], ⟨0, 0, [(21,-2),(40,1),(125,-2),(127,1)]⟩),
  (scl [71,57,21,19], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [45,26,21], ⟨0, 0, [(21,1),(26,-1),(45,-1)]⟩),
  (scl [45,28,19,9], ⟨0, 0, [(9,-1),(19,1),(28,-1),(45,1)]⟩),
  (scl [144,140,1], ⟨0, 0, [(140,1),(144,-1)]⟩),
  (scl [42,28,21,19,9], ⟨0, 0, [(9,-1),(19,1),(21,1),(28,-1),(42,-1)]⟩),
  (scl [140,42,21,19,9], ⟨0, 0, [(9,-1),(19,-1),(21,-1),(42,1),(140,1)]⟩),
  (scl [42,37,21,19,9], ⟨0, 0, [(9,-1),(19,1),(21,1),(37,-1),(42,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [42,38,21,19,9], ⟨0, 0, [(9,-1),(19,1),(21,1),(38,-1),(42,-1)]⟩),
  (scl [43,37,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(37,-1),(43,1)]⟩),
  (scl [117,48,23,21,19], ⟨0, 0, [(21,-1),(23,1),(117,-1)]⟩),
  (scl [48,28,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(28,-1),(48,1)]⟩),
  (scl [117,48,42,1,24,21,19], ⟨0, 0, [(48,1),(117,-1)]⟩),
  (scl [118,42,1,24,19], ⟨0, 0, [(24,1),(42,-1),(118,-1)]⟩),
  (scl [116,48,42,1,24,21,19], ⟨0, 0, [(48,1),(116,1)]⟩),
  (scl [119,42,24,19], ⟨0, 0, [(24,1),(42,-1),(119,-1)]⟩),
  (scl [48,1,38,24,21,19,-138], ⟨138, 1, [(1,1),(19,1),(21,1),(24,1),(38,1),(48,1)]⟩),
  (scl [60,1,19,-38], ⟨38, 1, [(1,-1),(19,1),(60,1)]⟩),
  (scl [116,48,1,23,21,19], ⟨0, 0, [(23,1),(48,2),(116,1)]⟩),
  (scl [48,37,21,19,9], ⟨0, 0, [(9,-2),(19,1),(21,1),(37,-1),(48,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [128,36,21,19], ⟨0, 0, [(19,1),(21,1),(36,1),(128,-1)]⟩),
  (scl [49,36,21], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [60,64,19], ⟨0, 0, [(60,1),(64,1)]⟩),
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (scl [87,38,24,21,19], ⟨0, 0, [(19,1),(24,-1),(38,-1),(87,1)]⟩),
  (scl [91,1,38,19,-29], ⟨29, 1, [(1,1),(19,-1),(38,1),(91,-1)]⟩),
  (scl [88,-83,19], ⟨83, 1, [(19,1),(88,-1)]⟩),
  (scl [75,-49,1,21], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  (scl [32,25], ⟨0, 0, [(25,-1),(32,1)]⟩),
  (scl [128,44,1,33,-37], ⟨37, 1, [(1,-1),(33,-1),(44,-1),(128,1)]⟩),
  (scl [48,29,21,9], ⟨0, 0, [(9,-1),(21,1),(29,-1),(48,1)]⟩),
  (scl [-44,126,128,1,21], ⟨44, 1, [(1,-1),(21,-1),(126,-1),(128,1)]⟩),
  (scl [81,1,-21], ⟨21, 1, [(1,1),(81,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [126,127,50,16], ⟨0, 0, [(16,-1),(50,1),(126,1)]⟩),
  (scl [51,124,141,33,28], ⟨0, 0, [(33,1),(51,1),(124,-1),(141,-1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [38,26,19], ⟨0, 0, [(19,1),(26,-1),(38,-1)]⟩),
  (scl [37,26,19], ⟨0, 0, [(19,1),(26,-1),(37,-1)]⟩),
  (scl [32,26,19], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [40,35,19], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [40,36,19], ⟨0, 0, [(36,1),(40,1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [-61,45,1,38,19], ⟨61, 1, [(1,1),(19,-1),(38,1),(45,-1)]⟩),
  (scl [104,50,1,29], ⟨0, 0, [(1,-1),(29,1),(50,1),(104,1)]⟩),
  (scl [105,50,29], ⟨0, 0, [(29,1),(50,1),(105,1)]⟩),
  (scl [79,43,1,19,16], ⟨0, 0, [(43,1),(79,1)]⟩),
  (scl [127,84,50,1,19,16,-28], ⟨28, 1, [(1,1),(16,-1),(19,-1),(50,-1),(84,1),(127,1)]⟩),
  (scl [127,83,1,19,16], ⟨0, 0, [(1,1),(16,-1),(19,-1),(83,1)]⟩),
  (scl [127,108,151,50,19], ⟨0, 0, [(19,-1),(50,-1),(108,-1),(127,-1),(151,1)]⟩),
  (scl [127,107,151,50,19], ⟨0, 0, [(19,-1),(50,-1),(107,1),(127,-1),(151,1)]⟩),
  (scl [127,109,151,50,19], ⟨0, 0, [(19,-1),(50,-1),(109,-1),(127,-2),(151,1)]⟩),
  (scl [110,127,151,50,1,19], ⟨0, 0, [(1,-1),(19,-1),(50,-1),(110,-1),(127,-2),(151,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [127,85,50,1,23,19,16], ⟨0, 0, [(1,-1),(16,1),(19,1),(23,-1),(50,1),(85,1),(127,-1)]⟩),
  (scl [52,127,119,138,50], ⟨0, 0, [(50,-1),(52,1),(119,-1),(127,-1),(138,1)]⟩),
  (scl [52,116,138,50,1], ⟨0, 0, [(50,-1),(52,1),(116,1),(138,1)]⟩),
  (scl [52,117,138,50,1], ⟨0, 0, [(50,-1),(52,1),(117,-1)]⟩),
  (scl [52,127,118,138,50,1], ⟨0, 0, [(1,1),(50,-1),(52,1),(118,-1),(127,-1),(138,1)]⟩),
  (scl [52,108,138,50,1,19], ⟨0, 0, [(19,-1),(50,-1),(52,1),(108,-1),(138,1)]⟩),
  (scl [52,113,138,1,19], ⟨0, 0, [(19,-1),(52,1),(113,-1),(138,1)]⟩),
  (scl [52,107,138,50,1,19], ⟨0, 0, [(19,-1),(50,-1),(52,1),(107,1),(138,1)]⟩),
  (scl [52,127,109,138,50,1,19], ⟨0, 0, [(1,1),(19,-1),(50,-1),(52,1),(109,-1),(127,-1),(138,1)]⟩),
  (scl [110,52,127,138,50,19], ⟨0, 0, [(19,-1),(50,-1),(52,1),(110,-1),(127,-1),(138,1)]⟩),
  (scl [53,108,138,50,1,19,16], ⟨0, 0, [(16,-1),(19,-1),(50,-1),(53,1),(108,-1),(138,1)]⟩),
  (scl [53,113,138,1,19,16], ⟨0, 0, [(1,1),(19,-1),(113,-1)]⟩),
  (scl [53,107,138,50,1,19,16], ⟨0, 0, [(16,-1),(19,-1),(50,-1),(53,1),(107,1),(138,1)]⟩),
  (scl [53,127,109,138,50,1,19,16], ⟨0, 0, [(1,1),(16,-1),(19,-1),(50,-1),(53,1),(109,-1),(127,-1),(138,1)]⟩),
  (scl [110,53,127,138,50,19,16], ⟨0, 0, [(16,-1),(19,-1),(50,-1),(53,1),(110,-1),(127,-1),(138,1)]⟩),
  (scl [53,111,50,1,19,16], ⟨0, 0, [(1,-1),(16,1),(50,1),(53,-1),(111,1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [127,138,1,23], ⟨0, 0, [(1,-1),(23,-1),(127,-2),(138,1)]⟩),
  (scl [50,27,19,16], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [127,113,151,19], ⟨0, 0, [(19,-5),(113,-5),(127,-1),(151,1)]⟩),
  (scl [62,66,50,19,8], ⟨0, 0, [(8,-1),(19,1),(50,1),(62,-1),(66,-1)]⟩),
  (scl [66,122,19,16,8], ⟨0, 0, [(8,-2),(16,2),(19,1),(66,-1),(122,-1)]⟩),
  (scl [79,55,19,16], ⟨0, 0, [(55,-1),(79,1)]⟩),
  (scl [79,116,128,151], ⟨0, 0, [(79,-1),(116,1),(128,-1),(151,1)]⟩),
  (scl [79,128,117,151], ⟨0, 0, [(79,-1),(117,-1),(128,-1),(151,1)]⟩),
  (scl [79,127,128,118,151], ⟨0, 0, [(79,-1),(118,-1),(127,-1),(128,-1),(151,1)]⟩),
  (scl [79,128,119,151], ⟨0, 0, [(79,-1),(119,-1),(128,-2),(151,1)]⟩),
  (scl [80,55,19,16], ⟨0, 0, [(16,1),(55,-1),(80,-1)]⟩),
  (scl [80,127,128,151,16,123], ⟨0, 0, [(80,1),(123,-1),(127,-1),(128,-1),(151,1)]⟩),
  (scl [80,124,128,151,16], ⟨0, 0, [(80,1),(124,-1),(128,-2),(151,1)]⟩),
  (scl [80,122,128,151,16], ⟨0, 0, [(80,1),(122,-1),(128,-1),(151,1)]⟩),
  (scl [80,121,128,151,16], ⟨0, 0, [(80,1),(121,1),(128,-1),(151,1)]⟩),
  (scl [80,127,106,128,85,32,16], ⟨0, 0, [(32,1),(80,-1),(85,1),(106,1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [80,113,128,85,32,16], ⟨0, 0, [(32,1),(80,-1),(85,1),(113,-1)]⟩),
  (scl [109,85,32,16], ⟨0, 0, [(32,1),(85,1),(109,-1)]⟩),
  (scl [80,112,127,128,85,32,16], ⟨0, 0, [(32,1),(80,-1),(85,1),(112,-1)]⟩),
  (scl [80,127,114,85,32,16], ⟨0, 0, [(80,-1),(85,1),(114,-1)]⟩),
  (scl [80,125,127,128,32,16], ⟨0, 0, [(16,1),(32,1),(80,1),(125,-1),(128,-1)]⟩),
  (scl [111,50,32,19], ⟨0, 0, [(32,-1),(50,1),(111,1)]⟩),
  (scl [80,127,108,128,138,32,19], ⟨0, 0, [(19,-1),(32,1),(80,1),(108,-1),(127,1),(128,-1),(138,1)]⟩),
  (scl [80,127,107,128,138,32,19], ⟨0, 0, [(19,-1),(32,1),(80,1),(107,1),(127,1),(128,-1),(138,1)]⟩),
  (scl [80,109,128,138,32,19], ⟨0, 0, [(19,-1),(32,1),(80,1),(109,-1),(128,-1),(138,1)]⟩),
  (scl [80,110,127,128,138,32,19], ⟨0, 0, [(19,-1),(32,1),(80,1),(110,-1),(127,1),(128,-2),(138,1)]⟩),
  (scl [79,127,128,120,32], ⟨0, 0, [(32,-1),(79,1),(120,1)]⟩),
  (scl [127,105,108,128,32,19], ⟨0, 0, [(19,-1),(32,1),(105,1),(108,-1)]⟩),
  (scl [127,107,105,128,32,19], ⟨0, 0, [(19,-1),(32,1),(105,1),(107,1)]⟩),
  (scl [110,127,105,32,19], ⟨0, 0, [(19,-1),(32,1),(105,1),(110,-1)]⟩),
  (scl [80,1,35,19,16], ⟨0, 0, [(16,1),(35,-1),(80,-1)]⟩),
  (scl [79,1,35,19,16], ⟨0, 0, [(35,-1),(79,1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [80,56,19,16], ⟨0, 0, [(56,1),(80,-1)]⟩),
  (scl [80,57,19,16], ⟨0, 0, [(57,1),(80,-1)]⟩),
  (scl [101,45,28,16], ⟨0, 0, [(28,-1),(45,1),(101,-1)]⟩),
  (scl [96,50,45,1,28,16], ⟨0, 0, [(16,1),(28,-1),(45,1),(50,-1),(96,-1)]⟩),
  (scl [93,45,22], ⟨0, 0, [(22,1),(45,1),(93,-1)]⟩),
  (scl [83,45,1,22,19,16], ⟨0, 0, [(22,1),(45,2),(83,1)]⟩),
  (scl [82,45,1,22,19,16], ⟨0, 0, [(16,-1),(22,1),(82,1)]⟩),
  (scl [87,50,22,19,16], ⟨0, 0, [(22,-1),(50,1),(87,1)]⟩),
  (scl [86,50,1,22,19,16], ⟨0, 0, [(1,-1),(19,1),(22,-1),(50,1),(86,1)]⟩),
  (scl [89,45,1,22,19,16], ⟨0, 0, [(1,1),(16,-1),(19,-1),(22,1),(89,-1)]⟩),
  (scl [85,50,45,1,22], ⟨0, 0, [(22,1),(45,1),(50,-1),(85,-1)]⟩),
  (scl [84,50,45,1,22], ⟨0, 0, [(22,1),(45,1),(50,-1),(84,1)]⟩),
  (scl [57,51,45,1,19,16], ⟨0, 0, [(1,-1),(16,1),(45,1),(51,-1),(57,1)]⟩),
  (scl [51,117,45,1,32,28,19,16], ⟨0, 0, [(28,-1),(32,1),(45,2),(51,1),(117,-1)]⟩),
  (scl [116,51,45,1,32,28,19,16], ⟨0, 0, [(28,-1),(32,1),(45,2),(51,1),(116,1)]⟩),
  (scl [51,126,141,16], ⟨0, 0, [(16,1),(51,1),(126,-1),(141,-1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [121,47,1,23,19,16], ⟨0, 0, [(47,-1),(121,1)]⟩),
  (scl [126,47,45], ⟨0, 0, [(45,1),(47,1),(126,1)]⟩),
  (scl [122,47,45,1,23,19,16], ⟨0, 0, [(23,1),(45,1),(47,-1),(122,-1)]⟩),
  (scl [105,160,159,141,16,8,123], ⟨0, 0, [(16,2),(105,2),(123,-2),(141,-5),(160,1)]⟩),
  (scl [114,45,37,28,19,16], ⟨0, 0, [(28,-1),(37,-1),(45,2),(114,-1)]⟩),
  (scl [110,105,45,37,16], ⟨0, 0, [(37,-1),(45,1),(105,1),(110,-1)]⟩),
  (scl [115,45,37,16], ⟨0, 0, [(37,-1),(45,1),(115,-1)]⟩),
  (scl [105,108,45,1,37,19,16], ⟨0, 0, [(37,-1),(45,2),(105,1),(108,-1)]⟩),
  (scl [107,105,45,1,37,19,16], ⟨0, 0, [(37,-1),(45,2),(105,1),(107,1)]⟩),
  (scl [106,45,1,37,28,19,16], ⟨0, 0, [(28,-1),(37,-1),(45,3),(106,1)]⟩),
  (scl [112,45,1,37,28,19,16], ⟨0, 0, [(28,-1),(37,-1),(45,3),(112,-1)]⟩),
  (scl [105,109,45,1,37,16], ⟨0, 0, [(37,-1),(45,1),(105,1),(109,-1)]⟩),
  (scl [104,50,45,1,37,23,19,16], ⟨0, 0, [(1,-1),(16,1),(23,-1),(37,-1),(45,1),(50,1),(104,1)]⟩),
  (scl [105,50,45,37,23,19,16], ⟨0, 0, [(23,-1),(50,1),(105,1)]⟩),
  (scl [102,95,19], ⟨0, 0, [(95,-1),(102,1)]⟩),
  (scl [102,96,19], ⟨0, 0, [(96,1),(102,1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  (scl [80,95,19], ⟨0, 0, [(19,-1),(80,1),(95,1)]⟩),
  (scl [127,104,128,87,19,16], ⟨0, 0, [(87,1),(104,-1)]⟩),
  (scl [127,104,85,19,16], ⟨0, 0, [(16,1),(85,1),(104,-1),(127,-1)]⟩),
  (scl [102,85,19,16], ⟨0, 0, [(85,1),(102,1)]⟩),
  (scl [-91,84,50], ⟨91, 1, [(50,1),(84,-1)]⟩),
  (scl [80,42,1,19], ⟨0, 0, [(1,1),(42,-1),(80,-1)]⟩),
  (scl [128,1,22,-138], ⟨138, 1, [(1,-1),(22,1),(128,2)]⟩),
  (scl [128,1,-127], ⟨127, 1, [(1,-1),(128,1)]⟩),
  (scl [80,102], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [128,89,1,19,-90], ⟨90, 1, [(1,1),(19,1),(89,1),(128,-1)]⟩),
  (scl [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [101,22,19], ⟨0, 0, [(19,-1),(22,1),(101,-1)]⟩),
  (scl [127,114,32,22,19], ⟨0, 0, [(19,-1),(22,1),(32,1),(114,-1)]⟩),
  (scl [127,113,1,32,22,19], ⟨0, 0, [(19,-1),(22,1),(32,1),(113,-1)]⟩),
  (scl [112,127,1,32,22,19], ⟨0, 0, [(19,-1),(22,1),(32,1),(112,-1)]⟩),
  (scl [57,50,40,1,19], ⟨0, 0, [(1,-1),(40,1),(50,1),(57,1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  (scl [63,44,1,19], ⟨0, 0, [(1,-1),(19,1),(63,1)]⟩),
  (scl [62,90,8], ⟨0, 0, [(62,1),(90,-1)]⟩),
  (scl [62,51,87,44,1,37,19,8], ⟨0, 0, [(8,-1),(19,1),(87,1)]⟩),
  (scl [62,51,86,44,1,37,19,8], ⟨0, 0, [(8,-1),(19,1),(62,-1),(86,1)]⟩),
  (scl [62,93,1,19,8], ⟨0, 0, [(8,-1),(19,1),(93,1)]⟩),
  (scl [62,83,44,1,37,19,8], ⟨0, 0, [(1,1),(8,-1),(19,-1),(44,1),(83,1)]⟩),
  (scl [62,89,44,1,37,19,8], ⟨0, 0, [(1,1),(19,-1),(44,1),(89,-1)]⟩),
  (scl [51,55,161,44,1,37,19], ⟨0, 0, [(1,1),(19,-1),(37,1),(44,1),(51,1),(55,1),(161,-1)]⟩),
  (scl [55,50,44,1,37,19], ⟨0, 0, [(1,-1),(19,1),(50,1),(55,-1)]⟩),
  (scl [62,87,50,1,37,24,19,8], ⟨0, 0, [(8,-2),(19,1),(50,1),(87,1)]⟩),
  (scl [62,86,50,1,37,24,19,8], ⟨0, 0, [(8,-1),(19,1),(62,-1),(86,1)]⟩),
  (scl [62,85,50,19,8], ⟨0, 0, [(8,-2),(19,1),(50,1),(62,-1),(85,1)]⟩),
  (scl [51,69,40,23,123], ⟨0, 0, [(40,1),(51,1),(123,-1)]⟩),
  (scl [75,55,40,28,8], ⟨0, 0, [(40,1),(55,-1),(75,-1)]⟩),
  (scl [51,26,19], ⟨0, 0, [(19,1),(26,-1),(51,-1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  (scl [44,28,8,-13], ⟨13, 1, [(8,1),(28,1),(44,-1)]⟩),
  (scl [70,62,81,47,44,37,19], ⟨0, 0, [(19,1),(37,-1),(47,-1),(62,1),(81,-1)]⟩),
  (scl [70,54,-12], ⟨12, 1, [(54,1),(70,1)]⟩),
  (scl [19,11], ⟨0, 0, [(11,-1),(19,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [51,35,19], ⟨0, 0, [(19,1),(35,-1),(51,-1)]⟩),
  (scl [47,34,21,9], ⟨0, 0, [(9,-1),(21,1),(34,1),(47,-1)]⟩),
  (scl [36,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(36,1)]⟩),
  (scl [50,26,16,8], ⟨0, 0, [(8,-1),(16,1),(26,-1),(50,1)]⟩),
  (scl [80,127,-50,128], ⟨50, 1, [(80,-1),(127,-1),(128,1)]⟩),
  (scl [62,84,47,8], ⟨0, 0, [(47,-1),(62,1),(84,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [44,28,-92], ⟨92, 1, [(28,-1),(44,1)]⟩),
  (scl [52,1,28,8], ⟨0, 0, [(1,1),(8,-2),(52,1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  (scl [52,44,28,9], ⟨0, 0, [(9,-1),(52,1)]⟩),
  (scl [120,50,33,16], ⟨0, 0, [(33,-1),(50,1),(120,1)]⟩),
  (scl [32,24], ⟨0, 0, [(24,-1),(32,1)]⟩),
  (scl [49,26,16], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [48,35,9], ⟨0, 0, [(9,-1),(35,1),(48,1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [40,26,8], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,1)]⟩),
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [30,9,-127], ⟨127, 1, [(9,1),(30,1)]⟩),
  (scl [51,38,21,9], ⟨0, 0, [(9,-1),(21,1),(38,-1),(51,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-2],[281,285]),
  (scl [-17],[284,287]),
  (scl [-46],[284,289]),
  (scl [54,-33],[281,284,290]),
  (scl [60,-34],[281,293]),
  (scl [55,-34,-21],[281,294]),
  (scl [91,-37,-23,-16],[281,284,295]),
  (scl [59,-37,-16],[281,296]),
  (scl [54,-37,-16],[281,284,297]),
  (scl [-37,-25,-16],[284,298]),
  (scl [55,-38,-21],[281,284,301]),
  (scl [60,-38],[281,284,302]),
  (scl [75,-47],[281,303]),
  (scl [-64,-43,-21],[281,284,304]),
  (scl [-128,-45],[281,284,305]),
  (scl [-128,47,-21],[281,284,306]),
  (scl [69,-40],[281,307]),
  (scl [-14],[284,308]),
  (scl [-115,-128,-32],[281,284,309]),
  (scl [-128,-120,-32,-21],[281,310]),
  (scl [58,-32],[281,311]),
  (scl [71,-16],[281,312]),
  (scl [44,-128,-16],[281,313]),
  (scl [-128,-37],[283,281,314]),
  (scl [-50,-48],[284,315]),
  (scl [-129,-47,-21,-9],[281,284,316]),
  (scl [-49,-37,-8],[284,321]),
  (scl [-38,-25],[284,328])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-38,-26,-21],[284,333]),
  (scl [-39,-30,-8],[284,334]),
  (scl [-35,-30,-21,-8],[284,335]),
  (scl [-39,-28,-16,-8],[284,342]),
  (scl [-35,-28,-21,-16,-8],[284,343]),
  (scl [-72],[281,284,346]),
  (scl [-127,-67,-21],[281,284,347]),
  (scl [65,-40],[281,284,348]),
  (scl [-75,47],[281,350]),
  (scl [-128,-30,-13],[281,351]),
  (scl [-15],[284,354]),
  (scl [-18],[284,355]),
  (scl [-80,-47],[281,284,356]),
  (scl [67,-48,-16],[281,357]),
  (scl [70,-41],[281,361]),
  (scl [66,-47,-16],[281,362]),
  (scl [-80,-42,-16],[284,366]),
  (scl [-60,-25],[281,394]),
  (scl [-44,-9,144],[281,423]),
  (scl [-51,-104,-28],[281,426]),
  (scl [-116,-51,-8],[281,427]),
  (scl [-51,-117,-8],[281,428]),
  (scl [-53,-144,-37,-9],[281,429]),
  (scl [-62,-9],[281,430]),
  (scl [-163],[281,431]),
  (scl [-40,-34],[284,441]),
  (scl [-40,-35,-21],[284,442]),
  (scl [-44,-34],[284,445])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-44,41],[284,447]),
  (scl [-47,-28,-21],[282,284,448]),
  (scl [-49,-44,16],[284,449]),
  (scl [44,-41],[284,450]),
  (scl [-44,-25],[284,452]),
  (scl [-40,-26,-21],[284,453]),
  (scl [-40,-25],[284,454]),
  (scl [-47,-21,127],[284,456]),
  (scl [-65,-44],[284,458]),
  (scl [-124,-49,-40,-23,-21],[284,459]),
  (scl [-49,-33,-16],[283,284,470]),
  (scl [-41,-16,127],[284,471]),
  (scl [-41,-28,-16],[282,284,473]),
  (scl [-127,-39,-16],[284,474]),
  (scl [-57,-81,-16],[284,475]),
  (scl [-81,-41,-21,-16,128],[284,477]),
  (scl [-128,-81,-34,-21,-16],[284,479]),
  (scl [-81,-42,-21,-16,139],[284,480]),
  (scl [-42,-21,-16,140],[284,482]),
  (scl [62,-13],[281,491]),
  (scl [-94,-49],[281,493]),
  (scl [-127,-102,-21],[281,496]),
  (scl [-51,-103],[281,504]),
  (scl [-127,128],[281,505]),
  (scl [-127,-8,178],[281,506]),
  (scl [-51,-127,-97,101],[281,507]),
  (scl [-51,-127,-119,-129],[281,508]),
  (scl [-115,-141,-37],[284,519])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-45,-37,-13],[284,520]),
  (scl [55,-47,-13],[281,527]),
  (scl [-51,-42],[284,528]),
  (scl [-43,-37,-13],[284,529]),
  (scl [-37,-25],[284,530]),
  (scl [-99,-141,-22],[281,284,531]),
  (scl [-70,-47,-21,-13],[281,535]),
  (scl [-127,-69,-13],[281,536]),
  (scl [-51,-69,-21,-13],[281,537]),
  (scl [-80,-48],[281,541]),
  (scl [-79,-48],[281,542]),
  (scl [-88,-44],[281,544]),
  (scl [-82,-44],[281,545]),
  (scl [-96,-47],[281,546]),
  (scl [-141,160],[281,547]),
  (scl [-95,-47],[281,548]),
  (scl [-102,-30,-21,-13],[281,552]),
  (scl [-103,-21],[281,553]),
  (scl [56,-48,-13],[281,555]),
  (scl [-96,-48],[281,556]),
  (scl [-95,-48],[281,557]),
  (scl [86,-42,-28],[281,558]),
  (scl [-80,-120,-141,-28,-8],[281,559]),
  (scl [-80,-119,-141,-8],[281,563]),
  (scl [-79,-105,-28],[281,567]),
  (scl [-128,-29,178],[281,570]),
  (scl [-36,-30,-8],[284,576]),
  (scl [-60,-66,-47,-28,-8],[284,578])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-60,-69],[284,579]),
  (scl [-60,-71,-127],[284,580]),
  (scl [-71,-55,-50],[284,585]),
  (scl [-127,-69,-55,-50],[284,586]),
  (scl [-69,-34],[284,587]),
  (scl [-60,-45,-8],[1064,589]),
  (scl [-69,-39],[281,602]),
  (scl [-69,-45],[281,610]),
  (scl [-67,-35],[281,613]),
  (scl [-78,-87,-50,-23,-13],[281,616]),
  (scl [-74,-87,-23,-13],[281,618]),
  (scl [-51,-104,-23,-13],[281,621]),
  (scl [-81,-50],[281,622]),
  (scl [-67,42],[281,624]),
  (scl [-104,-21],[281,625]),
  (scl [-128,-99],[284,628]),
  (scl [-100],[281,284,629]),
  (scl [-51,-95],[281,284,630]),
  (scl [-51,-96],[281,284,631]),
  (scl [-101,-8],[284,632]),
  (scl [-79,-66],[284,634]),
  (scl [-80,-66],[284,635]),
  (scl [-128,-95,-42,-34,-178],[284,636]),
  (scl [-96,-42],[281,637]),
  (scl [-127,-98,-42,-34,-178],[281,284,638]),
  (scl [-127,-97,-42,-34,-178,177],[284,639]),
  (scl [-127,-97,-42,-34,-178,179],[284,640]),
  (scl [-127,-97,-42,-34,-178,202],[284,641])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-159,-28,141],[281,646]),
  (scl [-120,-47,-8,159],[281,284,647]),
  (scl [-118,-47,-28],[281,284,648]),
  (scl [-44,-36],[284,649]),
  (scl [-83,-160,-141,-23,-13],[284,650]),
  (scl [-89,-160,-141,-23,-13],[284,651]),
  (scl [-93,-141,-23,-13],[284,652]),
  (scl [-85,-160,-50,-23,-13],[284,653]),
  (scl [-94,-160,-141,-22],[284,654]),
  (scl [-106,-160,-141,-37,-22],[284,655]),
  (scl [-107,-160,-141,-50,-37,-22],[284,656]),
  (scl [-108,-160,-141,-50,-37,-22],[284,657]),
  (scl [-111,-50,-37],[284,658]),
  (scl [-112,-160,-141,-37,-22],[284,659]),
  (scl [-113,-160,-141,-37,-22],[284,660]),
  (scl [-109,-160,-50,-37,-22],[284,661]),
  (scl [-110,-141,-50,-37,-22],[284,662]),
  (scl [-114,-141,-37,-22],[284,663]),
  (scl [-98,-50,-28],[284,664]),
  (scl [-97,-50,-28],[281,284,665]),
  (scl [-96,-50,-8],[281,284,666]),
  (scl [-99,-28],[281,284,667]),
  (scl [-94,-28],[281,284,668]),
  (scl [-95,-50,-28],[281,284,669]),
  (scl [-106,-160,-141,-23],[284,670]),
  (scl [-107,-160,-141,-23,-21],[284,671]),
  (scl [-108,-160,-141,-23,-21],[284,672]),
  (scl [-111,-21,-13],[284,673])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-112,-160,-141,-23],[284,674]),
  (scl [-113,-160,-23],[284,675]),
  (scl [-109,-160,-23,-21],[284,676]),
  (scl [-110,-141,-23,-21],[284,677]),
  (scl [-114,-141,-23],[284,678]),
  (scl [-96,-160,-141,-22,-21],[284,679]),
  (scl [-95,-160,-141,-22,-21],[284,680]),
  (scl [-73],[284,681]),
  (scl [-127,-13,34],[284,682]),
  (scl [-68],[281,284,686]),
  (scl [-98,-21,-8],[284,687]),
  (scl [-99,-25,-13,-8],[281,688]),
  (scl [-97,-21,-8],[281,284,689]),
  (scl [-94,-25,-13],[281,284,690]),
  (scl [-66,-26,-8],[281,691]),
  (scl [-42,-37,-21,-13],[284,692]),
  (scl [-56,-69,-21],[284,693]),
  (scl [-66,-43],[281,694]),
  (scl [-79,-42],[281,284,695]),
  (scl [-48,-37,-21,-8],[284,696]),
  (scl [-48,-44,-37,-24,-21],[284,697]),
  (scl [-48,-37,-8],[284,698]),
  (scl [-10],[284,699]),
  (scl [-61],[283,281,700]),
  (scl [-81,-48,140],[281,284,701]),
  (scl [81,-21],[281,702]),
  (scl [-105,-48,-29],[283,284,703]),
  (scl [-118,-48,-23],[281,284,704])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-55,-48,-16],[283,281,705]),
  (scl [-106,-151],[284,706]),
  (scl [-112,-150,-16],[284,707]),
  (scl [-150,149],[284,708]),
  (scl [-115,-140,-32],[284,709]),
  (scl [-153,154],[281,710]),
  (scl [-120,-48,-37],[284,711]),
  (scl [-71,16],[281,713]),
  (scl [-51,-66,16],[281,284,714]),
  (scl [-105,-98],[284,715]),
  (scl [-51,-127,-105,129],[281,716]),
  (scl [-97,105],[281,284,717]),
  (scl [-127,-93,-16,138],[281,284,718]),
  (scl [-51,-102,-22],[281,719]),
  (scl [-138,-140],[282,281,721]),
  (scl [-102,-47,-28],[281,284,724]),
  (scl [-65,40],[281,284,725]),
  (scl [-140,139],[281,727]),
  (scl [-140,-28,152],[281,729]),
  (scl [-102,-28,-21],[281,731]),
  (scl [-127,49],[284,732]),
  (scl [-94,-140],[281,284,734]),
  (scl [-92,-21,-16,97],[281,284,735]),
  (scl [-91,92],[281,284,736]),
  (scl [-92,-140,-16,138],[281,737]),
  (scl [-105,-87,-16],[284,738]),
  (scl [-105,-86,-16],[281,284,739]),
  (scl [-86,-21,93],[281,740])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-99,-140],[281,284,741]),
  (scl [-97,-21,101],[281,742]),
  (scl [-101,-120,-140,-23,-21],[284,743]),
  (scl [91,-92],[281,284,744]),
  (scl [-69,-43,-21],[281,284,745]),
  (scl [-70,-43,-21],[281,746]),
  (scl [-53,-115,-44],[281,284,747]),
  (scl [-59,-40],[281,748]),
  (scl [-43,-30,-21,-16,150],[281,284,749]),
  (scl [-43,-25,-21,-16,150],[281,284,750]),
  (scl [67,-45,-21],[281,751]),
  (scl [-111,-120],[284,752]),
  (scl [-59,33],[281,753]),
  (scl [-52,-39,-16],[281,284,754]),
  (scl [-58,32],[281,755]),
  (scl [-75,-21,-16,41],[281,756]),
  (scl [-44,-16,128],[281,757]),
  (scl [-53,-25],[281,758]),
  (scl [-52,-43,-21,-16,-8],[281,284,759]),
  (scl [-53,-43,-21,-8],[281,284,760]),
  (scl [-56,-43,-8],[281,761]),
  (scl [-54,-43,-21,-8],[281,762]),
  (scl [-43,-21,-16,153],[281,284,763]),
  (scl [78,-92,-34,-29],[281,765]),
  (scl [-87,-35,-25,-16],[284,769]),
  (scl [-154,-152],[282,281,770]),
  (scl [-101,-154,152],[281,284,771]),
  (scl [-49,-38,-16],[284,772])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-92,-49,-16,28],[284,773]),
  (scl [-49,128],[281,284,774]),
  (scl [-54,-49,-16],[1255,775]),
  (scl [-53,-39],[284,776]),
  (scl [-102,-93,-153,-21,-16],[284,777]),
  (scl [-83,-153,-16],[284,778]),
  (scl [-85,-153,-21,-16],[284,781]),
  (scl [-89,-153,-16],[284,782]),
  (scl [-84,-153,-21,-16],[284,783]),
  (scl [-104,-86,-16],[284,784]),
  (scl [-51,-21,128],[281,786]),
  (scl [-77],[281,1066,787]),
  (scl [70,-49,-16],[281,788]),
  (scl [-102,-22,-21],[281,792]),
  (scl [-87,-153,-151,-39,-21],[281,797]),
  (scl [-87,-38,-23,-21],[284,800]),
  (scl [-117,-152,-139,-33,-21,-16],[281,801]),
  (scl [-116,-152,-139,-33,-21,-16],[281,802]),
  (scl [-119,-152,-33,-21,-16],[281,803]),
  (scl [-111,-139,-32,-21],[281,284,804]),
  (scl [-106,-152,-139,-32],[281,284,805]),
  (scl [-108,-152,-139,-32,-21],[281,284,806]),
  (scl [-113,-152,-32],[284,807]),
  (scl [-110,-152,-32,-21],[281,284,808]),
  (scl [-107,-152,-139,-32,-21],[281,284,809]),
  (scl [-114,-152,-32],[281,284,810]),
  (scl [-112,-152,-139,-32],[281,284,811]),
  (scl [-91,-41,28],[281,813])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-141,-41,-21,-8,201],[281,816]),
  (scl [-141,-41,-8,176],[281,817]),
  (scl [-141,-28,159],[281,818]),
  (scl [-111,58,-49,-21],[281,822]),
  (scl [-128,-28],[282,281,823]),
  (scl [-128,-31,-16],[281,824]),
  (scl [-128,-117,-32,-21],[281,825]),
  (scl [-128,-118,-32,-22,-21],[281,826]),
  (scl [-116,-128,-32,-22,-21],[281,827]),
  (scl [-128,-119,-32,-22,-21],[281,828]),
  (scl [-114,-128,-151,-49],[281,829]),
  (scl [-53,-109,-128,-49,-22,-21,-16],[281,833]),
  (scl [-52,-109,-128,-49,-22,-21],[281,838]),
  (scl [-52,-115,-49],[281,842]),
  (scl [-59,-67,-118,-28,-21,-16],[284,844]),
  (scl [-127,-138,-32,-21,-16,148],[284,846]),
  (scl [-49,-30,-16],[284,848]),
  (scl [-69,-55,-21],[284,859]),
  (scl [-71,-127,-55,-21],[284,860]),
  (scl [-57,-127,-69,-21],[284,861]),
  (scl [-53,-65,-8],[284,862]),
  (scl [-70,-53,-8],[284,863]),
  (scl [-63,-127,-69],[284,864]),
  (scl [-71,-54,-127,-8],[284,865]),
  (scl [-54,-69],[284,866]),
  (scl [-40,-31],[284,868]),
  (scl [-71,-57,-21],[284,870]),
  (scl [-45,-28,-9],[284,872])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-144,-140],[281,873]),
  (scl [-42,-28,-21,-9],[284,874]),
  (scl [-140,-42,-21,-9],[284,875]),
  (scl [-42,-37,-21,-9],[284,876]),
  (scl [-42,-38,-21,-9],[284,877]),
  (scl [-43,-37,-21,-8],[284,878]),
  (scl [-117,-48,-23,-21],[284,879]),
  (scl [-48,-28,-21,-8],[284,880]),
  (scl [-117,-48,-42,-24,-21],[281,284,881]),
  (scl [-118,-42,-24],[281,284,882]),
  (scl [-116,-48,-42,-24,-21],[281,284,883]),
  (scl [-119,-42,-24],[284,884]),
  (scl [-48,-38,-24,-21,138],[281,284,885]),
  (scl [-60,38],[281,284,886]),
  (scl [-116,-48,-23,-21],[281,284,887]),
  (scl [-48,-37,-21,-9],[284,888]),
  (scl [-128,-36,-21],[284,890]),
  (scl [-60,-64],[284,893]),
  (scl [-87,-38,-24,-21],[284,896]),
  (scl [-91,-38,29],[281,284,897]),
  (scl [-88,83],[284,898]),
  (scl [-75,49,-21],[281,899]),
  (scl [-128,-44,-33,37],[281,901]),
  (scl [44,-126,-128,-21],[281,903]),
  (scl [-81,21],[281,904]),
  (scl [-38,-26],[284,909]),
  (scl [-37,-26],[284,910]),
  (scl [-32,-26],[284,911])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-40,-35],[284,912]),
  (scl [-40,-36],[284,913]),
  (scl [-45,-38],[1255,281,284,915]),
  (scl [-104,-50,-29],[281,916]),
  (scl [-79,-43,-16],[281,284,918]),
  (scl [-127,-84,-50,-16,28],[281,284,919]),
  (scl [-127,-83,-16],[281,284,920]),
  (scl [-127,-108,-151,-50],[284,921]),
  (scl [-127,-107,-151,-50],[284,922]),
  (scl [-127,-109,-151,-50],[284,923]),
  (scl [-110,-127,-151,-50],[281,284,924]),
  (scl [-127,-85,-50,-23,-16],[281,284,925]),
  (scl [-52,-116,-138,-50],[281,927]),
  (scl [-52,-117,-138,-50],[281,928]),
  (scl [-52,-127,-118,-138,-50],[281,929]),
  (scl [-52,-108,-138,-50],[281,284,930]),
  (scl [-52,-113,-138],[281,284,931]),
  (scl [-52,-107,-138,-50],[281,284,932]),
  (scl [-52,-127,-109,-138,-50],[281,284,933]),
  (scl [-110,-52,-127,-138,-50],[284,934]),
  (scl [-53,-108,-138,-50,-16],[281,284,935]),
  (scl [-53,-113,-138,-16],[281,284,936]),
  (scl [-53,-107,-138,-50,-16],[281,284,937]),
  (scl [-53,-127,-109,-138,-50,-16],[281,284,938]),
  (scl [-110,-53,-127,-138,-50,-16],[284,939]),
  (scl [-53,-111,-50,-16],[281,284,940]),
  (scl [-127,-138,-23],[281,941]),
  (scl [-50,-27,-16],[284,942])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-127,-113,-151],[284,943]),
  (scl [-62,-66,-50,-8],[284,944]),
  (scl [-66,-122,-16,-8],[284,945]),
  (scl [-79,-55,-16],[284,946]),
  (scl [-80,-55,-16],[284,951]),
  (scl [-111,-50,-32],[284,962]),
  (scl [-80,-127,-108,-128,-138,-32],[284,963]),
  (scl [-80,-127,-107,-128,-138,-32],[284,964]),
  (scl [-80,-109,-128,-138,-32],[284,965]),
  (scl [-80,-110,-127,-128,-138,-32],[284,966]),
  (scl [-127,-105,-108,-128,-32],[284,968]),
  (scl [-127,-107,-105,-128,-32],[284,969]),
  (scl [-110,-127,-105,-32],[284,970]),
  (scl [-80,-35,-16],[281,284,971]),
  (scl [-79,-35,-16],[281,284,972]),
  (scl [-80,-56,-16],[284,973]),
  (scl [-80,-57,-16],[284,974]),
  (scl [-96,-50,-45,-28,-16],[281,976]),
  (scl [-83,-45,-22,-16],[281,284,978]),
  (scl [-82,-45,-22,-16],[281,284,979]),
  (scl [-87,-50,-22,-16],[284,980]),
  (scl [-86,-50,-22,-16],[281,284,981]),
  (scl [-89,-45,-22,-16],[281,284,982]),
  (scl [-85,-50,-45,-22],[281,983]),
  (scl [-84,-50,-45,-22],[281,984]),
  (scl [-57,-51,-45,-16],[281,284,985]),
  (scl [-51,-117,-45,-32,-28,-16],[281,284,986]),
  (scl [-116,-51,-45,-32,-28,-16],[281,284,987])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-121,-47,-23,-16],[281,284,989]),
  (scl [-122,-47,-45,-23,-16],[281,284,991]),
  (scl [-114,-45,-37,-28,-16],[284,993]),
  (scl [-105,-108,-45,-37,-16],[281,284,996]),
  (scl [-107,-105,-45,-37,-16],[281,284,997]),
  (scl [-106,-45,-37,-28,-16],[281,284,998]),
  (scl [-112,-45,-37,-28,-16],[281,284,999]),
  (scl [-105,-109,-45,-37,-16],[281,1000]),
  (scl [-104,-50,-45,-37,-23,-16],[281,284,1001]),
  (scl [-105,-50,-45,-37,-23,-16],[284,1002]),
  (scl [-102,-95],[284,1003]),
  (scl [-102,-96],[284,1004]),
  (scl [-80,-95],[284,1005]),
  (scl [-127,-104,-128,-87,-16],[284,1006]),
  (scl [-127,-104,-85,-16],[284,1007]),
  (scl [-102,-85,-16],[284,1008]),
  (scl [-80,-42],[281,284,1010]),
  (scl [-128,-22,138],[281,1011]),
  (scl [-128,127],[281,1012]),
  (scl [-128,-89,90],[281,284,1014]),
  (scl [-101,-22],[284,1016]),
  (scl [-127,-114,-32,-22],[284,1017]),
  (scl [-127,-113,-32,-22],[281,284,1018]),
  (scl [-112,-127,-32,-22],[281,284,1019]),
  (scl [-57,-50,-40],[281,284,1020]),
  (scl [-63,-44],[281,284,1021]),
  (scl [-62,-51,-87,-44,-37,-8],[281,284,1023]),
  (scl [-62,-51,-86,-44,-37,-8],[281,284,1024])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-62,-93,-8],[281,284,1025]),
  (scl [-62,-83,-44,-37,-8],[281,284,1026]),
  (scl [-62,-89,-44,-37,-8],[281,284,1027]),
  (scl [-51,-55,-161,-44,-37],[281,284,1028]),
  (scl [-55,-50,-44,-37],[281,284,1029]),
  (scl [-62,-87,-50,-37,-24,-8],[281,284,1030]),
  (scl [-62,-86,-50,-37,-24,-8],[281,284,1031]),
  (scl [-62,-85,-50,-8],[284,1032]),
  (scl [-51,-26],[284,1035]),
  (scl [-70,-62,-81,-47,-44,-37],[284,1038]),
  (scl [-70,-54],[283,1039]),
  (scl [-11],[284,1040]),
  (scl [-51,-35],[284,1042]),
  (scl [-52,-28,-8],[281,1052]),
  (scl [-240,-241,-243,-242],[1065,1103,283,1081,1102,228,279,6,7,286]),
  (scl [-16,-241,-242,-243],[1102,1081,283,1495,1254,282,1498,286,345,6,102,215,227,5,8,497,352,1165,1190,20,13,821,1326]),
  (scl [-241,-242,-243],[282,1254,1495,283,1081,1102,1065,1103,1498,1499,7,178,132,262,278,6,8,318,352,1165,1190,5,13,497,1326,20,821]),
  (scl [-21,233,-13,-226,-242,-243],[1097,1241,349,1276,286,1267,494,352,13,1150,538,1326,1268,483,1156,1189,1078,1079,1123,1154,11,15,275]),
  (scl [-128,233,-13,-226,-242,-243],[282,1254,1495,1097,1241,318,1501,8,117,5,379,1291,349,1276,286,1267,494,1139,1078,1348,1474,380,1343,1280,905,513,1240,1155,425,590,13,1391,1311,620,1429,369,11,15,275]),
  (scl [-45,230,-50,128,-13],[1050,1049,1317,384,1143,495,499,322,375,1148,10]),
  (scl [44,45,231,42,43,40],[1123,11]),
  (scl [-28,95,239,96,-50,101],[1192,1225,1226,1222,1223,19]),
  (scl [-50,233,-13,-226,-242,-243],[282,1254,1495,1066,1097,1241,1502,1317,318,1501,8,117,5,1195,1396,349,1276,286,1267,494,1139,1088,360,370,615,620,1224,1429,12,1189,277,258,247,17,1468,1505,380,1504,407,1183,1503,15,238]),
  (scl [-45,230,36,35,34,38,-13],[499,322,375,1148,10]),
  (scl [233,-13,-226,-242,-243],[1495,1254,282,1066,499,349,322,318,1501,8,1396,117,5,1502,1143,1317,495,384,1506,13,359,367,368,1150,538,1496,1048,17,276,277,244,12,1149,1507,1504,380,412,10,484,522,524,525,526,523,1346,2]),
  (scl [-228,-44,-13,-226,-242,-243],[1066,1120,611,571,1106,1207,286,1122,1119,412,403,1508,499,1139,322,280,242,256,10,12,1493,1104,363,17]),
  (scl [-44,-13,-226,240,-242,-243],[1066,1495,1254,282,1508,499,322,318,286,319,403,412,1119,1120,1122,1207,611,571,1509,8,1165,1190,1257,1127,12,130,269,5,10,497,406,20]),
  (scl [-37,49,-21,44,-233,-13,-226,-242],[1066,1495,1254,282,1280,1127,349,318,1148,1151,1247,1504,271,123,12,5,1251])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-48,-21,44,-13,-226,-242,-243],[1097,1241,349,1276,286,1267,494,424,554,1166,571,1189,608,627,1248,436,15,1504,275]),
  (scl [-42,37,38,34,230,-21,-13],[499,322,432,433,434,10]),
  (scl [-43,37,38,34,230,-21,-13],[499,322,391,540,543,10]),
  (scl [49,230,48,-21,44,-233,-13,-226,-242],[1066,349,384,1280,495,1127,1511,12,271,1513,1189,1514,1298,1504]),
  (scl [-49,-21,44,-233,-13,-226,-242],[1097,1241,1257,349,1276,286,1267,494,1139,422,425,443,492,590,1504,1189,1180,633,273,15]),
  (scl [-21,44,-13,-226,-242,-243],[1066,1508,1512,1516,1280,1515,1127,269,12]),
  (scl [-47,237,81],[1104,363,17]),
  (scl [-48,237,81],[1157,1158,17]),
  (scl [-13,-226,240,-242,-243],[1066,349,1508,1510,1517,8,1396,280,250,256,1518,1519,12,422,425,1504,1250,1472,17]),
  (scl [-40,-50,38,37,39,230,224],[1495,1254,282,1050,1049,1385,1068,440,612,10,5,389]),
  (scl [-50,38,-49,231,230,224],[1495,1254,282,1385,1068,1317,1087,603,425,422,620,1049,1050,1521,1504,1122,1394,345,10,5,389]),
  (scl [-49,233,231,230,224,13,240],[1495,1254,282,1317,1474,595,1522,13,1142,905,1190,1079,821,20,497,1270,5,1089]),
  (scl [-51,128,237],[367,368,1326,17,1396]),
  (scl [-226,240,-243,-242],[1066,283,1081,1102,1520,6,49,162,168,173,175,176,1523,1280,1474,1524,13,1088,360,12]),
  (scl [-50,127,-16,-242,-243],[283,1081,1102,1066,1495,1254,282,1474,1304,1317,1131,286,6,345,288,1088,352,360,615,620,1049,1050,8,12,198,96,201,5,11,389,375,588,1402,1073,329,419,10]),
  (scl [-21,-8,230,231,44,-16,240],[389,288,1165,1190,1257,497,20,406,730,1471,472,1137,382,1189,1069,1074,1298,1504,391,594,331,332,10]),
  (scl [21,-233,49,-225,-242,-243],[1066,8,1396,280,208,1519,12,1518]),
  (scl [-48,-21,-16,240],[1257,1190,1165,364,1256,1137,1274,1284,730,767,20]),
  (scl [-233,127,240,-242,-243],[283,1081,1102,1065,1103,1066,1495,1254,282,1525,7,1474,1304,1317,286,6,345,1528,1127,1529,12,96,221,5,1527,226]),
  (scl [127,240,-242,-243],[1065,1103,283,1081,1102,1495,1254,282,1525,7,286,6,345,288,1474,1131,1304,1526,1530,13,1150,538,1326,1496,1048,1524,8,100,196,204,5,11,389,375,588,1402,1073,329,419,10]),
  (scl [21,240,-242,-243],[283,1081,1102,1065,1103,1495,1254,282,1525,7,1531,1280,857,611,850,1207,1360,847,1130,467,1056,1143,1349,1348,1087,286,595,1133,6,345,1500,8,1396,905,198,10,340,341,389,457,1060,1082,5,86,100,75,9,13,1473,831,1477,1478,1479,370,1433,17,1434,1435,1436,1437,21]),
  (scl [240,-242,-243],[1065,1103,1525,7,1531,1143,1280,1348,1316,1532,1165,1190,821,767,20]),
  (scl [-127,-8,-16,-21,-240],[283,1081,1102,1192,1255,389,1302,1244,1242,1195,1085,372,371,286,6,1257,1134,1133,1143,1280,595,1177,791,1362,1367,867,1144,1087,1191,1388,1136,1140,1130,1328,444,1193,1194,819,820,10,608,19,14,223]),
  (scl [-230,-233,49,47,97,98,101,-225,-81,-240,-242],[1066,1192,224,220,12,1167,1168,1256,1281,1288,19]),
  (scl [-43,230,-8,-21],[389,391,594,1377,331,332,1092,376,908,10]),
  (scl [-36,43,-233,44,49,47,-225,40,-240],[1066,433,614,889,1504,12,225]),
  (scl [-39,-8,-16,-21,-240],[283,1081,1102,1066,352,1534,1474,1326,13,512,481,1317,1127,323,320,286,6,326,331,1093,338,1095,373,432,9,364,217,12]),
  (scl [-35,43,-233,44,49,47,-16,-21,-240],[283,1081,1102,1066,286,6,288,434,436,364,1504,12,225])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [37,38,35,39,36,230,32,-16],[1385,1068,472,10]),
  (scl [-37,43,-8,-16,-21,-240],[283,1081,1102,1066,352,1534,1474,1326,13,1304,1317,1127,286,6,288,1257,1072,1073,1251,685,588,12,1504,225]),
  (scl [-16,-21,-242,-243],[1102,1081,283,1495,1254,282,1066,1257,352,1533,286,288,345,6,101,5,320,323,389,1195,1242,1244,1534,1474,1127,512,1317,1304,1326,481,13,1535,1536,1537,1538,1539,1541,1540,1074,1091,1092,336,344,390,392,1260,9,12,217]),
  (scl [-21,-242,-243],[1103,1065,1102,1081,283,1495,1254,282,1066,1533,1542,7,177,131,6,318,322,1139,499,1508,1517,5,319,403,412,1119,1120,1122,1207,539,380,1127,571,12,268,10,484,516,517,1162,1344,1345,1346,3]),
  (scl [-13,-242,-243],[1103,1065,1543,8,1533,286,7,261,1508]),
  (scl [49,-242,-243],[283,1081,1102,1065,1103,1533,1544,6,177,7,1543,8,214,1280,1474,1528,1524,1526,13]),
  (scl [-242,-243],[282,1254,1495,1065,1103,283,1081,1102,1533,1543,8,1544,6,101,177,198,7,345,1545,5,603,1317,857,467,1130,1315,1090,389,1086,611,10,1207]),
  (scl [-32,-240,-49,21,-16,-225,-243],[1495,1254,282,8,214,1317,1474,905,1348,849,1360,847,1056,1396,345,340,341,389,457,1060,1082,5,81,55,74,9,13,1473,831,1477,1478,1479,370,1433,17,1434,1435,1436,1437,21]),
  (scl [-240,-49,21,-16,-225,-243],[1495,1254,282,1255,1317,1086,1207,1474,905,1328,608,583,1130,1300,857,611,1087,1085,1061,1318,1315,603,8,372,371,345,1547,1302,1540,190,193,62,13,5,1178,574,1365,819,14]),
  (scl [-8,55,234,59,60,-70,54,-128,-71],[1255,608,583,372,371,389,574,1365,1302,819,14]),
  (scl [-178,58,55,234,-49,-16],[1255,1328,608,583,1130,1300,1085,1061,1318,1317,372,371,819,820,14]),
  (scl [-22,-52,-50,241,-49,242],[1357,1317,1474,1473,831,840,841,926,1412,1413,1414,1415,1416,1417,1418,1419,22,21,1299]),
  (scl [-104,93,85,238,84,-49,-16],[1317,1086,1160,1159,1474,1406,1348,1316,857,1343,1085,599,1475,1325,1469,18]),
  (scl [-23,238,103,102,-50,240,-49,-16],[1317,1348,1474,1405,1086,1160,1159,1406,1316,857,1343,1085,599,1475,1426,1411,1272,1552,20,1285,1286,18]),
  (scl [-53,-22,-50,241,-49,-16],[1317,831,1473,1086,1474,1294,835,836,1420,1421,1422,1423,1424,1425,21]),
  (scl [-230,-49,21,-16,-225,-243],[1495,1254,282,1255,1548,1317,1474,905,1328,608,583,1130,1300,1348,1085,1061,849,1360,847,1318,1056,1396,8,372,371,345,1546,191,195,196,197,13,370,1427,1178,17,1013,1015,1549,503,5,481,50,61,1553,9,1473,831,1551,1554,14,1302,1082,1433,1477,1478,1479,1434,1435,1436,1437,21]),
  (scl [-138,-80,111,241,-32,-49,-16],[1317,1082,1474,845,1434,1435,1436,1437,1262,712,1261,1354,1428,21]),
  (scl [85,238,93,103,102,84,240,-49,-16],[1317,1086,1160,1159,1474,1406,1348,1316,857,1343,1085,599,1475,1552,20,1285,1286,18]),
  (scl [-49,21,-16,-225,-243],[1495,1254,282,1396,8,345,603,1317,1056,857,467,1130,1315,847,1360,849,1087,1348,1474,1086,611,905,1207,1548,1555,10,340,341,389,457,1060,1082,5,81,80,76,13,370,1405,1433,17,1013,1015,1556,1473,1272,9,54,1557,1470,956,20,1439,1438,958,1440,959,957,21,960]),
  (scl [-50,21,-16,-225,-243],[1066,1495,1254,282,1255,1558,1280,1474,1304,1131,1396,8,1085,372,371,345,288,1088,360,370,615,620,1049,1050,1178,12,210,201,72,17,11,5,1443,1444,375,588,1181,1402,389,1073,388,419,1305,851,1302,1540,1300,14,195]),
  (scl [-232,50,128,-228,-225,-243],[209,210,13,1524]),
  (scl [-48,50,81,-228,-225,-243],[359,1519,13,213]),
  (scl [-8,-45,230,36,35,-16],[1402,375,389,588,1540,1073]),
  (scl [21,-16,-225,-243],[1066,1495,1254,282,345,288,8,1396,1558,1280,1474,1131,1304,1559,1560,1561,12,317,437,439,1041,1518,196,204,11,1562,80,5]),
  (scl [-42,36,35,230,-8,-21,-16],[389,1257,432,856,684,465,1075,1540]),
  (scl [36,35,230,-8,47,-21,-16,-225],[1066,1536,1079,1304,596,1143,512,497,389,323,320,352,1326,13,1317,478,1257,1190,1165,288,1562,1564,364,11,12,216,225,20,406,1279,1471,382,1074,1540,326,331,1093,338,373,9]),
  (scl [-36,43,-8,47,-21,-16,-225],[1066,1079,1304,596,1143,512,323,320,352,1326,13,1317,478,288,324,330,337,433,575,1174,614,889,1044,11,9,12,216]),
  (scl [230,-8,47,-21,-16,-225],[1066,1079,1304,596,1143,512,323,320,352,1326,13,1317,478,288,1536,1566,1565,325,332,339,1096,434,436,327,1094,364,11,9,12,216])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [42,-8,47,-21,-16,-225],[1066,1255,1567,389,1302,497,352,1079,1326,13,1304,1317,478,1085,1370,1257,1190,1165,372,371,288,1189,364,1298,12,220,218,219,20,11,406,1471,594,1306,1307,1308,1309,472,382,1092,1300,1385,14]),
  (scl [-8,47,-21,-16,-225],[1192,352,1079,1326,13,1257,1190,1165,1195,497,1242,1244,1567,1568,1137,1138,1199,730,1281,1288,20,790,19,222]),
  (scl [-230,47,-21,-16,-225],[282,1254,1495,1066,345,1569,5,352,1079,1326,13,1317,88,87,1529,12]),
  (scl [-42,240,-21,-16],[1257,1190,1165,1137,1138,730,1274,1284,20,767]),
  (scl [-58,26,22,28,229,-16],[378,1302,481,435,457,609,900,1060,9]),
  (scl [-27,33,37,38,32,36,230],[1385,1068,325,373,10]),
  (scl [-30,37,38,32,-87,-43,230,-21,-16],[472,1385,1068,1310,391,1296,768,712,10,1330]),
  (scl [-31,37,38,32,36,230,-21,-16],[338,339,1540]),
  (scl [29,23,25,31,30,27,26,22,28,229,-16],[481,9]),
  (scl [-29,33,37,38,32,-87,36,230,-21],[1385,1068,569,796,10]),
  (scl [-23,37,38,32,-94,-43,230,-21,-16],[1310,391,794,798,1540]),
  (scl [37,38,26,-94,-87,22,28,-43,229,230,-21,-16],[1385,1068,1572,1084,1310,391,472,1573,1574,1575,1577,1578,1576,1297,1312,712,10,1330]),
  (scl [-37,26,22,28,91,229,-16],[1073,299,415,421,532,1070,1576]),
  (scl [37,26,-16,-94,-87,22,28,-43,229,230,-21],[1579,1091,336,390,392,1331,1390,1576,766]),
  (scl [26,-94,-87,22,28,-43,229,230,-21,-16],[1310,1265,1313,1314,1289,1282,1283,1580,1581]),
  (scl [-26,36,230,-21,-16],[331,332,1092,812,815,1540]),
  (scl [-39,29,27,31,30,-99,-87,-43,22,229,28,26,-21,-16],[1310,795,1330,1576,712,1297]),
  (scl [38,-99,-87,-43,22,229,28,37,26,230,-21,-16],[1310,391,1572,1084,472,1574,1575,1573,1577,1584,1540,799,1312,1576]),
  (scl [-99,-87,-16,-43,22,229,28,37,26,230,-21],[1585,1091,336,390,392,1331,1390,1576,766]),
  (scl [-43,22,229,28,37,26,47,-21,-16,-225],[282,1254,1495,1066,1192,1570,345,1569,5,352,1079,1326,13,1317,1190,1165,1085,599,424,1310,12,1265,1321,779,780,1322,1323,1324,95,93,94,1313,1314,1289,1282,1283,767,20,1466,1467,1320,1287,18,720,1582,19,1586]),
  (scl [-99,43,-21,-16,-225],[1066,1495,1254,282,1257,352,345,288,1191,1288,1143,1317,1326,1304,1135,1138,1256,1127,13,1189,12,1569,1298,5,11,92]),
  (scl [-232,47,43,-21,-16,-225],[282,1254,1495,352,1079,1326,13,345,1569,5,1304,478,288,92,95,1571,1189,11,1298]),
  (scl [-48,32,37,230,-21,-16],[472,1105,364,1260,889,1184,432,1069,1074,10]),
  (scl [-22,97,239,94,99,-48],[1192,1168,1167,1476,726,19]),
  (scl [-32,22,229,241,26,-139,-140,-67,-21,-16],[1084,1264,1335,1572,843,1278,1336,1337,1338,1339,1340,1341,1342,21]),
  (scl [-48,47,-21,-16],[283,1081,1102,282,1254,1495,352,1079,1326,13,345,286,6,1569,5,1570,1257,1105,364,424,1256,1529,1137,597,1588,1274,1281,1284,99,97,98,84,1283,767,1271,1591,1592,1590,1071,465,1266,1580,1358,1278,1332,1333,1334,22]),
  (scl [47,-21,-16],[283,1081,1102,1495,1254,282,1066,1190,1165,352,286,6,345,1079,1569,1570,1317,1326,5,13,1593,12,83,95,1589,391,1310,1583,1265,1313,1314,1289,1282,1283,767,20,1279,1329,1580,1587]),
  (scl [-138,-32,-21,-16],[1594,1127,1143,1359,845,1263,712,1])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-32,-21,-16],[283,1081,1102,282,1254,1495,1192,345,1594,1127,1190,1165,1141,1121,1076,1393,1316,767,20,1534,5,1303,814,791,1145,1056,1140,1143,286,6,317,1588,1163,1161,1084,1595,1473,1272,1572,1287,85,785,19]),
  (scl [-107,-21,-16],[1192,282,1254,1495,283,1081,1102,1255,1190,1165,1594,1127,1141,1121,1076,1393,1316,767,20,286,6,345,1534,5,439,462,1072,438,1041,595,1596,1540,82,503,849,1056,894,1360,853,1143,317,1588,1163,1303,814,791,1145,1140,1161,90,19,785,1287,1272,1426,1576,89,1302,1067,1300,409,1085,582,683,1370,372,371,834,839,14]),
  (scl [-109,-21,-16],[1192,282,1254,1495,283,1081,1102,1255,1190,1165,1594,1127,1141,1121,1076,1393,1316,767,20,286,6,345,1534,5,439,462,1072,438,1041,595,1596,1540,82,503,849,1056,894,1360,853,1143,317,1588,1163,1303,814,791,1145,1140,1161,90,19,785,1287,1272,1426,1576,89,1302,1067,1300,409,1085,582,683,1370,372,371,1355,1356,14]),
  (scl [-110,-21,-16],[1192,282,1254,1495,283,1081,1102,1255,1190,1165,1594,1127,1141,1121,1076,1393,1316,767,20,286,6,345,1534,5,439,462,1072,438,1041,595,1596,1540,82,503,849,1056,894,1360,853,1143,317,1588,1163,1303,814,791,1145,1140,1161,90,19,785,1287,1272,1426,1576,89,1302,1067,1300,409,1085,582,683,1370,372,371,832,837,14]),
  (scl [-112,-21,-16],[1192,282,1254,1495,283,1081,1102,1255,1190,1165,1594,1127,1141,1121,1076,1393,1316,767,20,286,6,345,1534,5,439,462,1072,438,1041,595,1596,1540,82,503,849,1056,894,1360,853,1143,317,1588,1163,1303,814,791,1145,1140,1161,90,19,785,1287,1272,1426,1576,89,1302,1067,1300,409,1085,582,683,1370,372,371,836,841,14]),
  (scl [-115,234,58,-44,-49,56,55,54,60,57,-71],[1255,1067,1300,372,371,1294,1357,14]),
  (scl [-21,-16],[283,1081,1102,1495,1254,282,1192,1255,1085,372,371,286,6,345,1165,1190,1370,1594,1076,317,438,439,1121,1127,1161,1163,1041,683,462,853,582,409,1393,1303,1588,1143,595,850,1141,791,1067,1072,1140,1056,1360,849,894,1316,814,1145,1300,767,20,1534,503,5,1596,1302,1540,1347,89,90,91,82,19,785,1287,1272,1426,1576,830,831,789,1597,1598,1599,1600,1601,21,840,835,14]),
  (scl [234,55,23,241,-49,58,-16],[283,1081,1102,1495,1254,282,1255,1084,603,857,611,1130,1315,467,1317,1087,1086,1207,10,1602,1474,905,1328,608,583,1300,1348,1085,1061,849,1360,847,1318,1056,8,372,371,286,6,345,1550,1549,1173,5,58,64,50,13,1427,1576,1551,1554,14]),
  (scl [-234,-230,51,-44,-16],[283,1081,1102,1495,1254,282,1602,1396,8,286,6,345,192,193,188,59,13,5,370,1036,17,481,1013,1015,1403,917,20]),
  (scl [55,241,-49,58,-16],[283,1081,1102,1495,1254,282,1317,1086,1602,1474,905,1084,603,857,611,1130,1315,467,1087,1207,10,1604,1300,1085,1061,1328,1318,1396,8,286,6,345,1603,1549,5,58,62,61,60,13,370,17,1013,1015,1553]),
  (scl [-55,-230,51,-16],[283,1081,1102,1602,1396,8,286,6,1085,1178,1431,1432,13,17,189]),
  (scl [-49,58,-16],[283,1081,1102,1495,1254,282,1084,1602,8,286,6,345,1085,603,1317,857,467,1130,1315,1318,1328,1061,1087,1474,1086,611,1300,905,1207,10,1604,1606,1549,1605,5,63]),
  (scl [-233,-230,49,-16],[283,1081,1102,1066,1602,1396,8,286,6,189,185,1518,1519,12]),
  (scl [-50,-8,234,-230,55,58,-16],[283,1081,1102,1066,1255,1607,1280,1474,1304,1131,1602,1396,8,1085,372,371,286,6,288,1088,360,370,620,12,187,183,615,17,11,1443,1444,588,1305,851,388,1181,14,419,1300]),
  (scl [-230,55,-241,58,-16],[283,1081,1102,1495,1254,282,1066,1255,1607,1280,1474,1304,1131,1602,8,1085,372,371,286,6,345,288,194,63,5,1608,1609,13,359,1150,538,1524,187,184,12,11,1076,588,1181,1453,409,388,419,1305,851,14,1300]),
  (scl [60,33,-47,29,-8,229,230,32,-16],[465,1107,1246,1041,439,323,320,1068,1075,10,1573,326,1093,338,1095,1576]),
  (scl [-60,-47,29,-8,229,-16],[1107,1246,323,320,1109,1175,1385,336,390,392,1576]),
  (scl [-47,-8,229,-237,233,230,58,-16],[283,1081,1102,1607,1280,512,323,320,1474,1304,1131,1084,286,6,1602,1563,8,288,317,360,437,439,1041,1107,13,1562,1430,1246,1142,592,11,203,1612,1611,291,416,417,419,472,460,1576,1275,1111,521,20,1162,1346,988,907,992,23]),
  (scl [-42,233,-16],[358,620,13]),
  (scl [-50,231,-8,42,230,127,-16],[1474,1304,1131,288,615,1049,1050,11,1562]),
  (scl [-237,233,230,-241,58,-16],[283,1081,1102,1495,1254,282,1066,1614,364,1607,1280,1474,1304,1131,1602,8,286,6,345,288,78,182,5,1613,12,200,1615,13,538,1496,1048,11,1562]),
  (scl [-28,239,-45,95,-50,-16],[975,1445,1505]),
  (scl [85,87,86,84,82,83,238,93,89,90,91,92],[18,1392]),
  (scl [-22,238,-45,-50,-16],[1085,599,764,1448,1449,977,1451,1446,1447,1450,1452,1283,1618]),
  (scl [-45,103,102,95,-50,-232,230,-241,32,-16],[283,1081,1102,1495,1254,282,1427,1050,1049,1602,8,286,6,345,375,501,1402,1562,1540,5,1073,299,415,1398,56,71,69,70,1617,1619,1576,1464,1465,20]),
  (scl [-30,-8,36,35,230,32,-16],[1093,336,415,1540]),
  (scl [-31,-50,230,32,-16],[1050,1049,338,390,421,1540]),
  (scl [-28,-8,-80,-50,-232,230,32,-16],[283,1081,1102,561,560,1224,1195,1468,1050,1049,1602,8,286,6,1095,344,1505,1540,211,465,521,1054,562,1171,22])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [233,230,-241,58,-16],[283,1081,1102,1066,1495,1254,282,1607,1280,1474,1304,1131,1084,1602,1396,8,286,6,345,288,1614,364,1616,1518,1524,12,13,370,615,1049,1050,1427,17,1468,1013,1015,1620,11,179,65,5,320,323,512,1045,1621,1622,1623,1576,1073,326,1091,1540]),
  (scl [-233,-241,49,-16],[283,1081,1102,1066,1602,1396,8,286,6,207,212,1518,1519,12]),
  (scl [-241,58,-16],[283,1081,1102,1066,1607,1602,1396,8,286,6,1085,1625,1614,1624,364,1610,582,1431,1432,12,17,187]),
  (scl [-232,-230,58,-16],[283,1081,1102,1495,1254,282,1607,1608,1280,1474,1602,8,286,6,345,187,57,186,1524,5,13,1606,1609]),
  (scl [-230,58,-16],[283,1081,1102,1066,1495,1254,282,1255,1607,1280,1474,1304,1131,1602,1396,8,1085,372,371,286,6,345,288,1608,1614,364,1627,12,1076,317,360,1518,582,409,13,192,184,60,11,5,1453,588,1181,388,419,1305,851,14,1300]),
  (scl [-8,-47,233,58,-16],[283,1081,1102,1602,1396,1518,1041,439,317,1614,1628,1607,1280,1474,1304,1131,8,286,6,288,1613,1562,180,11]),
  (scl [-28,-37,-45,240,-51,-47,241,-16],[995,446,1142,1275,1458,1461,1462,1111,20,994,1459,1460,1463,789,21]),
  (scl [-22,240,-51],[1142,464,1273,466,20]),
  (scl [-47,233,58,-16],[283,1081,1102,1495,1254,282,1614,1628,1626,1607,1280,1474,1304,1131,1084,286,6,1602,1563,1396,8,345,288,317,360,439,1041,1518,13,1492,1629,5,77,53,66,11,375,501,1402,1058,990,1540,1071,1073,299,300,415,465,461,1630,1631,9,469,468,1457,1456,23]),
  (scl [-237,233,58,-16],[283,1081,1102,1066,1495,1254,282,1607,1614,364,1632,12,1628,1280,1474,1304,1131,1602,8,286,6,345,288,68,200,5,1615,13,538,1496,1048,11,1562]),
  (scl [-8,233,58,-16],[283,1081,1102,1066,1633,1602,1396,1607,1280,1474,1524,13,370,17,1084,1628,1622,1427,1050,1049,1614,364,1632,12,8,286,6,320,323,512,1045,1615,1621,1623,179,1576,1073,326,1091,1540]),
  (scl [233,58,-16],[283,1081,1102,1066,1495,1254,282,1628,1607,1280,1474,1304,1131,1084,1602,1396,8,286,6,345,288,1614,364,1632,12,1633,1524,13,370,615,1049,1050,1427,1622,17,1468,1013,1015,1634,5,51,71,65,69,70,11,1619,1617,375,1402,1540,1073,299,415,1398,1576,1464,1465,20]),
  (scl [-224,58,-16],[283,1081,1102,1066,1635,1607,1602,1396,8,286,6,73,67,1518,1519,12]),
  (scl [237,232,49,81],[1066,1518,1519,12]),
  (scl [-31,-48,58,-16],[282,1254,1495,1105,1184,345,1636,5,1253,889,1628,1084,338,390,1540]),
  (scl [-28,-48,58,-16],[282,1254,1495,1105,1184,345,1636,5,1253,889,1628,1084,1095,344,1540]),
  (scl [-48,229,58,-16],[282,1254,1495,1607,1280,345,1636,5,512,323,320,1628,1084,1105,364,889,1253,551,1184,597,1621,1638,1639,1576,326,1091,1540]),
  (scl [232,58,-16],[283,1081,1102,282,1254,1495,1066,345,1636,5,1635,1628,1607,1280,1474,1304,1131,1602,1396,8,286,6,288,1637,181,202,1640,12,317,437,439,1041,11,1562]),
  (scl [-43,35,36,58,-16],[282,1254,1495,283,1081,1102,1255,1602,8,1635,286,6,1641,206,205,345,1636,5,1628,1084,1396,1085,372,371,594,1308,1404,376,598,908,1397,1398,17,10,1300,1385,1444,387,1301,1319,14]),
  (scl [-42,237,-16],[1602,1396,365,1108,17]),
  (scl [-43,36,58,-16],[282,1254,1495,345,1636,5,594,1642,332]),
  (scl [-35,237,-16],[1602,1396,1441,1442,17]),
  (scl [-45,58,-16],[282,1254,1495,283,1081,1102,1602,8,1635,286,6,1641,206,1645,345,1636,5,1628,614,1562]),
  (scl [58,-16],[283,1081,1102,1602,8,286,6,288,1607,1280,1474,1131,1304,1635,1641,206,199,1643,1646,11,391,1644]),
  (scl [44,-232,237,45,-16],[283,1081,1102,282,1254,1495,345,1647,1302,389,5,1602,8,286,6,65,67,1643,288,1086,1504,1524,615,13]),
  (scl [-232,237,45,-16],[283,1081,1102,282,1254,1495,345,1647,1302,389,5,1060,1399,900,609,457,435,378,286,6,1602,1563,1396,8,67,51,1648,1120,1304,1131,1132,905,1576,13,1473,370,906,845,17,712,961,952,953,954,955,23]),
  (scl [-151,-80,126,-128,-16],[283,1081,1102,1647,1302,1474,961,286,6,1602,1563,952,953,954,955,23]),
  (scl [-50,-49,237,-16],[283,1081,1102,282,1254,1495,1317,1474,1348,1647,1302,451,345,389,5,1399,1602,1396,8,286,6,370,906,1405,1433,17,1013,1015,1650,712,845,1473,1272,1572,54,55,56,1557,958,960,1470,956,957,959,20,1439,1438,1440,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [237,45,-16],[283,1081,1102,282,1254,1495,345,1647,1302,389,5,1060,1399,900,609,457,435,378,1602,1396,8,286,6,1649,1637,1317,1348,1474,905,1651,1046,13,17,75,52,967,1576,1473,845,712,947,948,949,950,22]),
  (scl [-128,-237,-16],[283,1081,1102,282,1254,1495,345,1647,1302,389,5,1602,8,286,6,53,78,73,1060,1399,900,609,457,435,378,1348,1474,1082,1576,1280,905,1473,831,1477,1478,1479,13,845,1433,712,1410,1407,1408,1409,21]),
  (scl [45,-16],[283,1081,1102,282,1254,1495,1066,345,1647,1302,389,5,1602,8,286,6,288,1652,73,68,66,1614,364,1653,1317,1304,12,1504,317]),
  (scl [-237,-16],[283,1081,1102,282,1254,1495,1066,1654,422,345,1647,1302,389,5,1399,1602,8,286,6,73,68,53,77,79,1614,364,12,360,13,1631,463,1572,1206,584,1454,1455,22]),
  (scl [-16],[1102,1081,283,1495,1254,282,286,345,6,1602,8,1396,1647,1302,389,1399,5,1654,1078,422,1655,1524,1637,67,51,69,70,13,370,1619,17,1572,1468,1617]),
  (scl [226],[1656,1065,1103,7]),
  (scl [-71],[1656,1267]),
  (scl [-45,66,-232,-50,128],[1097,1658,1241,1657,1102,1081,283,620,1189,352,8,407,408,1183,914,15,146,238,6,1503]),
  (scl [70,230,26,38,34,32,64,-62,40,33,9,45,66,-232,-228,36,35,42,43,127],[1657,1495,1254,282,1097,1658,1241,1276,1189,1106,1120,11,229,107,246,5,15,320,323,512,596,393,405,577,1182,10,421,532,9]),
  (scl [-27,230,38,32,33,36],[532,1573]),
  (scl [-30,-8,230,38,34,32,33,-50],[1050,1049,1093,415,10]),
  (scl [-31,230,38,34,32,33,-50],[1050,1049,338,421,10]),
  (scl [28,229,30,25,29,22,23,31,27,26,-13],[487,9]),
  (scl [-28,-8,230,38,34,-13,-80,-232,-50],[1657,561,560,1224,1195,499,322,1468,352,8,1050,1049,485,1505,413,596,258,10,484,1170,562,1171,22]),
  (scl [-8,230,34,-13,-80,-232,-50,127],[1657,322,499,495,1663,1050,1661,615,620,1049,352,8,1197,1474,1659,318,349,1139,494,623,1660,320,323,379,512,385,1291,1662,1665,380,1343,1664,11,229]),
  (scl [-87,-23,236,-13,76,-50],[1327,1239,360,1100,1185,1186,16]),
  (scl [-23,90,-141,91,82,238,236,-13,76,-50],[1327,1239,1162,1009,1291,360,1100,1210,1208,1209,1211,1667,1618,617,619,16]),
  (scl [230,34,-13,-80,-232,-50,127],[1495,1254,282,1657,623,495,499,349,322,318,1474,1197,1659,568,352,8,1050,1049,620,615,1661,1663,1666,5,114,111,113,107,103,1504,412,420,1120,1124,1160,486,10,487,1343,299,484,1216,1147,1162,518,1668,9,1221,1220,1213,1217,1218,1214,1215,1219,21]),
  (scl [-13,-80,-50,49],[1066,1657,1495,1254,282,1280,1474,1088,360,12,1197,1659,1468,352,8,620,615,318,349,384,1669,105,235,240,5,1504,1195,1224,380,1505]),
  (scl [-44,-28,235,234,230,224,13,66,-50],[1097,1658,1241,1495,1254,282,1116,1255,620,1189,1050,1049,377,399,403,412,1119,1128,1481,1037,15,1385,5,583,608,1494,398,401,1115,600,404,1053,1302,10,14,1488]),
  (scl [-28,231,235,234,230,242,224,13,45,-80,-50],[1495,1254,282,1197,620,615,1671,1504,410,601,612,1521,5,521,560,561,1170,562,1171,22]),
  (scl [-40,28,229,230,224,-50],[1495,1254,282,396,410,1126,455,601,612,1369,1521,5,299,532,1398,320,323,9]),
  (scl [-8,91,-70,-44,238,234,230,-50],[1255,1494,1067,1300,1009,1291,608,583,403,1385,1481,1160,1119,412,1050,1049,389,1036,1365,1302,10,386,1488,14,1485,1486,1022,1484,1491,1489,1490,1618]),
  (scl [-50,49,237],[1066,1102,1081,283,1657,1097,1658,1241,1495,1254,282,1255,1280,1474,1088,352,360,370,615,620,1188,1049,1050,8,12,17,1189,1197,1659,1670,6,27,149,136,145,146,148,133,140,1672,1673,1276,1504,377,399,403,412,1119,1120,1481,15,1385,1343,583,608,1494,1067,1300,1674,5,398,1115,1110,1302,10,1114,386,1488,14]),
  (scl [-9,33,27,26,35,31,36,25,34,30,39,38,229,230,28],[395,397,398,402,9,10,299]),
  (scl [-44,-21,240,229,230,224,28],[1495,1254,282,1257,1190,1165,403,412,420,1119,1120,1124,1207,852,539,855,854,1106,1494,1067,1676,5,389,497,10,20,406]),
  (scl [36,33,39,38,37,24,29,-8,-21,229,230,28],[1385,1068,389,323,320,1573,10,332,339,327,1094,9]),
  (scl [-36,24,29,-8,-21,229,28],[323,320,324,330,337,575,1174,9])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-33,24,29,22,23,229,28],[291,416,417,419,908,9]),
  (scl [38,37,24,29,-8,-21,229,230,28],[320,323,1680,1679,389,1678,1573,326,331,1093,338,9]),
  (scl [-8,44,-21,240,229,230,28,127],[1257,1190,1165,320,323,497,512,596,20,406,1681,1091,1092,336,390,392,9]),
  (scl [-38,-9,-21,235],[1097,1658,1241,612,1276,604,1074,1075,606,1376,581,514,1189,15]),
  (scl [42,70,40,64,44,-21,231,235],[1097,1658,1241,1276,1189,1298,1504,1249,1292,15]),
  (scl [-42,37,38,33,32,-21,230],[1385,1068,432,433,434,10]),
  (scl [42,40,64,44,-21,231,235],[1189,1684,1298,1293,1504]),
  (scl [-232,-225,28,-233,127],[1657,1495,1254,282,144,43,160,170,156,172,163,8,1677,1682,5,398,600,604,612,1683,1686,1375,1685]),
  (scl [-9,-140,-21,-225,28,-233,49],[1066,1657,1372,1280,1687,1127,12,889,424,395,397,398,402,600,612,400,1062,1110,858,1387,902,1057,1374,1504,158,155,164,1683,1385,1573,1068,10,331,338,9]),
  (scl [-8,229,24,38,230,-48,-21,28,127],[512,1251,1681]),
  (scl [229,31,39,24,25,26,27,35,34,33,38,30,230,9,-140,-48,-21,-225,28,-233,127],[1495,1254,282,1657,1277,730,889,1190,1165,1689,5,46,47,20,1258,733,9,457,549,1259,1378,1386,10,22,1266]),
  (scl [-229,9,102,-21,-225,-233],[1657,1495,1254,282,1190,1165,32,157,5,20,497]),
  (scl [-8,102,99,94,95,96,-21,-225,-233],[1192,1657,1190,1165,1195,497,1242,1244,20,19,174]),
  (scl [101,98,239,99,94,95,96,-21],[1192,1289,19]),
  (scl [-27,33,38,230,36],[532,1060,1573]),
  (scl [-30,35,39,33,38,230,36],[1385,1068,415,435,10]),
  (scl [-31,35,39,33,38,230,36],[1385,1068,421,609,10]),
  (scl [-25,35,39,33,38,230,36],[1385,1068,1152,900,10]),
  (scl [-26,231,43,-21],[1125,597,855,871,1504]),
  (scl [35,39,33,24,38,9,-140,-48,-21,-225,28,-233,127],[282,1254,1495,1657,889,1167,1168,1281,1288,1277,730,1692,5,36,1694,1385,1068,424,39,1698,1691,1695,1696,1697,1690]),
  (scl [-35,231,43,-21],[434,436,1118,539,1504]),
  (scl [-39,231,43,-21],[375,412,432,601,1504]),
  (scl [-23,-101,242,-140,-48,-21],[549,1259,1378,1386,1290,22]),
  (scl [24,38,9,-140,-48,-21,-225,28,-233,127],[282,1254,1495,1657,1167,1168,1281,1288,1277,730,1692,5,47,45,1190,1165,46,20,1269,1693,1702,424,39,1701,1700,733,1258,1691,1699,1680]),
  (scl [42,44,40,231,43,-21],[1189,1504,1298]),
  (scl [38,9,-140,-48,-21,-225,28,-233,127],[282,1254,1495,1657,424,1167,1168,1281,1288,1277,730,1692,5,39,1701,1700,47,36,889,1385,1068,1703,292,455,1055,10,1252,1266,1704,1380,1382,1381,1383,22]),
  (scl [-225,28,49,237],[1066,1495,1254,282,1657,1280,1474,1524,1675,13,1687,1637,1396,1165,1190,1127,12,424,1167,1168,1256,1274,1277,1281,1288,730,1688,1691,1692,5,46,39,45,47,20,1258,1269,733,1693,1698,1702,1705,1091,336,390,392,1384,9]),
  (scl [-48,-21,-13,-233],[1097,1658,1241,1657,1495,1254,282,1257,1190,1165,349,1276,494,318,424,1256,571,1166,1277,572,1184,1700,608,1248,730,15,272,122,20,5,497])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-231,-232,-21,9,28,-233,127],[1657,1495,1254,282,265,121,264,270,5,1677,1682]),
  (scl [229,-102,29,-8,231,-232,-21,38,-13,28,-233],[1657,1164,1467,1466,1257,406,380,1242,1195,323,320,487,494,349,1681,266,267,1686,500,502,597,9,1243,1245,1693]),
  (scl [-102,29,-8,231,-232,-21,38,-13,28,-233],[1657,380,1257,499,349,322,406,1709,263,1536,1685,1704]),
  (scl [-8,-232,-21,34,-13,28,-233,127],[1657,318,1708,1190,1165,495,349,497,512,380,1710,20,268,1536,1704,1247,1513]),
  (scl [-42,230,-21,38,34,-13],[1247,1513]),
  (scl [-102,-141,-37,27,26,31,25,30,229,242,120,-21,24,28],[299,1329,645,643,644,9,22,549]),
  (scl [-23,115,-141,241,111,-21],[1162,1235,1236,1228,1229,1230,1232,1233,1234,21]),
  (scl [-21,-13,28,-233,49],[1066,1495,1254,282,1657,487,1280,495,384,499,494,349,322,318,1165,1190,1127,550,1231,1707,12,1708,1711,5,130,128,129,120,127,125,119,1712,1686,412,420,1124,1207,852,539,855,854,10,299,484,1147,1162,1713,20,1269,1714,1664,1476,1153,1212,1237,1238,1693]),
  (scl [-37,29,22,23,229,24,28],[415,421,1152,532,1398,9]),
  (scl [-42,81,237],[1250,1472,17]),
  (scl [-45,67,37,235,230,65,38,34,32,64,33],[1097,1658,1241,375,407,1183,614,15,10,572]),
  (scl [28,49,237],[1102,1081,283,1657,1495,1254,282,1097,1658,1241,1280,1474,1524,1675,13,1706,6,318,322,349,494,499,384,495,487,1276,1715,8,1396,1637,110,245,237,253,232,5,320,323,512,380,1716,1717,1189,1718,1504,391,540,594,1249,10,414,1182,15]),
  (scl [-13,-43,-28,-233,49],[1066,1495,1254,282,1657,317,424,12,1280,318,384,495,485,1151,418,5,110,120,8,1514]),
  (scl [-43,42,40,231,44,-28,-233,49],[1066,1102,1081,283,1657,317,424,12,1720,6,144,170,8,1686,1077]),
  (scl [42,40,231,44,49,237],[1657,1102,1081,283,1495,1254,282,1719,1280,1474,1524,1675,13,1721,1704,1504,8,1396,1371,793,1637,144,110,6,5,379]),
  (scl [-13,9,-93,-21,-42,-233,49],[1066,1495,1254,282,1657,437,1280,1139,384,495,554,1484,1712,12,5,120]),
  (scl [-42,49,237],[1102,1081,283,1495,1254,282,1657,1066,1719,1226,1225,1280,1474,1524,1675,13,437,1199,1717,1169,1396,1287,1165,1190,1279,790,1373,1723,6,1692,5,43,46,12,20,1256,728]),
  (scl [232,-40,49,237],[283,1081,1102,1066,1495,1254,282,1657,349,6,612,1719,1280,1474,1524,1675,13,1637,1396,1165,1190,1127,1279,12,1256,1379,728,5,20,46]),
  (scl [-40,49,237],[1102,1081,283,1657,1495,1254,282,1719,1280,1474,1524,1675,13,349,612,6,1725,144,43,172,8,5,1165,1190,1279,497,20]),
  (scl [-232,-231,44,-28,-233],[1657,1102,1081,283,1495,1254,282,163,121,6,318,485,5,596]),
  (scl [44,49,237],[1066,1102,1081,283,1657,1726,1724,1719,1280,1474,1524,1675,13,1722,1727,1637,1396,1165,1190,1127,1279,12,1256,1707,728,6,20,166]),
  (scl [232,49,237],[1066,1102,1081,283,1495,1254,282,1657,1728,1719,1280,1474,1524,1675,13,1637,1396,1165,1190,1127,1279,12,1256,1379,1707,1372,728,6,1110,20,5,46]),
  (scl [-225,-232,-44,-28,-233],[1657,1495,1254,282,1255,1120,1106,1494,1067,1300,608,583,403,1385,1481,144,43,169,172,8,1165,1190,1257,1279,476,20,497,5,398,1115,404,1053,1302,14]),
  (scl [-21,-232,-44,-28,-233],[283,1081,1102,1657,1730,6,486,499,1139,1120,1106,1494,1067,611,1051,1207,1119,412,403,1165,1190,1279,498,20,268,10,484,516,517,1162,1344,1345,1346,3]),
  (scl [-80,-141,242,-8,-28],[560,561,1171,1170,562,22]),
  (scl [49,237],[1102,1081,283,1657,1280,1474,1524,1675,13,1719,1728,403,412,1119,1120,1207,1106,611,1494,1067,1729,1730,6,499,486,1731,8,1396,237,255,256,10,484,1732,17,564,566,565,1172,20]),
  (scl [-21,-13,-233,-49],[1656,1097,1658,1241,1657,1495,1254,282,492,1068,1139,590,349,1276,1317,1474,1155,494,318,1122,425,1165,1190,443,821,1098,626,1704,15,272,122,20,5,497]),
  (scl [-13,-233,237],[1656,1657,1097,1658,1241,1733,1317,1474,1122,425,422,349,1139,494,1155,1276,590,1734,8,1396,1717,1189,1504,248,15,1196,1197,17])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [21,-233,237],[1656,283,1081,1102,1657,1495,1254,282,1733,1317,1474,1735,595,1385,1068,6,1087,1122,603,425,422,8,1396,141,28,137,1717,1504,440,612,1400,1401,5,10,389]),
  (scl [-40,-21,38,-225,-233,-49],[1495,1254,282,1657,1317,1474,821,1191,790,1140,1079,1161,1692,503,791,895,894,891,444,1385,1068,1348,1087,603,396,440,1126,455,612,1369,5,1691,46,36,1631,10,9,457]),
  (scl [-233,237],[1656,1102,1081,283,1657,1495,1254,282,1733,1317,1474,1191,1122,1140,425,422,1735,6,595,1736,1165,1190,790,443,1079,821,791,1161,1692,1737,1504,39,166,5,20,1089,1270]),
  (scl [-9,-231,-21,-49],[1102,1081,283,1657,1317,1474,791,821,1079,891,444,1190,1165,1087,603,318,398,600,1063,1043,1089,6,10,1270,159,20]),
  (scl [-225,-224,40,-21,-49],[1656,1657,1097,1658,1241,422,425,1122,443,1504,1276,1317,1474,791,1268,1098,821,891,444,1190,1165,1087,603,42,41,40,35,20,1270,1146,510,511,509,22,1083,550,595,1385,1068,10,1067,892,1368,1494,15]),
  (scl [8,40,-21,-49],[1656,1495,1254,282,1102,1081,283,1097,1658,1241,1657,422,425,1122,443,1504,1739,1276,1317,1474,791,1268,1098,821,1079,895,894,1190,1165,1348,503,5,1740,6,494,487,353,490,1101,1155,1154,15,124,118,1631,20,9,515]),
  (scl [40,-21,-49],[1656,1657,1102,1081,283,1097,1658,1241,1317,1474,791,1268,1079,1161,1098,821,443,1191,790,1190,1165,1122,1140,425,422,1276,1504,1741,1195,497,1242,1693,20,167,274,6,494,1155,1154,15]),
  (scl [-8,-21,-49],[283,1081,1102,1255,1657,1742,349,6,1099,591,1080,1361,1317,1474,1366,1363,1368,1176,1295,1117,440,410,1079,1076,409,821,891,444,1190,1165,1087,603,389,574,497,1364,1302,10,819,20,14,161]),
  (scl [-240,-21,-49],[283,1081,1102,282,1254,1495,1657,1742,612,1743,5,1317,1474,503,349,6,1369,455,1126,1117,440,410,396,895,894,891,444,1348,1087,603,37,33,48,10,457,1083,1350,9,1351,1352,1353,22]),
  (scl [-32,116,118,117,119,22,-224,29,-225,31,24,25,30,26,27,-21,-128],[1657,1348,457,1083,9,22,34]),
  (scl [-21,-49],[1656,1102,1081,283,1495,1254,282,1657,1317,1474,1348,1087,1122,603,1165,1190,444,891,894,895,1079,821,1395,791,1742,1080,1099,349,396,410,440,1117,1126,455,612,1369,869,6,1743,503,5,1744,1631,20,1270,1146,510,511,509,1745,10,31,38,9,1129,1033,722,723,23]),
  (scl [-224,32,-225,237],[1656,1657,1738,1733,1317,1474,1746,905,13,1050,1049,1396,1717,8,1087,1122,603,425,422,26,25,1504,410,440,1117,10]),
  (scl [-40,32,-225,237],[1495,1254,282,1657,1255,1747,1302,1738,1733,1317,1474,1746,905,13,8,1087,603,1080,1099,410,612,1295,1480,1176,1179,1368,1366,591,607,1521,5,138,574,1364,819,14]),
  (scl [-33,235,65,237],[1097,1658,1241,1733,1746,1396,1738,1317,1474,905,13,370,17,1197,1717,1189,1067,892,1368,1494,15]),
  (scl [38,33,230,32,237],[1738,1733,1317,1474,1746,905,13,1050,1049,1087,603,1385,10,1068]),
  (scl [32,-225,237],[1656,1657,1097,1658,1241,1733,1746,1396,1738,1317,1474,905,13,370,17,1197,1717,1189,8,1122,425,422,1748,1276,1504,135,142,1749,1750,1075,606,514,1389,15]),
  (scl [-225,237],[1495,1254,282,1657,1733,1746,1396,1738,1317,1474,905,13,370,17,8,1348,1751,340,389,398,435,457,609,900,1399,1055,1060,1433,451,5,30,24,9,1473,831,1477,1478,1479,1434,1435,1436,1437,21]),
  (scl [237],[1656,1102,1081,283,1097,1658,1241,1657,1495,1254,282,1733,422,425,1317,1122,1348,1474,1738,1746,8,1396,905,1717,13,1189,370,17,1197,1013,1015,1752,6,318,349,1139,494,492,353,490,1101,1155,623,1276,1504,590,374,15,108,230,252,5,320,323,1664,1403,917,20]),
  (scl [-50,-49,-8,-228,-13],[1656,1097,1658,1241,1753,1657,492,379,1291,1317,1474,513,1391,1311,1180,1139,590,1122,425,422,349,1276,494,620,369,1429,1504,15,251]),
  (scl [-49,-8,-228,-13],[1656,1753,1657,1192,1195,349,422,425,1140,1317,1122,1746,492,1191,1474,574,905,1754,13,249,260,1504,1199,642,1198,1200,19,1201,1202,1203,4]),
  (scl [-42,50,49,-228,-13],[1066,1753,1657,437,1150,554,12,13,254]),
  (scl [-233,44,231,42,-8,-228,-13],[1753,1657,1066,596,485,1189,1755,1280,512,495,384,323,320,349,1276,499,494,322,259,254,241,234,1716,1718,1504,317,424,12]),
  (scl [44,231,50,-8,-228,-13],[1656,1097,1658,1241,1753,1657,1755,1756,1189,1280,495,384,349,1276,494,1757,13,538,1496,1048,1268,1504,407,1183,1507,15,243]),
  (scl [-37,-51,-44,-8,-13],[1120,1106,533,383,1100,380,484,526,522,524,525,523,1346,2]),
  (scl [-51,-44,-8,-228,-13],[1753,1657,1120,611,1106,380,1207,412,1755,1280,495,384,499,322,1112,1113,584,533,383,1100,1206,1759,10,593,244,1204,22,1205]),
  (scl [-44,50,-8,-228,-13],[1753,1657,1066,1755,1280,495,384,499,322,412,1120,1207,380,611,571,1760,13,254,241,12,10,1149,484,526,522,524,525,1345,1346,2]),
  (scl [50,-8,-228,-13],[1753,1657,1755,1280,512,495,384,323,320,499,322,1761,596,1758,485,249,231,236,13,1716,1492,1496,1048,534,10,326,1093,338,1664]),
  (scl [-8,-228,-13],[1066,1753,1657,499,494,1139,349,322,318,320,323,1195,1755,1280,384,1474,495,512,1762,1088,360,615,620,1049,1050,623,1429,1224,12,1659,239,257,1660,233,1663,1662,1694,385,1664,1227,1505])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-50,231,232,40],[1066,1656,1088,360,615,620,12,422,1122,1504]),
  (scl [-49,43,42,231,40],[1656,422,1122,1504]),
  (scl [-228,-13],[1495,1254,282,1753,1657,499,349,322,318,1763,5,115,112,116,109,106,104,1764,13,1142,1150,538,1496,1048,1631,1765,1280,384,495,1507,1504,412,486,10,487,299,1716,515,1187,489,20]),
  (scl [-13],[1066,1753,1657,1495,1254,282,318,1766,8,352,1746,1280,1474,1127,1326,13,1715,1707,485,12,126,1731,5,596]),
  (scl [225],[1767,283,1081,1102,6]),
  (scl [-21],[1753,1657,1066,1768,1495,1254,282,352,1257,1746,1280,1474,1127,1326,13,44,165,171,12,424,1167,1168,1256,1277,1281,1288,1372,730,1692,5,612,1110,858,1374,1504]),
  (scl [228],[1769,8]),
  (scl [-232],[1770,1768,1657,1753,147]),
  (scl [-238],[1770,1768,1657,1753,153]),
  (scl [-233],[1770,1768,1657,1753,150]),
  (scl [-230],[1770,1768,1657,1753,139]),
  (scl [-234],[1770,1768,1657,1753,151]),
  (scl [-229],[1770,1768,1657,1753,134]),
  (scl [-231],[1770,1768,1657,1753,143]),
  (scl [-235],[1770,1768,1657,1753,152]),
  (scl [-224],[1770,1657,1753,1768,29]),
  (scl [-240],[1770,1753,1768,1657,154]),
  (scl [-49],[1777,1780,1779,1774,1767,1773,1523]),
  (scl [-127],[1781,1280]),
  (scl [-9,54,57,-44,-51],[1066,1781,1771,1776,1774,1775,1255,1048,403,1067,1694,1300,1385,1481,852,1124,1119,420,412,359,12,1076,409,1496,1492,398,1115,1110,1676,1302,10,1114,1053,411,14,1487]),
  (scl [-44,40,67],[1656,1777,1773,1066,1781,1771,1097,1658,1241,1778,1495,1254,1779,282,1767,1774,1775,1255,1772,1764,13,359,12,1076,409,1268,1048,1496,1276,377,399,403,412,1119,1120,1160,1481,15,1385,583,1494,1067,1300,1783,5,389,1037,1365,1302,10,1343,386,1291,488,381,14,1022,1484,1047,1482,1483,1485,1486,1618]),
  (scl [40,42],[1771,1773,1656,1777,1097,1658,1241,1778,1189,1276,1764,13,538,1268,1784,1504,407,408,1183,15]),
  (scl [-40],[1495,1254,1779,282,1782,1776,1774,1775,1255,1771,1781,1066,1080,1099,396,410,440,1117,1126,455,601,612,1295,1369,1400,1401,1176,1368,605,607,1694,5,320,323,389,1059,1364,512,9,1302,10,393,1497,573,1253,14,12,1034,1076]),
  (scl [-50],[1786,1771,1777,1764]),
  (scl [42],[1786,1785]),
  (scl [51],[1787,1773,13]),
  ([],[1789,1788,1150])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24,traceTableC25].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L1001
namespace FLTrial.K9L1001
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,3,5,7,8,9,10] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,2,3,5,6,7,8,10,11] [⟨141,-1⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,3,5,6,7,8,10,12] [⟨141,-1⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨176,-2⟩,⟨201,-2⟩],
  .ray [0,2,4,6,7,8,9,11,12] [⟨127,-2⟩,⟨128,-2⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨202,-1⟩,⟨201,-2⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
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
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [1,2,3,5,6],
  .capacity [1,2,3,5,7],
  .capacity [1,2,3,5,8],
  .capacity [1,2,3,5,9],
  .capacity [1,2,3,5,10],
  .capacity [1,2,3,5,14],
  .capacity [1,2,3,5,18],
  .capacity [1,2,3,6,7],
  .capacity [1,2,3,6,10]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [1,2,3,6,17],
  .capacity [1,2,3,6,19],
  .capacity [1,2,3,7,8],
  .capacity [1,2,3,7,10],
  .capacity [1,2,3,7,17],
  .capacity [1,2,3,7,20],
  .capacity [1,2,3,8,10],
  .capacity [1,2,3,8,12],
  .capacity [1,2,3,8,17],
  .capacity [1,2,3,8,19],
  .capacity [1,2,3,9,10],
  .capacity [1,2,3,10,14],
  .capacity [1,2,3,10,16],
  .capacity [1,2,3,10,17],
  .capacity [1,2,3,10,19],
  .capacity [1,2,3,17,19]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [1,2,3,19,20],
  .capacity [1,2,5,6,7],
  .capacity [1,2,5,6,9],
  .capacity [1,2,5,6,10],
  .capacity [1,2,5,6,14],
  .capacity [1,2,5,6,15],
  .capacity [1,2,5,6,17],
  .capacity [1,2,5,6,18],
  .capacity [1,2,5,7,9],
  .capacity [1,2,5,7,10],
  .capacity [1,2,5,7,11],
  .capacity [1,2,5,7,14],
  .capacity [1,2,5,7,15],
  .capacity [1,2,5,7,17],
  .capacity [1,2,5,7,18],
  .capacity [1,2,5,7,19]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [1,2,5,8,9],
  .capacity [1,2,5,8,14],
  .capacity [1,2,5,9,10],
  .capacity [1,2,5,9,14],
  .capacity [1,2,5,9,15],
  .capacity [1,2,5,9,16],
  .capacity [1,2,5,9,17],
  .capacity [1,2,5,9,20],
  .capacity [1,2,5,10,14],
  .capacity [1,2,5,10,17],
  .capacity [1,2,5,10,19],
  .capacity [1,2,5,10,20],
  .capacity [1,2,5,14,17],
  .capacity [1,2,5,14,18],
  .capacity [1,2,5,14,19],
  .capacity [1,2,5,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [1,2,5,18,20],
  .capacity [1,2,6,7,17],
  .capacity [1,2,6,9,10],
  .capacity [1,2,6,10,17],
  .capacity [1,2,6,16,17],
  .capacity [1,2,6,19,20],
  .capacity [1,2,7,9,10],
  .capacity [1,2,7,10,17],
  .capacity [1,2,7,11,17],
  .capacity [1,2,7,16,17],
  .capacity [1,2,7,17,18],
  .capacity [1,2,8,9,10],
  .capacity [1,2,9,10,15],
  .capacity [1,2,9,10,16],
  .capacity [1,2,9,10,17],
  .capacity [1,2,9,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,2,10,16,17],
  .capacity [1,2,10,17,18],
  .capacity [1,2,10,17,19],
  .capacity [1,2,14,19,20],
  .capacity [1,2,17,19,20],
  .capacity [1,2,18,19,20],
  .capacity [1,3,5,6,9],
  .capacity [1,3,5,6,14],
  .capacity [1,3,5,7,9],
  .capacity [1,3,5,7,14],
  .capacity [1,3,5,8,9],
  .capacity [1,3,5,8,12],
  .capacity [1,3,5,8,14],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,9,13],
  .capacity [1,3,5,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,3,5,9,15],
  .capacity [1,3,5,9,18],
  .capacity [1,3,5,10,14],
  .capacity [1,3,5,14,17],
  .capacity [1,3,5,19,20],
  .capacity [1,3,6,8,12],
  .capacity [1,3,6,9,10],
  .capacity [1,3,7,9,10],
  .capacity [1,3,8,9,10],
  .capacity [1,3,8,10,12],
  .capacity [1,3,8,10,19],
  .capacity [1,3,8,12,17],
  .capacity [1,3,9,10,12],
  .capacity [1,3,9,10,14],
  .capacity [1,3,9,10,16],
  .capacity [1,3,9,10,17]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,3,9,10,18],
  .capacity [1,3,9,10,19],
  .capacity [1,3,17,19,20],
  .capacity [1,3,18,19,20],
  .capacity [2,3,5,6,9],
  .capacity [2,3,5,6,14],
  .capacity [2,3,5,7,8],
  .capacity [2,3,5,7,9],
  .capacity [2,3,5,7,10],
  .capacity [2,3,5,7,11],
  .capacity [2,3,5,7,14],
  .capacity [2,3,5,8,9],
  .capacity [2,3,5,8,10],
  .capacity [2,3,5,8,12],
  .capacity [2,3,5,8,14],
  .capacity [2,3,5,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [2,3,5,9,11],
  .capacity [2,3,5,9,12],
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,9,15],
  .capacity [2,3,5,9,19],
  .capacity [2,3,5,10,14],
  .capacity [2,3,5,11,14],
  .capacity [2,3,5,12,14],
  .capacity [2,3,5,14,15],
  .capacity [2,3,5,14,17],
  .capacity [2,3,6,8,10],
  .capacity [2,3,6,9,10],
  .capacity [2,3,6,10,17],
  .capacity [2,3,7,8,10],
  .capacity [2,3,7,8,17],
  .capacity [2,3,7,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [2,3,7,11,17],
  .capacity [2,3,7,19,20],
  .capacity [2,3,8,9,10],
  .capacity [2,3,8,10,12],
  .capacity [2,3,8,10,14],
  .capacity [2,3,8,10,17],
  .capacity [2,3,8,16,17],
  .capacity [2,3,8,19,20],
  .capacity [2,3,9,10,11],
  .capacity [2,3,9,10,12],
  .capacity [2,3,9,10,14],
  .capacity [2,3,9,10,17],
  .capacity [2,3,9,19,20],
  .capacity [2,3,10,16,17],
  .capacity [2,3,10,19,20],
  .capacity [2,3,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,3,17,19,20],
  .capacity [2,3,18,19,20],
  .capacity [2,5,6,8,9],
  .capacity [2,5,6,8,14],
  .capacity [2,5,6,10,14],
  .capacity [2,5,6,14,18],
  .capacity [2,5,7,8,9],
  .capacity [2,5,7,8,14],
  .capacity [2,5,7,9,10],
  .capacity [2,5,7,9,11],
  .capacity [2,5,7,9,14],
  .capacity [2,5,7,10,11],
  .capacity [2,5,7,10,14],
  .capacity [2,5,7,10,17],
  .capacity [2,5,7,10,20],
  .capacity [2,5,7,11,14]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,5,7,11,17],
  .capacity [2,5,7,11,18],
  .capacity [2,5,7,11,20],
  .capacity [2,5,7,14,20],
  .capacity [2,5,7,18,20],
  .capacity [2,5,7,19,20],
  .capacity [2,5,8,9,10],
  .capacity [2,5,8,9,14],
  .capacity [2,5,8,9,20],
  .capacity [2,5,8,10,14],
  .capacity [2,5,8,14,17],
  .capacity [2,5,8,14,20],
  .capacity [2,5,9,10,11],
  .capacity [2,5,9,10,14],
  .capacity [2,5,9,10,18],
  .capacity [2,5,9,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [2,5,9,10,20],
  .capacity [2,5,9,14,20],
  .capacity [2,5,9,16,19],
  .capacity [2,5,10,14,18],
  .capacity [2,5,10,14,20],
  .capacity [2,5,14,17,20],
  .capacity [2,5,18,19,20],
  .capacity [2,6,8,9,10],
  .capacity [2,6,9,10,17],
  .capacity [2,7,8,9,10],
  .capacity [2,7,9,10,11],
  .capacity [2,7,9,10,17],
  .capacity [2,7,9,10,19],
  .capacity [2,7,10,16,17],
  .capacity [2,7,11,16,17],
  .capacity [2,7,16,17,19]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [2,8,9,10,17],
  .capacity [2,8,9,10,19],
  .capacity [2,10,18,19,20],
  .capacity [2,17,18,19,20],
  .capacity [3,5,6,8,9],
  .capacity [3,5,6,8,12],
  .capacity [3,5,6,8,14],
  .capacity [3,5,6,9,10],
  .capacity [3,5,6,9,14],
  .capacity [3,5,6,10,14],
  .capacity [3,5,7,8,9],
  .capacity [3,5,7,8,14],
  .capacity [3,5,7,9,10],
  .capacity [3,5,7,9,12],
  .capacity [3,5,7,9,14],
  .capacity [3,5,7,9,16]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [3,5,7,10,14],
  .capacity [3,5,7,10,19],
  .capacity [3,5,7,12,14],
  .capacity [3,5,7,14,19],
  .capacity [3,5,8,9,10],
  .capacity [3,5,8,9,12],
  .capacity [3,5,8,9,20],
  .capacity [3,5,8,10,12],
  .capacity [3,5,8,10,14],
  .capacity [3,5,8,10,19],
  .capacity [3,5,8,12,14],
  .capacity [3,5,8,12,17],
  .capacity [3,5,9,10,12],
  .capacity [3,5,9,10,14],
  .capacity [3,5,9,10,17],
  .capacity [3,5,9,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource15 : source15.all checkSource = true := by decide +kernel
noncomputable def source16 : List Source := [
  .capacity [3,5,9,14,16],
  .capacity [3,5,9,16,19],
  .capacity [3,5,10,12,14],
  .capacity [3,5,10,14,16],
  .capacity [3,5,10,17,20],
  .capacity [3,5,18,19,20],
  .capacity [3,6,7,9,10],
  .capacity [3,6,8,9,10],
  .capacity [3,7,8,9,10],
  .capacity [3,7,9,10,12],
  .capacity [3,7,9,10,16],
  .capacity [3,7,9,10,17],
  .capacity [3,7,9,10,19],
  .capacity [3,8,9,10,17],
  .capacity [3,8,9,10,19],
  .capacity [3,8,10,12,17]
]
set_option maxHeartbeats 0 in
theorem oksource16 : source16.all checkSource = true := by decide +kernel
noncomputable def source17 : List Source := [
  .capacity [3,8,10,12,19],
  .capacity [3,8,12,16,17],
  .capacity [3,8,12,19,20],
  .capacity [3,8,14,19,20],
  .capacity [3,9,14,19,20],
  .capacity [3,10,18,19,20],
  .capacity [3,17,18,19,20],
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
noncomputable def units : List Lit := scl [1,-7,-12,19]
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

end FLTrial.K9L1001

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L1001_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1001_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1001_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1001_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L1001 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3⟩ := hb
  apply FLTrial.K9L1001.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,true), (7,false), (12,false), (19,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact (br_K9L1001_1 a h0).2 c0
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9L1001_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9L1001_12 a h0).1 h))
  · exact (br_K9L1001_19 a h0).2 c3

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H4_R1.H2 := FLTrial.Step.S9_K9L1001
