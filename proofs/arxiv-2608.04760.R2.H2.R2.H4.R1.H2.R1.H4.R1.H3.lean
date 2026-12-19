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
namespace FLTrial.K9L0011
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
  scl [-127,-139,-152,-151,-150,-149,-148],
  scl [-140,-153,-152,-151,-150,-149,-148],
  scl [-141,-142,-143,-158,-157,-176,-175],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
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
  scl [240,102,103,104,105],
  scl [242,116,117,118,119,120]
]
noncomputable def baseTableC1 : List Clause := [
  scl [243,121,122,123,124,125,126],
  scl [-223,-224,-226,-228,-229],
  scl [-223,-224,-226,-228,-230],
  scl [-223,-224,-226,-228,-231],
  scl [-223,-224,-226,-228,-232],
  scl [-223,-224,-226,-228,-233],
  scl [-223,-224,-226,-228,-234],
  scl [-223,-224,-226,-228,-235],
  scl [-223,-224,-226,-228,-236],
  scl [-223,-224,-226,-228,-237],
  scl [-223,-224,-226,-228,-239],
  scl [-223,-224,-226,-228,-240],
  scl [-223,-224,-226,-229,-231],
  scl [-223,-224,-226,-229,-233],
  scl [-223,-224,-226,-229,-234],
  scl [-223,-224,-226,-229,-235],
  scl [-223,-224,-226,-229,-236],
  scl [-223,-224,-226,-229,-237],
  scl [-223,-224,-226,-229,-243],
  scl [-223,-224,-226,-230,-233]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-224,-226,-231,-232],
  scl [-223,-224,-226,-231,-233],
  scl [-223,-224,-226,-231,-234],
  scl [-223,-224,-226,-231,-235],
  scl [-223,-224,-226,-231,-236],
  scl [-223,-224,-226,-231,-237],
  scl [-223,-224,-226,-231,-240],
  scl [-223,-224,-226,-232,-233],
  scl [-223,-224,-226,-233,-234],
  scl [-223,-224,-226,-233,-235],
  scl [-223,-224,-226,-233,-236],
  scl [-223,-224,-226,-233,-237],
  scl [-223,-224,-226,-233,-240],
  scl [-223,-224,-226,-233,-243],
  scl [-223,-224,-226,-234,-240],
  scl [-223,-224,-226,-235,-240],
  scl [-223,-224,-226,-236,-240],
  scl [-223,-224,-226,-237,-240],
  scl [-223,-224,-226,-237,-243],
  scl [-223,-224,-226,-240,-243]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-224,-228,-229,-233],
  scl [-223,-224,-228,-229,-234],
  scl [-223,-224,-228,-229,-236],
  scl [-223,-224,-228,-229,-237],
  scl [-223,-224,-228,-229,-238],
  scl [-223,-224,-228,-229,-239],
  scl [-223,-224,-228,-229,-240],
  scl [-223,-224,-228,-230,-231],
  scl [-223,-224,-228,-231,-232],
  scl [-223,-224,-228,-231,-233],
  scl [-223,-224,-228,-231,-234],
  scl [-223,-224,-228,-231,-235],
  scl [-223,-224,-228,-231,-236],
  scl [-223,-224,-228,-231,-237],
  scl [-223,-224,-228,-232,-233],
  scl [-223,-224,-228,-232,-236],
  scl [-223,-224,-228,-232,-237],
  scl [-223,-224,-228,-233,-235],
  scl [-223,-224,-228,-233,-236],
  scl [-223,-224,-228,-233,-237]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-224,-228,-233,-239],
  scl [-223,-224,-228,-233,-240],
  scl [-223,-224,-228,-234,-237],
  scl [-223,-224,-228,-234,-239],
  scl [-223,-224,-228,-235,-236],
  scl [-223,-224,-228,-235,-237],
  scl [-223,-224,-228,-236,-237],
  scl [-223,-224,-228,-236,-238],
  scl [-223,-224,-228,-236,-239],
  scl [-223,-224,-228,-236,-240],
  scl [-223,-224,-228,-237,-239],
  scl [-223,-224,-228,-237,-240],
  scl [-223,-224,-228,-239,-240],
  scl [-223,-224,-228,-239,-242],
  scl [-223,-224,-229,-233,-237],
  scl [-223,-224,-229,-236,-237],
  scl [-223,-224,-229,-237,-238],
  scl [-223,-224,-229,-237,-239],
  scl [-223,-224,-229,-237,-240],
  scl [-223,-224,-230,-232,-233]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-224,-230,-233,-237],
  scl [-223,-224,-231,-232,-233],
  scl [-223,-224,-231,-233,-237],
  scl [-223,-224,-232,-233,-234],
  scl [-223,-224,-232,-233,-236],
  scl [-223,-224,-232,-233,-237],
  scl [-223,-224,-232,-233,-243],
  scl [-223,-224,-233,-235,-237],
  scl [-223,-224,-233,-236,-237],
  scl [-223,-224,-233,-237,-238],
  scl [-223,-224,-233,-237,-239],
  scl [-223,-224,-233,-237,-240],
  scl [-223,-224,-236,-237,-240],
  scl [-224,-226,-228,-229,-230],
  scl [-224,-226,-228,-229,-231],
  scl [-224,-226,-228,-229,-232],
  scl [-224,-226,-228,-229,-233],
  scl [-224,-226,-228,-229,-234],
  scl [-224,-226,-228,-229,-236],
  scl [-224,-226,-228,-229,-237]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-226,-228,-230,-231],
  scl [-224,-226,-228,-230,-232],
  scl [-224,-226,-228,-230,-233],
  scl [-224,-226,-228,-230,-236],
  scl [-224,-226,-228,-230,-237],
  scl [-224,-226,-228,-230,-242],
  scl [-224,-226,-228,-231,-232],
  scl [-224,-226,-228,-231,-233],
  scl [-224,-226,-228,-231,-236],
  scl [-224,-226,-228,-231,-237],
  scl [-224,-226,-228,-232,-233],
  scl [-224,-226,-228,-232,-234],
  scl [-224,-226,-228,-232,-236],
  scl [-224,-226,-228,-232,-237],
  scl [-224,-226,-228,-232,-242],
  scl [-224,-226,-228,-233,-236],
  scl [-224,-226,-228,-233,-237],
  scl [-224,-226,-228,-233,-242],
  scl [-224,-226,-228,-234,-236],
  scl [-224,-226,-228,-234,-237]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-224,-226,-228,-235,-236],
  scl [-224,-226,-228,-235,-237],
  scl [-224,-226,-228,-236,-237],
  scl [-224,-226,-228,-236,-242],
  scl [-224,-226,-228,-237,-242],
  scl [-224,-226,-228,-237,-243],
  scl [-224,-226,-229,-236,-237],
  scl [-224,-226,-230,-232,-233],
  scl [-224,-226,-231,-232,-233],
  scl [-224,-226,-231,-235,-243],
  scl [-224,-226,-231,-236,-237],
  scl [-224,-226,-232,-233,-237],
  scl [-224,-226,-232,-233,-243],
  scl [-224,-226,-232,-236,-237],
  scl [-224,-226,-233,-236,-237],
  scl [-224,-228,-229,-230,-231],
  scl [-224,-228,-229,-230,-233],
  scl [-224,-228,-229,-231,-232],
  scl [-224,-228,-229,-231,-233],
  scl [-224,-228,-229,-231,-234]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-224,-228,-229,-231,-236],
  scl [-224,-228,-229,-231,-237],
  scl [-224,-228,-229,-232,-233],
  scl [-224,-228,-229,-232,-236],
  scl [-224,-228,-229,-232,-237],
  scl [-224,-228,-229,-233,-234],
  scl [-224,-228,-229,-233,-235],
  scl [-224,-228,-229,-233,-236],
  scl [-224,-228,-229,-233,-237],
  scl [-224,-228,-229,-235,-236],
  scl [-224,-228,-229,-235,-237],
  scl [-224,-228,-229,-236,-237],
  scl [-224,-228,-230,-231,-232],
  scl [-224,-228,-230,-231,-233],
  scl [-224,-228,-230,-231,-234],
  scl [-224,-228,-230,-231,-236],
  scl [-224,-228,-230,-231,-237],
  scl [-224,-228,-230,-231,-242],
  scl [-224,-228,-230,-232,-233],
  scl [-224,-228,-230,-232,-237]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-224,-228,-230,-233,-236],
  scl [-224,-228,-230,-233,-237],
  scl [-224,-228,-231,-232,-233],
  scl [-224,-228,-231,-232,-236],
  scl [-224,-228,-231,-232,-237],
  scl [-224,-228,-231,-233,-236],
  scl [-224,-228,-231,-233,-237],
  scl [-224,-228,-232,-233,-234],
  scl [-224,-228,-232,-233,-236],
  scl [-224,-228,-232,-233,-237],
  scl [-224,-228,-233,-237,-243],
  scl [-224,-229,-232,-233,-237],
  scl [-224,-229,-233,-234,-237],
  scl [-224,-229,-234,-236,-237],
  scl [-224,-230,-231,-232,-233],
  scl [-224,-230,-232,-233,-237],
  scl [-224,-231,-232,-233,-237],
  scl [-224,-233,-234,-236,-237],
  scl [-1],
  scl [-7]
]
noncomputable def baseTableC10 : List Clause := [
  scl [12],
  scl [19]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [45,41], ⟨0, 0, [(41,1),(45,1)]⟩),
  (scl [75,74], ⟨0, 0, [(74,1),(75,1)]⟩),
  (scl [19,17], ⟨0, 0, [(17,-1),(19,1)]⟩),
  (scl [12,8], ⟨0, 0, [(8,-1),(12,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [32,12], ⟨0, 0, [(12,-1),(32,1)]⟩),
  (scl [46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [33,16,12,-127], ⟨127, 1, [(12,1),(16,1),(33,-1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,29,16], ⟨0, 0, [(16,-1),(29,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [105,37,22,21,12], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (scl [23,12,-28], ⟨28, 1, [(12,1),(23,-1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [-7,37,28,12], ⟨7, 1, [(12,1),(28,-1),(37,1)]⟩),
  (scl [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [43,38,21,19,12], ⟨0, 0, [(12,-1),(21,1),(38,-1),(43,1)]⟩),
  (scl [12,9], ⟨0, 0, [(9,-1),(12,1)]⟩),
  (scl [50,48,19], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [41,38,19], ⟨0, 0, [(19,-1),(38,1),(41,1)]⟩),
  (scl [36,27], ⟨0, 0, [(27,1),(36,-1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [38,25,19], ⟨0, 0, [(19,1),(25,-1),(38,-1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [34,30,19], ⟨0, 0, [(19,-1),(30,1),(34,1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [19,18], ⟨0, 0, [(18,-1),(19,1)]⟩),
  (scl [127,48,19], ⟨0, 0, [(19,1),(48,1),(127,-1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [75,63,50,16,12], ⟨0, 0, [(12,1),(50,-1),(63,1),(75,-1)]⟩),
  (scl [57,68,12], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [77,54,16,12], ⟨0, 0, [(12,1),(54,-1),(77,-1)]⟩),
  (scl [63,51,66,12], ⟨0, 0, [(51,1),(63,1),(66,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [74,81,45,16], ⟨0, 0, [(45,1),(74,1),(81,1)]⟩),
  (scl [45,12,-34], ⟨34, 1, [(12,1),(45,-1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [81,-1,48,45,16], ⟨1, 1, [(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [21,16,-126], ⟨126, 1, [(16,1),(21,-1)]⟩),
  (scl [74,41,21,16], ⟨0, 0, [(16,1),(21,-1),(41,-1),(74,1)]⟩),
  (scl [42,21,12,-34], ⟨34, 1, [(12,1),(21,-1),(42,1)]⟩),
  (scl [54,42,21,12], ⟨0, 0, [(12,-1),(21,1),(42,-1),(54,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [62,140,16,12,-153], ⟨153, 1, [(12,1),(16,1),(62,1),(140,1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [77,55,16,12], ⟨0, 0, [(16,1),(55,-1),(77,-1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [76,68,16], ⟨0, 0, [(68,1),(76,-1)]⟩),
  (scl [75,42,16], ⟨0, 0, [(16,1),(42,-1),(75,-1)]⟩),
  (scl [80,55,16,12], ⟨0, 0, [(12,1),(55,-1),(80,-1)]⟩),
  (scl [80,42,19,16], ⟨0, 0, [(16,1),(42,-1),(80,-1)]⟩),
  (scl [72,-62,19,12], ⟨62, 1, [(12,-1),(19,1),(72,1)]⟩),
  (scl [77,140,19], ⟨0, 0, [(19,-2),(77,-2),(140,1)]⟩),
  (scl [71,57,21,19,12], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [152,21,19,16,12,-148], ⟨148, 1, [(12,1),(16,1),(19,1),(21,1),(152,1)]⟩),
  (scl [79,67,19,16], ⟨0, 0, [(67,1),(79,1)]⟩),
  (scl [80,67,19,16], ⟨0, 0, [(67,1),(80,-1)]⟩),
  (scl [79,66,19,16], ⟨0, 0, [(66,-1),(79,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [56,81,41,12], ⟨0, 0, [(41,1),(56,1),(81,-1)]⟩),
  (scl [54,45,12], ⟨0, 0, [(12,-1),(45,1),(54,1)]⟩),
  (scl [52,12], ⟨0, 0, [(12,-1),(52,1)]⟩),
  (scl [127,58,12], ⟨0, 0, [(12,-1),(58,-1),(127,1)]⟩),
  (scl [71,56,47,12], ⟨0, 0, [(47,1),(56,1),(71,-1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [74,55,12], ⟨0, 0, [(55,-1),(74,1)]⟩),
  (scl [75,55,12], ⟨0, 0, [(12,1),(55,-1),(75,-1)]⟩),
  (scl [74,56,12], ⟨0, 0, [(56,1),(74,1)]⟩),
  (scl [60,77,12], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [75,63,51,12], ⟨0, 0, [(51,1),(63,1),(75,-1)]⟩),
  (scl [63,81,50,41,12], ⟨0, 0, [(41,1),(50,-1),(63,1),(81,-1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [127,12,-37], ⟨37, 1, [(12,-1),(127,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,127,66,16], ⟨0, 0, [(16,-1),(66,1),(76,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [72,75,51,16], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [51,127,81,-71,16], ⟨71, 1, [(16,-1),(51,-1),(81,1),(127,1)]⟩),
  (scl [12,11], ⟨0, 0, [(11,-1),(12,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [58,29], ⟨0, 0, [(29,1),(58,-1)]⟩),
  (scl [56,68,29], ⟨0, 0, [(29,1),(56,-1),(68,1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [60,39], ⟨0, 0, [(39,1),(60,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [12,10], ⟨0, 0, [(10,-1),(12,1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [51,98,28], ⟨0, 0, [(28,1),(51,-1),(98,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [127,142], ⟨0, 0, [(127,1),(142,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [2,28,-142], ⟨142, 1, [(2,1),(28,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [44,35,12], ⟨0, 0, [(12,1),(35,-1),(44,-1)]⟩),
  (scl [2,22], ⟨0, 0, [(2,-1),(22,1)]⟩),
  (scl [2,37,23], ⟨0, 0, [(2,-1),(23,1),(37,1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [4,12], ⟨0, 0, [(4,-1),(12,1)]⟩),
  (scl [3,12], ⟨0, 0, [(3,-1),(12,1)]⟩),
  (scl [5,12], ⟨0, 0, [(5,-1),(12,1)]⟩),
  (scl [44,24,12], ⟨0, 0, [(12,1),(24,-1),(44,-1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [41,30,19], ⟨0, 0, [(19,-1),(30,1),(41,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [40,35,21,19], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [44,19,-41], ⟨41, 1, [(19,1),(44,-1)]⟩),
  (scl [49,44,19,-16], ⟨16, 1, [(19,1),(44,-1),(49,1)]⟩),
  (scl [-44,41,19], ⟨44, 1, [(19,1),(41,-1)]⟩),
  (scl [44,25,19], ⟨0, 0, [(19,1),(25,-1),(44,-1)]⟩),
  (scl [40,25,19], ⟨0, 0, [(25,-1),(40,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [119,47,23,19], ⟨0, 0, [(23,1),(47,-1),(119,-1)]⟩),
  (scl [47,21,19,-127], ⟨127, 1, [(19,1),(21,1),(47,-1)]⟩),
  (scl [65,44,19], ⟨0, 0, [(19,-1),(44,1),(65,1)]⟩),
  (scl [64,40], ⟨0, 0, [(40,-1),(64,1)]⟩),
  (scl [75,63,40,37,21], ⟨0, 0, [(21,-1),(40,1),(63,1),(75,-1)]⟩),
  (scl [75,59,49,40,37,21,19], ⟨0, 0, [(21,-1),(40,1),(49,1),(59,1),(75,-1)]⟩),
  (scl [75,54,49,40,37,21,19], ⟨0, 0, [(19,1),(21,-1),(40,1),(49,1),(54,-1),(75,-1)]⟩),
  (scl [75,62,49,40,37,21,19], ⟨0, 0, [(21,-1),(40,1),(49,1),(62,1),(75,-1)]⟩),
  (scl [60,75,49,40,37,21,19], ⟨0, 0, [(21,-1),(40,1),(60,1),(75,-1)]⟩),
  (scl [63,69,49,37,19], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [126,49,40,21,19], ⟨0, 0, [(21,-1),(40,1),(126,-1)]⟩),
  (scl [57,65,49,37,21,19], ⟨0, 0, [(57,1),(65,1)]⟩),
  (scl [57,69,49,37,21,19], ⟨0, 0, [(57,1),(69,-1)]⟩),
  (scl [87,42,28], ⟨0, 0, [(28,1),(42,1),(87,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [53,33], ⟨0, 0, [(33,-1),(53,1)]⟩),
  (scl [58,33,16], ⟨0, 0, [(16,1),(33,-1),(58,-1)]⟩),
  (scl [65,49,16], ⟨0, 0, [(16,-1),(49,1),(65,1)]⟩),
  (scl [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [51,102,22,21], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩),
  (scl [51,103,22,21], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [51,104,22], ⟨0, 0, [(22,1),(51,1),(104,-1)]⟩),
  (scl [51,26,19,16], ⟨0, 0, [(19,1),(26,-1),(51,-1)]⟩),
  (scl [54,-71,33,19,16], ⟨71, 1, [(16,-1),(19,1),(33,1),(54,-1)]⟩),
  (scl [41,19,16,-127], ⟨127, 1, [(16,1),(19,1),(41,-1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [68,81,19,16], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [81,96,41,22,19,16], ⟨0, 0, [(19,-1),(22,1),(81,1),(96,-1)]⟩),
  (scl [98,50,22,19], ⟨0, 0, [(22,-1),(50,1),(98,1)]⟩),
  (scl [81,97,41,22,16], ⟨0, 0, [(22,1),(41,-1),(81,1),(97,-1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [-7,41,28,19,16], ⟨7, 1, [(16,1),(19,1),(28,-1),(41,-1)]⟩),
  (scl [51,45,21,19,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(51,-1)]⟩),
  (scl [81,84,41], ⟨0, 0, [(41,-1),(81,1),(84,1)]⟩),
  (scl [57,81,19,16], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [59,81,24,21], ⟨0, 0, [(21,1),(24,-1),(59,-1),(81,1)]⟩),
  (scl [54,81,24,21,19], ⟨0, 0, [(19,-1),(21,1),(24,-1),(54,1),(81,1)]⟩),
  (scl [81,102,41,19,16], ⟨0, 0, [(81,1),(102,1)]⟩),
  (scl [81,103,41,19,16], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,21,19,16,-140], ⟨140, 1, [(16,1),(19,1),(21,1),(42,-1)]⟩),
  (scl [80,127,21], ⟨0, 0, [(21,-1),(80,-1),(127,1)]⟩),
  (scl [51,102,142,22], ⟨0, 0, [(22,1),(51,1),(102,1),(142,-2)]⟩),
  (scl [51,103,142,22], ⟨0, 0, [(22,1),(51,1),(103,-1),(142,-1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [81,2,21], ⟨0, 0, [(2,-1),(21,1),(81,1)]⟩),
  (scl [2,39,23], ⟨0, 0, [(2,-1),(23,1),(39,1)]⟩),
  (scl [2,39,25], ⟨0, 0, [(2,-1),(25,1),(39,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (scl [127,-8,29], ⟨8, 1, [(29,-1),(127,1)]⟩),
  (scl [127,2,-159], ⟨159, 1, [(2,1),(127,1)]⟩),
  (scl [60,2,34], ⟨0, 0, [(2,-1),(34,1),(60,1)]⟩),
  (scl [60,75,51,37], ⟨0, 0, [(37,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [37,34,19], ⟨0, 0, [(19,1),(34,-1),(37,-1)]⟩),
  (scl [176,141,47,19,-175], ⟨175, 1, [(19,-2),(47,2),(141,1),(176,2)]⟩),
  (scl [176,19,-157], ⟨157, 1, [(19,-1),(176,1)]⟩),
  (scl [51,42,19], ⟨0, 0, [(19,1),(42,-1),(51,-1)]⟩),
  (scl [37,25,19], ⟨0, 0, [(19,1),(25,-1),(37,-1)]⟩),
  (scl [75,142,47], ⟨0, 0, [(47,1),(75,1),(142,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [142,2,-28], ⟨28, 1, [(2,-1),(142,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [72,83,22], ⟨0, 0, [(22,1),(72,1),(83,1)]⟩),
  (scl [72,89,22], ⟨0, 0, [(22,1),(72,1),(89,-1)]⟩),
  (scl [87,47,22], ⟨0, 0, [(22,-1),(47,1),(87,1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [127,81,159,50], ⟨0, 0, [(50,1),(81,1),(127,1),(159,-1)]⟩),
  (scl [127,45,19], ⟨0, 0, [(19,1),(45,1),(127,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [81,142,50], ⟨0, 0, [(50,1),(81,1),(142,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [77,56,16,12], ⟨0, 0, [(56,1),(77,-1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [127,81,55,16,12], ⟨0, 0, [(12,1),(16,1),(55,-1),(81,-1),(127,-1)]⟩),
  (scl [28,12,-23], ⟨23, 1, [(12,1),(28,-1)]⟩),
  (scl [54,-70,12], ⟨70, 1, [(12,1),(54,-1)]⟩),
  (scl [58,-2,28,12], ⟨2, 1, [(12,1),(28,-1),(58,1)]⟩),
  (scl [58,12,-142], ⟨142, 1, [(12,1),(58,1)]⟩),
  (scl [100,49,22], ⟨0, 0, [(22,1),(49,1),(100,-1)]⟩),
  (scl [157,2,33,12,-158], ⟨158, 1, [(2,1),(12,2),(33,-1),(157,1)]⟩),
  (scl [157,2,33,-143], ⟨143, 1, [(2,1),(33,-1),(157,1)]⟩),
  (scl [157,2,33,-141], ⟨141, 1, [(2,-1),(33,-1),(157,1)]⟩),
  (scl [48,35,12], ⟨0, 0, [(12,1),(35,-1),(48,-1)]⟩),
  (scl [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (scl [2,38,24], ⟨0, 0, [(2,-1),(24,1),(38,1)]⟩),
  (scl [62,2,12], ⟨0, 0, [(2,-1),(12,1),(62,1)]⟩),
  (scl [142,38,12], ⟨0, 0, [(12,1),(38,1),(142,-1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [53,30], ⟨0, 0, [(30,1),(53,1)]⟩),
  (scl [53,24], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [2,39,29,16], ⟨0, 0, [(2,-1),(16,1),(29,-1),(39,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [51,117,142,23], ⟨0, 0, [(23,1),(51,1),(117,-1),(142,-1)]⟩),
  (scl [116,51,142,23], ⟨0, 0, [(23,1),(51,1),(116,1),(142,-2)]⟩),
  (scl [65,41], ⟨0, 0, [(41,-1),(65,1)]⟩),
  (scl [2,38,29,16], ⟨0, 0, [(2,-1),(16,1),(29,-1),(38,1)]⟩),
  (scl [-60,2,25], ⟨60, 1, [(2,1),(25,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [63,2,16,12], ⟨0, 0, [(2,-2),(12,1),(16,1),(63,1)]⟩),
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [49,26,16,12], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [75,47,2], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  (scl [75,49,2,21], ⟨0, 0, [(2,-1),(21,1),(49,-1),(75,1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [58,34,19], ⟨0, 0, [(19,1),(34,-1),(58,-1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [80,66,19], ⟨0, 0, [(19,1),(66,-1),(80,-1)]⟩),
  (scl [104,97,19], ⟨0, 0, [(97,1),(104,-1)]⟩),
  (scl [127,103,97,19], ⟨0, 0, [(97,1),(103,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [127,67,159,50,19], ⟨0, 0, [(19,1),(50,1),(67,1),(127,2),(159,-2)]⟩),
  (scl [77,127,19], ⟨0, 0, [(19,-1),(77,-1),(127,1)]⟩),
  (scl [73,19], ⟨0, 0, [(19,-1),(73,1)]⟩),
  (scl [65,42,21], ⟨0, 0, [(42,-1),(65,1)]⟩),
  (scl [70,42,21], ⟨0, 0, [(21,1),(42,-1),(70,-1)]⟩),
  (scl [51,142,21], ⟨0, 0, [(21,1),(51,1),(142,-1)]⟩),
  (scl [149,19,-150], ⟨150, 1, [(19,-1),(149,1)]⟩),
  (scl [33,19,12,-41], ⟨41, 1, [(12,-1),(19,1),(33,1)]⟩),
  (scl [127,120,50,12], ⟨0, 0, [(12,-1),(50,1),(120,1)]⟩),
  (scl [40,35,19,12], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [105,98,19], ⟨0, 0, [(98,1),(105,-1)]⟩),
  (scl [87,98,16], ⟨0, 0, [(87,1),(98,-1)]⟩),
  (scl [51,98,29,19,12], ⟨0, 0, [(29,1),(51,-1),(98,1)]⟩),
  (scl [101,29,19,12,-140], ⟨140, 1, [(12,1),(19,1),(29,1),(101,1)]⟩),
  (scl [51,29,21,12], ⟨0, 0, [(12,1),(21,-1),(29,1),(51,-1)]⟩),
  (scl [140,16,12,-38], ⟨38, 1, [(12,-1),(16,-1),(140,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [51,104,140,12,-137], ⟨137, 1, [(12,1),(51,-1),(104,1),(140,2)]⟩),
  (scl [105,47,24,19,12], ⟨0, 0, [(12,1),(19,-1),(24,-1),(47,1),(105,1)]⟩),
  (scl [105,140,28,21], ⟨0, 0, [(21,-1),(28,-1),(105,-1),(140,1)]⟩),
  (scl [102,139,21], ⟨0, 0, [(21,-1),(102,1),(139,1)]⟩),
  (scl [101,34,28,12], ⟨0, 0, [(12,1),(28,-1),(34,-1),(101,-1)]⟩),
  (scl [98,34,22,21,12], ⟨0, 0, [(12,1),(21,-1),(22,1),(34,-1),(98,-1)]⟩),
  (scl [49,36,21,12], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [127,-49,19], ⟨49, 1, [(19,-1),(127,1)]⟩),
  (scl [49,29,19,12], ⟨0, 0, [(12,1),(19,-1),(29,1),(49,-1)]⟩),
  (scl [105,87,19,16], ⟨0, 0, [(87,1),(105,-1)]⟩),
  (scl [101,140,19,12,-29], ⟨29, 1, [(12,-1),(19,-1),(101,-1),(140,1)]⟩),
  (scl [43,31,21,12], ⟨0, 0, [(12,1),(21,-1),(31,1),(43,-1)]⟩),
  (scl [43,26,12], ⟨0, 0, [(12,1),(26,-1),(43,-1)]⟩),
  (scl [43,27,12], ⟨0, 0, [(27,1),(43,-1)]⟩),
  (scl [92,22,16], ⟨0, 0, [(16,-1),(22,1),(92,-1)]⟩),
  (scl [34,12,-45], ⟨45, 1, [(12,1),(34,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [105,21,16,-92], ⟨92, 1, [(16,-1),(21,1),(105,1)]⟩),
  (scl [36,21,19,16,12,-174], ⟨174, 1, [(12,1),(16,1),(19,1),(21,1),(36,1)]⟩),
  (scl [151,12,-152], ⟨152, 1, [(12,-1),(151,1)]⟩),
  (scl [35,21,19,16,12,-154], ⟨154, 1, [(12,1),(16,1),(19,1),(21,1),(35,-1)]⟩),
  (scl [92,49,19,16,-28], ⟨28, 1, [(16,-1),(19,1),(49,1),(92,-1)]⟩),
  (scl [142,49,19], ⟨0, 0, [(19,1),(49,1),(142,-1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [49,19,16,12,-33], ⟨33, 1, [(12,1),(16,1),(19,-1),(49,-1)]⟩),
  (scl [59,154,16,12], ⟨0, 0, [(12,-1),(16,-1),(59,-1),(154,1)]⟩),
  (scl [53,154,16,12], ⟨0, 0, [(12,-1),(16,-1),(53,1),(154,1)]⟩),
  (scl [77,63,154,16,12], ⟨0, 0, [(63,1),(77,-1),(154,1)]⟩),
  (scl [80,56,19,16,12], ⟨0, 0, [(56,1),(80,-1)]⟩),
  (scl [53,39,19], ⟨0, 0, [(39,1),(53,1)]⟩),
  (scl [53,174,16,12], ⟨0, 0, [(12,-1),(16,-1),(53,1),(174,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [56,174,21,19,16,12], ⟨0, 0, [(12,-1),(16,-1),(19,-1),(21,-1),(56,-1),(174,1)]⟩),
  (scl [55,21,19,16,12,-139], ⟨139, 1, [(12,1),(16,1),(19,1),(21,1),(55,-1)]⟩),
  (scl [76,127,-55,16,12], ⟨55, 1, [(12,1),(16,1),(76,-1),(127,-1)]⟩),
  (scl [67,-55,12], ⟨55, 1, [(12,1),(67,-1)]⟩),
  (scl [62,81,21,16,12], ⟨0, 0, [(12,1),(21,-1),(62,1),(81,-1)]⟩),
  (scl [57,64,21,19,12], ⟨0, 0, [(57,1),(64,1)]⟩),
  (scl [142,39,19,16,12], ⟨0, 0, [(12,1),(16,1),(19,1),(39,1),(142,-3)]⟩),
  (scl [39,19,16,12,-154], ⟨154, 1, [(12,1),(16,1),(19,1),(39,1)]⟩),
  (scl [102,93,153,21,19,16], ⟨0, 0, [(21,-1),(102,1),(153,1)]⟩),
  (scl [103,153,21], ⟨0, 0, [(21,-4),(103,-4),(153,1)]⟩),
  (scl [83,153,19,16], ⟨0, 0, [(16,-1),(19,-1),(83,1),(153,1)]⟩),
  (scl [82,153,16], ⟨0, 0, [(16,-1),(82,1),(153,1)]⟩),
  (scl [88,153,16], ⟨0, 0, [(16,-4),(88,-4),(153,1)]⟩),
  (scl [85,153,21,19,16], ⟨0, 0, [(16,-1),(19,-1),(21,-1),(85,-1),(153,1)]⟩),
  (scl [89,153,19,16], ⟨0, 0, [(16,-1),(19,-1),(89,-1),(153,1)]⟩),
  (scl [84,153,21,19,16], ⟨0, 0, [(16,-1),(19,-1),(21,-1),(84,1),(153,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [2,34,24,19], ⟨0, 0, [(2,-1),(19,1),(24,1),(34,-1)]⟩),
  (scl [142,43,21,19,16], ⟨0, 0, [(16,1),(19,1),(21,1),(43,1),(142,-3)]⟩),
  (scl [43,2,29,21,19,16,12], ⟨0, 0, [(2,-2),(12,-1),(16,1),(19,1),(21,1),(29,-1),(43,1)]⟩),
  (scl [43,2,30,21,19,12], ⟨0, 0, [(2,-1),(12,-1),(19,1),(21,1),(30,-1),(43,1)]⟩),
  (scl [59,34,19], ⟨0, 0, [(19,1),(34,-1),(59,-1)]⟩),
  (scl [80,34,21,19,16,12], ⟨0, 0, [(12,1),(16,1),(19,1),(21,-2),(34,-1),(80,-2)]⟩),
  (scl [61,-1,12], ⟨1, 1, [(12,1),(61,1)]⟩),
  (scl [78,-61,19,12], ⟨61, 1, [(12,-1),(19,1),(78,1)]⟩),
  (scl [94,153,34,22,16,12], ⟨0, 0, [(22,1),(34,-1),(94,1),(153,1)]⟩),
  (scl [99,153,34,22,16,12], ⟨0, 0, [(22,1),(34,-1),(99,-1),(153,1)]⟩),
  (scl [95,153,34,22,21,16,12], ⟨0, 0, [(21,-1),(22,1),(34,-1),(95,1),(153,1)]⟩),
  (scl [100,153,22,19], ⟨0, 0, [(19,-1),(22,1),(100,-1),(153,1)]⟩),
  (scl [96,153,34,22,21,16,12], ⟨0, 0, [(21,-1),(22,1),(34,-1),(96,-1),(153,1)]⟩),
  (scl [153,34,29,19,16,12,-151], ⟨151, 1, [(12,1),(16,1),(19,1),(29,-1),(34,-1),(153,1)]⟩),
  (scl [153,34,29,19,16,12,-149], ⟨149, 1, [(12,1),(16,2),(19,2),(29,-1),(34,-1),(153,1)]⟩),
  (scl [97,153,22,21,19], ⟨0, 0, [(19,-1),(21,-1),(22,1),(97,-1),(153,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [91,153,28,19,16], ⟨0, 0, [(16,-1),(19,-1),(28,-1),(91,-1),(153,1)]⟩),
  (scl [86,153,28,21,19,16], ⟨0, 0, [(16,-1),(19,-1),(21,-1),(28,-1),(86,-1),(153,1)]⟩),
  (scl [104,153,28,21], ⟨0, 0, [(21,-1),(28,-1),(104,-1),(153,1)]⟩),
  (scl [127,104,93,139,21,19,16], ⟨0, 0, [(21,-1),(104,-1),(127,-1),(139,1)]⟩),
  (scl [104,86,19,16], ⟨0, 0, [(86,1),(104,-1)]⟩),
  (scl [87,96,139,16], ⟨0, 0, [(87,1),(96,-1),(139,1)]⟩),
  (scl [127,90,139,16], ⟨0, 0, [(16,-2),(90,-2),(127,-1),(139,1)]⟩),
  (scl [83,139,19,16], ⟨0, 0, [(16,-1),(19,-1),(83,1),(139,1)]⟩),
  (scl [82,139,16], ⟨0, 0, [(16,-1),(82,1),(139,1)]⟩),
  (scl [88,139,16], ⟨0, 0, [(16,-3),(88,-3),(139,1)]⟩),
  (scl [89,139,19,16], ⟨0, 0, [(16,-1),(19,-1),(89,-1),(139,1)]⟩),
  (scl [84,139,21,19,16], ⟨0, 0, [(16,-1),(19,-1),(21,-1),(84,1),(139,1)]⟩),
  (scl [127,91,139,19,16], ⟨0, 0, [(16,-1),(19,-1),(91,-1),(127,-1),(139,1)]⟩),
  (scl [103,93,139,21,19,16], ⟨0, 0, [(21,-1),(103,-1),(139,1)]⟩),
  (scl [127,103,86,19,16], ⟨0, 0, [(86,1),(103,-1)]⟩),
  (scl [127,139,22,12,-151], ⟨151, 1, [(12,1),(22,1),(127,1),(139,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [127,139,-62,16,12], ⟨62, 1, [(12,-1),(16,-1),(127,-1),(139,1)]⟩),
  (scl [-60,139,19,16,12], ⟨60, 1, [(12,-1),(16,-1),(19,-1),(139,1)]⟩),
  (scl [127,139,22,19,16,12,-149], ⟨149, 1, [(12,1),(16,1),(19,1),(22,1),(127,1),(139,1)]⟩),
  (scl [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [92,45,28], ⟨0, 0, [(28,-1),(45,1),(92,-1)]⟩),
  (scl [101,41,16,-28], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  (scl [41,26,21], ⟨0, 0, [(26,-1),(41,1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [72,127,115,-60,19], ⟨60, 1, [(19,-1),(72,1),(115,-1),(127,1)]⟩),
  (scl [49,25,16], ⟨0, 0, [(16,1),(25,-1),(49,-1)]⟩),
  (scl [49,30,19,16], ⟨0, 0, [(16,1),(19,-1),(30,1),(49,-1)]⟩),
  (scl [49,31,16], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [2,35,25,21], ⟨0, 0, [(2,-1),(21,1),(25,1),(35,-1)]⟩),
  (scl [142,45,19,16], ⟨0, 0, [(16,1),(19,1),(45,1),(142,-2)]⟩),
  (scl [2,39,30,19], ⟨0, 0, [(2,-1),(19,1),(30,-1),(39,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [142,-65,19,16], ⟨65, 1, [(16,1),(19,1),(142,-1)]⟩),
  (scl [74,43,16], ⟨0, 0, [(43,1),(74,1)]⟩),
  (scl [74,45,21,16], ⟨0, 0, [(21,-1),(45,1),(74,1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [53,44,12], ⟨0, 0, [(12,-1),(44,1),(53,1)]⟩),
  (scl [44,16,12,-37], ⟨37, 1, [(12,-1),(16,1),(44,1)]⟩),
  (scl [51,21,12,-37], ⟨37, 1, [(12,-1),(21,1),(51,1)]⟩),
  (scl [80,154,21], ⟨0, 0, [(21,-3),(80,-3),(154,1)]⟩),
  (scl [80,45,21,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(80,-1)]⟩),
  (scl [69,42,21], ⟨0, 0, [(21,1),(42,-1),(69,-1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩),
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [56,2,34,21], ⟨0, 0, [(2,-2),(21,1),(34,1),(56,1)]⟩),
  (scl [59,2,30], ⟨0, 0, [(30,1),(59,-1)]⟩),
  (scl [55,2,34,21], ⟨0, 0, [(2,-1),(21,1),(34,1),(55,-1)]⟩),
  (scl [41,27,21], ⟨0, 0, [(27,1),(41,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [57,2,35,30,16,12], ⟨0, 0, [(2,-3),(12,1),(16,1),(30,1),(35,1),(57,1)]⟩),
  (scl [57,2,21,16,12], ⟨0, 0, [(2,-3),(12,1),(16,1),(21,1),(57,1)]⟩),
  (scl [70,41,2], ⟨0, 0, [(2,-1),(41,1),(70,1)]⟩),
  (scl [56,41,2,21,12], ⟨0, 0, [(2,-3),(12,1),(21,1),(41,1),(56,1)]⟩),
  (scl [127,115,-47,21,12], ⟨47, 1, [(12,1),(21,1),(115,-1),(127,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [51,26,12], ⟨0, 0, [(12,1),(26,-1),(51,-1)]⟩),
  (scl [40,31,19], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [142,43,21,19], ⟨0, 0, [(19,1),(21,1),(43,1),(142,-2)]⟩),
  (scl [142,42,21,19], ⟨0, 0, [(19,1),(21,1),(42,-1),(142,-1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [119,42,24,19], ⟨0, 0, [(24,1),(42,-1),(119,-1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [76,140,38,29,21,19,12,-150], ⟨150, 1, [(12,-1),(19,1),(21,1),(29,-1),(38,-1),(76,1),(140,3)]⟩),
  (scl [76,140,38,29,21,19,12,-148], ⟨148, 1, [(12,-1),(19,2),(21,2),(29,-1),(38,-1),(76,1),(140,3)]⟩),
  (scl [43,2,24,21,19,12], ⟨0, 0, [(2,-2),(12,-1),(19,1),(21,1),(24,1),(43,1)]⟩),
  (scl [76,2,21,19], ⟨0, 0, [(2,-2),(19,1),(21,1),(76,1)]⟩),
  (scl [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (scl [88,-83,19], ⟨83, 1, [(19,1),(88,-1)]⟩),
  (scl [53,122,40,37,22,21,12], ⟨0, 0, [(21,-1),(22,1),(40,1),(122,-1)]⟩),
  (scl [121,53,40,37,22,21,12], ⟨0, 0, [(21,-1),(22,1),(40,1),(121,1)]⟩),
  (scl [53,104,40,21,12], ⟨0, 0, [(12,1),(21,-1),(40,1),(53,-1),(104,-1)]⟩),
  (scl [53,94,40,37,19,12], ⟨0, 0, [(19,-1),(94,1)]⟩),
  (scl [53,99,40,37,19,12], ⟨0, 0, [(12,1),(19,-1),(37,1),(99,-1)]⟩),
  (scl [53,102,98,40,37,19,12], ⟨0, 0, [(98,1),(102,1)]⟩),
  (scl [102,97,37,19,12], ⟨0, 0, [(97,1),(102,1)]⟩),
  (scl [53,100,40,19,12], ⟨0, 0, [(12,1),(19,-1),(40,1),(53,-1),(100,-1)]⟩),
  (scl [53,40,37,21,12,123], ⟨0, 0, [(21,-1),(40,1),(123,-1)]⟩),
  (scl [124,40,37,21,12], ⟨0, 0, [(21,-1),(40,1),(124,-1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [53,122,40,37,21,12], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (scl [121,53,40,37,21,12], ⟨0, 0, [(21,-1),(40,1),(121,1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [62,66,47,12], ⟨0, 0, [(47,-1),(62,1),(66,1)]⟩),
  (scl [2,39,24], ⟨0, 0, [(2,-1),(24,1),(39,1)]⟩),
  (scl [2,33,21,123], ⟨0, 0, [(21,-1),(33,1),(123,-1)]⟩),
  (scl [124,142,2,33,21], ⟨0, 0, [(21,-1),(33,1),(124,-1)]⟩),
  (scl [122,2,33,21], ⟨0, 0, [(21,-1),(33,1),(122,-1)]⟩),
  (scl [121,2,33,21], ⟨0, 0, [(2,-1),(21,-1),(33,1),(121,1)]⟩),
  (scl [126,142,33,21,12], ⟨0, 0, [(12,1),(21,1),(33,-1),(126,1),(142,-1)]⟩),
  (scl [75,65,37,24,21], ⟨0, 0, [(21,1),(24,-2),(37,-2),(65,1),(75,1)]⟩),
  (scl [70,75,37,24,21], ⟨0, 0, [(21,1),(24,-1),(37,-1),(70,-1),(75,1)]⟩),
  (scl [75,66,37,24], ⟨0, 0, [(24,-1),(37,-1),(66,1),(75,1)]⟩),
  (scl [44,37,12,-16], ⟨16, 1, [(12,1),(37,1),(44,-1)]⟩),
  (scl [37,26,21], ⟨0, 0, [(21,1),(26,-1),(37,-1)]⟩),
  (scl [74,51,19], ⟨0, 0, [(19,-1),(51,1),(74,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [51,126,40], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  (scl [75,51,54,40,12], ⟨0, 0, [(40,1),(51,1),(54,-1),(75,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [75,54,47,12,-41], ⟨41, 1, [(12,-1),(47,1),(54,1),(75,1)]⟩),
  (scl [75,127,-59,47,16,12], ⟨59, 1, [(12,-1),(16,-1),(47,1),(75,1),(127,1)]⟩),
  (scl [54,126,-75,12], ⟨75, 1, [(12,1),(54,-1),(126,1)]⟩),
  (scl [74,127,68,16], ⟨0, 0, [(68,1),(74,1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [75,62,47,16,12], ⟨0, 0, [(12,1),(47,-1),(62,1),(75,-1)]⟩),
  (scl [77,62,38,19,16,12], ⟨0, 0, [(12,1),(19,-1),(38,1),(62,1),(77,-1)]⟩),
  (scl [142,35,19,16,12], ⟨0, 0, [(12,1),(16,1),(19,1),(35,-1),(142,-2)]⟩),
  (scl [142,42,19,16], ⟨0, 0, [(16,1),(19,1),(42,-1),(142,-1)]⟩),
  (scl [142,48,19], ⟨0, 0, [(19,1),(48,1),(142,-1)]⟩),
  (scl [120,142,47,19,12], ⟨0, 0, [(12,1),(19,1),(47,-1),(120,-1),(142,-1)]⟩),
  (scl [116,142,47,28,19,12], ⟨0, 0, [(12,1),(19,1),(47,-1),(116,1),(142,-2)]⟩),
  (scl [142,34,19,12], ⟨0, 0, [(12,1),(19,1),(34,-1),(142,-1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [81,118,142,47,28,19,12], ⟨0, 0, [(12,1),(81,1),(118,-1),(142,-1)]⟩),
  (scl [19,12,-115], ⟨115, 1, [(12,1),(19,-1)]⟩),
  (scl [81,-66,33,19,12], ⟨66, 1, [(12,-1),(19,1),(33,1),(81,-1)]⟩),
  (scl [81,142,47,33,28,19,-176], ⟨176, 1, [(19,2),(28,-1),(33,1),(47,-1),(81,-1),(142,2)]⟩),
  (scl [51,118,28,12], ⟨0, 0, [(28,-1),(51,1),(118,-1)]⟩),
  (scl [51,120,142,12], ⟨0, 0, [(12,1),(51,1),(120,-1),(142,-1)]⟩),
  (scl [57,66,34,19,16,12], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [60,51,81,38,19,16,12], ⟨0, 0, [(12,1),(19,-1),(38,2),(51,-1),(60,-1),(81,1)]⟩),
  (scl [62,51,97,28,19,16,12], ⟨0, 0, [(16,1),(19,-1),(28,-1),(51,1),(62,1),(97,-1)]⟩),
  (scl [62,99,34,28,19,16,12], ⟨0, 0, [(12,1),(19,1),(28,-1),(34,-2),(62,1),(99,-1)]⟩),
  (scl [62,100,34,28,16,12], ⟨0, 0, [(12,1),(28,-1),(34,-1),(62,1),(100,-1)]⟩),
  (scl [62,51,96,34,28,16,12], ⟨0, 0, [(12,1),(28,-1),(34,-1),(51,1),(62,1),(96,-1)]⟩),
  (scl [62,51,95,34,28,16,12], ⟨0, 0, [(28,-1),(34,-1),(51,1),(62,1),(95,1)]⟩),
  (scl [94,34,28,19,16,12], ⟨0, 0, [(19,-1),(94,1)]⟩),
  (scl [51,99,55,34,28,19,16,12], ⟨0, 0, [(12,1),(16,1),(19,-1),(34,-1),(99,-2)]⟩),
  (scl [51,100,55,34,28,19,16,12], ⟨0, 0, [(12,1),(16,1),(19,-1),(28,-1),(34,-1),(100,-2)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [96,55,34,28,19,16,12], ⟨0, 0, [(12,1),(19,1),(28,-1),(34,-1),(55,-1),(96,-1)]⟩),
  (scl [95,55,34,28,19,16,12], ⟨0, 0, [(55,-1),(95,1)]⟩),
  (scl [97,55,28,16,12], ⟨0, 0, [(16,1),(28,-1),(55,-1),(97,-1)]⟩),
  (scl [77,34,12], ⟨0, 0, [(12,1),(34,-1),(77,-1)]⟩),
  (scl [60,75,51,33], ⟨0, 0, [(33,1),(51,1),(60,1),(75,-1)]⟩),
  (scl [59,-70,19,12], ⟨70, 1, [(12,1),(19,-1),(59,1)]⟩),
  (scl [57,66,12], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [59,-78,33,19], ⟨78, 1, [(19,-1),(33,1),(59,1)]⟩),
  (scl [70,-59,19,12], ⟨59, 1, [(12,-1),(19,1),(70,1)]⟩),
  (scl [60,116,127,50,49,33,22,12], ⟨0, 0, [(22,1),(50,-1),(116,1)]⟩),
  (scl [60,127,117,50,49,33,22,12], ⟨0, 0, [(22,1),(50,-1),(117,-1)]⟩),
  (scl [118,50,22,12], ⟨0, 0, [(22,1),(50,-1),(118,-1)]⟩),
  (scl [62,116,127,50,33,22,12], ⟨0, 0, [(22,1),(50,-1),(116,1)]⟩),
  (scl [62,127,117,50,33,22,12], ⟨0, 0, [(22,1),(50,-1),(117,-1)]⟩),
  (scl [127,97,55,33,22], ⟨0, 0, [(22,1),(55,-1),(97,-1)]⟩),
  (scl [127,94,49,22], ⟨0, 0, [(22,1),(49,1),(94,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [127,99,49,22], ⟨0, 0, [(22,1),(49,1),(99,-1)]⟩),
  (scl [96,50,49,22], ⟨0, 0, [(22,1),(49,1),(50,-1),(96,-1)]⟩),
  (scl [95,50,49,22], ⟨0, 0, [(22,1),(49,1),(50,-1),(95,1)]⟩),
  (scl [62,105,97,49,33], ⟨0, 0, [(33,1),(49,1),(62,1),(97,-1),(105,1)]⟩),
  (scl [60,105,97,33], ⟨0, 0, [(33,1),(60,1),(97,-1),(105,1)]⟩),
  (scl [62,127,105,99,50,49,33], ⟨0, 0, [(49,1),(50,1),(62,1),(99,-1),(105,1)]⟩),
  (scl [62,127,105,100,50,49,33], ⟨0, 0, [(33,1),(49,2),(62,2),(100,-2),(127,-1)]⟩),
  (scl [62,127,105,96,49,33], ⟨0, 0, [(49,1),(62,1),(96,-1),(105,1)]⟩),
  (scl [62,127,94,49,33], ⟨0, 0, [(49,1),(62,1),(94,1)]⟩),
  (scl [62,90,12], ⟨0, 0, [(62,1),(90,-1)]⟩),
  (scl [127,85,94,50,33,12], ⟨0, 0, [(85,1),(94,1)]⟩),
  (scl [60,127,93,94,49,33,12], ⟨0, 0, [(12,-1),(60,1),(93,1),(94,1)]⟩),
  (scl [60,90,49,12], ⟨0, 0, [(49,-1),(60,1),(90,-1)]⟩),
  (scl [127,86,94,50,33,12], ⟨0, 0, [(50,1),(86,1),(94,1)]⟩),
  (scl [60,127,82,49,12], ⟨0, 0, [(60,1),(82,1)]⟩),
  (scl [60,89,12], ⟨0, 0, [(60,1),(89,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [60,83,12], ⟨0, 0, [(60,1),(83,1)]⟩),
  (scl [60,127,91,12], ⟨0, 0, [(12,1),(60,1),(91,-1),(127,-1)]⟩),
  (scl [60,100,33], ⟨0, 0, [(33,1),(60,1),(100,-1)]⟩),
  (scl [60,96,50,33], ⟨0, 0, [(33,1),(50,-1),(60,1),(96,-1)]⟩),
  (scl [60,127,99,33], ⟨0, 0, [(60,1),(99,-1)]⟩),
  (scl [75,79,127,49], ⟨0, 0, [(75,1),(79,1)]⟩),
  (scl [80,62,127,98,49,33,22], ⟨0, 0, [(22,-1),(49,-1),(62,1),(80,-1),(98,1),(127,1)]⟩),
  (scl [127,26,16,12], ⟨0, 0, [(12,1),(16,1),(26,-1),(127,-1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [55,47,2,33,29,12], ⟨0, 0, [(2,-2),(12,1),(29,1),(33,1),(47,1),(55,-1)]⟩),
  (scl [63,51,47,2,33,29,12], ⟨0, 0, [(2,-3),(12,1),(29,1),(33,1),(47,1),(51,1),(63,1)]⟩),
  (scl [57,47,2,33,29,12], ⟨0, 0, [(2,-4),(12,2),(29,2),(33,1),(47,1),(57,1)]⟩),
  (scl [51,55,45,2,29,12], ⟨0, 0, [(2,-1),(12,2),(29,1),(45,-1),(51,-1),(55,-1)]⟩),
  (scl [57,51,45,2,29,12], ⟨0, 0, [(2,-1),(12,1),(45,1),(51,-1),(57,1)]⟩),
  (scl [51,47,2,34,29,16], ⟨0, 0, [(2,-1),(16,1),(29,-1),(34,-1),(47,1),(51,1)]⟩),
  (scl [51,66,41,2,29,12], ⟨0, 0, [(2,-1),(12,1),(29,1),(41,1),(51,-1),(66,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [51,68,45,2,29,12], ⟨0, 0, [(2,-1),(12,1),(29,1),(51,-1),(68,1)]⟩),
  (scl [96,55,34,29,19,16,12], ⟨0, 0, [(16,1),(55,-1),(96,-1)]⟩),
  (scl [95,55,34,29,19,16,12], ⟨0, 0, [(55,-1),(95,1)]⟩),
  (scl [51,100,55,34,29,19,16,12], ⟨0, 0, [(16,1),(29,-1),(34,-1),(100,-1)]⟩),
  (scl [51,94,55,34,29,19,16,12], ⟨0, 0, [(29,1),(51,-1),(55,-1),(94,1)]⟩),
  (scl [51,103,34,29,19,16], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [62,51,96,34,29,16,12], ⟨0, 0, [(16,1),(29,-1),(34,-1),(51,1),(62,1),(96,-1)]⟩),
  (scl [62,51,95,34,29,16,12], ⟨0, 0, [(29,-1),(34,-1),(51,1),(62,1),(95,1)]⟩),
  (scl [62,100,34,29,16,12], ⟨0, 0, [(16,1),(29,-1),(34,-1),(62,1),(100,-1)]⟩),
  (scl [62,94,34,29,19,16,12], ⟨0, 0, [(34,-1),(62,1),(94,1)]⟩),
  (scl [137,34,29,19,16,12,-139], ⟨139, 1, [(12,-1),(16,-1),(19,-1),(29,1),(34,1),(137,1)]⟩),
  (scl [51,102,34,29,19,16], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [99,34,29,19,16,12], ⟨0, 0, [(12,1),(19,-1),(29,1),(99,-1)]⟩),
  (scl [77,2,29,19,12], ⟨0, 0, [(12,1),(19,-1),(29,1),(77,-1)]⟩),
  (scl [51,53,96,40,37,22,19,12], ⟨0, 0, [(19,-1),(22,1),(51,1),(96,-1)]⟩),
  (scl [51,53,95,40,37,22,19,12], ⟨0, 0, [(19,-1),(22,1),(51,1),(95,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [51,53,103,40,37,22,12], ⟨0, 0, [(22,1),(51,1),(103,-1)]⟩),
  (scl [75,51,59,40,19,12], ⟨0, 0, [(19,-1),(40,1),(51,1),(59,1),(75,-1)]⟩),
  (scl [57,51,65,37,12], ⟨0, 0, [(57,1),(65,1)]⟩),
  (scl [57,51,69,37,19,12], ⟨0, 0, [(57,1),(69,-1)]⟩),
  (scl [71,57,51,37,19,12], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [77,37,19,12], ⟨0, 0, [(12,1),(19,-1),(37,1),(77,-1)]⟩),
  (scl [62,51,86,22,19,12], ⟨0, 0, [(19,-1),(22,1),(51,1),(62,1),(86,-1)]⟩),
  (scl [62,82,34,22,19,16,12], ⟨0, 0, [(22,1),(34,-2),(62,1),(82,1)]⟩),
  (scl [62,91,34,22,16,12], ⟨0, 0, [(22,1),(34,-1),(91,-1)]⟩),
  (scl [86,55,22,12], ⟨0, 0, [(22,1),(55,-1),(86,-1)]⟩),
  (scl [51,82,55,34,22,19,16,12], ⟨0, 0, [(16,-1),(22,1),(82,1)]⟩),
  (scl [51,83,55,34,22,19,16,12], ⟨0, 0, [(16,1),(22,1),(34,-2),(51,-1),(55,-1),(83,1)]⟩),
  (scl [51,91,55,34,22,19,16,12], ⟨0, 0, [(12,1),(16,-1),(19,-1),(22,2),(34,-1),(91,-2)]⟩),
  (scl [51,89,55,34,22,19,16,12], ⟨0, 0, [(12,1),(16,-1),(19,-1),(22,2),(34,-1),(89,-2)]⟩),
  (scl [51,90,55,34,22,19,16,12], ⟨0, 0, [(16,-1),(22,1),(90,-1)]⟩),
  (scl [51,55,2,16,12], ⟨0, 0, [(2,-1),(12,1),(16,1),(51,-1),(55,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [51,47,45,30,12], ⟨0, 0, [(12,1),(30,1),(45,-1),(47,-1),(51,-1)]⟩),
  (scl [51,27,12], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [49,25,12], ⟨0, 0, [(12,1),(25,-1),(49,-1)]⟩),
  (scl [75,51,2,19], ⟨0, 0, [(2,-1),(19,1),(51,-1),(75,1)]⟩),
  (scl [51,47,2,34,24], ⟨0, 0, [(2,-1),(24,1),(34,-1),(47,1),(51,1)]⟩),
  (scl [53,2,31,19], ⟨0, 0, [(2,-2),(19,1),(31,1),(53,1)]⟩),
  (scl [75,62,51,19,12], ⟨0, 0, [(12,1),(19,-1),(51,1),(62,1),(75,-1)]⟩),
  (scl [19,6], ⟨0, 0, [(6,-1),(19,1)]⟩),
  (scl [142,36,19], ⟨0, 0, [(19,1),(36,1),(142,-1)]⟩),
  (scl [60,2,33,19], ⟨0, 0, [(2,-2),(19,1),(33,1),(60,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [69,45,19], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [102,84,19,16], ⟨0, 0, [(84,-1),(102,1)]⟩),
  (scl [103,84,19,16], ⟨0, 0, [(19,1),(84,-1),(103,-1)]⟩),
  (scl [50,27,19,16], ⟨0, 0, [(27,1),(50,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [66,95,16], ⟨0, 0, [(66,-1),(95,1)]⟩),
  (scl [127,66,104,19,16], ⟨0, 0, [(16,1),(19,1),(66,-1),(104,-1),(127,-1)]⟩),
  (scl [79,55,19,16], ⟨0, 0, [(55,-1),(79,1)]⟩),
  (scl [70,77,16], ⟨0, 0, [(70,1),(77,-1)]⟩),
  (scl [68,2,19,16], ⟨0, 0, [(2,-2),(16,1),(19,1),(68,1)]⟩),
  (scl [80,57,19,16], ⟨0, 0, [(57,1),(80,-1)]⟩),
  (scl [93,45,22], ⟨0, 0, [(22,1),(45,1),(93,-1)]⟩),
  (scl [51,35,19,16], ⟨0, 0, [(16,1),(35,-1),(51,-1)]⟩),
  (scl [51,67,2,19,16], ⟨0, 0, [(2,-2),(16,1),(19,1),(51,-1),(67,1)]⟩),
  (scl [51,66,2,19,16], ⟨0, 0, [(2,-1),(16,1),(19,1),(51,-1),(66,-1)]⟩),
  (scl [72,76,51,45,19], ⟨0, 0, [(45,1),(51,-1),(72,-1),(76,1)]⟩),
  (scl [57,2,35,31,19,16,12], ⟨0, 0, [(2,-4),(12,1),(16,1),(19,1),(31,1),(35,1),(57,1)]⟩),
  (scl [117,19,-107], ⟨107, 1, [(19,1),(117,-1)]⟩),
  (scl [107,96,12], ⟨0, 0, [(96,1),(107,1)]⟩),
  (scl [103,96,19], ⟨0, 0, [(96,1),(103,-1)]⟩),
  (scl [80,95,19], ⟨0, 0, [(19,-1),(80,1),(95,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [80,102], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [80,96,22,19], ⟨0, 0, [(19,-1),(22,1),(80,1),(96,-1)]⟩),
  (scl [101,22,19], ⟨0, 0, [(19,-1),(22,1),(101,-1)]⟩),
  (scl [40,27,19,12], ⟨0, 0, [(27,1),(40,1)]⟩),
  (scl [40,26,19,12], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [53,81,50,40,37], ⟨0, 0, [(37,1),(40,-1),(50,1),(53,1),(81,1)]⟩),
  (scl [57,69,50,37,19,12], ⟨0, 0, [(50,1),(57,1),(69,-1)]⟩),
  (scl [70,75,51,40], ⟨0, 0, [(40,1),(51,1),(70,1),(75,-1)]⟩),
  (scl [72,2,19], ⟨0, 0, [(2,-1),(19,1),(72,1)]⟩),
  (scl [67,47,2], ⟨0, 0, [(2,-1),(47,1),(67,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [51,35,19], ⟨0, 0, [(19,1),(35,-1),(51,-1)]⟩),
  (scl [63,68,50,37], ⟨0, 0, [(37,1),(50,1),(63,-1),(68,1)]⟩),
  (scl [57,65,50,37,12], ⟨0, 0, [(50,1),(57,1),(65,1)]⟩),
  (scl [71,57,50,37,19,12], ⟨0, 0, [(50,1),(57,1),(71,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [60,74,50,40,12], ⟨0, 0, [(40,1),(50,-1),(60,1),(74,1)]⟩),
  (scl [75,66,40,37,12], ⟨0, 0, [(40,1),(66,-1),(75,-1)]⟩),
  (scl [75,99,50,37,22,12], ⟨0, 0, [(22,1),(50,1),(75,1),(99,-1)]⟩),
  (scl [75,94,50,37,22,12], ⟨0, 0, [(22,1),(50,1),(75,1),(94,1)]⟩),
  (scl [75,97,22], ⟨0, 0, [(22,1),(75,1),(97,-1)]⟩),
  (scl [74,59,50,40,19,12], ⟨0, 0, [(19,-1),(40,1),(50,-1),(59,1),(74,1)]⟩),
  (scl [75,116,42,2,37,24,19,12], ⟨0, 0, [(2,-3),(12,1),(19,1),(75,1),(116,1)]⟩),
  (scl [75,118,42,2,37,24,19], ⟨0, 0, [(2,-1),(19,1),(37,-1),(75,1),(118,-1)]⟩),
  (scl [75,120,42,2,37,24,19], ⟨0, 0, [(2,-1),(19,1),(37,-1),(75,1),(120,-1)]⟩),
  (scl [75,107,42,2,37,24,12], ⟨0, 0, [(2,-2),(12,1),(75,1),(107,1)]⟩),
  (scl [74,62,50,19,12], ⟨0, 0, [(12,1),(19,-1),(50,-1),(62,1),(74,1)]⟩),
  (scl [75,50,2,19], ⟨0, 0, [(2,-2),(19,1),(50,1),(75,1)]⟩),
  (scl [74,50,2,19], ⟨0, 0, [(2,-1),(19,1),(50,1),(74,-1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [75,36], ⟨0, 0, [(36,1),(75,-1)]⟩),
  (scl [47,2,-96], ⟨96, 1, [(2,1),(47,-1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,2,21,-28], ⟨28, 1, [(2,-1),(21,1),(80,1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [60,-61,34,12], ⟨61, 1, [(12,-1),(34,1),(60,1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [80,142,-21], ⟨21, 1, [(80,-1),(142,1)]⟩),
  (scl [56,2,35], ⟨0, 0, [(2,-1),(35,1),(56,1)]⟩),
  (scl [56,47,2,16,12], ⟨0, 0, [(2,-3),(12,1),(16,1),(47,1),(56,1)]⟩),
  (scl [56,48,2,16,12], ⟨0, 0, [(2,-2),(12,1),(16,1),(48,-1),(56,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [-56,2,26], ⟨56, 1, [(2,1),(26,-1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-17],[202,205]),
  (scl [-8],[201,206]),
  (scl [-32],[201,208]),
  (scl [-46],[202,209]),
  (scl [-33,-16,127],[201,210]),
  (scl [-105,-37,-22,-21],[201,214]),
  (scl [-23,28],[201,215]),
  (scl [-37,-28],[200,201,217]),
  (scl [-43,-38,-21],[202,201,219]),
  (scl [-9],[201,220]),
  (scl [-50,-48],[202,221]),
  (scl [-41,-38],[202,223]),
  (scl [-38,-25],[202,226]),
  (scl [-34,-30],[202,229]),
  (scl [-18],[202,232]),
  (scl [-127,-48],[202,233]),
  (scl [-75,-63,-50,-16],[201,237]),
  (scl [-57,-68],[201,238]),
  (scl [-77,-54,-16],[201,239]),
  (scl [-63,-51,-66],[201,240]),
  (scl [-45,34],[201,244]),
  (scl [-81,-48,-45,-16],[199,246]),
  (scl [-42,-21,34],[201,249]),
  (scl [-54,-42,-21],[201,250]),
  (scl [-62,-140,-16,153],[201,251]),
  (scl [-77,-55,-16],[201,253]),
  (scl [-80,-55,-16],[201,257]),
  (scl [-80,-42,-16],[202,258])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-72,62],[202,201,259]),
  (scl [-77,-140],[202,260]),
  (scl [-71,-57,-21],[202,201,261]),
  (scl [-152,-21,-16,148],[202,201,262]),
  (scl [-79,-67,-16],[202,263]),
  (scl [-80,-67,-16],[202,264]),
  (scl [-79,-66,-16],[202,265]),
  (scl [-56,-81,-41],[201,267]),
  (scl [-54,-45],[201,268]),
  (scl [-52],[201,269]),
  (scl [-127,-58],[201,270]),
  (scl [-71,-56,-47],[201,271]),
  (scl [-74,-55],[201,273]),
  (scl [-75,-55],[201,274]),
  (scl [-74,-56],[201,275]),
  (scl [-60,-77],[201,276]),
  (scl [-75,-63,-51],[201,279]),
  (scl [-63,-81,-50,-41],[201,280]),
  (scl [-127,37],[201,282]),
  (scl [-80,-50],[199,283]),
  (scl [-11],[201,289]),
  (scl [-10],[201,303]),
  (scl [224],[890,200,842,850,889,5]),
  (scl [-44,-35],[201,322]),
  (scl [-4],[201,326]),
  (scl [-3],[201,327]),
  (scl [-5],[201,328]),
  (scl [-44,-24],[201,329])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-41,-30],[202,332]),
  (scl [-40,-35,-21],[202,338]),
  (scl [-44,41],[202,342]),
  (scl [-49,-44,16],[202,343]),
  (scl [44,-41],[202,344]),
  (scl [-44,-25],[202,345]),
  (scl [-40,-25],[202,346]),
  (scl [-119,-47,-23],[202,348]),
  (scl [-47,-21,127],[202,349]),
  (scl [-65,-44],[202,350]),
  (scl [-75,-59,-49,-40,-37,-21],[202,353]),
  (scl [-75,-54,-49,-40,-37,-21],[202,354]),
  (scl [-75,-62,-49,-40,-37,-21],[202,355]),
  (scl [-60,-75,-49,-40,-37,-21],[202,356]),
  (scl [-63,-69,-49,-37],[202,357]),
  (scl [-126,-49,-40,-21],[202,359]),
  (scl [-57,-65,-49,-37,-21],[202,360]),
  (scl [-57,-69,-49,-37,-21],[202,361]),
  (scl [-51,-26,-16],[202,371]),
  (scl [-54,71,-33,-16],[202,372]),
  (scl [-41,-16,127],[202,373]),
  (scl [-68,-81,-16],[202,375]),
  (scl [-81,-96,-41,-22,-16],[202,376]),
  (scl [-98,-50,-22],[202,377]),
  (scl [-41,-28,-16],[200,202,379]),
  (scl [-51,-45,-21,-16],[202,380]),
  (scl [-57,-81,-16],[202,382]),
  (scl [-54,-81,-24,-21],[202,385])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-81,-102,-41,-16],[202,386]),
  (scl [-81,-103,-41,-16],[202,387]),
  (scl [-42,-21,-16,140],[202,390]),
  (scl [-127,-29],[842,401]),
  (scl [-37,-34],[202,405]),
  (scl [-176,-141,-47,175],[202,406]),
  (scl [-176,157],[202,407]),
  (scl [-51,-42],[202,408]),
  (scl [-37,-25],[202,409]),
  (scl [-127,-45],[202,421]),
  (scl [-77,-56,-16],[201,426]),
  (scl [-127,-81,-55,-16],[201,428]),
  (scl [-28,23],[201,429]),
  (scl [-54,70],[201,430]),
  (scl [-58,2,-28],[201,431]),
  (scl [-58,142],[201,432]),
  (scl [-157,-2,-33,158],[201,434]),
  (scl [-48,-35],[201,437]),
  (scl [-105,-119],[201,438]),
  (scl [-62,-2],[201,440]),
  (scl [-142,-38],[201,441]),
  (scl [-63,-2,-16],[201,459]),
  (scl [-49,-26,-16],[201,461]),
  (scl [-58,-34],[202,469]),
  (scl [-80,-66],[202,472]),
  (scl [-104,-97],[202,473]),
  (scl [-127,-103,-97],[202,474]),
  (scl [-127,-67,-159,-50],[202,475])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-77,-127],[202,476]),
  (scl [-73],[202,477]),
  (scl [-149,150],[202,481]),
  (scl [-33,41],[202,201,482]),
  (scl [-127,-120,-50],[201,483]),
  (scl [-40,-35],[202,201,484]),
  (scl [-105,-98],[202,485]),
  (scl [-51,-98,-29],[202,201,487]),
  (scl [-101,-29,140],[202,201,488]),
  (scl [-51,-29,-21],[201,489]),
  (scl [-140,-16,38],[201,490]),
  (scl [-51,-104,-140,137],[201,491]),
  (scl [-105,-47,-24],[202,201,492]),
  (scl [-101,-34,-28],[201,495]),
  (scl [-98,-34,-22,-21],[201,496]),
  (scl [-49,-36,-21],[201,497]),
  (scl [-127,49],[202,498]),
  (scl [-49,-29],[202,201,499]),
  (scl [-105,-87,-16],[202,500]),
  (scl [-101,-140,29],[202,201,501]),
  (scl [-43,-31,-21],[201,502]),
  (scl [-43,-26],[201,503]),
  (scl [-43,-27],[201,504]),
  (scl [-34,45],[201,506]),
  (scl [-36,-21,-16,174],[202,201,509]),
  (scl [-151,152],[201,510]),
  (scl [-35,-21,-16,154],[202,201,511]),
  (scl [-92,-49,-16,28],[202,512])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-142,-49],[202,513]),
  (scl [-49,-16,33],[202,201,516]),
  (scl [-59,-154,-16],[201,517]),
  (scl [-53,-154,-16],[201,518]),
  (scl [-77,-63,-154,-16],[201,519]),
  (scl [-80,-56,-16],[202,201,520]),
  (scl [-53,-39],[202,521]),
  (scl [-53,-174,-16],[201,522]),
  (scl [-56,-174,-21,-16],[202,201,523]),
  (scl [-55,-21,-16,139],[202,201,524]),
  (scl [-76,-127,55,-16],[201,525]),
  (scl [-67,55],[201,526]),
  (scl [-62,-81,-21,-16],[201,527]),
  (scl [-57,-64,-21],[202,201,528]),
  (scl [-142,-39,-16],[202,201,529]),
  (scl [-39,-16,154],[202,201,530]),
  (scl [-102,-93,-153,-21,-16],[202,531]),
  (scl [-83,-153,-16],[202,533]),
  (scl [-85,-153,-21,-16],[202,536]),
  (scl [-89,-153,-16],[202,537]),
  (scl [-84,-153,-21,-16],[202,538]),
  (scl [-2,-34,-24],[202,539]),
  (scl [-142,-43,-21,-16],[202,540]),
  (scl [-43,-2,-29,-21,-16],[202,201,541]),
  (scl [-43,-2,-30,-21],[202,201,542]),
  (scl [-59,-34],[202,543]),
  (scl [-80,-34,-21,-16],[202,201,544]),
  (scl [-61],[199,201,545])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-78],[1008,202,201,546]),
  (scl [-94,-153,-34,-22,-16],[201,547]),
  (scl [-99,-153,-34,-22,-16],[201,548]),
  (scl [-95,-153,-34,-22,-21,-16],[201,549]),
  (scl [-100,-153,-22],[202,550]),
  (scl [-96,-153,-34,-22,-21,-16],[201,551]),
  (scl [-153,-34,-29,-16,151],[202,201,552]),
  (scl [-153,-34,-29,-16,149],[202,201,553]),
  (scl [-97,-153,-22,-21],[202,554]),
  (scl [-91,-153,-28,-16],[202,555]),
  (scl [-86,-153,-28,-21,-16],[202,556]),
  (scl [-127,-104,-93,-139,-21,-16],[202,558]),
  (scl [-104,-86,-16],[202,559]),
  (scl [-83,-139,-16],[202,562]),
  (scl [-89,-139,-16],[202,565]),
  (scl [-84,-139,-21,-16],[202,566]),
  (scl [-127,-91,-139,-16],[202,567]),
  (scl [-103,-93,-139,-21,-16],[202,568]),
  (scl [-127,-103,-86,-16],[202,569]),
  (scl [-127,-139,-22,151],[201,570]),
  (scl [-127,-139,62,-16],[201,571]),
  (scl [60,-139,-16],[202,201,572]),
  (scl [-127,-139,-22,-16,149],[202,201,573]),
  (scl [-71,-16],[199,579]),
  (scl [-72,-127,-115,60],[202,580]),
  (scl [-49,-30,-16],[202,582]),
  (scl [-142,-45,-16],[202,585]),
  (scl [-2,-39,-30],[202,586])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-142,65,-16],[202,587]),
  (scl [-53,-44],[201,591]),
  (scl [-44,-16,37],[201,592]),
  (scl [-51,-21,37],[201,593]),
  (scl [-57,-2,-35,-30,-16],[201,604]),
  (scl [-57,-2,-21,-16],[201,605]),
  (scl [-56,-41,-2,-21],[201,607]),
  (scl [-127,-115,47,-21],[201,608]),
  (scl [-51,-26],[201,610]),
  (scl [-40,-31],[202,611]),
  (scl [-142,-43,-21],[202,612]),
  (scl [-142,-42,-21],[202,613]),
  (scl [-119,-42,-24],[202,615]),
  (scl [-76,-140,-38,-29,-21,150],[202,201,619]),
  (scl [-76,-140,-38,-29,-21,148],[202,201,620]),
  (scl [-43,-2,-24,-21],[202,201,621]),
  (scl [-76,-2,-21],[202,622]),
  (scl [-125,-21],[201,623]),
  (scl [-88,83],[202,624]),
  (scl [-53,-122,-40,-37,-22,-21],[201,625]),
  (scl [-121,-53,-40,-37,-22,-21],[201,626]),
  (scl [-53,-104,-40,-21],[201,627]),
  (scl [-53,-94,-40,-37],[202,201,628]),
  (scl [-53,-99,-40,-37],[202,201,629]),
  (scl [-53,-102,-98,-40,-37],[202,201,630]),
  (scl [-102,-97,-37],[202,201,631]),
  (scl [-53,-100,-40],[202,201,632]),
  (scl [-53,-40,-37,-21,-123],[201,633])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-124,-40,-37,-21],[201,634]),
  (scl [-53,-122,-40,-37,-21],[201,635]),
  (scl [-121,-53,-40,-37,-21],[201,636]),
  (scl [-62,-66,-47],[201,638]),
  (scl [-126,-142,-33,-21],[201,644]),
  (scl [-44,-37,16],[201,648]),
  (scl [-74,-51],[202,650]),
  (scl [-75,-51,-54,-40],[201,652]),
  (scl [-75,-54,-47,41],[201,654]),
  (scl [-75,-127,59,-47,-16],[201,655]),
  (scl [-54,-126,75],[201,656]),
  (scl [-75,-62,-47,-16],[201,659]),
  (scl [-77,-62,-38,-16],[202,201,660]),
  (scl [-142,-35,-16],[202,201,661]),
  (scl [-142,-42,-16],[202,662]),
  (scl [-142,-48],[202,663]),
  (scl [-120,-142,-47],[202,201,664]),
  (scl [-116,-142,-47,-28],[202,201,665]),
  (scl [-142,-34],[202,201,666]),
  (scl [-81,-118,-142,-47,-28],[202,201,667]),
  (scl [115],[202,201,668]),
  (scl [-81,66,-33],[202,201,669]),
  (scl [-81,-142,-47,-33,-28,176],[202,670]),
  (scl [-51,-118,-28],[201,671]),
  (scl [-51,-120,-142],[201,672]),
  (scl [-57,-66,-34,-16],[202,201,673]),
  (scl [-60,-51,-81,-38,-16],[202,201,674]),
  (scl [-62,-51,-97,-28,-16],[202,201,675])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-62,-99,-34,-28,-16],[202,201,676]),
  (scl [-62,-100,-34,-28,-16],[201,677]),
  (scl [-62,-51,-96,-34,-28,-16],[201,678]),
  (scl [-62,-51,-95,-34,-28,-16],[201,679]),
  (scl [-94,-34,-28,-16],[202,201,680]),
  (scl [-51,-99,-55,-34,-28,-16],[202,201,681]),
  (scl [-51,-100,-55,-34,-28,-16],[202,201,682]),
  (scl [-96,-55,-34,-28,-16],[202,201,683]),
  (scl [-95,-55,-34,-28,-16],[202,201,684]),
  (scl [-97,-55,-28,-16],[201,685]),
  (scl [-77,-34],[201,686]),
  (scl [-59,70],[202,201,688]),
  (scl [-57,-66],[201,689]),
  (scl [-59,-33],[1009,202,690]),
  (scl [-70,59],[202,201,691]),
  (scl [-60,-116,-127,-50,-49,-33,-22],[201,692]),
  (scl [-60,-127,-117,-50,-49,-33,-22],[201,693]),
  (scl [-118,-50,-22],[201,694]),
  (scl [-62,-116,-127,-50,-33,-22],[201,695]),
  (scl [-62,-127,-117,-50,-33,-22],[201,696]),
  (scl [-62,-90],[201,708]),
  (scl [-127,-85,-94,-50,-33],[201,709]),
  (scl [-60,-127,-93,-94,-49,-33],[201,710]),
  (scl [-60,-90,-49],[201,711]),
  (scl [-127,-86,-94,-50,-33],[201,712]),
  (scl [-60,-127,-82,-49],[201,713]),
  (scl [-60,-89],[201,714]),
  (scl [-60,-83],[201,715])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-60,-127,-91],[201,716]),
  (scl [-127,-26,-16],[201,722]),
  (scl [-55,-47,-2,-33,-29],[201,724]),
  (scl [-63,-51,-47,-2,-33,-29],[201,725]),
  (scl [-57,-47,-2,-33,-29],[201,726]),
  (scl [-51,-55,-45,-2,-29],[201,727]),
  (scl [-57,-51,-45,-2,-29],[201,728]),
  (scl [-51,-66,-41,-2,-29],[201,730]),
  (scl [-51,-68,-45,-2,-29],[201,731]),
  (scl [-96,-55,-34,-29,-16],[202,201,732]),
  (scl [-95,-55,-34,-29,-16],[202,201,733]),
  (scl [-51,-100,-55,-34,-29,-16],[202,201,734]),
  (scl [-51,-94,-55,-34,-29,-16],[202,201,735]),
  (scl [-51,-103,-34,-29,-16],[202,736]),
  (scl [-62,-51,-96,-34,-29,-16],[201,737]),
  (scl [-62,-51,-95,-34,-29,-16],[201,738]),
  (scl [-62,-100,-34,-29,-16],[201,739]),
  (scl [-62,-94,-34,-29,-16],[202,201,740]),
  (scl [-137,-34,-29,-16,139],[202,201,741]),
  (scl [-51,-102,-34,-29,-16],[202,742]),
  (scl [-99,-34,-29,-16],[202,201,743]),
  (scl [-77,-2,-29],[202,201,744]),
  (scl [-51,-53,-96,-40,-37,-22],[202,201,745]),
  (scl [-51,-53,-95,-40,-37,-22],[202,201,746]),
  (scl [-51,-53,-103,-40,-37,-22],[201,747]),
  (scl [-75,-51,-59,-40],[202,201,748]),
  (scl [-57,-51,-65,-37],[201,749]),
  (scl [-57,-51,-69,-37],[202,201,750])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-71,-57,-51,-37],[202,201,751]),
  (scl [-77,-37],[202,201,752]),
  (scl [-62,-51,-86,-22],[202,201,753]),
  (scl [-62,-82,-34,-22,-16],[202,201,754]),
  (scl [-62,-91,-34,-22,-16],[201,755]),
  (scl [-86,-55,-22],[201,756]),
  (scl [-51,-82,-55,-34,-22,-16],[202,201,757]),
  (scl [-51,-83,-55,-34,-22,-16],[202,201,758]),
  (scl [-51,-91,-55,-34,-22,-16],[202,201,759]),
  (scl [-51,-89,-55,-34,-22,-16],[202,201,760]),
  (scl [-51,-90,-55,-34,-22,-16],[202,201,761]),
  (scl [-51,-55,-2,-16],[201,762]),
  (scl [-51,-47,-45,-30],[201,763]),
  (scl [-51,-27],[201,764]),
  (scl [-49,-25],[201,765]),
  (scl [-75,-51,-2],[202,766]),
  (scl [-53,-2,-31],[202,768]),
  (scl [-75,-62,-51],[202,201,769]),
  (scl [-6],[202,770]),
  (scl [-142,-36],[202,771]),
  (scl [-60,-2,-33],[202,772]),
  (scl [-69,-45],[202,774]),
  (scl [-102,-84,-16],[202,776]),
  (scl [-103,-84,-16],[202,777]),
  (scl [-50,-27,-16],[202,778]),
  (scl [-127,-66,-104,-16],[202,780]),
  (scl [-79,-55,-16],[202,781]),
  (scl [-68,-2,-16],[202,783])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-80,-57,-16],[202,784]),
  (scl [-51,-35,-16],[202,786]),
  (scl [-51,-67,-2,-16],[202,787]),
  (scl [-51,-66,-2,-16],[202,788]),
  (scl [-72,-76,-51,-45],[202,789]),
  (scl [-57,-2,-35,-31,-16],[202,201,790]),
  (scl [-117,107],[202,791]),
  (scl [-107,-96],[201,792]),
  (scl [-103,-96],[202,793]),
  (scl [-80,-95],[202,794]),
  (scl [-80,-96,-22],[202,797]),
  (scl [-101,-22],[202,798]),
  (scl [-40,-27],[202,201,799]),
  (scl [-40,-26],[202,201,800]),
  (scl [-57,-69,-50,-37],[202,201,802]),
  (scl [-72,-2],[202,804]),
  (scl [-51,-35],[202,807]),
  (scl [-57,-65,-50,-37],[201,809]),
  (scl [-71,-57,-50,-37],[202,201,810]),
  (scl [-60,-74,-50,-40],[201,811]),
  (scl [-75,-66,-40,-37],[201,812]),
  (scl [-75,-99,-50,-37,-22],[201,813]),
  (scl [-75,-94,-50,-37,-22],[201,814]),
  (scl [-74,-59,-50,-40],[202,201,816]),
  (scl [-75,-116,-42,-2,-37,-24],[202,201,817]),
  (scl [-75,-118,-42,-2,-37,-24],[202,818]),
  (scl [-75,-120,-42,-2,-37,-24],[202,819]),
  (scl [-75,-107,-42,-2,-37,-24],[201,820])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-74,-62,-50],[202,201,821]),
  (scl [-75,-50,-2],[202,822]),
  (scl [-74,-50,-2],[202,823]),
  (scl [-60,-34],[1008,201,830]),
  (scl [-56,-47,-2,-16],[201,835]),
  (scl [-56,-48,-2,-16],[201,836]),
  (scl [-50,81,237],[888,284,16]),
  (scl [81,233,237],[1211,12,266,272,16]),
  (scl [-127,-16,-2,229],[323,887,928,1122,848,317,325,933,412,218,324,8]),
  (scl [-50,49,232],[844,851,236,11]),
  (scl [-47,45,41,40,231],[899,222,335,10]),
  (scl [-25,49,37,41,33,40,-2,232,231,230],[844,843,853,227,397,861,1215,11,942,616,9]),
  (scl [-26,41,40,231],[899,293,443,974,861,10]),
  (scl [-27,37,33,230],[843,224,225,291,292,302,9]),
  (scl [28,24,29,30,31,27,26,25,22,229],[847,8]),
  (scl [-142,33,-16,230],[843,367,945,995,1078,1083,1168,9]),
  (scl [-38,30,31,28,27,26,25,-16,-2,229],[323,439,457,1219]),
  (scl [-39,30,31,28,27,26,25,-16,-2,229],[847,323,446,639,8]),
  (scl [34,39,38,49,37,41,33,40,232,231,230],[844,843,861,1215,11,942,616,9]),
  (scl [30,31,-16,-2,232,229,231,230],[1213,845,1220,315,367,1218,207,917,1217,982,1216,323,1221,1222,1223,1002,507,1219]),
  (scl [-30,49,37,41,33,40,-2,232,231,230],[228,854,1036,1223]),
  (scl [-2,142,-21,237],[468,395,315,16,828]),
  (scl [-48,-16,-21,237],[468,245,863,868,976,16,862]),
  (scl [33,-16,-21,-233,237,-243],[844,1167,895,893,894,199,891,1227,207,367,982,887,1039,917,905,11,107,4,1226,1035,1079,1220,1003,195,10]),
  (scl [-16,-21,-233,237,-243],[468,1032,1228,845,391,575,16,288]),
  (scl [-48,76,236],[1009,954,427,614,837,15]),
  (scl [-49,-21,-2,236],[1009,954,1053,358,514,467,15]),
  (scl [-74,231,41,-16,-21],[899,207,588,589,658,10])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-77,28,27,231,229,41,-16,-21,-2],[207,1217,899,323,870,884,1142,773,927,458,389,10,973,1005,1219]),
  (scl [-31,230,34,36,35,37,33],[843,230,299,9]),
  (scl [-38,31,28,-2,229,-51,-16],[1162,1045,853,228,1221]),
  (scl [45,-47,-51,41,33,-16,-228,-237],[891,1167,895,893,894,199,843,827,1193,1162,1045,367,207,976,1215,162,177,74,1220,4,315,1234,1235,9,397,1036,1222]),
  (scl [-2,30,65,69,142,31,70,-34,-47,-51,-16,-228,-237],[891,227,1162,1045,597,1032,323,1192,1176,1179,1180,729,767,315,14,1219,171]),
  (scl [-67,236,77,74,33],[1009,954,277,992,15,637]),
  (scl [-68,236,77,74,-16],[1009,954,255,824,15]),
  (scl [-72,236,-45,-51,-16],[1009,954,773,1071,287,1181,15]),
  (scl [127,232,-16,233,-228,-237],[844,1167,895,893,894,199,891,1008,878,597,1032,845,917,982,1214,12,235,1071,11,1236,861,877,307,399,1035,773,1170,775,1161,460,948,1006,1208,1237,4,83,86,87,1238,1239,1240,14,419,422,470,1068,1090,13]),
  (scl [-223,76,95,74,101,-50,24,26,-127,-228,-237],[891,1009,954,887,412,933,325,317,848,969,953,928,64,87,91,1219,15,920,698,699,433,700,815,18]),
  (scl [-66,-50,-127,-16,-228,-237],[1167,895,893,894,199,891,1009,954,887,848,969,609,577,218,1122,953,471,779,285,1242,4,1213,1206,172,15]),
  (scl [-2,-50,-127,-16,-228,-237],[891,1243,887,367,1106,1107,590,305,969,365,597,1032,1192,1176,1213,402,171,952,14]),
  (scl [-127,-16,233,21,-237],[1167,895,893,894,199,891,597,1032,7,887,928,969,590,1122,653,848,317,325,933,412,367,218,365,609,305,12,1106,577,1107,1243,1244,4,64,86,91,92,1219,920,698,699,433,700,701,18,950,1062,951,697,19,992,991,702,1242,869,657,14]),
  (scl [-45,28,-2,26,27,229,-16],[323,861,399,227,854,1002,507,1219]),
  (scl [-43,233],[414,464,12]),
  (scl [21,-237,-243],[855,841,891,1167,895,893,894,199,7,146,191,6,207,1245,845,917,1241,367,899,165,180,185,77,1220,1218,1217,4,315,1246,1247,10,234,465,12]),
  (scl [-33,229,-223,-16,-21,-237],[1085,891,1009,954,845,211,212,213,318,319,320,374,956,1106,723,953,969,575,1044,848,248,1074,980,1219,508,368,369,370,19,113,15,991,990,1028,1031,978,955,872,1]),
  (scl [24,28,-153,31,-140,-34,26,27,239,229,-16,-21],[854,227,507,1219,972,967,1010,1011,1012,1013,1014,1017,18]),
  (scl [-29,-153,-140,-34,-76,-16,-21],[963,1015,1016,1050,1051,978,2]),
  (scl [229,-223,-16,-21,-237],[891,844,597,1032,207,231,1249,367,982,887,1040,905,917,12,110,111,112,108,109,101,103,106,1218,1217,1232,11,245,837,1230,863,254,927,400,478,479,596,1238,1239,976,14,869,1113,865,532,998,534,535,999,1000,1001,1251,389,1250,362,493,557,576,1018,1019,19,17,997]),
  (scl [-104,85,99,100,94,-139,92,101,-127,239,238,-16,-21],[574,1025,561,1024,1023,564,563,1022,950,1021,1020,17,486,560,18]),
  (scl [-223,-16,-21,-237],[891,1085,1009,954,231,1252,95,96,97,98,99,12,1040,1071,848,1150,367,845,956,1106,969,1044,577,1074,980,15,508,991,990,494,1022,563,564,1023,1024,1029,1030,561,1025,707,717,719,394,574,1253,19,951,1026,1027,1185,17,18,486]),
  (scl [-33,-229,-16,-21,-237],[199,894,893,895,1167,1008,878,891,1254,4,1042,946,944,1032,845,363,364,956,1106,916,1169,969,575,1043,1231,1160,13,194]),
  (scl [-229,-16,-21,-237],[199,894,893,895,1167,891,844,1008,878,1254,4,1042,946,944,231,1255,367,982,887,1040,905,12,192,193,11,245,1080,1210,863,864,940,460,1006,1208,601,13]),
  (scl [-53,-16,-21,-237],[199,894,893,895,1167,843,844,891,231,1254,4,1256,1213,845,367,1040,12,982,905,442,460,984,987,988,863,979,977,245,9,11,196]),
  (scl [-56,25,-16,-21,-237],[199,894,893,895,1167,844,891,231,1254,4,1256,1213,845,367,1040,12,917,899,982,905,323,207,452,989,599,834,1210,1037,977,861,863,11,315,196,197,1218,1234,1217,10,1004,1005,1052,1219]),
  (scl [-142,-233,33,47,-16,-237],[844,891,982,1080,1220,11,196]),
  (scl [236,26,-16,-21,-237],[199,894,893,895,1167,844,891,1009,954,1254,4,1256,1213,905,845,231,367,1040,12,1259,315,917,899,982,1053,207,1230,11,196,197,1218,1232,1233,1246,15,256,310,10])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-232,25,-16,-21,-237],[199,894,893,895,1167,891,1254,4,1258,838,1256,1213,905,845,231,367,1040,12,1259,315,917,899,323,207,196,197,1218,1246,976,863,10,973,1004,1005,1052,1219]),
  (scl [60,55,-16,-21,-237],[199,894,893,895,1167,891,844,1008,878,1254,4,1256,1213,905,845,231,367,1040,12,1259,940,1257,982,1042,946,944,458,1258,838,1260,198,1261,11,245,863,864,1006,13]),
  (scl [-60,-16,-21,-237],[199,894,893,895,1167,844,891,843,231,1254,4,1256,1213,845,367,1040,12,917,899,982,905,207,298,403,861,863,245,11,196,197,1261,10,853,584,300,9]),
  (scl [-16,-237,-21],[1263,1030,1262,990]),
  (scl [-233,47,49,76,-226,-237],[891,844,155,152,1230,11]),
  (scl [-49,25,-2,-21,-237],[841,855,891,323,1264,6,330,331,339,900,453,970,981,617,618,1231,315,147,151,847,10,304,347,1046,8]),
  (scl [49,-2,-21,-237],[841,855,844,891,1009,954,1053,1264,6,231,969,905,1265,12,235,1040,1071,1164,11,1150,154,15]),
  (scl [-2,-237,-21],[1267,1163,1266]),
  (scl [-237,-243],[199,894,893,895,1167,891,841,855,1248,1264,6,59,4,1268]),
  (scl [-2,-21,-243],[844,855,841,891,1269,395,1226,1212,314,981,1080,1229,905,11,6,153]),
  (scl [-22,-51,240,-21],[366,368,369,370,19]),
  (scl [44,-226,-21,-243],[199,894,893,895,1167,891,1009,954,1008,878,1269,1270,4,54,1212,231,12,1040,325,962,1162,1045,848,847,39,317,933,60,1271,8,384,1107,924,445,347,929,861,1150,480,940,1071,932,286,1247,901,956,10,150,43,45,15,1238,882,885,309,404,1166,824,645,647,13,869,871,994,1148,14]),
  (scl [-226,-21,-243],[199,894,893,895,1167,891,1270,4,231,60,39,54,12,962,1040,1045,1162,848,317,325,933,847,1271,8,1272,896]),
  (scl [-21,-243],[855,841,1269,231,1273,6,1032,1229,1212,12,288,1040,845,367]),
  (scl [-53,230,34,37,33,36,35],[843,442,987,9]),
  (scl [-59,230,34,33,36,35,-16],[843,367,983,598,996,9]),
  (scl [-75,-223,41,33,-81,-51,-16,-228],[891,844,1008,878,843,899,982,367,923,827,1193,414,932,235,207,882,885,309,311,1166,976,10,69,68,71,11,1220,1073,940,1275,1276,13,298,1091,9]),
  (scl [-77,-223,57,68,41,33,-51,-16,-228],[891,843,1008,878,899,367,827,1193,414,932,597,1032,207,859,866,884,935,448,1103,773,782,992,10,1104,68,71,72,1220,1275,9,940,451,1077,869,13,860,450,14]),
  (scl [-84,240,104,105,-16],[1171,1172,19]),
  (scl [-82,-22,66,65,69,70,-34,235,68,-51,-16],[597,1032,1152,1155,869,992,14]),
  (scl [-83,-22,66,65,69,70,-34,235,68,-51,-16],[597,1032,415,1156,14,992]),
  (scl [-86,-22,66,65,69,70,235,68,-51,-16],[597,1032,1154,1151,992,869,14]),
  (scl [-89,-22,66,65,69,70,-34,235,68,-51,-16],[597,1032,416,1158,14,992]),
  (scl [-90,-22,66,65,69,70,-34,235,68,-51,-16],[597,1032,1113,1159,869,992,14]),
  (scl [91,84,90,89,86,83,82,93,87,92,238,-51],[1055,394,17]),
  (scl [-91,-22,66,65,69,70,-34,235,68,-51,-16],[597,1032,1153,1157,869,992,14]),
  (scl [-22,240,66,-45,-47,238,235,68,-51,-16],[775,1170,307,861,505,366,370,417,785,1280,1281,1282,1283,1284,1286,1285,1279]),
  (scl [-62,97,-28,239,-34,95,-16,-51],[312,1097,966,1093,1094,1095,18])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [97,-28,66,68,239,235,-45,95,-16,-51],[312,861,1097,966,775,1170,307,597,1032,1288,869,14,992,1100,1098,1099,18]),
  (scl [-28,66,68,239,235,-45,95,-16,-51],[775,1170,307,597,1032,1289,1092,1102,869,992,14]),
  (scl [24,28,229,-45,22,-16,-51],[847,861,854,227,399,1162,1045,507,8]),
  (scl [-55,101,97,-29,239,-34,95,-16,-51],[1141,960,1130,1132,1133,18]),
  (scl [-81,236,-45,74],[1009,954,773,286,311,15]),
  (scl [-237,-228,127,-223,-16],[891,77,80,1241]),
  (scl [95,101,97,-29,239,235,66,68,65,69,70,-34,-16,-51],[1141,960,597,1032,1292,992,14,869,1135,1137,1138,18]),
  (scl [-24,-47,240,239,235,66,68,65,69,70,-34,-16,-51],[1208,1030,597,1032,389,965,1139,1134,1140,19,950,964,961,1295,1131,1136,992,869,14]),
  (scl [-45,-223,-16,-51],[891,844,597,1032,1071,272,266,235,861,307,330,934,1170,775,922,7,1294,16,918,242,1293,76,63,85,88,89,90,11,1287,1296,1291,1290,1101,1096,992,869,14]),
  (scl [-51,-228,-223,-16,-81,45],[1009,954,891,923,918,1032,207,286,932,414,1071,288,845,917,899,1277,1278,10,15,73]),
  (scl [-236,51,-228,-223,-16,-81],[891,76,63,89,79,12,1173,1214,947,970,982,581,1034,583,609,389,374,1086,921,577,388,779,1219,815,1198,1199,920,433,700,18]),
  (scl [-22,239,-41,51,-228,-223,-16,-81],[891,917,901,1039,367,1086,1174,779,969,926,925,921,577,698,699,433,919,378,18,920,959,12,19,82]),
  (scl [-94,87,63,-50,238,234,54,-33,92,53,55,84,56,-127,57],[1008,878,1106,969,879,707,1114,1117,13,1116,1118,1119,1120,1121,1115,1055,17]),
  (scl [-96,63,-105,-50,234,54,-33,53,55,56,-127,57],[1008,878,1106,969,879,718,706,13]),
  (scl [-99,63,-105,-50,234,54,-33,53,55,56,-127,57],[1008,878,1106,969,879,719,704,13]),
  (scl [-100,63,-105,-50,234,54,-33,53,55,56,-127,57],[1008,878,1106,969,879,717,705,13]),
  (scl [239,-41,51,-228,-223,-16,-81],[891,1008,878,917,901,1039,367,1086,1174,779,1106,969,515,412,921,980,1122,928,879,1038,896,388,926,925,383,381,876,577,413,333,897,923,1300,1219,61,62,65,67,12,19,857,959,971,1301,1302,1303,1304,18,703,702,13]),
  (scl [-60,119,-50,-22,-33,242,-127],[1110,957,969,1108,1109,20]),
  (scl [-41,51,-228,-223,-16,-81],[891,1008,878,923,897,333,901,917,921,413,876,383,925,926,388,1305,896,1038,1039,879,928,969,1122,847,93,94,66,84,81,412,367,515,8,12,1106,1086,857,957,1110,1174,19,943,1306,13,1111,1112,20]),
  (scl [-45,236,-16,-81],[243,1293]),
  (scl [231,45,49,41,48,51,-228,-223,40],[844,891,899,1215,11,75,1247,12,10,465]),
  (scl [45,49,40,41,48,51,-228,-223],[891,1309,69,70,1214,12]),
  (scl [51,-228,-223,-16,-81],[207,286,1299,1230,1307,609,1308,1310]),
  (scl [-51,-228,-223,-16,-81],[1298,1297]),
  (scl [-228,-223,-81,-16],[1311,1312]),
  (scl [-51,-21,-16],[1264,468,1032,272,1040,16,367,288,845]),
  (scl [-81,236,234,231,230,-21,-16],[1009,954,843,1008,878,1314,575,845,1220,940,917,1232,899,367,247,207,286,923,993,1308,976,863,10,849,300,310,15,1075,866,884,935,448,782,9,1104,979,984,985,13]),
  (scl [-21,-223,-16],[844,891,843,207,231,468,1264,1227,1314,575,12,845,917,905,367,982,899,11,100,102,104,105,1315,16,868,1007,594,595,829,10,996,979,849,9])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-42,237,81,-16],[252,868,16]),
  (scl [-223,33,81,-228,-16],[891,844,1009,954,367,887,917,982,597,1032,207,1294,1212,70,75,78,79,1317,245,11,241,341,1215,16,307,773,1170,775,874,281,418,1239,15,14,1076,869]),
  (scl [-231,236,27,28,229,34,-80,48,-233,-2,-228,-16],[891,844,1009,954,843,1213,845,982,367,986,838,829,418,323,183,174,11,336,341,466,1234,15,884,448,1142,458,9,389,1219,228]),
  (scl [236,27,28,229,70,45,-80,42,-233,-2,-228,-16],[844,891,1009,954,1008,878,411,940,847,1213,917,899,845,982,1104,938,976,986,838,1177,418,867,245,946,944,323,207,1319,1215,10,11,310,588,188,15,884,1142,458,13,389,444,1165,8]),
  (scl [-236,49,41,45,48,-233,-228,40],[891,844,189,186,11,1215]),
  (scl [-27,37,41,33,45,42,-233,-228,40],[891,899,975,1218,10,174]),
  (scl [229,70,45,-80,42,-233,-2,-228,-16],[891,245,207,1213,845,917,367,982,899,1321,1322,1320,315,833,1003,1220,10,174]),
  (scl [-28,-2,230,-16],[848,315,374,1220]),
  (scl [33,231,232,45,48,-16],[844,207,367,982,887,11,917,1215]),
  (scl [-229,45,-80,48,-233,-228,-16],[891,1167,895,893,894,199,1008,878,1177,986,867,1032,61,163,166,159,157,4,944,946,1324,411,940,1325,363,1106,916,1169,13]),
  (scl [-68,236,-127,-16],[953,657,1239]),
  (scl [-80,68,235,240,239,-22,-33,-16],[1085,845,969,433,699,698,590,305,1106,1107,374,848,956,577,456,597,1032,874,281,1186,795,796,1187,14,869,1033,721,18,950,703,19]),
  (scl [-33,229,-233,-228,-16],[1167,895,893,894,199,891,1009,954,845,211,212,213,318,319,320,374,723,953,969,1213,848,4,1219,1313,81,82,78,79,80,1327,1328,16,425,720,840,15]),
  (scl [-223,33,-228,-16],[1313,1318]),
  (scl [237,77,74,45,80,236,81,33,-233,-228,-16],[844,1009,954,891,367,887,917,1039,982,207,1317,16,245,241,425,11,15,183,310,10]),
  (scl [-237,-30,-2,41,49,37,33,-233,-228,40],[891,190,182,187,1225]),
  (scl [-30,45,80,58,236,81,33,-233,-228,-16],[199,894,893,895,1167,844,891,843,1009,954,1008,878,976,1330,4,946,944,367,887,917,1039,982,207,228,444,1036,600,1107,938,1332,1317,16,245,241,425,1175,11,183,188,179,10,300,310,9,840,15,1041,834,884,13]),
  (scl [237,-31,59,48,39,56,60,55,54,45,80,58,81,33,-233,-228,-16],[199,894,893,895,1167,844,891,1008,878,843,1330,4,1165,299,976,946,944,367,887,917,1039,982,207,1317,16,241,11,183,188,179,10,13,300,1182,9]),
  (scl [-77,30,26,27,80,28,229,81,33,-233,-228,-16],[199,894,893,895,1167,891,1330,4,1246,976,411,940,323,367,887,917,982,207,859,866,884,935,448,1142,782,837,458,389,1104,1219,299,1334,190,182,187,1223]),
  (scl [-237,30,45,229,33,-233,-228,-16],[199,894,893,895,1167,891,976,1330,4,367,190,182,187,1325,1224,942,616,1234]),
  (scl [26,27,80,28,229,236,81,33,-233,-228,-16],[199,894,893,895,1167,1330,4,411,940,1246,1333,1335,1336,16,1331,840]),
  (scl [-26,33,-233,-228,-16],[199,894,893,895,1167,891,844,1330,4,367,887,917,982,207,443,838,1217,245,1209,183,11]),
  (scl [27,80,28,229,81,33,-233,-228,-16],[199,894,893,895,1167,891,1338,1330,4,367,887,917,982,207,1337,1246,189,181,186,976,1321,1225,1224,942,616,1234]),
  (scl [-27,41,37,33,-233,-228,40],[398,839,1322]),
  (scl [28,229,81,33,-233,-228,-16],[199,894,893,895,1167,1009,954,207,367,887,917,1340,1338,1330,4,1039,982,1339,1246,868,418,976,1323,245,782,1321,1319,10,310,588,15]),
  (scl [-28,33,-233,-228,-16],[199,894,893,895,1167,891,1330,4,315,1324,1080,1035,174,179,1325]),
  (scl [81,33,-233,-228,-16],[199,894,893,895,1167,891,844,1342,1330,4,1176,1192,982,597,1032,1341,163,159,167,169,1317,245,1325,11,307,1170,775,241,805,14,16,281]),
  (scl [-229,33,-233,-228,-16],[891,1343,286,163,159,168,1308,1230,1325])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-77,234,229,57,28,27,26,-2,-16],[1008,878,411,940,946,944,323,859,866,884,935,1142,782,458,389,1104,13,444,1165,1219]),
  (scl [-75,231,45,41,44,-16],[207,256,310,10]),
  (scl [-74,231,45,41,44,-16],[207,588,658,10]),
  (scl [-75,45,49,41,142,-2,48,-16],[844,891,899,1164,1206,466,1346,12,11,183,197,7,1226]),
  (scl [-74,45,49,41,142,-2,48,-16],[844,891,899,341,1071,1207,1347,11,12,183,197,7,1226]),
  (scl [-21,142,-2,-16],[1264,1226]),
  (scl [-233,-231,25,39,26,27,48,229,-2,28,-16],[891,844,843,1246,976,1213,845,982,367,411,1350,7,183,174,11,336,806,9,1234,228,1221]),
  (scl [-35,233,-16],[1178,831,12]),
  (scl [-36,233],[827,832,12]),
  (scl [-231,-77,26,27,48,229,237,-2,28,-16],[891,843,1142,389,884,458,448,1246,976,1213,845,367,411,1350,7,323,1351,1212,923,1345,175,1352,1353,1234,9,1219,228]),
  (scl [-38,31,25,26,27,229,-2,28,-16],[228,1221]),
  (scl [35,36,230,25,26,27,229,-2,28,-16],[843,1246,976,1213,845,367,1234,1355,9,1036,1222]),
  (scl [-233,48,231,26,27,229,-2,28,-16],[891,1009,954,1246,1213,845,1325,917,899,1347,1346,982,411,1350,7,207,1343,188,1321,286,923,15,1345]),
  (scl [233,231,45,41,-16],[899,207,1247,10,234,465,12]),
  (scl [231,26,27,229,-2,28,-16],[891,1246,1213,845,982,367,917,411,1350,7,207,1358,1343,1357,286,942,616,1230,189,181,1216,1356]),
  (scl [-48,-231,33,-228,-16],[891,851,235,12,1343,186,286,1230]),
  (scl [-233,26,27,229,-2,28,-16],[891,1009,954,1246,411,1213,917,845,982,1350,7,1359,1360,1349,1348,187,1343,186,1354,286,15]),
  (scl [-237,233,-231,127,-228,-16],[891,1241,185]),
  (scl [26,27,229,-2,28,-16],[1009,954,891,843,1213,845,982,367,917,411,1350,7,1246,976,1359,1360,1348,1349,1361,1352,1353,1362,1212,1354,286,15,176,1356,853,397,9]),
  (scl [-26,127,-228,-2,-16],[891,1009,954,845,982,917,207,915,838,1217,1338,12,883,309,935,1362,1211,1214,286,184,15]),
  (scl [229,-2,28,-16],[411,1350,7,207,1213,845,917,367,1364,1363,1162,1173,1340,12]),
  (scl [-232,41,233,-229,-228,-16],[891,165,164,158,1212,1358,1308]),
  (scl [-45,66,67,74,-81,-229,-228,68,72,-16],[891,597,1032,307,1170,775,1293,14,170]),
  (scl [33,233,-229,-228,58,-2,-16],[844,891,1009,954,1008,878,1353,1352,1176,946,1192,944,367,982,887,917,1366,1214,1241,12,1212,235,1071,1164,1160,1179,1180,286,923,11,1209,1367,976,1358,156,160,161,1276,1275,15,859,884,13]),
  (scl [233,-229,21,58,-2,-16],[7,1368,845,402,653,1245,12,1212,420]),
  (scl [-81,60,54,59,-41,53,-127,234,58,63,62,-16],[1008,878,923,936,876,13]),
  (scl [-2,28,-16],[891,597,1032,944,1192,946,1176,411,940,1350,7,1365,1369,166,167,169,1344,845,363,956,1106,916,1169,856,934,590,456,606,1326,305,1370,16,873,875,14]),
  (scl [-229,81,-228,-223],[891,61,64,1212])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-223,-16],[1316,7,1313,1330,845,1372,1329,1212,1245]),
  (scl [-228,233,-16],[199,894,893,895,1167,891,844,1373,4,1371,921,315,1035,1358,1080,981,848,887,1324,937,1362,178,173,1212,1214,11,1084,12,1081,1082,904,454,20]),
  (scl [233,-16],[1374,7,231,1314,12]),
  (scl [-16],[1167,895,893,894,199,844,891,207,1373,4,1371,848,315,921,1324,887,374,1039,981,1080,1035,1079,1375,1342,7,905,1047,11,10,195]),
  (scl [226],[1376,841,855,6]),
  (scl [-35,231,45,42,43,-21],[892,898,462,10]),
  (scl [-142,-80,47,-21,-233],[844,1377,891,1167,895,893,894,199,843,829,1274,1054,945,981,1080,1083,1047,1048,11,861,48,149,148,4,828,848,937,396,1378,9,640,642,643,1069,641,21]),
  (scl [237,81,47,-21,-233],[1167,895,893,894,199,1377,891,844,1376,1009,954,843,1008,878,468,16,418,949,795,796,829,1379,940,1226,4,34,42,40,48,50,51,53,49,1230,11,330,331,340,900,358,449,453,970,617,618,1163,339,514,976,10,956,1238,15,304,313,347,351,1046,882,309,824,9,848,907,352,909,910,908,1219,1107,869,846,19,1058,13,871,913,914,14]),
  (scl [-237,-21,-233],[1377,891,1167,895,893,894,199,1268,52,4]),
  (scl [-57,72,70,66,-37,68,64,67,-49,235,-21],[871,913,914,14]),
  (scl [-49,234,236,235,230,231,229,76,-21],[1376,1009,954,843,1008,878,1274,1054,330,331,340,900,358,449,453,968,970,981,617,618,1163,339,514,976,10,956,940,1238,15,304,313,347,351,1046,912,882,309,824,9,848,1065,907,352,909,910,908,1197,1219,1107,869,1382,13,1056,1057,1064,21]),
  (scl [-81,-21,-233],[1167,895,893,894,199,1377,891,844,286,395,4,34,42,40,48,50,51,49,1230,1383,969,11,905]),
  (scl [-21,-233],[468,1381,1384,1380,16,905,391]),
  (scl [-38,45,-47,231],[852,313,1215]),
  (scl [-80,-47,-233],[891,1377,199,894,893,895,1167,1009,954,843,1385,7,26,4,466,806,341,336,323,128,136,117,123,418,833,15,315,884,448,1103,1142,1150,773,458,1386,9,211,213,318,319,723,1219]),
  (scl [-47,-233],[891,1377,199,894,893,895,1167,1009,954,843,1385,7,26,4,323,128,137,136,138,117,123,241,336,341,806,826,466,1184,1183,1387,16,286,1293,15,976,1386,884,448,1142,1150,9,458,211,213,318,319,723,1219,315,937,1084,1081,1082,904,20]),
  (scl [-76,237],[286,418,425,16]),
  (scl [35,37,-75,-233],[199,894,893,895,1167,844,1376,891,1377,843,1385,7,123,1388,131,136,137,1389,1230,11,453,956,1218,26,4,309,838,825,981,315,847,330,976,1163,970,449,323,117,1234,9,228,439,8]),
  (scl [-35,-233],[844,891,1377,1376,1388,1385,7,131,136,137,1389,1230,11,453,900,331,330,128,334,958,10]),
  (scl [-75,-233],[1376,844,891,1377,199,894,893,895,1167,1391,1385,7,26,4,1388,131,136,137,1389,1230,11,981,315,847,1163,970,453,900,331,330,323,128,138,117,309,838,1390,317,325,412,8,347,10,1201,1202,1203,1204,1049,20,1183]),
  (scl [-228,-233],[954,1009,1376,844,199,894,893,895,1167,891,1377,117,26,136,137,131,128,4,323,1388,1389,1230,11,330,331,900,358,453,970,981,1163,315,847,1392,15,883,658,838,10,304,347,1046,1189,8]),
  (scl [-233],[1385,7,1393]),
  (scl [-43],[1394,1247]),
  (scl [-36],[1394,1353]),
  (scl [-57,-37,235,72,70,-50,66,67,64],[858,1191,1194,1195,14]),
  (scl [-74,48,-40,34],[1167,895,893,894,199,1377,891,1394,1396,843,844,1008,878,958,447,351,337,313,881,883,278,341,471,1071,12,231,1207,1196,1200,1205,7,4,1107,869,27,30,23,25,28,938,1212,9,11,297,801,1397,13,290,911,450,808,14]),
  (scl [-228,-230,-77,48,-40],[1377,891,844,1167,895,893,894,199,1394,358,1190,1189,1046,347,903,304,114,122,23,126,11,1214,4,826,12,323,1142,1184,1219,1183,315,423,1088,1081,1082,20]),
  (scl [76,236,-40,34,75],[1009,954,1396,843,1394,958,447,337,313,1230,1398,15,1150,9,1399,7,231,1040,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-21,-76,-40],[1394,1167,895,893,894,199,1377,891,1389,1190,1189,1046,347,903,304,231,1053,12,4,962,1040,38,58,848,1271,1219]),
  (scl [-76,-40,34],[1377,891,1396,843,1167,895,893,894,199,1190,1189,1046,958,447,347,903,337,313,304,1389,1401,7,125,30,120,9,4,216,848,323,1219]),
  (scl [-228,-236,26,27,31,35,39,24,25,33,38,30,34],[1377,891,1167,895,893,894,199,1396,843,29,119,124,4,9,323,216,848,1219]),
  (scl [-2,-21],[1394,231,12,480,1268,1226]),
  (scl [-236,26,34,27,31,35,39,24,25,33,38,30],[891,1377,199,894,893,895,1167,1394,1403,7,231,12,962,1040,848,1404,4,37,57,1219,1271]),
  (scl [-40,34,75],[304,313,337,903,347,447,958,1046,1189,1190,1402,1400,1405]),
  (scl [-42],[1394,932,465,12]),
  (scl [-38,40,45,231],[1407,1395,852,306,10]),
  (scl [-39,40,45,231],[1407,1395,301,316,10]),
  (scl [-228,-33,24,30,31,25,26,27,-236],[1376,1377,891,1167,895,893,894,199,1394,1008,878,844,1106,1107,938,956,453,363,29,119,144,143,133,139,4,1212,1214,323,944,1169,1086,876,383,12,1105,1128,860,235,13,1219,11,940,937,423,1088,1081,1082,454,20]),
  (scl [-33,24,30,31,25,26,27,-236],[1376,1394,956,901,1070,1410,7,231,1040,12]),
  (scl [-35,40,45,231],[1407,1395,892,462,10]),
  (scl [24,30,31,25,26,27,-236,35,39,38,34],[1411,1405]),
  (scl [44,40,45,231],[1407,1395,901,10]),
  (scl [-26,-236,37,-41,35,39,38,34],[1396,843,1377,891,578,723,7,9,124]),
  (scl [-236,25,31,37,-41,24,30,35,39,38,34],[1396,843,1377,891,1415,1413,319,602,9,7,124]),
  (scl [-27,37,49,-41,35,39,38,34],[1396,843,1394,1377,891,319,602,1162,9,7,12,122,1214]),
  (scl [-228,-230,27,236,25,31,49,-41,24,30,75],[1377,891,1167,895,893,894,199,1394,844,1009,954,125,114,122,23,126,1212,1389,1214,4,876,1230,12,323,838,11,1071,826,15,1184,1142,1183,1219,315,423,1088,1081,1082,20]),
  (scl [-21,37],[1394,231,1040,12]),
  (scl [-50,-33,-228,53,49,-41],[1377,891,1167,895,893,894,199,1394,1008,878,1106,1107,938,1214,25,134,132,4,1212,944,1169,1086,876,383,886,424,1105,940,13]),
  (scl [-232,-51,-33,-228,27,25,31,53,-41,24,30],[1377,891,1167,895,893,894,199,1394,1008,878,1106,1107,938,723,25,116,135,134,132,4,1212,323,944,1169,1086,876,383,1105,1128,860,13,1219,940,937,423,1088,454,455,1089,20]),
  (scl [-142,-81,-2,-47,-33],[411,1087,931,941,435,436,3,930]),
  (scl [-81,-2,-47,-51,-33,-228,27,25,31,53,-41,24,30],[1008,878,1377,891,1169,944,323,1106,1107,938,723,1086,876,383,1105,1128,860,1422,940,315,13,1219,118]),
  (scl [142,235,234,229,-2,-47,-51,-33,27,25,31,53,65,-41,24,30,69,64],[1008,878,805,1169,1192,944,323,1106,1107,938,723,940,315,1219,1125,1128,1123,1124,13,880,296,14]),
  (scl [-2,-47,-51,-33,-228,27,25,31,53,65,-41,24,30,69,64],[1394,1377,891,826,1184,1183,1423,1212,120,145,140,142,1424,411,1089,1082,423,1088,20]),
  (scl [45,231,75],[1376,1396,843,844,1167,895,893,894,199,1377,891,1394,1009,954,1008,878,976,1406,1408,1409,1412,1414,294,305,321,896,899,900,906,1038,1070,603,902,1416,1417,1419,7,1418,9,1106,723,1107,938,1420,12,235,1071,1421,11,1425,4,30,32,22,27,1212,1389,1086,876,383,15,1068,1105,860,884,13,295,939,940,1219,392,393,366,370,19]),
  (scl [-223,74,-45],[1377,891,1394,861,929,1419,7,30,29,1212,1293]),
  (scl [-81,232,-45],[844,1394,199,894,893,895,1167,1377,891,1008,878,861,1083,330,1214,12,1071,1427,4,315,1002,235,11,805,1192,944,323,929,1419,7,1208,1006,948,460,293,854,227,839,775,1170,399,308,307,877,1293,242,463,119,139,141,1219,1126,1127,1129,13,14,290])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-63,232,-45],[844,891,1377,1394,199,894,893,895,1167,330,1214,12,1071,1427,4,839,399,861,293,1083,315,323,1002,227,854,929,1419,7,1428,1212,120,1219,1129,142,235,11,805,1192,775,1170,308,307,860,290,14]),
  (scl [232,-45,75],[844,1167,895,893,894,199,1394,1377,891,1009,954,1008,878,861,929,1419,7,1208,1083,1006,948,460,293,854,227,203,956,839,775,1170,773,399,330,308,307,877,1214,12,235,1071,11,1427,4,323,944,1192,805,1002,315,1428,1212,143,120,140,142,15,1219,637,1127,1129,1429,13,880,470,14]),
  (scl [-45,75],[1377,891,1167,895,893,894,199,1394,861,929,1419,7,1430,25,133,134,4,1212,1293,1071,1207,12]),
  (scl [-50,75],[1377,891,1167,895,893,894,199,1009,954,1431,1426,231,7,24,129,130,127,4,1389,1214,1207,358,15]),
  (scl [33,25,29,37,39,-2,230,229,75],[1394,843,1396,323,1432,12,1193,1162,1045,1431,976,9,1234,228,439,945,1219,315]),
  (scl [31,30,-47,-51,-2,-228,27,-81,25,-33,-41,24],[1423,363]),
  (scl [-228,237,232,75],[1394,1377,891,1167,895,893,894,199,1009,954,844,1389,1212,1432,12,1162,1071,235,1431,1426,115,24,129,121,4,15,884,358,448,1150,1142,458,11,1433,211,213,318,956,1434]),
  (scl [237,232,75],[1394,1167,895,893,894,199,1377,891,1009,954,1432,12,1071,1431,1426,1389,1435,7,1404,1040,4,1150,45,15]),
  (scl [-237,-231],[199,894,893,895,1167,891,1377,130,46,7,4,1404]),
  (scl [-232,-231],[199,894,893,895,1167,891,1377,127,41,7,4,1404]),
  (scl [45,75],[1426,1437,1436,1438]),
  (scl [75],[1431,1439]),
  (scl [-74],[1440,204]),
  (scl [-55],[1440,882]),
  (scl [-67],[1440,277]),
  (scl [-56],[1440,309]),
  (scl [-48],[1440,427]),
  (scl [-68],[1440,824]),
  (scl [-21,-231],[1394,1167,895,893,894,199,1377,891,1440,1008,1442,1444,878,1446,1443,1437,1212,231,1404,1419,12,4,216,848,297,317,325,933,412,649,404,885,1166,33,43,44,47,847,869,1271,8,445,647,384,924,645,646,13,871,994,1148,14]),
  (scl [-2],[1440,1394,1164,1206,12]),
  (scl [223],[1448,199,894,893,895,1167,4]),
  (scl [-45],[1449,1441,1427]),
  (scl [-34],[1450,976]),
  (scl [-231],[1449,1377,891,1447,24,7]),
  (scl [-57,235,-21],[1450,1395,1452,1407,1376,1440,1394,1446,1443,231,12,1419,1070,901,10,803,1197,351,1166,869,871,1147,1148,14]),
  (scl [-22,-21],[1450,1395,1452,1407,1376,1440,1394,1377,1449,891,1008,1442,1444,878,231,12,1419,1070,901,10,1146,1072,651,1065,1166,885,404,297,1274,1054,1271,55,56,1453,13,1056,1057,1064,21]),
  (scl [-21],[1394,1376,1407,1452,1395,1450,1440,1377,1449,891,1008,1442,1444,878,231,1054,1274,1419,12,216,848,297,317,325,933,412,649,1070,404,885,1166,901,10,347,1065,651,1072,1146,1454,1219,35,36,1453,13,1064,1066,1067,21]),
  (scl [228],[1455,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-232],[1456,891,1377,1449,25]),
  (scl [-237],[1456,891,1377,1449,30]),
  (scl [-240],[1456,891,1377,1449,32]),
  (scl [-229],[1456,891,1377,1449,22]),
  (scl [-230],[1456,891,1377,1449,23]),
  (scl [-235],[1456,891,1449,1377,28]),
  (scl [-239],[1456,891,1449,1377,31]),
  (scl [-234],[1456,891,1449,1377,27]),
  (scl [81],[1458,1394,1212]),
  (scl [-53,-37,-51],[1440,1450,1395,1452,1407,1376,1460,1463,1459,1162,216,1045,325,848,933,317,1070,901,10,347,1219,370,366,815,1188,1059,1060,1063,1143,1144,1145,18,19,1061]),
  (scl [-37,-51],[1376,1407,1452,1395,1450,1440,1008,1442,1444,1464,878,1446,1462,1443,1166,869,885,297,1070,404,901,10,351,1197,1072,1146,803,1466,13,1147,1148,1149,14]),
  (scl [-40,-51],[1396,1461,1451,843,1467,1193,313,337,447,9]),
  (scl [-51],[1452,1450,1396,1461,1451,843,1376,1465,1445,1457,844,1440,1008,1442,1444,1464,878,1193,885,1166,1467,1468,1408,1409,1414,9,900,1106,1086,687,11,1107,1105,410,938,940,13,1038]),
  (scl [50],[1469,1394,12]),
  (scl [-35],[1470,831]),
  (scl [49],[1470,1457,1214]),
  (scl [-44],[1472,1376,900]),
  (scl [-39],[1472,449]),
  (scl [-41],[1472,1376,453]),
  (scl [-29],[1472,970]),
  (scl [-25],[1472,1163]),
  (scl [40],[1473,1450,1395,1452,1407,1475,10]),
  (scl [-33],[1475,956]),
  (scl [-30],[1478,304]),
  (scl [-38],[1478,313]),
  (scl [-24],[1478,347]),
  (scl [-31],[1478,1046]),
  (scl [-27],[1478,1189])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-26],[1478,1190]),
  (scl [37],[1481,843,1479,1451,1461,1396,1471,1474,9]),
  (scl [-28],[1486,848]),
  (scl [22],[1487,1480,1477,1476,1483,1460,1485,1482,1484,1219]),
  (scl [-101],[1488,1188]),
  (scl [-99],[1488,1440,1486,1470,1198]),
  (scl [-94],[1488,1440,1486,1470,1199]),
  (scl [-97],[1488,1440,815]),
  (scl [-95],[1488,1472,1470,701]),
  (scl [-98],[1488,1470,920]),
  (scl [-96],[1488,1472,1470,700]),
  (scl [-100],[1488,1472,433]),
  ([],[1493,1494,1489,1492,1463,1496,1495,1491,1490,18])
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L0011
namespace FLTrial.K9L0011
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,4,6,7,8,9,10] [⟨127,-1⟩,⟨139,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,3,5,6,7,8,9,10] [⟨140,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,2,3,4,5,7,8,10,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨158,-1⟩,⟨157,-2⟩,⟨176,-2⟩,⟨175,-1⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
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
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,3,5,6],
  .capacity [0,1,3,5,7],
  .capacity [0,1,3,5,8],
  .capacity [0,1,3,5,9],
  .capacity [0,1,3,5,10],
  .capacity [0,1,3,5,11],
  .capacity [0,1,3,5,12],
  .capacity [0,1,3,5,13],
  .capacity [0,1,3,5,14],
  .capacity [0,1,3,5,16],
  .capacity [0,1,3,5,17]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,3,6,8],
  .capacity [0,1,3,6,10],
  .capacity [0,1,3,6,11],
  .capacity [0,1,3,6,12],
  .capacity [0,1,3,6,13],
  .capacity [0,1,3,6,14],
  .capacity [0,1,3,6,20],
  .capacity [0,1,3,7,10],
  .capacity [0,1,3,8,9],
  .capacity [0,1,3,8,10],
  .capacity [0,1,3,8,11],
  .capacity [0,1,3,8,12],
  .capacity [0,1,3,8,13],
  .capacity [0,1,3,8,14],
  .capacity [0,1,3,8,17],
  .capacity [0,1,3,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,1,3,10,11],
  .capacity [0,1,3,10,12],
  .capacity [0,1,3,10,13],
  .capacity [0,1,3,10,14],
  .capacity [0,1,3,10,17],
  .capacity [0,1,3,10,20],
  .capacity [0,1,3,11,17],
  .capacity [0,1,3,12,17],
  .capacity [0,1,3,13,17],
  .capacity [0,1,3,14,17],
  .capacity [0,1,3,14,20],
  .capacity [0,1,3,17,20],
  .capacity [0,1,5,6,10],
  .capacity [0,1,5,6,11],
  .capacity [0,1,5,6,13],
  .capacity [0,1,5,6,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,1,5,6,15],
  .capacity [0,1,5,6,16],
  .capacity [0,1,5,6,17],
  .capacity [0,1,5,7,8],
  .capacity [0,1,5,8,9],
  .capacity [0,1,5,8,10],
  .capacity [0,1,5,8,11],
  .capacity [0,1,5,8,12],
  .capacity [0,1,5,8,13],
  .capacity [0,1,5,8,14],
  .capacity [0,1,5,9,10],
  .capacity [0,1,5,9,13],
  .capacity [0,1,5,9,14],
  .capacity [0,1,5,10,12],
  .capacity [0,1,5,10,13],
  .capacity [0,1,5,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,1,5,10,16],
  .capacity [0,1,5,10,17],
  .capacity [0,1,5,11,14],
  .capacity [0,1,5,11,16],
  .capacity [0,1,5,12,13],
  .capacity [0,1,5,12,14],
  .capacity [0,1,5,13,14],
  .capacity [0,1,5,13,15],
  .capacity [0,1,5,13,16],
  .capacity [0,1,5,13,17],
  .capacity [0,1,5,14,16],
  .capacity [0,1,5,14,17],
  .capacity [0,1,5,16,17],
  .capacity [0,1,5,16,19],
  .capacity [0,1,6,10,14],
  .capacity [0,1,6,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,1,6,14,15],
  .capacity [0,1,6,14,16],
  .capacity [0,1,6,14,17],
  .capacity [0,1,7,9,10],
  .capacity [0,1,7,10,14],
  .capacity [0,1,8,9,10],
  .capacity [0,1,8,10,14],
  .capacity [0,1,9,10,11],
  .capacity [0,1,9,10,13],
  .capacity [0,1,9,10,14],
  .capacity [0,1,9,10,20],
  .capacity [0,1,10,12,14],
  .capacity [0,1,10,13,14],
  .capacity [0,1,10,14,15],
  .capacity [0,1,10,14,16],
  .capacity [0,1,10,14,17]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [0,1,13,14,17],
  .capacity [1,3,5,6,7],
  .capacity [1,3,5,6,8],
  .capacity [1,3,5,6,9],
  .capacity [1,3,5,6,10],
  .capacity [1,3,5,6,11],
  .capacity [1,3,5,6,13],
  .capacity [1,3,5,6,14],
  .capacity [1,3,5,7,8],
  .capacity [1,3,5,7,9],
  .capacity [1,3,5,7,10],
  .capacity [1,3,5,7,13],
  .capacity [1,3,5,7,14],
  .capacity [1,3,5,7,19],
  .capacity [1,3,5,8,9],
  .capacity [1,3,5,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,3,5,8,13],
  .capacity [1,3,5,8,14],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,9,11],
  .capacity [1,3,5,9,13],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,9,19],
  .capacity [1,3,5,10,13],
  .capacity [1,3,5,10,14],
  .capacity [1,3,5,10,19],
  .capacity [1,3,5,11,13],
  .capacity [1,3,5,11,14],
  .capacity [1,3,5,12,13],
  .capacity [1,3,5,12,14],
  .capacity [1,3,5,13,14],
  .capacity [1,3,5,13,19]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,3,5,14,19],
  .capacity [1,3,5,14,20],
  .capacity [1,3,6,13,14],
  .capacity [1,3,7,9,10],
  .capacity [1,3,8,9,10],
  .capacity [1,3,8,12,20],
  .capacity [1,3,8,13,14],
  .capacity [1,3,9,10,14],
  .capacity [1,3,9,10,20],
  .capacity [1,3,9,13,14],
  .capacity [1,3,10,13,14],
  .capacity [1,5,6,7,8],
  .capacity [1,5,6,7,10],
  .capacity [1,5,6,8,9],
  .capacity [1,5,6,8,10],
  .capacity [1,5,6,8,11]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [1,5,6,8,13],
  .capacity [1,5,6,8,14],
  .capacity [1,5,6,9,10],
  .capacity [1,5,6,9,13],
  .capacity [1,5,6,9,14],
  .capacity [1,5,6,10,11],
  .capacity [1,5,6,10,12],
  .capacity [1,5,6,10,13],
  .capacity [1,5,6,10,14],
  .capacity [1,5,6,12,13],
  .capacity [1,5,6,12,14],
  .capacity [1,5,6,13,14],
  .capacity [1,5,7,8,9],
  .capacity [1,5,7,8,10],
  .capacity [1,5,7,8,11],
  .capacity [1,5,7,8,13]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [1,5,7,8,14],
  .capacity [1,5,7,8,19],
  .capacity [1,5,7,9,10],
  .capacity [1,5,7,9,14],
  .capacity [1,5,7,10,13],
  .capacity [1,5,7,10,14],
  .capacity [1,5,8,9,10],
  .capacity [1,5,8,9,13],
  .capacity [1,5,8,9,14],
  .capacity [1,5,8,10,13],
  .capacity [1,5,8,10,14],
  .capacity [1,5,9,10,11],
  .capacity [1,5,9,10,13],
  .capacity [1,5,9,10,14],
  .capacity [1,5,10,14,20],
  .capacity [1,6,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [1,6,10,11,14],
  .capacity [1,6,11,13,14],
  .capacity [1,7,8,9,10],
  .capacity [1,7,9,10,14],
  .capacity [1,8,9,10,14],
  .capacity [1,10,11,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [-1,-7,12,19]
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

end FLTrial.K9L0011

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L0011_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0011_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0011_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0011_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L0011 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3⟩ := hb
  apply FLTrial.K9L0011.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,true), (19,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9L0011_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9L0011_7 a h0).1 h))
  · exact (br_K9L0011_12 a h0).2 c2
  · exact (br_K9L0011_19 a h0).2 c3

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H4_R1.H3 := FLTrial.Step.S9_K9L0011
