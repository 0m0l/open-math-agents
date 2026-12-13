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
namespace FLTrial.K9L0101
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
  scl [-127,-139,-138,-151,-150,-149,-148],
  scl [-141,-142,-159,-158,-157,-176,-175],
  scl [223,1,2,3,4,5,6],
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
  scl [240,102,103,104,105],
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-223,-225,-226,-228,-229]
]
noncomputable def baseTableC1 : List Clause := [
  scl [-223,-225,-226,-228,-230],
  scl [-223,-225,-226,-228,-231],
  scl [-223,-225,-226,-228,-232],
  scl [-223,-225,-226,-228,-233],
  scl [-223,-225,-226,-228,-234],
  scl [-223,-225,-226,-228,-235],
  scl [-223,-225,-226,-228,-236],
  scl [-223,-225,-226,-228,-237],
  scl [-223,-225,-226,-228,-240],
  scl [-223,-225,-226,-228,-243],
  scl [-223,-225,-226,-229,-233],
  scl [-223,-225,-226,-230,-231],
  scl [-223,-225,-226,-230,-233],
  scl [-223,-225,-226,-230,-235],
  scl [-223,-225,-226,-230,-236],
  scl [-223,-225,-226,-230,-237],
  scl [-223,-225,-226,-230,-242],
  scl [-223,-225,-226,-230,-243],
  scl [-223,-225,-226,-231,-233],
  scl [-223,-225,-226,-231,-236]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-225,-226,-231,-237],
  scl [-223,-225,-226,-231,-242],
  scl [-223,-225,-226,-232,-233],
  scl [-223,-225,-226,-232,-237],
  scl [-223,-225,-226,-233,-234],
  scl [-223,-225,-226,-233,-235],
  scl [-223,-225,-226,-233,-236],
  scl [-223,-225,-226,-233,-237],
  scl [-223,-225,-226,-233,-240],
  scl [-223,-225,-226,-233,-242],
  scl [-223,-225,-226,-233,-243],
  scl [-223,-225,-226,-237,-242],
  scl [-223,-225,-226,-237,-243],
  scl [-223,-225,-226,-242,-243],
  scl [-223,-225,-228,-229,-231],
  scl [-223,-225,-228,-229,-237],
  scl [-223,-225,-228,-230,-231],
  scl [-223,-225,-228,-230,-233],
  scl [-223,-225,-228,-230,-237],
  scl [-223,-225,-228,-230,-240]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-225,-228,-231,-232],
  scl [-223,-225,-228,-231,-233],
  scl [-223,-225,-228,-231,-234],
  scl [-223,-225,-228,-231,-235],
  scl [-223,-225,-228,-231,-236],
  scl [-223,-225,-228,-231,-237],
  scl [-223,-225,-228,-231,-240],
  scl [-223,-225,-228,-231,-243],
  scl [-223,-225,-228,-232,-233],
  scl [-223,-225,-228,-232,-236],
  scl [-223,-225,-228,-232,-237],
  scl [-223,-225,-228,-232,-240],
  scl [-223,-225,-228,-232,-243],
  scl [-223,-225,-228,-233,-235],
  scl [-223,-225,-228,-233,-236],
  scl [-223,-225,-228,-233,-237],
  scl [-223,-225,-228,-233,-240],
  scl [-223,-225,-228,-233,-241],
  scl [-223,-225,-228,-233,-242],
  scl [-223,-225,-228,-233,-243]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-225,-228,-234,-237],
  scl [-223,-225,-228,-235,-237],
  scl [-223,-225,-228,-235,-240],
  scl [-223,-225,-228,-236,-237],
  scl [-223,-225,-228,-236,-240],
  scl [-223,-225,-228,-237,-240],
  scl [-223,-225,-228,-237,-243],
  scl [-223,-225,-228,-240,-243],
  scl [-223,-225,-229,-233,-237],
  scl [-223,-225,-230,-234,-237],
  scl [-223,-225,-230,-235,-237],
  scl [-223,-225,-230,-236,-237],
  scl [-223,-225,-230,-237,-241],
  scl [-223,-225,-230,-237,-242],
  scl [-223,-225,-231,-232,-233],
  scl [-223,-225,-231,-242,-243],
  scl [-223,-225,-232,-233,-236],
  scl [-223,-225,-232,-233,-237],
  scl [-223,-225,-233,-235,-237],
  scl [-223,-225,-233,-236,-237]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-225,-233,-237,-242],
  scl [-223,-225,-235,-237,-242],
  scl [-223,-225,-236,-237,-242],
  scl [-223,-225,-237,-242,-243],
  scl [-223,-226,-228,-229,-230],
  scl [-223,-226,-228,-229,-231],
  scl [-223,-226,-228,-229,-232],
  scl [-223,-226,-228,-229,-233],
  scl [-223,-226,-228,-229,-237],
  scl [-223,-226,-228,-229,-240],
  scl [-223,-226,-228,-229,-243],
  scl [-223,-226,-228,-230,-231],
  scl [-223,-226,-228,-230,-232],
  scl [-223,-226,-228,-230,-233],
  scl [-223,-226,-228,-230,-236],
  scl [-223,-226,-228,-230,-237],
  scl [-223,-226,-228,-231,-232],
  scl [-223,-226,-228,-231,-233],
  scl [-223,-226,-228,-231,-237],
  scl [-223,-226,-228,-231,-240]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-223,-226,-228,-232,-233],
  scl [-223,-226,-228,-232,-237],
  scl [-223,-226,-228,-232,-240],
  scl [-223,-226,-228,-232,-243],
  scl [-223,-226,-228,-233,-234],
  scl [-223,-226,-228,-233,-235],
  scl [-223,-226,-228,-233,-236],
  scl [-223,-226,-228,-233,-237],
  scl [-223,-226,-228,-233,-240],
  scl [-223,-226,-228,-233,-242],
  scl [-223,-226,-228,-233,-243],
  scl [-223,-226,-228,-234,-240],
  scl [-223,-226,-228,-236,-240],
  scl [-223,-226,-228,-237,-240],
  scl [-223,-226,-229,-232,-233],
  scl [-223,-226,-230,-232,-233],
  scl [-223,-226,-231,-232,-233],
  scl [-223,-226,-231,-233,-234],
  scl [-223,-226,-231,-233,-236],
  scl [-223,-226,-231,-233,-237]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-223,-226,-231,-234,-237],
  scl [-223,-226,-231,-234,-242],
  scl [-223,-226,-231,-235,-237],
  scl [-223,-226,-231,-235,-242],
  scl [-223,-226,-231,-236,-237],
  scl [-223,-226,-231,-237,-242],
  scl [-223,-226,-231,-237,-243],
  scl [-223,-226,-231,-242,-243],
  scl [-223,-226,-232,-233,-234],
  scl [-223,-226,-232,-233,-235],
  scl [-223,-226,-232,-233,-236],
  scl [-223,-226,-232,-233,-237],
  scl [-223,-226,-232,-233,-242],
  scl [-223,-226,-233,-236,-237],
  scl [-223,-226,-233,-236,-243],
  scl [-223,-226,-233,-237,-243],
  scl [-223,-226,-237,-240,-243],
  scl [-223,-226,-237,-242,-243],
  scl [-223,-228,-240,-242,-243],
  scl [-223,-232,-233,-237,-243]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-226,-228,-230,-237,-243],
  scl [-226,-232,-233,-235,-243],
  scl [-1],
  scl [7],
  scl [-12],
  scl [19]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [19,17], ⟨0, 0, [(17,-1),(19,1)]⟩),
  (scl [22,7], ⟨0, 0, [(7,-1),(22,1)]⟩),
  (scl [28,7,-127], ⟨127, 1, [(7,1),(28,1)]⟩),
  (scl [51,21,7,-28], ⟨28, 1, [(7,-1),(21,1),(51,1)]⟩),
  (scl [49,19,7,-28], ⟨28, 1, [(7,-1),(19,1),(49,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [19,7,-101], ⟨101, 1, [(7,1),(19,-1)]⟩),
  (scl [16,7,-92], ⟨92, 1, [(7,1),(16,-1)]⟩),
  (scl [34,19,7,-24], ⟨24, 1, [(7,1),(19,-1),(34,1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [38,7,-24], ⟨24, 1, [(7,1),(38,-1)]⟩),
  (scl [127,42,21,19], ⟨0, 0, [(19,1),(21,1),(42,-1),(127,-1)]⟩),
  (scl [19,14], ⟨0, 0, [(14,-1),(19,1)]⟩),
  (scl [50,48,19], ⟨0, 0, [(48,1),(50,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [127,44,13], ⟨0, 0, [(13,-1),(44,-1),(127,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [127,48,21], ⟨0, 0, [(21,1),(48,1),(127,-1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [37,30,7], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [44,29,13,7], ⟨0, 0, [(7,1),(13,-1),(29,1),(44,-1)]⟩),
  (scl [19,15], ⟨0, 0, [(15,-1),(19,1)]⟩),
  (scl [19,18], ⟨0, 0, [(18,-1),(19,1)]⟩),
  (scl [2,7], ⟨0, 0, [(2,-1),(7,1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [74,81,45,16], ⟨0, 0, [(45,1),(74,1),(81,1)]⟩),
  (scl [104,81,7], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [81,-1,48,45,16], ⟨1, 1, [(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [75,95,7], ⟨0, 0, [(75,1),(95,1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [76,68,16], ⟨0, 0, [(68,1),(76,-1)]⟩),
  (scl [75,42,16], ⟨0, 0, [(16,1),(42,-1),(75,-1)]⟩),
  (scl [80,42,19,16], ⟨0, 0, [(16,1),(42,-1),(80,-1)]⟩),
  (scl [76,67,140,16], ⟨0, 0, [(16,-1),(67,-1),(76,1),(140,1)]⟩),
  (scl [72,140,19,16,7,-152], ⟨152, 1, [(7,1),(16,1),(19,1),(72,1),(140,1)]⟩),
  (scl [77,140,19], ⟨0, 0, [(19,-2),(77,-2),(140,1)]⟩),
  (scl [138,7,-139], ⟨139, 1, [(7,-1),(138,1)]⟩),
  (scl [78,-71,19,16], ⟨71, 1, [(16,-1),(19,1),(78,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [80,67,19,16], ⟨0, 0, [(67,1),(80,-1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,149,139,-194], ⟨194, 1, [(80,-1),(139,1),(149,1)]⟩),
  (scl [80,19,7,-96], ⟨96, 1, [(7,1),(19,-1),(80,1)]⟩),
  (scl [79,19,7,-95], ⟨95, 1, [(7,-1),(19,1),(79,1)]⟩),
  (scl [66,-85,7], ⟨85, 1, [(7,1),(66,-1)]⟩),
  (scl [58,29,7], ⟨0, 0, [(29,1),(58,-1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [53,25,7], ⟨0, 0, [(25,-1),(53,1)]⟩),
  (scl [53,24,7], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [59,24,7], ⟨0, 0, [(7,1),(24,-1),(59,-1)]⟩),
  (scl [58,24,7], ⟨0, 0, [(7,1),(24,-1),(58,-1)]⟩),
  (scl [56,68,24,7], ⟨0, 0, [(7,1),(24,-1),(56,-1),(68,1)]⟩),
  (scl [60,72,24,7], ⟨0, 0, [(7,1),(24,-1),(60,-1),(72,1)]⟩),
  (scl [60,25,7], ⟨0, 0, [(7,1),(25,-1),(60,-1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [37,25,7], ⟨0, 0, [(7,1),(25,-1),(37,-1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [80,127,50,7,-129], ⟨129, 1, [(7,1),(50,1),(80,1),(127,1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [77,16,7,-89], ⟨89, 1, [(7,1),(16,-1),(77,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,127,66,16], ⟨0, 0, [(16,-1),(66,1),(76,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [72,75,51,16], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [51,127,81,-71,16], ⟨71, 1, [(16,-1),(51,-1),(81,1),(127,1)]⟩),
  (scl [51,127,85,-70,7], ⟨70, 1, [(7,-1),(51,-1),(85,1),(127,1)]⟩),
  (scl [-74,96,7], ⟨74, 1, [(7,1),(96,-1)]⟩),
  (scl [45,25,7], ⟨0, 0, [(7,1),(25,-1),(45,-1)]⟩),
  (scl [52,23,7], ⟨0, 0, [(23,-1),(52,1)]⟩),
  (scl [58,23,7], ⟨0, 0, [(7,1),(23,-1),(58,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [74,56,13], ⟨0, 0, [(13,-1),(56,1),(74,1)]⟩),
  (scl [44,24,7], ⟨0, 0, [(7,1),(24,-1),(44,-1)]⟩),
  (scl [52,24,7], ⟨0, 0, [(24,-1),(52,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [52,29], ⟨0, 0, [(29,1),(52,1)]⟩),
  (scl [56,68,29], ⟨0, 0, [(29,1),(56,-1),(68,1)]⟩),
  (scl [72,51,56], ⟨0, 0, [(51,-1),(56,1),(72,-1)]⟩),
  (scl [63,51,67], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩),
  (scl [77,63,13], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [51,56,78,13], ⟨0, 0, [(51,-1),(56,1),(78,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [63,78,13], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [75,63,51,13], ⟨0, 0, [(51,1),(63,1),(75,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [71,61,105,81,13,7], ⟨0, 0, [(7,1),(13,-1),(71,-1),(81,1),(105,-1)]⟩),
  (scl [81,103,7], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [60,78,23,7], ⟨0, 0, [(7,-1),(23,1),(60,1),(78,-1)]⟩),
  (scl [60,51,127,67,13], ⟨0, 0, [(13,-1),(51,-1),(60,-1),(67,1),(127,1)]⟩),
  (scl [53,13], ⟨0, 0, [(13,-1),(53,1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [60,78,37], ⟨0, 0, [(37,-1),(60,1),(78,-1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [57,66,23,7], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [55,35], ⟨0, 0, [(35,-1),(55,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [127,142], ⟨0, 0, [(127,1),(142,-1)]⟩),
  (scl [3,7], ⟨0, 0, [(3,-1),(7,1)]⟩),
  (scl [4,7], ⟨0, 0, [(4,-1),(7,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [44,26,7], ⟨0, 0, [(7,1),(26,-1),(44,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [42,39,21], ⟨0, 0, [(21,-1),(39,1),(42,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [45,35,21], ⟨0, 0, [(21,1),(35,-1),(45,-1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [40,34,19], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  (scl [44,34,19], ⟨0, 0, [(19,1),(34,-1),(44,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [44,19,-41], ⟨41, 1, [(19,1),(44,-1)]⟩),
  (scl [49,37,28,21,19,-110], ⟨110, 1, [(19,1),(21,-1),(28,-1),(37,-1),(49,2)]⟩),
  (scl [49,44,19,-16], ⟨16, 1, [(19,1),(44,-1),(49,1)]⟩),
  (scl [-44,41,19], ⟨44, 1, [(19,1),(41,-1)]⟩),
  (scl [52,32], ⟨0, 0, [(32,-1),(52,1)]⟩),
  (scl [44,25,19], ⟨0, 0, [(19,1),(25,-1),(44,-1)]⟩),
  (scl [40,25,19], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [56,78,33,21], ⟨0, 0, [(33,1),(56,1),(78,-1)]⟩),
  (scl [47,21,19,-127], ⟨127, 1, [(19,1),(21,1),(47,-1)]⟩),
  (scl [65,44,19], ⟨0, 0, [(19,-1),(44,1),(65,1)]⟩),
  (scl [66,-1,44,21,19], ⟨1, 1, [(19,1),(21,1),(44,-1),(66,-1)]⟩),
  (scl [72,53,37,19], ⟨0, 0, [(37,1),(53,1),(72,1)]⟩),
  (scl [64,40], ⟨0, 0, [(40,-1),(64,1)]⟩),
  (scl [62,68,47,37], ⟨0, 0, [(37,1),(47,1),(62,-1),(68,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [67,78,40,21], ⟨0, 0, [(40,1),(67,1),(78,-1)]⟩),
  (scl [53,33], ⟨0, 0, [(33,-1),(53,1)]⟩),
  (scl [53,37,16], ⟨0, 0, [(16,-1),(37,1),(53,1)]⟩),
  (scl [60,78,33], ⟨0, 0, [(33,1),(60,1),(78,-1)]⟩),
  (scl [61,51,104,23], ⟨0, 0, [(23,1),(51,1),(61,1),(104,-1)]⟩),
  (scl [65,49,16], ⟨0, 0, [(16,-1),(49,1),(65,1)]⟩),
  (scl [54,-61,47,21,16], ⟨61, 1, [(16,1),(21,-1),(47,1),(54,-1)]⟩),
  (scl [51,54,-1,47,37,16], ⟨1, 1, [(16,1),(37,-1),(47,1),(51,1),(54,-1)]⟩),
  (scl [51,120,32], ⟨0, 0, [(32,1),(51,1),(120,-1)]⟩),
  (scl [51,38,21,16], ⟨0, 0, [(16,1),(21,-1),(38,1),(51,-1)]⟩),
  (scl [51,-12,33,21,16], ⟨12, 1, [(16,-1),(21,1),(33,1),(51,1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [51,69,21,16], ⟨0, 0, [(16,-1),(21,1),(51,1),(69,-1)]⟩),
  (scl [51,117,32,28,21], ⟨0, 0, [(21,-1),(32,1),(117,-1)]⟩),
  (scl [51,118,32,28,21], ⟨0, 0, [(21,-1),(32,1),(118,-1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [59,-71,33,16], ⟨71, 1, [(16,-1),(33,1),(59,1)]⟩),
  (scl [61,-59,49,19,16], ⟨59, 1, [(16,-1),(19,1),(49,1),(61,1)]⟩),
  (scl [-12,49,33,19,16], ⟨12, 1, [(16,-1),(19,1),(33,1),(49,1)]⟩),
  (scl [41,19,16,-127], ⟨127, 1, [(16,1),(19,1),(41,-1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [68,81,19,16], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [81,102,41,28,19,16], ⟨0, 0, [(81,1),(102,1)]⟩),
  (scl [81,86,101,16], ⟨0, 0, [(81,-1),(86,1),(101,-1)]⟩),
  (scl [57,81,19,16], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [60,81,41,21], ⟨0, 0, [(21,-1),(41,1),(60,1),(81,-1)]⟩),
  (scl [81,102,41,19,16], ⟨0, 0, [(81,1),(102,1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [42,21,19,16,-140], ⟨140, 1, [(16,1),(19,1),(21,1),(42,-1)]⟩),
  (scl [80,127,21], ⟨0, 0, [(21,-1),(80,-1),(127,1)]⟩),
  (scl [51,44,21,13], ⟨0, 0, [(13,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [59,13,-142], ⟨142, 1, [(13,1),(59,1)]⟩),
  (scl [24,13,-28], ⟨28, 1, [(13,1),(24,-1)]⟩),
  (scl [142,44,37,23,13,-158], ⟨158, 1, [(13,1),(23,2),(37,1),(44,1),(142,2)]⟩),
  (scl [142,-59,13], ⟨59, 1, [(13,-1),(142,1)]⟩),
  (scl [61,44,13,-142], ⟨142, 1, [(13,1),(44,1),(61,1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [51,104,44,37,23,13], ⟨0, 0, [(13,-1),(23,1),(44,-1),(51,2),(104,-2)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [51,127,120,13], ⟨0, 0, [(13,-1),(51,-1),(120,1),(127,1)]⟩),
  (scl [116,51,127,129], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [51,127,117,129], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [51,127,118,129], ⟨0, 0, [(51,2),(118,-2),(127,-3),(129,1)]⟩),
  (scl [127,13,-38], ⟨38, 1, [(13,-1),(127,1)]⟩),
  (scl [51,105,30,13], ⟨0, 0, [(30,1),(51,-1),(105,1)]⟩),
  (scl [127,81,102], ⟨0, 0, [(81,1),(102,1)]⟩),
  (scl [71,116,51,13,7], ⟨0, 0, [(7,1),(13,-2),(51,1),(116,1)]⟩),
  (scl [71,51,117,13,7], ⟨0, 0, [(7,1),(13,-1),(51,1),(117,-1)]⟩),
  (scl [71,51,127,118,13,7], ⟨0, 0, [(7,1),(51,1),(118,-1),(127,-1)]⟩),
  (scl [60,51,127,68,13], ⟨0, 0, [(13,-2),(51,-1),(60,-1),(68,1),(127,2)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [60,75,51,37], ⟨0, 0, [(37,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [51,105,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(105,-1)]⟩),
  (scl [75,-61,42,13], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [62,-1,13], ⟨1, 1, [(13,1),(62,1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [76,56,23,7], ⟨0, 0, [(7,-1),(23,1),(56,1),(76,-1)]⟩),
  (scl [60,-72,23,7], ⟨72, 1, [(7,-1),(23,1),(60,1)]⟩),
  (scl [51,103,7], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [76,57,13], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [45,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(45,1)]⟩),
  (scl [54,19,13,-142], ⟨142, 1, [(13,1),(19,1),(54,-1)]⟩),
  (scl [60,51,81,141,13], ⟨0, 0, [(13,1),(51,1),(60,1),(81,-1),(141,-1)]⟩),
  (scl [57,51,81,47,13], ⟨0, 0, [(13,-1),(47,1),(51,1),(57,1),(81,-1)]⟩),
  (scl [72,77,37,13], ⟨0, 0, [(72,1),(77,-1)]⟩),
  (scl [142,7,-159], ⟨159, 1, [(7,1),(142,1)]⟩),
  (scl [176,141,47,19,-175], ⟨175, 1, [(19,-2),(47,2),(141,1),(176,2)]⟩),
  (scl [176,19,-157], ⟨157, 1, [(19,-1),(176,1)]⟩),
  (scl [91,142,37,7,-176], ⟨176, 1, [(7,2),(37,-1),(91,-1),(142,2)]⟩),
  (scl [51,42,19], ⟨0, 0, [(19,1),(42,-1),(51,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [43,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(43,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [51,27,13], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [44,36,21], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [43,35,13], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩),
  (scl [127,43,21], ⟨0, 0, [(21,1),(43,1),(127,-1)]⟩),
  (scl [120,21,13], ⟨0, 0, [(13,-1),(21,1),(120,1)]⟩),
  (scl [48,42,13], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  (scl [74,97,28], ⟨0, 0, [(28,1),(74,1),(97,1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [48,26,13], ⟨0, 0, [(13,1),(26,-1),(48,-1)]⟩),
  (scl [127,58,13], ⟨0, 0, [(13,-1),(58,-1),(127,1)]⟩),
  (scl [77,56,13], ⟨0, 0, [(56,1),(77,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [56,102,13,7], ⟨0, 0, [(7,1),(13,-2),(56,1),(102,1)]⟩),
  (scl [71,127,13,7,-178], ⟨178, 1, [(7,1),(13,1),(71,1),(127,1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [80,55,13], ⟨0, 0, [(13,1),(55,-1),(80,-1)]⟩),
  (scl [81,102,141,7], ⟨0, 0, [(7,1),(81,1),(102,1),(141,-2)]⟩),
  (scl [117,142,23,21], ⟨0, 0, [(21,-1),(23,1),(117,-1)]⟩),
  (scl [118,158,141,21], ⟨0, 0, [(21,-4),(118,-4),(141,-1),(158,1)]⟩),
  (scl [54,35], ⟨0, 0, [(35,-1),(54,1)]⟩),
  (scl [116,141,37,21,7], ⟨0, 0, [(7,1),(21,-1),(116,1),(141,-1)]⟩),
  (scl [97,55,44,23,13,7], ⟨0, 0, [(7,1),(44,-1),(55,-1),(97,-1)]⟩),
  (scl [127,45,19], ⟨0, 0, [(19,1),(45,1),(127,-1)]⟩),
  (scl [45,30,19,7], ⟨0, 0, [(7,1),(19,-1),(30,1),(45,-1)]⟩),
  (scl [35,23,19,7], ⟨0, 0, [(7,-1),(19,1),(23,1),(35,-1)]⟩),
  (scl [52,13], ⟨0, 0, [(13,-1),(52,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [72,61,19,13], ⟨0, 0, [(13,-1),(19,1),(61,-1),(72,1)]⟩),
  (scl [70,30,19,7], ⟨0, 0, [(7,1),(19,-1),(30,1),(70,-1)]⟩),
  (scl [70,25,7], ⟨0, 0, [(7,1),(25,-1),(70,-1)]⟩),
  (scl [58,25,19,7], ⟨0, 0, [(19,1),(25,-1),(58,-1)]⟩),
  (scl [58,30,7], ⟨0, 0, [(30,1),(58,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [71,55,47], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  (scl [105,141,47,19,7], ⟨0, 0, [(7,1),(19,1),(47,-1),(105,-1),(141,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [56,78,23,7], ⟨0, 0, [(7,-1),(23,1),(56,1),(78,-1)]⟩),
  (scl [57,78,13], ⟨0, 0, [(57,1),(78,-1)]⟩),
  (scl [51,-78,55,13], ⟨78, 1, [(13,1),(51,-1),(55,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [60,127,81,42,34,19], ⟨0, 0, [(19,1),(34,1),(42,-1),(60,1),(81,-1),(127,-1)]⟩),
  (scl [60,79,42,34,19], ⟨0, 0, [(42,-1),(79,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [61,51,68,34,19], ⟨0, 0, [(19,1),(34,-1),(51,-1),(61,-1),(68,1)]⟩),
  (scl [74,68,23,13,7], ⟨0, 0, [(13,-1),(68,1),(74,1)]⟩),
  (scl [70,61,105,42,34,7], ⟨0, 0, [(7,1),(42,-1),(70,-1),(105,-1)]⟩),
  (scl [60,78,45,29,19,13,7], ⟨0, 0, [(7,1),(13,-1),(29,1),(60,-1),(78,1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [51,102,7], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [127,38,-13], ⟨13, 1, [(38,-1),(127,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [48,26,7], ⟨0, 0, [(7,1),(26,-1),(48,-1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [32,31], ⟨0, 0, [(31,1),(32,1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [5,7], ⟨0, 0, [(5,-1),(7,1)]⟩),
  (scl [58,45,19,13], ⟨0, 0, [(13,-1),(19,1),(45,1),(58,-1)]⟩),
  (scl [74,35,13], ⟨0, 0, [(35,-1),(74,1)]⟩),
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [77,35,13], ⟨0, 0, [(13,1),(35,-1),(77,-1)]⟩),
  (scl [60,66,21], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [63,68,21,13], ⟨0, 0, [(13,-1),(21,1),(63,-1),(68,1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [71,75,34,21,13], ⟨0, 0, [(13,-2),(21,1),(34,1),(71,-1),(75,1)]⟩),
  (scl [70,75,21,13], ⟨0, 0, [(13,-1),(21,1),(70,-1),(75,1)]⟩),
  (scl [60,67,21,13], ⟨0, 0, [(13,-1),(21,1),(60,-1),(67,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [61,67,34,21,13], ⟨0, 0, [(13,-2),(21,1),(34,1),(61,-1),(67,1)]⟩),
  (scl [63,127,66,21], ⟨0, 0, [(21,-1),(63,1),(66,1)]⟩),
  (scl [68,55,13], ⟨0, 0, [(13,-1),(55,1),(68,1)]⟩),
  (scl [75,66,13], ⟨0, 0, [(13,-1),(66,1),(75,1)]⟩),
  (scl [72,75,34,21,19,13], ⟨0, 0, [(13,1),(19,1),(21,-1),(34,-1),(72,1),(75,-1)]⟩),
  (scl [66,78,34,21,19], ⟨0, 0, [(19,1),(21,-1),(34,-1),(66,1),(78,1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [71,78,19,13], ⟨0, 0, [(13,-1),(19,1),(71,-1),(78,1)]⟩),
  (scl [68,78,21], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [67,78,34,21,19,13], ⟨0, 0, [(13,-1),(19,-1),(21,1),(34,1),(67,1),(78,-1)]⟩),
  (scl [51,97,34,19,13,178], ⟨0, 0, [(13,2),(19,3),(34,-2),(51,-1),(97,1),(178,-1)]⟩),
  (scl [89,34,7], ⟨0, 0, [(7,1),(34,-1),(89,-1)]⟩),
  (scl [61,78,19,13], ⟨0, 0, [(13,-1),(19,1),(61,-1),(78,1)]⟩),
  (scl [95,55,13], ⟨0, 0, [(55,-1),(95,1)]⟩),
  (scl [70,78,34,19], ⟨0, 0, [(19,1),(34,-1),(70,-1),(78,1)]⟩),
  (scl [70,76,61,51,34,19,13], ⟨0, 0, [(13,-1),(19,2),(34,-1),(51,-1),(61,-1),(76,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [79,66,19], ⟨0, 0, [(66,-1),(79,1)]⟩),
  (scl [80,66,19], ⟨0, 0, [(19,1),(66,-1),(80,-1)]⟩),
  (scl [44,36,19], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [60,80,21,19,13], ⟨0, 0, [(19,1),(21,-1),(60,1),(80,-1)]⟩),
  (scl [77,127,19], ⟨0, 0, [(19,-1),(77,-1),(127,1)]⟩),
  (scl [73,19], ⟨0, 0, [(19,-1),(73,1)]⟩),
  (scl [127,19,13,-34], ⟨34, 1, [(13,1),(19,1),(127,-1)]⟩),
  (scl [61,127,128,13], ⟨0, 0, [(13,-1),(61,-1),(127,-1),(128,1)]⟩),
  (scl [65,42,21], ⟨0, 0, [(42,-1),(65,1)]⟩),
  (scl [70,42,21], ⟨0, 0, [(21,1),(42,-1),(70,-1)]⟩),
  (scl [42,30,21,19,7], ⟨0, 0, [(7,1),(19,-1),(21,-1),(30,1),(42,1)]⟩),
  (scl [42,25,21,7], ⟨0, 0, [(7,1),(21,-1),(25,-1),(42,1)]⟩),
  (scl [42,37,21,19,13], ⟨0, 0, [(13,-1),(19,1),(21,1),(37,-1),(42,-1)]⟩),
  (scl [48,31,21,7], ⟨0, 0, [(7,1),(21,-1),(31,1),(48,-1)]⟩),
  (scl [81,19,7,-97], ⟨97, 1, [(7,1),(19,-1),(81,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [48,45,33,29,21,7], ⟨0, 0, [(21,-1),(29,1),(33,1),(45,1),(48,-1)]⟩),
  (scl [48,42,33,29,7], ⟨0, 0, [(29,1),(33,1),(42,-1),(48,-1)]⟩),
  (scl [105,-12,48,29,19], ⟨12, 1, [(19,1),(29,-1),(48,1),(105,-1)]⟩),
  (scl [150,19,-149], ⟨149, 1, [(19,1),(150,1)]⟩),
  (scl [120,48,37,19], ⟨0, 0, [(37,-1),(48,1),(120,-1)]⟩),
  (scl [112,139,19,7], ⟨0, 0, [(19,-1),(112,-1),(139,1)]⟩),
  (scl [60,138,139,-135], ⟨135, 1, [(60,-1),(138,1),(139,1)]⟩),
  (scl [52,115,139,19], ⟨0, 0, [(19,-1),(52,1),(115,-1),(139,1)]⟩),
  (scl [53,115,139,19,16], ⟨0, 0, [(16,-1),(19,-1),(53,1),(115,-1),(139,1)]⟩),
  (scl [58,115,139,19], ⟨0, 0, [(19,-3),(58,-3),(115,-3),(139,1)]⟩),
  (scl [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (scl [127,104,-80,7], ⟨80, 1, [(7,-1),(104,1),(127,1)]⟩),
  (scl [127,-49,19], ⟨49, 1, [(19,-1),(127,1)]⟩),
  (scl [30,19,7,-39], ⟨39, 1, [(7,1),(19,-1),(30,1)]⟩),
  (scl [35,21,7,-25], ⟨25, 1, [(7,1),(21,-1),(35,1)]⟩),
  (scl [110,-12,21,19,7], ⟨12, 1, [(7,-1),(19,1),(21,1),(110,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [114,19,7], ⟨0, 0, [(7,1),(19,-1),(114,-1)]⟩),
  (scl [111,120,19], ⟨0, 0, [(111,1),(120,-1)]⟩),
  (scl [29,19,16,7,-34], ⟨34, 1, [(7,-1),(16,1),(19,1),(29,-1)]⟩),
  (scl [152,7,-153], ⟨153, 1, [(7,-1),(152,1)]⟩),
  (scl [120,42,23,16,7], ⟨0, 0, [(7,-1),(16,1),(23,1),(42,-1),(120,-1)]⟩),
  (scl [119,21,7], ⟨0, 0, [(7,1),(21,-1),(119,-1)]⟩),
  (scl [42,29,16,-110], ⟨110, 1, [(16,1),(29,-1),(42,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [49,38,19,16], ⟨0, 0, [(16,1),(19,-1),(38,1),(49,-1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [53,39,19], ⟨0, 0, [(39,1),(53,1)]⟩),
  (scl [56,-1,30,21,19,7], ⟨1, 1, [(7,-1),(19,1),(21,1),(30,-1),(56,1)]⟩),
  (scl [75,21,19,7,-129], ⟨129, 1, [(7,1),(19,1),(21,1),(75,1)]⟩),
  (scl [30,21,19,7,-35], ⟨35, 1, [(7,-1),(19,1),(21,1),(30,-1)]⟩),
  (scl [39,19,7,-30], ⟨30, 1, [(7,-1),(19,1),(39,1)]⟩),
  (scl [25,7,-39], ⟨39, 1, [(7,1),(25,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [104,86,19,16], ⟨0, 0, [(86,1),(104,-1)]⟩),
  (scl [51,113,-108], ⟨108, 1, [(51,1),(113,1)]⟩),
  (scl [89,21,16,-96], ⟨96, 1, [(16,1),(21,-1),(89,1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [118,152,33,21,16], ⟨0, 0, [(16,-1),(21,-1),(33,1),(118,-1),(152,1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [76,127,59,115,21,16], ⟨0, 0, [(16,-1),(21,1),(59,-1),(76,1),(115,-1)]⟩),
  (scl [60,72,16,-33], ⟨33, 1, [(16,1),(60,-1),(72,1)]⟩),
  (scl [72,127,19,16,-139], ⟨139, 1, [(16,1),(19,1),(72,1),(127,1)]⟩),
  (scl [72,127,28,19,16,-138], ⟨138, 1, [(16,1),(19,1),(28,-1),(72,1),(127,2)]⟩),
  (scl [72,127,115,-60,19], ⟨60, 1, [(19,-1),(72,1),(115,-1),(127,1)]⟩),
  (scl [72,127,106,28,16], ⟨0, 0, [(72,1),(106,1)]⟩),
  (scl [127,67,106,28,21,16], ⟨0, 0, [(67,1),(106,1)]⟩),
  (scl [127,67,108,28,16], ⟨0, 0, [(67,1),(108,-1)]⟩),
  (scl [67,109,28,16], ⟨0, 0, [(28,-1),(67,1),(109,-1)]⟩),
  (scl [127,107,67,28,16], ⟨0, 0, [(16,-1),(67,1),(107,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [127,67,28,21,19,16,-138], ⟨138, 1, [(16,1),(19,1),(21,1),(28,-1),(67,1),(127,1)]⟩),
  (scl [127,67,135,-55,28,21,19,16], ⟨55, 1, [(16,-2),(19,-2),(21,-1),(28,1),(67,-2),(127,-1),(135,1)]⟩),
  (scl [62,127,-55,21,19], ⟨55, 1, [(19,1),(21,1),(62,-1),(127,-1)]⟩),
  (scl [53,67,111], ⟨0, 0, [(53,1),(67,1),(111,-1)]⟩),
  (scl [59,67,118,28,21,19,16], ⟨0, 0, [(16,1),(21,-1),(28,-1),(59,1),(118,-1)]⟩),
  (scl [116,127,59,67,28,21,19,16], ⟨0, 0, [(21,-1),(59,-1),(67,2),(116,1)]⟩),
  (scl [52,67,111,16], ⟨0, 0, [(52,1),(67,1),(111,-1)]⟩),
  (scl [127,-71,129,28,16], ⟨71, 1, [(16,-1),(28,1),(127,-2),(129,1)]⟩),
  (scl [127,138,32,16,-150], ⟨150, 1, [(16,1),(32,1),(127,1),(138,1)]⟩),
  (scl [127,138,-54,32,28,19,16], ⟨54, 1, [(16,1),(19,1),(28,-1),(32,1),(127,2),(138,-1)]⟩),
  (scl [127,138,-67,28,21,19,16], ⟨67, 1, [(16,-1),(19,-1),(21,-1),(28,1),(127,-1),(138,1)]⟩),
  (scl [127,138,32,21,19,16,-148], ⟨148, 1, [(16,1),(19,1),(21,1),(32,1),(127,1),(138,1)]⟩),
  (scl [127,58,111,138,28,21,19], ⟨0, 0, [(19,-1),(21,-1),(28,1),(58,-1),(111,-1),(127,-1),(138,1)]⟩),
  (scl [74,43,16], ⟨0, 0, [(43,1),(74,1)]⟩),
  (scl [116,153,140,23,21], ⟨0, 0, [(21,-1),(23,1),(116,1),(140,1),(153,1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [116,127,32,21,7], ⟨0, 0, [(21,-1),(32,1),(116,1)]⟩),
  (scl [-86,55,37,7], ⟨86, 1, [(7,1),(37,-1),(55,-1)]⟩),
  (scl [80,45,21,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(80,-1)]⟩),
  (scl [78,-60,24,7], ⟨60, 1, [(7,1),(24,-1),(78,1)]⟩),
  (scl [69,42,21], ⟨0, 0, [(21,1),(42,-1),(69,-1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩),
  (scl [51,30,21,16], ⟨0, 0, [(16,1),(21,-1),(30,1),(51,-1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [139,7,-138], ⟨138, 1, [(7,1),(139,1)]⟩),
  (scl [80,44,21,16], ⟨0, 0, [(16,1),(21,-1),(44,1),(80,-1)]⟩),
  (scl [44,16,7,-28], ⟨28, 1, [(7,-1),(16,1),(44,1)]⟩),
  (scl [61,81,29,21,7,-140], ⟨140, 1, [(7,1),(21,1),(29,1),(61,-1),(81,1)]⟩),
  (scl [-12,140,29,7], ⟨12, 1, [(7,-1),(29,-1),(140,1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [51,128,130,-61,21,7], ⟨61, 1, [(7,1),(21,-1),(51,-1),(128,2),(130,-1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [128,120,21,7,-130], ⟨130, 1, [(7,1),(21,1),(120,1),(128,1)]⟩),
  (scl [142,48,21], ⟨0, 0, [(21,1),(48,1),(142,-1)]⟩),
  (scl [65,55,21], ⟨0, 0, [(55,-1),(65,1)]⟩),
  (scl [69,55,21,19], ⟨0, 0, [(21,1),(55,-1),(69,-1)]⟩),
  (scl [40,31,19], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [127,68,129,40,21,19,7], ⟨0, 0, [(40,1),(68,1),(127,2),(129,-1)]⟩),
  (scl [72,127,129,40,19,7], ⟨0, 0, [(7,1),(19,1),(72,1),(127,1),(129,-1)]⟩),
  (scl [70,127,129,40,19,7], ⟨0, 0, [(7,1),(40,1),(70,1),(127,1),(129,-1)]⟩),
  (scl [70,78,40], ⟨0, 0, [(40,1),(70,1),(78,-1)]⟩),
  (scl [121,61,127,65,40,21,19,7], ⟨0, 0, [(21,-1),(40,1),(121,1)]⟩),
  (scl [61,127,65,122,40,21,19,7], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (scl [125,127,40,21], ⟨0, 0, [(21,-2),(40,1),(125,-2),(127,1)]⟩),
  (scl [121,61,127,69,40,21,7], ⟨0, 0, [(21,-1),(69,-1),(121,1)]⟩),
  (scl [127,69,122,40,21,7], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (scl [71,127,129,40,7], ⟨0, 0, [(40,1),(71,1),(127,2),(129,-1)]⟩),
  (scl [71,57,21,19], ⟨0, 0, [(57,1),(71,-1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [72,61,40,23,19,7], ⟨0, 0, [(23,-1),(40,1),(61,-1),(72,1)]⟩),
  (scl [71,61,40,23,7], ⟨0, 0, [(23,-1),(40,1),(61,-1),(71,1)]⟩),
  (scl [70,62,48,23,21,19,7], ⟨0, 0, [(19,-1),(21,1),(48,1),(62,2),(70,-2)]⟩),
  (scl [57,69,48,23,21,19,7], ⟨0, 0, [(7,-1),(23,1),(48,2),(57,1),(69,-1)]⟩),
  (scl [57,65,48,23,21,19,7], ⟨0, 0, [(7,-1),(23,1),(48,2),(57,1),(65,1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [59,78,48,40,23,21,7], ⟨0, 0, [(7,-1),(23,1),(40,1),(48,1),(59,1),(78,-1)]⟩),
  (scl [59,118,48,45,23,21,19,7], ⟨0, 0, [(19,1),(21,-1),(45,1),(59,-1),(118,-1)]⟩),
  (scl [116,59,48,45,23,21,19,7], ⟨0, 0, [(21,-1),(45,2),(59,-1),(116,1)]⟩),
  (scl [117,48,23,21,19], ⟨0, 0, [(21,-1),(23,1),(117,-1)]⟩),
  (scl [59,118,48,42,23,19,7], ⟨0, 0, [(23,1),(48,1),(118,-1)]⟩),
  (scl [116,59,48,42,23,21,19,7], ⟨0, 0, [(42,-1),(48,1),(59,-1),(116,1)]⟩),
  (scl [59,78,48,44,23,21,7], ⟨0, 0, [(7,-1),(23,1),(44,-1),(48,1),(59,1),(78,-1)]⟩),
  (scl [63,67,48,23,21,19,7], ⟨0, 0, [(19,1),(21,-1),(48,1),(63,2),(67,-2)]⟩),
  (scl [67,55,48,23,21,19,7], ⟨0, 0, [(7,-1),(21,1),(23,1),(48,1),(55,-1),(67,-1)]⟩),
  (scl [54,118,48,45,23,21,19,7], ⟨0, 0, [(23,1),(48,1),(118,-1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [116,54,48,45,23,21,19,7], ⟨0, 0, [(23,1),(48,2),(116,1)]⟩),
  (scl [62,67,48,23,21,19,7], ⟨0, 0, [(7,-1),(23,1),(48,2),(62,1),(67,-1)]⟩),
  (scl [53,48,45,23,21,7], ⟨0, 0, [(7,1),(21,-1),(23,-1),(45,1),(48,-1),(53,1)]⟩),
  (scl [61,78,48,23,21,7], ⟨0, 0, [(7,-1),(23,1),(48,1),(61,1),(78,-1)]⟩),
  (scl [54,78,48,44,23,21,19,7], ⟨0, 0, [(7,-1),(19,1),(23,1),(44,-1),(48,1),(54,-1),(78,-1)]⟩),
  (scl [54,118,48,42,23,19,7], ⟨0, 0, [(23,1),(48,1),(118,-1)]⟩),
  (scl [116,54,48,42,23,21,19,7], ⟨0, 0, [(23,1),(48,2),(116,1)]⟩),
  (scl [54,78,48,40,23,21,19,7], ⟨0, 0, [(7,-1),(23,1),(40,1),(48,1),(54,-1),(78,-1)]⟩),
  (scl [53,78,48,40,23,21,7], ⟨0, 0, [(7,-1),(23,1),(40,1),(48,1),(53,-1),(78,-1)]⟩),
  (scl [63,64,48,23,21,19,7], ⟨0, 0, [(7,-1),(23,1),(48,2),(63,1),(64,1)]⟩),
  (scl [62,64,48,23,21,19,7], ⟨0, 0, [(62,1),(64,1)]⟩),
  (scl [64,55,48,23,21,19,7], ⟨0, 0, [(7,-1),(23,1),(48,1),(55,-1),(64,1)]⟩),
  (scl [53,118,48,44,23,21,19,7], ⟨0, 0, [(23,1),(48,1),(118,-1)]⟩),
  (scl [116,53,48,44,23,21,19,7], ⟨0, 0, [(23,1),(48,2),(116,1)]⟩),
  (scl [53,48,42,23,7], ⟨0, 0, [(7,1),(23,-1),(42,-1),(48,-1),(53,1)]⟩),
  (scl [57,64,48,23,21,19,7], ⟨0, 0, [(7,-1),(23,1),(48,2),(57,1),(64,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [71,55,23,21,19,7], ⟨0, 0, [(7,-1),(19,1),(23,1),(55,-1),(71,-1)]⟩),
  (scl [59,102,48,33,19,7], ⟨0, 0, [(48,1),(102,1)]⟩),
  (scl [24,7,-38], ⟨38, 1, [(7,1),(24,-1)]⟩),
  (scl [-12,45,24,19,7], ⟨12, 1, [(7,-1),(19,1),(24,1),(45,1)]⟩),
  (scl [60,67,24,21,19,7,-45], ⟨45, 1, [(7,1),(19,-1),(21,1),(24,-1),(60,-1),(67,1)]⟩),
  (scl [92,48,21,7,-45], ⟨45, 1, [(7,-1),(21,1),(48,1),(92,1)]⟩),
  (scl [60,-67,42,24,19,7], ⟨67, 1, [(7,-1),(19,1),(24,1),(42,-1),(60,1)]⟩),
  (scl [54,102,48,33,19,7], ⟨0, 0, [(48,1),(102,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [49,36,21], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [128,7,-129], ⟨129, 1, [(7,1),(128,1)]⟩),
  (scl [128,-54,49,33,19], ⟨54, 1, [(19,2),(33,1),(49,1),(128,-1)]⟩),
  (scl [128,130,33,19,7,-41], ⟨41, 1, [(7,1),(19,1),(33,1),(128,1),(130,-1)]⟩),
  (scl [97,49,21,19,7,-128], ⟨128, 1, [(7,-1),(19,2),(21,1),(49,1),(97,1)]⟩),
  (scl [124,49,40,21,19,7], ⟨0, 0, [(21,-1),(40,1),(124,-1)]⟩),
  (scl [128,40,21,7,123], ⟨0, 0, [(21,-1),(40,1),(123,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [121,128,49,40,32,21,19,7], ⟨0, 0, [(21,-1),(32,1),(40,1),(121,1)]⟩),
  (scl [122,128,49,40,32,21,19,7], ⟨0, 0, [(21,-1),(32,1),(40,1),(122,-1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩),
  (scl [54,38,19], ⟨0, 0, [(19,-1),(38,1),(54,1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [37,26,21], ⟨0, 0, [(21,1),(26,-1),(37,-1)]⟩),
  (scl [74,51,19], ⟨0, 0, [(19,-1),(51,1),(74,1)]⟩),
  (scl [51,126,40], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [75,54,125], ⟨0, 0, [(54,1),(75,1),(125,-1)]⟩),
  (scl [75,54,124,127,28], ⟨0, 0, [(54,1),(75,1),(124,-1)]⟩),
  (scl [127,102,50,28], ⟨0, 0, [(50,-1),(102,1)]⟩),
  (scl [74,127,68,16], ⟨0, 0, [(68,1),(74,1)]⟩),
  (scl [126,127,50,16], ⟨0, 0, [(16,-1),(50,1),(126,1)]⟩),
  (scl [127,66,50,49,16,7,-138], ⟨138, 1, [(7,1),(16,1),(49,-1),(50,1),(66,-1),(127,2)]⟩),
  (scl [75,105,-70,16,7], ⟨70, 1, [(7,1),(16,-1),(75,1),(105,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [103,50,7], ⟨0, 0, [(7,1),(50,-1),(103,-1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [142,48,19], ⟨0, 0, [(19,1),(48,1),(142,-1)]⟩),
  (scl [60,105,97,33], ⟨0, 0, [(33,1),(60,1),(97,-1),(105,1)]⟩),
  (scl [75,79,127,49], ⟨0, 0, [(75,1),(79,1)]⟩),
  (scl [51,91,-66,7], ⟨66, 1, [(7,1),(51,-1),(91,-1)]⟩),
  (scl [19,6], ⟨0, 0, [(6,-1),(19,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [77,53,65,40,37,19], ⟨0, 0, [(40,1),(65,-1),(77,-1)]⟩),
  (scl [71,53,37], ⟨0, 0, [(37,1),(53,1),(71,1)]⟩),
  (scl [77,53,69,40,37,19], ⟨0, 0, [(19,-1),(40,1),(69,1),(77,-1)]⟩),
  (scl [53,66,47,37], ⟨0, 0, [(37,1),(47,1),(53,1),(66,-1)]⟩),
  (scl [70,77,53,40,37,19], ⟨0, 0, [(37,1),(40,1),(53,1),(70,2),(77,-1)]⟩),
  (scl [53,67,47,37], ⟨0, 0, [(37,1),(47,1),(53,1),(67,1)]⟩),
  (scl [77,54,40,37], ⟨0, 0, [(40,1),(54,-1),(77,-1)]⟩),
  (scl [77,63,40], ⟨0, 0, [(40,1),(63,1),(77,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [77,59,40,19], ⟨0, 0, [(19,-1),(40,1),(59,1),(77,-1)]⟩),
  (scl [77,56,47,40,19], ⟨0, 0, [(19,-1),(40,1),(56,1),(77,-2)]⟩),
  (scl [77,57,47,40,19], ⟨0, 0, [(19,-1),(40,1),(57,1),(77,-2)]⟩),
  (scl [77,62,40,19], ⟨0, 0, [(19,-1),(40,1),(62,1),(77,-1)]⟩),
  (scl [60,77,40], ⟨0, 0, [(40,1),(60,1),(77,-1)]⟩),
  (scl [77,55,47,40,37,19], ⟨0, 0, [(40,1),(55,-1),(77,-1)]⟩),
  (scl [23,7,-37], ⟨37, 1, [(7,1),(23,-1)]⟩),
  (scl [105,47,44,33,29,19], ⟨0, 0, [(19,-1),(29,1),(47,1),(105,1)]⟩),
  (scl [69,45,19], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [62,67,47,45,33,19], ⟨0, 0, [(33,1),(45,1),(47,-1),(62,1),(67,-1)]⟩),
  (scl [108,151,16,194], ⟨0, 0, [(108,-1),(151,2),(194,-1)]⟩),
  (scl [127,113,151,19], ⟨0, 0, [(19,-5),(113,-5),(127,-1),(151,1)]⟩),
  (scl [107,151,16,194], ⟨0, 0, [(107,1),(151,2),(194,-1)]⟩),
  (scl [127,109,151,16,194], ⟨0, 0, [(109,-1),(127,-1),(151,2),(194,-1)]⟩),
  (scl [111,151,139,16,7,194], ⟨0, 0, [(7,1),(16,-1),(111,1),(139,1),(151,-2),(194,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [110,151,139,16,194], ⟨0, 0, [(16,-1),(110,1),(139,1),(151,-2),(194,1)]⟩),
  (scl [127,168,151,19,16,123], ⟨0, 0, [(123,-1),(127,-1),(151,2),(168,-1)]⟩),
  (scl [122,168,151,19,16], ⟨0, 0, [(122,-1),(151,2),(168,-1)]⟩),
  (scl [121,168,151,19,16], ⟨0, 0, [(121,1),(151,2),(168,-1)]⟩),
  (scl [70,77,16], ⟨0, 0, [(70,1),(77,-1)]⟩),
  (scl [70,62,29,19,7], ⟨0, 0, [(7,1),(19,-1),(29,1),(62,1),(70,-1)]⟩),
  (scl [70,51,55,29,7], ⟨0, 0, [(7,1),(29,1),(51,-1),(55,-1),(70,-1)]⟩),
  (scl [62,51,66,45,23,16,7], ⟨0, 0, [(7,-1),(23,1),(45,1),(51,1),(62,1),(66,1)]⟩),
  (scl [72,62,45,23,16,7], ⟨0, 0, [(7,-1),(23,1),(45,1),(62,1),(72,-1)]⟩),
  (scl [72,76,51,45,19], ⟨0, 0, [(45,1),(51,-1),(72,-1),(76,1)]⟩),
  (scl [63,69,23,19,7], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [51,56,69,23,19,7], ⟨0, 0, [(56,1),(69,-1)]⟩),
  (scl [62,69,23,7], ⟨0, 0, [(62,1),(69,-1)]⟩),
  (scl [62,65,23,19,7], ⟨0, 0, [(19,-1),(62,1),(65,1)]⟩),
  (scl [70,75,62,51,23,19,16,7], ⟨0, 0, [(16,1),(19,-1),(51,1),(62,1),(75,-1)]⟩),
  (scl [77,62,23,19,16,7], ⟨0, 0, [(16,1),(19,-1),(62,1),(77,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [77,61,51,105,23,19,7], ⟨0, 0, [(7,1),(19,-1),(51,1),(77,-1),(105,-1)]⟩),
  (scl [70,19,16,7,-129], ⟨129, 1, [(7,1),(16,1),(19,1),(70,1)]⟩),
  (scl [70,61,23,19,16,7,-28], ⟨28, 2, [(7,-1),(16,1),(19,1),(23,-1),(61,-1),(70,1)]⟩),
  (scl [51,105,45,19,16,7], ⟨0, 0, [(7,-1),(19,1),(45,1),(51,-1),(105,1)]⟩),
  (scl [72,56,23,7], ⟨0, 0, [(7,-1),(23,1),(56,1),(72,-1)]⟩),
  (scl [117,19,-107], ⟨107, 1, [(19,1),(117,-1)]⟩),
  (scl [127,150,50,19,-168], ⟨168, 1, [(19,1),(50,1),(127,1),(150,1)]⟩),
  (scl [61,51,69,122,40,23,7], ⟨0, 0, [(40,1),(51,1),(122,-1)]⟩),
  (scl [61,51,124,69,40,7], ⟨0, 0, [(40,1),(51,1),(124,-1)]⟩),
  (scl [121,61,51,69,40,23,7], ⟨0, 0, [(40,1),(51,1),(121,1)]⟩),
  (scl [61,51,125,69,40], ⟨0, 0, [(40,1),(51,1),(125,-1)]⟩),
  (scl [51,69,40,23,123], ⟨0, 0, [(40,1),(51,1),(123,-1)]⟩),
  (scl [51,53,69,122,40,23,7], ⟨0, 0, [(40,1),(51,1),(122,-1)]⟩),
  (scl [51,53,124,69,40,7], ⟨0, 0, [(40,1),(51,1),(124,-1)]⟩),
  (scl [121,51,53,69,40,23,7], ⟨0, 0, [(40,1),(51,1),(121,1)]⟩),
  (scl [51,53,125,69,40], ⟨0, 0, [(51,1),(69,-1),(125,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [57,51,69,23,19,7], ⟨0, 0, [(57,1),(69,-1)]⟩),
  (scl [51,69,55,23,19,7], ⟨0, 0, [(19,1),(55,-1),(69,-1)]⟩),
  (scl [51,65,55,23,7], ⟨0, 0, [(55,-1),(65,1)]⟩),
  (scl [70,75,51,40], ⟨0, 0, [(40,1),(51,1),(70,1),(75,-1)]⟩),
  (scl [72,75,51,55,40,23,7], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [51,78,55,40,23,7], ⟨0, 0, [(40,1),(55,-1),(78,-1)]⟩),
  (scl [62,78,40,23,19,7], ⟨0, 0, [(19,-1),(40,1),(62,1),(78,-1)]⟩),
  (scl [59,78,40,23,19,7], ⟨0, 0, [(19,-1),(40,1),(59,1),(78,-1)]⟩),
  (scl [63,78,40,23,7], ⟨0, 0, [(40,1),(63,1),(78,-1)]⟩),
  (scl [72,75,62,51,40,23,19,7], ⟨0, 0, [(40,1),(51,1),(72,1),(75,-1)]⟩),
  (scl [62,51,66,23,19,7], ⟨0, 0, [(19,-1),(51,1),(62,1),(66,1)]⟩),
  (scl [71,57,51,23,19,7], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [57,51,65,23,7], ⟨0, 0, [(57,1),(65,1)]⟩),
  (scl [75,51,59,40,23,19,7], ⟨0, 0, [(19,-1),(40,1),(51,1),(59,1),(75,-1)]⟩),
  (scl [61,51,67,40,23,19,7], ⟨0, 0, [(23,-1),(40,1),(51,-1),(61,-1),(67,1)]⟩),
  (scl [61,51,68,40,23,19,7], ⟨0, 0, [(23,-1),(40,1),(61,-1),(68,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [61,51,65,40,19,7,123], ⟨0, 0, [(40,1),(51,1),(123,-1)]⟩),
  (scl [61,51,65,122,40,23,19,7], ⟨0, 0, [(40,1),(51,1),(122,-1)]⟩),
  (scl [61,51,124,65,40,19,7], ⟨0, 0, [(40,1),(51,1),(124,-1)]⟩),
  (scl [121,61,51,65,40,23,19,7], ⟨0, 0, [(40,1),(51,1),(121,1)]⟩),
  (scl [61,51,125,65,40,19], ⟨0, 0, [(40,1),(51,1),(125,-1)]⟩),
  (scl [61,51,66,40,23,19,7], ⟨0, 0, [(7,1),(23,-1),(40,1),(51,-1),(61,-1),(66,-1)]⟩),
  (scl [51,53,68,23,19,7], ⟨0, 0, [(23,-1),(53,1),(68,1)]⟩),
  (scl [51,53,65,40,19,7,123], ⟨0, 0, [(40,1),(51,1),(123,-1)]⟩),
  (scl [51,53,65,122,40,23,19,7], ⟨0, 0, [(40,1),(51,1),(122,-1)]⟩),
  (scl [51,53,124,65,40,19,7], ⟨0, 0, [(40,1),(51,1),(124,-1)]⟩),
  (scl [121,51,53,65,40,23,19,7], ⟨0, 0, [(40,1),(51,1),(121,1)]⟩),
  (scl [51,53,125,65,40,19], ⟨0, 0, [(40,1),(51,1),(125,-1)]⟩),
  (scl [63,78,45,23,19,7], ⟨0, 0, [(7,-1),(23,1),(45,1),(63,1),(78,-1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [51,26,19], ⟨0, 0, [(19,1),(26,-1),(51,-1)]⟩),
  (scl [75,63,47,44,37,19], ⟨0, 0, [(19,1),(47,-1),(63,1),(75,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [72,75,62,47,44,37,19], ⟨0, 0, [(19,1),(47,-1),(72,1),(75,-1)]⟩),
  (scl [70,62,81,47,44,37,19], ⟨0, 0, [(19,1),(37,-1),(47,-1),(62,1),(81,-1)]⟩),
  (scl [70,61,44,37,19,7,-28], ⟨28, 1, [(7,-1),(19,1),(37,1),(44,-1),(61,-1),(70,1)]⟩),
  (scl [61,105,-70,47,44,37,7], ⟨70, 1, [(7,1),(37,-1),(44,1),(47,-1),(61,1),(105,-1)]⟩),
  (scl [63,78,44,37], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [59,-85,47,37,7], ⟨85, 1, [(7,1),(37,-1),(47,-1),(59,1)]⟩),
  (scl [75,59,47,44,37,7,-28], ⟨28, 1, [(7,-1),(37,1),(44,1),(47,1),(59,-1),(75,1)]⟩),
  (scl [105,59,-75,47,44,37,19,7], ⟨75, 1, [(7,1),(19,1),(37,-1),(44,-1),(47,-2),(59,1),(105,-1)]⟩),
  (scl [53,81,47,44,37,19], ⟨0, 0, [(19,-1),(37,1),(44,1),(47,1),(53,1),(81,1)]⟩),
  (scl [70,54,-12], ⟨12, 1, [(54,1),(70,1)]⟩),
  (scl [54,105,-70,47,37,19,7], ⟨70, 1, [(7,1),(19,1),(37,-1),(47,-1),(54,-1),(105,-1)]⟩),
  (scl [77,63,44,37], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [72,77,62,44,37,19], ⟨0, 0, [(72,1),(77,-1)]⟩),
  (scl [77,56,47,44,37,19], ⟨0, 0, [(56,1),(77,-1)]⟩),
  (scl [60,77,44,37], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [70,142,19], ⟨0, 0, [(19,1),(70,1),(142,-1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [61,81,47,29,19], ⟨0, 0, [(19,-1),(29,1),(47,1),(61,-1),(81,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [51,35,19], ⟨0, 0, [(19,1),(35,-1),(51,-1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [78,55,33,21], ⟨0, 0, [(33,1),(55,-1),(78,-1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [105,50,7], ⟨0, 0, [(7,-1),(50,1),(105,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,1)]⟩),
  (scl [102,97,49], ⟨0, 0, [(97,1),(102,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-17],[166,168]),
  (scl [-22],[164,169]),
  (scl [-28,127],[164,170]),
  (scl [-51,-21,28],[164,171]),
  (scl [-49,28],[166,164,172]),
  (scl [-46],[166,174]),
  (scl [101],[166,164,175]),
  (scl [-16,92],[164,176]),
  (scl [-34,24],[166,164,177]),
  (scl [-38,24],[164,179]),
  (scl [-127,-42,-21],[166,180]),
  (scl [-14],[166,181]),
  (scl [-50,-48],[166,182]),
  (scl [-37,-30],[164,191]),
  (scl [-44,-29,-13],[164,192]),
  (scl [-15],[166,193]),
  (scl [-18],[166,194]),
  (scl [-2],[164,195]),
  (scl [-104,-81],[164,201]),
  (scl [-81,-48,-45,-16],[163,203]),
  (scl [-75,-95],[164,204]),
  (scl [-80,-42,-16],[166,209]),
  (scl [-72,-140,-16,152],[166,164,211]),
  (scl [-77,-140],[166,212]),
  (scl [-138,139],[164,213]),
  (scl [-78,71,-16],[166,214]),
  (scl [-80,-67,-16],[166,215]),
  (scl [-80,96],[166,164,218])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-79,95],[166,164,219]),
  (scl [-66,85],[164,220]),
  (scl [-58,-29],[164,221]),
  (scl [-53,-25],[164,223]),
  (scl [-53,-24],[164,224]),
  (scl [-59,-24],[164,225]),
  (scl [-58,-24],[164,226]),
  (scl [-56,-68,-24],[164,227]),
  (scl [-60,-72,-24],[164,228]),
  (scl [-60,-25],[164,229]),
  (scl [-37,-25],[164,232]),
  (scl [-80,-127,-50,129],[164,234]),
  (scl [-80,-50],[163,235]),
  (scl [-77,-16,89],[164,236]),
  (scl [-51,-127,-85,70],[164,242]),
  (scl [74,-96],[164,243]),
  (scl [-45,-25],[164,244]),
  (scl [-52,-23],[164,245]),
  (scl [-58,-23],[164,246]),
  (scl [-44,-24],[164,248]),
  (scl [-52,-24],[164,249]),
  (scl [-71,-61,-105,-81,-13],[164,268]),
  (scl [-81,-103],[164,269]),
  (scl [-60,-78,-23],[164,270]),
  (scl [-57,-66,-23],[164,283]),
  (scl [-3],[164,290]),
  (scl [-4],[164,291]),
  (scl [-44,-26],[164,297])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-40,-34],[166,307]),
  (scl [-44,-34],[166,310]),
  (scl [-44,41],[166,312]),
  (scl [-49,-37,-28,-21,110],[166,313]),
  (scl [-49,-44,16],[166,314]),
  (scl [44,-41],[166,315]),
  (scl [-44,-25],[166,317]),
  (scl [-40,-25],[166,318]),
  (scl [-47,-21,127],[166,321]),
  (scl [-65,-44],[166,322]),
  (scl [-66,-44,-21],[163,166,323]),
  (scl [-72,-53,-37],[166,324]),
  (scl [-51,-54,-47,-37,-16],[163,335]),
  (scl [-51,-33,-21,-16],[165,338]),
  (scl [-61,59,-49,-16],[166,345]),
  (scl [-49,-33,-16],[165,166,346]),
  (scl [-41,-16,127],[166,347]),
  (scl [-68,-81,-16],[166,349]),
  (scl [-81,-102,-41,-28,-16],[166,350]),
  (scl [-81,-86,-16],[812,351]),
  (scl [-57,-81,-16],[166,352]),
  (scl [-81,-102,-41,-16],[166,355]),
  (scl [-42,-21,-16,140],[166,359]),
  (scl [-71,-116,-51,-13],[164,383]),
  (scl [-71,-51,-117,-13],[164,384]),
  (scl [-71,-51,-127,-118,-13],[164,385]),
  (scl [-62,-13],[163,391]),
  (scl [-76,-56,-23],[164,393])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-60,72,-23],[164,394]),
  (scl [-51,-103],[164,395]),
  (scl [-45,-37,-13],[166,397]),
  (scl [-54,-13,142],[166,398]),
  (scl [-142,159],[164,402]),
  (scl [-176,-141,-47,175],[166,403]),
  (scl [-176,157],[166,404]),
  (scl [-91,-142,-37,176],[164,405]),
  (scl [-51,-42],[166,406]),
  (scl [-43,-37,-13],[166,407]),
  (scl [-56,-102,-13],[164,424]),
  (scl [-71,-127,-13,178],[164,425]),
  (scl [-81,-102,-141],[164,429]),
  (scl [-116,-141,-37,-21],[164,433]),
  (scl [-97,-55,-44,-23,-13],[164,434]),
  (scl [-127,-45],[166,435]),
  (scl [-45,-30],[166,164,436]),
  (scl [-35,-23],[166,164,437]),
  (scl [-72,-61,-13],[166,439]),
  (scl [-70,-30],[166,164,440]),
  (scl [-70,-25],[164,441]),
  (scl [-58,-25],[166,164,442]),
  (scl [-58,-30],[164,443]),
  (scl [-105,-141,-47],[166,164,446]),
  (scl [-56,-78,-23],[164,449]),
  (scl [-60,-127,-81,-42,-34],[166,453]),
  (scl [-60,-79,-42,-34],[166,454]),
  (scl [-61,-51,-68,-34],[166,455])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-74,-68,-23,-13],[164,456]),
  (scl [-70,-61,-105,-42,-34],[164,457]),
  (scl [-60,-78,-45,-29,-13],[166,164,458]),
  (scl [-51,-102],[164,460]),
  (scl [-48,-26],[164,469]),
  (scl [-5],[164,474]),
  (scl [-58,-45,-13],[166,475]),
  (scl [-72,-75,-34,-21,-13],[166,491]),
  (scl [-66,-78,-34,-21],[166,492]),
  (scl [-71,-78,-13],[166,494]),
  (scl [-67,-78,-34,-21,-13],[166,496]),
  (scl [-51,-97,-34,-13,-178],[166,497]),
  (scl [-89,-34],[164,498]),
  (scl [-61,-78,-13],[166,499]),
  (scl [-70,-78,-34],[166,501]),
  (scl [-70,-76,-61,-51,-34,-13],[166,502]),
  (scl [-79,-66],[166,504]),
  (scl [-80,-66],[166,505]),
  (scl [-44,-36],[166,506]),
  (scl [-60,-80,-21,-13],[166,507]),
  (scl [-77,-127],[166,508]),
  (scl [-73],[166,509]),
  (scl [-127,-13,34],[166,510]),
  (scl [-42,-30,-21],[166,164,514]),
  (scl [-42,-25,-21],[164,515]),
  (scl [-42,-37,-21,-13],[166,516]),
  (scl [-48,-31,-21],[164,517]),
  (scl [-81,97],[166,164,518])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-48,-45,-33,-29,-21],[164,519]),
  (scl [-48,-42,-33,-29],[164,520]),
  (scl [-105,-48,-29],[165,166,521]),
  (scl [-150,149],[166,522]),
  (scl [-120,-48,-37],[166,523]),
  (scl [-112,-139],[166,164,524]),
  (scl [-52,-115,-139],[166,526]),
  (scl [-53,-115,-139,-16],[166,527]),
  (scl [-58,-115,-139],[166,528]),
  (scl [-127,-104,80],[164,530]),
  (scl [-127,49],[166,531]),
  (scl [-30,39],[166,164,532]),
  (scl [-35,-21,25],[164,533]),
  (scl [-110,-21],[165,166,164,534]),
  (scl [-114],[166,164,535]),
  (scl [-111,-120],[166,536]),
  (scl [-29,-16,34],[166,164,537]),
  (scl [-152,153],[164,538]),
  (scl [-120,-42,-23,-16],[164,539]),
  (scl [-119,-21],[164,540]),
  (scl [-49,-38,-16],[166,543]),
  (scl [-53,-39],[166,545]),
  (scl [-56,-30,-21],[163,166,164,546]),
  (scl [-75,-21,129],[166,164,547]),
  (scl [-30,-21,35],[166,164,548]),
  (scl [-39,30],[166,164,549]),
  (scl [-25,39],[164,550]),
  (scl [-104,-86,-16],[166,551])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-71,-16],[163,556]),
  (scl [-72,-127,-16,139],[166,559]),
  (scl [-72,-127,-28,-16,138],[166,560]),
  (scl [-72,-127,-115,60],[166,561]),
  (scl [-127,-67,-28,-21,-16,138],[166,567]),
  (scl [-127,-67,-135,55,-28,-21,-16],[166,568]),
  (scl [-62,-127,55,-21],[166,569]),
  (scl [-59,-67,-118,-28,-21,-16],[166,571]),
  (scl [-116,-127,-59,-67,-28,-21,-16],[166,572]),
  (scl [-127,-138,54,-32,-28,-16],[166,576]),
  (scl [-127,-138,67,-28,-21,-16],[166,577]),
  (scl [-127,-138,-32,-21,-16,148],[166,578]),
  (scl [-127,-58,-111,-138,-28,-21],[166,579]),
  (scl [-116,-127,-32,-21],[164,583]),
  (scl [86,-55,-37],[164,584]),
  (scl [-78,60,-24],[164,586]),
  (scl [-139,138],[164,592]),
  (scl [-44,-16,28],[164,594]),
  (scl [-61,-81,-29,-21,140],[164,595]),
  (scl [-140,-29],[165,164,596]),
  (scl [-51,-128,-130,61,-21],[164,598]),
  (scl [-128,-120,-21,130],[164,599]),
  (scl [-69,-55,-21],[166,602]),
  (scl [-40,-31],[166,603]),
  (scl [-127,-68,-129,-40,-21],[166,164,604]),
  (scl [-72,-127,-129,-40],[166,164,605]),
  (scl [-70,-127,-129,-40],[166,164,606]),
  (scl [-121,-61,-127,-65,-40,-21],[166,164,608])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-61,-127,-65,-122,-40,-21],[166,164,609]),
  (scl [-121,-61,-127,-69,-40,-21],[164,611]),
  (scl [-127,-69,-122,-40,-21],[164,612]),
  (scl [-71,-127,-129,-40],[164,613]),
  (scl [-71,-57,-21],[166,614]),
  (scl [-72,-61,-40,-23],[166,164,615]),
  (scl [-71,-61,-40,-23],[164,616]),
  (scl [-70,-62,-48,-23,-21],[166,164,617]),
  (scl [-57,-69,-48,-23,-21],[166,164,618]),
  (scl [-57,-65,-48,-23,-21],[166,164,619]),
  (scl [-59,-78,-48,-40,-23,-21],[164,621]),
  (scl [-59,-118,-48,-45,-23,-21],[166,164,622]),
  (scl [-116,-59,-48,-45,-23,-21],[166,164,623]),
  (scl [-117,-48,-23,-21],[166,624]),
  (scl [-59,-118,-48,-42,-23],[166,164,625]),
  (scl [-116,-59,-48,-42,-23,-21],[166,164,626]),
  (scl [-59,-78,-48,-44,-23,-21],[164,627]),
  (scl [-63,-67,-48,-23,-21],[166,164,628]),
  (scl [-67,-55,-48,-23,-21],[166,164,629]),
  (scl [-54,-118,-48,-45,-23,-21],[166,164,630]),
  (scl [-116,-54,-48,-45,-23,-21],[166,164,631]),
  (scl [-62,-67,-48,-23,-21],[166,164,632]),
  (scl [-53,-48,-45,-23,-21],[164,633]),
  (scl [-61,-78,-48,-23,-21],[164,634]),
  (scl [-54,-78,-48,-44,-23,-21],[166,164,635]),
  (scl [-54,-118,-48,-42,-23],[166,164,636]),
  (scl [-116,-54,-48,-42,-23,-21],[166,164,637]),
  (scl [-54,-78,-48,-40,-23,-21],[166,164,638])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-53,-78,-48,-40,-23,-21],[164,639]),
  (scl [-63,-64,-48,-23,-21],[166,164,640]),
  (scl [-62,-64,-48,-23,-21],[166,164,641]),
  (scl [-64,-55,-48,-23,-21],[166,164,642]),
  (scl [-53,-118,-48,-44,-23,-21],[166,164,643]),
  (scl [-116,-53,-48,-44,-23,-21],[166,164,644]),
  (scl [-53,-48,-42,-23],[164,645]),
  (scl [-57,-64,-48,-23,-21],[166,164,646]),
  (scl [-71,-55,-23,-21],[166,164,647]),
  (scl [-59,-102,-48,-33],[166,164,648]),
  (scl [-24,38],[164,649]),
  (scl [-45,-24],[165,166,164,650]),
  (scl [-60,-67,-24,-21,45],[166,164,651]),
  (scl [-92,-48,-21,45],[164,652]),
  (scl [-60,67,-42,-24],[166,164,653]),
  (scl [-54,-102,-48,-33],[166,164,654]),
  (scl [-128,129],[164,657]),
  (scl [-128,54,-49,-33],[166,658]),
  (scl [-128,-130,-33,41],[166,164,659]),
  (scl [-97,-49,-21,128],[166,164,660]),
  (scl [-124,-49,-40,-21],[166,164,661]),
  (scl [-128,-40,-21,-123],[164,662]),
  (scl [-121,-128,-49,-40,-32,-21],[166,164,663]),
  (scl [-122,-128,-49,-40,-32,-21],[166,164,664]),
  (scl [-54,-38],[166,666]),
  (scl [-74,-51],[166,669]),
  (scl [-127,-66,-50,-49,-16,138],[164,677]),
  (scl [-75,-105,70,-16],[164,678])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-103,-50],[164,679]),
  (scl [-142,-48],[166,681]),
  (scl [-51,-91,66],[164,684]),
  (scl [-6],[166,685]),
  (scl [223],[1061,163,823,859,860,923,3]),
  (scl [-77,-53,-65,-40,-37],[166,687]),
  (scl [-77,-53,-69,-40,-37],[166,689]),
  (scl [-70,-77,-53,-40,-37],[166,691]),
  (scl [-77,-59,-40],[166,695]),
  (scl [-77,-56,-47,-40],[166,696]),
  (scl [-77,-57,-47,-40],[166,697]),
  (scl [-77,-62,-40],[166,698]),
  (scl [-77,-55,-47,-40,-37],[166,700]),
  (scl [-23,37],[164,701]),
  (scl [-105,-47,-44,-33,-29],[166,702]),
  (scl [-69,-45],[166,703]),
  (scl [-62,-67,-47,-45,-33],[166,705]),
  (scl [-127,-113,-151],[166,707]),
  (scl [-111,-151,-139,-16,-194],[164,710]),
  (scl [-127,-168,-151,-16,-123],[166,712]),
  (scl [-122,-168,-151,-16],[166,713]),
  (scl [-121,-168,-151,-16],[166,714]),
  (scl [-70,-62,-29],[166,164,716]),
  (scl [-70,-51,-55,-29],[164,717]),
  (scl [-62,-51,-66,-45,-23,-16],[164,718]),
  (scl [-72,-62,-45,-23,-16],[164,719]),
  (scl [-72,-76,-51,-45],[166,720]),
  (scl [-63,-69,-23],[166,164,721])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-51,-56,-69,-23],[166,164,722]),
  (scl [-62,-69,-23],[164,723]),
  (scl [-62,-65,-23],[166,164,724]),
  (scl [-70,-75,-62,-51,-23,-16],[166,164,725]),
  (scl [-77,-62,-23,-16],[166,164,726]),
  (scl [-77,-61,-51,-105,-23],[166,164,727]),
  (scl [-70,-16,129],[166,164,728]),
  (scl [-70,-61,-23,-16,28],[166,164,729]),
  (scl [-51,-105,-45,-16],[166,164,730]),
  (scl [-72,-56,-23],[164,731]),
  (scl [-117,107],[166,732]),
  (scl [-127,-150,-50,168],[166,733]),
  (scl [-61,-51,-69,-122,-40,-23],[164,734]),
  (scl [-61,-51,-124,-69,-40],[164,735]),
  (scl [-121,-61,-51,-69,-40,-23],[164,736]),
  (scl [-51,-53,-69,-122,-40,-23],[164,739]),
  (scl [-51,-53,-124,-69,-40],[164,740]),
  (scl [-121,-51,-53,-69,-40,-23],[164,741]),
  (scl [-57,-51,-69,-23],[166,164,743]),
  (scl [-51,-69,-55,-23],[166,164,744]),
  (scl [-51,-65,-55,-23],[164,745]),
  (scl [-72,-75,-51,-55,-40,-23],[164,747]),
  (scl [-51,-78,-55,-40,-23],[164,748]),
  (scl [-62,-78,-40,-23],[166,164,749]),
  (scl [-59,-78,-40,-23],[166,164,750]),
  (scl [-63,-78,-40,-23],[164,751]),
  (scl [-72,-75,-62,-51,-40,-23],[166,164,752]),
  (scl [-62,-51,-66,-23],[166,164,753])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-71,-57,-51,-23],[166,164,754]),
  (scl [-57,-51,-65,-23],[164,755]),
  (scl [-75,-51,-59,-40,-23],[166,164,756]),
  (scl [-61,-51,-67,-40,-23],[166,164,757]),
  (scl [-61,-51,-68,-40,-23],[166,164,758]),
  (scl [-61,-51,-65,-40,-123],[166,164,759]),
  (scl [-61,-51,-65,-122,-40,-23],[166,164,760]),
  (scl [-61,-51,-124,-65,-40],[166,164,761]),
  (scl [-121,-61,-51,-65,-40,-23],[166,164,762]),
  (scl [-61,-51,-125,-65,-40],[166,763]),
  (scl [-61,-51,-66,-40,-23],[166,164,764]),
  (scl [-51,-53,-68,-23],[166,164,765]),
  (scl [-51,-53,-65,-40,-123],[166,164,766]),
  (scl [-51,-53,-65,-122,-40,-23],[166,164,767]),
  (scl [-51,-53,-124,-65,-40],[166,164,768]),
  (scl [-121,-51,-53,-65,-40,-23],[166,164,769]),
  (scl [-51,-53,-125,-65,-40],[166,770]),
  (scl [-63,-78,-45,-23],[166,164,771]),
  (scl [-51,-26],[166,773]),
  (scl [-75,-63,-47,-44,-37],[166,774]),
  (scl [-72,-75,-62,-47,-44,-37],[166,775]),
  (scl [-70,-62,-81,-47,-44,-37],[166,776]),
  (scl [-70,-61,-44,-37,28],[166,164,777]),
  (scl [-61,-105,70,-47,-44,-37],[164,778]),
  (scl [-59,85,-47,-37],[164,780]),
  (scl [-75,-59,-47,-44,-37,28],[164,781]),
  (scl [-105,-59,75,-47,-44,-37],[166,164,782]),
  (scl [-53,-81,-47,-44,-37],[166,783])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-70,-54],[165,784]),
  (scl [-54,-105,70,-47,-37],[166,164,785]),
  (scl [-72,-77,-62,-44,-37],[166,787]),
  (scl [-77,-56,-47,-44,-37],[166,788]),
  (scl [-70,-142],[166,790]),
  (scl [-61,-81,-47,-29],[166,791]),
  (scl [-51,-35],[166,793]),
  (scl [-105,-50],[164,801]),
  (scl [-16,-81,-127,-51],[974,241]),
  (scl [-21,233,237,-242,-243],[822,806,1062,821,817,165,190,483,11,809,222,898,411,808,15,905,956,1150,5,866,470,54,148,9,4,188]),
  (scl [-127,-13,231,21,233],[188,167,905,956,671,184,299,470,11,9,479]),
  (scl [-50,49,232],[811,818,197,10]),
  (scl [44,45,43,42,40,231],[867,9]),
  (scl [-44,23,30,27,26,28,-13,229],[807,971,972,365,820,590,7]),
  (scl [-226,233,237,-242,-243],[821,817,165,939,1062,1151,6,159,30,148,111,124,4,185,188,373,1152,808,372,810,264,1153,11,216,222,891,898,411,921,1055,1132,1148,795,410,15,824,239,16,381,389,971,1155,1154,892,686,772,286,8,14,115]),
  (scl [-51,231,-16,240,21,237],[173,216,222,891,898,411,921,671,15,808,878,824,991,9,16,1094]),
  (scl [233,237,-243,-242],[1062,165,817,821,806,822,1151,6,159,1156,5,167,4,96,73,1157,11,846,237,1058,1149,1153,15,810,597,824,880,16]),
  (scl [-74,42,-81,44,231,-16],[173,200,580,1154]),
  (scl [-75,42,-81,44,231,40],[285,286,1154]),
  (scl [42,236,-81,44,-21,231,-16],[939,239,974,831,173,1159,849,553,1160,847,14]),
  (scl [236,-81,44,-21,231,-16],[939,239,974,831,1161,208,884,680,14,829]),
  (scl [-81,127,-21,231,-16,-233],[165,817,821,1062,811,808,991,810,870,167,4,813,1162,97,10,825,1043]),
  (scl [127,-21,231,-16,-233,237],[483,173,808,991,1163,15,827,833,585,849,1154,580]),
  (scl [-16,237,-242,-243],[821,817,165,1062,1158,167,4,96,79,6,483,1164,360,554,1150,15]),
  (scl [-80,-21,232],[811,833,360,849,870,544,620,10]),
  (scl [-48,-21,-13,231],[188,298,417,423,303,412,1154]),
  (scl [49,48,-21,232],[811,956,10,870]),
  (scl [237,-242,-243],[165,817,821,1062,806,822,1158,1165,5,51,148,130,153,4,6,188,1167,1168,296,299,308,866,1154])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-237,-242,-243],[806,822,165,817,821,1062,104,158,4,5,167]),
  (scl [-242,-243],[1169,1170]),
  (scl [-32,-28,-21,242],[808,554,965,336,341,342,987,18]),
  (scl [139,68,235,66,69,65,-28,-21,-16],[808,974,574,1092,588,830,975,978,13]),
  (scl [-111,54,61,59,60,-138,55,234,-28,-21,-16],[808,554,984,260,392,253,980,986,570,573,12]),
  (scl [59,-139,55,241,234,-49,-21,-16],[960,990,810,808,984,979,525,554,564,552,566,260,565,563,392,253,951,980,597,357,959,876,334,1174,17,952,953,954,12]),
  (scl [-49,-21,-16,-237,242],[165,817,821,1062,939,960,965,959,974,831,167,4,810,309,865,327,464,544,656,597,333,343,877,966,808,574,867,554,969,276,872,1172,8,90,91,92,93,14,207,667,1173,951,990,984,563,564,565,566,552,1096,1175,981,557,982,17,18,961]),
  (scl [-48,-21,-16,-237,242],[165,817,821,1062,939,807,1176,956,808,965,959,190,974,831,167,4,588,813,196,202,459,922,944,620,1043,800,11,206,884,374,512,513,941,942,541,587,1041,99,100,89,14,7,207,210,1071,964,1015,13,339,828,963,555,581,18]),
  (scl [-16,-237,-243],[821,817,165,1062,1171,167,4,87,6,190,1176,956,808,1177,809,1168,11,160]),
  (scl [-21,-13,233,231],[188,190,11,809,898,411,361,808,1154,905]),
  (scl [-45,36,35,34,38,230,-13],[373,185,255,892,8]),
  (scl [-226,-237,-243],[1062,165,817,821,53,157,147,156,4,185,188,373,1179,6,1152,111,124,161,808,372,810,264,1153,11,891,898,411,921,1132,1148,795,410,1180,1154,292,294,1155,8,389,370,16]),
  (scl [-237,-243],[806,822,1178,5,1181]),
  (scl [-72,59,61,60,55,234,58,57,-51,-13],[367,893,438,888,272,251,259,12]),
  (scl [59,56,63,60,55,-44,234,58,57,-13],[438,888,272,367,893,368,12]),
  (scl [-66,60,55,-44,234,-23,-37,57,-47,-51,-13],[362,266,835,427,493,369,1184,364,366,894,897,895,896,2]),
  (scl [-56,236,76,-51,-13],[939,1055,262,284,422,14]),
  (scl [-37,45,-47,28,-81,-51,-13,229,-228,-226],[807,1062,939,400,365,945,239,824,410,1132,1055,921,411,898,891,188,178,819,844,266,295,7,389,16,120,132,133,1154,362,904,399,1185,1060,369,1138,1186,1184,261,263,265,14]),
  (scl [-44,23,28,-51,-13,229],[410,1132,294,1155]),
  (scl [45,-47,38,28,-81,-51,-13,229,-228,-226],[1062,810,264,824,795,1148,921,411,898,891,373,188,185,1187,1071,1188,1154,120,112,16,8,381,971]),
  (scl [127,-81,-51,-13,232,229,-228,-226],[811,1062,939,239,795,1148,1055,196,808,372,810,264,10,1189,686,1180,772,286,115,14]),
  (scl [-51,-228,-226,-243],[1062,165,817,821,30,4,124,111,1182,1171,216,222,15,945,1190,956,671,376,1049,965,1046,378,379,377,18]),
  (scl [-228,16,-226,-243],[821,817,165,1062,1182,131,30,124,4,188,1191,11,846,237,478,479,1058,1149,1153,15,296,866,824,945,1154,803,120,16]),
  (scl [-48,76,-13,236,-233,-21,-226],[939,1062,438,888,272,423,459,600,620,800,1167,287,432,958,14,364,138,843,911,972,263,450,931,971,12,968]),
  (scl [-35,231,-13,-21],[188,302,303,412,414,1154]),
  (scl [-43,39,35,230,34,38,-13],[373,185,273,899,8]),
  (scl [-42,35,230,34,38,-13,-21],[970,971,373,185,301,943,8]),
  (scl [-78,60,55,67,-23,-44,234,235,-13,-21],[852,872,871,276,371,263,278,914,450,927,495,1184,13,364,1146])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-142,-37,-23,-44,-13,-21,242],[362,903,416,965,366,430,431,18]),
  (scl [-77,59,58,-37,60,55,67,-44,234,235,-13,-21],[872,871,276,371,261,401,422,1184,252,447,1006,13]),
  (scl [-57,68,70,67,66,65,69,235,64,-21],[426,1006,13]),
  (scl [-75,59,58,60,55,67,-44,234,235,-13,-21],[872,871,276,371,284,485,794,1200,1184,250,251,13]),
  (scl [-63,68,67,66,65,69,235,64],[250,251,804,13]),
  (scl [-44,35,230,229,234,235,-81,38,-13,28,236,-21,242],[939,970,971,945,239,810,264,373,371,185,276,861,864,871,872,413,591,1155,280,904,354,8,852,1197,1198,364,1199,1201,14,247,918,1202,1184,447,1200]),
  (scl [-81,51,-21,-226,-243],[165,817,821,1062,190,11,51,4,554,808,810,264,372,188,155,1171,239,1193,1168,162,149,135,136,137,1194,970,971,1195,1196,1203,1154,477,1180]),
  (scl [51,-21,-226,-243],[821,817,165,1062,483,190,1182,1171,11,554,51,808,4,810,185,188,371,373,372,264,1204,15,833,428,935,937,796,1166,849,162,149,135,136,137,231,247,476,680,970,1180,971,1195,8,1154,266,408,668,276,871,1155,918,1198,1202,364,1184,447,1200]),
  (scl [16,-226,-243],[821,817,165,1062,1182,1171,1192,6,483,959,965,1205,222,1148,795,809,15,970,808,1172,945,971,956,1049,865,470,1046,378,379,377,18,416,995,4,461,1048,38,1040,8,814]),
  (scl [-226,-243],[821,817,165,1062,1182,1206,167,4,30,6,483,1205,222,809,15,808,1150]),
  (scl [-127,-81,-21,-16],[974,554,241]),
  (scl [-81,-21,-243],[806,822,165,817,821,1062,190,1207,5,167,4,813,1182,1208,808,810,809,11,1164,95,1168,1043,825]),
  (scl [-21,-243],[806,822,165,817,821,1062,1207,5,167,4,1182,190,483,1209,15,222,360,1166,11,95,1164]),
  (scl [-243],[822,806,821,817,165,1062,1182,1207,5,167,4,1210,6,68,80,73,88,1157,11,846,237,1058,1149,1153,15,810,597,824,880,16]),
  (scl [-138,-50,-32,-75,-16,-127],[1211,676,956,810,575,983,529,1097,672,673,1077,1078,1079,19]),
  (scl [-16,-127,51,-81,-228],[821,817,165,1062,956,464,810,382,856,824,167,974,588,879,582,597,333,343,877,966,574,4,276,936,280,472,356,339,1092,1057,16,60,77,83,8,11,1212,976,1056,13]),
  (scl [233,-127,51,-81,21],[806,822,1062,821,817,165,6,1213,5,382,856,824,11,1149,16,29,120,4,1152]),
  (scl [-127,51,-81,21],[822,806,1062,821,817,165,939,945,856,239,824,6,905,938,956,382,810,299,418,1213,5,866,470,1214,24,126,127,129,118,4,16,188,371,363,380,940,9,466,448,503,915,989,14,230,390,794,855,908,919,13]),
  (scl [-75,44,232,231,40,49,-81],[811,459,1160,10,304]),
  (scl [-42,232,-13,49],[811,304,417,10]),
  (scl [-47,41,42,231,230,34,38,-13],[864,188,183,305,792,9,1180]),
  (scl [41,-105,232,231,230,229,38,-13,28],[811,807,810,1217,264,365,188,864,1218,10,298,420,423,948,9,186,907,850,375,906,7]),
  (scl [-105,232,231,230,229,38,-13,28],[811,810,264,373,185,1219,274,867,472,936,423,8,10,362,913]),
  (scl [-47,141,42,231,230,34,38,-13],[373,185,305,792,1218,274,867,8,362]),
  (scl [-13,-233,127,-81,-228],[822,806,1062,811,939,807,808,810,856,239,824,167,188,272,888,438,372,365,264,5,125,127,129,108,114,118,121,1217,1220,16,900,902,1221,10,298,420,423,459,620,1059,800,186,287,432,907,472,364,14,864,263,450,931,9,850,375,906,924,7,12,920]),
  (scl [-48,75,78,236,76],[939,620,800,14]),
  (scl [-233,127,-81,-228],[821,817,165,1062,822,806,811,939,808,810,239,1222,4,24,75,62,69,5,173,974,878,991,831,1216,1223,10,183,304,311,9,14,686]),
  (scl [-225,-232,105,42,43,28,-81,-228],[1062,822,806,939,856,239,824,70,72,23,61,16,5,883,173,974,991,1159,9,831,1160,14,686])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [51,-81,21],[821,817,165,822,806,1062,856,824,6,1215,808,810,1224,11,478,479,798,799,1149,1153,1225,4,167,185,188,373,372,264,5,123,113,117,16,1180,902,1154,292,362,8]),
  (scl [-13,-232,127,-51,103,104,-228],[822,806,1062,808,810,795,1148,1132,921,411,898,167,188,372,410,264,5,123,107,113,117,16,1180,381,389,1154,1155]),
  (scl [-232,-81,21],[821,817,165,1062,822,806,1226,671,856,824,6,1227,4,71,72,23,61,5,1157]),
  (scl [-16,231,-225,232,127,-51,-81,-228],[939,1062,808,810,1055,921,411,898,856,239,824,173,974,878,991,831,1216,9,686,1094,14,16,85]),
  (scl [-45,236,-51,-81],[939,1055,239,686,772,286,14]),
  (scl [-29,-40,230,-51],[462,862,306,288,795,1148,178,187,8]),
  (scl [-27,-40,230,-51],[462,862,306,288,795,1148,408,802,8]),
  (scl [-77,-23,-40,-105,235,234,-47,-51],[1071,852,851,325,694,1066,1067,1068,1069,699,1091,693,1070,12,873,1063,1064,690,692,1125,1065,13,688]),
  (scl [-71,54,63,59,62,55,56,60,-23,-40,234,-51],[1071,852,851,1008,688,1114,12]),
  (scl [-65,-53,-23,-40,-51],[1211,670,1126,1127,1128,1130,1129,19]),
  (scl [-53,71,70,72,-23,-40,235,-47,-51],[1211,1071,670,325,690,692,1125,1235,13,738,1101,1102,742,1103,19]),
  (scl [-57,71,70,72,-23,64,235,-51],[252,858,392,1104,1115,13]),
  (scl [-65,-61,-23,-40,-51],[1211,670,1119,1120,1121,1122,1123,19]),
  (scl [-78,-23,-40,-105,235,234,-47,-51],[1211,1071,852,851,670,325,857,278,914,607,1108,1109,1110,1111,1143,1234,1236,1237,12,1117,1118,1124,1238,13,738,1098,1099,1100,737,19]),
  (scl [-61,71,68,70,67,-23,-40,235,-51],[1211,670,325,1007,1124,1238,13,738,1098,1099,1100,737,19]),
  (scl [-69,57,53,61,54,59,60,56,-23,234,-51],[852,851,1085,1087,1105,12]),
  (scl [-65,57,53,61,54,59,60,56,-23,234,-51],[852,851,465,1088,1106,12]),
  (scl [72,71,54,68,59,70,60,56,67,-23,-40,235,234,-47,-51],[1240,852,851,325,1236,1237,1241,1242,13,427,444,1113,12]),
  (scl [71,54,-75,-23,-40,235,234,-47,-51],[794,1116,746,1071,388,284,230,852,851,1240,1243,251,873,426,1107,1112,12]),
  (scl [-40,-105,230,236,235,234,229,-47,28,-51,76],[807,939,1132,1055,275,869,319,997,1231,1232,7,1071,1233,1239,14,284,388,746,1116,1143,1244,250,254,445,1234]),
  (scl [-59,-37,-44,-105,-47,28],[1139,1140]),
  (scl [-61,-37,-44,-105,-47,28],[1137,1136]),
  (scl [-54,-37,-105,-47],[1142,1143]),
  (scl [-57,-23,64,235,-51],[426,447,1114,1237]),
  (scl [-62,-23,-44,236,235,-47,-51,-81],[939,1071,280,871,276,256,1055,239,254,326,1113,1135,13,278,1134,1144,14]),
  (scl [-56,-23,-44,236,-47,74,76],[939,1071,284,914,1145,14]),
  (scl [-63,-37,-44,236,-47,74,76],[939,1133,779,786,14]),
  (scl [-23,-44,-105,236,235,234,-47,28,-51,-81],[939,864,353,256,1055,239,851,852,1071,1141,1246,1247,1248,1249,1250,1251,1252,12,857,388,789,14])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-37,23,31,25,30,24,229,28,26],[807,178,408,7]),
  (scl [-32,23,31,25,30,24,229,28,26],[807,187,802,7]),
  (scl [231,-225,232,127,-51,-81,-228],[811,822,806,1062,807,808,810,196,10,795,1148,1132,921,411,898,856,239,824,1229,5,29,20,25,26,27,21,16,1230,1245,1154,853,277,292,294,863,868,590,1253,1254,1255,8,293,1072,7]),
  (scl [24,27,30,37,23,-16,230,229,28,36,35,26],[807,971,972,348,814,815,542,8,7,471]),
  (scl [-24,-16,-105,236,235,234,-47,-51,-81],[939,974,831,882,879,588,1055,239,838,839,840,854,358,1040,962,1147,466,1054,448,930,473,503,847,14,230,1057,1202,387,1080,1081,12]),
  (scl [30,37,23,24,-16,230,229,28,36,35,26],[348,815,814,971,1257,8,802]),
  (scl [-30,-16,-105,236,74,76],[939,974,831,909,957,1057,463,14]),
  (scl [23,30,24,-16,230,229,28,36,35,26],[971,972,1259,295,1254]),
  (scl [-56,70,-23,68,64,71,235,-51],[253,467,493,1086,1095,13]),
  (scl [-77,60,55,-23,57,68,-16,-105,235,234,-47,-51],[974,1071,339,344,874,330,852,851,588,715,1090,1091,1262,12,1241,1242,260,427,1202]),
  (scl [-225,232,127,-51,-81,-228],[811,1062,822,806,939,808,810,196,10,795,1148,1132,1055,921,945,856,239,824,1256,63,64,65,67,22,55,57,16,5,974,879,881,882,831,1258,1260,1261,851,852,1071,330,339,874,988,682,344,1263,14,284,1057,1089,1093,804,12]),
  (scl [-81,21],[811,821,817,165,822,806,1062,6,824,856,1226,196,898,921,671,808,810,1228,10,1264,4,167,372,264,5,1190,105,106,110,1221,16,913]),
  (scl [-13,-237,127,-51,-228],[822,806,1062,811,808,810,795,1148,921,411,898,891,196,167,185,188,373,372,264,5,122,109,116,119,134,10,1180,1218,1154,1220,274,1188,16,8,370]),
  (scl [-62,-23,-45,-16,-47,235,-51],[1071,339,704,1073,281,588,974,326,1074,1082,1083,13]),
  (scl [-56,-23,77,78,236,74],[939,284,889,14]),
  (scl [-68,77,-16,236,74],[939,974,831,207,794,14]),
  (scl [-75,68,56,62,55,61,57,-37,58,52,65,69,70,-16,-47,235,234,-51],[974,339,344,874,330,588,230,240,388,13,12,427]),
  (scl [-51,21],[821,817,165,1062,811,822,806,939,1265,6,196,216,222,891,898,411,921,1055,1132,1148,795,671,15,808,810,1266,4,71,28,56,59,66,81,82,86,84,10,5,173,974,588,991,831,1154,281,906,1041,686,1073,704,1094,1261,16,851,852,1071,1249,973,332,330,339,874,988,344,1267,1268,1269,1270,14,1084,890,12,260,427,1202]),
  (scl [-237,49,-225,21],[1062,1271,6,76,71,11,1153]),
  (scl [-76,237,81],[419,452,15]),
  (scl [-79,232,49,-16],[811,198,205,10,202]),
  (scl [232,237,49,-16,81],[811,1274,15,827,833,202,849,10,311]),
  (scl [49,-16,-225,21],[1062,1271,1265,6,1272,1275,69,11,846,237,15]),
  (scl [-79,76,-16,-225,21],[939,1062,1276,810,808,327,974,831,1271,6,237,683,805,11,14,75]),
  (scl [-80,-16,-225,21],[1062,960,1276,597,867,936,276,810,808,974,574,1092,877,339,472,966,343,333,464,588,1271,6,832,833,233,845,849,11,675,78,74,58,13,8,558,975,976,977,562,951,575,949,529,217,1076,711,1075,709,706,708,17]),
  (scl [237,-16,-225,21],[1278,1265,1273,15,1277]),
  (scl [-16,-225,21],[1062,1271,6,1276,810,808,1278,955,1279,76,86,11,1058,1149,674,16]),
  (scl [-225,21],[822,806,1062,1271,1265,6,1280,5,24,28,11,846,237,15])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-127,231,236,-79,76,-13],[939,834,826,805,188,905,938,956,380,940,184,14,299,815,1154,989,916]),
  (scl [-79,76,21],[165,817,821,806,822,1062,811,807,1281,4,167,5,438,888,371,272,188,1271,6,198,834,237,934,826,500,11,125,126,127,108,118,121,1282,808,810,365,10,1217,298,420,423,1059,1223,186,432,907,472,364,263,278,450,927,931,864,1154,850,281,375,906,924,1073,704,7,920,12,253,258,13]),
  (scl [-80,21],[165,817,821,806,822,1062,811,1281,4,167,5,188,1271,6,833,846,849,11,311,620,680,118,121,10,296,299,866,1154]),
  (scl [237,21],[1284,1265,1273,15,1283]),
  (scl [21],[821,817,165,822,806,1062,6,1271,1281,4,167,5,1285,128,122,119,11,1152,1153,808,810]),
  (scl [-50],[1286,190]),
  (scl [-79],[1286,483]),
  (scl [-110],[1286,959]),
  (scl [-119],[1286,965]),
  (scl [-16,-233,-237],[821,817,165,1062,1286,167,4,98,101,1176,1177,1168]),
  (scl [-233,76,-237],[822,806,1062,821,817,165,1286,1291,5,48,154,140,152,4,1193,188,1168,296,299,308,866,1154]),
  (scl [-78,69,235,-34,-13],[1286,448,371,278,926,927,495,928,932,13]),
  (scl [-13,-226,76,-237],[1287,1062,939,1286,1292,11,809,808,938,1055,371,1179,380,940,143,145,466,448,1293,14,230,484,485,490,794,925,13]),
  (scl [-226,76,-237],[1287,1289,821,817,165,1062,1286,1292,11,809,808,956,865,905,1148,970,971,795,411,898,1294,4,461,36,52,41,1040,1176,1172,814,866,8,1154,306]),
  (scl [76,-237],[939,1062,1286,165,817,821,806,822,1287,1292,11,1055,809,808,938,956,1295,5,167,974,574,1176,4,831,969,103,14]),
  (scl [-16,-237],[821,817,165,1287,1062,1286,1296,167,1291,207,4,11,1148,795,809,337,875,340,589,808,1040,339,971,956,238,814,1176,333,94,102,8,1173,990,575,985,949,529,1]),
  (scl [13,-237],[806,822,821,817,165,1062,1287,1289,1286,1297,5,4,44,48,36,52,41,11,196,898,411,1148,795,809,1168,808,1172,296,865,464,866,461,1154,306,862,8]),
  (scl [-67,60,-127,-237],[1062,806,822,1286,1297,5,415,816,1298,188,905,184,1154,141,289,893,364,421,940,554,1296,185,667,396,438,888,272,253,487,260,12]),
  (scl [-72,60,-127,-237],[1286,1062,806,822,1297,5,415,816,1298,188,905,184,1154,141,289,364,421,554,1296,185,667,396,908,1183]),
  (scl [60,71,66,68,-127,-237],[1286,1062,806,822,1297,5,415,816,1298,188,905,184,1154,143,141,940,448,380,466,289,893,364,421,554,1296,185,667,396,438,888,371,272,1299,1202,1300,13,468,933,12]),
  (scl [71,66,68,-127,-237],[1286,1062,806,822,1297,5,415,816,1298,188,905,184,1154,143,940,448,380,466,815,554,371,1301,842,271,387,13]),
  (scl [-71,242,-127,-13],[1286,1290,554,416,885,886,887,18]),
  (scl [-66,-127,-237],[1062,806,822,1286,1297,5,415,816,1298,188,905,184,1154,141,289,893,364,421,940,554,1296,185,667,396,438,888,272,835,481,493,488,848,12,933]),
  (scl [-127,-237],[806,822,1062,1286,1296,1298,185,667,396,438,888,272,188,1297,5,816,289,415,905,554,380,940,184,421,364,893,815,1154,146,141,1303,1304,1302,841,482,917,386,12]),
  (scl [-237],[822,806,1287,1062,1286,1297,5,1298,1305,808,810,809,11,140,152,1167,1168]),
  (scl [-56,-68,28,-13],[806,822,1287,1306,1288,939,1286,1062,794,495,809,11,810,167,5,247,422,968,849,971,833,972,15,958,239,423,14,1168,151]),
  (scl [-58,127,-13],[806,822,1287,1062,1286,808,809,11,810,264,372,167,5,373,188,185,266,911,912,924,958,971,423,1168,137,136,1196,1195,8,1154,413]),
  (scl [35,44,127,-13],[806,822,1287,1062,1286,808,809,11,810,264,372,167,5,188,423,970,1168,971,137,136,1196,1195,1154,477,1180])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-35,-68,-233,-13],[806,822,1286,1062,939,1306,1288,794,495,167,5,476,480,1194,849,139,833,14,15,239]),
  (scl [-68,127,-13],[806,822,1287,807,1062,1306,1288,1286,1308,808,809,11,810,264,365,372,167,5,373,185,252,482,489,1307,1310,423,970,1309,1168,971,820,861,868,413,590,591,153,150,151,135,136,7,8,1198,149,1203,364,1184,15,937]),
  (scl [35,127,-13],[806,822,1287,1062,807,1306,1288,1286,1311,1308,808,809,11,810,264,365,372,167,5,373,371,185,423,970,1309,1168,971,820,276,861,868,871,872,413,590,591,153,149,150,151,135,136,1203,7,8,15,1198,833,428,937,364,849,231,247,1202,1184,447,1200]),
  (scl [127,-13],[806,822,1287,1062,1306,1288,1286,167,5,808,810,809,11,1312,476,1194,849,139,137,833,1168,15,1193,239]),
  (scl [67,70,68,-13],[1288,1306,1290,1062,806,822,1286,1313,554,940,380,466,816,184,188,905,415,1154,167,5,416,956,360,15,945,1049,1046,379,378,377,18,144,1293,451,142,511,929,901,503,448,815,289,364,421,371,13,1200,842,1183]),
  (scl [-67,-13],[1288,1306,1290,1062,806,822,1286,1313,554,940,380,466,816,184,188,905,415,1154,167,5,416,956,360,15,945,1049,1046,379,378,377,18,144,1293,451,142,511,473,289,893,364,421,438,888,272,392,486,260,12]),
  (scl [68,-13],[1288,1306,1290,1062,806,822,1286,1315,1313,554,940,380,466,816,184,188,905,415,1154,167,5,416,956,360,15,945,1049,1046,379,378,377,18,144,1293,451,142,511,503,473,448,289,893,364,421,438,888,371,272,1202,1314,387,447,12]),
  (scl [-13],[822,806,1306,1288,1290,1062,1286,167,188,272,888,438,416,5,1313,816,289,360,415,905,956,554,380,940,184,421,364,893,15,1154,466,473,945,1049,1046,511,378,379,377,18,144,142,1293,451,1316,252,482,386,12]),
  (scl [225],[1317,165,817,821,4]),
  (scl [-236,51,-68],[1287,1286,1318,1062,822,806,1306,554,808,810,11,47,97,5,879,1275]),
  (scl [-16,51,-68],[1287,1286,1306,1318,1062,554,808,810,11,879,1164,1275,95]),
  (scl [51,-68],[1287,822,806,1318,1062,1286,1306,1288,794,495,554,11,808,810,1319,1320,5,43,1166,1168,15,1223,239]),
  (scl [-68],[1306,1288,822,806,939,1318,1062,1286,495,794,1321,222,411,1055,809,15,808,239,945,879,938,956,1049,5,14,866,470,1046,40,998,898,905,9]),
  (scl [-51,-70],[1306,1288,1317,1289,822,806,1318,1062,1286,910,958,909,971,1142,513,281,222,411,795,809,15,808,945,956,1150,461,1049,865,866,5,1040,1046,1047,814,1000,1154,42,32,1172,8]),
  (scl [37,-226,52,-70],[939,1062,1287,1318,1288,1306,807,1286,1323,11,43,1166,15,513,554,808,810,1168,298,39,281,620,239,47,800,459,14,607,1154,864,353,591,387,989,815,932,856,824,655,944,922,31,49,33,45,910,958,909,971,804,1142,468,447,1071,1255,7,8,836,993,948,1080,329,992,16,12,1039]),
  (scl [-226,52,-70],[1287,1318,1062,1306,1288,939,1286,1290,1323,554,808,810,11,804,1142,513,468,447,910,909,387,281,45,39,50,47,31,43,1166,1168,15,298,459,922,944,620,800,239,14,989,607,1154,864,353,1324,266,1254,950,1136,1015,1009,1018,12,1034,1035,18]),
  (scl [-16,-70],[1287,1306,1318,1062,1286,1323,554,808,810,11,513,1164,202,95,1168]),
  (scl [-70],[1287,822,806,1318,1062,1286,807,909,910,971,958,1323,554,11,808,810,1326,5,33,31,43,1325,1168,851,854,257,267,316,922,944,655,814,815,7,8,293]),
  (scl [-53,32,24,37,230,36],[1286,815,814,837,329,967,958,8]),
  (scl [25,-52,24,37,229,230,28,36,31,26],[1286,807,316,257,815,814,1071,958,970,971,7,8,293]),
  (scl [-25,42,231,43],[850,868,869,409,9]),
  (scl [24,37,54,42,-78,229,240,230,231,235,234,-48],[1288,1306,807,1286,1327,1322,1071,298,1330,958,970,971,278,620,849,833,15,856,824,189,808,655,944,922,814,815,1255,1329,1328,8,293,306,665,797,320,331,7,836,993,948,946,992,16,1154,1039,276,871,872,280,1202,13,1200,254,12]),
  (scl [-24,42,231,43],[853,319,1041,867,9]),
  (scl [-57,67,64,-23,235,-48],[1286,1327,1322,858,1010,1011,1200]),
  (scl [-40,60,-23,52,58,54,-78,235,234,-48],[1286,1327,1322,914,1025,278,325,328,1012,1030,1109,1111,1333,12,444,601,996,1038,13]),
  (scl [-55,-45,-23,72,235,-48],[1288,1306,1286,1327,1322,620,849,833,15,199,704,1073,282,1020,1038,13]),
  (scl [67,59,55,53,63,66,65,69,64,56,61,60,-23,52,58,54,72,235,234,-48],[1327,1322,1333,13,12,254]),
  (scl [59,55,-48,53,63,66,65,69,64,56,61,60,-23,52,58,54,72,235,234],[1286,1336,392,1023,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-45,60,120,-23,52,58,54,-78,242,235,234,-48],[1288,1306,1286,1290,914,1025,1015,278,620,849,833,15,282,1073,704,199,1131,1024,1335,1337,1013,1014,18]),
  (scl [54,42,-78,229,240,230,242,231,235,234,-48],[1288,1306,1286,1327,1322,298,1332,1330,958,970,278,620,849,833,15,189,808,944,922,1331,266,267,1254,950,279,1025,914,1334,1338,1154,256,276,864,871,872,280,779,1018,353,13,1337,688]),
  (scl [-37,-54,42,-78,229,242,231,-48],[1286,1290,298,1332,1330,958,970,189,808,944,922,1254,950,1015,1026,1029,1154,1021,1022,18]),
  (scl [42,-78,229,240,230,242,231,235,234,-48],[1288,1306,1286,807,620,849,833,15,856,824,189,808,655,944,922,298,1330,958,970,971,1332,814,815,1339,1340,1071,1255,8,293,1045,7,16,948]),
  (scl [24,37,-42,229,230,-48],[1286,807,1071,942,941,374,302,300,189,808,655,944,922,814,815,1255,7,8,947]),
  (scl [-24,-42,-78],[1286,1041,989,1042,1044]),
  (scl [64,55,59,54,67,56,61,53,60,-23,52,58,69,65,66,72,235,234,-48],[1322,1202,1337]),
  (scl [55,59,-48,54,67,56,61,53,60,-23,52,58,69,65,66,72,235,234],[1286,1344,1031,1032,1037,12]),
  (scl [-55,67,-23,69,65,66,72,235,-48],[1286,1327,1322,1033,1038,13]),
  (scl [-59,120,-23,-42,242,-48],[1286,1290,1015,1016,1017,18]),
  (scl [-54,120,-23,-42,242,-48],[1286,1290,1015,1027,1028,18]),
  (scl [67,54,59,56,61,53,60,-23,52,58,69,65,66,72,235,234,-48],[1346,1345]),
  (scl [54,-48,59,56,61,53,60,-23,52,58,69,65,66,72,235,234],[1286,1349,392,1019,1020,1023,12]),
  (scl [-48,-226],[1287,1318,1062,1306,1288,1286,189,196,459,922,944,620,808,11,849,45,46,39,50,33,47,49,31,833,15,239,1223,278,1341,206,512,941,942,587,1343,1342,266,267,1254,950,279,1036,1025,914,1347,1348,1350]),
  (scl [-42,-226],[1286,1287,1318,1062,1351,308,898,1168,11,43]),
  (scl [-49,-37],[1289,1286,810,865]),
  (scl [49,-226],[1318,1062,1286,1287,1351,956,1168,808,43,809,11]),
  (scl [-32,-40,-49],[1288,1306,1286,1211,810,808,360,15,945,1049,1051,1050,610,554,670,1052,1053,19]),
  (scl [-67,236,-40,-49],[1288,1306,1286,939,810,808,360,15,239,544,327,230,328,14]),
  (scl [-65,-61,123,124,-40,-127],[1286,1211,610,554,670,1002,1001,19]),
  (scl [-40,235,-226],[1317,1288,1306,1318,1062,1290,1327,1322,1286,1211,1354,810,808,554,360,15,945,1049,1046,377,379,378,461,1040,814,848,835,1353,656,464,309,306,325,670,610,1050,1051,999,1005,1355,8,35,37,18,995,994,1356,1357,13,1004,1003,19]),
  (scl [-231,-226],[1317,1288,1306,1318,1062,1290,1286,1354,810,808,554,360,15,945,1049,1046,377,379,378,1150,470,461,1040,814,1353,656,464,309,42,32,1172,18,8,995,1048]),
  (scl [-226],[1286,1317,1306,1288,1318,1062,1352,1354,810,296,299,309,464,656,1353,808,360,554,461,15,1040,1150,814,866,1359,1154,306,1355,1358,8,34]),
  (scl [16],[1360,806,822,5]),
  (scl [92],[1361,813]),
  (scl [-44],[1306,1288,1286,1361,864,593,878,15,554,1150]),
  (scl [-41],[1363,867]),
  (scl [-127],[1363,1361,582])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-49],[1364,1361,597]),
  (scl [-28],[1365,808]),
  (scl [-51],[1367,1286,809]),
  (scl [233],[1368,1287,11]),
  (scl [231],[1369,1361,1365,1286,1306,1164]),
  (scl [-232],[1369,1062,1370,1318,95]),
  (scl [48],[1371,1286,1366,1168]),
  (scl [81],[1371,1361,1306,1366,1275]),
  (scl [45],[1372,1286,1362,1043]),
  ([],[1374,1373,1372,1361,825])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20].flatten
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
end FLTrial.K9L0101
namespace FLTrial.K9L0101
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,4,5,7,8,9,10] [⟨127,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,2,3,4,6,7,8,10,11] [⟨141,-1⟩,⟨142,-2⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨176,-2⟩,⟨175,-1⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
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
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,2,3,5,6],
  .capacity [0,2,3,5,7],
  .capacity [0,2,3,5,8],
  .capacity [0,2,3,5,9],
  .capacity [0,2,3,5,10],
  .capacity [0,2,3,5,11],
  .capacity [0,2,3,5,12],
  .capacity [0,2,3,5,13],
  .capacity [0,2,3,5,14],
  .capacity [0,2,3,5,17],
  .capacity [0,2,3,5,20],
  .capacity [0,2,3,6,10],
  .capacity [0,2,3,7,8]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,2,3,7,10],
  .capacity [0,2,3,7,12],
  .capacity [0,2,3,7,13],
  .capacity [0,2,3,7,14],
  .capacity [0,2,3,7,19],
  .capacity [0,2,3,7,20],
  .capacity [0,2,3,8,10],
  .capacity [0,2,3,8,13],
  .capacity [0,2,3,8,14],
  .capacity [0,2,3,8,19],
  .capacity [0,2,3,9,10],
  .capacity [0,2,3,9,14],
  .capacity [0,2,3,10,11],
  .capacity [0,2,3,10,12],
  .capacity [0,2,3,10,13],
  .capacity [0,2,3,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,2,3,10,17],
  .capacity [0,2,3,10,19],
  .capacity [0,2,3,10,20],
  .capacity [0,2,3,14,19],
  .capacity [0,2,3,14,20],
  .capacity [0,2,3,19,20],
  .capacity [0,2,5,6,8],
  .capacity [0,2,5,6,14],
  .capacity [0,2,5,7,8],
  .capacity [0,2,5,7,10],
  .capacity [0,2,5,7,14],
  .capacity [0,2,5,7,17],
  .capacity [0,2,5,8,9],
  .capacity [0,2,5,8,10],
  .capacity [0,2,5,8,11],
  .capacity [0,2,5,8,12]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,2,5,8,13],
  .capacity [0,2,5,8,14],
  .capacity [0,2,5,8,17],
  .capacity [0,2,5,8,20],
  .capacity [0,2,5,9,10],
  .capacity [0,2,5,9,13],
  .capacity [0,2,5,9,14],
  .capacity [0,2,5,9,17],
  .capacity [0,2,5,9,20],
  .capacity [0,2,5,10,12],
  .capacity [0,2,5,10,13],
  .capacity [0,2,5,10,14],
  .capacity [0,2,5,10,17],
  .capacity [0,2,5,10,18],
  .capacity [0,2,5,10,19],
  .capacity [0,2,5,10,20]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,2,5,11,14],
  .capacity [0,2,5,12,14],
  .capacity [0,2,5,12,17],
  .capacity [0,2,5,13,14],
  .capacity [0,2,5,13,17],
  .capacity [0,2,5,14,17],
  .capacity [0,2,5,14,20],
  .capacity [0,2,5,17,20],
  .capacity [0,2,6,10,14],
  .capacity [0,2,7,11,14],
  .capacity [0,2,7,12,14],
  .capacity [0,2,7,13,14],
  .capacity [0,2,7,14,18],
  .capacity [0,2,7,14,19],
  .capacity [0,2,8,9,10],
  .capacity [0,2,8,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,2,9,10,13],
  .capacity [0,2,9,10,14],
  .capacity [0,2,10,12,14],
  .capacity [0,2,10,13,14],
  .capacity [0,2,10,14,19],
  .capacity [0,2,12,14,19],
  .capacity [0,2,13,14,19],
  .capacity [0,2,14,19,20],
  .capacity [0,3,5,6,7],
  .capacity [0,3,5,6,8],
  .capacity [0,3,5,6,9],
  .capacity [0,3,5,6,10],
  .capacity [0,3,5,6,14],
  .capacity [0,3,5,6,17],
  .capacity [0,3,5,6,20],
  .capacity [0,3,5,7,8]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [0,3,5,7,9],
  .capacity [0,3,5,7,10],
  .capacity [0,3,5,7,13],
  .capacity [0,3,5,7,14],
  .capacity [0,3,5,8,9],
  .capacity [0,3,5,8,10],
  .capacity [0,3,5,8,14],
  .capacity [0,3,5,8,17],
  .capacity [0,3,5,9,10],
  .capacity [0,3,5,9,14],
  .capacity [0,3,5,9,17],
  .capacity [0,3,5,9,20],
  .capacity [0,3,5,10,11],
  .capacity [0,3,5,10,12],
  .capacity [0,3,5,10,13],
  .capacity [0,3,5,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [0,3,5,10,17],
  .capacity [0,3,5,10,19],
  .capacity [0,3,5,10,20],
  .capacity [0,3,5,11,17],
  .capacity [0,3,5,13,17],
  .capacity [0,3,5,14,17],
  .capacity [0,3,6,9,10],
  .capacity [0,3,7,9,10],
  .capacity [0,3,8,9,10],
  .capacity [0,3,8,10,11],
  .capacity [0,3,8,10,13],
  .capacity [0,3,8,10,14],
  .capacity [0,3,8,11,14],
  .capacity [0,3,8,11,19],
  .capacity [0,3,8,12,14],
  .capacity [0,3,8,12,19]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [0,3,8,13,14],
  .capacity [0,3,8,14,19],
  .capacity [0,3,8,14,20],
  .capacity [0,3,8,19,20],
  .capacity [0,3,9,10,11],
  .capacity [0,3,9,10,12],
  .capacity [0,3,9,10,13],
  .capacity [0,3,9,10,14],
  .capacity [0,3,9,10,19],
  .capacity [0,3,10,13,14],
  .capacity [0,3,10,13,20],
  .capacity [0,3,10,14,20],
  .capacity [0,3,14,17,20],
  .capacity [0,3,14,19,20],
  .capacity [0,5,17,19,20],
  .capacity [0,9,10,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [3,5,7,14,20],
  .capacity [3,9,10,12,20]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [-1,7,-12,19]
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

end FLTrial.K9L0101

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L0101_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0101_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0101_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0101_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0101.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0101.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L0101 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3⟩ := hb
  apply FLTrial.K9L0101.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,true), (12,false), (19,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9L0101_1 a h0).1 h))
  · exact (br_K9L0101_7 a h0).2 c1
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9L0101_12 a h0).1 h))
  · exact (br_K9L0101_19 a h0).2 c3

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H4_R1.H4 := FLTrial.Step.S9_K9L0101
