import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1_H3_R1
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
namespace FLTrial.K9RefinedL000000011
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
  scl [-141,-142,-159,-158,-157,-156,-155],
  scl [-161,-162,-163,-164,-165,-182,-181],
  scl [-161,-162,-185,-184,-183,-182,-181],
  scl [-187,-188,-189,-190,-191,-192,-193],
  scl [-161,-162,-185,-184,-183,-207,-206],
  scl [-186,-142,-185,-184,-183,-182,-206],
  scl [-187,-188,-163,-213,-214,-212,-211],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81]
]
noncomputable def baseTableC1 : List Clause := [
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-223,-224,-225,-226,-228],
  scl [-223,-224,-225,-227,-228],
  scl [-223,-224,-225,-228,-229],
  scl [-223,-224,-225,-228,-230],
  scl [-223,-224,-225,-228,-232],
  scl [-223,-224,-225,-228,-237],
  scl [-223,-224,-225,-228,-243],
  scl [-223,-224,-226,-227,-228],
  scl [-223,-224,-226,-228,-232],
  scl [-223,-224,-227,-228,-229],
  scl [-223,-224,-227,-228,-231],
  scl [-223,-224,-227,-228,-232],
  scl [-223,-224,-227,-228,-235],
  scl [-223,-224,-227,-228,-237]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-224,-227,-228,-239],
  scl [-223,-224,-227,-228,-240],
  scl [-223,-224,-227,-228,-243],
  scl [-223,-224,-228,-229,-232],
  scl [-223,-224,-228,-229,-237],
  scl [-223,-224,-228,-229,-240],
  scl [-223,-224,-228,-230,-232],
  scl [-223,-224,-228,-232,-240],
  scl [-223,-224,-228,-232,-242],
  scl [-223,-224,-228,-237,-240],
  scl [-223,-224,-228,-239,-240],
  scl [-223,-224,-228,-240,-242],
  scl [-223,-225,-226,-227,-228],
  scl [-223,-225,-226,-228,-231],
  scl [-223,-225,-226,-228,-232],
  scl [-223,-225,-226,-228,-237],
  scl [-223,-225,-226,-228,-243],
  scl [-223,-225,-227,-228,-229],
  scl [-223,-225,-227,-228,-230],
  scl [-223,-225,-227,-228,-231]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-225,-227,-228,-232],
  scl [-223,-225,-227,-228,-236],
  scl [-223,-225,-227,-228,-237],
  scl [-223,-225,-227,-228,-240],
  scl [-223,-225,-227,-228,-242],
  scl [-223,-225,-228,-230,-237],
  scl [-223,-225,-228,-232,-237],
  scl [-223,-225,-228,-232,-240],
  scl [-223,-225,-228,-240,-243],
  scl [-223,-226,-227,-228,-229],
  scl [-223,-226,-227,-228,-230],
  scl [-223,-226,-227,-228,-231],
  scl [-223,-226,-227,-228,-232],
  scl [-223,-226,-227,-228,-236],
  scl [-223,-226,-227,-228,-237],
  scl [-223,-226,-227,-228,-240],
  scl [-223,-226,-227,-228,-242],
  scl [-223,-226,-228,-232,-237],
  scl [-223,-226,-228,-232,-243],
  scl [-223,-227,-228,-229,-231]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-227,-228,-229,-232],
  scl [-223,-227,-228,-232,-240],
  scl [-223,-227,-228,-237,-242],
  scl [-223,-227,-228,-237,-243],
  scl [-224,-225,-226,-227,-228],
  scl [-224,-225,-226,-228,-229],
  scl [-224,-225,-226,-228,-230],
  scl [-224,-225,-226,-228,-231],
  scl [-224,-225,-226,-228,-232],
  scl [-224,-225,-226,-228,-237],
  scl [-224,-225,-226,-228,-243],
  scl [-224,-225,-227,-228,-229],
  scl [-224,-225,-227,-228,-230],
  scl [-224,-225,-227,-228,-231],
  scl [-224,-225,-227,-228,-232],
  scl [-224,-225,-227,-228,-235],
  scl [-224,-225,-227,-228,-236],
  scl [-224,-225,-227,-228,-237],
  scl [-224,-225,-227,-228,-240],
  scl [-224,-225,-227,-228,-243]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-224,-225,-228,-229,-230],
  scl [-224,-225,-228,-229,-232],
  scl [-224,-225,-228,-229,-237],
  scl [-224,-225,-228,-230,-232],
  scl [-224,-225,-228,-232,-237],
  scl [-224,-225,-228,-232,-240],
  scl [-224,-225,-228,-232,-243],
  scl [-224,-225,-228,-237,-240],
  scl [-224,-225,-228,-237,-243],
  scl [-224,-226,-227,-228,-229],
  scl [-224,-226,-227,-228,-230],
  scl [-224,-226,-227,-228,-231],
  scl [-224,-226,-227,-228,-232],
  scl [-224,-226,-227,-228,-235],
  scl [-224,-226,-227,-228,-236],
  scl [-224,-226,-227,-228,-237],
  scl [-224,-226,-227,-228,-238],
  scl [-224,-226,-227,-228,-239],
  scl [-224,-226,-227,-228,-240],
  scl [-224,-226,-227,-228,-242]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-226,-227,-228,-243],
  scl [-224,-226,-228,-229,-232],
  scl [-224,-226,-228,-230,-232],
  scl [-224,-226,-228,-231,-232],
  scl [-224,-226,-228,-231,-237],
  scl [-224,-226,-228,-232,-237],
  scl [-224,-226,-228,-232,-240],
  scl [-224,-226,-228,-232,-243],
  scl [-224,-226,-228,-237,-242],
  scl [-224,-226,-228,-237,-243],
  scl [-224,-226,-228,-242,-243],
  scl [-224,-227,-228,-229,-231],
  scl [-224,-227,-228,-229,-232],
  scl [-224,-227,-228,-229,-235],
  scl [-224,-227,-228,-229,-240],
  scl [-224,-227,-228,-229,-242],
  scl [-224,-227,-228,-229,-243],
  scl [-224,-227,-228,-230,-231],
  scl [-224,-227,-228,-230,-232],
  scl [-224,-227,-228,-230,-243]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-224,-227,-228,-231,-232],
  scl [-224,-227,-228,-231,-240],
  scl [-224,-227,-228,-231,-243],
  scl [-224,-227,-228,-232,-235],
  scl [-224,-227,-228,-232,-237],
  scl [-224,-227,-228,-232,-240],
  scl [-224,-227,-228,-232,-242],
  scl [-224,-227,-228,-236,-242],
  scl [-224,-227,-228,-237,-242],
  scl [-224,-227,-228,-237,-243],
  scl [-224,-227,-228,-240,-242],
  scl [-224,-228,-230,-232,-237],
  scl [-224,-228,-231,-242,-243],
  scl [-224,-228,-232,-237,-242],
  scl [-224,-228,-241,-242,-243],
  scl [-225,-226,-227,-228,-229],
  scl [-225,-226,-227,-228,-230],
  scl [-225,-226,-227,-228,-231],
  scl [-225,-226,-227,-228,-232],
  scl [-225,-226,-227,-228,-235]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-225,-226,-227,-228,-236],
  scl [-225,-226,-227,-228,-237],
  scl [-225,-226,-227,-228,-238],
  scl [-225,-226,-227,-228,-239],
  scl [-225,-226,-227,-228,-240],
  scl [-225,-226,-227,-228,-242],
  scl [-225,-226,-227,-228,-243],
  scl [-225,-226,-228,-229,-232],
  scl [-225,-226,-228,-229,-237],
  scl [-225,-226,-228,-230,-231],
  scl [-225,-226,-228,-230,-232],
  scl [-225,-226,-228,-230,-237],
  scl [-225,-226,-228,-230,-243],
  scl [-225,-226,-228,-231,-232],
  scl [-225,-226,-228,-231,-237],
  scl [-225,-226,-228,-231,-243],
  scl [-225,-226,-228,-232,-237],
  scl [-225,-226,-228,-232,-240],
  scl [-225,-226,-228,-232,-242],
  scl [-225,-226,-228,-232,-243]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-225,-226,-228,-237,-240],
  scl [-225,-226,-228,-237,-243],
  scl [-225,-227,-228,-229,-230],
  scl [-225,-227,-228,-229,-231],
  scl [-225,-227,-228,-229,-232],
  scl [-225,-227,-228,-229,-235],
  scl [-225,-227,-228,-229,-236],
  scl [-225,-227,-228,-229,-237],
  scl [-225,-227,-228,-229,-240],
  scl [-225,-227,-228,-230,-231],
  scl [-225,-227,-228,-230,-232],
  scl [-225,-227,-228,-230,-236],
  scl [-225,-227,-228,-230,-237],
  scl [-225,-227,-228,-230,-240],
  scl [-225,-227,-228,-230,-243],
  scl [-225,-227,-228,-231,-232],
  scl [-225,-227,-228,-231,-236],
  scl [-225,-227,-228,-231,-237],
  scl [-225,-227,-228,-231,-240],
  scl [-225,-227,-228,-231,-242]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-225,-227,-228,-231,-243],
  scl [-225,-227,-228,-232,-235],
  scl [-225,-227,-228,-232,-236],
  scl [-225,-227,-228,-232,-237],
  scl [-225,-227,-228,-232,-240],
  scl [-225,-227,-228,-232,-242],
  scl [-225,-227,-228,-232,-243],
  scl [-225,-227,-228,-235,-236],
  scl [-225,-227,-228,-236,-237],
  scl [-225,-227,-228,-236,-240],
  scl [-225,-227,-228,-236,-242],
  scl [-225,-227,-228,-237,-240],
  scl [-225,-227,-228,-237,-242],
  scl [-225,-227,-228,-237,-243],
  scl [-225,-227,-240,-242,-243],
  scl [-225,-228,-229,-232,-236],
  scl [-225,-228,-229,-232,-240],
  scl [-225,-228,-229,-237,-240],
  scl [-225,-228,-230,-232,-240],
  scl [-225,-228,-230,-237,-240]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-225,-228,-230,-237,-243],
  scl [-225,-228,-230,-242,-243],
  scl [-225,-228,-232,-236,-240],
  scl [-225,-228,-232,-237,-243],
  scl [-225,-228,-241,-242,-243],
  scl [-226,-227,-228,-229,-230],
  scl [-226,-227,-228,-229,-231],
  scl [-226,-227,-228,-229,-232],
  scl [-226,-227,-228,-229,-235],
  scl [-226,-227,-228,-229,-240],
  scl [-226,-227,-228,-229,-243],
  scl [-226,-227,-228,-230,-231],
  scl [-226,-227,-228,-230,-232],
  scl [-226,-227,-228,-230,-235],
  scl [-226,-227,-228,-230,-236],
  scl [-226,-227,-228,-230,-237],
  scl [-226,-227,-228,-230,-239],
  scl [-226,-227,-228,-230,-240],
  scl [-226,-227,-228,-230,-242],
  scl [-226,-227,-228,-231,-232]
]
noncomputable def baseTableC12 : List Clause := [
  scl [-226,-227,-228,-231,-236],
  scl [-226,-227,-228,-231,-237],
  scl [-226,-227,-228,-231,-240],
  scl [-226,-227,-228,-231,-243],
  scl [-226,-227,-228,-232,-235],
  scl [-226,-227,-228,-232,-236],
  scl [-226,-227,-228,-232,-237],
  scl [-226,-227,-228,-232,-240],
  scl [-226,-227,-228,-232,-243],
  scl [-226,-227,-228,-235,-240],
  scl [-226,-227,-228,-236,-240],
  scl [-226,-227,-228,-236,-243],
  scl [-226,-227,-228,-237,-240],
  scl [-226,-227,-228,-237,-242],
  scl [-226,-227,-228,-239,-240],
  scl [-226,-227,-228,-240,-243],
  scl [-226,-228,-229,-231,-237],
  scl [-226,-228,-229,-232,-237],
  scl [-226,-228,-229,-232,-240],
  scl [-226,-228,-230,-231,-237]
]
noncomputable def baseTableC13 : List Clause := [
  scl [-226,-228,-230,-232,-240],
  scl [-226,-228,-230,-237,-243],
  scl [-226,-228,-231,-232,-237],
  scl [-226,-228,-231,-232,-243],
  scl [-226,-228,-231,-237,-240],
  scl [-226,-228,-231,-237,-243],
  scl [-226,-228,-232,-236,-240],
  scl [-226,-228,-232,-237,-240],
  scl [-226,-228,-232,-237,-242],
  scl [-226,-228,-241,-242,-243],
  scl [-226,-232,-236,-242,-243],
  scl [-227,-228,-229,-230,-232],
  scl [-227,-228,-229,-231,-232],
  scl [-227,-228,-229,-231,-236],
  scl [-227,-228,-229,-231,-237],
  scl [-227,-228,-229,-231,-240],
  scl [-227,-228,-229,-232,-237],
  scl [-227,-228,-229,-232,-240],
  scl [-227,-228,-229,-235,-240],
  scl [-227,-228,-229,-240,-243]
]
noncomputable def baseTableC14 : List Clause := [
  scl [-227,-228,-230,-231,-232],
  scl [-227,-228,-230,-232,-235],
  scl [-227,-228,-230,-232,-236],
  scl [-227,-228,-230,-232,-237],
  scl [-227,-228,-230,-232,-240],
  scl [-227,-228,-230,-232,-242],
  scl [-227,-228,-231,-232,-236],
  scl [-227,-228,-231,-232,-237],
  scl [-227,-228,-231,-232,-240],
  scl [-227,-228,-231,-237,-242],
  scl [-227,-228,-231,-237,-243],
  scl [-227,-228,-232,-235,-237],
  scl [-227,-228,-232,-236,-240],
  scl [-227,-228,-232,-236,-242],
  scl [-227,-228,-232,-236,-243],
  scl [-227,-228,-232,-237,-240],
  scl [-227,-228,-232,-237,-242],
  scl [-227,-228,-232,-237,-243],
  scl [-227,-228,-232,-240,-241],
  scl [-227,-228,-236,-240,-243]
]
noncomputable def baseTableC15 : List Clause := [
  scl [-227,-228,-241,-242,-243],
  scl [-227,-232,-236,-242,-243],
  scl [-228,-237,-241,-242,-243],
  scl [-1],
  scl [-7],
  scl [-12],
  scl [-19],
  scl [-16],
  scl [-21],
  scl [-28],
  scl [51],
  scl [61]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12,baseTableC13,baseTableC14,baseTableC15].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [37,32], ⟨0, 0, [(32,1),(37,1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [23,8], ⟨0, 0, [(8,-1),(23,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [22,8], ⟨0, 0, [(8,-1),(22,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [39,25,8], ⟨0, 0, [(8,-1),(25,1),(39,1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [38,24,8], ⟨0, 0, [(8,-1),(24,1),(38,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [17,14], ⟨0, 0, [(14,-1),(17,1)]⟩),
  (scl [17,10], ⟨0, 0, [(10,-1),(17,1)]⟩),
  (scl [17,15], ⟨0, 0, [(15,-1),(17,1)]⟩),
  (scl [20,11], ⟨0, 0, [(11,-1),(20,1)]⟩),
  (scl [49,25,13], ⟨0, 0, [(13,1),(25,-1),(49,-1)]⟩),
  (scl [49,29,17,13], ⟨0, 0, [(13,1),(17,-1),(29,1),(49,-1)]⟩),
  (scl [49,26,8], ⟨0, 0, [(8,1),(26,-1),(49,-1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [72,61,17,13], ⟨0, 0, [(13,-1),(17,1),(61,-1),(72,1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [34,29,17], ⟨0, 0, [(17,-1),(29,1),(34,1)]⟩),
  (scl [61,51,67,17,8], ⟨0, 0, [(8,-1),(17,1),(51,-1),(61,-1),(67,1)]⟩),
  (scl [51,35,13], ⟨0, 0, [(13,1),(35,-1),(51,-1)]⟩),
  (scl [61,-2,8], ⟨2, 1, [(8,1),(61,1)]⟩),
  (scl [44,13,8,-28], ⟨28, 1, [(8,-1),(13,1),(44,1)]⟩),
  (scl [61,144,8,-28], ⟨28, 1, [(8,-2),(61,-1),(144,1)]⟩),
  (scl [71,61,34,17,13,8,-28], ⟨28, 1, [(8,-1),(13,1),(17,1),(34,-1),(61,-1),(71,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [61,51,95,17,13], ⟨0, 0, [(17,-1),(51,1),(95,1)]⟩),
  (scl [61,51,96,17,13], ⟨0, 0, [(13,1),(17,-1),(51,1),(61,1),(96,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [51,141,34,13,-20], ⟨20, 1, [(13,-1),(34,1),(51,-1),(141,1)]⟩),
  (scl [51,-55,2,17,8], ⟨55, 1, [(2,-1),(8,1),(17,1),(51,-1)]⟩),
  (scl [34,30,17,13,8], ⟨0, 0, [(17,-1),(30,1),(34,1)]⟩),
  (scl [81,55,39], ⟨0, 0, [(39,1),(55,1),(81,1)]⟩),
  (scl [51,81,2,25,17,8], ⟨0, 0, [(2,-1),(8,1),(17,1),(25,-1),(51,-1),(81,1)]⟩),
  (scl [68,81,17], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [61,51,67,17,13], ⟨0, 0, [(13,-1),(17,1),(51,-1),(61,-1),(67,1)]⟩),
  (scl [51,66,17], ⟨0, 0, [(17,-1),(51,1),(66,1)]⟩),
  (scl [75,102,23,17,13], ⟨0, 0, [(13,-2),(23,1),(75,1),(102,1)]⟩),
  (scl [13,10], ⟨0, 0, [(10,-1),(13,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩),
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [41,18], ⟨0, 0, [(18,-1),(41,1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [51,29,18,13], ⟨0, 0, [(13,1),(18,-1),(29,1),(51,-1)]⟩),
  (scl [51,26,13], ⟨0, 0, [(13,1),(26,-1),(51,-1)]⟩),
  (scl [77,25,8], ⟨0, 0, [(8,1),(25,-1),(77,-1)]⟩),
  (scl [73,2,25,13], ⟨0, 0, [(25,-1),(73,1)]⟩),
  (scl [14,10], ⟨0, 0, [(10,-1),(14,1)]⟩),
  (scl [18,15], ⟨0, 0, [(15,-1),(18,1)]⟩),
  (scl [22,9], ⟨0, 0, [(9,-1),(22,1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [51,31,18,9], ⟨0, 0, [(9,1),(18,-1),(31,1),(51,-1)]⟩),
  (scl [23,9], ⟨0, 0, [(9,-1),(23,1)]⟩),
  (scl [51,26,14], ⟨0, 0, [(14,1),(26,-1),(51,-1)]⟩),
  (scl [51,27,9], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [18,9,-110], ⟨110, 1, [(9,1),(18,-1)]⟩),
  (scl [-49,25,9], ⟨49, 1, [(9,1),(25,-1)]⟩),
  (scl [61,44,9,-163], ⟨163, 1, [(9,1),(44,1),(61,1)]⟩),
  (scl [51,44,25,18,9,-161], ⟨161, 1, [(9,1),(18,1),(25,-1),(44,1),(51,1)]⟩),
  (scl [24,9], ⟨0, 0, [(9,-1),(24,1)]⟩),
  (scl [51,29,18,14], ⟨0, 0, [(14,1),(18,-1),(29,1),(51,-1)]⟩),
  (scl [51,164,163,44,18,14,9,-25], ⟨25, 1, [(9,1),(14,3),(18,-2),(44,1),(51,-2),(163,3),(164,-1)]⟩),
  (scl [34,14], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩),
  (scl [14,11], ⟨0, 0, [(11,-1),(14,1)]⟩),
  (scl [49,25,8], ⟨0, 0, [(8,1),(25,-1),(49,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [69,25,8], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩),
  (scl [33,14], ⟨0, 0, [(14,-1),(33,1)]⟩),
  (scl [75,81,25,8], ⟨0, 0, [(8,1),(25,-1),(75,-1),(81,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [72,81,35,24,14,8], ⟨0, 0, [(8,-1),(14,1),(24,1),(35,-1),(72,1),(81,-1)]⟩),
  (scl [81,102,37,8], ⟨0, 0, [(8,-1),(81,1),(102,1)]⟩),
  (scl [81,103,37,8], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [3,8], ⟨0, 0, [(3,-1),(8,1)]⟩),
  (scl [68,2,18], ⟨0, 0, [(2,-1),(18,1),(68,1)]⟩),
  (scl [78,-49,2,37,8], ⟨49, 1, [(2,-1),(8,1),(37,1),(78,1)]⟩),
  (scl [78,-70,24,8], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩),
  (scl [77,115,2,37,24,14,8], ⟨0, 0, [(37,1),(77,-1),(115,1)]⟩),
  (scl [77,109,2,24,18,14], ⟨0, 0, [(2,1),(18,-1),(109,-1)]⟩),
  (scl [77,111,2,24,18,14], ⟨0, 0, [(2,1),(24,-1),(77,-1),(111,1)]⟩),
  (scl [77,112,8], ⟨0, 0, [(77,1),(112,-1)]⟩),
  (scl [77,114,2,24,14,8], ⟨0, 0, [(8,1),(14,-1),(114,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [77,110,2,37,24,18,14,8], ⟨0, 0, [(8,1),(18,-1),(110,-1)]⟩),
  (scl [75,-49,2,18,14,8], ⟨49, 1, [(2,-1),(8,1),(14,-1),(18,1),(75,1)]⟩),
  (scl [75,18,8,-183], ⟨183, 1, [(8,1),(18,1),(75,1)]⟩),
  (scl [71,2,24,-37], ⟨37, 1, [(2,1),(24,-1),(71,-1)]⟩),
  (scl [106,2,35,24,18,14,8], ⟨0, 0, [(2,1),(18,-2),(106,1)]⟩),
  (scl [107,2,35,24,18,8], ⟨0, 0, [(2,1),(18,-2),(107,1)]⟩),
  (scl [108,2,35,24,18,8], ⟨0, 0, [(2,1),(18,-1),(108,-1)]⟩),
  (scl [-71,2,35,24,18], ⟨71, 1, [(2,1),(18,-1),(24,-1),(35,1)]⟩),
  (scl [4,9], ⟨0, 0, [(4,-1),(9,1)]⟩),
  (scl [18,6], ⟨0, 0, [(6,-1),(18,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [163,14,-166], ⟨166, 1, [(14,1),(163,1)]⟩),
  (scl [163,3,-37], ⟨37, 1, [(3,-1),(163,1)]⟩),
  (scl [161,2,37,-184], ⟨184, 1, [(2,3),(37,-3),(161,2)]⟩),
  (scl [161,2,14,-182], ⟨182, 1, [(2,3),(14,3),(161,1)]⟩),
  (scl [161,2,37,18,-181], ⟨181, 1, [(2,3),(18,3),(37,-3),(161,2)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [161,2,-185], ⟨185, 1, [(2,3),(161,1)]⟩),
  (scl [2,14,182,-161], ⟨161, 1, [(2,-3),(14,-3),(182,1)]⟩),
  (scl [2,185,-161], ⟨161, 1, [(2,-3),(185,1)]⟩),
  (scl [51,18,14,-37], ⟨37, 1, [(14,-1),(18,1),(51,1)]⟩),
  (scl [64,2,14,8], ⟨0, 0, [(14,-1),(64,1)]⟩),
  (scl [40,14], ⟨0, 0, [(14,-1),(40,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [69,2,39,8], ⟨0, 0, [(39,1),(69,-1)]⟩),
  (scl [35,29,18], ⟨0, 0, [(18,-1),(29,1),(35,1)]⟩),
  (scl [72,2,38,25], ⟨0, 0, [(2,-1),(25,1),(38,1),(72,1)]⟩),
  (scl [105,37,24,18], ⟨0, 0, [(18,-1),(24,1),(37,1),(105,-1)]⟩),
  (scl [37,26,18], ⟨0, 0, [(18,1),(26,-1),(37,-1)]⟩),
  (scl [77,2,18,13,8], ⟨0, 0, [(2,1),(8,-1),(13,1),(18,-1),(77,-1)]⟩),
  (scl [2,13,183], ⟨0, 0, [(2,1),(13,1),(183,-1)]⟩),
  (scl [51,102,2], ⟨0, 0, [(2,-1),(51,1),(102,1)]⟩),
  (scl [51,103,2], ⟨0, 0, [(51,1),(103,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [34,30,18], ⟨0, 0, [(18,-1),(30,1),(34,1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [70,51,81,2,34,18,8], ⟨0, 0, [(2,1),(8,-1),(18,-1),(34,1),(81,-1)]⟩),
  (scl [72,51,2,34,24,18,8,183], ⟨0, 0, [(8,1),(18,1),(51,1),(72,1),(183,-1)]⟩),
  (scl [34,29,18], ⟨0, 0, [(18,-1),(29,1),(34,1)]⟩),
  (scl [51,26,8], ⟨0, 0, [(8,1),(26,-1),(51,-1)]⟩),
  (scl [51,67,2,38,25], ⟨0, 0, [(2,-1),(25,1),(38,1),(51,-1),(67,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [18,11], ⟨0, 0, [(11,-1),(18,1)]⟩),
  (scl [51,35,10], ⟨0, 0, [(10,-1),(35,1),(51,1)]⟩),
  (scl [35,30,18], ⟨0, 0, [(18,-1),(30,1),(35,1)]⟩),
  (scl [2,35,23,18], ⟨0, 0, [(2,-1),(18,1),(23,1),(35,-1)]⟩),
  (scl [2,22], ⟨0, 0, [(2,-1),(22,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [66,18], ⟨0, 0, [(18,-1),(66,1)]⟩),
  (scl [77,104,2,18], ⟨0, 0, [(2,1),(18,-1),(77,-1),(104,-1)]⟩),
  (scl [2,37,23], ⟨0, 0, [(2,-1),(23,1),(37,1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [5,9], ⟨0, 0, [(5,-1),(9,1)]⟩),
  (scl [5,14], ⟨0, 0, [(5,-1),(14,1)]⟩),
  (scl [4,22], ⟨0, 0, [(4,-1),(22,1)]⟩),
  (scl [4,23], ⟨0, 0, [(4,-1),(23,1)]⟩),
  (scl [4,44,-190], ⟨190, 1, [(4,1),(44,1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [20,15], ⟨0, 0, [(15,-1),(20,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [32,30], ⟨0, 0, [(30,1),(32,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [32,23], ⟨0, 0, [(23,-1),(32,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [101,49,22], ⟨0, 0, [(22,1),(49,1),(101,-1)]⟩),
  (scl [71,61,42,32,20], ⟨0, 0, [(32,1),(42,-1),(61,1),(71,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (scl [59,-71,34,17], ⟨71, 1, [(17,-1),(34,1),(59,1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩),
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [98,49,44,22,20,17], ⟨0, 0, [(20,-1),(22,1),(98,-1)]⟩),
  (scl [44,35,20], ⟨0, 0, [(20,1),(35,-1),(44,-1)]⟩),
  (scl [71,94,49,44,17], ⟨0, 0, [(17,-1),(94,1)]⟩),
  (scl [71,96,49,20,17], ⟨0, 0, [(17,1),(20,-1),(49,1),(71,1),(96,-1)]⟩),
  (scl [70,99,49,22,17], ⟨0, 0, [(17,-1),(22,1),(99,-1)]⟩),
  (scl [61,51,104,23], ⟨0, 0, [(23,1),(51,1),(61,1),(104,-1)]⟩),
  (scl [51,46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩),
  (scl [51,104,22], ⟨0, 0, [(22,1),(51,1),(104,-1)]⟩),
  (scl [49,44,37,14,-161], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [61,49,44,37,14,-162], ⟨162, 1, [(14,2),(37,-1),(44,2),(49,2),(61,3)]⟩),
  (scl [105,37,18,14,-28], ⟨28, 1, [(14,1),(18,-1),(37,1),(105,-1)]⟩),
  (scl [61,102,49,44,37,18,14], ⟨0, 0, [(18,-1),(102,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [61,104,18,14], ⟨0, 0, [(14,1),(18,-1),(61,1),(104,-1)]⟩),
  (scl [61,103,49,44,37,18,14], ⟨0, 0, [(14,1),(18,-1),(37,1),(103,-1)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [32,14], ⟨0, 0, [(14,-1),(32,1)]⟩),
  (scl [41,14], ⟨0, 0, [(14,-1),(41,1)]⟩),
  (scl [46,14], ⟨0, 0, [(14,-1),(46,1)]⟩),
  (scl [116,51,44,24], ⟨0, 0, [(24,-1),(44,-1),(51,1),(116,1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [59,13,-142], ⟨142, 1, [(13,1),(59,1)]⟩),
  (scl [24,13,-28], ⟨28, 1, [(13,1),(24,-1)]⟩),
  (scl [51,102,142,22], ⟨0, 0, [(22,1),(51,1),(102,1),(142,-2)]⟩),
  (scl [51,103,142,22], ⟨0, 0, [(22,1),(51,1),(103,-1),(142,-1)]⟩),
  (scl [142,44,37,23,13,-158], ⟨158, 1, [(13,1),(23,2),(37,1),(44,1),(142,2)]⟩),
  (scl [142,-59,13], ⟨59, 1, [(13,-1),(142,1)]⟩),
  (scl [61,44,37,23,13,-159], ⟨159, 1, [(13,1),(23,1),(37,1),(44,1),(61,1)]⟩),
  (scl [61,51,44,37,23,17,13,-155], ⟨155, 1, [(13,2),(17,1),(23,1),(37,1),(44,2),(51,-1),(61,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [61,44,13,-142], ⟨142, 1, [(13,1),(44,1),(61,1)]⟩),
  (scl [61,44,37,23,13,-157], ⟨157, 1, [(13,2),(23,1),(37,1),(44,1),(61,1)]⟩),
  (scl [61,44,37,23,17,13,-156], ⟨156, 1, [(13,3),(17,2),(23,2),(37,1),(44,3),(61,2)]⟩),
  (scl [61,51,104,37], ⟨0, 0, [(37,-1),(51,1),(61,1),(104,-1)]⟩),
  (scl [51,102,142,44,37,13], ⟨0, 0, [(13,-1),(51,1),(102,1)]⟩),
  (scl [51,103,142,44,37,13], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [51,102,37,23], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [49,31,13], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [4,13], ⟨0, 0, [(4,-1),(13,1)]⟩),
  (scl [142,3,37], ⟨0, 0, [(3,-1),(37,-1),(142,1)]⟩),
  (scl [70,2,17,-28], ⟨28, 1, [(2,-1),(17,1),(70,1)]⟩),
  (scl [5,13], ⟨0, 0, [(5,-1),(13,1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [3,23], ⟨0, 0, [(3,-1),(23,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [142,39,13], ⟨0, 0, [(13,1),(39,1),(142,-1)]⟩),
  (scl [2,39,29,17], ⟨0, 0, [(2,-1),(17,1),(29,-1),(39,1)]⟩),
  (scl [2,39,23], ⟨0, 0, [(2,-1),(23,1),(39,1)]⟩),
  (scl [51,39,20,13], ⟨0, 0, [(13,1),(20,-1),(39,1),(51,-1)]⟩),
  (scl [3,22,17,13], ⟨0, 0, [(3,-1),(22,1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [51,81,101,2,17,13,-144], ⟨144, 1, [(2,2),(13,1),(17,-1),(51,1),(81,-1),(101,-1)]⟩),
  (scl [51,126,2,13,-144], ⟨144, 1, [(2,1),(13,1),(51,1),(126,-1)]⟩),
  (scl [3,37,13,-183], ⟨183, 1, [(3,1),(13,1),(37,1)]⟩),
  (scl [3,37,-163], ⟨163, 1, [(3,1),(37,1)]⟩),
  (scl [121,163,42,17,183], ⟨0, 0, [(17,1),(42,-1),(121,1),(163,-3),(183,1)]⟩),
  (scl [122,163,42,17,183], ⟨0, 0, [(17,1),(42,-1),(122,-1),(163,-2),(183,1)]⟩),
  (scl [61,69,163,3,42,17,123,183], ⟨0, 0, [(17,1),(42,-1),(69,-1),(123,-1)]⟩),
  (scl [124,69,3,42,17], ⟨0, 0, [(17,1),(42,-1),(69,-1),(124,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [69,3,30], ⟨0, 0, [(30,1),(69,-1)]⟩),
  (scl [3,45,25], ⟨0, 0, [(3,-1),(25,1),(45,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [17,6], ⟨0, 0, [(6,-1),(17,1)]⟩),
  (scl [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (scl [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩),
  (scl [29,8,-127], ⟨127, 1, [(8,1),(29,1)]⟩),
  (scl [51,104,101,2,30,17,13,8], ⟨0, 0, [(2,-1),(8,1),(30,1),(51,-1),(104,1)]⟩),
  (scl [69,2,31,17,13,8], ⟨0, 0, [(2,1),(13,-1),(31,1),(69,-2)]⟩),
  (scl [51,81,2,30,13], ⟨0, 0, [(2,-1),(13,1),(30,1),(51,-1),(81,1)]⟩),
  (scl [51,105,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(105,-1)]⟩),
  (scl [75,103,23,17,13], ⟨0, 0, [(13,-1),(23,1),(75,1),(103,-1)]⟩),
  (scl [103,42,37,23,17], ⟨0, 0, [(23,1),(37,1),(42,-1),(103,-1)]⟩),
  (scl [69,42,2,37,17,13,8,123], ⟨0, 0, [(2,1),(42,-1),(69,-2),(123,-1)]⟩),
  (scl [124,69,42,2,37,17,13,8], ⟨0, 0, [(2,1),(42,-1),(69,-2),(124,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [70,-59,17,13], ⟨59, 1, [(13,-1),(17,1),(70,1)]⟩),
  (scl [61,69,98,42,37,22,13], ⟨0, 0, [(22,1),(42,-1),(98,-1)]⟩),
  (scl [61,69,94,37,22,17,13], ⟨0, 0, [(13,-1),(17,-1),(22,1),(69,-2),(94,1)]⟩),
  (scl [61,69,99,37,22,17,13], ⟨0, 0, [(17,-1),(22,1),(99,-1)]⟩),
  (scl [-44,61,142,13], ⟨44, 1, [(13,-1),(61,-1),(142,1)]⟩),
  (scl [71,-70,37,17,13], ⟨70, 1, [(13,1),(17,-1),(37,1),(71,1)]⟩),
  (scl [61,126,69,42,37,17,13], ⟨0, 0, [(17,1),(42,-1),(69,-1),(126,-1)]⟩),
  (scl [44,27,20], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [71,3,13], ⟨0, 0, [(3,-1),(13,1),(71,1)]⟩),
  (scl [42,30,20], ⟨0, 0, [(20,-1),(30,1),(42,1)]⟩),
  (scl [81,3,20,17,13], ⟨0, 0, [(3,-1),(13,1),(17,-1),(20,1),(81,1)]⟩),
  (scl [77,51,47,8,-144], ⟨144, 1, [(8,1),(47,1),(51,1),(77,1)]⟩),
  (scl [142,2,-28], ⟨28, 1, [(2,-1),(142,1)]⟩),
  (scl [121,51,2,13], ⟨0, 0, [(2,-1),(51,1),(121,1)]⟩),
  (scl [51,122,2,13], ⟨0, 0, [(51,1),(122,-1)]⟩),
  (scl [13,6], ⟨0, 0, [(6,-1),(13,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [61,51,68,42,34], ⟨0, 0, [(34,-1),(42,1),(61,-1),(68,1)]⟩),
  (scl [51,3,42,34,30,13], ⟨0, 0, [(3,-1),(13,1),(30,1),(34,1),(42,-1),(51,-1)]⟩),
  (scl [51,42,34,29], ⟨0, 0, [(29,1),(34,1),(42,-1),(51,-1)]⟩),
  (scl [51,68,3,34], ⟨0, 0, [(3,-1),(34,1),(68,1)]⟩),
  (scl [70,3,34], ⟨0, 0, [(3,-1),(34,1),(70,1)]⟩),
  (scl [72,142,3,44,34,13], ⟨0, 0, [(3,-2),(13,1),(34,1),(44,1),(72,1)]⟩),
  (scl [51,42,2,34,23], ⟨0, 0, [(2,-1),(23,1),(34,-1),(42,1),(51,1)]⟩),
  (scl [3,22], ⟨0, 0, [(3,-1),(22,1)]⟩),
  (scl [51,47,44,34], ⟨0, 0, [(34,-1),(44,-1),(47,1),(51,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [51,27,13], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [17,11], ⟨0, 0, [(11,-1),(17,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [81,118,8], ⟨0, 0, [(81,1),(118,-1)]⟩),
  (scl [61,100,17,13], ⟨0, 0, [(13,1),(17,-1),(61,1),(100,-1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [61,67,42,13], ⟨0, 0, [(13,-1),(42,1),(61,-1),(67,1)]⟩),
  (scl [125,13,-21], ⟨21, 1, [(13,1),(125,-1)]⟩),
  (scl [81,142,37,17,13,-20], ⟨20, 1, [(13,-1),(17,1),(37,-1),(81,-1),(142,1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [61,78,18,13], ⟨0, 0, [(13,1),(18,-1),(61,1),(78,-1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [51,-78,55,13], ⟨78, 1, [(13,1),(51,-1),(55,-1)]⟩),
  (scl [51,44,34,18,13,-161], ⟨161, 1, [(13,1),(18,1),(34,-1),(44,1),(51,1)]⟩),
  (scl [-55,18,13,8,183], ⟨55, 1, [(8,1),(13,1),(18,1),(183,-1)]⟩),
  (scl [75,51,142,34,13,-141], ⟨141, 1, [(13,1),(34,-1),(51,1),(75,-1),(142,1)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩),
  (scl [51,34,20,13,-141], ⟨141, 1, [(13,1),(20,1),(34,-1),(51,1)]⟩),
  (scl [61,97,42,22,13], ⟨0, 0, [(22,1),(42,-1),(97,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [61,42,20,13,-142], ⟨142, 1, [(13,1),(20,1),(42,-1),(61,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [61,81,20,14], ⟨0, 0, [(14,-1),(20,1),(61,-1),(81,1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [51,49,2,20,-143], ⟨143, 1, [(2,2),(20,1),(49,1),(51,1)]⟩),
  (scl [51,-85,2,17], ⟨85, 1, [(2,1),(17,-1),(51,1)]⟩),
  (scl [104,2,20], ⟨0, 0, [(2,1),(20,-1),(104,-1)]⟩),
  (scl [2,38,24], ⟨0, 0, [(2,-1),(24,1),(38,1)]⟩),
  (scl [38,26,20], ⟨0, 0, [(20,1),(26,-1),(38,-1)]⟩),
  (scl [81,-71,20,17], ⟨71, 1, [(17,-1),(20,1),(81,1)]⟩),
  (scl [71,104,20,17], ⟨0, 0, [(17,1),(20,-1),(71,1),(104,-1)]⟩),
  (scl [71,141,142,-54,33,17], ⟨54, 1, [(17,1),(33,1),(71,1),(141,1),(142,-2)]⟩),
  (scl [142,-70,17], ⟨70, 1, [(17,-1),(142,1)]⟩),
  (scl [3,42,33,20], ⟨0, 0, [(3,-1),(20,1),(33,1),(42,-1)]⟩),
  (scl [3,44,33], ⟨0, 0, [(3,-1),(33,1),(44,1)]⟩),
  (scl [61,42,9,-96], ⟨96, 1, [(9,1),(42,-1),(61,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [61,42,20,9,-163], ⟨163, 1, [(9,1),(20,1),(42,-1),(61,1)]⟩),
  (scl [142,20,9,-206], ⟨206, 1, [(9,1),(20,1),(142,1)]⟩),
  (scl [42,20,8,-24], ⟨24, 1, [(8,1),(20,-1),(42,1)]⟩),
  (scl [85,142,-8,20,13], ⟨8, 1, [(13,1),(20,1),(85,1),(142,-1)]⟩),
  (scl [105,-85,142,17], ⟨85, 1, [(17,-1),(105,1),(142,1)]⟩),
  (scl [4,24], ⟨0, 0, [(4,-1),(24,1)]⟩),
  (scl [49,31,9], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [3,29,9,-183], ⟨183, 1, [(3,1),(9,1),(29,1)]⟩),
  (scl [3,29,-142], ⟨142, 1, [(3,1),(29,1)]⟩),
  (scl [61,3,35,29,20,9,-186], ⟨186, 1, [(3,1),(9,1),(20,1),(29,2),(35,-1),(61,-1)]⟩),
  (scl [3,184,-186], ⟨186, 1, [(3,-3),(184,1)]⟩),
  (scl [49,30,17,8], ⟨0, 0, [(8,1),(17,-1),(30,1),(49,-1)]⟩),
  (scl [49,31,8], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [71,75,2,24,20,8,-143], ⟨143, 1, [(2,2),(8,1),(20,1),(24,-1),(71,-1),(75,1)]⟩),
  (scl [71,77,2,24,17,8,-185], ⟨185, 1, [(2,3),(8,2),(17,1),(24,-2),(71,-1),(77,1)]⟩),
  (scl [71,2,17,-101], ⟨101, 1, [(2,1),(17,-1),(71,-1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [77,20,17,8,-206], ⟨206, 1, [(8,1),(17,1),(20,1),(77,1)]⟩),
  (scl [71,77,24,17,8,-207], ⟨207, 1, [(8,4),(17,5),(24,-1),(71,1),(77,2)]⟩),
  (scl [77,17,8,-183], ⟨183, 1, [(8,1),(17,1),(77,1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [61,78,17,9], ⟨0, 0, [(9,-1),(17,1),(61,-1),(78,1)]⟩),
  (scl [78,2,17,8,-13], ⟨13, 1, [(2,-1),(8,1),(17,1),(78,1)]⟩),
  (scl [72,2,17], ⟨0, 0, [(2,-1),(17,1),(72,1)]⟩),
  (scl [5,17], ⟨0, 0, [(5,-1),(17,1)]⟩),
  (scl [3,32], ⟨0, 0, [(3,-1),(32,1)]⟩),
  (scl [44,26,20], ⟨0, 0, [(20,1),(26,-1),(44,-1)]⟩),
  (scl [71,90], ⟨0, 0, [(71,1),(90,-1)]⟩),
  (scl [61,141,142,3], ⟨0, 0, [(3,-1),(61,-1),(141,-1),(142,2)]⟩),
  (scl [3,38,24], ⟨0, 0, [(3,-1),(24,1),(38,1)]⟩),
  (scl [32,26,20], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [73,3,44,17,9], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [75,163,20], ⟨0, 0, [(20,1),(75,1),(163,-1)]⟩),
  (scl [77,3,44,17,9,-161], ⟨161, 1, [(3,-1),(9,1),(17,1),(44,2),(77,1)]⟩),
  (scl [77,3,44,20,17,9,-181], ⟨181, 1, [(3,1),(9,2),(17,2),(20,3),(44,1),(77,2)]⟩),
  (scl [77,3,44,17,9,-182], ⟨182, 1, [(3,2),(9,1),(17,4),(44,2),(77,1)]⟩),
  (scl [77,3,44,17,9,-164], ⟨164, 1, [(3,2),(9,1),(17,1),(44,2),(77,1)]⟩),
  (scl [77,3,44,17,9,-162], ⟨162, 1, [(3,1),(9,-1),(17,2),(44,1),(77,2)]⟩),
  (scl [65,17], ⟨0, 0, [(17,-1),(65,1)]⟩),
  (scl [161,2,37,8,-162], ⟨162, 1, [(2,3),(8,-3),(37,-3),(161,2)]⟩),
  (scl [73,2,37,17,8], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [141,-49,42,20,17], ⟨49, 1, [(17,-1),(20,-1),(42,1),(141,1)]⟩),
  (scl [143,2,-141], ⟨141, 1, [(2,-2),(143,1)]⟩),
  (scl [73,42,2,37,24,20,17], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [20,6], ⟨0, 0, [(6,-1),(20,1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [37,26,20], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  (scl [70,142,14], ⟨0, 0, [(14,-1),(70,-1),(142,1)]⟩),
  (scl [51,30,20,14], ⟨0, 0, [(14,1),(20,-1),(30,1),(51,-1)]⟩),
  (scl [51,66,14], ⟨0, 0, [(14,-1),(51,1),(66,1)]⟩),
  (scl [49,34,9], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩),
  (scl [51,142,49,3,35,9], ⟨0, 0, [(3,-1),(9,1),(35,-1),(49,-1),(51,-1),(142,1)]⟩),
  (scl [-44,78,3,25], ⟨44, 1, [(3,1),(25,-1),(78,-1)]⟩),
  (scl [-70,3,25], ⟨70, 1, [(3,1),(25,-1)]⟩),
  (scl [49,29,14,9], ⟨0, 0, [(9,1),(14,-1),(29,1),(49,-1)]⟩),
  (scl [51,37,20,14], ⟨0, 0, [(14,-1),(20,1),(37,-1),(51,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [34,10], ⟨0, 0, [(10,-1),(34,1)]⟩),
  (scl [51,38,20,10], ⟨0, 0, [(10,-1),(20,1),(38,-1),(51,1)]⟩),
  (scl [5,10], ⟨0, 0, [(5,-1),(10,1)]⟩),
  (scl [4,49,25], ⟨0, 0, [(4,-1),(25,1),(49,1)]⟩),
  (scl [142,-75,20], ⟨75, 1, [(20,-1),(142,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [81,49,20,-142], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [141,49,42,20,-17], ⟨17, 1, [(20,-1),(42,1),(49,-1),(141,1)]⟩),
  (scl [40,35,20], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [51,81,161,142], ⟨0, 0, [(51,1),(81,-1),(142,1),(161,-1)]⟩),
  (scl [32,31], ⟨0, 0, [(31,1),(32,1)]⟩),
  (scl [51,105,2,-142], ⟨142, 1, [(2,1),(51,1),(105,-1)]⟩),
  (scl [75,2,25,20,13], ⟨0, 0, [(2,1),(13,1),(20,-1),(25,-1),(75,-1)]⟩),
  (scl [-60,2,25], ⟨60, 1, [(2,1),(25,-1)]⟩),
  (scl [-71,3,9], ⟨71, 1, [(3,1),(9,-1)]⟩),
  (scl [51,30,20,8], ⟨0, 0, [(8,1),(20,-1),(30,1),(51,-1)]⟩),
  (scl [51,3,45,20,183,-184], ⟨184, 1, [(3,2),(20,1),(45,1),(51,1),(183,1)]⟩),
  (scl [51,3,45,20,14,183,-185], ⟨185, 1, [(3,1),(14,-3),(20,2),(45,-1),(51,2),(183,2)]⟩),
  (scl [51,3,45,20,183,-182], ⟨182, 1, [(3,1),(20,2),(45,-1),(51,2),(183,2)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [163,162,161,14,-25], ⟨25, 3, [(14,3),(161,-1),(162,-1),(163,3)]⟩),
  (scl [51,31,20,9], ⟨0, 0, [(9,1),(20,-1),(31,1),(51,-1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [142,190], ⟨0, 0, [(142,1),(190,-1)]⟩),
  (scl [4,142,40], ⟨0, 0, [(4,-1),(40,1)]⟩),
  (scl [51,5,142,49,44,20], ⟨0, 0, [(5,-1),(44,-1),(142,1)]⟩),
  (scl [78,41,2,30,8], ⟨0, 0, [(2,-1),(30,1),(41,1),(78,1)]⟩),
  (scl [41,27,8], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [24,10], ⟨0, 0, [(10,-1),(24,1)]⟩),
  (scl [163,-55,20,9], ⟨55, 1, [(9,1),(20,1),(163,-1)]⟩),
  (scl [35,11], ⟨0, 0, [(11,-1),(35,1)]⟩),
  (scl [78,2,13,8,-17], ⟨17, 1, [(2,1),(8,-1),(13,1),(78,-1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [42,11], ⟨0, 0, [(11,-1),(42,1)]⟩),
  (scl [34,11], ⟨0, 0, [(11,-1),(34,1)]⟩),
  (scl [13,11], ⟨0, 0, [(11,-1),(13,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [75,47,2], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  (scl [71,104,42,2,34,13,8], ⟨0, 0, [(2,1),(8,-1),(34,1),(42,-1),(104,-1)]⟩),
  (scl [72,51,42,2], ⟨0, 0, [(2,-1),(42,1),(51,1),(72,1)]⟩),
  (scl [51,69,104,42,2,34,13,8], ⟨0, 0, [(2,1),(13,-1),(51,1),(69,-1),(104,-1)]⟩),
  (scl [70,104,42,2,34,8], ⟨0, 0, [(2,1),(42,-1),(70,-1),(104,-1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [85,-81,37,17,8], ⟨81, 1, [(8,-1),(17,1),(37,-1),(85,1)]⟩),
  (scl [117,2,34,18], ⟨0, 0, [(2,1),(18,-2),(34,1),(117,-1)]⟩),
  (scl [104,47,2,39,13], ⟨0, 0, [(2,-1),(39,1),(47,1),(104,1)]⟩),
  (scl [68,2,17], ⟨0, 0, [(2,-1),(17,1),(68,1)]⟩),
  (scl [51,113,-108], ⟨108, 1, [(51,1),(113,1)]⟩),
  (scl [67,42,2], ⟨0, 0, [(2,-1),(42,1),(67,1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [75,61,51,17,9], ⟨0, 0, [(9,-1),(17,1),(51,-1),(61,-1),(75,1)]⟩),
  (scl [51,47,14], ⟨0, 0, [(14,-1),(47,1),(51,1)]⟩),
  (scl [3,44,24], ⟨0, 0, [(3,-1),(24,1),(44,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [32,25], ⟨0, 0, [(25,-1),(32,1)]⟩),
  (scl [5,40], ⟨0, 0, [(5,-1),(40,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [40,10], ⟨0, 0, [(10,-1),(40,1)]⟩),
  (scl [33,10], ⟨0, 0, [(10,-1),(33,1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [99,49,2], ⟨0, 0, [(49,1),(99,-1)]⟩),
  (scl [33,29,18], ⟨0, 0, [(18,-1),(29,1),(33,1)]⟩),
  (scl [4,33], ⟨0, 0, [(4,-1),(33,1)]⟩),
  (scl [61,45,2,34], ⟨0, 0, [(2,-1),(34,1),(45,1),(61,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [81,47,41,2,37,-24], ⟨24, 1, [(2,1),(37,-1),(41,1),(47,-1),(81,-1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [47,11], ⟨0, 0, [(11,-1),(47,1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩),
  (scl [70,54,-12], ⟨12, 1, [(54,1),(70,1)]⟩),
  (scl [61,2,9], ⟨0, 0, [(2,1),(9,-1),(61,-1)]⟩),
  (scl [75,3,26], ⟨0, 0, [(3,1),(26,-1),(75,-1)]⟩),
  (scl [15,6], ⟨0, 0, [(6,-1),(15,1)]⟩),
  (scl [15,11], ⟨0, 0, [(11,-1),(15,1)]⟩),
  (scl [46,10], ⟨0, 0, [(10,-1),(46,1)]⟩),
  (scl [46,15], ⟨0, 0, [(15,-1),(46,1)]⟩),
  (scl [47,15], ⟨0, 0, [(15,-1),(47,1)]⟩),
  (scl [49,26,9], ⟨0, 0, [(9,1),(26,-1),(49,-1)]⟩),
  (scl [51,102,163,25,15], ⟨0, 0, [(15,-2),(25,1),(102,1)]⟩),
  (scl [103,25,15], ⟨0, 0, [(15,-1),(25,1),(103,-1)]⟩),
  (scl [105,25,15], ⟨0, 0, [(15,-1),(25,1),(105,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [78,3,10], ⟨0, 0, [(3,1),(10,-1),(78,-1)]⟩),
  (scl [4,51,-75,10], ⟨75, 1, [(4,1),(10,-1),(51,1)]⟩),
  (scl [78,2,10], ⟨0, 0, [(2,1),(10,-1),(78,-1)]⟩),
  (scl [51,49,32,15], ⟨0, 0, [(15,-1),(32,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [51,-75,3,44,25], ⟨75, 1, [(3,1),(25,-1),(44,-1),(51,1)]⟩),
  (scl [164,3,-161], ⟨161, 1, [(3,-3),(164,1)]⟩),
  (scl [74,51,14], ⟨0, 0, [(14,-1),(51,1),(74,1)]⟩),
  (scl [74,81,25,9], ⟨0, 0, [(25,-1),(74,1),(81,1)]⟩),
  (scl [49,2,30,14,8], ⟨0, 0, [(8,1),(14,-1),(30,1),(49,-1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [-70,49,3,9], ⟨70, 1, [(3,1),(9,-1),(49,1)]⟩),
  (scl [75,-44,51,49,3,9], ⟨44, 1, [(3,1),(9,-1),(49,1),(51,1),(75,-1)]⟩),
  (scl [75,51,2,10], ⟨0, 0, [(2,1),(10,-1),(51,1),(75,-1)]⟩),
  (scl [4,32], ⟨0, 0, [(4,-1),(32,1)]⟩),
  (scl [163,161,49,3,44,-14], ⟨14, 1, [(3,1),(44,-1),(49,-1),(161,1),(163,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [2,37,184,-161], ⟨161, 2, [(2,-3),(37,3),(184,1)]⟩),
  (scl [-44,61,163,9], ⟨44, 1, [(9,-1),(61,-1),(163,1)]⟩),
  (scl [61,103,166,49,37,24,18], ⟨0, 0, [(18,-1),(24,1),(61,1),(103,-1)]⟩),
  (scl [61,142,3,38,9,-186], ⟨186, 1, [(3,-1),(9,1),(38,1),(61,-1),(142,2)]⟩),
  (scl [142,3,18,-26], ⟨26, 1, [(3,1),(18,1),(142,-1)]⟩),
  (scl [142,3,-29], ⟨29, 1, [(3,-1),(142,1)]⟩),
  (scl [5,32], ⟨0, 0, [(5,-1),(32,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [-71,44,2,37,8], ⟨71, 1, [(2,1),(8,-1),(37,-1),(44,1)]⟩),
  (scl [41,10], ⟨0, 0, [(10,-1),(41,1)]⟩),
  (scl [40,34], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [25,14,-28], ⟨28, 1, [(14,1),(25,-1)]⟩),
  (scl [37,18,-35], ⟨35, 1, [(18,1),(37,-1)]⟩),
  (scl [35,15], ⟨0, 0, [(15,-1),(35,1)]⟩),
  (scl [42,15], ⟨0, 0, [(15,-1),(42,1)]⟩),
  (scl [4,51,49,187,-193], ⟨193, 1, [(4,4),(49,-4),(51,-4),(187,3)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [51,10,-26], ⟨26, 1, [(10,1),(51,-1)]⟩),
  (scl [10,6], ⟨0, 0, [(6,-1),(10,1)]⟩),
  (scl [75,142,42,38], ⟨0, 0, [(38,1),(42,1),(75,1),(142,-1)]⟩),
  (scl [9,6], ⟨0, 0, [(6,-1),(9,1)]⟩),
  (scl [41,15], ⟨0, 0, [(15,-1),(41,1)]⟩),
  (scl [73,3,45,9], ⟨0, 0, [(9,-1),(45,1),(73,1)]⟩),
  (scl [34,15], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [51,47,41,38], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [73,51,47], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [11,6], ⟨0, 0, [(6,-1),(11,1)]⟩),
  (scl [5,49,-220], ⟨220, 1, [(5,1),(49,1)]⟩),
  (scl [51,42,14], ⟨0, 0, [(14,-1),(42,1),(51,1)]⟩),
  (scl [110,163,-71,35,9], ⟨71, 1, [(9,-2),(35,1),(110,1),(163,1)]⟩),
  (scl [72,75,44,35,14], ⟨0, 0, [(14,1),(35,-1),(72,1),(75,-1)]⟩),
  (scl [51,49,44,18,184,-183], ⟨183, 3, [(18,1),(44,-2),(49,1),(51,1),(184,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [51,3,18,-166], ⟨166, 1, [(3,1),(18,1),(51,1)]⟩),
  (scl [51,49,3,44,18,-164], ⟨164, 1, [(3,3),(18,1),(44,1),(49,1),(51,1)]⟩),
  (scl [3,35,18,-163], ⟨163, 1, [(3,1),(18,1),(35,-1)]⟩),
  (scl [51,166,3,-18], ⟨18, 1, [(3,-1),(51,-1),(166,1)]⟩),
  (scl [71,3,-9], ⟨9, 1, [(3,1),(71,-1)]⟩),
  (scl [68,142,49,3,44,35,14], ⟨0, 0, [(3,-2),(35,1),(68,1),(142,1)]⟩),
  (scl [14,6], ⟨0, 0, [(6,-1),(14,1)]⟩),
  (scl [61,49,44,2,29,14], ⟨0, 0, [(2,1),(14,-1),(29,2),(44,-1),(49,-1),(61,-1)]⟩),
  (scl [94,49,2], ⟨0, 0, [(2,-1),(49,1),(94,1)]⟩),
  (scl [70,14,190], ⟨0, 0, [(14,1),(70,1),(190,-1)]⟩),
  (scl [68,49,44,35,29,14,190], ⟨0, 0, [(14,1),(29,1),(68,1),(190,-1)]⟩),
  (scl [71,49,14,190], ⟨0, 0, [(14,1),(49,1),(71,1),(190,-1)]⟩),
  (scl [24,220], ⟨0, 0, [(24,1),(220,-1)]⟩),
  (scl [5,25], ⟨0, 0, [(5,-1),(25,1)]⟩),
  (scl [44,22,220], ⟨0, 0, [(22,1),(220,-1)]⟩),
  (scl [23,220], ⟨0, 0, [(23,1),(220,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [33,15], ⟨0, 0, [(15,-1),(33,1)]⟩),
  (scl [26,15,-28], ⟨28, 1, [(15,1),(26,-1)]⟩),
  (scl [75,51,49,44,2,35,25,18], ⟨0, 0, [(2,1),(25,-1),(44,-1),(51,1),(75,-1)]⟩),
  (scl [75,51,49,44,2,34,24,18], ⟨0, 0, [(2,1),(18,-1),(24,-1),(34,1),(49,1),(75,-1)]⟩),
  (scl [32,26,18], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [51,49,44,27,18], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [51,104,49,44,2,17], ⟨0, 0, [(2,1),(17,-1),(44,-1),(49,-1),(51,2),(104,-2)]⟩),
  (scl [64,49,2,38,29,17], ⟨0, 0, [(2,1),(17,-2),(29,3),(49,-2),(64,1)]⟩),
  (scl [71,49,2,29,17], ⟨0, 0, [(2,1),(17,-1),(29,1),(49,-1),(71,-1)]⟩),
  (scl [32,24], ⟨0, 0, [(24,-1),(32,1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [95,2,37,24,15,8], ⟨0, 0, [(15,-1),(95,1)]⟩),
  (scl [81,98,49,2,37,24,15,8], ⟨0, 0, [(8,1),(15,-1),(98,-1)]⟩),
  (scl [81,96,49,2,37,24,15,8], ⟨0, 0, [(49,1),(81,1),(96,-1)]⟩),
  (scl [81,97,49,2,24,15], ⟨0, 0, [(2,1),(15,-1),(97,-1)]⟩),
  (scl [81,100,49,2,37,24,15,8], ⟨0, 0, [(2,1),(8,-1),(37,-1),(49,1),(100,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [81,101,49,2,24,15], ⟨0, 0, [(2,1),(15,-1),(81,-1),(101,-1)]⟩),
  (scl [104,49,2,24,18,8], ⟨0, 0, [(2,1),(18,-1),(104,-1)]⟩),
  (scl [70,49,2,34,24,18], ⟨0, 0, [(2,1),(18,-1),(24,-1),(34,1),(49,1),(70,-1)]⟩),
  (scl [45,2,14,-144], ⟨144, 1, [(2,1),(14,1),(45,1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [47,26,9], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [-67,3,26], ⟨67, 1, [(3,1),(26,-1)]⟩),
  (scl [104,81,163,25,15], ⟨0, 0, [(15,-1),(25,1),(104,-1)]⟩),
  (scl [81,47,3,45,9], ⟨0, 0, [(3,-1),(45,1),(47,1),(81,1)]⟩),
  (scl [71,-3,9], ⟨3, 1, [(9,1),(71,1)]⟩),
  (scl [75,51,69,49,2,33,17,8], ⟨0, 0, [(2,1),(8,-1),(17,-1),(33,1),(51,1),(75,-1)]⟩),
  (scl [71,75,51,49,2,33,17,8], ⟨0, 0, [(8,-1),(33,1),(49,1),(51,1),(71,1),(75,-1)]⟩),
  (scl [64,2,38,8], ⟨0, 0, [(8,-1),(38,1),(64,1)]⟩),
  (scl [71,75,51,49,2,38,17,8], ⟨0, 0, [(38,1),(49,-1),(51,-1),(71,-1),(75,1)]⟩),
  (scl [51,81,142,186], ⟨0, 0, [(51,-1),(81,1),(142,-2),(186,1)]⟩),
  (scl [76,51,142,49,186], ⟨0, 0, [(49,-1),(51,-1),(76,1),(142,-4),(186,2)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [47,44,26], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [33,11], ⟨0, 0, [(11,-1),(33,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,1)]⟩),
  (scl [24,11], ⟨0, 0, [(11,-1),(24,1)]⟩),
  (scl [23,11], ⟨0, 0, [(11,-1),(23,1)]⟩),
  (scl [25,11], ⟨0, 0, [(11,-1),(25,1)]⟩),
  (scl [51,46,37,11], ⟨0, 0, [(11,-1),(46,1)]⟩),
  (scl [26,11], ⟨0, 0, [(11,-1),(26,1)]⟩),
  (scl [51,49,42,30,8], ⟨0, 0, [(8,1),(30,1),(42,-1),(49,-1),(51,-1)]⟩),
  (scl [75,51,88,163,49,37,9], ⟨0, 0, [(9,-1),(88,-1),(163,1)]⟩),
  (scl [75,51,87,95,163,3,25,9], ⟨0, 0, [(3,-1),(75,1),(95,1)]⟩),
  (scl [75,51,82,163,3,25,9], ⟨0, 0, [(9,-1),(82,1)]⟩),
  (scl [83,3,25], ⟨0, 0, [(25,-1),(83,1)]⟩),
  (scl [89,3,25], ⟨0, 0, [(3,1),(25,-1),(89,-1)]⟩),
  (scl [75,84,163,3,44,9], ⟨0, 0, [(44,1),(75,1),(84,1),(163,-1)]⟩),
  (scl [75,87,98,163,3,44,9], ⟨0, 0, [(87,1),(98,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [75,105,86,163,3,44,25,9], ⟨0, 0, [(3,-1),(25,1),(86,1),(105,-1)]⟩),
  (scl [75,102,86,163,3,44,25,9], ⟨0, 0, [(3,-1),(75,1),(102,1)]⟩),
  (scl [75,103,86,163,3,44,25,9], ⟨0, 0, [(75,1),(103,-1)]⟩),
  (scl [75,105,93,163,3,44,25,9], ⟨0, 0, [(3,-1),(25,1),(75,1),(93,1),(105,-1)]⟩),
  (scl [75,102,93,163,3,44,25,9], ⟨0, 0, [(9,-1),(75,1),(93,2),(102,1)]⟩),
  (scl [75,103,93,163,3,44,25,9], ⟨0, 0, [(75,1),(93,1),(103,-1)]⟩),
  (scl [91,163,3,-166], ⟨166, 1, [(3,1),(91,-1),(163,1)]⟩),
  (scl [75,87,97,163,3,44,9], ⟨0, 0, [(87,1),(97,-1)]⟩),
  (scl [75,87,99,163,3,44,25,9], ⟨0, 0, [(75,1),(99,-1)]⟩),
  (scl [75,87,94,163,3,44,25,9], ⟨0, 0, [(3,-1),(75,1),(94,1)]⟩),
  (scl [75,87,100,163,3,44,25,9], ⟨0, 0, [(44,-1),(75,1),(87,1),(100,-2)]⟩),
  (scl [75,101,87,163,3,44,25,9], ⟨0, 0, [(87,1),(101,-1)]⟩),
  (scl [75,87,96,163,3,44,9], ⟨0, 0, [(87,1),(96,-1)]⟩),
  (scl [-91,92,3,44,25], ⟨91, 1, [(3,1),(25,-1),(44,-1),(92,1)]⟩),
  (scl [44,32,10], ⟨0, 0, [(10,-1),(32,1)]⟩),
  (scl [75,87,97,49,44,37,10,190], ⟨0, 0, [(87,1),(97,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [75,87,98,49,44,37,10,190], ⟨0, 0, [(87,1),(98,-1)]⟩),
  (scl [75,87,99,49,44,37,10,190], ⟨0, 0, [(87,1),(99,-1)]⟩),
  (scl [75,87,94,49,44,37,10,190], ⟨0, 0, [(10,-1),(87,2),(94,1)]⟩),
  (scl [75,87,100,44,37,10,190], ⟨0, 0, [(44,-1),(75,1),(87,1),(100,-2)]⟩),
  (scl [75,101,87,49,44,37,10,190], ⟨0, 0, [(87,1),(101,-1)]⟩),
  (scl [75,87,96,44,37,190], ⟨0, 0, [(87,1),(96,-1)]⟩),
  (scl [75,87,95,44,37,190], ⟨0, 0, [(87,1),(95,1)]⟩),
  (scl [88,49,44,37,10,190], ⟨0, 0, [(44,1),(88,-1)]⟩),
  (scl [75,4,105,86,49,37,10,190], ⟨0, 0, [(4,-1),(10,1),(86,1),(105,-1)]⟩),
  (scl [75,4,102,86,49,37,10,190], ⟨0, 0, [(4,-1),(75,1),(102,1)]⟩),
  (scl [75,4,103,86,49,37,10,190], ⟨0, 0, [(75,1),(103,-1)]⟩),
  (scl [4,82,49,37,10,190], ⟨0, 0, [(4,-1),(82,1)]⟩),
  (scl [75,4,105,93,49,37,10,190], ⟨0, 0, [(4,-1),(10,1),(49,-1),(75,1),(93,1),(105,-1)]⟩),
  (scl [75,4,102,93,49,37,10,190], ⟨0, 0, [(10,-1),(75,1),(93,2),(102,1)]⟩),
  (scl [75,4,103,93,49,37,10,190], ⟨0, 0, [(75,1),(93,1),(103,-1)]⟩),
  (scl [83,10,190], ⟨0, 0, [(10,-1),(83,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [89,10,190], ⟨0, 0, [(10,-1),(89,-1),(190,1)]⟩),
  (scl [90,49,10,190], ⟨0, 0, [(10,-1),(49,-1),(90,-1),(190,1)]⟩),
  (scl [4,84,49,37,26,10,190], ⟨0, 0, [(26,-1),(84,1)]⟩),
  (scl [4,91,49,37,10,190,-188], ⟨188, 1, [(4,1),(10,-2),(37,1),(49,-1),(91,-1),(190,2)]⟩),
  (scl [4,91,49,37,190,-191], ⟨191, 1, [(4,3),(37,1),(49,1),(91,-1),(190,2)]⟩),
  (scl [4,91,49,37,190,-189], ⟨189, 1, [(4,1),(37,3),(49,-1),(91,1),(190,2)]⟩),
  (scl [4,91,49,37,190,-192], ⟨192, 1, [(4,1),(37,1),(49,-1),(91,-1),(190,2)]⟩),
  (scl [4,91,49,37,190,-187], ⟨187, 1, [(4,-1),(37,1),(49,1),(91,-1),(190,2)]⟩),
  (scl [4,-91,92,10], ⟨91, 1, [(4,1),(10,-1),(92,1)]⟩),
  (scl [72,74,51,49,2,34,24,8], ⟨0, 0, [(34,-1),(49,-1),(51,1),(72,1),(74,1)]⟩),
  (scl [72,75,51,49,2,34,24,8], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [70,51,104,49,2,34,24,8], ⟨0, 0, [(8,-1),(24,1),(49,-1),(51,1),(70,1),(104,-1)]⟩),
  (scl [74,51,68,49,2,34,8], ⟨0, 0, [(2,-2),(49,1),(51,1),(68,1),(74,2)]⟩),
  (scl [74,51,68,49,2,35,24,8], ⟨0, 0, [(2,-3),(8,-1),(24,1),(49,2),(51,2),(68,1),(74,3)]⟩),
  (scl [51,65,49,2,35,24,8], ⟨0, 0, [(35,-1),(65,1)]⟩),
  (scl [72,75,51,49,2,35,24,8], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [72,74,51,49,2,35,24,8], ⟨0, 0, [(2,-1),(8,1),(35,-1),(72,2),(74,1)]⟩),
  (scl [51,40,15], ⟨0, 0, [(15,-1),(40,1)]⟩),
  (scl [51,65,49,2,24,15,8], ⟨0, 0, [(15,-1),(24,-2),(49,2),(51,-1),(65,3)]⟩),
  (scl [51,66,49,2,24,15,8], ⟨0, 0, [(15,-2),(24,-1),(49,1),(51,1),(66,3)]⟩),
  (scl [74,51,68,49,2,24,15,8], ⟨0, 0, [(2,-1),(8,1),(15,-1),(68,2),(74,1)]⟩),
  (scl [72,74,51,49,2,24,15,8], ⟨0, 0, [(2,-1),(8,1),(15,-1),(72,2),(74,1)]⟩),
  (scl [72,75,51,49,2,24,15,8], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [70,51,98,49,2,24,15,8], ⟨0, 0, [(8,1),(15,-1),(98,-1)]⟩),
  (scl [70,51,100,49,2,24,15,8], ⟨0, 0, [(8,-1),(24,1),(70,1),(100,-1)]⟩),
  (scl [70,51,96,49,2,24,15,8], ⟨0, 0, [(8,-1),(24,1),(51,1),(70,1),(96,-1)]⟩),
  (scl [70,51,95,49,2,24,15,8], ⟨0, 0, [(2,-1),(8,-1),(24,1),(51,1),(70,1),(95,1)]⟩),
  (scl [51,163,49,3,44,15,-213], ⟨213, 1, [(3,3),(15,1),(44,1),(49,1),(51,1),(163,1)]⟩),
  (scl [51,163,49,3,44,15,-187], ⟨187, 1, [(3,-1),(15,1),(44,1),(49,1),(51,1),(163,1)]⟩),
  (scl [51,163,49,3,44,15,-214], ⟨214, 1, [(3,1),(15,1),(44,-1),(49,1),(51,1),(163,1)]⟩),
  (scl [51,163,49,3,44,15,-212], ⟨212, 1, [(3,1),(15,3),(44,-1),(49,-1),(51,3),(163,3)]⟩),
  (scl [70,51,163,49,3,44,15,-188], ⟨188, 1, [(3,-1),(15,1),(44,-1),(49,-1),(51,1),(70,2),(163,1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [163,15,-211], ⟨211, 1, [(15,1),(163,1)]⟩),
  (scl [102,97,49], ⟨0, 0, [(97,1),(102,1)]⟩),
  (scl [51,120,49,34,24,18,8], ⟨0, 0, [(18,-1),(34,1),(120,-1)]⟩),
  (scl [51,119,49,24,18,8], ⟨0, 0, [(18,-1),(24,1),(49,-1),(51,2),(119,-3)]⟩),
  (scl [4,61,49,26,18,10], ⟨0, 0, [(4,1),(10,-1),(18,1),(26,-1),(49,-1),(61,-1)]⟩),
  (scl [51,49,2,37,24,18,8,-184], ⟨184, 1, [(2,3),(8,2),(18,2),(24,-2),(37,-3),(49,2),(51,2)]⟩),
  (scl [51,49,2,37,24,18,8,-182], ⟨182, 1, [(2,3),(8,1),(18,4),(24,-1),(37,-3),(49,1),(51,4)]⟩),
  (scl [51,161,49,44,-18], ⟨18, 1, [(44,-1),(49,-1),(51,-1),(161,1)]⟩),
  (scl [70,49,2,24,14,8,-182], ⟨182, 1, [(2,4),(8,1),(14,4),(24,-2),(49,2),(70,-1)]⟩),
  (scl [51,104,49,2,24,14], ⟨0, 0, [(2,1),(14,-1),(49,-1),(51,1),(104,-1)]⟩),
  (scl [65,14], ⟨0, 0, [(14,-1),(65,1)]⟩),
  (scl [30,9,-127], ⟨127, 1, [(9,1),(30,1)]⟩),
  (scl [61,68,81,2,14], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [70,61,104,81,2,35], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [81,103,163,35,14], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [61,102,166,3,18], ⟨0, 0, [(18,-1),(102,1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [164,161,44,-165], ⟨165, 1, [(44,-3),(161,1),(164,1)]⟩),
  (scl [51,29,15,9], ⟨0, 0, [(9,1),(15,-1),(29,1),(51,-1)]⟩),
  (scl [51,68,2,38,25,15,8], ⟨0, 0, [(2,-1),(8,1),(38,1),(51,-1),(68,1)]⟩),
  (scl [74,51,2,38,25], ⟨0, 0, [(25,-1),(38,-1),(51,1),(74,1)]⟩),
  (scl [71,73,51,2,38,25,15,8], ⟨0, 0, [(15,-1),(38,2),(51,-1),(73,1)]⟩),
  (scl [4,61,-49,37,10], ⟨49, 1, [(4,1),(10,-1),(37,1),(61,-1)]⟩),
  (scl [77,142,17], ⟨0, 0, [(17,-1),(77,-1),(142,1)]⟩),
  (scl [73,142,17], ⟨0, 0, [(17,-1),(73,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [228],[309,13]),
  (scl [-48],[311,339]),
  (scl [-79],[311,342]),
  (scl [-80],[311,343]),
  (scl [-74,-17],[311,346]),
  (scl [-72,-17,-13],[312,349]),
  (scl [-67,-17,-8],[312,311,355]),
  (scl [-35,-13],[311,356]),
  (scl [2,-8],[312,357]),
  (scl [-44,-13,-8],[310,358]),
  (scl [-144,-8],[312,310,359]),
  (scl [-71,-34,-17,-13,-8],[312,310,360]),
  (scl [-95,-17,-13],[312,311,361]),
  (scl [-96,-17,-13],[312,311,362]),
  (scl [-141,-34,-13,20],[311,364]),
  (scl [55,-2,-17,-8],[311,365]),
  (scl [-81,-2,-25,-17,-8],[311,368]),
  (scl [-67,-17,-13],[312,311,370]),
  (scl [-66,-17],[311,371]),
  (scl [-29,-18,-13],[311,379]),
  (scl [-26,-13],[311,380]),
  (scl [-31,-18,-9],[311,387]),
  (scl [-26,-14],[311,389]),
  (scl [-27,-9],[311,390]),
  (scl [-44,-9,163],[312,395]),
  (scl [-44,-25,-18,-9,161],[311,396]),
  (scl [-29,-18,-14],[311,398]),
  (scl [-164,-163,-44,-18,-14,-9,25],[311,399])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-18,-14,37],[311,444]),
  (scl [-102,-2],[311,455]),
  (scl [-103,-2],[311,456]),
  (scl [-70,-81,-2,-34,-18,-8],[311,461]),
  (scl [-72,-2,-34,-24,-18,-8,-183],[311,462]),
  (scl [-26,-8],[311,464]),
  (scl [-67,-2,-38,-25],[311,465]),
  (scl [-35,-10],[311,469]),
  (scl [-71,-42,-32,-20],[312,500]),
  (scl [-104,-23],[312,311,513]),
  (scl [-46,-20],[311,514]),
  (scl [-105,-22],[311,515]),
  (scl [-104,-22],[311,516]),
  (scl [-49,-44,-37,-14,162],[312,518]),
  (scl [-105,-37,-18,-14],[310,519]),
  (scl [-102,-49,-44,-37,-18,-14],[312,520]),
  (scl [-104,-18,-14],[312,521]),
  (scl [-103,-49,-44,-37,-18,-14],[312,522]),
  (scl [-116,-44,-24],[311,527]),
  (scl [-24,-13],[310,530]),
  (scl [-102,-142,-22],[311,531]),
  (scl [-103,-142,-22],[311,532]),
  (scl [-44,-37,-23,-13,159],[312,535]),
  (scl [-44,-37,-23,-17,-13,155],[312,311,536]),
  (scl [-44,-13,142],[312,537]),
  (scl [-44,-37,-23,-13,157],[312,538]),
  (scl [-44,-37,-23,-17,-13,156],[312,539]),
  (scl [-104,-37],[312,311,540])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-102,-142,-44,-37,-13],[311,541]),
  (scl [-103,-142,-44,-37,-13],[311,542]),
  (scl [91,-85],[311,543]),
  (scl [-102,-37,-23],[311,544]),
  (scl [-70,-2,-17],[310,549]),
  (scl [-47,-17],[311,551]),
  (scl [-39,-20,-13],[311,558]),
  (scl [-81,-101,-2,-17,-13,144],[311,561]),
  (scl [-126,-2,-13,144],[311,562]),
  (scl [-69,-163,-3,-42,-17,-123,-183],[312,567]),
  (scl [-104,-101,-2,-30,-17,-13,-8],[311,577]),
  (scl [-81,-2,-30,-13],[311,579]),
  (scl [-105,-23,-13],[311,580]),
  (scl [-69,-98,-42,-37,-22,-13],[312,586]),
  (scl [-69,-94,-37,-22,-17,-13],[312,587]),
  (scl [-69,-99,-37,-22,-17,-13],[312,588]),
  (scl [44,-142,-13],[312,589]),
  (scl [-126,-69,-42,-37,-17,-13],[312,591]),
  (scl [-77,-47,-8,144],[311,596]),
  (scl [-142,-2],[310,597]),
  (scl [-121,-2,-13],[311,598]),
  (scl [-122,-2,-13],[311,599]),
  (scl [-68,-42,-34],[312,311,603]),
  (scl [-3,-42,-34,-30,-13],[311,604]),
  (scl [-42,-34,-29],[311,605]),
  (scl [-68,-3,-34],[311,606]),
  (scl [-42,-2,-34,-23],[311,609]),
  (scl [-47,-44,-34],[311,611])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-27,-13],[311,614]),
  (scl [-43],[311,615]),
  (scl [-100,-17,-13],[312,618]),
  (scl [-67,-42,-13],[312,620]),
  (scl [-125,-13],[309,621]),
  (scl [-78,-18,-13],[312,624]),
  (scl [78,-55,-13],[311,626]),
  (scl [-44,-34,-18,-13,161],[311,627]),
  (scl [-75,-142,-34,-13,141],[311,629]),
  (scl [-34,-20,-13,141],[311,631]),
  (scl [-97,-42,-22,-13],[312,632]),
  (scl [-42,-20,-13,142],[312,633]),
  (scl [-81,-20,-14],[312,635]),
  (scl [-17,42],[311,636]),
  (scl [-49,-2,-20,143],[311,637]),
  (scl [85,-2,-17],[311,638]),
  (scl [-42,-9,96],[312,648]),
  (scl [-42,-20,-9,163],[312,649]),
  (scl [-3,-35,-29,-20,-9,186],[312,658]),
  (scl [-78,-17,-9],[312,670]),
  (scl [-141,-142,-3],[312,677]),
  (scl [-30,-20,-14],[311,699]),
  (scl [-66,-14],[311,700]),
  (scl [-142,-49,-3,-35,-9],[311,702]),
  (scl [-37,-20,-14],[311,706]),
  (scl [-38,-20,-10],[311,709]),
  (scl [-49,-41],[308,713]),
  (scl [-81,-161,-142],[311,719])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-105,-2,142],[311,721]),
  (scl [-30,-20,-8],[311,725]),
  (scl [-3,-45,-20,-183,184],[311,726]),
  (scl [-3,-45,-20,-14,-183,185],[311,727]),
  (scl [-3,-45,-20,-183,182],[311,728]),
  (scl [-31,-20,-9],[311,730]),
  (scl [-5,-142,-49,-44,-20],[311,734]),
  (scl [-72,-42,-2],[311,747]),
  (scl [-69,-104,-42,-2,-34,-13,-8],[311,748]),
  (scl [-113,108],[311,755]),
  (scl [-75,-17,-9],[312,311,758]),
  (scl [-47,-14],[311,759]),
  (scl [-127],[311,309,768]),
  (scl [-45,-2,-34],[312,774]),
  (scl [-78,-81,-45],[311,779]),
  (scl [-70,-54],[306,781]),
  (scl [-2,-9],[312,782]),
  (scl [-102,-163,-25,-15],[311,790]),
  (scl [-4,75,-10],[311,794]),
  (scl [-49,-32,-15],[311,796]),
  (scl [75,-3,-44,-25],[311,798]),
  (scl [-74,-14],[311,800]),
  (scl [-75,44,-49,-3,-9],[311,805]),
  (scl [-75,-2,-10],[311,806]),
  (scl [44,-163,-9],[312,810]),
  (scl [-103,-166,-49,-37,-24,-18],[312,811]),
  (scl [-142,-3,-38,-9,186],[312,812]),
  (scl [-36],[311,816])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-25,-14],[310,820]),
  (scl [-4,-49,-187,193],[311,824]),
  (scl [-10,26],[311,825]),
  (scl [-47,-41,-38],[311,832]),
  (scl [-73,-47],[311,833]),
  (scl [-42,-14],[311,837]),
  (scl [-49,-44,-18,-184,183],[311,840]),
  (scl [-3,-18,166],[311,841]),
  (scl [-49,-3,-44,-18,164],[311,842]),
  (scl [-166,-3,18],[311,844]),
  (scl [-49,-44,-2,-29,-14],[312,848]),
  (scl [-26,-15],[310,858]),
  (scl [-75,-49,-44,-2,-35,-25,-18],[311,859]),
  (scl [-75,-49,-44,-2,-34,-24,-18],[311,860]),
  (scl [-49,-44,-27,-18],[311,862]),
  (scl [-104,-49,-44,-2,-17],[311,863]),
  (scl [-75,-69,-49,-2,-33,-17,-8],[311,883]),
  (scl [-71,-75,-49,-2,-33,-17,-8],[311,884]),
  (scl [-71,-75,-49,-2,-38,-17,-8],[311,886]),
  (scl [-81,-142,-186],[311,887]),
  (scl [-76,-142,-49,-186],[311,888]),
  (scl [-46,-37,-11],[311,895]),
  (scl [-49,-42,-30,-8],[311,897]),
  (scl [-75,-88,-163,-49,-37,-9],[311,898]),
  (scl [-75,-87,-95,-163,-3,-25,-9],[311,899]),
  (scl [-75,-82,-163,-3,-25,-9],[311,900]),
  (scl [-72,-74,-49,-2,-34,-24,-8],[311,946]),
  (scl [-72,-75,-49,-2,-34,-24,-8],[311,947])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-70,-104,-49,-2,-34,-24,-8],[311,948]),
  (scl [-74,-68,-49,-2,-34,-8],[311,949]),
  (scl [-74,-68,-49,-2,-35,-24,-8],[311,950]),
  (scl [-65,-49,-2,-35,-24,-8],[311,951]),
  (scl [-72,-75,-49,-2,-35,-24,-8],[311,952]),
  (scl [-72,-74,-49,-2,-35,-24,-8],[311,953]),
  (scl [-40,-15],[311,954]),
  (scl [-65,-49,-2,-24,-15,-8],[311,955]),
  (scl [-66,-49,-2,-24,-15,-8],[311,956]),
  (scl [-74,-68,-49,-2,-24,-15,-8],[311,957]),
  (scl [-72,-74,-49,-2,-24,-15,-8],[311,958]),
  (scl [-72,-75,-49,-2,-24,-15,-8],[311,959]),
  (scl [-70,-98,-49,-2,-24,-15,-8],[311,960]),
  (scl [-70,-100,-49,-2,-24,-15,-8],[311,961]),
  (scl [-70,-96,-49,-2,-24,-15,-8],[311,962]),
  (scl [-70,-95,-49,-2,-24,-15,-8],[311,963]),
  (scl [-163,-49,-3,-44,-15,213],[311,964]),
  (scl [-163,-49,-3,-44,-15,187],[311,965]),
  (scl [-163,-49,-3,-44,-15,214],[311,966]),
  (scl [-163,-49,-3,-44,-15,212],[311,967]),
  (scl [-70,-163,-49,-3,-44,-15,188],[311,968]),
  (scl [-120,-49,-34,-24,-18,-8],[311,971]),
  (scl [-119,-49,-24,-18,-8],[311,972]),
  (scl [-4,-49,-26,-18,-10],[312,973]),
  (scl [-49,-2,-37,-24,-18,-8,184],[311,974]),
  (scl [-49,-2,-37,-24,-18,-8,182],[311,975]),
  (scl [-161,-49,-44,18],[311,976]),
  (scl [-104,-49,-2,-24,-14],[311,978])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-30,-9],[1117,980]),
  (scl [-68,-81,-2,-14],[312,981]),
  (scl [-70,-104,-81,-2,-35],[312,982]),
  (scl [-102,-166,-3,-18],[312,984]),
  (scl [-29,-15,-9],[311,986]),
  (scl [-68,-2,-38,-25,-15,-8],[311,987]),
  (scl [-74,-2,-38,-25],[311,988]),
  (scl [-71,-73,-2,-38,-25,-15,-8],[311,989]),
  (scl [-4,49,-37,-10],[312,990]),
  (scl [-241,-242,-243],[305,306,308,995,996,307,993,155,225,270,301,303,12,20,334,485,486,1089,11,10,332,1090,317,1040,651,9]),
  (scl [-13,-71,-17,-20,-242],[305,304,993,994,643,1090,716,673,332,695,1031,507,334,317,547,593,1088,1002,1068,652,9,8,653,49,52,17,546,501,1049,1050,23]),
  (scl [-224,-225,-17,-20,-81,-243],[993,994,304,1090,716,673,695,1031,507,33,107,17,715,502,1068,732,1097,481,8]),
  (scl [-49,224,-17,-20,-81],[305,642,1090,332,334,715,511,1068,1093,1001,9]),
  (scl [-142,224,-17,-20],[305,332,334,1068,712,1001,1115,9]),
  (scl [-9,142,49,-225,-71,-17,-20,76],[994,310,993,507,1031,17,1090,716,757,669,594,571,634,385,388,1017,397,882,1115,1096,394,657,681,14,216,19,683,684,685,686,687,985,2]),
  (scl [-17,-20,-81,-242,-243],[306,994,305,993,1089,634,1031,507,486,334,348,332,1090,642,716,643,1199,10,1200,1201,691,17,1202,1203,9,1001,780,1022,1023,1105,671,692,428,23,662,690,223,19,663,665,666,667,443,438,689,5]),
  (scl [-9,163,-75,2,-49,223,6],[304,1017,433,477,1127,8]),
  (scl [-225,-20,-81,-242,-243],[308,993,994,305,1078,485,1204,11,131,695,1031,507,334,57,176,179,17,483,1103,715,1068,712,1001,682,1205,9,766,1135,669,675,16]),
  (scl [-20,-81,-242,-243],[308,306,305,1117,994,993,1132,310,348,334,485,486,507,1031,634,1089,1204,11,131,1206,10,317,319,1000,373,1013,1040,554,560,1077,1055,9,318,320,1001,576,1106,1022,1023,1068,1105,639,740,23,715,363,17,271,259,261,15,476,14,381,382,722,19]),
  (scl [-46,37,32,230,225],[306,1117,1132,526,765,787,803,834,10,319,554,15]),
  (scl [-47,75,-8,236,225,76],[306,1003,1001,494,1054,1067,1116,788,1137,19,10,740]),
  (scl [-13,-49,-8,229,-81],[1117,310,661,404,576,1026,1001,320,318,1040,1077,1060,14]),
  (scl [-14,-49,-104,-8,231],[1078,1103,483,1001,446,1138,1188,16,780]),
  (scl [-49,-104,-8,230,231,229,225,-81],[306,1132,1078,1048,374,483,696,1103,1210,1211,10,822,823,831,857,1167,15,16,401]),
  (scl [-8,142,230,240,236,232,231,229,225,-81],[994,348,1001,374,1022,1023,1105,23,1048,1208,1212,17,745,1209]),
  (scl [-47,13,225],[306,1116,788,10]),
  (scl [-46,13,225],[306,526,787,10]),
  (scl [-9,142,240,232,231,229,225,223,-81],[304,994,310,306,1078,317,385,388,1016,397,433,477,731,1121,828,1189,8,657,1214,1215,17,483,1103,655,789,14,1133,10,823,791,792,16,1017,1122,880,23])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-10,225],[306,373,383,1135,10,1144]),
  (scl [-11,225],[306,403,744,785,10]),
  (scl [-8,230,240,236,232,231,229,225,-81],[1001,1213,1068]),
  (scl [-226,-81,-242,-243],[307,993,305,304,994,1132,1207,12,77,120,166,231,244,249,252,256,239,1217,1218,1219,9,317,391,433,477,680,1121,828,1216,1214,1215,8,1152,17,548,1131,1100,696,701,15]),
  (scl [-3,230,186,-142,-49,-9],[1132,701,696,680,391,548,1131,1100,15]),
  (scl [-42,13,225],[306,823,1138,10]),
  (scl [-44,240,-49,-14,-18],[1021,1035,1037,1036,1038,23]),
  (scl [44,-229,41,45,-37,42,-9,-227],[1078,993,304,828,1121,731,477,433,1129,16,80,564,8]),
  (scl [-49,-14,-18,42,-9,-227,-243],[310,993,1133,1021,1189,397,1016,388,385,483,1103,655,789,705,14,1224,280,1223]),
  (scl [-9,225,226,-227,-81,-243],[308,306,310,994,993,304,317,385,388,1016,397,433,477,1121,828,1189,1214,1215,1222,1090,11,384,10,1021,1037,1133,1035,821,1225,1014,1015,1019,14,17,280,81,8,1140,843,1192,983,23]),
  (scl [49,13,225,-81,-242,-243],[307,306,308,994,305,993,310,1220,1222,1090,11,384,10,1021,821,601,1035,476,457,1019,1037,1133,1015,867,347,1215,1214,1207,12,1226,1218,1217,348,1198,17,302,147,9,318,320,1001,411,412,418,426,23,19,280,423,14,429,430,431,420,421,422,424,425,1114,24]),
  (scl [-240,-49,-14,-18,9,11,10,-227,-242,-243],[993,305,310,1021,601,476,457,1019,1133,1015,151,280,9,318,320,1001,14,668,1185,1186,517,1034,1139,440,441,3]),
  (scl [13,225,-81,-242,-243],[307,308,306,1078,993,305,1207,12,1220,1226,1218,1217,1222,1090,11,377,384,484,10,1021,1037,1035,1227,483,1228,1223,16,153,9,411,412,23]),
  (scl [-8,240,142,-37,-81],[1048,1001,411,412,1105,23]),
  (scl [-102,229,223,-17,-37,-13],[304,310,316,575,476,457,1077,600,550,547,1040,1013,1022,1052,8,14,559]),
  (scl [-103,229,223,-17,-37,-13],[304,310,316,575,1090,476,457,1077,600,550,547,1040,1013,1023,582,8,14,559]),
  (scl [240,-37,225,-81,-242,-243],[307,308,305,993,310,1207,1229,1220,1000,821,11,622,316,575,1048,476,457,1077,1040,1013,12,1226,1218,1217,1230,9,43,136,1231,1232,23,1032,1061,14]),
  (scl [-37,225,-81,-242,-243],[307,308,993,305,1229,1000,1207,12,1220,1226,1218,1217,821,11,505,363,1233,151,280,9,1210]),
  (scl [-17,34,49,-8,37,32,38,35,33,-227,-81,-242],[994,993,1132,1001,338,1054,1008,17,367,286,15]),
  (scl [-8,-18,-13,-227,-81,-242],[994,1078,993,1082,1083,867,625,482,377,347,344,330,348,1001,1002,628,453,427,19,294,17,483,1210,16,274]),
  (scl [-18,225,-81,-242,-243],[307,305,993,994,1078,1229,330,1207,12,1220,1226,1218,1217,348,344,347,377,482,1082,625,867,1236,9,153,147,148,17,483,498,546,16,19,1007,1045,1085]),
  (scl [225,-81,-242,-243],[307,1117,308,994,993,305,1220,1207,12,1217,1218,1226,1229,319,1000,554,560,1234,1237,11,338,1054,501,546,17,1235,147,9]),
  (scl [-13,240,232,224,226,-227,-81,-242],[305,308,994,317,373,744,9,1001,1236,1068,11,1230,338,1054,501,17,546]),
  (scl [-33,235,-75,-8,-49,68,-17],[1001,1053,672,999,688,1011,761,1150,1149,18]),
  (scl [-8,-49,68,-17,13,240,236,230,-225,-227,76],[1117,310,993,1132,506,501,696,498,495,1090,669,571,488,688,1011,997,318,320,1001,374,576,999,404,661,660,1022,1023,1068,1105,671,672,1053,23,19,1148,668,14,186,1240,15,707,885,1151,18]),
  (scl [-17,13,240,236,232,230,224,-225,-227,-81],[994,305,348,332,338,997,1054,616,369,17,495,498,1241,9,1115,1096,19]),
  (scl [-9,14,-44,-49,-18,223],[304,434,433,477,1121,1017,8,1141,808,799]),
  (scl [-10,-44,39,-18,230],[1132,401,1028,708,767,821,15,919])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-81,-242,-243],[305,1078,994,308,993,307,1207,12,1220,1238,100,65,222,200,206,211,215,1239,1242,11,344,377,468,482,484,625,17,483,696,16,1223,1243,1244,9,1001,780,1022,1023,1068,1105,874,23]),
  (scl [-225,17,-242,-243],[995,996,993,308,307,1245,20,182,213,11,12,485]),
  (scl [9,-18,225,-242,-243],[994,1078,307,993,995,996,305,306,1245,20,485,12,290,377,344,484,482,625,297,17,483,16,149,384,1218,1217,9,1002,10,1223,1228]),
  (scl [-18,225,-242,-243],[995,996,307,993,994,1078,1245,20,344,377,482,484,485,625,12,83,290,297,17,483,16,1247,1225,1243]),
  (scl [-9,41,45,-20,231,225],[1078,317,731,1222,714,16]),
  (scl [17,-242,-243],[995,996,308,993,307,994,305,1078,306,1245,20,1246,1217,1218,1248,11,129,254,266,269,12,486,507,1031,17,483,1103,1249,9,1001,1091,692,717,714,16,330,446,10]),
  (scl [-20,-13,-17,-237,-242],[993,994,1090,1054,338,1199,1088,1202,534,154,503,17,546]),
  (scl [-13,-17,81,-242],[995,996,307,993,305,994,616,1054,338,332,20,317,1251,12,149,297,9,17,1001,546,1092,501,751]),
  (scl [-8,34,37,-20,230,-42],[1132,523,504,488,374,651,15,315]),
  (scl [-242,-243],[1132,305,994,307,993,995,996,1245,20,1250,332,338,1054,616,1090,488,1252,1222,109,222,213,224,12,17,504,523,506,501,1253,9,391,680,15]),
  (scl [-49,224,13,-20,-225,-17,-243],[996,995,993,305,1132,1202,1090,523,504,488,616,332,715,506,20,501,221,1253,9,391,680,15]),
  (scl [224,13,-20,-225,-17,-243],[994,996,995,305,993,1090,616,1054,997,338,332,1202,1255,17,691,224,20,348,642,643,1203,9,1001,651,1022,1023,1105,671,692,428,23,662,693,223,19,665,667,663,666,443,438,689,5]),
  (scl [-224,-20,-17,-225,-243],[995,996,993,1200,109,20]),
  (scl [-20,-225,-17,-243],[1090,1257,1202,1256,1088]),
  (scl [-13,-225,-17,-243],[995,996,307,994,305,993,1054,338,1258,12,207,17,214,20,100,616,332,317,546,9,501,1001,1210,1048,411,412,622,1105,280,23]),
  (scl [240,105,-8,13,-81,230,232,224,-227,-225,-17],[1117,994,993,310,1001,1023,1022,1054,338,17,660,661,404,576,320,318,1090,669,571,1242,23,187,1148,14,668]),
  (scl [-8,142,-225,-17,-243],[995,996,307,994,1117,993,310,1132,1054,338,1258,12,207,17,1259,506,501,696,214,20,195,100,1090,669,571,488,318,320,1001,374,576,404,661,660,1105,1260,280,14,315,329,15]),
  (scl [142,-225,-17,-243],[995,996,307,994,305,993,304,310,1054,338,1258,12,207,17,498,495,214,20,348,100,1090,669,571,673,616,573,997,332,1261,9,385,388,397,433,1121,1189,1115,1096,655,19,62,187,8,657,575,14]),
  (scl [-225,-17,-243],[307,996,995,994,305,304,993,673,616,573,1054,997,338,332,1258,12,214,100,207,195,20,17,348,495,498,1262,1068,1152,1001,9,433,1115,1096,1221,19,8,62]),
  (scl [-49,-8,-227,-17,-243],[306,1117,310,993,576,575,1001,1092,1068,320,318,333,331,1263,10,1040,1090,669,571,545,546,660,501,14,751,1230,280]),
  (scl [-8,-227,-17,-243],[306,1117,994,996,995,1132,993,310,333,331,1263,10,1010,998,560,554,552,1040,319,1090,669,571,488,688,1054,1011,338,318,320,1001,1003,576,1008,1053,754,575,1083,1264,363,17,418,298,20,1060,1056,367,664,15,282,272,18,14,578]),
  (scl [-22,223,-13,-17],[304,547,673,573,472,559,8]),
  (scl [-23,-39,223,4,5,6],[304,553,557,8]),
  (scl [29,30,23,31,22,229,24,-17],[310,1090,669,571,575,14]),
  (scl [-29,142,-39,223,4,-17],[304,673,573,657,556,8]),
  (scl [49,-81,230,229,223,-224,-227,-13,-17],[1117,994,993,1132,304,1266,369,1010,998,560,554,552,547,1040,319,317,1090,488,688,673,573,1054,1011,338,363,17,505,144,15,326,555,529,585,1267,1269,1268,1060,8,845,569,18]),
  (scl [-227,-17,-243],[306,305,993,996,995,304,333,331,1263,10,547,1040,317,673,616,573,332,1265,9,43,137,140,150,20,1266,1270,336,545,546,501,457,1268,553,475,8]),
  (scl [-23,-223,-20,-13,-17],[993,994,1090,1088,1040,651,652,653,1202,712,716,1054,338,1030,372,581,23,48,17,546,502,501,1043,1044,1046,1047,533,1])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [29,229,-20,-13,-17],[304,993,994,996,995,1090,1088,1040,651,652,653,645,1202,1068,716,757,594,1079,1006,1005,547,673,573,1054,338,814,8,1272,1268,1033,1087,1041,1042,23,48,50,51,17,20,499,508,512,642,22,510]),
  (scl [-29,-20,-13,-17],[1117,994,1132,993,996,995,304,1090,1088,1202,1068,523,560,554,547,319,488,673,573,1054,338,316,336,354,17,15,152,47,20,8,595]),
  (scl [-17,-243],[306,307,304,993,994,996,995,331,333,338,1054,573,1090,673,1263,10,1040,547,1271,12,716,1088,651,1068,1202,652,653,1274,814,1273,8,44,46,45,17,20,546,642,501,643,1049,1050,23]),
  (scl [-224,-20,-243],[308,993,996,995,994,306,1275,485,11,1031,507,486,91,130,128,20,17,1089,715,10,1065,546,714,1086,717]),
  (scl [-49,-240,142,42,44,40,-226,-20],[1078,996,995,993,483,1103,715,16,20,265]),
  (scl [-13,224,-20,17],[308,305,1117,994,993,1132,996,995,310,485,11,634,1031,507,334,317,319,330,1000,373,1013,1040,554,560,1077,1055,9,318,320,1001,576,1002,651,1106,1022,1023,1068,1105,639,740,23,1277,363,17,259,261,267,268,15,20,476,348,14,381,382,722,19]),
  (scl [-232,-20,-243],[308,306,1078,996,995,993,305,310,304,1275,1276,1278,485,11,695,486,334,180,264,79,1217,1222,10,714,1015,446,478,525,1133,1089,1098,16,20,572,630,877,258,9,385,388,397,433,1121,14,8,657,656,650,1107,1108,1109,659,6]),
  (scl [-237,-20,-243],[308,994,993,306,1078,507,1031,1279,17,1103,483,1275,1276,1278,485,11,486,182,266,1222,10,714,446,16]),
  (scl [-20,-243],[308,994,996,995,306,993,305,1132,1275,334,485,486,507,1031,695,11,1276,1278,1279,17,696,1280,20,1089,715,10,1068,712,57,173,1001,682,1205,9,1028,708,767,1135,1102,679,697,15]),
  (scl [-9,-44,-15,240,229,-81],[310,757,467,1144,385,388,1016,397,1193,1017,14,1122,880,791,792,23]),
  (scl [-70,239,101,97,-24,-8,-15,-49],[1001,849,771,1173,1174,1175,1176,22]),
  (scl [-72,78,-24,-8,-15,-49,236,76],[1001,498,495,1171,1172,19]),
  (scl [-15,-49,42,240,236,232,231,229,224,225,-226,-81,-227],[1078,305,993,1103,498,495,483,1218,1217,348,1167,16,353,392,409,1282,9,1001,780,1219,1068,1168,1169,871,873,234,237,1230,428,1283,419,1284,18,797,1170,19]),
  (scl [-8,-14,-49,240,231],[1001,1211,1022,1023,1068,1105,23]),
  (scl [-226,-81,13,-243],[307,993,994,306,1078,305,310,1281,12,167,121,231,244,249,252,256,1217,1218,1222,1214,1215,17,483,1103,1285,10,1015,446,1133,16,467,757,1286,9,385,388,1016,397,705,14]),
  (scl [-22,3,223,5,6],[304,472,479,8]),
  (scl [-23,3,223,-14,-18],[304,1021,821,478,434,480,471,8]),
  (scl [-49,231,229,223,-14,-18],[1078,310,304,1021,601,476,457,1019,1133,478,1015,484,434,377,344,483,16,517,1034,729,564,1288,1289,14,654,8,438,439,440,441,1139,3]),
  (scl [-2,240,105,104],[1022,1023,23]),
  (scl [-3,240,-14,-18,-81],[1021,1035,821,1037,1140,843,1192,983,23]),
  (scl [-224,-14,-18,-81,-243],[307,994,993,304,310,1021,1035,601,476,457,1019,1037,1133,478,1015,625,482,434,1281,12,43,137,143,1290,17,146,1291,1292,1288,1289,8,14,654]),
  (scl [-232,236,229,-8,-14,-18,76,-227],[310,993,1001,1021,821,1015,476,1133,601,457,320,318,1019,14,431,1114,429,430,1037,1035,1291,867,347,82,289,299,1290,426,418,19,423,425,420,421,422,424,24]),
  (scl [225,-81,13,-243],[307,308,306,305,993,310,994,1275,1287,11,625,482,468,384,348,1281,12,1217,1226,10,1015,1133,1021,1037,1019,457,476,601,1035,1293,9,318,320,1001,1291,280,300,14,668,1294,17,1185,1186,517,1034,1139,440,441,3]),
  (scl [-14,-225,-18,-243],[994,307,1078,993,484,344,1281,12,201,377,482,625,207,17,483,16,1223,280,69,1290]),
  (scl [-37,-8,-44,-49,-18],[780,1001,1185,1186,809,1139,689,440,441,3]),
  (scl [-8,-44,-49,230,-18,-81,242],[1132,401,696,1001,374,617,780,315,1183,1039,1297,428,432,15,1182,752,25]),
  (scl [37,-163,-110,34,-9,38,39,230],[1132,680,391,15,437,838,882]),
  (scl [-81,13,-243],[307,308,994,1078,305,993,310,1281,12,1275,1254,1287,11,344,377,468,482,484,625,1295,100,201,207,195,17,483,696,16,401,467,757,1244,1147,1296,1298,9,385,388,397,701,393,789,1243,1017,58,1299,316,821,14,838,1018,882,808])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-18,13,-243],[994,995,996,993,307,306,1078,305,1281,12,1300,20,214,1214,1215,298,17,1103,483,1222,1218,1217,291,150,384,484,10,16,1021,1225,1297,9]),
  (scl [-9,-44,18,-49,223,225,13],[304,306,433,477,1121,828,1017,8,804,1142,436,10,969,1177,1178,1179,1180,1181,7]),
  (scl [-44,230,240,18,-49,231,224,223,225,13],[305,306,1132,696,1218,1217,401,1302,9,1001,374,1286,780,1022,1023,1068,1105,10,315,23,822,831,1048,15]),
  (scl [13,-243],[307,996,995,994,308,993,1078,306,1281,12,1275,1300,20,214,84,150,291,298,1222,1214,1215,17,483,1103,1301,11,253,236,1303,16,446,1167,10]),
  (scl [-49,-8,231,229,-13],[1117,1078,310,1002,576,320,318,1077,1040,1013,330,483,1103,545,335,16,14,1155]),
  (scl [-42,49,232],[994,490,741,17]),
  (scl [-46,42,44,231,40],[1078,612,613,16]),
  (scl [-226,-243],[307,1117,305,994,1132,993,996,995,1304,744,560,554,373,1000,330,319,317,1281,12,167,121,231,244,249,252,256,9,1001,1002,1022,1023,1068,1105,23,1048,1305,363,1306,1307,17,745,753,1209,15,348,262,20]),
  (scl [-8,-232,-243],[308,993,307,995,996,1281,12,298,20,348,295,1304,1275,1308,11,1082,1083,867,347,1001,628,453,427,19]),
  (scl [49,-243],[307,1117,308,994,305,1132,1078,993,1304,1000,1275,1308,11,821,625,482,377,344,744,560,554,373,330,319,317,1281,12,363,17,1309,9,140,15,351,447,16,143]),
  (scl [-224,-243],[307,308,993,1078,996,995,1304,1310,546,483,1275,1308,11,377,344,330,1281,12,143,150,16,20,1045,1084,1104]),
  (scl [-243],[307,308,305,310,1078,993,996,995,1275,1281,12,1304,317,330,373,1013,1040,1077,744,1308,11,344,347,377,867,1012,1082,1083,1310,483,498,545,546,335,458,1311,9,318,320,1002,628,14,16,427,291,274,19,20,348]),
  (scl [-18,-34,78,-231,-227,-8,-13],[1117,310,993,996,995,363,498,495,327,323,1001,454,576,320,318,1077,1040,1013,347,427,458,14,275,274,20,19,348]),
  (scl [-34,17,-231,-227,-8,-13],[308,993,996,995,1001,740,363,1313,11,242,227,20,1210]),
  (scl [-226,34,-231,-227,-8,-13],[1117,993,996,995,1132,994,546,1001,1068,1105,1023,1022,560,554,1000,319,158,240,242,243,232,20,23,1230,1208,15,17,753]),
  (scl [17,-231,-227,-8,-13],[308,994,993,996,995,1001,454,740,1314,546,1315,11,347,482,625,867,453,427,17,288,287,20,19,348]),
  (scl [34,-55,-17,-231,-227,-13],[1117,993,996,995,1132,1090,560,554,1000,319,546,505,1306,288,281,20,15,367]),
  (scl [-231,-227,-8,-13],[1117,993,1001,1068,1105,576,320,318,1040,1316,1008,1317,327,366,501,1268,1048,276,1291]),
  (scl [-17,-34,-227,-8,-13],[1078,993,1312,330,493,1318,1002,1001,1118,16,1071,1112,1080,341,363,1305,623,1069,1003,1057,1070,1068,1105,1081,552,1053,501,1004,1048,1291,279,18,583,584,26]),
  (scl [-34,-227,-8,-13],[1078,308,993,1318,1001,1068,1105,1023,1022,1002,552,330,363,493,623,1118,1305,16,341,344,1080,1112,1071,1319,11,229,230,23,746,749,1113,18]),
  (scl [-42,-229,17,49,-227],[308,993,344,1306,11,228]),
  (scl [-226,46,-229,-104,34,-227,-2,-13],[1117,993,1132,994,1048,546,560,554,1000,319,226,228,15,17,753]),
  (scl [-229,-104,17,-227,-8,-13],[1117,308,1078,994,993,1132,1048,1320,546,1318,1002,1001,560,554,1000,330,319,1321,1307,1322,11,377,482,16,17,351,272,15]),
  (scl [-18,42,37,78,-227,-8,-13],[1117,1078,994,1132,993,996,995,330,1318,1002,1307,1320,546,1001,454,560,554,1000,319,347,377,482,867,453,427,16,17,351,15,283,284,19,20,348]),
  (scl [-232,-226,229,37,-227,-8,-13],[1117,993,996,995,1132,310,1320,576,1001,320,318,1077,560,554,1040,1013,1000,319,247,233,20,15,1060,322,326,14]),
  (scl [42,-104,17,-227,-8,-13],[1117,308,994,1132,993,996,995,1323,1048,1001,740,1320,546,1318,1002,560,554,1000,330,319,1307,1324,11,1325,17,745,753,15,235,236,157,1209,20,348]),
  (scl [-104,17,-227,-8,-13],[308,1320,546,1048,1323,1326,344,1306,11,1325]),
  (scl [-226,-240,49,231,-227,44,-8,40],[993,996,995,994,1001,165,253,248,251,20,1306,348,1307,17,745,1209])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [17,-227,-8,-13],[308,1320,546,1318,1001,1068,1105,1002,1000,330,740,1327,1291,1328,11,344,821,1324]),
  (scl [-240,-232,37,-55,34,-227,-13],[1117,993,996,995,1132,560,554,1000,319,296,285,20,15,367]),
  (scl [-81,-227,-8,-13],[1117,994,1132,993,1329,338,1320,546,1054,17,505,1001,754,1053,1008,1010,998,688,1011,576,1003,320,318,560,554,552,1040,1000,319,1056,1060,367,664,15,282,272,18,1268,578]),
  (scl [-227,-8,-13],[1117,994,996,995,993,1132,310,1001,1068,1105,1023,1022,576,320,318,1077,560,554,552,1040,1013,1000,319,1320,546,1329,338,1011,1054,688,998,1010,1008,1053,754,575,505,17,1330,23,1331,20,277,292,284,15,326,448,14,18,1059,664]),
  (scl [-8,-13],[307,308,993,994,1040,330,1001,1002,1068,1105,1332,12,485,507,1031,651,639,1090,1291,1278,11,127,1277,17]),
  (scl [-2,-226,-20,-13],[305,993,994,1031,507,317,744,373,1333,9,330,1068,1105,639,1045,1088,1291,1277,127,17]),
  (scl [-49,17,-20,-13],[305,308,1078,993,996,995,485,11,317,744,373,1333,9,330,483,1103,546,1086,717,714,1065,16,715,125,20]),
  (scl [17,-20,-13],[1117,305,308,994,993,304,1132,310,1078,1055,1031,507,485,317,744,373,1333,9,1077,600,560,554,550,547,1040,1013,1000,330,319,11,1334,1335,363,17,35,122,123,124,8,15,553,610,316,457,476,548,14,1045,1088,602,570,16]),
  (scl [-20,-13],[305,304,993,996,995,994,317,744,373,1333,9,600,550,547,507,1031,1336,1090,1274,1273,716,1088,1068,652,814,653,8,45,46,44,20,17,642,546,643,501,1049,1050,23]),
  (scl [-229,2,-34,-17,-13],[305,307,993,304,1312,501,1337,1007,528,1065,529,585,590,1090,1071,1010,998,688,1011,12,317,744,373,1333,9,1081,600,552,550,547,134,36,18,8,568,1066,564,563,1058,565,566,26]),
  (scl [223,2,-49,-17,-13],[304,546,1338,501,457,336,545,600,550,547,1040,1266,8,1268,553]),
  (scl [-22,-223,-49,-17,-13],[305,993,307,998,546,501,1337,1007,528,1065,529,585,590,1010,1090,1071,552,1011,688,12,317,744,373,1333,9,39,18,41,1079,1006,1005,1087,499,1062,1063,1064,22]),
  (scl [2,-49,-17,-13],[305,307,993,546,501,1048,457,336,545,1090,1337,12,317,744,373,1333,9,1040,1338,1339,42,1340,1268,1061,1052,582,23]),
  (scl [-49,-17,-13],[305,307,310,993,1090,1337,12,317,744,373,1333,9,1077,1040,1013,545,546,335,336,501,1007,457,1048,528,1065,1341,472,1105,1075,1291,14,135]),
  (scl [-17,-13],[305,307,994,993,996,995,1337,12,317,744,373,1333,9,338,1054,1342,17,38,133,139,145,1270,20]),
  (scl [-232,34,-13],[1117,305,307,993,308,1132,1078,1343,1337,12,317,744,373,1333,9,560,554,1000,330,319,141,139,113,11,344,377,821,15,351,447,16]),
  (scl [-39,49,-13],[305,307,1078,994,993,308,363,1344,1306,1343,1337,12,317,744,373,1333,9,330,351,376,447,803,16,17,112,482,11]),
  (scl [-41,-47,-37,229,-13],[308,305,993,307,995,996,304,310,1337,12,317,744,373,1333,9,1343,1000,821,11,116,20,34,476,457,316,1077,600,550,547,1040,1013,602,776,8,553,610,14]),
  (scl [44,-37,229,49,-13],[308,305,993,307,995,996,994,1078,1337,12,317,744,373,1333,9,1343,1000,821,11,116,20,348,115,112,363,1344,1306,330,1307,17,494,1137,1346,16,775,415,1119,19]),
  (scl [-37,229,49,-13],[305,307,308,993,304,1343,1337,12,317,744,373,1333,9,600,550,547,1000,316,821,11,34,1347,1045,1068,814,8]),
  (scl [-18,232,49],[994,482,625,17]),
  (scl [49,-13],[1117,305,307,308,993,1132,1343,1337,12,317,744,373,1333,9,560,554,1000,319,363,1344,1345,1349,11,111,110,15,1348]),
  (scl [-2,-226,-13],[305,993,307,995,996,1078,310,1337,12,317,744,373,1333,9,116,20,110,112,119,1350,335,546,545,1103,483,1077,1040,1013,330,1022,1023,472,1068,1105,1060,23,1045,1030,16,14,1073]),
  (scl [44,-226,-13],[304,305,307,993,1078,310,600,1337,12,317,744,373,1333,9,34,550,547,1351,8,610,553,110,112,1350,335,546,545,1103,483,1077,1040,1013,330,1065,16,657,1072,14]),
  (scl [-226,-13],[305,307,993,996,995,304,1350,546,623,1337,12,317,744,373,1333,9,600,552,550,547,34,116,114,20,750,1351,8,845,607,1074,1352,392,409,1045,18,608]),
  (scl [-44,-13],[305,307,308,304,996,995,993,1343,1353,11,1350,546,1337,12,317,744,373,1333,9,600,550,547,1013,1045,1084,1068,813,1104,8,20,40]),
  (scl [3,-13],[1078,308,993,307,305,304,310,317,744,373,1333,9,1337,12,330,1343,1353,11,344,1350,483,1103,1354,16,132,37,142,1065,546,458,1012,335,545,1077,600,550,547,1040,1013,8,1288,1022,1023,1105,14,23,1030]),
  (scl [-13],[305,307,308,1078,993,310,317,330,373,1013,1040,1077,744,1333,9,1337,12,1343,1350,483,1103,545,546,335,1353,11,344,1012,458,1354,16,132,1355,553,610,14])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-224,44,-227,-230,45,42,17],[993,308,1078,138,111,11,377,484,16]),
  (scl [-11,-227,-230,17],[308,993,468,1218,11,157]),
  (scl [-227,-230,-27,17,10,9,8],[305,993,1356,994,308,877,571,1358,9,93,139,111,1357,1214,1215,17,11,1147]),
  (scl [-226,-224,-227,44,40],[993,1356,994,1078,112,113,85,1222,1214,1215,17,483,1103,16]),
  (scl [-224,-227,44,40,17,37],[308,1356,306,993,1078,1360,11,344,377,384,1021,10,94,95,16,1349,483]),
  (scl [-224,-227,-229,17,37],[993,308,1356,306,110,92,11,384,1021,10]),
  (scl [-45,-18,-227,74,-225,75],[993,996,995,867,483,775,1349,203,204,20,348,1119,19]),
  (scl [-231,-18,224,-227,-26,-3],[306,1356,993,996,995,305,867,879,345,1015,1144,10,783,896,416,196,197,198,1349,20,498,789,348,9,19,793]),
  (scl [-44,37,-227,-225,-67,33,34,35,32],[1132,996,995,993,401,447,409,15,20,193]),
  (scl [-41,46,224,-227,-26,8],[306,1356,308,305,993,994,1015,1144,10,669,1090,896,377,1103,818,11,9,159,878,17]),
  (scl [231,40,44,224,-227,74,75,-26,8],[306,1356,1078,308,993,994,996,995,1015,1144,10,669,1090,1307,1366,16,483,775,1363,11,159,161,162,17,20,1137,348,1119,19]),
  (scl [-231,224,-227,-26,-3],[306,1356,993,308,1015,1144,10,669,1090,158,1364,11]),
  (scl [-40,224,11,8],[305,731,766,9]),
  (scl [-44,-227,-67,-26,32],[306,1356,996,995,993,308,1015,1144,10,669,1090,770,352,324,409,1365,20,452,162,11]),
  (scl [-224,40,44,-227,-26],[306,1356,993,308,1015,1144,10,669,1090,85,1361,11,452]),
  (scl [40,-227,-26,-3],[674,879,1370,345,783,416,1371,1368,1367]),
  (scl [-227,-26,-3],[306,1356,308,993,1015,1144,10,669,1090,896,416,1372,484,1369,11,85]),
  (scl [-40,-26,-3],[306,1356,307,308,1132,993,669,1090,1373,12,485,11,697,641,1015,1144,10,896,770,352,324,674,416,694,1369,15,87]),
  (scl [-39,40,-226,44,46,47,-225,42],[1078,994,993,351,376,696,16,17,174]),
  (scl [-26,-3,142],[1356,306,307,308,1132,993,996,995,994,674,324,352,1015,669,770,1144,1090,10,1373,12,485,507,1031,641,675,697,11,1374,1375,15,172,171,20,17,715]),
  (scl [-230,-226,-225,142],[993,307,996,995,994,157,172,171,12,20,507,1031,715,17]),
  (scl [-46,42,33,35,34,37,230,-226,-225,32],[307,1132,993,1031,803,12,15,158,401,435,1307]),
  (scl [-26,33,35,34,37,-20,39,230],[1132,679,641,15]),
  (scl [-231,10,-142,-20,-49,-226,-225],[993,305,712,682,1068,1001,695,334,54,88,1205,9]),
  (scl [224,163,8,231,10,-20,-49],[305,1078,334,1103,483,1369,9,1094,1017,16]),
  (scl [44,40,231,-20,-49],[1078,1103,483,16,716]),
  (scl [-44,230,223,-142,-20,-49],[304,1132,732,1068,695,696,401,509,714,1111,481,8,674,548,814,647,15,1073]),
  (scl [-142,10,-20,-49,-226,-225],[993,304,1132,695,696,1068,712,1380,1001,682,1381,27,87,1383,1382,435,492,718,764,819,733,8,674,548,15])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-2,240,142,-20],[1105,1291,639]),
  (scl [142,-20,-49,-226,-225],[996,995,993,305,1132,304,310,695,334,696,1377,715,20,181,169,175,56,90,1385,1001,1369,1382,401,467,509,675,757,592,1135,9,1381,385,388,391,397,433,477,680,701,682,15,8,1125,316,14]),
  (scl [-20,-49,-226,-225],[1132,993,696,1386,1384,1028,708,766,767,1135,1102,679,675,697,1382,15,170]),
  (scl [-5,-44,26,25,23,24,33,34,35,-49,230,229],[1132,310,757,467,401,696,815,836,15,855,316,601,14]),
  (scl [-11,40,-49,-142,230,231,229,223],[1078,304,1132,1103,696,483,732,1068,739,742,743,835,890,892,893,894,896,16,401,481,1388,8,674,548,15]),
  (scl [40,9,-49,-142,230,231,224,229,223,-227],[305,1078,304,1103,483,1068,1001,732,1389,9,710,1135,826,669,1373,16,8,481]),
  (scl [-11,32,230,49,-226,-225],[307,993,994,334,739,742,743,778,890,12,159,17,1154,1378]),
  (scl [37,-9,-81,40,232,231,-3,230,49],[994,1078,1132,680,1306,674,437,1017,1307,17,491,881,16,376,493,1136,15]),
  (scl [-227,-3,8,230,49,-226,-225],[993,996,995,305,310,674,1391,610,553,156,85,158,159,162,1373,1369,20,1135,9,1016,397,1189,394,1392,316,476,14]),
  (scl [-37,224,229,-20,11,22,23,8,49],[305,310,316,457,476,601,697,1135,9,397,394,14]),
  (scl [-29,39,-9,37,40,-81,231,-20,-3,230],[1078,1132,437,1017,1094,680,674,657,712,1152,1131,415,1095,16,15,493]),
  (scl [-9,-3,230,49,-226,-225],[995,996,994,993,307,310,416,553,610,674,1391,1393,12,507,1031,17,168,89,1394,437,1369,177,20,174,1016,397,1189,394,1110,1094,1017,1375,1395,814,14,1376]),
  (scl [-3,230,49,-226,-225],[307,994,993,305,1132,416,553,610,674,1393,1391,12,507,1031,17,168,89,1369,1394,1396,9,1028,708,767,1135,1102,15,669,675,1375]),
  (scl [-20,-26,37,230,-226,-225],[770,669,352,324,507,1031,675,1379,694,1375]),
  (scl [-26,9,37,230,49,-226,-225],[307,993,305,996,995,994,1078,1026,669,896,1398,12,85,158,159,162,1369,9,20,786,818,17,494,889,1367,16,415]),
  (scl [44,45,-78,-8,40,42,231,229,26],[1117,1078,310,576,1001,320,318,16,668,487,602,735,736,14]),
  (scl [-47,40,-81,42,236,231,224,229,26,9,37,230],[305,1132,348,1135,491,494,778,1137,9,1001,1003,374,1067,745,19,1119,1400,401,447,1076,780,15,315]),
  (scl [-8,-46,-44,42,37,230,-226,-225],[834,765,374,780,1378,315]),
  (scl [-11,26,230,49,-226,-225],[307,993,310,1397,334,835,892,893,894,1391,12,328,489,720,815,891,53,156,1288,14]),
  (scl [-32,11,26,9,3,-226,-225],[305,993,307,310,1135,328,374,489,497,720,763,815,866,891,9,85,27,86,12,14,695,1288]),
  (scl [-20,11,10,9,49,-226,-225],[994,993,305,507,1031,17,178,89,9,1001,1068,1385]),
  (scl [-46,42,-8,231,32,37,230,-226,-225],[1078,612,613,765,834,1402,16,1378,492]),
  (scl [9,37,230,49,-226,-225],[307,993,305,996,995,994,1132,1397,1399,1135,1403,1404,1405,12,156,85,158,159,161,162,9,1306,20,1406,17,491,1401,435,492,694,819,15]),
  (scl [-223,49,-226,-225],[993,307,994,53,55,12,507,1031,17]),
  (scl [5,2,-20,49,-226,-225],[994,993,304,1001,507,1031,17,171,1397,89,168,695,334,1408,1288,8,433,480,1407,1394]),
  (scl [-5,-20,49,-226,-225],[334,477,710,1405]),
  (scl [-20,49,-226,-225],[994,993,507,1031,17,178,1410,1409,1068,1385]),
  (scl [-2,49,-226,-225],[307,993,1411,12,165,157,1022,1023,1068,1105,1121,23,1407,1048])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [9,49,-226,-225],[307,993,305,304,1412,1001,1411,12,157,1397,85,1408,1407,313,1391,9,710,826,1197,8]),
  (scl [49,-226,-225],[304,993,307,1408,1411,12,157,1397,1412,1413,433,477,828,8]),
  (scl [-102,91,88,-25,-163,-3,-9,239,238,-49],[1129,918,1051,1125,903,1158,902,901,724,676,970,906,909,21,1157,904,913,914,915,917,916,22]),
  (scl [-87,-25,-163,-3,-9,239],[1129,1125,1157,904,912,913,914,915,917,916,22]),
  (scl [-86,102,-25,-163,104,-3,-9,240],[1129,1125,905,907,23]),
  (scl [-37,-3,-9,240,239,238,229,223,-49],[310,724,676,789,655,1189,397,1016,388,385,316,1048,564,14,1129,1133,901,902,1125,1243,1156,1158,903,1142,911,1051,918,1415,1416,1417,21,908,910,23]),
  (scl [-9,2,-81,240,230,239,238,236,231,229,223,-49],[304,1078,1132,310,348,1103,696,498,495,483,385,388,1016,391,397,433,477,680,731,828,1189,655,701,789,8,1418,437,1017,1205,16,488,769,15,19,703,14,657,1152,1131]),
  (scl [-38,42,231,41,45],[1078,401,435,16]),
  (scl [-3,9,8,230,231,224,229,-227,41,39,45],[305,1132,310,553,610,674,1373,1135,9,739,742,743,890,892,894,1420,15,316,457,476,601,14]),
  (scl [-11,-37,5,3,229,223],[310,601,476,457,316,835,892,893,894,896,1288,14]),
  (scl [-93,-190,-4,-10,-37,240,-49],[1123,1048,933,934,935,23]),
  (scl [-87,97,-190,-44,-75,-10,-37,239,-49],[921,922,923,924,926,927,925,22]),
  (scl [91,87,86,93,84,82,88,90,89,83,-4,-10,238],[1051,945,21]),
  (scl [-91,-190,-49,-37,-10,-4],[940,941,942,943,944,1134,4]),
  (scl [-102,93,-44,-4,-10,-37,239,238,-49],[481,1426,1135,939,932,928,938,937,936,1123,970,930,1424,1425]),
  (scl [-86,102,-190,-4,-10,-37,240,-49],[1123,1048,929,931,23]),
  (scl [-37,5,3,9,2,240,239,238,231,224,229,223,-49],[305,304,1078,1001,1103,483,1422,1369,9,1135,826,8,1123,669,16,481,936,937,938,928,932,939,1423,1426,1427,1428,1425,920,1424]),
  (scl [8,9,11,37,230,231,224,41,39,45],[305,1078,1132,1369,9,1028,708,767,1135,669,1420,16,15,919]),
  (scl [-75,70,-35,71,-24,67,69,64,-8,235,-49],[1001,1164,619,797,1165,18]),
  (scl [-35,71,-24,67,69,64,-104,-8,-81,236,235,-49],[1001,348,498,495,619,1164,1191,419,1431,19,1163,1166,18]),
  (scl [-74,66,70,-34,71,-24,67,69,64,-8,235,-49],[623,1001,1159,1162,18]),
  (scl [-44,-104,-8,37,-81,230,236,235,-49],[1132,374,1001,348,696,498,495,353,392,401,409,780,315,428,1432,15,623,1161,750,419,1433,19,797,1160,18]),
  (scl [-34,44,-8,231,229,-49],[1117,310,1078,668,661,404,576,1026,320,318,1103,483,350,819,14,16,1155]),
  (scl [-42,24,-8,229,-49],[1117,310,661,404,576,1026,320,318,571,1155,14]),
  (scl [-8,37,-81,240,230,236,235,231,229,-49],[1117,1078,310,1132,1103,696,483,318,320,1001,374,1026,576,404,661,1068,1105,1291,1434,668,1435,1436,1420,16,386,492,14,15,321]),
  (scl [-9,-81,240,230,239,238,236,231,229,223,-49],[1121,1419]),
  (scl [37,9,-81,240,230,236,235,231,224,229,223,-227,-49],[1132,310,1103,696,483,1437,1430,1421,739,742,743,835,890,892,893,894,896,1420,15,328,489,720,815,891,1288,14]),
  (scl [-11,27,31,30,29,230,231,229,223,-49],[310,1078,1103,483,739,742,743,835,890,892,893,894,896,14,610,1288,764,1388,16])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [26,24,11,27,31,30,29,9,224,229,-49],[305,310,1135,9,318,320,404,14]),
  (scl [-26,-37,9,240,230,239,238,231,224,229,223,-227,-49],[305,316,457,476,601,1440,1048,337,1373,1369,9,1390,710,1429,1105,1291]),
  (scl [-49,-226,-225],[305,995,996,993,307,1387,12,53,156,85,158,160,161,163,164,162,157,165,20,1438,1439,316,457,476,601,1440,1442,1135,1441,9,496,1230,1390]),
  (scl [-226,-225],[1414,1443]),
  (scl [-24,240,223,-44,-18,-37,-49],[304,434,1048,654,853,451,760,836,1291,8]),
  (scl [-4,22,24,229,26,27,31,30,29,-49],[310,480,711,14]),
  (scl [-2,240,104],[1068,1105,1291]),
  (scl [5,3,2,24,223,229,26,6,27,31,30,29,-49],[304,1288,8,1446]),
  (scl [-5,24,229,-44,26,27,31,30,29,-49],[310,854,836,856,855,14]),
  (scl [223,229,231,-37,-49,-225],[307,1078,1356,308,305,993,1444,506,11,484,1103,483,344,16,1297,821,1028,485,12,452,468,434,601,1048,476,457,316,1290,1243,9,99,1445,1447,1449,1448,564,1141,808,799]),
  (scl [229,231,-37,-49,-225],[307,1078,1356,308,993,305,310,1444,506,11,484,1103,483,344,16,1297,821,1028,485,12,452,468,601,476,457,316,1450,64,28,1223,9,385,388,397,393,1017,14,838,1018,882,808]),
  (scl [231,-37,-49,-225],[307,1356,308,1078,993,305,1444,506,11,821,1028,485,12,484,468,344,1103,483,16,1297,1451,189,58,92,1223,9,1243]),
  (scl [-37,-49,-225],[1356,308,307,993,305,310,304,1444,316,457,476,506,1048,601,11,434,468,485,821,452,12,1028,1452,94,184,60,199,1447,1001,9,385,388,397,433,477,14,8,1133,564,1243,1129]),
  (scl [-9,76,236,229,-18,44,223,-49],[304,310,434,347,498,495,385,388,1016,397,433,477,1121,1189,655,789,1129,8,1205,813,19,657,703,14]),
  (scl [-3,9,224,-227,11],[305,416,1373,9,1135]),
  (scl [-27,32,230,37,39],[1132,321,350,378,460,15]),
  (scl [26,9,230,229,224,-18,44,37,-49],[305,1117,1132,468,696,1135,9,374,576,661,668,1456,1441,314,325,458,470,15]),
  (scl [-18,44,223,-49,-225],[1078,307,993,996,995,305,304,1453,1103,498,495,483,344,347,434,468,484,485,16,12,94,184,190,197,198,20,348,1454,1455,1457,337,9,710,1184,8,795,1128,19]),
  (scl [-9,236,230,229,-17,223,37,-49],[1132,304,1090,488,501,673,573,997,696,498,495,385,388,391,397,433,680,1121,1189,655,1115,1096,1268,15,8,19,657,1153,1131]),
  (scl [-8,229,-42,44,-49],[1436,668]),
  (scl [-24,230,-17,223,37,39],[1132,304,1090,488,501,673,573,315,654,866,15,640,678,8]),
  (scl [-4,22,24,230,229,-17,37,-49],[1132,1090,488,501,696,480,773,807,711,15,574,325,375,1268]),
  (scl [-38,23,-2,22,68,235,24,229,-17,-49],[1090,756,1053,672,688,1011,325,375,707,1268,865,864,18]),
  (scl [-32,23,22,24,229,-17],[328,489,720,1268]),
  (scl [3,68,235,230,229,-17,240,223,37,-49],[304,1132,696,1461,1090,488,501,673,573,1288,1462,8,1447,1030,1463,1464,15,314,459,466,1268,574]),
  (scl [-33,-3,24,-17],[306,1356,305,307,993,610,553,416,331,333,10,1090,616,332,314,459,466,680,646,574,9,12,1268,92]),
  (scl [2,4,223,3,6,5],[304,8]),
  (scl [224,9,11,10,8],[305,9])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [15,225,14],[306,1356,10]),
  (scl [18,17,226],[308,11]),
  (scl [227,20],[307,12]),
  (scl [29,229,25,22,26,27,24,23,31,30],[310,14]),
  (scl [38,39,35,33,34,32,37,230],[1132,15]),
  (scl [231,40,42,45,41,44],[1078,16]),
  (scl [232,49,46,47],[994,17]),
  (scl [237,81],[995,996,20]),
  (scl [-224,-223,-227,-225],[993,28]),
  (scl [-224,-223,-229,-225],[993,29]),
  (scl [-223,-230,-224,-225],[993,30]),
  (scl [-232,-224,-223,-225],[993,31]),
  (scl [-237,-223,-224,-225],[993,32]),
  (scl [-224,-223,-226,-227],[993,34]),
  (scl [-223,-224,-231,-227],[993,37]),
  (scl [-224,-232,-223,-227],[993,38]),
  (scl [-240,-223,-224,-227],[993,42]),
  (scl [-229,-223,-227,-225],[993,58]),
  (scl [-223,-230,-227,-225],[993,59]),
  (scl [-231,-223,-225,-227],[993,60]),
  (scl [-232,-223,-225,-227],[993,61]),
  (scl [-236,-223,-225,-227],[993,62]),
  (scl [-237,-223,-227,-225],[993,63]),
  (scl [-240,-223,-225,-227],[993,64]),
  (scl [-223,-237,-230,-225],[993,66]),
  (scl [-232,-237,-225,-223],[993,67]),
  (scl [-232,-240,-223,-225],[993,68]),
  (scl [-229,-223,-227,-226],[993,70])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-223,-230,-227,-226],[993,71]),
  (scl [-223,-231,-227,-226],[993,72]),
  (scl [-232,-223,-227,-226],[993,73]),
  (scl [-236,-223,-227,-226],[993,74]),
  (scl [-237,-223,-227,-226],[993,75]),
  (scl [-240,-223,-227,-226],[993,76]),
  (scl [-237,-232,-226,-223],[993,78]),
  (scl [-232,-223,-227,-229],[993,81]),
  (scl [-229,-224,-225,-227],[993,92]),
  (scl [-224,-230,-227,-225],[993,93]),
  (scl [-224,-232,-225,-227],[993,95]),
  (scl [-235,-224,-225,-227],[993,96]),
  (scl [-236,-224,-225,-227],[993,97]),
  (scl [-237,-224,-227,-225],[993,98]),
  (scl [-240,-224,-227,-225],[993,99]),
  (scl [-229,-224,-230,-225],[993,101]),
  (scl [-229,-224,-232,-225],[993,102]),
  (scl [-229,-224,-225,-237],[993,103]),
  (scl [-230,-224,-232,-225],[993,104]),
  (scl [-237,-224,-232,-225],[993,105]),
  (scl [-240,-224,-232,-225],[993,106]),
  (scl [-240,-224,-237,-225],[993,108]),
  (scl [-229,-224,-227,-226],[993,110]),
  (scl [-230,-224,-227,-226],[993,111]),
  (scl [-231,-224,-226,-227],[993,112]),
  (scl [-224,-232,-226,-227],[993,113]),
  (scl [-235,-224,-227,-226],[993,114]),
  (scl [-236,-224,-227,-226],[993,115])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-237,-224,-227,-226],[993,116]),
  (scl [-238,-224,-227,-226],[993,117]),
  (scl [-239,-224,-227,-226],[993,118]),
  (scl [-240,-224,-226,-227],[993,119]),
  (scl [-231,-224,-226,-237],[993,125]),
  (scl [-237,-224,-232,-226],[993,126]),
  (scl [-229,-224,-231,-227],[993,132]),
  (scl [-229,-224,-232,-227],[993,133]),
  (scl [-240,-229,-227,-224],[993,135]),
  (scl [-240,-224,-227,-231],[993,142]),
  (scl [-237,-224,-227,-232],[993,145]),
  (scl [-240,-224,-232,-227],[993,146]),
  (scl [-230,-229,-227,-225],[993,183]),
  (scl [-232,-229,-227,-225],[993,185]),
  (scl [-236,-229,-227,-225],[993,187]),
  (scl [-237,-229,-225,-227],[993,188]),
  (scl [-240,-229,-227,-225],[993,189]),
  (scl [-232,-230,-225,-227],[993,191]),
  (scl [-236,-230,-225,-227],[993,192]),
  (scl [-237,-230,-225,-227],[993,193]),
  (scl [-230,-240,-225,-227],[993,194]),
  (scl [-231,-232,-227,-225],[993,196]),
  (scl [-240,-231,-227,-225],[993,199]),
  (scl [-235,-232,-227,-225],[993,202]),
  (scl [-236,-232,-227,-225],[993,203]),
  (scl [-237,-232,-225,-227],[993,204]),
  (scl [-240,-232,-227,-225],[993,205]),
  (scl [-235,-236,-227,-225],[993,208])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-236,-237,-225,-227],[993,209]),
  (scl [-236,-240,-227,-225],[993,210]),
  (scl [-240,-237,-227,-225],[993,212]),
  (scl [-240,-229,-232,-225],[993,217]),
  (scl [-240,-237,-229,-225],[993,218]),
  (scl [-240,-232,-225,-230],[993,219]),
  (scl [-237,-240,-225,-230],[993,220]),
  (scl [-236,-240,-225,-232],[993,223]),
  (scl [-229,-230,-226,-227],[993,226]),
  (scl [-231,-229,-226,-227],[993,227]),
  (scl [-229,-232,-226,-227],[993,228]),
  (scl [-240,-229,-226,-227],[993,230]),
  (scl [-231,-230,-226,-227],[993,232]),
  (scl [-232,-230,-226,-227],[993,233]),
  (scl [-236,-230,-226,-227],[993,235]),
  (scl [-237,-230,-227,-226],[993,236]),
  (scl [-240,-230,-226,-227],[993,238]),
  (scl [-231,-232,-226,-227],[993,240]),
  (scl [-236,-231,-226,-227],[993,241]),
  (scl [-237,-231,-227,-226],[993,242]),
  (scl [-235,-232,-226,-227],[993,245]),
  (scl [-236,-232,-226,-227],[993,246]),
  (scl [-237,-232,-227,-226],[993,247]),
  (scl [-232,-240,-226,-227],[993,248]),
  (scl [-235,-240,-226,-227],[993,250]),
  (scl [-237,-240,-227,-226],[993,253]),
  (scl [-239,-240,-226,-227],[993,255]),
  (scl [-237,-229,-226,-231],[993,257])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-237,-229,-232,-226],[993,258]),
  (scl [-237,-230,-231,-226],[993,260]),
  (scl [-237,-232,-226,-231],[993,263]),
  (scl [-232,-229,-227,-231],[993,273]),
  (scl [-240,-229,-227,-231],[993,276]),
  (scl [-237,-232,-227,-229],[993,277]),
  (scl [-240,-232,-227,-229],[993,278]),
  (scl [-236,-231,-227,-232],[993,287]),
  (scl [-236,-232,-227,-240],[993,293]),
  (scl [-237,-240,-232,-227],[993,296]),
  (scl [-29,-8],[1117,576]),
  (scl [-78,-8,-2,-17],[1356,671]),
  (scl [-47,225],[1356,1214]),
  (scl [-46,225],[1356,1215]),
  (scl [-42,225],[1356,1222]),
  (scl [-81,232,230,236,240,224,-225,-17,-227],[1356,1242]),
  (scl [-9,-44,18,-49,223,225],[1356,1302]),
  (scl [18,-44,240,231,-49,230,224,223,225],[1356,1303]),
  (scl [-224,142,-229,-17],[331,333,1469,1090,1513,1514,1505,1306,1476,1471,715]),
  (scl [224,-229,163,8,230,-17],[331,333,1469,1090,616,332,1468,1094,1471,1539,1540,1538,1541,1476,1596]),
  (scl [-229,163,8,223,230,-17],[331,333,1469,1090,1600,1513,1505,1599,1306,1471,1383,716]),
  (scl [-20,-224,229,-3,-17],[674,610,553,1090,488,331,333,1469,716,504,594,523,646,757,760,1268,316,1073,657,1473,1097,1515,502,1306]),
  (scl [-224,229,-3,-17],[674,610,553,1090,488,331,333,1469,997,1602,1471,1507,1510,1509,1506,1477,1306,1476,495,498,696,1453,348,501,1461,1466,1473,325,375,401,1268,657,574,827,703,19]),
  (scl [-186,-49,-142,-227,-9,-17],[992,991,1096,1115,331,333,1469,997,1152,1153,1476,19,1553]),
  (scl [-142,-227,-9,-3,-17],[1096,1115,331,333,1469,997,991,992,814,574,394,1604,1221,1544,1543,1476,19,348]),
  (scl [-227,229,-3,-17],[416,332,616,1603,1468,1189,680,397,674,610,553,1090,488,331,333,1469,1054,338,1605,657,1268,326,327,375,476,655,1473,1475,1542]),
  (scl [229,-3,-17],[610,553,416,616,332,1603,1468,397,1189,1606,1471,1202,1110,657,1268]),
  (scl [142,-20,-3,-17],[1090,646,1607,416,331,333,1469,616,332,1599,1468,1093,724,1094,511,738,1203,762])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-20,-3,-17],[1607,416,331,333,1469,1608,712,1202,682,1512,1478,1601]),
  (scl [-3,-17],[331,333,1469,1607,1609,1471,1539,1540,1538,1541,1505,1537,1596,1476]),
  (scl [-229,-227,-17],[331,333,1469,1539,1540,1538,1541,1505,1537,1596,1476]),
  (scl [-237,-49,230,224,-227,-17],[331,333,1469,1453,696,1611,1090,616,332,1491,1553,1459,1461,1468,1436]),
  (scl [236,232,230,224,-227,-17],[1090,1306,1612,1476,331,333,1469,1453,696,1611,616,332,1596,1492,1459,1461,1468,1436]),
  (scl [232,230,224,-227,-17],[1611,1610,331,333,1469,1090,1306,1453,1612,1476,369,1613,1554,1490,1552,1465]),
  (scl [-49,68,240,235,223,230,229,-17],[1610,331,333,1469,1453,1465]),
  (scl [-9,223,-17],[1610,673,573,433,1121,1467]),
  (scl [-38,24,25,29,23,22,229,-42],[669,571,325,375,1472]),
  (scl [37,39,25,29,32,23,223,230,229,-17],[573,673,1610,1288,1090,669,571,488,501,1461,1617,1473,314,459,1472]),
  (scl [230,224,-227,-17],[1611,331,333,1469,616,332,1614,1489,1550,1551,1476,1616,1468,318,1001,374,1591,1009,1068,1008,367,1618,1230]),
  (scl [224,-227,-17],[1611,331,333,1469,1090,616,332,1619,1545,1542,1487,1306,1616,1468,1001,1460,1447,1148]),
  (scl [-227,-17],[331,333,1469,1090,1611,1620,1507,1511,1510,1508,1506,1477,1306,1476,1615,369]),
  (scl [-49,230,229,223,-17],[1616,573,673,1610,1288,1090,1621,1471,523,716,331,333,1469,616,332,1453,1383,501,1461,715,1253,1462,1476,1468,1467,1518,1385]),
  (scl [-224,230,229,223,-17],[1054,338,1622,1475,573,673,1610,1288,1090,1621,1471,716,757,523,594,504,488,331,333,1469,1517,1516,1476,642,1029,643,1447,1467,480,654,773,1268,316,1073,1473]),
  (scl [230,229,223,-17],[1616,1090,1621,1471,523,716,331,333,1469,616,1054,997,338,332,1622,1475,691,1623,1202,1468,1001,1592,651,1385,1008,692,315,1461,1560,762,690,817,662,19,665,667,663,666,443,689,438,5]),
  (scl [-232,-230,9,-17],[1621,1471,331,333,1469,616,332,1558,1515,1202,1468,1385,1001]),
  (scl [-142,223,-17],[1090,1621,1471,716,1610,673,573,1068,732,1467,481]),
  (scl [2,223,-17],[1626,1616,573,673,1610,1288,1090,1621,1471,716,757,594,616,332,1001,1467,1468,480,654,1599,1268,1624,574,1625,711,1306]),
  (scl [-232,223,-17],[1621,1471,1626,1627,1385,331,333,1469,1558,1556,1624]),
  (scl [223,-17],[1621,1471,331,333,1469,1090,1626,1627,1385,1628,1306,715,1476,1559,1557,1624]),
  (scl [-9,230,37,-17],[501,1090,1621,1471,523,504,488,391,680,1473]),
  (scl [230,-49,-17],[331,333,1469,1453,501,1621,1471,1090,502,1629,523,504,488,616,332,1253,1630,1468,1481,1476,642,715,1029,645,1473,1120,644]),
  (scl [-49,-17],[1629,1621,1471,331,333,1469,1631,1479,1493,1201,1476]),
  (scl [-17],[331,332,333,338,1054,616,1469,1621,1471,1629,1632,1475,1494,1480,1495,1476,1202,348,642,1203,1385,1468,1001]),
  (scl [-45,-81,-225],[1633,1444,1470,485,1471,347,415,1363]),
  (scl [-34,71,-24,77,-8,67,69,64,-81,236,235,-18],[1001,417,348,867,473,347,623,1024,419,18,19,1025,427]),
  (scl [-8,38,-44,-81,240,236,235,230,-18],[447,409,392,353,1001,374,1068,1447,1230,474,780,428,432,1635,315,1473])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-225,49],[1633,1444,1470,344,377,434,468,484,485,1349,1471,1538,1489,1542,1548,1549,1546,1550,1551,1507,1476,1634,1474,1420,467,757,447,1636,1244,1468,385,388,1016,397,433,477,1121,394,1017,1467,437,1373,316,1472]),
  (scl [-23,3,8,-18,-227,49],[1637,384,1469,1593,1594,1475,1218,1217,388,1289,1468,1484]),
  (scl [-22,3,8,-18,-227,49],[1637,384,1469,478,434,1593,1594,1475,1218,1217,385,1288,1468,1484]),
  (scl [3,2,24,8,-18,-44,-227,49],[1637,384,1469,1021,601,1019,1133,478,1015,434,757,467,1593,1594,1475,1218,1217,1638,1639,1472,1532,1504,1468,1467,433]),
  (scl [-3,24,-14,-18,-44,-81,-227,-232],[1021,601,1019,1133,1015,757,467,553,610,1292,1472,1587]),
  (scl [24,8,-18,-44,-81,-227,49],[1637,384,1469,1021,601,1019,1037,1133,1015,757,467,1593,1594,1475,1641,1638,1639,1640,1472,1447,1587]),
  (scl [8,-18,-44,-81,-227,49],[1637,384,1469,1037,478,434,1593,1594,1475,1218,1217,1642,397,654,760,1468,1536,1484,1447,1467]),
  (scl [-18,-44,-81,-227,49],[348,1637,1593,1594,1475,384,1469,1037,1643,1001,1447,1587,1589,1294]),
  (scl [-14,37,-104,-24,-8,235,230,67,39,38,69,64,-81],[1001,428,315,374,400,1099,979,1190,1473,1191,410,18]),
  (scl [-8,240,235,230,-44,-81,225],[409,447,401,392,353,1001,374,780,1068,1447,315,1230,1645,1469,822,831,1473]),
  (scl [-44,-81,-227,49],[1633,1637,1593,1594,1475,1218,1217,1644,1470,1566,1499,1573,1576,1522,1563,1646,1468,433,477,1121,828,1017,1282,1467,1469,1142,436]),
  (scl [-226,-14,2,8,-81,-227,49],[847,1126,525,478,446,1647,348,1637,1593,1594,1475,1595,1218,1217,1574,1499,1522,1570,1468,1474,433,775,415,1119,1467,19,830]),
  (scl [-9,22,23,27,31,30,3,29,6,25,5,26,2,-227,-232],[397,433,1472,1467,1504]),
  (scl [-14,2,240,8,-81,-227,49],[1633,1637,1593,1594,1475,1218,1217,1015,478,1133,847,1648,1470,1021,1019,1292,457,476,601,1638,1639,1649,1468,1484,1532,1467,1472,654]),
  (scl [-15,8,44,-227,49],[1633,1637,1593,1594,1475,1595,1218,1217,384,829,1144,1167,1470,1522,1563,1570,1468,1474,385,388,1016,397,1189,394,1193,572,1472]),
  (scl [240,8,-81,-227,49],[1633,1637,1647,1651,1469,446,1218,1217,1650,1121,1447,1468,1048,1361]),
  (scl [8,-81,-227,49],[1633,1647,1637,1593,1594,1475,1218,1217,1651,1469,1015,1133,1652,1536,1576,1587,1468,1470,385,388,1016,397,1189,1014,1019,1472]),
  (scl [49,-14,-8,-81,-227],[1633,1001,1003,876,1138,1116,526,525,446,348,1647,1475,1474,1570,1588,1584,1470,1294]),
  (scl [-37,44,-14,-8,-81,-227],[1001,1003,876,525,446,1138,1474,668,1654,802,661,1133,1068,1591,1026,320,318,601,1230,1472,1585]),
  (scl [44,-14,-8,-81,-227],[1633,1001,1654,802,661,696,1003,876,1138,1133,525,446,1591,1026,374,320,318,668,1474,1655,1021,1470,1562,1565,1472,1456]),
  (scl [18,-14,-8,-81,-227],[1633,1001,1654,1656,780,1188,1447,409,401,392,696,1190,445,979,1099,407,400,374,1470,1187,1569,1577,517,442,428,1473,977,410,18]),
  (scl [-14,-8,-227,-81],[1654,1656,1657,1021,1297]),
  (scl [-18,-49,-44,14,-8,76,-227],[780,315,498,495,447,401,374,1001,347,384,1297,874,1469,428,1447,1554,1545,432,1473,875,1146,419,19]),
  (scl [-230,-15,-226,-49,-81,-227],[1444,1595,1520,1565,1567,1566,1561,1569,1285]),
  (scl [-44,-8,-81,-227],[1633,1658,1001,1068,374,348,401,447,1647,780,771,849,315,1659,1470,1444,1469,822,831,871,873,1660,1473,1230,868,872,870,869,1579,22]),
  (scl [-37,-226,-8,-81,-227],[1661,1658,1444,1469,1167,1360,1594,1593,1218,668,1001,1121,1068,1591,1026,457,476,601,1230,1576,1564,1475,1441]),
  (scl [-40,225],[446,1167,1469]),
  (scl [-9,-81,-49,223,229,236,-15,44],[348,498,495,1144,784,385,388,1016,397,433,477,1121,1189,655,1129,1193,1467,1205,1472,801,703,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-15,-231,44,-226],[1444,1663,1594,1593,1218,1217,486,822,831,857,1144,1471,1360,1570,1571,1572,1562,1565,1498,1475,1476,696,1124,1664,1468,318,320,1591,1662,404,661,668,1456,1473,1472,325]),
  (scl [-227,-231,44,-226],[1444,1665,1469,1133,1015,1663,1594,1593,1218,1217,1360,1570,1572,1562,1475,1476,1656,1468,385,388,1016,397,1189,655,705,1472]),
  (scl [-9,27,-49,229,30,-14],[1133,1015,385,388,397,655,705,1472]),
  (scl [-231,44,-226],[1444,1594,1593,1218,1217,1665,1469,1015,524,1133,1666,1471,1101,1089,1098,1476,1583,1580,1582,1529,1475,696,1456,1667,1468,318,320,1591,661,668,1472]),
  (scl [-237,-29,-9,-45,-14,-226],[1121,433,1444,1593,1594,483,1475,847,478,1503,1575,1467,1471,657,656,650,1108,1107,1109,659,6]),
  (scl [-81,8,49,-14],[1089,1653,1471]),
  (scl [-9,-45,-14,-226],[1444,1593,1594,483,1475,1133,630,1670,1476,1581,877,572,1015,385,388,397,1189,1669,1472]),
  (scl [-14,44,-226],[1668,1444,1663,1594,1593,1595,1218,1217,525,1133,1474,483,630,1475,1670,1476,1671,1530,1468]),
  (scl [44,-226],[1444,1663,1594,1593,1595,1668,1672,1469,486,822,829,831,857,1471,1474,351,413,414,483,775,777,1475,1651,1574,1575,1566,1573,1001,374,630,1476,406,408,348,1119,340,1662,1473,1195,1027,1194,450,19,18,1196]),
  (scl [-237,18,-226],[1444,1595,1673,714,1471,1594,1593,1572,1575,1501,1525,1578,1568,1475,1598]),
  (scl [224,232,231,-15,-226],[1444,1595,1673,714,1471,384,1674,1476,1661,1647,1218,1217,1468,1597,1500,1496,1502,1285]),
  (scl [24,3,2,223,229,27,29,-49,26,6,-44],[757,467,1449,1448]),
  (scl [3,2,-44,223,229,27,29,-49,26,6],[1676,654,853,1467,836]),
  (scl [-224,-15,-226],[1673,1444,1595,714,1471,384,1674,1476,1647,1124,401,447,857,822,831,1660,1473,601,1048,316,1144,784,757,467,1519,1528,1482,1447,1677,553,610,760,564,1177,1178,1179,1180,1472,969,7,704,1181]),
  (scl [-15,-226],[1444,1595,1673,714,1471,1218,1217,384,1674,1476,1647,1661,1678,1468,1597,1499,1498,1675]),
  (scl [-223,224,-49,-226],[1444,1679,1469,1595,1673,714,1471,467,1218,1217,1497,1498,1501,1499,1500,1496,1502,1476,1219,1468,1016,1667]),
  (scl [-9,223,-49,-226],[1444,1679,1469,847,1133,478,1673,433,1121,1597,1017,1020,1467,1141]),
  (scl [-8,-49,-226],[1444,1679,1469,1595,1673,714,1471,1001,1658,780,1476,1578,1447,1188]),
  (scl [224,-49,-226],[1682,1444,1218,1217,1680,1468,1681]),
  (scl [-2,-49,-226],[1673,447,1444,1595,714,1471,1683,1520,1679,1469,524,1521,1482,1519,1290,1187,517,1456,1528,1133,1015,757,467,472,1143,1447,1030,1188,1472]),
  (scl [-72,-49,-226],[1444,1679,1469,524,1673,401,447,407,1595,714,1471,1683,1520,400,1521,1482,1519,1290,1187,517,1473,1525,1476,348,1524,498,495,1126,405,839,19]),
  (scl [-68,-29,-49,-226],[1684,1444,1679,1469,524,1673,401,447,407,1595,714,1471,1683,1520,400,1521,1482,1519,1290,1187,517,1473,847,478,851,481,1467,657,846]),
  (scl [-71,-49,-226],[1684,1444,1595,1673,714,1471,1683,1482,1519,1521,1526,1525,1476,1524,1520,1528,1527,1438,1679,1469,847,478,845,852,1467,481]),
  (scl [-29,-49,-226],[1687,1685,1684,1673,1444,1595,714,1471,1683,1525,1476,409,1482,1523,1679,1469,979,847,1099,478,392,353,1686,18,698,850,657,481,1467]),
  (scl [-49,-226],[1444,1679,1469,847,1133,524,1015,1595,1673,714,1471,757,467,447,1683,1519,1520,1521,1482,1290,1187,517,1456,1684,1688,1677,553,610,1472,760]),
  (scl [-226],[1444,1595,1593,1594,1673,714,1471,1689,1647,1475,1476,1575]),
  (scl [18],[1690,1633,1470]),
  (scl [-42],[1691,344])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-74],[1691,347]),
  (scl [-41],[1691,377]),
  (scl [-15],[1691,384]),
  (scl [-6],[1691,434]),
  (scl [-11],[1691,468]),
  (scl [-66],[1691,473]),
  (scl [-47],[1691,482]),
  (scl [-40],[1691,484]),
  (scl [-20],[1691,485]),
  (scl [-46],[1691,625]),
  (scl [-73],[1691,867]),
  (scl [227],[1701,1471]),
  (scl [-237,49],[1702,1699,1695,1691,1704,1697,1637,1469,1021,601,476,457,1019,1037,1133,1015,1217,1475,1590,1586,1535,1447,1001,1468,385,388,397,1472]),
  (scl [49],[1695,1704,1637,1469,1705,1476,1658,1653]),
  (scl [-45],[1706,483]),
  (scl [-77],[1706,498]),
  (scl [-39],[1706,696]),
  (scl [-223,-224],[1692,1700,1694,1707,1706,1691,1695,1704,1477,1485,1483,1469,1223,1474]),
  (scl [-23,31,26,29,30,27,229,24,2],[1697,1706,1696,1135,1001,388,553,856,1468,836,1448,1710]),
  (scl [223,31,24,2,29,3,229,26,30,27],[1695,1691,1706,1696,1448,1677,478,1458,1469]),
  (scl [31,26,29,30,27,229,25,24,2],[1697,1135,1001,1711,1472,385,610,1468,1710,1712]),
  (scl [26,29,30,27,229,25,24,2],[1691,1704,1633,1700,1697,1001,1135,1713,476,757,1014,1361,1468]),
  (scl [44,-225],[1707,1694,1700,1692,1706,1691,1704,1474,1458,1488]),
  (scl [-26,2],[1695,1709,1704,1697,1691,1706,1696,1001,324,352,1015,770,1373,789,452,861,1469,1715,401,1473,1487,1506,1468,710,1184,1467]),
  (scl [-29,2],[1695,1709,1704,1706,1691,1697,1716,1135,1001,316,328,1019,449,463,772,1469,1715,401,1473,1487,1506,1243,1468]),
  (scl [-30,2],[1704,1633,1700,1697,1716,1135,1001,457,467,1189,1361,1468]),
  (scl [-27,2],[1633,1704,1709,1716,1135,1001,1016,601,891,1359,1456]),
  (scl [-224,229,24,2],[1706,1695,1704,1709,1691,1719,1718,1717,1716,1714,1133,1469,1715,757,401,1453,763,466,323,1710,1506,1712,1473,843,437])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [229,24,2],[1695,1697,1706,1691,1704,1709,1719,1718,1717,1716,1135,1001,1714,323,1133,1469,1453,1715,401,1720,1468,1243,1017,393,1487,1299]),
  (scl [37,-229,2],[1633,1695,1697,1704,1706,1691,1716,1135,1001,1021,1362,1469,1468,1715,1486,1243]),
  (scl [-9,-37,-229],[1695,1704,1692,1707,1694,1706,1453,1469,1133,1224,517,1034,1017,729]),
  (scl [-229,2],[1695,1697,1704,1707,1694,1700,1692,1691,1706,1716,1135,1001,1722,1453,1469,1723,1468,1531,1533,1474,1223]),
  (scl [2],[1697,1696,1707,1694,1692,1633,1700,1704,1691,1706,1001,1716,1135,1724,1721,397,654,853,1468,836,1710,1467,1140,760,1192,1474,1361,1534,1048,451,1130,23]),
  (scl [-22],[1725,472]),
  (scl [-9],[1725,1121]),
  (scl [-68],[1725,1691,417]),
  (scl [44,-240,-24],[1707,1694,1700,1692,1704,1727,1697,737,1474,668,1534,1468]),
  (scl [-44,-14,-37],[1706,1691,1725,517,1034,438,439,440,441,1139,3]),
  (scl [-37,-24],[1706,1725,1695,1048,1453,1447,1469,1729,1730]),
  (scl [-240,-24],[1691,1695,1727,1697,1704,1731,1021,1469,1715,737,1511,1555,1468,1476,1661]),
  (scl [-24],[1695,1727,1697,1704,1709,1691,1725,1706,1698,1728,1708,1703,1693,315,737,866,640,1731,1021,428,1469,432,1715,353,392,1732,1447,874,1468,1510,1508,1509,1506,1476,1473,348,409,623,875,1146,18,19,405]),
  (scl [-26,230,37,38],[1691,1709,324,352,770,861,1473]),
  (scl [-29,230,37,38],[1691,1709,328,449,463,772,1473]),
  (scl [-224,240,-44],[1695,1704,1733,1726,1709,1691,1725,1706,1708,1703,1693,1447,1048,1030,1223,1469,1147,757,467,401,1505,1510,1509,1506,1476,348,1734,1735,1472,323,466,763,723,1473,402,1145,19]),
  (scl [240,-44],[1733,1706,1695,1727,1697,1691,1709,1725,1704,1708,1703,1693,780,1223,1469,1736,1468,1244,795,1128,1544,1543,19,1476,348]),
  (scl [-225,-44],[1733,1706,1704,1707,1709,1697,1694,1727,1737,780,1453,1511,1547,1545,1430]),
  (scl [-44],[1695,1691,1738,1469,1021,1730]),
  (scl [231],[1739,1692,1700,1694,1707,1474]),
  (scl [-225],[1739,1715]),
  (scl [14],[1741,1695,1469]),
  (scl [-26],[1742,1015]),
  (scl [-25],[1742,1133]),
  (scl [37],[1742,1691,1021]),
  (scl [-104],[1742,1691,1037]),
  (scl [-29],[1742,1691,1019]),
  (scl [-30],[1745,457])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC27 : List Step := [
  (scl [-31],[1745,476]),
  (scl [-27],[1745,601]),
  (scl [-23],[1745,1725,475]),
  (scl [240],[1746,1725,1447]),
  (scl [229],[1751,1748,1726,1733,1749,1750,1747,1743,1744,1472]),
  ([],[1753,1752,1704,1740,1585])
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL000000011
namespace FLTrial.K9RefinedL000000011
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,4,6,7,8,9,10] [⟨141,-1⟩,⟨142,-2⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨155,-2⟩],
  .ray [0,3,4,5,6,7,8,10,11] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨165,-1⟩,⟨182,-1⟩,⟨181,-1⟩],
  .ray [0,3,4,5,7,8,9,10,11] [⟨161,-1⟩,⟨162,-1⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨181,-1⟩],
  .ray [0,4,5,6,7,8,9,10,11] [⟨187,-1⟩,⟨188,-2⟩,⟨189,-1⟩,⟨190,-4⟩,⟨191,-1⟩,⟨192,-2⟩,⟨193,-1⟩],
  .ray [0,3,4,5,7,8,9,11,12] [⟨161,-1⟩,⟨162,-1⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨207,-1⟩,⟨206,-3⟩],
  .ray [0,3,5,6,7,8,9,10,12] [⟨186,-1⟩,⟨142,-3⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨206,-3⟩],
  .ray [0,4,5,6,8,9,10,11,12] [⟨187,-1⟩,⟨188,-2⟩,⟨163,-4⟩,⟨213,-1⟩,⟨214,-2⟩,⟨212,-1⟩,⟨211,-4⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,2,3,5],
  .capacity [0,1,2,4,5],
  .capacity [0,1,2,5,6],
  .capacity [0,1,2,5,7],
  .capacity [0,1,2,5,9],
  .capacity [0,1,2,5,14]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,2,5,20],
  .capacity [0,1,3,4,5],
  .capacity [0,1,3,5,9],
  .capacity [0,1,4,5,6],
  .capacity [0,1,4,5,8],
  .capacity [0,1,4,5,9],
  .capacity [0,1,4,5,12],
  .capacity [0,1,4,5,14],
  .capacity [0,1,4,5,16],
  .capacity [0,1,4,5,17],
  .capacity [0,1,4,5,20],
  .capacity [0,1,5,6,9],
  .capacity [0,1,5,6,14],
  .capacity [0,1,5,6,17],
  .capacity [0,1,5,7,9],
  .capacity [0,1,5,9,17]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,1,5,9,19],
  .capacity [0,1,5,14,17],
  .capacity [0,1,5,16,17],
  .capacity [0,1,5,17,19],
  .capacity [0,2,3,4,5],
  .capacity [0,2,3,5,8],
  .capacity [0,2,3,5,9],
  .capacity [0,2,3,5,14],
  .capacity [0,2,3,5,20],
  .capacity [0,2,4,5,6],
  .capacity [0,2,4,5,7],
  .capacity [0,2,4,5,8],
  .capacity [0,2,4,5,9],
  .capacity [0,2,4,5,13],
  .capacity [0,2,4,5,14],
  .capacity [0,2,4,5,17]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,2,4,5,19],
  .capacity [0,2,5,7,14],
  .capacity [0,2,5,9,14],
  .capacity [0,2,5,9,17],
  .capacity [0,2,5,17,20],
  .capacity [0,3,4,5,6],
  .capacity [0,3,4,5,7],
  .capacity [0,3,4,5,8],
  .capacity [0,3,4,5,9],
  .capacity [0,3,4,5,13],
  .capacity [0,3,4,5,14],
  .capacity [0,3,4,5,17],
  .capacity [0,3,4,5,19],
  .capacity [0,3,5,9,14],
  .capacity [0,3,5,9,20],
  .capacity [0,4,5,6,8]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,4,5,6,9],
  .capacity [0,4,5,9,17],
  .capacity [0,4,5,14,19],
  .capacity [0,4,5,14,20],
  .capacity [1,2,3,4,5],
  .capacity [1,2,3,5,6],
  .capacity [1,2,3,5,7],
  .capacity [1,2,3,5,8],
  .capacity [1,2,3,5,9],
  .capacity [1,2,3,5,14],
  .capacity [1,2,3,5,20],
  .capacity [1,2,4,5,6],
  .capacity [1,2,4,5,7],
  .capacity [1,2,4,5,8],
  .capacity [1,2,4,5,9],
  .capacity [1,2,4,5,12]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,2,4,5,13],
  .capacity [1,2,4,5,14],
  .capacity [1,2,4,5,17],
  .capacity [1,2,4,5,20],
  .capacity [1,2,5,6,7],
  .capacity [1,2,5,6,9],
  .capacity [1,2,5,6,14],
  .capacity [1,2,5,7,9],
  .capacity [1,2,5,9,14],
  .capacity [1,2,5,9,17],
  .capacity [1,2,5,9,20],
  .capacity [1,2,5,14,17],
  .capacity [1,2,5,14,20],
  .capacity [1,3,4,5,6],
  .capacity [1,3,4,5,7],
  .capacity [1,3,4,5,8]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,12],
  .capacity [1,3,4,5,13],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,15],
  .capacity [1,3,4,5,16],
  .capacity [1,3,4,5,17],
  .capacity [1,3,4,5,19],
  .capacity [1,3,4,5,20],
  .capacity [1,3,5,6,9],
  .capacity [1,3,5,7,9],
  .capacity [1,3,5,8,9],
  .capacity [1,3,5,8,14],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,9,17],
  .capacity [1,3,5,9,20]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,3,5,14,19],
  .capacity [1,3,5,14,20],
  .capacity [1,3,5,19,20],
  .capacity [1,4,5,6,8],
  .capacity [1,4,5,6,9],
  .capacity [1,4,5,6,12],
  .capacity [1,4,5,6,17],
  .capacity [1,4,5,6,19],
  .capacity [1,4,5,6,20],
  .capacity [1,4,5,7,8],
  .capacity [1,4,5,7,9],
  .capacity [1,4,5,7,20],
  .capacity [1,4,5,8,9],
  .capacity [1,4,5,8,17],
  .capacity [1,4,5,8,20],
  .capacity [1,4,5,9,12]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,9,17],
  .capacity [1,4,5,9,19],
  .capacity [1,4,5,13,19],
  .capacity [1,4,5,14,19],
  .capacity [1,4,5,14,20],
  .capacity [1,4,5,17,19],
  .capacity [1,5,7,9,14],
  .capacity [1,5,8,19,20],
  .capacity [1,5,9,14,19],
  .capacity [1,5,18,19,20],
  .capacity [2,3,4,5,6],
  .capacity [2,3,4,5,7],
  .capacity [2,3,4,5,8],
  .capacity [2,3,4,5,9],
  .capacity [2,3,4,5,12]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [2,3,4,5,13],
  .capacity [2,3,4,5,14],
  .capacity [2,3,4,5,15],
  .capacity [2,3,4,5,16],
  .capacity [2,3,4,5,17],
  .capacity [2,3,4,5,19],
  .capacity [2,3,4,5,20],
  .capacity [2,3,5,6,9],
  .capacity [2,3,5,6,14],
  .capacity [2,3,5,7,8],
  .capacity [2,3,5,7,9],
  .capacity [2,3,5,7,14],
  .capacity [2,3,5,7,20],
  .capacity [2,3,5,8,9],
  .capacity [2,3,5,8,14],
  .capacity [2,3,5,8,20]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,9,17],
  .capacity [2,3,5,9,19],
  .capacity [2,3,5,9,20],
  .capacity [2,3,5,14,17],
  .capacity [2,3,5,14,20],
  .capacity [2,4,5,6,7],
  .capacity [2,4,5,6,8],
  .capacity [2,4,5,6,9],
  .capacity [2,4,5,6,12],
  .capacity [2,4,5,6,13],
  .capacity [2,4,5,6,14],
  .capacity [2,4,5,6,17],
  .capacity [2,4,5,7,8],
  .capacity [2,4,5,7,9],
  .capacity [2,4,5,7,13]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,4,5,7,14],
  .capacity [2,4,5,7,17],
  .capacity [2,4,5,7,20],
  .capacity [2,4,5,8,9],
  .capacity [2,4,5,8,13],
  .capacity [2,4,5,8,14],
  .capacity [2,4,5,8,17],
  .capacity [2,4,5,8,19],
  .capacity [2,4,5,8,20],
  .capacity [2,4,5,9,12],
  .capacity [2,4,5,9,13],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,9,17],
  .capacity [2,4,5,9,19],
  .capacity [2,4,5,9,20],
  .capacity [2,4,5,12,13]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [2,4,5,13,14],
  .capacity [2,4,5,13,17],
  .capacity [2,4,5,13,19],
  .capacity [2,4,5,14,17],
  .capacity [2,4,5,14,19],
  .capacity [2,4,5,14,20],
  .capacity [2,4,17,19,20],
  .capacity [2,5,6,9,13],
  .capacity [2,5,6,9,17],
  .capacity [2,5,6,14,17],
  .capacity [2,5,7,9,17],
  .capacity [2,5,7,14,17],
  .capacity [2,5,7,14,20],
  .capacity [2,5,7,19,20],
  .capacity [2,5,9,13,17],
  .capacity [2,5,9,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [2,5,18,19,20],
  .capacity [3,4,5,6,7],
  .capacity [3,4,5,6,8],
  .capacity [3,4,5,6,9],
  .capacity [3,4,5,6,12],
  .capacity [3,4,5,6,17],
  .capacity [3,4,5,6,20],
  .capacity [3,4,5,7,8],
  .capacity [3,4,5,7,9],
  .capacity [3,4,5,7,12],
  .capacity [3,4,5,7,13],
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,7,16],
  .capacity [3,4,5,7,17],
  .capacity [3,4,5,7,19],
  .capacity [3,4,5,8,9]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [3,4,5,8,13],
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,17],
  .capacity [3,4,5,8,20],
  .capacity [3,4,5,9,12],
  .capacity [3,4,5,9,13],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,17],
  .capacity [3,4,5,9,20],
  .capacity [3,4,5,12,17],
  .capacity [3,4,5,13,17],
  .capacity [3,4,5,13,20],
  .capacity [3,4,5,14,17],
  .capacity [3,4,5,14,19],
  .capacity [3,4,5,16,17],
  .capacity [3,4,5,17,20]
]
set_option maxHeartbeats 0 in
theorem oksource15 : source15.all checkSource = true := by decide +kernel
noncomputable def source16 : List Source := [
  .capacity [3,5,6,8,14],
  .capacity [3,5,6,9,14],
  .capacity [3,5,6,9,17],
  .capacity [3,5,7,8,14],
  .capacity [3,5,7,9,17],
  .capacity [3,5,7,14,20],
  .capacity [3,5,8,9,14],
  .capacity [3,5,8,9,20],
  .capacity [3,5,8,14,17],
  .capacity [3,5,8,14,20],
  .capacity [3,5,9,13,17],
  .capacity [3,5,9,14,17],
  .capacity [3,5,9,14,19],
  .capacity [3,5,18,19,20],
  .capacity [3,9,13,19,20],
  .capacity [4,5,6,7,9]
]
set_option maxHeartbeats 0 in
theorem oksource16 : source16.all checkSource = true := by decide +kernel
noncomputable def source17 : List Source := [
  .capacity [4,5,6,8,9],
  .capacity [4,5,6,8,13],
  .capacity [4,5,6,8,14],
  .capacity [4,5,6,8,17],
  .capacity [4,5,6,9,14],
  .capacity [4,5,6,9,17],
  .capacity [4,5,6,12,17],
  .capacity [4,5,6,17,20],
  .capacity [4,5,7,8,9],
  .capacity [4,5,7,9,12],
  .capacity [4,5,7,9,13],
  .capacity [4,5,7,9,14],
  .capacity [4,5,7,9,17],
  .capacity [4,5,7,9,19],
  .capacity [4,5,8,9,13],
  .capacity [4,5,8,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource17 : source17.all checkSource = true := by decide +kernel
noncomputable def source18 : List Source := [
  .capacity [4,5,8,9,17],
  .capacity [4,5,8,14,19],
  .capacity [4,5,8,14,20],
  .capacity [4,5,9,12,14],
  .capacity [4,5,9,13,17],
  .capacity [4,5,9,13,19],
  .capacity [4,5,9,13,20],
  .capacity [4,5,9,14,17],
  .capacity [4,5,9,14,19],
  .capacity [4,5,9,14,20],
  .capacity [4,5,9,17,18],
  .capacity [4,5,13,17,20],
  .capacity [4,5,18,19,20],
  .capacity [4,9,13,19,20],
  .capacity [5,14,18,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource18 : source18.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14,source15,source16,source17,source18].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [-1,-7,-12,-19,-16,-21,-28,51,61]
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

end FLTrial.K9RefinedL000000011

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL000000011_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000011_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000011_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000011_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000011_16 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 16 = true ↔ a 1 + a 5 = a 6 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(5,1),(6,-1)] (by decide) ⟨16,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000011_21 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 21 = true ↔ a 1 + a 7 = a 8 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(7,1),(8,-1)] (by decide) ⟨21,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000011_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000011_51 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 51 = true ↔ a 1 + a 8 = a 2 + a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(7,-1),(8,1)] (by decide) ⟨51,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000011_61 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 61 = true ↔ a 2 + a 5 = a 3 + a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000011.rows 222 a h0
    (flagAssign a 9 222) [(2,1),(3,-1),(4,-1),(5,1)] (by decide) ⟨61,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL000000011 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ ¬ (a 1 + a 4 = a 2 + a 3) ∧ a 1 + a 8 = a 2 + a 7 ∧ a 2 + a 5 = a 3 + a 4)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hb
  apply FLTrial.K9RefinedL000000011.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,false), (19,false), (16,false), (21,false), (28,false), (51,true), (61,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL000000011_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL000000011_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL000000011_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL000000011_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL000000011_16 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c5 ((br_K9RefinedL000000011_21 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c6 ((br_K9RefinedL000000011_28 a h0).1 h))
  · exact (br_K9RefinedL000000011_51 a h0).2 c7
  · exact (br_K9RefinedL000000011_61 a h0).2 c8

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1_H3_R1.H1 := FLTrial.Step.S9_K9RefinedL000000011
