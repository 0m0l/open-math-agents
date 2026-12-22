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
namespace FLTrial.K9RefinedL000000111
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
  scl [-141,-142,-143,-144,-145,-146,-147],
  scl [-141,-142,-143,-144,-145,-156,-155],
  scl [-161,-162,-163,-164,-165,-166,-167],
  scl [-141,-142,-143,-144,-145,-176,-175],
  scl [-141,-142,-143,-144,-177,-176,-175],
  scl [-161,-162,-163,-164,-165,-182,-181],
  scl [-161,-162,-163,-164,-183,-182,-181],
  scl [-187,-188,-189,-190,-191,-192,-193],
  scl [-141,-142,-143,-144,-145,-202,-201],
  scl [-161,-142,-185,-144,-208,-207,-206],
  scl [-187,-188,-189,-190,-191,-212,-211],
  scl [-216,-217,-218,-219,-220,-221,-222],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45]
]
noncomputable def baseTableC1 : List Clause := [
  scl [232,46,47,48,49],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-223,-224,-225,-226,-228],
  scl [-223,-224,-225,-227,-228],
  scl [-223,-224,-225,-228,-232],
  scl [-223,-224,-225,-228,-237],
  scl [-223,-224,-226,-227,-228],
  scl [-223,-224,-226,-228,-232],
  scl [-223,-224,-227,-228,-231],
  scl [-223,-224,-227,-228,-232],
  scl [-223,-224,-227,-228,-235],
  scl [-223,-224,-227,-228,-243],
  scl [-223,-225,-226,-227,-228]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-225,-226,-228,-232],
  scl [-223,-225,-227,-228,-232],
  scl [-223,-225,-228,-232,-237],
  scl [-223,-226,-227,-228,-230],
  scl [-223,-226,-227,-228,-231],
  scl [-223,-226,-227,-228,-232],
  scl [-223,-226,-227,-228,-235],
  scl [-223,-226,-227,-228,-236],
  scl [-223,-226,-227,-228,-237],
  scl [-223,-226,-227,-228,-241],
  scl [-223,-226,-227,-228,-242],
  scl [-223,-226,-228,-231,-237],
  scl [-223,-226,-228,-232,-237],
  scl [-223,-226,-237,-242,-243],
  scl [-223,-227,-228,-231,-235],
  scl [-223,-227,-228,-231,-237],
  scl [-223,-227,-228,-231,-242],
  scl [-223,-227,-228,-231,-243],
  scl [-223,-227,-228,-232,-237],
  scl [-224,-225,-226,-227,-228]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-224,-225,-226,-228,-231],
  scl [-224,-225,-226,-228,-232],
  scl [-224,-225,-226,-228,-237],
  scl [-224,-225,-226,-228,-243],
  scl [-224,-225,-227,-228,-230],
  scl [-224,-225,-227,-228,-231],
  scl [-224,-225,-227,-228,-232],
  scl [-224,-225,-227,-228,-235],
  scl [-224,-225,-227,-228,-236],
  scl [-224,-225,-227,-228,-237],
  scl [-224,-225,-227,-228,-242],
  scl [-224,-225,-227,-228,-243],
  scl [-224,-225,-228,-230,-232],
  scl [-224,-225,-228,-230,-237],
  scl [-224,-225,-228,-232,-236],
  scl [-224,-225,-228,-232,-237],
  scl [-224,-225,-228,-232,-242],
  scl [-224,-225,-228,-232,-243],
  scl [-224,-225,-228,-237,-242],
  scl [-224,-225,-228,-237,-243]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-224,-226,-227,-228,-230],
  scl [-224,-226,-227,-228,-231],
  scl [-224,-226,-227,-228,-232],
  scl [-224,-226,-227,-228,-237],
  scl [-224,-226,-227,-228,-242],
  scl [-224,-226,-227,-228,-243],
  scl [-224,-226,-228,-230,-232],
  scl [-224,-226,-228,-231,-237],
  scl [-224,-226,-228,-232,-237],
  scl [-224,-226,-228,-232,-242],
  scl [-224,-226,-228,-232,-243],
  scl [-224,-226,-228,-237,-242],
  scl [-224,-226,-228,-237,-243],
  scl [-224,-226,-228,-242,-243],
  scl [-224,-227,-228,-230,-232],
  scl [-224,-227,-228,-230,-243],
  scl [-224,-227,-228,-231,-232],
  scl [-224,-227,-228,-231,-236],
  scl [-224,-227,-228,-231,-237],
  scl [-224,-227,-228,-231,-243]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-224,-227,-228,-232,-236],
  scl [-224,-227,-228,-232,-237],
  scl [-224,-227,-228,-232,-242],
  scl [-224,-227,-228,-236,-243],
  scl [-224,-227,-228,-237,-242],
  scl [-224,-227,-228,-237,-243],
  scl [-224,-228,-230,-242,-243],
  scl [-224,-228,-231,-242,-243],
  scl [-225,-226,-227,-228,-230],
  scl [-225,-226,-227,-228,-231],
  scl [-225,-226,-227,-228,-232],
  scl [-225,-226,-227,-228,-235],
  scl [-225,-226,-227,-228,-236],
  scl [-225,-226,-227,-228,-237],
  scl [-225,-226,-227,-228,-239],
  scl [-225,-226,-227,-228,-243],
  scl [-225,-226,-228,-230,-231],
  scl [-225,-226,-228,-230,-232],
  scl [-225,-226,-228,-231,-232],
  scl [-225,-226,-228,-231,-235]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-225,-226,-228,-231,-240],
  scl [-225,-226,-228,-231,-243],
  scl [-225,-226,-228,-232,-236],
  scl [-225,-226,-228,-232,-237],
  scl [-225,-226,-228,-232,-243],
  scl [-225,-226,-228,-237,-243],
  scl [-225,-227,-228,-230,-232],
  scl [-225,-227,-228,-230,-237],
  scl [-225,-227,-228,-231,-232],
  scl [-225,-227,-228,-231,-237],
  scl [-225,-227,-228,-231,-243],
  scl [-225,-227,-228,-232,-236],
  scl [-225,-227,-228,-232,-237],
  scl [-225,-227,-228,-232,-241],
  scl [-225,-227,-228,-232,-242],
  scl [-225,-227,-228,-232,-243],
  scl [-225,-227,-228,-236,-237],
  scl [-225,-227,-228,-237,-242],
  scl [-225,-227,-228,-237,-243],
  scl [-225,-228,-232,-237,-243]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-225,-232,-237,-242,-243],
  scl [-226,-227,-228,-230,-231],
  scl [-226,-227,-228,-230,-232],
  scl [-226,-227,-228,-230,-236],
  scl [-226,-227,-228,-230,-237],
  scl [-226,-227,-228,-230,-242],
  scl [-226,-227,-228,-231,-232],
  scl [-226,-227,-228,-231,-235],
  scl [-226,-227,-228,-231,-236],
  scl [-226,-227,-228,-231,-237],
  scl [-226,-227,-228,-231,-242],
  scl [-226,-227,-228,-231,-243],
  scl [-226,-227,-228,-232,-236],
  scl [-226,-227,-228,-232,-237],
  scl [-226,-227,-228,-232,-242],
  scl [-226,-227,-228,-232,-243],
  scl [-226,-227,-228,-235,-237],
  scl [-226,-227,-228,-236,-237],
  scl [-226,-227,-228,-236,-243],
  scl [-226,-227,-228,-237,-241]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-226,-227,-228,-237,-242],
  scl [-226,-228,-230,-237,-242],
  scl [-226,-228,-230,-237,-243],
  scl [-226,-228,-231,-236,-237],
  scl [-226,-228,-231,-237,-243],
  scl [-226,-228,-232,-235,-237],
  scl [-226,-228,-232,-237,-242],
  scl [-226,-232,-237,-242,-243],
  scl [-227,-228,-230,-232,-237],
  scl [-227,-228,-231,-237,-242],
  scl [-227,-228,-231,-237,-243],
  scl [-227,-228,-232,-236,-239],
  scl [-227,-228,-232,-236,-242],
  scl [-227,-228,-232,-236,-243],
  scl [-227,-228,-232,-237,-243],
  scl [-227,-232,-237,-242,-243],
  scl [-228,-230,-232,-237,-242],
  scl [-1],
  scl [-7],
  scl [-12]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-19],
  scl [-16],
  scl [-21],
  scl [28],
  scl [51],
  scl [61]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [10,9], ⟨0, 0, [(9,1),(10,-1)]⟩),
  (scl [14,13], ⟨0, 0, [(13,1),(14,-1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [17,14], ⟨0, 0, [(14,-1),(17,1)]⟩),
  (scl [17,10], ⟨0, 0, [(10,-1),(17,1)]⟩),
  (scl [17,15], ⟨0, 0, [(15,-1),(17,1)]⟩),
  (scl [20,11], ⟨0, 0, [(11,-1),(20,1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [39,28,17,8], ⟨0, 0, [(8,-1),(17,1),(28,-1),(39,1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [72,61,17,13], ⟨0, 0, [(13,-1),(17,1),(61,-1),(72,1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [51,35,13], ⟨0, 0, [(13,1),(35,-1),(51,-1)]⟩),
  (scl [61,28,17,8,-146], ⟨146, 1, [(8,2),(17,1),(28,1),(61,1)]⟩),
  (scl [61,28,8,-144], ⟨144, 1, [(8,2),(28,1),(61,1)]⟩),
  (scl [61,-2,8], ⟨2, 1, [(8,1),(61,1)]⟩),
  (scl [61,28,8,-142], ⟨142, 1, [(8,1),(28,1),(61,1)]⟩),
  (scl [51,59,85,34,13,8,-141], ⟨141, 1, [(8,1),(13,1),(34,-1),(51,1),(59,1),(85,-1)]⟩),
  (scl [-85,55,8], ⟨85, 1, [(8,1),(55,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [51,141,34,13,-20], ⟨20, 1, [(13,-1),(34,1),(51,-1),(141,1)]⟩),
  (scl [51,-55,2,17,8], ⟨55, 1, [(2,-1),(8,1),(17,1),(51,-1)]⟩),
  (scl [144,37,28,13,8,-145], ⟨145, 1, [(8,-1),(13,2),(28,-1),(37,1),(144,2)]⟩),
  (scl [68,81,17], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [61,51,67,17,13], ⟨0, 0, [(13,-1),(17,1),(51,-1),(61,-1),(67,1)]⟩),
  (scl [51,66,17], ⟨0, 0, [(17,-1),(51,1),(66,1)]⟩),
  (scl [13,10], ⟨0, 0, [(10,-1),(13,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [41,18], ⟨0, 0, [(18,-1),(41,1)]⟩),
  (scl [51,39,28,18,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(39,1)]⟩),
  (scl [51,120,34,28,18,8], ⟨0, 0, [(8,1),(18,-2),(28,1),(34,1),(120,-2)]⟩),
  (scl [69,28,13,8], ⟨0, 0, [(8,1),(13,-1),(28,1),(69,-1)]⟩),
  (scl [37,25,17], ⟨0, 0, [(17,1),(25,-1),(37,-1)]⟩),
  (scl [77,25,8], ⟨0, 0, [(8,1),(25,-1),(77,-1)]⟩),
  (scl [14,10], ⟨0, 0, [(10,-1),(14,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [18,15], ⟨0, 0, [(15,-1),(18,1)]⟩),
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [-49,25,9], ⟨49, 1, [(9,1),(25,-1)]⟩),
  (scl [61,51,44,25,18,14,9,-162], ⟨162, 1, [(9,2),(14,3),(18,-1),(25,-2),(44,2),(51,-1),(61,3)]⟩),
  (scl [61,44,9,-163], ⟨163, 1, [(9,1),(44,1),(61,1)]⟩),
  (scl [61,-75,25,18,14,9], ⟨75, 1, [(9,1),(14,1),(18,-1),(25,-1),(61,1)]⟩),
  (scl [51,44,25,18,9,-161], ⟨161, 1, [(9,1),(18,1),(25,-1),(44,1),(51,1)]⟩),
  (scl [34,14], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [45,28,14,9], ⟨0, 0, [(9,-1),(14,1),(28,-1),(45,1)]⟩),
  (scl [14,11], ⟨0, 0, [(11,-1),(14,1)]⟩),
  (scl [49,25,8], ⟨0, 0, [(8,1),(25,-1),(49,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [72,75,37,18,14], ⟨0, 0, [(14,1),(18,-1),(37,1),(72,1),(75,-1)]⟩),
  (scl [78,2,37,25], ⟨0, 0, [(2,1),(25,-1),(37,-1),(78,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [69,25,8], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩),
  (scl [44,25,8], ⟨0, 0, [(8,1),(25,-1),(44,-1)]⟩),
  (scl [33,14], ⟨0, 0, [(14,-1),(33,1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [75,81,28,14,8], ⟨0, 0, [(8,1),(14,-1),(28,1),(75,-1),(81,1)]⟩),
  (scl [81,142,24,18,8], ⟨0, 0, [(8,-1),(18,-1),(24,1),(81,-1),(142,1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [4,8], ⟨0, 0, [(4,-1),(8,1)]⟩),
  (scl [78,-49,2,37,8], ⟨49, 1, [(2,-1),(8,1),(37,1),(78,1)]⟩),
  (scl [75,107,8], ⟨0, 0, [(8,-1),(75,1),(107,1)]⟩),
  (scl [75,108,8], ⟨0, 0, [(75,1),(108,-1)]⟩),
  (scl [71,2,24,-37], ⟨37, 1, [(2,1),(24,-1),(71,-1)]⟩),
  (scl [4,9], ⟨0, 0, [(4,-1),(9,1)]⟩),
  (scl [18,6], ⟨0, 0, [(6,-1),(18,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [144,142,49,28,14], ⟨0, 0, [(14,-1),(28,1),(49,-1),(142,-1),(144,1)]⟩),
  (scl [51,98,28], ⟨0, 0, [(28,1),(51,-1),(98,1)]⟩),
  (scl [51,96,144,142,28,18,14], ⟨0, 0, [(18,-1),(96,-1),(142,1)]⟩),
  (scl [51,95,144,142,28,18,14], ⟨0, 0, [(14,-2),(18,-2),(28,1),(51,-1),(95,1),(142,-1),(144,2)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [163,2], ⟨0, 0, [(2,1),(163,-1)]⟩),
  (scl [44,37,28,9,-161], ⟨161, 1, [(9,1),(28,1),(37,1),(44,1)]⟩),
  (scl [163,44,37,28,9,-164], ⟨164, 1, [(9,1),(28,1),(37,-2),(44,1),(163,3)]⟩),
  (scl [163,44,37,28,9,-162], ⟨162, 1, [(9,-1),(28,2),(37,-1),(44,-1),(163,3)]⟩),
  (scl [163,14,-166], ⟨166, 1, [(14,1),(163,1)]⟩),
  (scl [163,3,-37], ⟨37, 1, [(3,-1),(163,1)]⟩),
  (scl [73,144,142,2,37,14], ⟨0, 0, [(2,-2),(14,-4),(37,-2),(73,1),(142,1),(144,2)]⟩),
  (scl [69,144,2,14], ⟨0, 0, [(2,-1),(14,-1),(69,-1),(144,1)]⟩),
  (scl [2,28,-142], ⟨142, 1, [(2,1),(28,1)]⟩),
  (scl [161,2,-185], ⟨185, 1, [(2,3),(161,1)]⟩),
  (scl [72,2,28,14,-37], ⟨37, 1, [(2,1),(14,-1),(28,1),(72,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [115,28,14,9,-37], ⟨37, 1, [(9,1),(14,-1),(28,1),(115,-1)]⟩),
  (scl [51,18,14,-37], ⟨37, 1, [(14,-1),(18,1),(51,1)]⟩),
  (scl [64,2,14,8], ⟨0, 0, [(14,-1),(64,1)]⟩),
  (scl [40,14], ⟨0, 0, [(14,-1),(40,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [76,2,18,14,8], ⟨0, 0, [(2,-1),(8,1),(14,-1),(18,1),(76,1)]⟩),
  (scl [101,14,8], ⟨0, 0, [(8,1),(14,-1),(101,-1)]⟩),
  (scl [97,2,18], ⟨0, 0, [(2,1),(18,-1),(97,-1)]⟩),
  (scl [99,2,25,8], ⟨0, 0, [(8,1),(25,-1),(99,-1)]⟩),
  (scl [94,2,25,8], ⟨0, 0, [(25,-1),(94,1)]⟩),
  (scl [51,102,2], ⟨0, 0, [(2,-1),(51,1),(102,1)]⟩),
  (scl [51,103,2], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [51,144,49,2,37,18], ⟨0, 0, [(2,-1),(18,-1),(37,1),(49,-1),(51,-1),(144,1)]⟩),
  (scl [51,26,8], ⟨0, 0, [(8,1),(26,-1),(51,-1)]⟩),
  (scl [51,78,142,18], ⟨0, 0, [(18,-1),(51,-1),(78,-1),(142,1)]⟩),
  (scl [18,11], ⟨0, 0, [(11,-1),(18,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [51,35,10], ⟨0, 0, [(10,-1),(35,1),(51,1)]⟩),
  (scl [66,18], ⟨0, 0, [(18,-1),(66,1)]⟩),
  (scl [5,9], ⟨0, 0, [(5,-1),(9,1)]⟩),
  (scl [5,14], ⟨0, 0, [(5,-1),(14,1)]⟩),
  (scl [4,77,-25], ⟨25, 1, [(4,1),(77,-1)]⟩),
  (scl [4,77,61,44,37,14,-191], ⟨191, 1, [(4,4),(14,1),(37,2),(44,1),(61,-1),(77,1)]⟩),
  (scl [4,44,18,-211], ⟨211, 1, [(4,1),(18,1),(44,1)]⟩),
  (scl [4,77,61,44,37,14,-189], ⟨189, 1, [(4,4),(14,-1),(37,2),(44,3),(61,1),(77,-1)]⟩),
  (scl [4,77,61,44,37,14,-212], ⟨212, 1, [(4,4),(14,3),(37,2),(44,3),(61,1),(77,-1)]⟩),
  (scl [4,44,-190], ⟨190, 1, [(4,1),(44,1)]⟩),
  (scl [77,61,44,14,-188], ⟨188, 1, [(14,1),(44,1),(61,1),(77,1)]⟩),
  (scl [77,61,44,37,14,-187], ⟨187, 1, [(14,1),(37,2),(44,1),(61,-1),(77,1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [49,28,17,9], ⟨0, 0, [(9,-1),(17,1),(28,-1),(49,1)]⟩),
  (scl [20,15], ⟨0, 0, [(15,-1),(20,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [64,40], ⟨0, 0, [(40,-1),(64,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [124,49,42,34,28,17], ⟨0, 0, [(17,1),(28,-1),(42,-1),(124,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (scl [59,-71,34,17], ⟨71, 1, [(17,-1),(34,1),(59,1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [51,46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [75,81,46], ⟨0, 0, [(46,1),(75,1),(81,-1)]⟩),
  (scl [51,78,81,46], ⟨0, 0, [(46,1),(51,1),(78,1),(81,-1)]⟩),
  (scl [73,46], ⟨0, 0, [(46,-1),(73,1)]⟩),
  (scl [101,46,28], ⟨0, 0, [(28,1),(46,1),(101,1)]⟩),
  (scl [61,49,44,28,14,-166], ⟨166, 1, [(14,2),(28,-1),(44,1),(49,1),(61,1)]⟩),
  (scl [49,44,37,14,-161], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [61,49,44,37,14,-162], ⟨162, 1, [(14,2),(37,-1),(44,2),(49,2),(61,3)]⟩),
  (scl [61,49,44,28,14,-163], ⟨163, 1, [(14,1),(28,-1),(44,1),(49,1),(61,1)]⟩),
  (scl [61,49,44,37,28,14,-164], ⟨164, 1, [(14,4),(28,-3),(37,-2),(44,4),(49,4),(61,3)]⟩),
  (scl [61,49,44,37,28,14,-165], ⟨165, 1, [(14,5),(28,-3),(37,-1),(44,2),(49,5),(61,3)]⟩),
  (scl [61,49,44,37,28,18,14,-167], ⟨167, 1, [(14,4),(18,3),(28,-3),(37,-2),(44,4),(49,4),(61,3)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [32,14], ⟨0, 0, [(14,-1),(32,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [41,14], ⟨0, 0, [(14,-1),(41,1)]⟩),
  (scl [46,14], ⟨0, 0, [(14,-1),(46,1)]⟩),
  (scl [116,51,44,24], ⟨0, 0, [(24,-1),(44,-1),(51,1),(116,1)]⟩),
  (scl [51,59,-75,44,17,13], ⟨75, 1, [(13,1),(17,-1),(44,-1),(51,1),(59,1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [59,13,-142], ⟨142, 1, [(13,1),(59,1)]⟩),
  (scl [-8,44,28,13], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩),
  (scl [142,-59,13], ⟨59, 1, [(13,-1),(142,1)]⟩),
  (scl [61,44,13,-142], ⟨142, 1, [(13,1),(44,1),(61,1)]⟩),
  (scl [61,51,104,37], ⟨0, 0, [(37,-1),(51,1),(61,1),(104,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [4,13], ⟨0, 0, [(4,-1),(13,1)]⟩),
  (scl [5,13], ⟨0, 0, [(5,-1),(13,1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [51,39,20,13], ⟨0, 0, [(13,1),(20,-1),(39,1),(51,-1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [145,-49,42,2,20,17,13], ⟨49, 1, [(2,-2),(13,-2),(17,-1),(20,-1),(42,1),(145,1)]⟩),
  (scl [141,2,13,-145], ⟨145, 1, [(2,2),(13,2),(141,1)]⟩),
  (scl [120,42,2,20,17,13,-145], ⟨145, 1, [(2,2),(13,3),(17,1),(20,1),(42,-2),(120,-1)]⟩),
  (scl [116,42,2,17], ⟨0, 0, [(42,-1),(116,1)]⟩),
  (scl [117,42,2,17], ⟨0, 0, [(17,1),(42,-1),(117,-1)]⟩),
  (scl [118,142,42,2,17], ⟨0, 0, [(2,1),(17,1),(42,-1),(118,-1),(142,-1)]⟩),
  (scl [118,144,142,20], ⟨0, 0, [(20,-1),(118,-1),(142,-1),(144,1)]⟩),
  (scl [-44,144,2,13], ⟨44, 1, [(2,-1),(13,-1),(144,1)]⟩),
  (scl [3,39,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(39,1)]⟩),
  (scl [121,51,3,37,28,13], ⟨0, 0, [(3,-2),(13,1),(51,1),(121,1)]⟩),
  (scl [51,122,3,37,28,13], ⟨0, 0, [(3,-1),(13,1),(51,1),(122,-1)]⟩),
  (scl [51,126,3,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(51,1),(126,-1)]⟩),
  (scl [51,28,13,123], ⟨0, 0, [(28,-1),(51,1),(123,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [61,3,37,28,17,-182], ⟨182, 1, [(3,4),(17,3),(28,1),(37,2),(61,-1)]⟩),
  (scl [61,3,37,28,-161], ⟨161, 1, [(3,1),(28,1),(37,2),(61,-1)]⟩),
  (scl [61,3,37,28,-164], ⟨164, 1, [(3,4),(28,1),(37,2),(61,-1)]⟩),
  (scl [3,37,13,-183], ⟨183, 1, [(3,1),(13,1),(37,1)]⟩),
  (scl [3,37,-163], ⟨163, 1, [(3,1),(37,1)]⟩),
  (scl [61,3,37,28,-162], ⟨162, 1, [(3,2),(28,2),(37,1),(61,1)]⟩),
  (scl [61,3,42,37,28,-181], ⟨181, 1, [(3,5),(28,2),(37,4),(42,3),(61,-2)]⟩),
  (scl [51,124,28,13], ⟨0, 0, [(28,-1),(51,1),(124,-1)]⟩),
  (scl [3,45,25], ⟨0, 0, [(3,-1),(25,1),(45,1)]⟩),
  (scl [17,6], ⟨0, 0, [(6,-1),(17,1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [60,75,51,37], ⟨0, 0, [(37,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [70,-59,17,13], ⟨59, 1, [(13,-1),(17,1),(70,1)]⟩),
  (scl [-44,61,142,13], ⟨44, 1, [(13,-1),(61,-1),(142,1)]⟩),
  (scl [71,-70,37,17,13], ⟨70, 1, [(13,1),(17,-1),(37,1),(71,1)]⟩),
  (scl [61,126,69,42,37,17,13], ⟨0, 0, [(17,1),(42,-1),(69,-1),(126,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [121,61,69,42,37,28,17,13], ⟨0, 0, [(42,-1),(69,-2),(121,1)]⟩),
  (scl [61,69,122,42,37,28,17,13], ⟨0, 0, [(17,1),(42,-1),(69,-1),(122,-1)]⟩),
  (scl [51,147,141,142,37,28,-17], ⟨17, 2, [(28,2),(37,2),(51,2),(141,-3),(142,-2),(147,1)]⟩),
  (scl [37,28,8,-141], ⟨141, 1, [(8,1),(28,1),(37,1)]⟩),
  (scl [51,28,20,13,8,-17], ⟨17, 1, [(8,-1),(13,1),(20,1),(28,-1),(51,1)]⟩),
  (scl [142,47,37,13,8,-155], ⟨155, 1, [(8,1),(13,1),(37,1),(47,1),(142,1)]⟩),
  (scl [51,142,47,37,28,13,8,-156], ⟨156, 1, [(8,1),(13,2),(28,-1),(37,1),(47,2),(51,2),(142,2)]⟩),
  (scl [77,142,46,37,28,8], ⟨0, 0, [(46,1),(77,1),(142,-1)]⟩),
  (scl [142,46,37,13,8,-176], ⟨176, 1, [(8,1),(13,1),(37,1),(46,1),(142,1)]⟩),
  (scl [51,142,46,37,28,13,8,-175], ⟨175, 1, [(8,3),(13,2),(28,1),(37,3),(46,2),(51,-2),(142,2)]⟩),
  (scl [75,142,47], ⟨0, 0, [(47,1),(75,1),(142,-1)]⟩),
  (scl [34,28,6], ⟨0, 0, [(6,-1),(34,1)]⟩),
  (scl [13,6], ⟨0, 0, [(6,-1),(13,1)]⟩),
  (scl [61,51,68,42,34], ⟨0, 0, [(34,-1),(42,1),(61,-1),(68,1)]⟩),
  (scl [121,61,51,3,42,34,28,13], ⟨0, 0, [(3,-2),(13,1),(51,1),(121,1)]⟩),
  (scl [61,51,122,3,42,34,28,13], ⟨0, 0, [(3,-1),(13,1),(51,1),(122,-1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [51,118,49,44,2,18,13], ⟨0, 0, [(2,1),(13,-1),(44,-1),(51,1),(118,-1)]⟩),
  (scl [75,61,51,49,3,28,18,13], ⟨0, 0, [(13,1),(18,-1),(61,1),(75,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [17,11], ⟨0, 0, [(11,-1),(17,1)]⟩),
  (scl [74,97,28], ⟨0, 0, [(28,1),(74,1),(97,1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [125,13,-21], ⟨21, 1, [(13,1),(125,-1)]⟩),
  (scl [81,142,37,17,13,-20], ⟨20, 1, [(13,-1),(17,1),(37,-1),(81,-1),(142,1)]⟩),
  (scl [61,78,18,13], ⟨0, 0, [(13,1),(18,-1),(61,1),(78,-1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [51,44,34,18,13,-161], ⟨161, 1, [(13,1),(18,1),(34,-1),(44,1),(51,1)]⟩),
  (scl [74,51,34,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(34,-1),(51,1),(74,1)]⟩),
  (scl [75,51,142,34,13,-141], ⟨141, 1, [(13,1),(34,-1),(51,1),(75,-1),(142,1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [75,51,106,8], ⟨0, 0, [(8,-1),(75,1),(106,1)]⟩),
  (scl [114,34,28,13], ⟨0, 0, [(13,1),(28,-1),(34,-1),(114,-1)]⟩),
  (scl [110,55,-59,8], ⟨59, 1, [(8,1),(55,-1),(110,-1)]⟩),
  (scl [51,111,120,34,28,13,8], ⟨0, 0, [(111,1),(120,-1)]⟩),
  (scl [51,115,55,-59,28,8], ⟨59, 1, [(8,1),(28,1),(51,-1),(55,-1),(115,-1)]⟩),
  (scl [28,20,13,8,-42], ⟨42, 1, [(8,-1),(13,1),(20,1),(28,-1)]⟩),
  (scl [76,68,28,13,8], ⟨0, 0, [(68,1),(76,-1)]⟩),
  (scl [142,-55,42,24,13,8], ⟨55, 1, [(8,1),(13,1),(24,-1),(42,1),(142,-1)]⟩),
  (scl [-60,45,2,8], ⟨60, 1, [(2,1),(8,-1),(45,1)]⟩),
  (scl [-8,42,28,20,13], ⟨8, 1, [(13,1),(20,1),(28,-1),(42,-1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [61,81,20,14], ⟨0, 0, [(14,-1),(20,1),(61,-1),(81,1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [51,49,2,20,-143], ⟨143, 1, [(2,2),(20,1),(49,1),(51,1)]⟩),
  (scl [51,-85,2,17], ⟨85, 1, [(2,1),(17,-1),(51,1)]⟩),
  (scl [2,20,-97], ⟨97, 1, [(2,1),(20,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [68,2,20], ⟨0, 0, [(2,-1),(20,1),(68,1)]⟩),
  (scl [81,-71,20,17], ⟨71, 1, [(17,-1),(20,1),(81,1)]⟩),
  (scl [142,-70,17], ⟨70, 1, [(17,-1),(142,1)]⟩),
  (scl [142,3,28], ⟨0, 0, [(3,-1),(28,-1),(142,1)]⟩),
  (scl [3,42,33,20], ⟨0, 0, [(3,-1),(20,1),(33,1),(42,-1)]⟩),
  (scl [3,44,33], ⟨0, 0, [(3,-1),(33,1),(44,1)]⟩),
  (scl [42,37,28,20,9,-161], ⟨161, 1, [(9,1),(20,1),(28,1),(37,1),(42,-1)]⟩),
  (scl [61,42,20,9,-163], ⟨163, 1, [(9,1),(20,1),(42,-1),(61,1)]⟩),
  (scl [61,42,37,28,20,9,-181], ⟨181, 1, [(9,5),(20,5),(28,2),(37,-1),(42,-2),(61,3)]⟩),
  (scl [141,28,8,-37], ⟨37, 1, [(8,-1),(28,-1),(141,1)]⟩),
  (scl [115,-8,42,28,20,17], ⟨8, 1, [(17,1),(20,1),(28,-1),(42,-1),(115,1)]⟩),
  (scl [73,4,61,42,37,28,20,17], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [75,4,61,42,28,20], ⟨0, 0, [(4,-1),(20,1),(28,-1),(75,1)]⟩),
  (scl [4,61,78,42,28,20,17], ⟨0, 0, [(4,-1),(17,1),(78,1)]⟩),
  (scl [61,142,28,17,-146], ⟨146, 1, [(17,1),(28,-1),(61,-1),(142,2)]⟩),
  (scl [61,142,42,20,17,-115], ⟨115, 1, [(17,-1),(20,-1),(42,1),(61,-1),(142,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [110,-85,142,13], ⟨85, 1, [(13,-1),(110,1),(142,1)]⟩),
  (scl [144,49,44,2,-34], ⟨34, 1, [(2,-1),(44,-1),(49,-1),(144,1)]⟩),
  (scl [3,39,28,17], ⟨0, 0, [(3,-1),(17,1),(28,-1),(39,1)]⟩),
  (scl [142,39,17], ⟨0, 0, [(17,1),(39,1),(142,-1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [5,17], ⟨0, 0, [(5,-1),(17,1)]⟩),
  (scl [3,32], ⟨0, 0, [(3,-1),(32,1)]⟩),
  (scl [44,26,20], ⟨0, 0, [(20,1),(26,-1),(44,-1)]⟩),
  (scl [3,45,34], ⟨0, 0, [(3,-1),(34,1),(45,1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩),
  (scl [65,17], ⟨0, 0, [(17,-1),(65,1)]⟩),
  (scl [141,-49,42,20,17], ⟨49, 1, [(17,-1),(20,-1),(42,1),(141,1)]⟩),
  (scl [143,2,-141], ⟨141, 1, [(2,-2),(143,1)]⟩),
  (scl [78,-75,42,17], ⟨75, 1, [(17,1),(42,-1),(78,1)]⟩),
  (scl [105,-78,2,20], ⟨78, 1, [(2,1),(20,-1),(105,-1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [20,6], ⟨0, 0, [(6,-1),(20,1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [37,26,20], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  (scl [67,142,20], ⟨0, 0, [(20,1),(67,1),(142,-1)]⟩),
  (scl [70,142,14], ⟨0, 0, [(14,-1),(70,-1),(142,1)]⟩),
  (scl [64,9], ⟨0, 0, [(9,-1),(64,1)]⟩),
  (scl [51,78,3,28,20], ⟨0, 0, [(3,-1),(20,1),(28,-1),(51,1),(78,1)]⟩),
  (scl [75,3,28,20], ⟨0, 0, [(3,-1),(20,1),(28,-1),(75,1)]⟩),
  (scl [76,61,51,3,28,20,14,9], ⟨0, 0, [(14,-1),(20,1),(61,-1),(76,1)]⟩),
  (scl [51,66,14], ⟨0, 0, [(14,-1),(51,1),(66,1)]⟩),
  (scl [49,34,9], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩),
  (scl [-44,78,3,25], ⟨44, 1, [(3,1),(25,-1),(78,-1)]⟩),
  (scl [51,37,20,14], ⟨0, 0, [(14,-1),(20,1),(37,-1),(51,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [34,10], ⟨0, 0, [(10,-1),(34,1)]⟩),
  (scl [51,38,20,10], ⟨0, 0, [(10,-1),(20,1),(38,-1),(51,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [5,10], ⟨0, 0, [(5,-1),(10,1)]⟩),
  (scl [49,28,14,8], ⟨0, 0, [(8,1),(14,-1),(28,1),(49,-1)]⟩),
  (scl [4,49,28,14], ⟨0, 0, [(4,-1),(14,1),(28,-1),(49,1)]⟩),
  (scl [142,-75,20], ⟨75, 1, [(20,-1),(142,1)]⟩),
  (scl [126,66,78,141,142,20], ⟨0, 0, [(20,-2),(66,1),(78,-1),(126,-1),(142,1)]⟩),
  (scl [66,78,141,144,142,20,123], ⟨0, 0, [(20,-2),(66,1),(78,-1),(123,-1),(142,1)]⟩),
  (scl [125,66,78,141,144,143,142,20], ⟨0, 0, [(20,-2),(78,-2),(125,-2),(141,-1),(142,2),(143,-1),(144,2)]⟩),
  (scl [124,66,78,141,144,142,20], ⟨0, 0, [(20,-2),(78,-2),(124,-2),(141,-1),(142,1),(144,1)]⟩),
  (scl [121,78,141,144,142,20], ⟨0, 0, [(20,-1),(121,1)]⟩),
  (scl [65,141,144,142,20,123], ⟨0, 0, [(20,-1),(65,1),(123,-1)]⟩),
  (scl [125,65,144,143,142,20], ⟨0, 0, [(20,-1),(65,1),(125,-1)]⟩),
  (scl [124,65,144,20], ⟨0, 0, [(20,-3),(65,1),(124,-3),(144,1)]⟩),
  (scl [64,78,141,144,142,20,123], ⟨0, 0, [(20,-1),(64,1),(123,-1)]⟩),
  (scl [126,64,78,141,142,20], ⟨0, 0, [(20,-1),(64,1),(126,-1)]⟩),
  (scl [125,64,78,141,144,143,142,20], ⟨0, 0, [(20,-1),(64,1),(125,-1)]⟩),
  (scl [124,64,78,141,144,142,20], ⟨0, 0, [(20,-1),(64,1),(124,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [141,144,40,20,-175], ⟨175, 1, [(20,2),(40,2),(141,1),(144,2)]⟩),
  (scl [141,144,49,40,-176], ⟨176, 1, [(40,1),(49,-1),(141,1),(144,1)]⟩),
  (scl [141,144,40,-177], ⟨177, 1, [(40,2),(141,1),(144,2)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [81,49,20,-142], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [144,41,20,123], ⟨0, 0, [(20,-1),(41,1),(123,-1)]⟩),
  (scl [51,81,144,142,2,-37], ⟨37, 1, [(2,1),(51,1),(81,-1),(142,1),(144,-1)]⟩),
  (scl [71,51,117,144,142,2,20,14], ⟨0, 0, [(2,1),(14,-1),(51,1),(117,-1)]⟩),
  (scl [71,116,51,144,142,2,20,14], ⟨0, 0, [(51,1),(116,1),(142,-1)]⟩),
  (scl [65,142,49,44], ⟨0, 0, [(44,1),(49,1),(65,1),(142,-1)]⟩),
  (scl [144,44,2,-13], ⟨13, 1, [(2,-1),(44,-1),(144,1)]⟩),
  (scl [144,142,10], ⟨0, 0, [(10,-1),(142,-1),(144,1)]⟩),
  (scl [122,2,20], ⟨0, 0, [(2,1),(20,-1),(122,-1)]⟩),
  (scl [-60,2,25], ⟨60, 1, [(2,1),(25,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [120,-67,2,25], ⟨67, 1, [(2,1),(25,-1),(120,1)]⟩),
  (scl [51,44,20,14], ⟨0, 0, [(14,-1),(20,1),(44,-1),(51,1)]⟩),
  (scl [4,45,25], ⟨0, 0, [(4,-1),(25,1),(45,1)]⟩),
  (scl [163,161,25,14,-162], ⟨162, 1, [(14,3),(25,-3),(161,-1),(163,3)]⟩),
  (scl [28,14,-25], ⟨25, 1, [(14,1),(28,-1)]⟩),
  (scl [51,3,45,35,28], ⟨0, 0, [(3,-1),(28,-1),(35,1),(45,1),(51,1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [51,163,161,3,28,20,9,-17], ⟨17, 1, [(3,-1),(9,1),(20,1),(28,1),(51,1),(161,-1),(163,1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [142,190], ⟨0, 0, [(142,1),(190,-1)]⟩),
  (scl [4,142,40], ⟨0, 0, [(4,-1),(40,1)]⟩),
  (scl [51,122,142,40,8], ⟨0, 0, [(8,-1),(40,1),(51,1),(122,-1)]⟩),
  (scl [51,124,40,8], ⟨0, 0, [(8,-1),(40,1),(51,1),(124,-1)]⟩),
  (scl [121,51,142,40,8], ⟨0, 0, [(8,-2),(40,1),(51,1),(121,1)]⟩),
  (scl [51,5,142,49,44,20], ⟨0, 0, [(5,-1),(44,-1),(142,1)]⟩),
  (scl [126,141,41,20], ⟨0, 0, [(20,-1),(41,1),(126,-1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [124,141,41,20,8], ⟨0, 0, [(20,-1),(41,1),(124,-1)]⟩),
  (scl [125,41,28,20,8], ⟨0, 0, [(20,-1),(41,1),(125,-1)]⟩),
  (scl [121,54,41,28,20,8], ⟨0, 0, [(20,-2),(41,1),(121,1)]⟩),
  (scl [3,45,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(45,1)]⟩),
  (scl [35,11], ⟨0, 0, [(11,-1),(35,1)]⟩),
  (scl [78,2,13,8,-17], ⟨17, 1, [(2,1),(8,-1),(13,1),(78,-1)]⟩),
  (scl [100,2,18], ⟨0, 0, [(2,1),(18,-1),(100,-1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [42,11], ⟨0, 0, [(11,-1),(42,1)]⟩),
  (scl [34,11], ⟨0, 0, [(11,-1),(34,1)]⟩),
  (scl [13,11], ⟨0, 0, [(11,-1),(13,1)]⟩),
  (scl [-54,41,2,8], ⟨54, 1, [(2,-1),(8,1),(41,1)]⟩),
  (scl [74,141,142,2,13,-175], ⟨175, 1, [(2,2),(13,2),(74,2),(141,1),(142,2)]⟩),
  (scl [75,142,2,-97], ⟨97, 1, [(2,1),(75,1),(142,-1)]⟩),
  (scl [75,141,142,2,13,-147], ⟨147, 1, [(2,2),(13,2),(75,-2),(141,1),(142,2)]⟩),
  (scl [115,144,13,-146], ⟨146, 1, [(13,1),(115,-1),(144,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [106,144,142,34,13], ⟨0, 0, [(34,-1),(106,1)]⟩),
  (scl [70,75,111,144,142,2,34], ⟨0, 0, [(2,1),(34,-1),(70,-1),(75,-1),(111,2),(142,2),(144,-1)]⟩),
  (scl [70,75,109,144,142,2,34], ⟨0, 0, [(2,1),(75,1),(109,-1),(142,-1)]⟩),
  (scl [77,144,142,2,13,-41], ⟨41, 1, [(2,1),(13,1),(77,-1),(142,1),(144,-1)]⟩),
  (scl [73,51,141,142,2,13,-201], ⟨201, 1, [(2,1),(13,1),(51,-1),(73,1),(141,1),(142,1)]⟩),
  (scl [73,141,142,2,13,-202], ⟨202, 1, [(2,2),(13,2),(73,2),(141,1),(142,2)]⟩),
  (scl [77,51,141,142,2,13,-155], ⟨155, 1, [(2,1),(13,1),(51,-1),(77,-1),(141,1),(142,1)]⟩),
  (scl [51,175,141,2,13,-46], ⟨46, 2, [(2,-2),(13,-2),(51,2),(141,-3),(175,1)]⟩),
  (scl [72,51,42,2], ⟨0, 0, [(2,-1),(42,1),(51,1),(72,1)]⟩),
  (scl [76,66,28,13,8], ⟨0, 0, [(13,-1),(66,1),(76,1)]⟩),
  (scl [72,51,118,142,34,28,8], ⟨0, 0, [(34,1),(51,1),(72,2),(118,-1),(142,-1)]⟩),
  (scl [72,51,117,142,34,28,8], ⟨0, 0, [(34,1),(51,1),(72,2),(117,-1),(142,-1)]⟩),
  (scl [72,112,142,34,28,13,8], ⟨0, 0, [(34,1),(72,2),(112,-1),(142,-1)]⟩),
  (scl [72,51,109,28,13], ⟨0, 0, [(28,-1),(51,1),(72,1),(109,-1)]⟩),
  (scl [51,107,142,34,13,8], ⟨0, 0, [(13,1),(34,-1),(51,1),(107,1),(142,-1)]⟩),
  (scl [51,108,142,34,13,8], ⟨0, 0, [(8,1),(13,1),(34,-1),(51,1),(108,-1),(142,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [112,51,67,142,34,28,13,8], ⟨0, 0, [(28,-1),(34,-1),(112,-1),(142,1)]⟩),
  (scl [67,109,28,13], ⟨0, 0, [(28,-1),(67,1),(109,-1)]⟩),
  (scl [51,67,117,142,34,28,8], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [51,67,118,142,34,28,8], ⟨0, 0, [(28,-1),(51,1),(118,-1)]⟩),
  (scl [70,142,34,28,8,-141], ⟨141, 1, [(8,1),(28,1),(34,-1),(70,-1),(142,1)]⟩),
  (scl [70,142,8,-146], ⟨146, 1, [(8,1),(70,-1),(142,2)]⟩),
  (scl [85,-81,37,17,8], ⟨81, 1, [(8,-1),(17,1),(37,-1),(85,1)]⟩),
  (scl [117,2,34,18], ⟨0, 0, [(2,1),(18,-2),(34,1),(117,-1)]⟩),
  (scl [13,185,-208], ⟨208, 1, [(13,3),(185,1)]⟩),
  (scl [161,34,185,-207], ⟨207, 1, [(34,3),(161,1),(185,1)]⟩),
  (scl [51,113,-108], ⟨108, 1, [(51,1),(113,1)]⟩),
  (scl [67,42,2], ⟨0, 0, [(2,-1),(42,1),(67,1)]⟩),
  (scl [61,142,2,-144], ⟨144, 1, [(2,1),(61,-1),(142,1)]⟩),
  (scl [61,142,41,2,37,-156], ⟨156, 1, [(2,2),(37,1),(41,2),(61,-3),(142,3)]⟩),
  (scl [61,142,2,37,-143], ⟨143, 1, [(2,2),(37,1),(61,-1),(142,1)]⟩),
  (scl [4,40,28], ⟨0, 0, [(4,-1),(40,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [51,47,14], ⟨0, 0, [(14,-1),(47,1),(51,1)]⟩),
  (scl [69,59], ⟨0, 0, [(59,1),(69,-1)]⟩),
  (scl [3,44,24], ⟨0, 0, [(3,-1),(24,1),(44,1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [2,39,24], ⟨0, 0, [(2,-1),(24,1),(39,1)]⟩),
  (scl [75,126,65], ⟨0, 0, [(65,1),(75,1),(126,-1)]⟩),
  (scl [5,40], ⟨0, 0, [(5,-1),(40,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [40,10], ⟨0, 0, [(10,-1),(40,1)]⟩),
  (scl [32,28,10], ⟨0, 0, [(10,-1),(32,1)]⟩),
  (scl [33,10], ⟨0, 0, [(10,-1),(33,1)]⟩),
  (scl [51,126,40], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [4,33], ⟨0, 0, [(4,-1),(33,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [-66,47,2,37,24], ⟨66, 1, [(2,-1),(24,1),(37,1),(47,1)]⟩),
  (scl [81,47,41,2,37,-24], ⟨24, 1, [(2,1),(37,-1),(41,1),(47,-1),(81,-1)]⟩),
  (scl [47,11], ⟨0, 0, [(11,-1),(47,1)]⟩),
  (scl [51,69,141,144,142,123], ⟨0, 0, [(51,1),(69,-1),(123,-1)]⟩),
  (scl [51,69,122,141,144,142], ⟨0, 0, [(51,1),(69,-1),(122,-1)]⟩),
  (scl [51,124,69,141,144], ⟨0, 0, [(51,1),(69,-1),(124,-1)]⟩),
  (scl [121,51,69,141,144,142], ⟨0, 0, [(51,1),(69,-1),(121,1),(141,-1)]⟩),
  (scl [51,125,69,141,144,143,142], ⟨0, 0, [(51,1),(69,-1),(125,-1)]⟩),
  (scl [51,126,69,141,142], ⟨0, 0, [(51,1),(69,-1),(126,-1)]⟩),
  (scl [51,141,123,177], ⟨0, 0, [(51,2),(123,-2),(141,-7),(177,1)]⟩),
  (scl [51,125,141,143,177], ⟨0, 0, [(51,2),(125,-2),(141,-4),(143,-1),(177,1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩),
  (scl [141,142,44,8,-145], ⟨145, 1, [(8,2),(44,-2),(141,1),(142,2)]⟩),
  (scl [44,28,8,-13], ⟨13, 1, [(8,1),(28,1),(44,-1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [66,141,144,142,47,2,-13], ⟨13, 1, [(2,-1),(47,-1),(66,1),(141,-1),(142,1),(144,1)]⟩),
  (scl [71,141,144,142,2,-13], ⟨13, 1, [(2,-1),(71,-1),(141,-1),(142,1),(144,1)]⟩),
  (scl [61,2,9], ⟨0, 0, [(2,1),(9,-1),(61,-1)]⟩),
  (scl [75,3,26], ⟨0, 0, [(3,1),(26,-1),(75,-1)]⟩),
  (scl [15,6], ⟨0, 0, [(6,-1),(15,1)]⟩),
  (scl [46,10], ⟨0, 0, [(10,-1),(46,1)]⟩),
  (scl [46,15], ⟨0, 0, [(15,-1),(46,1)]⟩),
  (scl [47,15], ⟨0, 0, [(15,-1),(47,1)]⟩),
  (scl [78,3,10], ⟨0, 0, [(3,1),(10,-1),(78,-1)]⟩),
  (scl [75,4,51,59,49,37,-190], ⟨190, 1, [(4,1),(37,-1),(49,1),(51,1),(59,1),(75,-1)]⟩),
  (scl [75,4,51,59,49,15,-189], ⟨189, 1, [(4,4),(15,-1),(49,2),(51,2),(59,3),(75,-3)]⟩),
  (scl [4,51,59,15,10,-192], ⟨192, 1, [(4,1),(10,1),(15,1),(51,1),(59,1)]⟩),
  (scl [4,51,59,49,15,10,-193], ⟨193, 1, [(4,1),(10,3),(15,3),(49,2),(51,-1),(59,3)]⟩),
  (scl [4,51,59,49,15,10,-191], ⟨191, 1, [(4,3),(10,1),(15,1),(49,2),(51,1),(59,1)]⟩),
  (scl [4,51,-75,10], ⟨75, 1, [(4,1),(10,-1),(51,1)]⟩),
  (scl [4,51,59,15,10,-188], ⟨188, 1, [(4,1),(10,-1),(15,1),(51,1),(59,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [4,51,59,49,15,10,-187], ⟨187, 1, [(4,-1),(10,1),(15,1),(49,2),(51,1),(59,1)]⟩),
  (scl [4,51,-59,49,15,10,191], ⟨59, 1, [(4,-3),(10,-1),(15,-1),(49,-2),(51,-1),(191,1)]⟩),
  (scl [4,51,126,-59,49,37,10], ⟨59, 1, [(4,1),(10,-1),(37,1),(49,-1),(51,1),(126,-1)]⟩),
  (scl [4,51,122], ⟨0, 0, [(51,1),(122,-1)]⟩),
  (scl [4,121,51], ⟨0, 0, [(4,-1),(51,1),(121,1)]⟩),
  (scl [4,51,49,37,15,123], ⟨0, 0, [(37,-1),(51,1),(123,-1)]⟩),
  (scl [71,4,51,124,37,15,10], ⟨0, 0, [(37,-1),(51,1),(124,-1)]⟩),
  (scl [4,51,64,49,37,15,10], ⟨0, 0, [(4,-1),(64,1)]⟩),
  (scl [4,124,69,49,37,28,15,10], ⟨0, 0, [(4,1),(15,-1),(69,-1),(124,-1)]⟩),
  (scl [4,65,49,37,28,10], ⟨0, 0, [(4,-1),(49,1),(65,1)]⟩),
  (scl [66,37,15], ⟨0, 0, [(15,-1),(66,1)]⟩),
  (scl [70,4,124,49,37,28,15,10], ⟨0, 0, [(10,1),(15,-1),(124,-1)]⟩),
  (scl [72,4,10], ⟨0, 0, [(4,-1),(10,1),(72,1)]⟩),
  (scl [125,37,28,15,10], ⟨0, 0, [(10,1),(15,-1),(28,1),(37,-1),(125,-1)]⟩),
  (scl [4,64,49,38,28,10], ⟨0, 0, [(10,-1),(28,-1),(38,3),(49,-1),(64,1)]⟩),
  (scl [4,66,49,38,28,15,10], ⟨0, 0, [(15,-1),(38,1),(66,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [71,4,49,38,10], ⟨0, 0, [(4,1),(10,-1),(38,1),(49,-1),(71,-1)]⟩),
  (scl [51,49,32,15], ⟨0, 0, [(15,-1),(32,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [51,-75,3,44,25], ⟨75, 1, [(3,1),(25,-1),(44,-1),(51,1)]⟩),
  (scl [75,-44,51,3,25], ⟨44, 1, [(3,1),(25,-1),(51,1),(75,-1)]⟩),
  (scl [74,51,14], ⟨0, 0, [(14,-1),(51,1),(74,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [75,-44,51,49,3,9], ⟨44, 1, [(3,1),(9,-1),(49,1),(51,1),(75,-1)]⟩),
  (scl [49,28,9,-14], ⟨14, 1, [(9,1),(28,1),(49,-1)]⟩),
  (scl [51,28,18,10], ⟨0, 0, [(10,-1),(18,1),(28,-1),(51,1)]⟩),
  (scl [4,32], ⟨0, 0, [(4,-1),(32,1)]⟩),
  (scl [-44,61,163,9], ⟨44, 1, [(9,-1),(61,-1),(163,1)]⟩),
  (scl [61,126,37,18,14,9,-163], ⟨163, 1, [(9,1),(14,1),(18,-1),(37,1),(61,1),(126,-1)]⟩),
  (scl [61,122,18,14,9], ⟨0, 0, [(14,1),(18,-1),(122,-1)]⟩),
  (scl [124,37,25,18,14,9], ⟨0, 0, [(9,1),(18,-1),(124,-1)]⟩),
  (scl [121,61,18,14,9], ⟨0, 0, [(18,-1),(121,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [61,125,69,28,18,14,9], ⟨0, 0, [(14,1),(18,-1),(125,-1)]⟩),
  (scl [70,61,125,37,28,18,14,9], ⟨0, 0, [(14,1),(18,-1),(125,-1)]⟩),
  (scl [61,166,3,25,18,14,-167], ⟨167, 1, [(3,2),(14,-1),(18,3),(25,-1),(61,-1),(166,2)]⟩),
  (scl [166,3,14,-37], ⟨37, 1, [(3,-1),(14,-1),(166,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [41,10], ⟨0, 0, [(10,-1),(41,1)]⟩),
  (scl [40,34], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [75,4,28,18], ⟨0, 0, [(4,-1),(18,1),(28,-1),(75,1)]⟩),
  (scl [37,18,-35], ⟨35, 1, [(18,1),(37,-1)]⟩),
  (scl [4,49,37,28,10,190,-188], ⟨188, 1, [(4,1),(10,-1),(28,1),(37,1),(49,-1),(190,1)]⟩),
  (scl [35,15], ⟨0, 0, [(15,-1),(35,1)]⟩),
  (scl [4,49,192,-191], ⟨191, 1, [(4,2),(49,2),(192,1)]⟩),
  (scl [4,120,49,28,15,10,190,-192], ⟨192, 1, [(4,1),(10,2),(15,-1),(28,2),(49,-1),(120,-1),(190,1)]⟩),
  (scl [4,117,49,28,15,10,190], ⟨0, 0, [(4,1),(15,-1),(117,-1)]⟩),
  (scl [116,15,10], ⟨0, 0, [(15,-1),(116,1)]⟩),
  (scl [4,61,118,49,28,15,190], ⟨0, 0, [(15,-1),(49,-1),(118,-1),(190,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [42,15], ⟨0, 0, [(15,-1),(42,1)]⟩),
  (scl [4,51,49,187,-193], ⟨193, 1, [(4,4),(49,-4),(51,-4),(187,3)]⟩),
  (scl [51,81,142,49,44,37,28,10], ⟨0, 0, [(10,-1),(28,-1),(44,-1),(51,1),(81,-1),(142,1)]⟩),
  (scl [51,10,-26], ⟨26, 1, [(10,1),(51,-1)]⟩),
  (scl [51,163,28,10,-211], ⟨211, 1, [(10,1),(28,1),(51,-1),(163,1)]⟩),
  (scl [-60,163,10], ⟨60, 1, [(10,-1),(163,1)]⟩),
  (scl [49,44,37,28,10,-187], ⟨187, 1, [(10,1),(28,1),(37,1),(44,1),(49,1)]⟩),
  (scl [10,6], ⟨0, 0, [(6,-1),(10,1)]⟩),
  (scl [61,37,10,187,-192], ⟨192, 1, [(10,2),(37,-2),(61,2),(187,1)]⟩),
  (scl [61,37,28,15,187,-193], ⟨193, 1, [(15,4),(28,-4),(37,-4),(61,4),(187,3)]⟩),
  (scl [61,37,28,187,-189], ⟨189, 1, [(28,-4),(37,-4),(61,4),(187,3)]⟩),
  (scl [61,37,28,187,-190], ⟨190, 1, [(28,-1),(37,-2),(61,1),(187,1)]⟩),
  (scl [61,44,37,28,187,-191], ⟨191, 1, [(28,-4),(37,-8),(44,-4),(61,4),(187,5)]⟩),
  (scl [61,-4,44,37,28,187], ⟨4, 1, [(28,-1),(37,-2),(44,-1),(61,1),(187,1)]⟩),
  (scl [75,144,142,42,33,28], ⟨0, 0, [(33,1),(42,-1),(75,-1),(142,2),(144,-1)]⟩),
  (scl [75,142,42,38], ⟨0, 0, [(38,1),(42,1),(75,1),(142,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [142,18,8,-206], ⟨206, 1, [(8,1),(18,1),(142,1)]⟩),
  (scl [9,6], ⟨0, 0, [(6,-1),(9,1)]⟩),
  (scl [81,9,123], ⟨0, 0, [(81,1),(123,-1)]⟩),
  (scl [75,162,161,28,9,-35], ⟨35, 3, [(9,3),(28,3),(75,-3),(161,-2),(162,1)]⟩),
  (scl [75,3,42,38,28], ⟨0, 0, [(3,-1),(28,-1),(38,1),(42,1),(75,1)]⟩),
  (scl [73,3,45,9], ⟨0, 0, [(9,-1),(45,1),(73,1)]⟩),
  (scl [34,15], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [120,49,42,33,28,17,8], ⟨0, 0, [(33,1),(42,-1),(120,-1)]⟩),
  (scl [146,142,8,-17], ⟨17, 1, [(8,-1),(142,-1),(146,1)]⟩),
  (scl [65,141,142,42], ⟨0, 0, [(42,-1),(65,1)]⟩),
  (scl [51,64,141,142,49,42], ⟨0, 0, [(42,-1),(64,1)]⟩),
  (scl [68,141,142,42], ⟨0, 0, [(42,1),(68,3),(141,2),(142,-3)]⟩),
  (scl [77,51,163,47,28], ⟨0, 0, [(47,1),(51,1),(77,1),(163,-1)]⟩),
  (scl [73,51,47], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [51,78,163,47], ⟨0, 0, [(47,1),(51,1),(78,1),(163,-1)]⟩),
  (scl [77,162,161,46], ⟨0, 0, [(46,3),(77,3),(161,-1),(162,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [51,95,163,161,46], ⟨0, 0, [(46,-2),(51,2),(95,2),(161,-1),(163,1)]⟩),
  (scl [99,163,161,46], ⟨0, 0, [(46,1),(99,1),(163,-1)]⟩),
  (scl [94,163,161,46], ⟨0, 0, [(46,-1),(94,1)]⟩),
  (scl [100,163,161,46], ⟨0, 0, [(46,1),(100,1),(163,-1)]⟩),
  (scl [51,96,163,161,46], ⟨0, 0, [(46,1),(96,1),(163,-1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [11,6], ⟨0, 0, [(6,-1),(11,1)]⟩),
  (scl [51,5,49,44,37,28,11,-222], ⟨222, 1, [(5,5),(11,2),(28,2),(37,2),(44,2),(49,2),(51,-3)]⟩),
  (scl [51,5,49,44,37,28,11,-221], ⟨221, 1, [(5,5),(11,1),(28,1),(37,1),(44,1),(49,1),(51,1)]⟩),
  (scl [5,49,-220], ⟨220, 1, [(5,1),(49,1)]⟩),
  (scl [51,5,49,44,37,28,11,-218], ⟨218, 1, [(5,5),(11,-2),(28,-2),(37,3),(44,3),(49,3),(51,-2)]⟩),
  (scl [51,5,49,44,37,28,11,-217], ⟨217, 1, [(5,5),(11,-3),(28,2),(37,2),(44,2),(49,2),(51,-3)]⟩),
  (scl [51,5,49,44,37,28,11,-219], ⟨219, 1, [(5,5),(11,-1),(28,-1),(37,-1),(44,4),(49,4),(51,-1)]⟩),
  (scl [51,49,44,37,28,11,-216], ⟨216, 1, [(11,1),(28,1),(37,1),(44,1),(49,1),(51,1)]⟩),
  (scl [61,51,49,44,37,28,11,190], ⟨0, 0, [(11,-1),(37,1),(44,-1),(51,-1),(61,-1),(190,1)]⟩),
  (scl [76,51,142,28,14,9,-161], ⟨161, 1, [(9,1),(14,-1),(28,1),(51,1),(76,-1),(142,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [114,14,9], ⟨0, 0, [(9,1),(14,-1),(114,-1)]⟩),
  (scl [51,42,14], ⟨0, 0, [(14,-1),(42,1),(51,1)]⟩),
  (scl [70,106,9], ⟨0, 0, [(9,-1),(70,1),(106,1)]⟩),
  (scl [70,109,163,44,35,28,14,9], ⟨0, 0, [(14,1),(28,-1),(35,-1),(44,-1),(70,1),(109,-1)]⟩),
  (scl [70,111,163,44,35,28,14,9], ⟨0, 0, [(14,-2),(28,1),(35,1),(70,-1),(111,1),(163,1)]⟩),
  (scl [112,163,44,28,14,9], ⟨0, 0, [(14,-1),(112,-1),(163,1)]⟩),
  (scl [68,78,166,163,44,35,28,9], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [71,163,44,28,9,-165], ⟨165, 1, [(9,3),(28,2),(44,-1),(71,1),(163,2)]⟩),
  (scl [110,163,-71,35,9], ⟨71, 1, [(9,-2),(35,1),(110,1),(163,1)]⟩),
  (scl [107,163,44,35,9], ⟨0, 0, [(35,-1),(107,1)]⟩),
  (scl [70,108,166,163,44,35,28,9], ⟨0, 0, [(35,-1),(44,-1),(108,-1),(163,1)]⟩),
  (scl [72,75,44,35,14], ⟨0, 0, [(14,1),(35,-1),(72,1),(75,-1)]⟩),
  (scl [51,40,37,28,11], ⟨0, 0, [(11,-1),(40,1)]⟩),
  (scl [51,32,28,11], ⟨0, 0, [(11,-1),(32,1)]⟩),
  (scl [70,61,49,3,33,28,17], ⟨0, 0, [(3,-1),(33,1),(70,1)]⟩),
  (scl [72,61,49,3,33,28,17], ⟨0, 0, [(3,-1),(17,1),(61,-1),(72,2)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [61,69,49,3,33,28,17], ⟨0, 0, [(3,-1),(33,1),(69,1)]⟩),
  (scl [4,49,28,17], ⟨0, 0, [(4,-1),(17,1),(28,-1),(49,1)]⟩),
  (scl [51,49,28,18,220], ⟨0, 0, [(18,1),(28,-1),(49,1),(51,1),(220,-1)]⟩),
  (scl [51,163,3,28,18,-25], ⟨25, 1, [(3,1),(18,1),(28,-1),(51,1),(163,-1)]⟩),
  (scl [51,49,44,34,28,18,190], ⟨0, 0, [(34,1),(44,1),(49,1),(190,-1)]⟩),
  (scl [51,49,44,35,28,190], ⟨0, 0, [(28,-1),(35,1),(44,1),(49,1),(51,1),(190,-1)]⟩),
  (scl [49,3,44,34,28], ⟨0, 0, [(3,-1),(28,-1),(34,1),(44,1),(49,1)]⟩),
  (scl [51,-71,49,3,35,28], ⟨71, 1, [(3,1),(28,1),(35,-1),(49,-1),(51,-1)]⟩),
  (scl [51,3,18,-166], ⟨166, 1, [(3,1),(18,1),(51,1)]⟩),
  (scl [51,166,3,-18], ⟨18, 1, [(3,-1),(51,-1),(166,1)]⟩),
  (scl [51,5,28,15], ⟨0, 0, [(5,-1),(15,1),(28,-1),(51,1)]⟩),
  (scl [28,15,-26], ⟨26, 1, [(15,1),(28,-1)]⟩),
  (scl [51,28,15,-10], ⟨10, 1, [(15,1),(28,-1),(51,1)]⟩),
  (scl [71,3,-9], ⟨9, 1, [(3,1),(71,-1)]⟩),
  (scl [14,6], ⟨0, 0, [(6,-1),(14,1)]⟩),
  (scl [33,15], ⟨0, 0, [(15,-1),(33,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [-67,3,26], ⟨67, 1, [(3,1),(26,-1)]⟩),
  (scl [75,3,44,18,9,-167], ⟨167, 1, [(3,2),(9,1),(18,4),(44,2),(75,1)]⟩),
  (scl [4,38,-163], ⟨163, 1, [(4,1),(38,1)]⟩),
  (scl [71,-3,9], ⟨3, 1, [(9,1),(71,1)]⟩),
  (scl [51,97,2,38,17], ⟨0, 0, [(2,-1),(17,1),(38,1),(51,-1),(97,1)]⟩),
  (scl [47,44,26], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [33,11], ⟨0, 0, [(11,-1),(33,1)]⟩),
  (scl [51,46,37,11], ⟨0, 0, [(11,-1),(46,1)]⟩),
  (scl [51,40,15], ⟨0, 0, [(15,-1),(40,1)]⟩),
  (scl [51,161,49,44,-18], ⟨18, 1, [(44,-1),(49,-1),(51,-1),(161,1)]⟩),
  (scl [65,14], ⟨0, 0, [(14,-1),(65,1)]⟩),
  (scl [164,161,44,-165], ⟨165, 1, [(44,-3),(161,1),(164,1)]⟩),
  (scl [61,78,44,37,28,14,190], ⟨0, 0, [(14,1),(44,1),(78,1),(190,-1)]⟩),
  (scl [75,142,44,35], ⟨0, 0, [(35,-1),(44,-1),(75,-1),(142,1)]⟩),
  (scl [73,51,164,162,161,211], ⟨0, 0, [(51,-1),(73,1),(161,1),(211,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [73,51,3,45,38,15,10], ⟨0, 0, [(15,-1),(38,2),(51,-1),(73,1)]⟩),
  (scl [4,61,-49,37,10], ⟨49, 1, [(4,1),(10,-1),(37,1),(61,-1)]⟩),
  (scl [75,51,114,141,143,37,28], ⟨0, 0, [(28,-4),(51,-2),(75,2),(114,-2),(141,3),(143,-1)]⟩),
  (scl [75,112,51,141,37,28], ⟨0, 0, [(75,1),(112,-1)]⟩),
  (scl [77,142,17], ⟨0, 0, [(17,-1),(77,-1),(142,1)]⟩),
  (scl [61,51,81,3,38,28,9], ⟨0, 0, [(38,1),(51,-1),(61,-1),(81,1)]⟩),
  (scl [73,142,17], ⟨0, 0, [(17,-1),(73,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [228],[183,18]),
  (scl [-39,-17,-8],[184,197]),
  (scl [-48],[185,198]),
  (scl [-79],[185,200]),
  (scl [-80],[185,201]),
  (scl [-74,-17],[185,205]),
  (scl [-72,-17,-13],[186,208]),
  (scl [-35,-13],[185,211]),
  (scl [-17,-8,146],[186,184,212]),
  (scl [-8,144],[186,184,213]),
  (scl [2,-8],[186,214]),
  (scl [-8,142],[186,184,215]),
  (scl [-59,-85,-34,-13,-8,141],[185,216]),
  (scl [-141,-34,-13,20],[185,219]),
  (scl [55,-2,-17,-8],[185,220]),
  (scl [-144,-37,-13,-8,145],[184,221]),
  (scl [-67,-17,-13],[186,185,223]),
  (scl [-66,-17],[185,224]),
  (scl [-39,-18,-13,-8],[185,184,229]),
  (scl [-120,-34,-18,-8],[185,184,230]),
  (scl [-69,-13,-8],[184,231]),
  (scl [-44,-25,-18,-14,-9,162],[186,185,239]),
  (scl [-44,-9,163],[186,240]),
  (scl [75,-25,-18,-14,-9],[186,241]),
  (scl [-44,-25,-18,-9,161],[185,242]),
  (scl [-45,-14,-9],[184,245]),
  (scl [-75,-81,-14,-8],[184,255]),
  (scl [-144,-142,-49,-14],[184,267])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-98],[185,184,268]),
  (scl [-96,-144,-142,-18,-14],[185,184,269]),
  (scl [-95,-144,-142,-18,-14],[185,184,270]),
  (scl [-44,-37,-9,161],[184,273]),
  (scl [-163,-44,-37,-9,164],[184,274]),
  (scl [-163,-44,-37,-9,162],[184,275]),
  (scl [-2,142],[184,280]),
  (scl [-72,-2,-14,37],[184,282]),
  (scl [-115,-14,-9,37],[184,283]),
  (scl [-18,-14,37],[185,284]),
  (scl [-102,-2],[185,293]),
  (scl [-103,-2],[185,294]),
  (scl [-144,-49,-2,-37,-18],[185,295]),
  (scl [-26,-8],[185,296]),
  (scl [-78,-142,-18],[185,297]),
  (scl [-35,-10],[185,299]),
  (scl [-4,-77,-44,-37,-14,191],[186,304]),
  (scl [-4,-77,-44,-37,-14,189],[186,306]),
  (scl [-4,-77,-44,-37,-14,212],[186,307]),
  (scl [-77,-44,-14,188],[186,309]),
  (scl [-77,-44,-37,-14,187],[186,310]),
  (scl [-49,-17,-9],[184,315]),
  (scl [-124,-49,-42,-34,-17],[184,325]),
  (scl [-46,-20],[185,333]),
  (scl [-78,-81,-46],[185,335]),
  (scl [-101,-46],[184,337]),
  (scl [-49,-44,-14,166],[186,184,338]),
  (scl [-49,-44,-37,-14,162],[186,340])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-49,-44,-14,163],[186,184,341]),
  (scl [-49,-44,-37,-14,164],[186,184,342]),
  (scl [-49,-44,-37,-14,165],[186,184,343]),
  (scl [-49,-44,-37,-18,-14,167],[186,184,344]),
  (scl [-116,-44,-24],[185,349]),
  (scl [-59,75,-44,-17,-13],[185,350]),
  (scl [-13,24],[184,352]),
  (scl [8,-44,-13],[184,354]),
  (scl [-44,-13,142],[186,356]),
  (scl [-104,-37],[186,185,357]),
  (scl [-47,-17],[185,361]),
  (scl [-39,-20,-13],[185,364]),
  (scl [-3,-39,-13],[184,374]),
  (scl [-121,-3,-37,-13],[185,184,375]),
  (scl [-122,-3,-37,-13],[185,184,376]),
  (scl [-126,-3,-13],[185,184,377]),
  (scl [-13,-123],[185,184,378]),
  (scl [-3,-37,-17,182],[186,184,379]),
  (scl [-3,-37,161],[186,184,380]),
  (scl [-3,-37,164],[186,184,381]),
  (scl [-3,-37,162],[186,184,384]),
  (scl [-3,-42,-37,181],[186,184,385]),
  (scl [-124,-13],[185,184,386]),
  (scl [-60,-75,-37],[185,390]),
  (scl [44,-142,-13],[186,392]),
  (scl [-126,-69,-42,-37,-17,-13],[186,394]),
  (scl [-121,-69,-42,-37,-17,-13],[186,184,395]),
  (scl [-69,-122,-42,-37,-17,-13],[186,184,396])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-147,-141,-142,-37,17],[185,184,397]),
  (scl [-37,-8,141],[184,398]),
  (scl [-20,-13,-8,17],[185,184,399]),
  (scl [-142,-47,-37,-13,-8,156],[185,184,401]),
  (scl [-77,-142,-46,-37,-8],[184,402]),
  (scl [-142,-46,-37,-13,-8,175],[185,184,404]),
  (scl [-34,-6],[184,406]),
  (scl [-68,-42,-34],[186,185,408]),
  (scl [-121,-3,-42,-34,-13],[186,185,184,409]),
  (scl [-122,-3,-42,-34,-13],[186,185,184,410]),
  (scl [-118,-49,-44,-2,-18,-13],[185,413]),
  (scl [-75,-49,-3,-18,-13],[186,185,184,414]),
  (scl [-43],[185,415]),
  (scl [-74,-97],[184,417]),
  (scl [-125,-13],[183,419]),
  (scl [-78,-18,-13],[186,421]),
  (scl [-44,-34,-18,-13,161],[185,423]),
  (scl [-74,-34,-13,-8],[185,184,424]),
  (scl [-75,-142,-34,-13,141],[185,425]),
  (scl [-119],[185,184,426]),
  (scl [-75,-106,-8],[185,427]),
  (scl [-114,-34,-13],[184,428]),
  (scl [-111,-120,-34,-13,-8],[185,184,430]),
  (scl [-115,-55,59,-8],[185,184,431]),
  (scl [-20,-13,-8,42],[184,432]),
  (scl [-76,-68,-13,-8],[184,433]),
  (scl [8,-42,-20,-13],[184,436]),
  (scl [-81,-20,-14],[186,438])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-17,42],[185,439]),
  (scl [-49,-2,-20,143],[185,440]),
  (scl [85,-2,-17],[185,441]),
  (scl [-142,-3],[184,446]),
  (scl [-42,-37,-20,-9,161],[184,449]),
  (scl [-42,-20,-9,163],[186,450]),
  (scl [-42,-37,-20,-9,181],[186,184,451]),
  (scl [-141,-8,37],[184,452]),
  (scl [-115,8,-42,-20,-17],[184,453]),
  (scl [-73,-4,-42,-37,-20,-17],[186,184,454]),
  (scl [-75,-4,-42,-20],[186,184,455]),
  (scl [-4,-78,-42,-20,-17],[186,184,456]),
  (scl [-142,-17,146],[186,184,457]),
  (scl [-142,-42,-20,-17,115],[186,458]),
  (scl [-3,-39,-17],[184,461]),
  (scl [-78,-3,-20],[185,184,481]),
  (scl [-75,-3,-20],[184,482]),
  (scl [-76,-3,-20,-14,-9],[186,185,184,483]),
  (scl [-66,-14],[185,484]),
  (scl [-37,-20,-14],[185,487]),
  (scl [-38,-20,-10],[185,490]),
  (scl [-49,-14,-8],[184,492]),
  (scl [-4,-49,-14],[184,493]),
  (scl [-49,-41],[182,507]),
  (scl [-81,-144,-142,-2,37],[185,515]),
  (scl [-71,-117,-144,-142,-2,-20,-14],[185,516]),
  (scl [-71,-116,-144,-142,-2,-20,-14],[185,517]),
  (scl [-44,-20,-14],[185,524])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-14,25],[184,527]),
  (scl [-3,-45,-35],[185,184,528]),
  (scl [-163,-161,-3,-20,-9,17],[185,184,530]),
  (scl [-122,-142,-40,-8],[185,534]),
  (scl [-124,-40,-8],[185,535]),
  (scl [-121,-142,-40,-8],[185,536]),
  (scl [-5,-142,-49,-44,-20],[185,537]),
  (scl [-125,-41,-20,-8],[184,540]),
  (scl [-121,-54,-41,-20,-8],[184,541]),
  (scl [-3,-45,-13],[184,542]),
  (scl [-73,-141,-142,-2,-13,201],[185,559]),
  (scl [-77,-141,-142,-2,-13,155],[185,561]),
  (scl [-175,-141,-2,-13,46],[185,562]),
  (scl [-72,-42,-2],[185,563]),
  (scl [-76,-66,-13,-8],[184,564]),
  (scl [-72,-118,-142,-34,-8],[185,184,565]),
  (scl [-72,-117,-142,-34,-8],[185,184,566]),
  (scl [-72,-112,-142,-34,-13,-8],[184,567]),
  (scl [-72,-109,-13],[185,184,568]),
  (scl [-107,-142,-34,-13,-8],[185,569]),
  (scl [-108,-142,-34,-13,-8],[185,570]),
  (scl [-112,-67,-142,-34,-13,-8],[185,184,571]),
  (scl [-67,-109,-13],[184,572]),
  (scl [-67,-117,-142,-34,-8],[185,184,573]),
  (scl [-67,-118,-142,-34,-8],[185,184,574]),
  (scl [-70,-142,-34,-8,141],[184,575]),
  (scl [-113,108],[185,581]),
  (scl [-142,-2,144],[186,583])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-142,-41,-2,-37,156],[186,584]),
  (scl [-142,-2,-37,143],[186,585]),
  (scl [-4,-40],[184,586]),
  (scl [-47,-14],[185,587]),
  (scl [-32,-10],[184,597]),
  (scl [-126,-40],[185,599]),
  (scl [-127],[185,183,600]),
  (scl [-69,-141,-144,-142,-123],[185,607]),
  (scl [-69,-122,-141,-144,-142],[185,608]),
  (scl [-124,-69,-141,-144],[185,609]),
  (scl [-121,-69,-141,-144,-142],[185,610]),
  (scl [-125,-69,-141,-144,-143,-142],[185,611]),
  (scl [-126,-69,-141,-142],[185,612]),
  (scl [-141,-123,-177],[185,613]),
  (scl [-125,-141,-143,-177],[185,614]),
  (scl [-78,-81,-45],[185,615]),
  (scl [-44,-8,13],[184,618]),
  (scl [-2,-9],[186,621]),
  (scl [-75,-4,-59,-49,-37,190],[185,628]),
  (scl [-75,-4,-59,-49,-15,189],[185,629]),
  (scl [-4,-59,-15,-10,192],[185,630]),
  (scl [-4,-59,-49,-15,-10,193],[185,631]),
  (scl [-4,-59,-49,-15,-10,191],[185,632]),
  (scl [-4,75,-10],[185,633]),
  (scl [-4,-59,-15,-10,188],[185,634]),
  (scl [-4,-59,-49,-15,-10,187],[185,635]),
  (scl [-4,59,-49,-15,-10,-191],[185,636]),
  (scl [-4,-126,59,-49,-37,-10],[185,637])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-4,-122],[185,638]),
  (scl [-4,-121],[185,639]),
  (scl [-4,-49,-37,-15,-123],[185,640]),
  (scl [-71,-4,-124,-37,-15,-10],[185,641]),
  (scl [-4,-64,-49,-37,-15,-10],[185,642]),
  (scl [-4,-124,-69,-49,-37,-15,-10],[184,643]),
  (scl [-4,-65,-49,-37,-10],[184,644]),
  (scl [-70,-4,-124,-49,-37,-15,-10],[184,646]),
  (scl [-125,-37,-15,-10],[184,648]),
  (scl [-4,-64,-49,-38,-10],[184,649]),
  (scl [-4,-66,-49,-38,-15,-10],[184,650]),
  (scl [-49,-32,-15],[185,652]),
  (scl [75,-3,-44,-25],[185,654]),
  (scl [-75,44,-3,-25],[185,655]),
  (scl [-74,-14],[185,656]),
  (scl [-75,44,-49,-3,-9],[185,658]),
  (scl [-49,-9,14],[184,659]),
  (scl [-18,-10],[185,184,660]),
  (scl [44,-163,-9],[186,662]),
  (scl [-126,-37,-18,-14,-9,163],[186,663]),
  (scl [-122,-18,-14,-9],[186,664]),
  (scl [-121,-18,-14,-9],[186,666]),
  (scl [-125,-69,-18,-14,-9],[186,184,667]),
  (scl [-70,-125,-37,-18,-14,-9],[186,184,668]),
  (scl [-166,-3,-25,-18,-14,167],[186,669]),
  (scl [-36],[185,671]),
  (scl [-75,-4,-18],[184,674]),
  (scl [-4,-49,-37,-10,-190,188],[184,676])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-4,-120,-49,-15,-10,-190,192],[184,679]),
  (scl [-4,-117,-49,-15,-10,-190],[184,680]),
  (scl [-4,-118,-49,-15,-190],[186,184,682]),
  (scl [-4,-49,-187,193],[185,684]),
  (scl [-81,-142,-49,-44,-37,-10],[185,184,685]),
  (scl [-10,26],[185,686]),
  (scl [-163,-10,211],[185,184,687]),
  (scl [-49,-44,-37,-10,187],[184,689]),
  (scl [-37,-10,-187,192],[186,691]),
  (scl [-37,-15,-187,193],[186,184,692]),
  (scl [-37,-187,189],[186,184,693]),
  (scl [-37,-187,190],[186,184,694]),
  (scl [-44,-37,-187,191],[186,184,695]),
  (scl [4,-44,-37,-187],[186,184,696]),
  (scl [-75,-144,-142,-42,-33],[184,697]),
  (scl [-75,-162,-161,-9,35],[184,702]),
  (scl [-75,-3,-42,-38],[184,703]),
  (scl [-120,-49,-42,-33,-17,-8],[184,706]),
  (scl [-64,-141,-142,-49,-42],[185,709]),
  (scl [-77,-163,-47],[185,184,711]),
  (scl [-73,-47],[185,712]),
  (scl [-78,-163,-47],[185,713]),
  (scl [-95,-163,-161,-46],[185,715]),
  (scl [-96,-163,-161,-46],[185,719]),
  (scl [-5,-49,-44,-37,-11,222],[185,184,722]),
  (scl [-5,-49,-44,-37,-11,221],[185,184,723]),
  (scl [-5,-49,-44,-37,-11,218],[185,184,725]),
  (scl [-5,-49,-44,-37,-11,217],[185,184,726])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-5,-49,-44,-37,-11,219],[185,184,727]),
  (scl [-49,-44,-37,-11,216],[185,184,728]),
  (scl [-49,-44,-37,-11,-190],[186,185,184,729]),
  (scl [-76,-142,-14,-9,161],[185,184,730]),
  (scl [-42,-14],[185,732]),
  (scl [-70,-109,-163,-44,-35,-14,-9],[184,734]),
  (scl [-70,-111,-163,-44,-35,-14,-9],[184,735]),
  (scl [-112,-163,-44,-14,-9],[184,736]),
  (scl [-68,-78,-166,-163,-44,-35,-9],[184,737]),
  (scl [-71,-163,-44,-9,165],[184,738]),
  (scl [-70,-108,-166,-163,-44,-35,-9],[184,741]),
  (scl [-40,-37,-11],[185,184,743]),
  (scl [-32,-11],[185,184,744]),
  (scl [-70,-49,-3,-33,-17],[186,184,745]),
  (scl [-72,-49,-3,-33,-17],[186,184,746]),
  (scl [-69,-49,-3,-33,-17],[186,184,747]),
  (scl [-4,-49,-17],[184,748]),
  (scl [-49,-18,-220],[185,184,749]),
  (scl [-163,-3,-18,25],[185,184,750]),
  (scl [-49,-44,-34,-18,-190],[185,184,751]),
  (scl [-49,-44,-35,-190],[185,184,752]),
  (scl [-49,-3,-44,-34],[184,753]),
  (scl [71,-49,-3,-35],[185,184,754]),
  (scl [-3,-18,166],[185,755]),
  (scl [-166,-3,18],[185,756]),
  (scl [-5,-15],[185,184,757]),
  (scl [-15,26],[184,758]),
  (scl [-15,10],[185,184,759])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-97,-2,-38,-17],[185,768]),
  (scl [-46,-37,-11],[185,771]),
  (scl [-40,-15],[185,772]),
  (scl [-161,-49,-44,18],[185,773]),
  (scl [-78,-44,-37,-14,-190],[186,184,776]),
  (scl [-73,-164,-162,-161,-211],[185,778]),
  (scl [-73,-3,-45,-38,-15,-10],[185,779]),
  (scl [-4,49,-37,-10],[186,780]),
  (scl [-75,-114,-141,-143,-37],[185,184,781]),
  (scl [-75,-112,-141,-37],[185,184,782]),
  (scl [-81,-3,-38,-9],[186,185,184,784]),
  (scl [-17,-142,-49,-20],[494,898,910,327,513,911,906,795,796,970,617,899,553,1]),
  (scl [-10,-226,41,45,14,-20,-243],[180,786,882,316,225,596,1015,15,464,467,122,20]),
  (scl [-20,232,-81,-242,-243],[788,182,179,180,786,882,195,314,316,332,837,897,21,312,921,512,998,1077,16,94,1078,14,795,796,872,922,899,15,519,871,122,513,20,508,510,509,5]),
  (scl [-40,225],[180,191,286,1068,15]),
  (scl [44,-49,231,225,224],[882,180,179,921,312,1080,20,464,547,683,1042,1015,15,998,14,866,797]),
  (scl [-42,-44,-49,225,224,20],[180,179,464,547,683,1042,1015,15,998,14,848,850,358,434,355,799,217,798]),
  (scl [-13,-44,-49,223,20,-81],[178,848,850,358,359,360,407,849,589,799,13,795,351,922]),
  (scl [-34,13,225],[180,243,705,15]),
  (scl [-14,4,-142,-49,223],[178,901,302,761,813,13,953]),
  (scl [-142,13,-44,-49,230,225,223,-81],[180,1007,1084,244,476,532,308,1085,15,677,1065,762,993,19,1014]),
  (scl [-15,2,34,67,-44,-49,230,223],[1007,178,244,476,623,677,1063,1064,1065,762,993,19,764,1017,13,1020,1021,1022,1018,1019,8,1009]),
  (scl [-49,231,230,225,224,223,20,-81],[180,179,178,1081,254,1083,970,1084,1086,820,1087,15,234,246,302,926,761,920,840,842,14,13,277,994,1062,817,861,862,844,765,3]),
  (scl [-14,49,232],[788,348,957,21]),
  (scl [-15,49,232],[788,625,626,21]),
  (scl [-46,-141,-37,-8,-142,-13],[796,955,795,801,403,875,4]),
  (scl [-44,-13,49,230,232],[1007,788,218,365,793,190,244,287,850,849,19,795,796,801,351,955,1091,21,400,873,2]),
  (scl [-226,232,-81,-242,-243],[181,786,180,179,1079,17,51,85,116,146,151,1088,1089,1090,15,189,225,848,549,1092,463,14])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-37,34,35,226],[182,330,675,16]),
  (scl [230,37,49,-13,-227,232,-243],[960,1007,179,178,786,218,549,407,365,363,360,359,848,225,793,190,189,1092,19,463,854,592,14,13,39]),
  (scl [49,-13,232,-81,-242,-243],[181,786,179,549,225,793,189,1093,1079,17,218,1094,1095,107,14,795,796,797,922]),
  (scl [-8,141,-81],[795,796,797,871,922]),
  (scl [-13,232,-81,-242,-243],[181,179,786,882,178,182,1093,1079,17,189,191,225,359,360,407,549,1096,312,921,358,799,1097,849,14,866,39,108,820,20,13,202,16,326,859,860,861,382,383,862,863,7]),
  (scl [-18,49,232],[788,311,422,21]),
  (scl [49,226,232],[182,788,1099,16,196,852,21]),
  (scl [-17,8,-49,13,-227,-242],[180,179,786,192,193,194,835,416,15,14,71]),
  (scl [-224,2,-18,-49,13,-227,-242,-243],[786,882,180,178,1055,724,313,266,235,202,921,312,39,108,71,20,15,920,840,842,823,13,860,861,862,844,845,3]),
  (scl [-44,-9,-18,-49],[998,823,926,808,840,807,810,843,844,845,3]),
  (scl [2,-18,8,-49,13,-227,-242,-243],[179,178,882,786,1055,724,999,313,298,266,202,921,312,1102,14,265,998,926,809,1103,995,13,20,57]),
  (scl [8,232,-81,-242,-243],[181,182,1093,1100,1098,1079,17,1101,16,1104,820,953,922,826]),
  (scl [232,-81,-243,-242],[182,1093,1098,1100,1105,795,796,797,922,331,826,16]),
  (scl [-8,-17,-49,-81],[795,796,797,922,1077,331,420]),
  (scl [-17,-49,-232,-81,-242],[179,786,180,181,192,193,194,835,416,898,1107,14,77,103,15,17,896]),
  (scl [8,224,-18,-49,-242,-243],[181,179,314,17,999,298,14,189,971,1104]),
  (scl [-18,-49,-81,-242,-243],[181,786,1106,314,17,103,1109,795,796,797,922,826]),
  (scl [-49,-81,-242,-243],[182,786,181,180,179,1106,312,921,1108,1110,16,90,125,155,17,195,316,897,1078,998,15,14,872]),
  (scl [-226,-81,-242,-243],[786,181,180,179,1111,1106,90,125,155,17,195,316,897,15,189,225,218,14,795,796,797,872,922,330]),
  (scl [-8,-17,49,-232,-81,-242],[181,180,786,898,194,192,795,796,797,1097,922,471,420,17,15,135]),
  (scl [-227,8,11,15,10,14,-232,-242],[786,179,180,103,135,14,15,189]),
  (scl [-17,49,-232,-81,-242],[181,180,786,179,192,193,194,416,898,1113,1114,17,444,513,896,15,77,14,903,767,1047,277,860,861,862,859,904,6]),
  (scl [8,-227,10,11,15,49,-232,-242],[786,179,103,1114,14,926,238]),
  (scl [-81,-242,-243],[182,181,786,180,207,1106,1111,1112,1115,16,206,235,298,314,999,763,17,135,173,1116,795,796,797,922,261,290,256,552,848,23,15,233,926]),
  (scl [-232,-8,49,-242,-243],[789,790,786,181,182,180,1007,827,1064,226,797,796,795,1117,24,141,168,176,177,17,314,442,494,16,1066,192,898,787,900,15,317,1024,577,218,19]),
  (scl [-8,49,-242,-243],[789,790,786,180,1117,24,795,796,827,1064,1118,1089,1100,126,162,15,1092,373]),
  (scl [232,49,-242,-243],[789,790,786,180,179,1119,1117,24,1089,1090,1100,92,126,15,189,225,549,14]),
  (scl [49,-242,-243],[789,790,181,182,180,1117,24,1119,1120,141,168,176,17,314,316,16,192,898,15,896])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-225,9,8,-242,-243],[789,790,786,181,182,179,1121,1117,24,79,126,138,1109,17,16,195,193,14]),
  (scl [-13,9,8,-242,-243],[789,790,179,786,882,181,1122,1080,1121,921,312,1117,24,225,549,849,14,108,105,20,17,513]),
  (scl [-15,-237,-242],[182,181,786,194,235,316,16,17,161]),
  (scl [14,8,-242,-243],[789,790,180,1117,24,1124,1121,998,1122,1123,15]),
  (scl [-224,17,-242,-243],[789,790,786,182,181,1117,24,94,105,16,17,314]),
  (scl [8,-242,-243],[789,790,179,182,178,181,786,1121,1117,24,1125,192,234,246,302,926,761,920,1126,1109,14,16,971,54,161,165,13,17,914,994,126,1081]),
  (scl [-20,-242,-243],[789,790,182,786,180,1121,1127,919,797,1117,24,1124,314,1077,16,872,126,15]),
  (scl [-242,-243],[182,180,786,181,789,790,1117,24,1121,1124,1127,795,796,797,919,1128,17,105,138,161,170,15,1081,358,1082,898,16,699,886,281,579,580,10]),
  (scl [226,20,-13,232,225,224,-8,242],[182,889,795,796,373,848,846,1100,358,1082,898,16,805,578,880,28]),
  (scl [-117,66,68,71,70,65,-34,235,-13,-8],[806,362,797,942,949,22]),
  (scl [-118,66,68,71,70,65,-34,235,-13,-8],[806,362,797,941,950,22]),
  (scl [-72,111,115,110,-34,241,-13,-8],[797,946,952,795,555,945,891,943,944,27]),
  (scl [20,-13,-227,-237,-8,-243],[786,889,795,796,373,848,846,797,355,806,362,175,139,106,1129,1130,160,163,159,157,1092,322,324,358,1082,518,891,887,945,946,555,799,798,898,952,351,951,888,459,707,544,264,554,23,895,940,1131,1132,28,892,1133,22,947,948,27]),
  (scl [-227,-237,-8,14,-243],[786,180,788,827,1064,797,139,175,15,1134,332,837,872,21,1077]),
  (scl [-13,-20,-8,242],[889,795,797,372,796,848,373,872,894,846,1077,370,366,28,368]),
  (scl [-237,-8,14,-243],[181,180,786,182,827,1064,1129,1135,17,314,1136,15,970,126,513,16,898]),
  (scl [-20,71,44,-225,-143,-141,-81,-142,-144,-243],[182,786,788,882,314,332,837,494,513,444,259,16,122,125,21,921,20,508,510,509,5]),
  (scl [-227,-225,-81,-8,-243],[786,182,795,796,797,922,116,136,1100,1107,826,16]),
  (scl [-225,-81,-8,-243],[181,797,796,795,922,955,1097,1129,1139,17,1136,970,620,1138]),
  (scl [-8,14,-243],[790,789,180,181,786,788,1129,795,796,797,827,1064,1137,24,1097,922,955,1140,15,793,1136,1091,367,17,799,358,1094,156,21,400,873,2]),
  (scl [-2,-144,225,8,14],[180,820,520,1065,15,849,373]),
  (scl [34,39,226,230,32,38,35,33],[1007,1094,19]),
  (scl [-13,2,-227,40,8,-243],[960,179,786,178,882,182,189,190,793,225,359,360,363,365,407,549,849,14,96,100,39,86,13,854,935,1143,320,20,202,16,326,859,383,863,382,860,861,862,7]),
  (scl [-37,-44,-49,-15],[1065,1017,1020,1021,1022,1023,1018,1019,8,1009]),
  (scl [2,-81,-227,225,14,-243],[180,182,1007,786,178,889,1080,1141,1129,1144,15,1084,194,235,623,677,1063,1064,1065,762,16,958,681,156,86,152,1090,476,1081,244,254,764,1145,19,44,13,308,977,1011,1012,28,1010,678,980,975,978,979,973,8]),
  (scl [-2,225,8,14],[820,953,1142]),
  (scl [-227,225,14,-243],[180,790,789,182,786,1007,1141,1147,1080,1144,1146,15,1084,24,194,235,677,1065,762,106,171,175,16,958,1090,163,476,1081,244,1145,19]),
  (scl [225,14,-243],[181,180,179,182,786,790,789,788,1141,1148,17,195,314,316,332,837,15,189,225,849,896,14,866,898,16,93,91,24,21,512])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-224,-81,-20,-225,-243],[786,182,314,64,78,16,1100,1077,512]),
  (scl [-17,224,-81,-20,8],[179,195,193,898,444,14,513,767,903,1047,277,818,819,859,902,904,6]),
  (scl [-81,-20,14,-243],[182,786,788,179,837,332,314,195,1149,1141,1150,1151,16,125,21,312,921,998,1078,14]),
  (scl [-20,14,-243],[790,789,786,182,179,1149,1141,195,314,1152,24,80,126,140,16,1100,193,998,14]),
  (scl [-17,9,224,8],[179,193,416,14]),
  (scl [14,-243],[179,182,786,181,1141,1149,1153,17,72,116,136,1100,998,1154,16,298,999,14]),
  (scl [-227,-225,-243],[786,790,789,182,179,882,1155,1042,347,286,246,234,192,139,72,116,131,136,24,16,1089,1140,312,14,20,1103]),
  (scl [-225,-243],[181,182,790,789,786,1155,192,1156,17,314,897,16,24,126]),
  (scl [-20,-243],[182,790,789,882,788,786,179,178,889,1157,1155,774,761,1042,957,926,916,348,347,302,286,246,234,192,1129,314,897,917,925,16,24,93,165,1081,20,21,238,257,258,387,525,53,166,14,13,795,797,251,821,443,372,478,22,523,923,924,28]),
  (scl [-142,67,76,-35,235,71,-163,-166,-9,-44,77,73,236,-14],[237,210,774,996,916,479,777,23,248,1046,22]),
  (scl [-68,76,-35,-163,-166,-9,-44,77,73,236,74],[653,1046,23]),
  (scl [111,108,241,115,107,106,110,112,109,114],[27,952]),
  (scl [-70,110,-35,115,241,-163,-166,-9,-44,-14],[740,1045,731,733,1043,1044,1048,1161]),
  (scl [-226,-243],[181,179,178,786,790,789,1007,1158,17,1157,1155,774,761,996,926,916,346,302,253,246,243,234,156,86,159,152,1089,322,324,476,247,1081,920,14,210,237,244,840,842,971,1103,1062,13,1069,767,44,47,49,50,817,24,822,19,207,254,739,1160,1162,22,248,742,23]),
  (scl [-9,-243],[181,182,882,178,786,1155,192,1163,16,1158,17,761,1042,926,347,302,286,265,971,238,1103,809,811,995,20,13,58]),
  (scl [-45,-232,-243],[182,786,181,789,790,1158,17,175,24,207,174,1155,192,1163,16,763,996,603,259,969,23]),
  (scl [-232,44,-243],[181,182,790,789,882,786,179,1164,1155,192,1163,16,823,763,1158,17,1042,996,926,347,286,246,234,175,174,24,207,1165,20,97,14,796,233,812,250,23]),
  (scl [44,-243],[181,882,179,786,1164,1158,17,1155,1042,926,347,286,246,234,1166,1089,312,247,20,14,100]),
  (scl [-4,-243],[182,179,786,181,789,790,1158,17,1155,246,234,1164,926,1167,252,14,106,24,207,104,192,1163,16,823,763,996,308,305,1008,1070,23,830,831,832,833,834,11]),
  (scl [-161,-163,-243],[178,179,181,786,182,1155,192,1163,16,823,1158,17,246,234,1164,926,1167,252,14,39,272,761,302,1168,13,861,276,1006,526,3,775]),
  (scl [-163,-243],[182,179,181,786,178,1168,1158,17,1155,246,234,1164,926,1167,252,14,39,192,1163,16,823,761,302,272,13,1169,860]),
  (scl [-243],[181,182,179,786,178,1155,188,192,234,246,302,926,761,1158,17,1163,16,823,1164,1167,252,14,39,1168,1170,383,13,820,953,519]),
  (scl [-147,-44,-2,-37],[820,955,472,953,519,367,849,870,1,794]),
  (scl [-73,-13,-143,-2],[472,367,820,953,936,560,9]),
  (scl [-77,-13,-2,-37],[820,955,472,367,953,558,937,954,2]),
  (scl [-236,49,-227,-226,-13,-44],[786,144,153,1092]),
  (scl [-44,-2,-37],[182,181,790,789,786,788,820,955,472,953,519,793,848,849,355,675,1091,938,551,1172,553,847,494,544,16,17,799,358,1173,1174,1175,23,207,940,24,604,154,21]),
  (scl [-226,-237,-227,13,44,15],[786,180,114,154,84,150,15,1089,1081])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-18,-76,-227,-2,-37],[789,790,788,786,179,180,207,24,820,1176,866,953,520,1065,971,298,311,422,826,21,102,133,14,15,288]),
  (scl [-76,-227,-2,-37],[790,789,182,180,788,786,820,1176,866,953,520,1065,207,24,1177,1178,16,192,196,852,331,15,21,133]),
  (scl [-17,75,-2,-37],[181,180,788,786,820,494,17,1179,1176,866,953,520,1065,192,196,791,852,898,331,783,785,15,21,473,23,132]),
  (scl [-225,-232,17,76,75,44,-142],[181,786,182,882,494,17,111,129,132,16,202,206,228,313,763,828,20,23,603]),
  (scl [-77,42,-25,41,11,40,-232,-227,44,10,9],[179,882,786,233,603,14,20,97]),
  (scl [-232,75,-2,-37],[181,180,786,179,182,814,1180,820,494,17,1179,1176,866,953,520,1065,971,1181,1080,15,246,347,926,996,1042,278,250,1182,23,172,101,153,14,16,289,291,292,290,545,815,816,25]),
  (scl [-73,49,232],[788,336,1030,21]),
  (scl [-74,231,224,49,232,-2,-37],[788,882,179,1171,1176,820,955,472,953,520,971,321,601,21,411,412,1067,20,14,959,930,929,931,510,967,968,29]),
  (scl [-46,-77,224,-2,-37],[179,820,953,520,971,1067,874,14]),
  (scl [-77,-81,231,224,49,232,-2,-37],[788,179,882,1171,820,1176,866,955,472,953,520,971,603,1186,21,318,606,619,14,604,605,20,959,930,929,931,510,967,968,29]),
  (scl [49,75,-2,-37],[181,180,786,790,789,179,788,1183,820,494,17,1179,1176,866,953,520,1065,971,1089,1100,15,114,60,113,110,24,1184,1185,1187,23,261,838,14,21,606]),
  (scl [-40,-8,-141,-143,-144,-142],[1171,959,930,929,931,510,967,968,29]),
  (scl [-69,-141,-143,-144,-142],[1171,961,962,963,964,965,966,29]),
  (scl [-64,231,-49,44,-141,-142],[882,921,312,323,1028,20]),
  (scl [-42,72,64,235,224,17,69,71,-141,-2],[179,820,953,520,971,547,708,710,14,707,576,582,22,199]),
  (scl [-40,224,-2,-37],[179,820,955,472,953,520,971,1049,1189,14]),
  (scl [75,4,223,-2,-37],[181,180,182,786,882,820,953,955,472,1190,1176,866,620,520,1065,494,17,1180,1188,312,921,1085,826,15,16,60,112,110,1191,1193,20,939,1192]),
  (scl [-226,-42,231,-75,-2,-37],[180,181,786,788,1176,513,17,939,546,820,953,520,1065,866,865,522,926,15,405,955,472,1190,620,111,60,112,21,331,1191,1192]),
  (scl [-42,231,-75,-2,-37],[180,181,182,788,786,179,820,953,520,1065,1176,866,865,522,926,15,552,290,955,472,1074,1075,405,620,971,317,546,547,513,17,1195,16,1094,331,445,328,556,557,21,67,134,14,800,262,263,890,429,893,1161]),
  (scl [-227,231,-75,-2,-37],[180,182,786,790,789,788,882,820,552,290,1196,898,16,953,520,1065,1176,866,865,522,926,15,405,114,111,60,24,1193,334,259,21,20,921]),
  (scl [224,-20,42,231,60,-2,-37],[179,882,1171,521,195,1176,820,955,472,953,520,971,1193,14,435,20,514,933,550,538,539,29,934]),
  (scl [231,-75,-2,-37],[180,182,181,786,790,789,788,882,820,953,520,1065,1176,866,865,522,926,15,552,290,405,955,472,1196,898,16,1197,17,837,1198,63,62,24,21,259,921,20,508,510,509,5]),
  (scl [-124,70,-78,-20,235,-75,69,71,-141,-144,-142],[248,653,203,498,502,506,22]),
  (scl [-126,70,-78,-20,235,-75,69,71,-141,-142],[248,653,203,504,495,593,22]),
  (scl [-123,70,-78,-20,235,-75,69,71,-141,-144,-142],[248,653,203,500,496,503,22]),
  (scl [17,-231,-225,-75,71,-143,-2,104],[182,786,181,179,1171,820,552,290,653,203,953,472,1190,520,971,825,824,16,110,61,120,121,17,26,195,521,474,14,248,499,707,576,1200,1201,1202,29,497,501,505,22]),
  (scl [-75,-2,-37],[180,788,181,786,820,955,472,953,1176,866,620,520,1065,851,405,865,522,926,15,1199,1203,196,898,331,513,21,17,129]),
  (scl [-4,224,231,41,45,44,10,9,-142],[882,179,260,533,20,14,547])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-2,-37],[181,182,180,786,820,971,953,520,1065,1176,866,1204,494,1180,1188,17,312,921,826,813,16,15,110,60,1205,40,1194]),
  (scl [-11,-49,44,231,-37],[882,921,312,547,1049,20]),
  (scl [-18,-49,44,231],[882,921,312,202,313,20]),
  (scl [-10,4,223,2,3],[178,491,690,13]),
  (scl [9,224,44,10,-225,-227,231,-37],[179,182,788,786,1206,796,1154,14,298,606,1067,1207,16,21,111]),
  (scl [-9,4,223,2,3],[178,301,700,13]),
  (scl [-11,3,223,-49,-44,-37],[178,1206,721,1040,1039,308,13,1034,1035,1036,1037,1038,724,12]),
  (scl [161,223,-49,-44,224,-37],[179,1206,796,860,817,1212,14,1017,1209,1020,1021,1022,1018,1013,1009,8]),
  (scl [-18,-49,-44,224,8],[179,298,999,1103,14]),
  (scl [-49,-225,-227,-44,224,-37],[182,786,1206,796,849,331,1214,1069,16,1213,40]),
  (scl [-11,232,-37,49],[788,606,1067,21]),
  (scl [-225,-227,-226,9,3,-37,8,49,224],[786,179,1206,40,111,1216,14,1209,1073]),
  (scl [-10,225,-227,-226,3,-37,13,49],[180,786,1206,234,1073,15,1209,1090,46]),
  (scl [-227,-226,9,3,-37,13,8,49,224],[179,180,1217,1218,1065,14,15,246]),
  (scl [-226,9,224,3,-37,13,8,49],[179,181,1219,17,195,477,14,1015]),
  (scl [-20,-44,9,8,224],[179,195,467,14,1015]),
  (scl [-10,-227,-44,-226,37,49],[1007,786,788,287,244,829,489,958,598,624,1015,19,769,143,21]),
  (scl [-44,9,-226,37,8,49,224],[181,179,180,1007,786,244,287,849,1221,17,1222,1065,14,246,543,548,1050,770,15,19,109]),
  (scl [-230,-226,49,10,-227,44],[786,180,179,1065,81,109,143,1089,15,189,848,549,463,14]),
  (scl [-11,35,34,230,-226,37,49,15,-227,44],[180,786,788,882,1007,246,547,549,606,1050,770,15,110,111,21,411,412,657,20,19,271]),
  (scl [-9,35,34,230,-226,37,49,15,-227,44],[790,789,180,786,1007,882,788,189,236,265,469,531,971,238,1177,926,24,15,40,110,111,1211,1076,19,209,227,657,20,21,318]),
  (scl [-8,-226,37,15,-227,44],[790,789,795,796,797,373,922,1177,24]),
  (scl [35,34,-226,37,49,10,-227,44],[179,786,180,960,178,1007,1065,1227,1224,1225,1226,14,60,83,34,1089,15,1147,190,359,360,363,365,407,13,19,854]),
  (scl [-35,8,-226,49,10,-227],[788,786,179,180,1065,793,319,543,720,21,83,111,14,15,238,926]),
  (scl [-226,37,49,10,-227,44],[786,788,179,882,1065,1227,1229,1228,218,320,548,595,673,1084,40,110,111,60,21,14,318,265,971,1211,20,468]),
  (scl [-34,-3,231,37,40,226,44],[182,882,320,326,468,16,20,202]),
  (scl [-42,34,38,-3,230,-9,226],[182,469,236,202,317,16,1143,912]),
  (scl [-45,34,38,-3,230,37,-9],[1007,469,236,209,927,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [49,37,-9,226,15,-227,44],[180,786,790,789,182,882,971,531,265,189,1100,238,926,15,127,42,129,133,1211,24,1076,1231,1232,898,16,1233,228,20]),
  (scl [37,-9,44,226,15,-227],[182,1234,835,998,16,823]),
  (scl [-49,-18,-37,-9,-227,44],[178,786,790,789,1171,300,1000,383,767,301,265,700,971,13,480,998,1208,926,774,809,1002,1003,1001,56,55,665,203,653,249,24,701,29,1004,1005,22]),
  (scl [49,-223,-9,226,-227],[786,180,187,1065,189,1100,238,42,926,15]),
  (scl [-9,226,-227,44],[178,182,187,189,265,301,971,700,1000,1065,1235,383,13,1237,331,1236,16]),
  (scl [-69,-49,-17,-37],[1171,331,884,858,330,898,836,867,868,869,29]),
  (scl [-49,-224,-17,-37,-227,44],[786,178,1171,330,898,877,470,465,388,803,1206,331,1054,836,362,858,884,866,353,802,792,391,393,1239,22,38,13,857,855,856,29]),
  (scl [-17,-37,226,-227,44],[786,180,1206,796,1238,192,194,330,1154,1240,1100,218,67,15]),
  (scl [44,-232,13,-227,10,40,11,6,15,41,42,2,226],[179,786,180,882,178,796,1238,14,37,67,97,15,20,302,926,387,525,13]),
  (scl [-4,76,-14,236,-44,-18,-37],[763,206,308,305,1008,1070,23,830,831,832,833,834,11]),
  (scl [-224,-44,-232,-18,-37],[181,786,180,790,789,178,675,793,314,17,266,235,1206,37,67,101,102,15,24,302,926,207,1243,13,383,860,861,862,1061,775,1006,3]),
  (scl [49,-18,-37,226],[181,179,178,675,793,314,17,999,313,298,266,235,228,202,1206,796,1100,1242,1244,14,265,301,808,238,1237,13,1056]),
  (scl [-3,9,-49,-35],[760,1060]),
  (scl [-44,-49,-18,-37],[181,178,786,180,1055,724,675,793,314,17,266,235,1206,796,1103,1214,1058,308,1246,13,31,15,842,339,840,841,843,844,845,3]),
  (scl [-18,-37,226],[181,179,786,178,180,1206,796,235,266,298,314,999,675,17,793,1245,1055,724,1247,1238,1208,14,1246,36,66,13,15,920]),
  (scl [44,-37,226],[182,181,1248,16,898,1241,513,17]),
  (scl [-4,-20,-232,-225,-17,-37],[179,786,790,789,232,898,416,791,193,1206,796,265,908,303,907,909,14,75,76,23,24,207]),
  (scl [-3,-44,-17,-37],[898,383,860,861,862,859,863,775,6]),
  (scl [-20,3,-232,-225,-17,-37],[178,786,790,789,465,388,1206,796,1250,13,43,32,24,1151]),
  (scl [-37,226],[182,180,181,786,178,179,1206,796,1248,16,192,193,194,388,416,465,1249,849,331,15,1100,1251,1252,17,42,67,13,14,265]),
  (scl [-4,8,-17,226],[179,180,786,181,1007,898,317,1253,326,416,194,193,192,265,359,602,661,1054,14,15,1100,67,73,17,345,329,19]),
  (scl [-20,-3,8,-17,226],[180,179,786,790,789,912,1253,277,466,898,317,326,416,194,193,192,896,329,447,903,15,1143,14,760,74,444,24]),
  (scl [75,76,77,73,236,-17],[898,791,473,23]),
  (scl [-224,-225,-227,-3,-17,226],[786,790,789,912,466,898,317,1253,326,470,803,67,65,70,68,69,1100,24,322,324,835,207,222,760,1256,203,1026,1143,590,1051,1052,1053,22]),
  (scl [-9,-227,163,226],[808,1238]),
  (scl [2,223,-17,226],[178,181,179,180,960,786,898,317,1253,326,465,416,388,194,193,192,796,1254,13,466,277,912,1255,17,1258,14,1257,15,190,363,358,1143,1100,95]),
  (scl [-224,-227,-237,-17,226],[786,180,1253,326,194,192,102,70,1100,15,358]),
  (scl [-13,-227,-2,-17,226],[789,790,179,960,786,416,193,971,820,1253,953,922,24,1260,14,226,462,898,317,326,190,363,358,1143,1100,169])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-227,-2,-17,226],[789,790,179,180,786,889,1007,820,1253,953,922,24,898,371,785,783,462,369,370,971,317,326,416,194,193,192,1260,14,226,800,1261,15,138,137,133,128,28,1100,1027,591,19,1256,698]),
  (scl [-2,-17,226],[790,789,181,1007,786,898,317,1253,326,820,953,462,922,24,1262,17,1077,513,329,494,911,1100,519,1024,906,365,1136,19,177]),
  (scl [-232,-20,-223,8,-17],[180,786,790,789,194,192,898,896,15,43,32,24,1151]),
  (scl [-20,-17,226],[180,179,790,789,786,1263,1259,796,898,416,194,193,192,896,906,15,911,1264,1100,835,512,14,24,33]),
  (scl [-49,-227,-223,8,34,-17],[180,179,786,416,194,193,192,358,835,15,14,31]),
  (scl [-17,226],[181,786,179,1253,193,416,326,1263,796,1259,1265,17,1266,1100,1237,37,14]),
  (scl [-223,49,226],[182,181,786,180,179,790,789,1100,1267,16,314,17,1253,823,999,298,235,1237,42,37,59,15,14,24,848,797,256]),
  (scl [-8,49,226],[182,181,790,789,786,180,960,1007,1100,1267,16,314,17,1253,823,235,795,796,797,226,922,24,133,169,15,190,793,363,218,804,19]),
  (scl [225,49,226],[182,181,180,960,179,178,786,1007,1269,1268,1100,1267,16,314,17,1253,823,999,298,266,235,15,1147,189,190,793,359,360,363,365,218,14,13,95,854,19]),
  (scl [49,226],[182,181,786,179,1267,16,314,17,999,298,1253,1100,1268,1269,1270,67,14,265,971,1211,1258,277]),
  (scl [225,8,226],[181,179,182,180,786,178,790,789,1267,16,298,999,1253,823,1271,998,14,1055,724,324,314,17,763,266,235,206,15,1147,359,849,885,1208,36,98,99,13,24,881,207,23]),
  (scl [-3,8,226],[181,786,179,182,1007,1267,16,1271,298,999,1253,823,998,14,314,17,1272,66,1208,244,65,476,466,1246,448,1059,19]),
  (scl [-4,8,226],[181,786,179,182,1007,1267,16,1271,298,999,1253,823,998,14,314,17,1272,66,1208,244,65,476,602,661,308,1058,1057,19]),
  (scl [8,226],[181,182,179,786,178,1271,1267,16,1055,724,1253,823,998,314,17,999,298,266,14,1272,31,66,1208,849,1273,1274,13,820,953,519]),
  (scl [-44,226],[182,1267,16,1275,797,699,796,795,1271,970,460,886,281,579,580,10]),
  (scl [226],[182,181,790,789,786,180,1253,1267,16,235,314,823,17,1271,1275,795,796,797,922,24,1276,1208,373,130,15]),
  (scl [-8,-49],[790,789,181,1277,786,889,324,322,795,796,797,827,1206,922,1064,905,24,472,899,17,1227,158,160,157,161,210,237,970,616,460,518,355,846,264,887,326,945,946,951,888,891,555,798,707,544,23,459,554,895,940,1131,1132,28,892,1133,22,948,947,1161]),
  (scl [-2,13,-44],[820,953,519]),
  (scl [-225,9,-227,-142,-44,-49],[786,1277,179,1007,532,308,901,1278,849,1279,244,476,40,109,60,1209,14,1215,543,548,1050,770,19]),
  (scl [10,224,225,9,13,8],[179,180,1065,14,15,246]),
  (scl [-10,225,-227,-142,-44,-49],[180,1277,786,1007,1278,849,1084,532,308,901,1279,244,476,234,829,958,598,1209,15,44,1145,19]),
  (scl [9,-227,-142,-44,-49],[180,786,1277,532,308,1278,849,1280,1282,1065,1281,15,34,1085]),
  (scl [-227,-142,-44,-49],[1277,786,790,789,1007,532,308,901,1278,849,1279,244,476,324,322,1283,236,469,998,485,1211,767,1103,808,840,44,47,48,49,1069,24,817,1041,254,19,1159]),
  (scl [-142,-44,-49],[181,180,178,786,1277,1278,849,1279,901,532,308,1284,17,316,475,925,932,998,15,13,1221,30]),
  (scl [-20,-44,-49],[180,790,789,1277,786,1285,1278,849,316,925,512,998,15,24,1221,63]),
  (scl [-11,37,230,38,39],[1007,543,548,1050,770,19]),
  (scl [-225,9,-44,-49],[181,786,1277,179,1007,1286,17,244,1278,476,109,60,1215,1287,14,829,489,958,598,19]),
  (scl [-15,34,-44,-49],[181,1007,1277,786,790,789,889,1286,17,1278,849,1279,244,476,677,1064,1065,762,993,1145,681,19,44,145,146,24,254,764,1209,977,308,1011,1012,28,1010,678,980,975,978,979,973,8])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [9,-44,-49],[181,180,786,1277,178,1286,17,1278,849,1279,1288,1084,1289,15,234,302,761,920,840,1281,34,13,670,1062,1247]),
  (scl [-44,-49],[181,178,1277,786,1007,790,789,1278,476,324,322,210,237,244,849,1279,1286,17,1290,236,265,301,469,700,998,485,1103,808,916,996,774,840,1069,1062,817,13,767,822,44,47,48,49,50,19,24,739,207,254,1162,1160,22,248,742,23]),
  (scl [-14,13,-227,-49],[882,1277,786,790,789,1291,1278,921,324,322,312,234,286,926,996,1042,920,1065,20,1177,45,110,149,82,24,1085,1281,207,820,1211,486,995,23]),
  (scl [-74,-3,37,13,-227,-49],[180,786,1277,882,179,1292,998,1291,1278,921,476,312,204,601,764,1015,1064,15,110,109,60,20,14,271,1287]),
  (scl [10,37,13,-227,-49],[180,786,1277,179,882,1292,998,1291,1278,921,476,312,1065,15,110,109,60,14,547,1287,20,271]),
  (scl [-3,37,13,-227,-49],[882,786,1277,789,790,1294,596,1291,921,312,1015,464,20,150,24,207,149,324,322,627,622,23,1293]),
  (scl [-4,-38,-15,235,-10,-49],[488,991,651,977,647,992,766,203,653,688,389,418,22]),
  (scl [37,34,-227,-49],[882,180,1007,1277,786,178,358,1292,1291,1278,921,476,312,1294,491,596,598,1015,690,464,20,110,148,142,15,829,958,19,1295,1147,1296,45,13]),
  (scl [-69,-15,-4,-10,-37,-49],[1171,990,984,983,982,588,987,981,29]),
  (scl [-59,-15,-4,-10,-37,-49],[977,974,975,976,978,979,972,973,8]),
  (scl [-10,3,34,-227,-49],[882,1277,786,180,1171,1297,1206,358,1292,1291,921,312,596,1015,464,20,45,110,148,1209,15,977,982,983,647,984,986,988,645,990,203,653,1298,1299,981,29,985,989,22]),
  (scl [10,-37,9,14,13,-227,44],[180,786,1277,1065,15,110,60,1210]),
  (scl [34,-227,-49],[882,1277,786,790,789,1291,921,324,322,312,358,1292,998,1297,1301,596,1015,1300,464,764,622,627,20,204,149,150,23,24,207]),
  (scl [-227,-49],[179,786,1277,882,178,1171,1291,1278,921,312,1302,243,876,489,548,673,485,14,60,82,34,1147,1084,20,359,360,858,864,884,13,857,878,879,29]),
  (scl [-34,-49],[181,179,882,1277,786,790,789,1291,1303,17,513,195,1278,921,312,489,673,485,14,20,61,88,1084,24,866,512]),
  (scl [-224,-231,-49],[181,1277,786,180,790,789,1304,358,1303,17,316,61,88,15,24,897]),
  (scl [-231,10,-49],[181,179,790,789,1277,786,1303,17,437,195,1291,1278,324,322,1305,14,265,971,998,897,24,52,164,1211,915,997,913,23]),
  (scl [10,-49],[181,882,179,786,1277,790,789,178,1291,1303,17,513,475,195,1278,921,312,1306,20,531,956,594,1080,14,63,30,24,512,901,13,953,1206,922]),
  (scl [-49],[181,180,882,1277,786,1007,312,476,921,1291,1303,17,316,513,1304,358,1307,234,829,596,958,598,1015,918,15,20,477,117,19]),
  (scl [-20,-231,-10],[180,788,1308,1277,786,624,234,225,316,332,15,21,119]),
  (scl [-231,-10],[181,1277,786,180,1308,234,225,1309,17,110,147,15,1090]),
  (scl [-45,-81,230,236,223,2,-15,-10],[1007,207,1015,598,958,489,829,209,603,259,969,977,1209,764,204,23,1072,19,383,860,861,862,1016,1071]),
  (scl [225,-227,-10],[180,786,790,789,882,1308,1277,1310,1015,464,827,672,596,234,225,187,15,1147,1090,46,154,153,83,143,24,1311,20,1223,254,1220,764]),
  (scl [-227,-10],[1277,786,790,789,788,1308,882,1310,1015,464,672,624,596,1312,114,111,113,24,1184,21,207,321,769,20,603,259,969,23]),
  (scl [-10],[181,180,788,1308,882,1277,786,1007,225,234,829,489,596,958,598,624,672,1015,464,1310,1313,17,316,332,511,918,477,15,21,20,118,209,19]),
  (scl [-15],[1314,1065]),
  (scl [-45,-20,-81,236,223,224],[1314,179,437,195,207,603,259,969,494,23,797,820,14,265,1211,704]),
  (scl [-8,-81],[795,796,797,1206,922])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [44,38,-3,-9,45,-20,230,231],[882,1007,531,469,236,513,1000,20,383,227,320,529,19]),
  (scl [-232,-225,231],[1277,786,790,789,181,1314,179,124,111,62,118,41,123,24,17,195,1316,1317,14,265,971,1211,1076,1318,1151,808,928,277,817]),
  (scl [-20,232],[788,1308,332,837,21]),
  (scl [-46,75,-162,-161,-163,-81,236,239,73],[814,207,839,838,1032,716,717,718,1033,714,25,23,883]),
  (scl [-37,-3,-9,-81,236,239,232],[181,1277,1314,788,1308,1317,1320,17,1229,207,1184,383,860,862,1025,1321,21,321,1029,1031,23]),
  (scl [-9,2,-81,223,236,239,232],[181,1314,1308,1277,1320,17,265,1211,1322,1230,277,808]),
  (scl [9,8,224,230,232],[181,1314,179,1315,1308,1277,1320,17,1229,14,548,1216,1225,1223]),
  (scl [-81,224,223,236,230,239,232],[1317,1324,971,1323]),
  (scl [-225,231],[789,790,1277,786,181,1319,1320,17,114,115,109,113,40,60,1325,24]),
  (scl [-237,-13,232],[181,1277,786,1308,1314,179,549,848,189,1320,17,145,84,1092,14,463]),
  (scl [232,225],[1315,180,181,790,789,179,1314,1308,786,1277,178,1171,1089,1320,15,17,189,359,360,858,864,407,884,549,1327,24,1317,1147,849,14,1230,34,13,857,855,856,29]),
  (scl [9,8,225,224],[179,1314,1281,14,549]),
  (scl [-9,225],[1308,1315,180,189,238,15,926]),
  (scl [-8,225],[790,789,1277,786,181,1315,180,889,1328,795,796,797,1317,1206,24,154,166,167,17,1136,372,443,478,15,916,926,774,285,279,821,479,523,22,924,923,28]),
  (scl [225],[1277,786,181,790,789,1315,180,960,1308,178,1007,1171,1328,1330,1331,1329,83,35,87,89,17,24,475,897,15,1147,190,793,359,360,363,365,858,864,884,853,218,13,19,857,855,856,29]),
  (scl [231],[1332,1326]),
  (scl [-227],[1333,1332,786,1277,110]),
  (scl [-232],[1333,786,1332,1277,119]),
  (scl [20],[1334,181,17]),
  ([],[1336,1335,1320])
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL000000111
namespace FLTrial.K9RefinedL000000111
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,4,5,6,7,8,9] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨146,-2⟩,⟨147,-1⟩],
  .ray [0,2,3,4,5,6,7,9,10] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨156,-1⟩,⟨155,-2⟩],
  .ray [0,3,4,5,6,7,8,9,10] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨165,-1⟩,⟨166,-3⟩,⟨167,-1⟩],
  .ray [0,2,3,4,5,6,7,10,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,3,4,5,6,9,10,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,3,4,5,6,7,8,10,11] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨165,-1⟩,⟨182,-1⟩,⟨181,-1⟩],
  .ray [0,3,4,5,6,7,9,10,11] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨181,-1⟩],
  .ray [0,4,5,6,7,8,9,10,11] [⟨187,-1⟩,⟨188,-2⟩,⟨189,-1⟩,⟨190,-4⟩,⟨191,-1⟩,⟨192,-2⟩,⟨193,-1⟩],
  .ray [0,2,3,4,5,6,7,11,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨202,-1⟩,⟨201,-2⟩],
  .ray [0,3,4,6,7,9,10,11,12] [⟨161,-1⟩,⟨142,-3⟩,⟨185,-1⟩,⟨144,-3⟩,⟨208,-1⟩,⟨207,-1⟩,⟨206,-3⟩],
  .ray [0,4,5,6,7,8,9,11,12] [⟨187,-1⟩,⟨188,-2⟩,⟨189,-1⟩,⟨190,-4⟩,⟨191,-1⟩,⟨212,-1⟩,⟨211,-4⟩],
  .ray [0,5,6,7,8,9,10,11,12] [⟨216,-1⟩,⟨217,-1⟩,⟨218,-1⟩,⟨219,-1⟩,⟨220,-5⟩,⟨221,-1⟩,⟨222,-1⟩],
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
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,2,3,5],
  .capacity [0,1,2,4,5],
  .capacity [0,1,2,5,9]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,2,5,14],
  .capacity [0,1,3,4,5],
  .capacity [0,1,3,5,9],
  .capacity [0,1,4,5,8],
  .capacity [0,1,4,5,9],
  .capacity [0,1,4,5,12],
  .capacity [0,1,4,5,20],
  .capacity [0,2,3,4,5],
  .capacity [0,2,3,5,9],
  .capacity [0,2,4,5,9],
  .capacity [0,2,5,9,14],
  .capacity [0,3,4,5,7],
  .capacity [0,3,4,5,8],
  .capacity [0,3,4,5,9],
  .capacity [0,3,4,5,12],
  .capacity [0,3,4,5,13]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,3,4,5,14],
  .capacity [0,3,4,5,18],
  .capacity [0,3,4,5,19],
  .capacity [0,3,5,8,14],
  .capacity [0,3,5,9,14],
  .capacity [0,3,14,19,20],
  .capacity [0,4,5,8,12],
  .capacity [0,4,5,8,14],
  .capacity [0,4,5,8,19],
  .capacity [0,4,5,8,20],
  .capacity [0,4,5,9,14],
  .capacity [1,2,3,4,5],
  .capacity [1,2,3,5,8],
  .capacity [1,2,3,5,9],
  .capacity [1,2,3,5,14],
  .capacity [1,2,3,5,20]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [1,2,4,5,7],
  .capacity [1,2,4,5,8],
  .capacity [1,2,4,5,9],
  .capacity [1,2,4,5,12],
  .capacity [1,2,4,5,13],
  .capacity [1,2,4,5,14],
  .capacity [1,2,4,5,19],
  .capacity [1,2,4,5,20],
  .capacity [1,2,5,7,9],
  .capacity [1,2,5,7,14],
  .capacity [1,2,5,9,13],
  .capacity [1,2,5,9,14],
  .capacity [1,2,5,9,19],
  .capacity [1,2,5,9,20],
  .capacity [1,2,5,14,19],
  .capacity [1,2,5,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [1,3,4,5,7],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,19],
  .capacity [1,3,4,5,20],
  .capacity [1,3,5,7,9],
  .capacity [1,3,5,8,14],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,9,19],
  .capacity [1,3,5,9,20],
  .capacity [1,3,5,14,19],
  .capacity [1,3,5,14,20],
  .capacity [1,3,5,19,20],
  .capacity [1,4,5,7,9],
  .capacity [1,4,5,7,20]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,4,5,8,9],
  .capacity [1,4,5,8,13],
  .capacity [1,4,5,8,14],
  .capacity [1,4,5,8,20],
  .capacity [1,4,5,9,13],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,9,19],
  .capacity [1,4,5,13,20],
  .capacity [1,4,5,14,19],
  .capacity [1,4,5,14,20],
  .capacity [1,5,7,19,20],
  .capacity [1,5,8,19,20],
  .capacity [2,3,4,5,7],
  .capacity [2,3,4,5,8],
  .capacity [2,3,4,5,9],
  .capacity [2,3,4,5,12]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [2,3,4,5,13],
  .capacity [2,3,4,5,14],
  .capacity [2,3,4,5,16],
  .capacity [2,3,4,5,20],
  .capacity [2,3,5,7,8],
  .capacity [2,3,5,7,9],
  .capacity [2,3,5,8,9],
  .capacity [2,3,5,8,12],
  .capacity [2,3,5,8,17],
  .capacity [2,3,5,8,20],
  .capacity [2,3,5,9,13],
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,9,20],
  .capacity [2,3,5,14,20],
  .capacity [2,4,5,7,9],
  .capacity [2,4,5,7,14]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [2,4,5,8,9],
  .capacity [2,4,5,8,14],
  .capacity [2,4,5,8,20],
  .capacity [2,4,5,9,13],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,9,18],
  .capacity [2,4,5,9,19],
  .capacity [2,4,5,9,20],
  .capacity [2,4,5,13,14],
  .capacity [2,4,5,14,19],
  .capacity [2,4,5,14,20],
  .capacity [2,5,9,14,20],
  .capacity [2,9,14,19,20],
  .capacity [3,4,5,7,8],
  .capacity [3,4,5,7,9],
  .capacity [3,4,5,7,13]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,7,19],
  .capacity [3,4,5,8,9],
  .capacity [3,4,5,8,12],
  .capacity [3,4,5,8,13],
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,19],
  .capacity [3,4,5,8,20],
  .capacity [3,4,5,9,13],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,19],
  .capacity [3,4,5,9,20],
  .capacity [3,4,5,12,14],
  .capacity [3,4,5,13,14],
  .capacity [3,4,5,13,20],
  .capacity [3,4,5,14,18]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [3,4,5,14,19],
  .capacity [3,5,7,14,19],
  .capacity [3,5,7,14,20],
  .capacity [3,5,8,13,14],
  .capacity [3,5,8,14,20],
  .capacity [3,5,9,12,14],
  .capacity [3,5,9,14,19],
  .capacity [3,9,14,19,20],
  .capacity [4,5,7,9,14],
  .capacity [4,5,8,14,19],
  .capacity [4,5,8,14,20],
  .capacity [4,5,9,13,16],
  .capacity [4,5,9,13,19],
  .capacity [4,5,9,13,20],
  .capacity [4,5,9,14,20],
  .capacity [4,9,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [5,7,9,14,19]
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
noncomputable def units : List Lit := scl [-1,-7,-12,-19,-16,-21,28,51,61]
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

end FLTrial.K9RefinedL000000111

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL000000111_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000111_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000111_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000111_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000111_16 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 16 = true ↔ a 1 + a 5 = a 6 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(5,1),(6,-1)] (by decide) ⟨16,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000111_21 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 21 = true ↔ a 1 + a 7 = a 8 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(7,1),(8,-1)] (by decide) ⟨21,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000111_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000111_51 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 51 = true ↔ a 1 + a 8 = a 2 + a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(7,-1),(8,1)] (by decide) ⟨51,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000111_61 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 61 = true ↔ a 2 + a 5 = a 3 + a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000111.rows 222 a h0
    (flagAssign a 9 222) [(2,1),(3,-1),(4,-1),(5,1)] (by decide) ⟨61,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL000000111 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ a 1 + a 4 = a 2 + a 3 ∧ a 1 + a 8 = a 2 + a 7 ∧ a 2 + a 5 = a 3 + a 4)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hb
  apply FLTrial.K9RefinedL000000111.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,false), (19,false), (16,false), (21,false), (28,true), (51,true), (61,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL000000111_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL000000111_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL000000111_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL000000111_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL000000111_16 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c5 ((br_K9RefinedL000000111_21 a h0).1 h))
  · exact (br_K9RefinedL000000111_28 a h0).2 c6
  · exact (br_K9RefinedL000000111_51 a h0).2 c7
  · exact (br_K9RefinedL000000111_61 a h0).2 c8

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1_H3_R1.H2 := FLTrial.Step.S9_K9RefinedL000000111
