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
namespace FLTrial.K9L000001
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
  scl [-141,-142,-143,-144,-145,-146,-155],
  scl [-141,-142,-159,-158,-157,-156,-175],
  scl [-127,-160,-159,-158,-157,-156,-175],
  scl [-141,-142,-143,-144,-145,-176,-201],
  scl [-180,-128,-179,-178,-177,-176,-201],
  scl [-161,-162,-163,-164,-165,-166,-206],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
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
  scl [-223,-224,-225,-226,-227],
  scl [-223,-224,-225,-227,-231],
  scl [-223,-224,-225,-227,-232],
  scl [-223,-224,-225,-227,-233],
  scl [-223,-224,-226,-227,-231],
  scl [-223,-224,-226,-227,-232],
  scl [-223,-224,-226,-227,-233],
  scl [-223,-224,-226,-227,-240],
  scl [-223,-224,-227,-229,-233],
  scl [-223,-224,-227,-230,-232],
  scl [-223,-224,-227,-230,-233],
  scl [-223,-224,-227,-231,-233],
  scl [-223,-224,-227,-232,-233],
  scl [-223,-224,-227,-232,-236]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-224,-227,-232,-237],
  scl [-223,-224,-227,-233,-234],
  scl [-223,-224,-227,-233,-235],
  scl [-223,-224,-227,-233,-236],
  scl [-223,-224,-227,-233,-237],
  scl [-223,-224,-227,-233,-238],
  scl [-223,-224,-227,-233,-239],
  scl [-223,-224,-227,-233,-240],
  scl [-223,-225,-226,-227,-229],
  scl [-223,-225,-226,-227,-230],
  scl [-223,-225,-226,-227,-231],
  scl [-223,-225,-226,-227,-232],
  scl [-223,-225,-226,-227,-233],
  scl [-223,-225,-226,-227,-240],
  scl [-223,-225,-227,-229,-232],
  scl [-223,-225,-227,-230,-232],
  scl [-223,-225,-227,-230,-233],
  scl [-223,-225,-227,-231,-233],
  scl [-223,-225,-227,-232,-233],
  scl [-223,-225,-227,-232,-236]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-225,-227,-232,-237],
  scl [-223,-225,-227,-233,-234],
  scl [-223,-225,-227,-233,-235],
  scl [-223,-225,-227,-233,-236],
  scl [-223,-225,-227,-233,-237],
  scl [-223,-225,-227,-233,-240],
  scl [-223,-226,-227,-229,-231],
  scl [-223,-226,-227,-229,-232],
  scl [-223,-226,-227,-229,-233],
  scl [-223,-226,-227,-230,-231],
  scl [-223,-226,-227,-230,-232],
  scl [-223,-226,-227,-230,-233],
  scl [-223,-226,-227,-231,-232],
  scl [-223,-226,-227,-231,-233],
  scl [-223,-226,-227,-231,-234],
  scl [-223,-226,-227,-231,-235],
  scl [-223,-226,-227,-231,-236],
  scl [-223,-226,-227,-231,-237],
  scl [-223,-226,-227,-232,-233],
  scl [-223,-226,-227,-232,-234]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-226,-227,-232,-235],
  scl [-223,-226,-227,-232,-236],
  scl [-223,-226,-227,-232,-237],
  scl [-223,-226,-227,-233,-234],
  scl [-223,-226,-227,-233,-235],
  scl [-223,-226,-227,-233,-236],
  scl [-223,-226,-227,-233,-237],
  scl [-223,-226,-227,-233,-240],
  scl [-223,-227,-229,-230,-232],
  scl [-223,-227,-229,-231,-233],
  scl [-223,-227,-230,-231,-233],
  scl [-223,-227,-230,-232,-233],
  scl [-223,-227,-230,-232,-237],
  scl [-223,-227,-230,-232,-240],
  scl [-223,-227,-230,-233,-237],
  scl [-223,-227,-231,-232,-233],
  scl [-223,-227,-231,-233,-235],
  scl [-223,-227,-231,-233,-236],
  scl [-223,-227,-231,-233,-237],
  scl [-223,-227,-232,-233,-237]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-227,-232,-234,-236],
  scl [-223,-227,-232,-234,-237],
  scl [-223,-227,-232,-235,-237],
  scl [-223,-227,-232,-236,-237],
  scl [-223,-227,-232,-237,-239],
  scl [-223,-227,-233,-234,-236],
  scl [-223,-227,-233,-234,-237],
  scl [-223,-227,-233,-235,-236],
  scl [-223,-227,-233,-235,-237],
  scl [-223,-227,-233,-235,-240],
  scl [-223,-227,-233,-236,-237],
  scl [-223,-227,-233,-237,-240],
  scl [-224,-225,-226,-227,-229],
  scl [-224,-225,-226,-227,-230],
  scl [-224,-225,-226,-227,-231],
  scl [-224,-225,-226,-227,-232],
  scl [-224,-225,-226,-227,-233],
  scl [-224,-225,-226,-227,-237],
  scl [-224,-225,-226,-227,-240],
  scl [-224,-225,-227,-229,-232]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-225,-227,-229,-233],
  scl [-224,-225,-227,-230,-232],
  scl [-224,-225,-227,-230,-233],
  scl [-224,-225,-227,-231,-232],
  scl [-224,-225,-227,-231,-233],
  scl [-224,-225,-227,-232,-233],
  scl [-224,-225,-227,-232,-237],
  scl [-224,-225,-227,-232,-240],
  scl [-224,-225,-227,-233,-237],
  scl [-224,-225,-227,-233,-242],
  scl [-224,-225,-227,-233,-243],
  scl [-224,-226,-227,-229,-231],
  scl [-224,-226,-227,-229,-232],
  scl [-224,-226,-227,-229,-233],
  scl [-224,-226,-227,-230,-231],
  scl [-224,-226,-227,-230,-232],
  scl [-224,-226,-227,-230,-233],
  scl [-224,-226,-227,-231,-232],
  scl [-224,-226,-227,-231,-233],
  scl [-224,-226,-227,-231,-237]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-224,-226,-227,-231,-240],
  scl [-224,-226,-227,-232,-233],
  scl [-224,-226,-227,-232,-237],
  scl [-224,-226,-227,-233,-235],
  scl [-224,-226,-227,-233,-236],
  scl [-224,-226,-227,-233,-237],
  scl [-224,-227,-229,-230,-232],
  scl [-224,-227,-229,-230,-233],
  scl [-224,-227,-229,-231,-233],
  scl [-224,-227,-229,-232,-236],
  scl [-224,-227,-229,-232,-237],
  scl [-224,-227,-229,-233,-237],
  scl [-224,-227,-230,-231,-233],
  scl [-224,-227,-230,-232,-233],
  scl [-224,-227,-230,-232,-237],
  scl [-224,-227,-230,-233,-237],
  scl [-224,-227,-231,-232,-233],
  scl [-224,-227,-231,-233,-235],
  scl [-224,-227,-231,-233,-236],
  scl [-224,-227,-231,-233,-237]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-224,-227,-232,-233,-237],
  scl [-224,-227,-232,-236,-240],
  scl [-225,-226,-227,-229,-233],
  scl [-225,-226,-227,-229,-237],
  scl [-225,-226,-227,-230,-231],
  scl [-225,-226,-227,-230,-232],
  scl [-225,-226,-227,-230,-233],
  scl [-225,-226,-227,-230,-237],
  scl [-225,-226,-227,-231,-232],
  scl [-225,-226,-227,-231,-233],
  scl [-225,-226,-227,-231,-237],
  scl [-225,-226,-227,-232,-233],
  scl [-225,-226,-227,-232,-237],
  scl [-225,-226,-227,-233,-236],
  scl [-225,-226,-227,-233,-237],
  scl [-225,-226,-227,-233,-242],
  scl [-225,-226,-227,-233,-243],
  scl [-225,-227,-229,-230,-232],
  scl [-225,-227,-229,-230,-233],
  scl [-225,-227,-229,-231,-233]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-225,-227,-229,-232,-233],
  scl [-225,-227,-229,-232,-237],
  scl [-225,-227,-230,-231,-233],
  scl [-225,-227,-230,-232,-233],
  scl [-225,-227,-230,-232,-234],
  scl [-225,-227,-230,-232,-236],
  scl [-225,-227,-230,-232,-237],
  scl [-225,-227,-230,-232,-240],
  scl [-225,-227,-230,-233,-234],
  scl [-225,-227,-230,-233,-237],
  scl [-225,-227,-231,-232,-233],
  scl [-225,-227,-231,-232,-237],
  scl [-225,-227,-231,-233,-234],
  scl [-225,-227,-231,-233,-236],
  scl [-225,-227,-231,-233,-237],
  scl [-225,-227,-232,-233,-236],
  scl [-225,-227,-232,-233,-237],
  scl [-225,-227,-232,-233,-242],
  scl [-225,-227,-232,-235,-237],
  scl [-225,-227,-233,-235,-237]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-225,-231,-233,-236,-237],
  scl [-226,-227,-229,-230,-233],
  scl [-226,-227,-229,-231,-232],
  scl [-226,-227,-229,-231,-233],
  scl [-226,-227,-229,-232,-233],
  scl [-226,-227,-229,-233,-237],
  scl [-226,-227,-230,-231,-233],
  scl [-226,-227,-230,-231,-237],
  scl [-226,-227,-230,-232,-233],
  scl [-226,-227,-230,-232,-237],
  scl [-226,-227,-230,-233,-234],
  scl [-226,-227,-230,-233,-236],
  scl [-226,-227,-230,-233,-237],
  scl [-226,-227,-231,-232,-233],
  scl [-226,-227,-231,-232,-234],
  scl [-226,-227,-231,-232,-236],
  scl [-226,-227,-231,-232,-237],
  scl [-226,-227,-231,-232,-240],
  scl [-226,-227,-231,-233,-234],
  scl [-226,-227,-231,-233,-235]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-226,-227,-231,-233,-236],
  scl [-226,-227,-231,-233,-237],
  scl [-226,-227,-231,-235,-237],
  scl [-226,-227,-231,-236,-237],
  scl [-226,-227,-232,-233,-235],
  scl [-226,-227,-232,-233,-236],
  scl [-226,-227,-232,-233,-237],
  scl [-226,-227,-232,-233,-239],
  scl [-226,-227,-232,-233,-240],
  scl [-226,-227,-232,-235,-237],
  scl [-226,-227,-232,-237,-239],
  scl [-226,-227,-233,-235,-236],
  scl [-226,-227,-233,-236,-237],
  scl [-226,-227,-233,-236,-241],
  scl [-226,-227,-233,-236,-242],
  scl [-226,-227,-233,-237,-243],
  scl [-227,-229,-230,-232,-237],
  scl [-227,-229,-231,-233,-237],
  scl [-227,-230,-231,-233,-237],
  scl [-227,-230,-232,-233,-237]
]
noncomputable def baseTableC12 : List Clause := [
  scl [-227,-230,-232,-233,-239],
  scl [-227,-231,-232,-233,-237],
  scl [-227,-232,-235,-237,-239],
  scl [-1],
  scl [-7],
  scl [-12],
  scl [-19],
  scl [-16],
  scl [21]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [44,40], ⟨0, 0, [(40,1),(44,1)]⟩),
  (scl [21,11], ⟨0, 0, [(11,-1),(21,1)]⟩),
  (scl [14,13], ⟨0, 0, [(13,1),(14,-1)]⟩),
  (scl [21,15], ⟨0, 0, [(15,-1),(21,1)]⟩),
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [47,41,21,13], ⟨0, 0, [(13,-1),(21,1),(41,1),(47,-1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [23,8], ⟨0, 0, [(8,-1),(23,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [22,8], ⟨0, 0, [(8,-1),(22,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [39,25,8], ⟨0, 0, [(8,-1),(25,1),(39,1)]⟩),
  (scl [35,25,21,8], ⟨0, 0, [(8,-1),(21,1),(25,1),(35,-1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [39,26,21], ⟨0, 0, [(21,1),(26,-1),(39,-1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [35,31,21], ⟨0, 0, [(21,-1),(31,1),(35,1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩),
  (scl [38,24,8], ⟨0, 0, [(8,-1),(24,1),(38,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [17,14], ⟨0, 0, [(14,-1),(17,1)]⟩),
  (scl [17,10], ⟨0, 0, [(10,-1),(17,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [47,25,21,13], ⟨0, 0, [(13,1),(21,-1),(25,-1),(47,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [51,27,17,8], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [51,31,21,17,8], ⟨0, 0, [(17,1),(21,-1),(31,1),(51,-1)]⟩),
  (scl [51,37,21,8], ⟨0, 0, [(8,-1),(21,1),(37,-1),(51,1)]⟩),
  (scl [51,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [49,25,13], ⟨0, 0, [(13,1),(25,-1),(49,-1)]⟩),
  (scl [46,25,8], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [39,28,17,8], ⟨0, 0, [(8,-1),(17,1),(28,-1),(39,1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [76,127,67,17], ⟨0, 0, [(17,-1),(67,-1),(76,1),(127,1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [74,56,13], ⟨0, 0, [(13,-1),(56,1),(74,1)]⟩),
  (scl [60,77,13], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [57,66,44,13], ⟨0, 0, [(13,-1),(57,1),(66,1)]⟩),
  (scl [67,55,13], ⟨0, 0, [(13,-1),(55,1),(67,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [52,29], ⟨0, 0, [(29,1),(52,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [58,29], ⟨0, 0, [(29,1),(58,-1)]⟩),
  (scl [54,29,17], ⟨0, 0, [(17,-1),(29,1),(54,1)]⟩),
  (scl [70,29,17,8], ⟨0, 0, [(8,1),(17,-1),(29,1),(70,-1)]⟩),
  (scl [56,68,29], ⟨0, 0, [(29,1),(56,-1),(68,1)]⟩),
  (scl [60,72,29], ⟨0, 0, [(29,1),(60,-1),(72,1)]⟩),
  (scl [59,29,13,8], ⟨0, 0, [(8,1),(13,-1),(29,1),(59,-1)]⟩),
  (scl [68,55,29], ⟨0, 0, [(29,1),(55,1),(68,1)]⟩),
  (scl [72,51,55,8], ⟨0, 0, [(8,-1),(51,1),(55,1),(72,1)]⟩),
  (scl [69,29,17,8], ⟨0, 0, [(8,1),(17,-1),(29,1),(69,-1)]⟩),
  (scl [71,57,51,29,8], ⟨0, 0, [(29,1),(51,-1),(57,1),(71,-1)]⟩),
  (scl [71,51,56,17,13], ⟨0, 0, [(51,-1),(56,1),(71,-1)]⟩),
  (scl [72,51,56], ⟨0, 0, [(51,-1),(56,1),(72,-1)]⟩),
  (scl [63,51,67], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩),
  (scl [51,35,13], ⟨0, 0, [(13,1),(35,-1),(51,-1)]⟩),
  (scl [77,63,13], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [51,56,78,13], ⟨0, 0, [(51,-1),(56,1),(78,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [63,78,13], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [34,28,17,8,-141], ⟨141, 1, [(8,1),(17,1),(28,1),(34,-1)]⟩),
  (scl [61,34,28,17,8,-143], ⟨143, 1, [(8,3),(17,1),(28,1),(34,-1),(61,2)]⟩),
  (scl [61,34,28,17,13,8,-145], ⟨145, 1, [(8,3),(13,2),(17,1),(28,1),(34,-1),(61,2)]⟩),
  (scl [61,28,17,8,-146], ⟨146, 1, [(8,2),(17,1),(28,1),(61,1)]⟩),
  (scl [61,28,8,-144], ⟨144, 1, [(8,2),(28,1),(61,1)]⟩),
  (scl [61,-2,8], ⟨2, 1, [(8,1),(61,1)]⟩),
  (scl [61,28,8,-142], ⟨142, 1, [(8,1),(28,1),(61,1)]⟩),
  (scl [44,13,8,-28], ⟨28, 1, [(8,-1),(13,1),(44,1)]⟩),
  (scl [61,51,95,17,13], ⟨0, 0, [(17,-1),(51,1),(95,1)]⟩),
  (scl [61,51,96,17,13], ⟨0, 0, [(13,1),(17,-1),(51,1),(61,1),(96,-1)]⟩),
  (scl [141,34,17,13,8,-101], ⟨101, 1, [(8,1),(13,1),(17,1),(34,-2),(141,-1)]⟩),
  (scl [34,24,17,13,8,-141], ⟨141, 1, [(8,1),(13,1),(17,1),(24,-1),(34,-1)]⟩),
  (scl [51,-2,55,17,8], ⟨2, 1, [(8,1),(17,1),(51,-1),(55,-1)]⟩),
  (scl [-85,55,8], ⟨85, 1, [(8,1),(55,-1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [-44,141,34,17,13], ⟨44, 1, [(13,-1),(17,-1),(34,1),(141,1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [51,55,-61,17], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [54,37,17], ⟨0, 0, [(17,-1),(37,1),(54,1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [144,8,-142], ⟨142, 1, [(8,-1),(144,1)]⟩),
  (scl [144,37,28,13,8,-145], ⟨145, 1, [(8,-1),(13,2),(28,-1),(37,1),(144,2)]⟩),
  (scl [2,24,13,-142], ⟨142, 1, [(2,1),(13,1),(24,-1)]⟩),
  (scl [73,37,17,13], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [63,51,81,25,8], ⟨0, 0, [(8,-1),(25,1),(51,1),(63,1),(81,-1)]⟩),
  (scl [68,81,17], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [57,81,17], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [51,66,17], ⟨0, 0, [(17,-1),(51,1),(66,1)]⟩),
  (scl [53,13], ⟨0, 0, [(13,-1),(53,1)]⟩),
  (scl [13,10], ⟨0, 0, [(10,-1),(13,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩),
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [51,26,13], ⟨0, 0, [(13,1),(26,-1),(51,-1)]⟩),
  (scl [69,28,13,8], ⟨0, 0, [(8,1),(13,-1),(28,1),(69,-1)]⟩),
  (scl [37,25,17], ⟨0, 0, [(17,1),(25,-1),(37,-1)]⟩),
  (scl [77,25,8], ⟨0, 0, [(8,1),(25,-1),(77,-1)]⟩),
  (scl [14,10], ⟨0, 0, [(10,-1),(14,1)]⟩),
  (scl [22,9], ⟨0, 0, [(9,-1),(22,1)]⟩),
  (scl [23,9], ⟨0, 0, [(9,-1),(23,1)]⟩),
  (scl [51,26,14], ⟨0, 0, [(14,1),(26,-1),(51,-1)]⟩),
  (scl [51,27,9], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [45,25,9], ⟨0, 0, [(9,-1),(25,1),(45,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [51,55,14], ⟨0, 0, [(14,-1),(51,1),(55,1)]⟩),
  (scl [-49,25,9], ⟨49, 1, [(9,1),(25,-1)]⟩),
  (scl [59,9,-163], ⟨163, 1, [(9,1),(59,1)]⟩),
  (scl [61,44,9,-163], ⟨163, 1, [(9,1),(44,1),(61,1)]⟩),
  (scl [73,25,9], ⟨0, 0, [(25,-1),(73,1)]⟩),
  (scl [24,9], ⟨0, 0, [(9,-1),(24,1)]⟩),
  (scl [34,14], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [53,28,9], ⟨0, 0, [(9,-1),(53,1)]⟩),
  (scl [54,14], ⟨0, 0, [(14,-1),(54,1)]⟩),
  (scl [63,78,44,37,28,9], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [62,78,44,28,14,9], ⟨0, 0, [(9,1),(14,-1),(28,1),(44,-1),(62,1),(78,-1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩),
  (scl [45,28,14,9], ⟨0, 0, [(9,-1),(14,1),(28,-1),(45,1)]⟩),
  (scl [49,25,8], ⟨0, 0, [(8,1),(25,-1),(49,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [60,78,37], ⟨0, 0, [(37,-1),(60,1),(78,-1)]⟩),
  (scl [78,2,37,25], ⟨0, 0, [(2,1),(25,-1),(37,-1),(78,-1)]⟩),
  (scl [69,25,8], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩),
  (scl [33,14], ⟨0, 0, [(14,-1),(33,1)]⟩),
  (scl [75,81,25,8], ⟨0, 0, [(8,1),(25,-1),(75,-1),(81,1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [44,28,14,8], ⟨0, 0, [(8,1),(14,-1),(28,1),(44,-1)]⟩),
  (scl [81,102,37,8], ⟨0, 0, [(8,-1),(81,1),(102,1)]⟩),
  (scl [81,103,37,8], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,57,37,24,8], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [57,81,14], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [3,8], ⟨0, 0, [(3,-1),(8,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [4,8], ⟨0, 0, [(4,-1),(8,1)]⟩),
  (scl [5,8], ⟨0, 0, [(5,-1),(8,1)]⟩),
  (scl [-61,2,8], ⟨61, 1, [(2,1),(8,-1)]⟩),
  (scl [78,-49,2,37,8], ⟨49, 1, [(2,-1),(8,1),(37,1),(78,1)]⟩),
  (scl [78,2,37,24,14,8,-185], ⟨185, 1, [(2,2),(8,2),(14,1),(24,-1),(37,2),(78,1)]⟩),
  (scl [78,-70,24,8], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩),
  (scl [78,37,14,8,-183], ⟨183, 1, [(8,1),(14,1),(37,1),(78,1)]⟩),
  (scl [71,2,24,-37], ⟨37, 1, [(2,1),(24,-1),(71,-1)]⟩),
  (scl [4,9], ⟨0, 0, [(4,-1),(9,1)]⟩),
  (scl [2,39,28,14], ⟨0, 0, [(2,-1),(14,1),(28,-1),(39,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [44,37,28,9,-161], ⟨161, 1, [(9,1),(28,1),(37,1),(44,1)]⟩),
  (scl [163,44,37,28,9,-162], ⟨162, 1, [(9,-1),(28,2),(37,-1),(44,-1),(163,3)]⟩),
  (scl [163,14,-166], ⟨166, 1, [(14,1),(163,1)]⟩),
  (scl [163,3,-37], ⟨37, 1, [(3,-1),(163,1)]⟩),
  (scl [52,3,28], ⟨0, 0, [(3,-1),(52,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [127,142], ⟨0, 0, [(127,1),(142,-1)]⟩),
  (scl [73,144,142,2,37,14], ⟨0, 0, [(2,-2),(14,-4),(37,-2),(73,1),(142,1),(144,2)]⟩),
  (scl [69,144,2,14], ⟨0, 0, [(2,-1),(14,-1),(69,-1),(144,1)]⟩),
  (scl [2,28,-142], ⟨142, 1, [(2,1),(28,1)]⟩),
  (scl [2,28,9,-183], ⟨183, 1, [(2,1),(9,1),(28,1)]⟩),
  (scl [-62,2,9], ⟨62, 1, [(2,1),(9,-1)]⟩),
  (scl [161,2,-185], ⟨185, 1, [(2,3),(161,1)]⟩),
  (scl [72,2,28,14,-37], ⟨37, 1, [(2,1),(14,-1),(28,1),(72,-1)]⟩),
  (scl [62,3,9], ⟨0, 0, [(3,-1),(9,1),(62,1)]⟩),
  (scl [64,2,14,8], ⟨0, 0, [(14,-1),(64,1)]⟩),
  (scl [40,14], ⟨0, 0, [(14,-1),(40,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [72,2,38,25], ⟨0, 0, [(2,-1),(25,1),(38,1),(72,1)]⟩),
  (scl [73,2,38,25,14,8], ⟨0, 0, [(25,-1),(73,1)]⟩),
  (scl [101,14,8], ⟨0, 0, [(8,1),(14,-1),(101,-1)]⟩),
  (scl [99,2,25,8], ⟨0, 0, [(8,1),(25,-1),(99,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [100,2,38,25,14,8], ⟨0, 0, [(2,1),(14,-1),(100,-1)]⟩),
  (scl [94,2,25,8], ⟨0, 0, [(25,-1),(94,1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [2,36,24], ⟨0, 0, [(2,-1),(24,1),(36,1)]⟩),
  (scl [51,26,8], ⟨0, 0, [(8,1),(26,-1),(51,-1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [25,10], ⟨0, 0, [(10,-1),(25,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [51,35,10], ⟨0, 0, [(10,-1),(35,1),(51,1)]⟩),
  (scl [2,22], ⟨0, 0, [(2,-1),(22,1)]⟩),
  (scl [2,37,23], ⟨0, 0, [(2,-1),(23,1),(37,1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [2,25,14,-142], ⟨142, 1, [(2,1),(14,1),(25,-1)]⟩),
  (scl [5,9], ⟨0, 0, [(5,-1),(9,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [5,14], ⟨0, 0, [(5,-1),(14,1)]⟩),
  (scl [4,22], ⟨0, 0, [(4,-1),(22,1)]⟩),
  (scl [4,23], ⟨0, 0, [(4,-1),(23,1)]⟩),
  (scl [4,44,-190], ⟨190, 1, [(4,1),(44,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,30,14,9], ⟨0, 0, [(9,1),(14,-1),(30,1),(49,-1)]⟩),
  (scl [39,29,14,9], ⟨0, 0, [(9,-1),(14,1),(29,-1),(39,1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [49,28,17,9], ⟨0, 0, [(9,-1),(17,1),(28,-1),(49,1)]⟩),
  (scl [42,39,21], ⟨0, 0, [(21,-1),(39,1),(42,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [45,35,21], ⟨0, 0, [(21,1),(35,-1),(45,-1)]⟩),
  (scl [47,45,21], ⟨0, 0, [(21,-1),(45,1),(47,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [47,41,33,29,21], ⟨0, 0, [(21,-1),(29,1),(33,1),(41,-1),(47,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [73,47,21], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [77,47,21], ⟨0, 0, [(21,1),(47,-1),(77,-1)]⟩),
  (scl [72,54,37], ⟨0, 0, [(37,1),(54,1),(72,1)]⟩),
  (scl [54,68,37,21], ⟨0, 0, [(37,1),(54,1),(68,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [92,44,22], ⟨0, 0, [(22,1),(44,1),(92,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩),
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩),
  (scl [75,81,46], ⟨0, 0, [(46,1),(75,1),(81,-1)]⟩),
  (scl [51,78,81,46], ⟨0, 0, [(46,1),(51,1),(78,1),(81,-1)]⟩),
  (scl [73,46], ⟨0, 0, [(46,-1),(73,1)]⟩),
  (scl [51,102,22,21], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩),
  (scl [51,103,22,21], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [51,104,22], ⟨0, 0, [(22,1),(51,1),(104,-1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [60,81,41,21], ⟨0, 0, [(21,-1),(41,1),(60,1),(81,-1)]⟩),
  (scl [80,127,21], ⟨0, 0, [(21,-1),(80,-1),(127,1)]⟩),
  (scl [49,44,37,14,-161], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [61,49,44,37,14,-162], ⟨162, 1, [(14,2),(37,-1),(44,2),(49,2),(61,3)]⟩),
  (scl [32,14], ⟨0, 0, [(14,-1),(32,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [41,14], ⟨0, 0, [(14,-1),(41,1)]⟩),
  (scl [46,14], ⟨0, 0, [(14,-1),(46,1)]⟩),
  (scl [51,37,21,14], ⟨0, 0, [(14,-1),(21,1),(37,-1),(51,1)]⟩),
  (scl [51,37,21,13], ⟨0, 0, [(13,-1),(21,1),(37,-1),(51,1)]⟩),
  (scl [51,44,21,13], ⟨0, 0, [(13,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [37,28,17,13,-101], ⟨101, 1, [(13,1),(17,-1),(28,-1),(37,1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [59,13,-142], ⟨142, 1, [(13,1),(59,1)]⟩),
  (scl [-8,44,28,13], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩),
  (scl [24,13,-28], ⟨28, 1, [(13,1),(24,-1)]⟩),
  (scl [142,44,37,23,13,-158], ⟨158, 1, [(13,1),(23,2),(37,1),(44,1),(142,2)]⟩),
  (scl [61,44,37,23,13,-159], ⟨159, 1, [(13,1),(23,1),(37,1),(44,1),(61,1)]⟩),
  (scl [61,44,13,-142], ⟨142, 1, [(13,1),(44,1),(61,1)]⟩),
  (scl [61,44,37,23,13,-157], ⟨157, 1, [(13,2),(23,1),(37,1),(44,1),(61,1)]⟩),
  (scl [61,44,37,23,17,13,-156], ⟨156, 1, [(13,3),(17,2),(23,2),(37,1),(44,3),(61,2)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [83,44,37,17,13], ⟨0, 0, [(17,-1),(83,1)]⟩),
  (scl [76,56,44,37,13], ⟨0, 0, [(44,-1),(56,1),(76,-1)]⟩),
  (scl [54,49,13], ⟨0, 0, [(13,-1),(49,1),(54,1)]⟩),
  (scl [49,31,13], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [4,13], ⟨0, 0, [(4,-1),(13,1)]⟩),
  (scl [70,2,17,-28], ⟨28, 1, [(2,-1),(17,1),(70,1)]⟩),
  (scl [61,51,69,21,13], ⟨0, 0, [(13,-1),(21,1),(51,1),(69,-1)]⟩),
  (scl [5,13], ⟨0, 0, [(5,-1),(13,1)]⟩),
  (scl [51,3,28,21], ⟨0, 0, [(3,-1),(21,1),(28,-1),(51,1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [51,2,23,21,13], ⟨0, 0, [(2,-1),(13,-1),(21,1),(23,1),(51,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [51,39,21,17], ⟨0, 0, [(17,1),(21,-1),(39,1),(51,-1)]⟩),
  (scl [3,23], ⟨0, 0, [(3,-1),(23,1)]⟩),
  (scl [81,2,21], ⟨0, 0, [(2,-1),(21,1),(81,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [71,2,38,13,8,-158], ⟨158, 1, [(2,1),(8,1),(13,3),(38,2),(71,1)]⟩),
  (scl [71,2,38,17,13,8,-156], ⟨156, 1, [(2,1),(8,1),(13,3),(17,2),(38,2),(71,1)]⟩),
  (scl [2,38,13,-159], ⟨159, 1, [(2,1),(13,1),(38,1)]⟩),
  (scl [2,38,13,-157], ⟨157, 1, [(2,1),(13,2),(38,1)]⟩),
  (scl [71,2,38,13,8,-160], ⟨160, 1, [(2,1),(8,-1),(13,3),(38,2),(71,1)]⟩),
  (scl [38,17,13,8,-25], ⟨25, 1, [(8,1),(13,-1),(17,1),(38,-1)]⟩),
  (scl [38,17,13,-45], ⟨45, 1, [(13,1),(17,-1),(38,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [98,21,17,13,8], ⟨0, 0, [(8,-1),(21,1),(98,1)]⟩),
  (scl [105,21,8], ⟨0, 0, [(8,-1),(21,1),(105,1)]⟩),
  (scl [3,22,17,13], ⟨0, 0, [(3,-1),(22,1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [51,97,2,17,13,-144], ⟨144, 1, [(2,2),(13,1),(17,-1),(51,1),(97,-1)]⟩),
  (scl [3,37,-163], ⟨163, 1, [(3,1),(37,1)]⟩),
  (scl [69,3,30], ⟨0, 0, [(30,1),(69,-1)]⟩),
  (scl [3,45,25], ⟨0, 0, [(3,-1),(25,1),(45,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [3,42,25,21], ⟨0, 0, [(3,-1),(21,1),(25,1),(42,-1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (scl [71,51,127,157,29,17,-175], ⟨175, 1, [(17,2),(29,-1),(51,-2),(71,1),(127,4),(157,1)]⟩),
  (scl [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (scl [127,-8,29], ⟨8, 1, [(29,-1),(127,1)]⟩),
  (scl [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩),
  (scl [101,159,17,13,8,-160], ⟨160, 1, [(8,-1),(13,1),(17,-1),(101,-1),(159,2)]⟩),
  (scl [101,159,17,13,8,-158], ⟨158, 1, [(8,1),(13,1),(17,-1),(101,-1),(159,2)]⟩),
  (scl [101,159,17,13,8,-156], ⟨156, 1, [(8,1),(13,1),(17,1),(101,-1),(159,2)]⟩),
  (scl [60,17,8,-159], ⟨159, 1, [(8,1),(17,1),(60,1)]⟩),
  (scl [157,13,-159], ⟨159, 1, [(13,-1),(157,1)]⟩),
  (scl [29,8,-127], ⟨127, 1, [(8,1),(29,1)]⟩),
  (scl [127,2,-159], ⟨159, 1, [(2,1),(127,1)]⟩),
  (scl [127,13,-38], ⟨38, 1, [(13,-1),(127,1)]⟩),
  (scl [73,51,127,81,17], ⟨0, 0, [(17,-3),(51,-1),(73,1),(81,1),(127,2)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [51,127,78,81,17], ⟨0, 0, [(17,-1),(51,-1),(78,-1),(81,1),(127,1)]⟩),
  (scl [60,51,127,68,13], ⟨0, 0, [(13,-2),(51,-1),(60,-1),(68,1),(127,2)]⟩),
  (scl [94,37,23,17,13], ⟨0, 0, [(17,-2),(23,1),(37,1),(94,1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [99,37,23,17,13], ⟨0, 0, [(17,-1),(23,1),(37,1),(99,-1)]⟩),
  (scl [100,2,17,13,8], ⟨0, 0, [(2,1),(17,-1),(100,-1)]⟩),
  (scl [70,-59,17,13], ⟨59, 1, [(13,-1),(17,1),(70,1)]⟩),
  (scl [-44,61,142,13], ⟨44, 1, [(13,-1),(61,-1),(142,1)]⟩),
  (scl [75,-61,42,13], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩),
  (scl [78,-61,17,13], ⟨61, 1, [(13,-1),(17,1),(78,1)]⟩),
  (scl [71,-70,37,17,13], ⟨70, 1, [(13,1),(17,-1),(37,1),(71,1)]⟩),
  (scl [62,-1,13], ⟨1, 1, [(13,1),(62,1)]⟩),
  (scl [158,141,-62,37,28,13], ⟨62, 2, [(13,-2),(28,2),(37,2),(141,-3),(158,1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [72,54,8], ⟨0, 0, [(8,-1),(54,1),(72,1)]⟩),
  (scl [101,28,17,13,8,-141], ⟨141, 1, [(8,1),(13,-1),(17,1),(28,2),(101,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [72,37,17,13,8,-157], ⟨157, 1, [(8,1),(13,1),(17,1),(37,1),(72,1)]⟩),
  (scl [76,57,13], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [63,141,37,17,-128], ⟨128, 1, [(17,1),(37,-1),(63,1),(141,1)]⟩),
  (scl [74,63,51,13], ⟨0, 0, [(13,-1),(51,1),(63,1),(74,1)]⟩),
  (scl [37,28,8,-141], ⟨141, 1, [(8,1),(28,1),(37,1)]⟩),
  (scl [71,54,46,37,28,8], ⟨0, 0, [(46,1),(54,-1),(71,-1)]⟩),
  (scl [57,51,81,47,13], ⟨0, 0, [(13,-1),(47,1),(51,1),(57,1),(81,-1)]⟩),
  (scl [72,77,37,13], ⟨0, 0, [(72,1),(77,-1)]⟩),
  (scl [77,142,46,37,28,8], ⟨0, 0, [(46,1),(77,1),(142,-1)]⟩),
  (scl [142,46,37,13,8,-176], ⟨176, 1, [(8,1),(13,1),(37,1),(46,1),(142,1)]⟩),
  (scl [142,2,-28], ⟨28, 1, [(2,-1),(142,1)]⟩),
  (scl [3,43,25], ⟨0, 0, [(3,-1),(25,1),(43,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [46,25,13], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [70,3,34], ⟨0, 0, [(3,-1),(34,1),(70,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [72,142,3,44,34,13], ⟨0, 0, [(3,-2),(13,1),(34,1),(44,1),(72,1)]⟩),
  (scl [3,22], ⟨0, 0, [(3,-1),(22,1)]⟩),
  (scl [51,47,44,34], ⟨0, 0, [(34,-1),(44,-1),(47,1),(51,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [51,27,13], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [44,36,21], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [141,48,21], ⟨0, 0, [(21,1),(48,2),(141,-1)]⟩),
  (scl [43,35,13], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩),
  (scl [43,37,21,13], ⟨0, 0, [(13,-1),(21,1),(37,-1),(43,1)]⟩),
  (scl [101,141,49,23,17,13], ⟨0, 0, [(13,-1),(23,1),(49,1),(101,-1)]⟩),
  (scl [43,39,21,13], ⟨0, 0, [(13,-1),(21,1),(39,-1),(43,1)]⟩),
  (scl [72,85,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(85,-1)]⟩),
  (scl [72,89,22], ⟨0, 0, [(22,1),(72,1),(89,-1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [72,84,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(84,1)]⟩),
  (scl [72,86,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(86,-1)]⟩),
  (scl [47,44,21,13,8,-101], ⟨101, 1, [(8,1),(13,-1),(21,1),(44,-1),(47,-1)]⟩),
  (scl [48,27,8], ⟨0, 0, [(27,1),(48,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [74,80,17], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  (scl [57,127,66], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [127,157,160,-71,8], ⟨71, 1, [(8,1),(127,-1),(157,-1),(160,1)]⟩),
  (scl [48,26,13], ⟨0, 0, [(13,1),(26,-1),(48,-1)]⟩),
  (scl [73,56,13], ⟨0, 0, [(13,-1),(56,1),(73,1)]⟩),
  (scl [127,58,13], ⟨0, 0, [(13,-1),(58,-1),(127,1)]⟩),
  (scl [77,56,13], ⟨0, 0, [(56,1),(77,-1)]⟩),
  (scl [127,67,-81,17], ⟨81, 1, [(17,1),(67,1),(127,-1)]⟩),
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [71,73,127,17], ⟨0, 0, [(17,-2),(73,1),(127,1)]⟩),
  (scl [56,127,81,17], ⟨0, 0, [(17,1),(56,1),(81,-1),(127,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [80,55,13], ⟨0, 0, [(13,1),(55,-1),(80,-1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [141,142,23,21,17,-175], ⟨175, 1, [(17,2),(21,2),(23,2),(141,1),(142,2)]⟩),
  (scl [104,142,22,21], ⟨0, 0, [(21,-1),(22,1),(104,-1)]⟩),
  (scl [81,142,37,17,13,-20], ⟨20, 1, [(13,-1),(17,1),(37,-1),(81,-1),(142,1)]⟩),
  (scl [91,141,22,17], ⟨0, 0, [(17,-1),(22,1),(91,-1)]⟩),
  (scl [90,55,141,37,22,21,17,13], ⟨0, 0, [(13,-1),(22,1),(90,-1)]⟩),
  (scl [88,55,141,37,22,21,17,13], ⟨0, 0, [(13,-1),(22,1),(88,-1)]⟩),
  (scl [82,55,141,37,22,21,17,13], ⟨0, 0, [(13,-1),(22,1),(82,1),(141,-1)]⟩),
  (scl [97,55,141,37,23,13], ⟨0, 0, [(23,1),(55,-1),(97,-1)]⟩),
  (scl [100,55,141,37,23,21,13], ⟨0, 0, [(21,1),(23,1),(55,-1),(100,-1),(141,-1)]⟩),
  (scl [60,97,141,37,23,21,13], ⟨0, 0, [(21,-1),(23,1),(60,1),(97,-1)]⟩),
  (scl [60,100,141,37,23,13], ⟨0, 0, [(23,1),(60,1),(100,-1),(141,-1)]⟩),
  (scl [60,96,37,23,21,13], ⟨0, 0, [(13,1),(21,-1),(60,1),(96,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [60,90,141,37,22,17,13], ⟨0, 0, [(13,-1),(22,1),(90,-1)]⟩),
  (scl [60,88,141,37,22,17,13], ⟨0, 0, [(13,-1),(22,1),(88,-1)]⟩),
  (scl [60,82,141,37,22,17,13], ⟨0, 0, [(17,-1),(22,1),(82,1),(141,-1)]⟩),
  (scl [80,56,141,37,17], ⟨0, 0, [(56,1),(80,-1)]⟩),
  (scl [104,128,141,37,21,8], ⟨0, 0, [(21,-1),(104,-1),(128,1),(141,-1)]⟩),
  (scl [128,103,141,37,21,8], ⟨0, 0, [(21,-1),(103,-1),(128,1),(141,-1)]⟩),
  (scl [57,65,28,8], ⟨0, 0, [(8,-1),(57,1),(65,1)]⟩),
  (scl [128,8,-178], ⟨178, 1, [(8,1),(128,1)]⟩),
  (scl [36,25,8], ⟨0, 0, [(8,-1),(25,1),(36,1)]⟩),
  (scl [52,13], ⟨0, 0, [(13,-1),(52,1)]⟩),
  (scl [155,47,2,13,-141], ⟨141, 1, [(2,-1),(13,-1),(47,-1),(155,1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [71,55,47], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [57,78,13], ⟨0, 0, [(57,1),(78,-1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [51,-78,55,13], ⟨78, 1, [(13,1),(51,-1),(55,-1)]⟩),
  (scl [13,183,-163], ⟨163, 1, [(13,-1),(183,1)]⟩),
  (scl [114,34,28,13], ⟨0, 0, [(13,1),(28,-1),(34,-1),(114,-1)]⟩),
  (scl [71,51,127,55,34,13], ⟨0, 0, [(13,-1),(34,1),(51,-1),(55,-1),(71,-1),(127,1)]⟩),
  (scl [70,51,127,55], ⟨0, 0, [(51,-1),(55,-1),(70,-1),(127,1)]⟩),
  (scl [60,51,127,66], ⟨0, 0, [(51,1),(60,1),(66,1),(127,-1)]⟩),
  (scl [127,159,-55,42,8], ⟨55, 1, [(8,1),(42,1),(127,1),(159,-1)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩),
  (scl [60,-2,45,8], ⟨2, 1, [(8,1),(45,-1),(60,1)]⟩),
  (scl [-60,45,2,8], ⟨60, 1, [(2,1),(8,-1),(45,1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [72,73,45,17], ⟨0, 0, [(17,-1),(45,1),(72,1),(73,1)]⟩),
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (scl [142,-70,17], ⟨70, 1, [(17,-1),(142,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [5,33], ⟨0, 0, [(5,-1),(33,1)]⟩),
  (scl [3,44,33], ⟨0, 0, [(3,-1),(33,1),(44,1)]⟩),
  (scl [3,45,28,17], ⟨0, 0, [(3,-1),(17,1),(28,-1),(45,1)]⟩),
  (scl [141,28,8,-37], ⟨37, 1, [(8,-1),(28,-1),(141,1)]⟩),
  (scl [110,-85,142,13], ⟨85, 1, [(13,-1),(110,1),(142,1)]⟩),
  (scl [4,24], ⟨0, 0, [(4,-1),(24,1)]⟩),
  (scl [3,39,28,17], ⟨0, 0, [(3,-1),(17,1),(28,-1),(39,1)]⟩),
  (scl [49,31,9], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [3,29,9,-183], ⟨183, 1, [(3,1),(9,1),(29,1)]⟩),
  (scl [3,29,-142], ⟨142, 1, [(3,1),(29,1)]⟩),
  (scl [3,184,-186], ⟨186, 1, [(3,-3),(184,1)]⟩),
  (scl [142,39,17], ⟨0, 0, [(17,1),(39,1),(142,-1)]⟩),
  (scl [43,8,-26], ⟨26, 1, [(8,1),(43,-1)]⟩),
  (scl [127,38,-13], ⟨13, 1, [(38,-1),(127,1)]⟩),
  (scl [77,17,8,-183], ⟨183, 1, [(8,1),(17,1),(77,1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [52,3,30,9], ⟨0, 0, [(3,-1),(52,1)]⟩),
  (scl [53,30], ⟨0, 0, [(30,1),(53,1)]⟩),
  (scl [54,3,30,17,9], ⟨0, 0, [(17,-1),(30,1),(54,1)]⟩),
  (scl [58,3,30,9], ⟨0, 0, [(30,1),(58,-1)]⟩),
  (scl [73,3,30,17,9], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [61,78,17,9], ⟨0, 0, [(9,-1),(17,1),(61,-1),(78,1)]⟩),
  (scl [77,3,30,17,9], ⟨0, 0, [(9,1),(17,-1),(30,1),(77,-1)]⟩),
  (scl [63,3,17], ⟨0, 0, [(3,-1),(17,1),(63,1)]⟩),
  (scl [78,2,17,8,-13], ⟨13, 1, [(2,-1),(8,1),(17,1),(78,1)]⟩),
  (scl [72,2,17], ⟨0, 0, [(2,-1),(17,1),(72,1)]⟩),
  (scl [5,17], ⟨0, 0, [(5,-1),(17,1)]⟩),
  (scl [3,32], ⟨0, 0, [(3,-1),(32,1)]⟩),
  (scl [3,45,34], ⟨0, 0, [(3,-1),(34,1),(45,1)]⟩),
  (scl [3,38,24], ⟨0, 0, [(3,-1),(24,1),(38,1)]⟩),
  (scl [53,24], ⟨0, 0, [(24,-1),(53,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [71,53,29], ⟨0, 0, [(29,1),(53,1),(71,1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩),
  (scl [65,17], ⟨0, 0, [(17,-1),(65,1)]⟩),
  (scl [143,2,-141], ⟨141, 1, [(2,-2),(143,1)]⟩),
  (scl [78,2,17,-92], ⟨92, 1, [(2,1),(17,-1),(78,-1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [63,3,14], ⟨0, 0, [(3,-1),(14,1),(63,1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [60,3,25], ⟨0, 0, [(3,-1),(25,1),(60,1)]⟩),
  (scl [58,3,38,9], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [51,56,3,14], ⟨0, 0, [(3,-1),(14,1),(51,-1),(56,1)]⟩),
  (scl [60,3,28,14], ⟨0, 0, [(3,-1),(14,1),(28,-1),(60,1)]⟩),
  (scl [70,142,14], ⟨0, 0, [(14,-1),(70,-1),(142,1)]⟩),
  (scl [64,9], ⟨0, 0, [(9,-1),(64,1)]⟩),
  (scl [78,3,14,-92], ⟨92, 1, [(3,1),(14,-1),(78,-1)]⟩),
  (scl [49,34,9], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [-44,78,3,25], ⟨44, 1, [(3,1),(25,-1),(78,-1)]⟩),
  (scl [-70,3,25], ⟨70, 1, [(3,1),(25,-1)]⟩),
  (scl [49,29,14,9], ⟨0, 0, [(9,1),(14,-1),(29,1),(49,-1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [34,10], ⟨0, 0, [(10,-1),(34,1)]⟩),
  (scl [5,10], ⟨0, 0, [(5,-1),(10,1)]⟩),
  (scl [49,28,14,8], ⟨0, 0, [(8,1),(14,-1),(28,1),(49,-1)]⟩),
  (scl [4,49,28,14], ⟨0, 0, [(4,-1),(14,1),(28,-1),(49,1)]⟩),
  (scl [4,49,25], ⟨0, 0, [(4,-1),(25,1),(49,1)]⟩),
  (scl [25,24], ⟨0, 0, [(24,1),(25,-1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [144,44,2,-13], ⟨13, 1, [(2,-1),(44,-1),(144,1)]⟩),
  (scl [127,25,8,-17], ⟨17, 1, [(8,-1),(25,1),(127,1)]⟩),
  (scl [65,41], ⟨0, 0, [(41,-1),(65,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [36,25,9], ⟨0, 0, [(9,-1),(25,1),(36,1)]⟩),
  (scl [-60,2,25], ⟨60, 1, [(2,1),(25,-1)]⟩),
  (scl [120,-67,2,25], ⟨67, 1, [(2,1),(25,-1),(120,1)]⟩),
  (scl [-71,3,9], ⟨71, 1, [(3,1),(9,-1)]⟩),
  (scl [4,45,25], ⟨0, 0, [(4,-1),(25,1),(45,1)]⟩),
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [161,3,-164], ⟨164, 1, [(3,3),(161,1)]⟩),
  (scl [28,14,-25], ⟨25, 1, [(14,1),(28,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [24,10], ⟨0, 0, [(10,-1),(24,1)]⟩),
  (scl [78,2,13,8,-17], ⟨17, 1, [(2,1),(8,-1),(13,1),(78,-1)]⟩),
  (scl [61,127,68,45,21,13], ⟨0, 0, [(13,-1),(21,1),(61,-1),(68,1)]⟩),
  (scl [57,127,65,21], ⟨0, 0, [(57,1),(65,1)]⟩),
  (scl [61,67,45,21,13], ⟨0, 0, [(13,-1),(21,1),(45,-1),(61,-1),(67,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [74,68,13,8], ⟨0, 0, [(8,-1),(68,1),(74,1)]⟩),
  (scl [-54,41,2,8], ⟨54, 1, [(2,-1),(8,1),(41,1)]⟩),
  (scl [127,160,41,8,-202], ⟨202, 1, [(8,2),(41,2),(127,2),(160,1)]⟩),
  (scl [75,47,2], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  (scl [74,141,142,2,13,-175], ⟨175, 1, [(2,2),(13,2),(74,2),(141,1),(142,2)]⟩),
  (scl [74,80,142,34,13], ⟨0, 0, [(13,1),(34,-1),(74,1),(80,1),(142,-1)]⟩),
  (scl [75,80,141,34,13], ⟨0, 0, [(75,1),(80,-1)]⟩),
  (scl [141,2,34,-146], ⟨146, 1, [(2,1),(34,1),(141,1)]⟩),
  (scl [115,144,13,-146], ⟨146, 1, [(13,1),(115,-1),(144,1)]⟩),
  (scl [106,144,142,34,13], ⟨0, 0, [(34,-1),(106,1)]⟩),
  (scl [77,144,142,2,13,-41], ⟨41, 1, [(2,1),(13,1),(77,-1),(142,1),(144,-1)]⟩),
  (scl [73,101,141,142,2], ⟨0, 0, [(2,-1),(73,1),(101,1)]⟩),
  (scl [73,99,141,142,2], ⟨0, 0, [(2,-1),(73,1),(99,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [73,141,142,2,13,-202], ⟨202, 1, [(2,2),(13,2),(73,2),(141,1),(142,2)]⟩),
  (scl [72,112,142,34,28,13,8], ⟨0, 0, [(34,1),(72,2),(112,-1),(142,-1)]⟩),
  (scl [72,113,142,34,28,13,8], ⟨0, 0, [(13,1),(28,-1),(34,-1),(113,-1)]⟩),
  (scl [66,49,3,21,13], ⟨0, 0, [(3,-1),(13,1),(21,1),(49,-1),(66,-1)]⟩),
  (scl [68,142,49,3,44,21,13], ⟨0, 0, [(3,-3),(21,1),(44,-1),(49,-1),(68,1),(142,2)]⟩),
  (scl [67,49,3,21,13], ⟨0, 0, [(3,-2),(13,1),(21,1),(49,-1),(67,1)]⟩),
  (scl [51,30,21,13], ⟨0, 0, [(13,1),(21,-1),(30,1),(51,-1)]⟩),
  (scl [75,49,2,21], ⟨0, 0, [(2,-1),(21,1),(49,-1),(75,1)]⟩),
  (scl [74,34,21,13], ⟨0, 0, [(13,1),(21,-1),(34,-1),(74,1)]⟩),
  (scl [66,142,2,34,21,8,-141], ⟨141, 1, [(2,-1),(8,1),(21,-1),(34,-1),(66,1),(142,2)]⟩),
  (scl [68,142,2,34,21,8], ⟨0, 0, [(2,-1),(21,1),(68,1)]⟩),
  (scl [72,109,142,2,34,24,21,8], ⟨0, 0, [(8,1),(21,-1),(72,1),(109,-1)]⟩),
  (scl [72,107,142,2,34,24,21,8], ⟨0, 0, [(2,-1),(8,1),(21,-1),(72,2),(107,1)]⟩),
  (scl [72,108,142,2,34,24,21,8], ⟨0, 0, [(8,1),(21,-1),(72,1),(108,-1)]⟩),
  (scl [72,111,142,2,34,24,21,8], ⟨0, 0, [(8,-1),(21,1),(111,1)]⟩),
  (scl [72,85,142,2,34,21,8], ⟨0, 0, [(2,-1),(8,-1),(21,2),(34,1),(85,2),(142,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [63,66,44,21,13], ⟨0, 0, [(21,-1),(63,1),(66,1)]⟩),
  (scl [60,66,21], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [63,68,21,13], ⟨0, 0, [(13,-1),(21,1),(63,-1),(68,1)]⟩),
  (scl [80,58,28,21,8], ⟨0, 0, [(8,-1),(21,1),(58,-1),(80,1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [70,58,81,34,28,21,8], ⟨0, 0, [(21,1),(34,-1),(70,-1),(81,1)]⟩),
  (scl [71,75,34,21,13], ⟨0, 0, [(13,-2),(21,1),(34,1),(71,-1),(75,1)]⟩),
  (scl [72,75,102,34,21,13,8], ⟨0, 0, [(21,-1),(72,1),(102,1)]⟩),
  (scl [72,75,104,34,28,21,13,8], ⟨0, 0, [(28,-1),(75,1),(104,-1)]⟩),
  (scl [72,75,103,34,21,13,8], ⟨0, 0, [(75,1),(103,-1)]⟩),
  (scl [70,75,21,13], ⟨0, 0, [(13,-1),(21,1),(70,-1),(75,1)]⟩),
  (scl [70,142,34,28,8,-141], ⟨141, 1, [(8,1),(28,1),(34,-1),(70,-1),(142,1)]⟩),
  (scl [70,142,21,8,-155], ⟨155, 1, [(8,1),(21,1),(70,-1),(142,2)]⟩),
  (scl [70,142,8,-146], ⟨146, 1, [(8,1),(70,-1),(142,2)]⟩),
  (scl [60,67,21,8], ⟨0, 0, [(8,-1),(21,1),(60,-1),(67,1)]⟩),
  (scl [61,67,34,21,13], ⟨0, 0, [(13,-2),(21,1),(34,1),(61,-1),(67,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [63,127,66,21], ⟨0, 0, [(21,-1),(63,1),(66,1)]⟩),
  (scl [75,66,13], ⟨0, 0, [(13,-1),(66,1),(75,1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [68,78,21], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [96,55,13], ⟨0, 0, [(13,1),(55,-1),(96,-1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [85,-81,37,17,8], ⟨81, 1, [(8,-1),(17,1),(37,-1),(85,1)]⟩),
  (scl [-74,156,141,142,2,21,13], ⟨74, 2, [(2,-2),(13,-2),(21,2),(141,-1),(142,-2),(156,1)]⟩),
  (scl [175,141,142,28,21,13,-19], ⟨19, 2, [(13,-2),(21,-2),(28,2),(141,-1),(142,-2),(175,1)]⟩),
  (scl [100,141,142,28,13,202], ⟨0, 0, [(13,-4),(28,4),(100,2),(141,-1),(142,-4),(202,1)]⟩),
  (scl [98,141,142,28,21,13,202], ⟨0, 0, [(13,-1),(21,2),(28,2),(98,2),(141,-1)]⟩),
  (scl [96,141,142,28,21,13,202], ⟨0, 0, [(13,-2),(21,2),(28,4),(96,2),(141,-5),(142,-4),(202,1)]⟩),
  (scl [94,141,142,28,13,202], ⟨0, 0, [(13,1),(28,-4),(94,2),(141,2),(142,4),(202,-1)]⟩),
  (scl [97,141,142,28,21,13,202], ⟨0, 0, [(21,1),(28,1),(97,1),(142,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [71,57,141,46,37,21], ⟨0, 0, [(21,1),(46,1),(57,1),(71,-1),(141,-2)]⟩),
  (scl [60,74,21,13], ⟨0, 0, [(21,-1),(60,1),(74,1)]⟩),
  (scl [60,80,141,46,21,13], ⟨0, 0, [(21,-1),(46,1),(60,1),(80,-1)]⟩),
  (scl [74,142,46,21], ⟨0, 0, [(21,1),(46,1),(74,-1),(142,-1)]⟩),
  (scl [141,143,46,21,13,-201], ⟨201, 2, [(13,2),(21,2),(46,2),(141,1),(143,1)]⟩),
  (scl [94,146,142,13], ⟨0, 0, [(94,1),(142,2),(146,-1)]⟩),
  (scl [97,146,142,2,21,13], ⟨0, 0, [(2,-1),(21,1),(97,1)]⟩),
  (scl [96,155,2,13,-141], ⟨141, 1, [(2,-2),(13,-1),(96,1),(155,1)]⟩),
  (scl [54,47,21,13], ⟨0, 0, [(13,-1),(21,1),(47,-1),(54,1)]⟩),
  (scl [60,80,141,47,21,13], ⟨0, 0, [(13,1),(21,-4),(47,2),(60,2),(80,-2),(141,1)]⟩),
  (scl [60,71,47,21], ⟨0, 0, [(21,-1),(47,1),(60,1),(71,-1)]⟩),
  (scl [65,47,21,13], ⟨0, 0, [(13,-1),(21,1),(47,-1),(65,1)]⟩),
  (scl [70,61,46,13], ⟨0, 0, [(13,-1),(46,1),(61,-1),(70,1)]⟩),
  (scl [70,54,13], ⟨0, 0, [(13,-1),(54,1),(70,1)]⟩),
  (scl [72,61,127,46,13], ⟨0, 0, [(13,-2),(46,1),(61,-2),(72,2),(127,1)]⟩),
  (scl [74,61,65,46,21,13], ⟨0, 0, [(13,-1),(21,1),(46,1),(61,-1),(74,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [54,65], ⟨0, 0, [(54,-1),(65,1)]⟩),
  (scl [54,127,68,21,13], ⟨0, 0, [(13,-3),(21,1),(54,1),(68,1),(127,1)]⟩),
  (scl [61,127,68,46,21,13], ⟨0, 0, [(13,-3),(21,1),(46,1),(61,-1),(68,1),(127,1)]⟩),
  (scl [54,67,21,13], ⟨0, 0, [(13,-2),(21,1),(54,1),(67,1)]⟩),
  (scl [54,66,21,13], ⟨0, 0, [(13,-1),(21,1),(54,1),(66,-1)]⟩),
  (scl [71,54,46], ⟨0, 0, [(46,1),(54,-1),(71,-1)]⟩),
  (scl [127,67,159,46,21,13,8], ⟨0, 0, [(21,1),(46,1),(67,1),(127,2),(159,-2)]⟩),
  (scl [127,66,159,46,21,13,8], ⟨0, 0, [(8,-1),(13,1),(21,1),(46,1),(66,-1),(127,1),(159,-1)]⟩),
  (scl [77,127,65,159,46,13,8], ⟨0, 0, [(13,-1),(65,1),(77,1)]⟩),
  (scl [75,127,65,159,46,21,13,8], ⟨0, 0, [(13,-1),(65,1),(75,1)]⟩),
  (scl [77,127,160,46], ⟨0, 0, [(46,1),(77,1),(127,2),(160,-1)]⟩),
  (scl [74,127,160,46,21], ⟨0, 0, [(21,1),(46,1),(74,-1),(127,2),(160,-1)]⟩),
  (scl [75,127,160,46,21], ⟨0, 0, [(21,1),(46,2),(75,2),(160,-1)]⟩),
  (scl [2,30,13,-128], ⟨128, 1, [(2,1),(13,1),(30,1)]⟩),
  (scl [2,35,30,21,17,13,8,-179], ⟨179, 1, [(2,2),(8,1),(13,1),(17,1),(21,1),(30,1),(35,-1)]⟩),
  (scl [2,30,21,17,13,8,-201], ⟨201, 1, [(2,1),(8,1),(13,1),(17,1),(21,1),(30,1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [2,35,30,21,17,13,8,-177], ⟨177, 1, [(2,2),(8,1),(13,3),(17,1),(21,1),(30,1),(35,-1)]⟩),
  (scl [2,30,17,13,8,-176], ⟨176, 1, [(2,1),(8,1),(13,1),(17,1),(30,1)]⟩),
  (scl [35,30,21,17,13,8,-180], ⟨180, 1, [(8,1),(13,1),(17,1),(21,1),(30,1),(35,-1)]⟩),
  (scl [61,67,3,30,21,17,13], ⟨0, 0, [(3,-1),(21,1),(30,-1),(67,1)]⟩),
  (scl [3,35,28,21,17], ⟨0, 0, [(3,-1),(17,1),(21,1),(28,-1),(35,-1)]⟩),
  (scl [61,127,68,41,21,13], ⟨0, 0, [(13,-3),(21,1),(41,1),(61,-1),(68,1),(127,1)]⟩),
  (scl [65,42,21], ⟨0, 0, [(42,-1),(65,1)]⟩),
  (scl [70,42,21], ⟨0, 0, [(21,1),(42,-1),(70,-1)]⟩),
  (scl [99,159,13,202], ⟨0, 0, [(13,1),(99,-2),(159,4),(202,-1)]⟩),
  (scl [95,159,21,13,202], ⟨0, 0, [(13,1),(21,-2),(95,2),(159,4),(202,-1)]⟩),
  (scl [127,97,159,21,13,202], ⟨0, 0, [(21,1),(97,1),(127,1),(159,-1)]⟩),
  (scl [98,160,159,21,13,202], ⟨0, 0, [(13,-6),(21,2),(98,2),(159,-4),(160,1),(202,1)]⟩),
  (scl [96,159,21,13,202], ⟨0, 0, [(13,-3),(21,2),(96,2),(159,-4),(202,1)]⟩),
  (scl [94,159,13,202], ⟨0, 0, [(13,-1),(94,2),(159,4),(202,-1)]⟩),
  (scl [101,160,159,13,202], ⟨0, 0, [(13,-4),(101,2),(159,-4),(160,1),(202,1)]⟩),
  (scl [127,100,159,13,202], ⟨0, 0, [(13,-3),(100,2),(127,2),(159,-4),(202,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [54,81,41,21,8], ⟨0, 0, [(8,-1),(21,1),(41,-1),(54,1),(81,1)]⟩),
  (scl [60,81,42,21,8], ⟨0, 0, [(8,-1),(21,2),(42,-1),(60,-1),(81,1)]⟩),
  (scl [54,81,42,21,8], ⟨0, 0, [(8,-2),(21,2),(42,-1),(54,1),(81,1)]⟩),
  (scl [68,2,17], ⟨0, 0, [(2,-1),(17,1),(68,1)]⟩),
  (scl [51,142,21], ⟨0, 0, [(21,1),(51,1),(142,-1)]⟩),
  (scl [125,33,21], ⟨0, 0, [(21,-1),(33,1),(125,-1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [98,37,23,21], ⟨0, 0, [(21,1),(23,-1),(37,-1),(98,1)]⟩),
  (scl [41,26,21], ⟨0, 0, [(26,-1),(41,1)]⟩),
  (scl [128,102,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [2,35,25,21], ⟨0, 0, [(2,-1),(21,1),(25,1),(35,-1)]⟩),
  (scl [51,28,21,8], ⟨0, 0, [(8,-1),(21,1),(28,-1),(51,1)]⟩),
  (scl [69,42,21], ⟨0, 0, [(21,1),(42,-1),(69,-1)]⟩),
  (scl [42,34,21,8], ⟨0, 0, [(8,-1),(21,1),(34,1),(42,-1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [3,42,34,21], ⟨0, 0, [(3,-1),(21,1),(34,1),(42,-1)]⟩),
  (scl [67,42,2], ⟨0, 0, [(2,-1),(42,1),(67,1)]⟩),
  (scl [61,142,2,-144], ⟨144, 1, [(2,1),(61,-1),(142,1)]⟩),
  (scl [61,142,41,2,37,-156], ⟨156, 1, [(2,2),(37,1),(41,2),(61,-3),(142,3)]⟩),
  (scl [61,142,2,37,-143], ⟨143, 1, [(2,2),(37,1),(61,-1),(142,1)]⟩),
  (scl [41,27,21], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [44,26,21], ⟨0, 0, [(21,1),(26,-1),(44,-1)]⟩),
  (scl [2,35,24,21], ⟨0, 0, [(2,-1),(21,1),(24,1),(35,-1)]⟩),
  (scl [70,41,2], ⟨0, 0, [(2,-1),(41,1),(70,1)]⟩),
  (scl [67,41,2,21], ⟨0, 0, [(2,-2),(21,1),(41,1),(67,1)]⟩),
  (scl [42,33,21,8], ⟨0, 0, [(8,-1),(21,1),(33,1),(42,-1)]⟩),
  (scl [51,44,21,9], ⟨0, 0, [(9,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [4,51,40,21], ⟨0, 0, [(4,-2),(21,1),(40,1),(51,1)]⟩),
  (scl [4,51,29,21], ⟨0, 0, [(4,-1),(21,1),(29,-1),(51,1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [51,21,190], ⟨0, 0, [(21,1),(51,1),(190,-1)]⟩),
  (scl [47,41,21,9], ⟨0, 0, [(9,-1),(21,1),(41,1),(47,-1)]⟩),
  (scl [75,61,51,17,9], ⟨0, 0, [(9,-1),(17,1),(51,-1),(61,-1),(75,1)]⟩),
  (scl [60,75,21,9], ⟨0, 0, [(9,-1),(21,1),(60,-1),(75,1)]⟩),
  (scl [47,28,21,17,9], ⟨0, 0, [(9,-1),(17,1),(21,1),(28,-1),(47,-1)]⟩),
  (scl [48,45,21,9], ⟨0, 0, [(9,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [126,47,17], ⟨0, 0, [(17,-1),(47,1),(126,1)]⟩),
  (scl [142,48,21], ⟨0, 0, [(21,1),(48,1),(142,-1)]⟩),
  (scl [48,44,21,14], ⟨0, 0, [(14,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [142,47,3,21,14,9], ⟨0, 0, [(3,-1),(9,1),(14,-1),(21,-1),(47,1),(142,1)]⟩),
  (scl [58,81,47,3,44,21,14,9], ⟨0, 0, [(3,-1),(21,1),(58,-1),(81,1)]⟩),
  (scl [80,58,47,3,21,14,9], ⟨0, 0, [(3,-1),(21,1),(58,-1),(80,1)]⟩),
  (scl [55,3,25,21], ⟨0, 0, [(3,-1),(21,1),(25,1),(55,-1)]⟩),
  (scl [51,31,21,14], ⟨0, 0, [(14,1),(21,-1),(31,1),(51,-1)]⟩),
  (scl [51,47,14], ⟨0, 0, [(14,-1),(47,1),(51,1)]⟩),
  (scl [51,45,21,14], ⟨0, 0, [(14,-1),(21,1),(45,-1),(51,1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [51,49,21,14], ⟨0, 0, [(14,-1),(21,1),(49,-1),(51,1)]⟩),
  (scl [48,31,21,8], ⟨0, 0, [(8,1),(21,-1),(31,1),(48,-1)]⟩),
  (scl [71,75,61,3,25,21], ⟨0, 0, [(3,-2),(21,1),(25,1),(71,1),(75,1)]⟩),
  (scl [45,26,21], ⟨0, 0, [(21,1),(26,-1),(45,-1)]⟩),
  (scl [42,34,21,9], ⟨0, 0, [(9,-1),(21,1),(34,1),(42,-1)]⟩),
  (scl [122,2,37,24,21,8], ⟨0, 0, [(8,1),(21,-1),(122,-1)]⟩),
  (scl [3,44,24], ⟨0, 0, [(3,-1),(24,1),(44,1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [49,36,21], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (scl [38,26,21], ⟨0, 0, [(21,1),(26,-1),(38,-1)]⟩),
  (scl [75,142,21], ⟨0, 0, [(21,1),(75,1),(142,-1)]⟩),
  (scl [99,2,17], ⟨0, 0, [(2,1),(17,-1),(99,-1)]⟩),
  (scl [2,33,21,123], ⟨0, 0, [(21,-1),(33,1),(123,-1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [124,142,2,33,21], ⟨0, 0, [(21,-1),(33,1),(124,-1)]⟩),
  (scl [122,2,33,21], ⟨0, 0, [(21,-1),(33,1),(122,-1)]⟩),
  (scl [121,2,33,21], ⟨0, 0, [(2,-1),(21,-1),(33,1),(121,1)]⟩),
  (scl [76,2,21], ⟨0, 0, [(2,-1),(21,1),(76,1)]⟩),
  (scl [75,65,37,24,21], ⟨0, 0, [(21,1),(24,-2),(37,-2),(65,1),(75,1)]⟩),
  (scl [70,75,37,24,21], ⟨0, 0, [(21,1),(24,-1),(37,-1),(70,-1),(75,1)]⟩),
  (scl [75,66,37,24], ⟨0, 0, [(24,-1),(37,-1),(66,1),(75,1)]⟩),
  (scl [37,26,21], ⟨0, 0, [(21,1),(26,-1),(37,-1)]⟩),
  (scl [47,44,25,21,190], ⟨0, 0, [(21,1),(25,1),(44,1),(47,-1),(190,-1)]⟩),
  (scl [5,40], ⟨0, 0, [(5,-1),(40,1)]⟩),
  (scl [21,6], ⟨0, 0, [(6,-1),(21,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [48,29,21,9], ⟨0, 0, [(9,-1),(21,1),(29,-1),(48,1)]⟩),
  (scl [43,30,21,9], ⟨0, 0, [(9,-1),(21,1),(30,-1),(43,1)]⟩),
  (scl [40,10], ⟨0, 0, [(10,-1),(40,1)]⟩),
  (scl [32,28,10], ⟨0, 0, [(10,-1),(32,1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [33,10], ⟨0, 0, [(10,-1),(33,1)]⟩),
  (scl [105,161,49,21,14,9], ⟨0, 0, [(9,-1),(21,1),(105,1)]⟩),
  (scl [104,81,141,28], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [66,48,17], ⟨0, 0, [(17,-1),(48,1),(66,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [51,54,47,2,33], ⟨0, 0, [(2,-1),(33,1),(47,1),(51,1),(54,-1)]⟩),
  (scl [62,68,47,38], ⟨0, 0, [(38,1),(47,1),(62,-1),(68,1)]⟩),
  (scl [4,33], ⟨0, 0, [(4,-1),(33,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [80,102], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [69,2,9], ⟨0, 0, [(2,1),(9,-1),(69,-1)]⟩),
  (scl [57,66,28,8], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [63,78,44,28,8], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  (scl [44,28,8,-13], ⟨13, 1, [(8,1),(28,1),(44,-1)]⟩),
  (scl [63,78,44,37], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [77,63,44,37], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [60,77,44,37], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [68,142,47], ⟨0, 0, [(47,1),(68,1),(142,-1)]⟩),
  (scl [57,47,3,9], ⟨0, 0, [(3,-1),(47,1),(57,1)]⟩),
  (scl [66,47,2,9], ⟨0, 0, [(2,1),(9,-1),(47,-1),(66,1)]⟩),
  (scl [67,47,2], ⟨0, 0, [(2,-1),(47,1),(67,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [46,10], ⟨0, 0, [(10,-1),(46,1)]⟩),
  (scl [78,3,10], ⟨0, 0, [(3,1),(10,-1),(78,-1)]⟩),
  (scl [78,2,10], ⟨0, 0, [(2,1),(10,-1),(78,-1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [74,51,14], ⟨0, 0, [(14,-1),(51,1),(74,1)]⟩),
  (scl [48,30,21,9], ⟨0, 0, [(9,-1),(21,1),(30,-1),(48,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  (scl [47,34,21,9], ⟨0, 0, [(9,-1),(21,1),(34,1),(47,-1)]⟩),
  (scl [49,28,9,-14], ⟨14, 1, [(9,1),(28,1),(49,-1)]⟩),
  (scl [4,32], ⟨0, 0, [(4,-1),(32,1)]⟩),
  (scl [2,37,184,-161], ⟨161, 2, [(2,-3),(37,3),(184,1)]⟩),
  (scl [92,142,2,37,183,-184], ⟨184, 1, [(2,-1),(37,-1),(92,2),(142,2),(183,2)]⟩),
  (scl [75,80,25,9], ⟨0, 0, [(75,1),(80,-1)]⟩),
  (scl [81,21,190], ⟨0, 0, [(21,1),(81,1),(190,-1)]⟩),
  (scl [81,163,21], ⟨0, 0, [(21,1),(81,1),(163,-1)]⟩),
  (scl [4,47,28,21,17], ⟨0, 0, [(4,-1),(17,1),(21,1),(28,-1),(47,-1)]⟩),
  (scl [62,104,47,44,21,17,8], ⟨0, 0, [(8,1),(21,-1),(62,1),(104,-1)]⟩),
  (scl [59,-2,44,8], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  (scl [104,55,47,44,21,17,8], ⟨0, 0, [(8,1),(17,1),(21,-1),(44,-1),(47,1),(55,-2),(104,-2)]⟩),
  (scl [104,159,47,44,21,17], ⟨0, 0, [(17,-1),(21,-4),(44,-1),(47,1),(104,-3),(159,2)]⟩),
  (scl [47,44,2,21,17,-143], ⟨143, 1, [(2,2),(17,1),(21,1),(44,1),(47,-1)]⟩),
  (scl [-61,44,2,24], ⟨61, 1, [(2,1),(24,-1),(44,-1)]⟩),
  (scl [70,47,2,37,21,-24], ⟨24, 1, [(2,1),(21,1),(37,-1),(47,-1),(70,-1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  (scl [-70,47,2,37,24,21], ⟨70, 1, [(2,1),(21,1),(24,-1),(37,-1),(47,-1)]⟩),
  (scl [105,49,44,22,21,17], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (scl [87,49,44,22,21,17], ⟨0, 0, [(21,1),(22,-1),(44,-1),(87,1)]⟩),
  (scl [93,49,44,22,17], ⟨0, 0, [(17,-1),(22,1),(93,-1)]⟩),
  (scl [126,49,44,21,17], ⟨0, 0, [(17,-1),(21,1),(126,1)]⟩),
  (scl [48,45,21,17], ⟨0, 0, [(17,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [48,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [120,141,32,21], ⟨0, 0, [(21,-1),(32,1),(120,-1)]⟩),
  (scl [119,141,143,142,32,21], ⟨0, 0, [(21,-1),(32,1),(119,-1)]⟩),
  (scl [118,141,2,32,21], ⟨0, 0, [(21,-1),(32,1),(118,-1)]⟩),
  (scl [117,2,32,21], ⟨0, 0, [(21,-1),(32,1),(117,-1)]⟩),
  (scl [116,2,32,21], ⟨0, 0, [(2,-1),(21,-1),(32,1),(116,1)]⟩),
  (scl [119,142,49,44,2,32,21,17], ⟨0, 0, [(21,-1),(32,1),(119,-1)]⟩),
  (scl [120,49,44,32,21,17], ⟨0, 0, [(21,-1),(32,1),(120,-1)]⟩),
  (scl [118,49,44,2,32,21,17], ⟨0, 0, [(2,1),(21,-1),(118,-1)]⟩),
  (scl [5,32], ⟨0, 0, [(5,-1),(32,1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  (scl [51,5,24,21], ⟨0, 0, [(5,-2),(21,1),(24,1),(51,1)]⟩),
  (scl [51,5,23,21], ⟨0, 0, [(5,-2),(21,1),(23,1),(51,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,163,21], ⟨0, 0, [(21,1),(80,1),(163,-1)]⟩),
  (scl [80,49,44,2,37,21,8,-146], ⟨146, 1, [(2,-1),(8,2),(21,2),(37,1),(44,-1),(49,-1),(80,2)]⟩),
  (scl [80,2,21,-28], ⟨28, 1, [(2,-1),(21,1),(80,1)]⟩),
  (scl [80,124,2,40,37,21,8], ⟨0, 0, [(8,1),(21,-1),(124,-1)]⟩),
  (scl [80,125,2,40,8], ⟨0, 0, [(2,-1),(40,1),(80,1),(125,-1)]⟩),
  (scl [80,126,2,40,37,21,8], ⟨0, 0, [(21,-1),(40,1),(126,-1)]⟩),
  (scl [80,122,2,40,37,21,8], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (scl [80,121,2,40,37,21,8], ⟨0, 0, [(2,-1),(21,-1),(40,1),(121,1)]⟩),
  (scl [80,40,8,123], ⟨0, 0, [(8,-1),(40,1),(80,1),(123,-1)]⟩),
  (scl [142,47,41,2,38,21,8], ⟨0, 0, [(21,1),(38,1),(41,1),(47,-1),(142,-1)]⟩),
  (scl [142,47,41,2,33,21,8,-143], ⟨143, 1, [(2,1),(8,1),(21,1),(33,-1),(41,1),(47,-1),(142,1)]⟩),
  (scl [80,37,28,21,190], ⟨0, 0, [(21,1),(80,1),(190,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩)
]
noncomputable def conflictTableC49 : List (Clause × Conflict) := [
  (scl [41,10], ⟨0, 0, [(10,-1),(41,1)]⟩),
  (scl [51,37,28,21,-23], ⟨23, 1, [(21,1),(28,-1),(37,-1),(51,1)]⟩),
  (scl [51,49,44,34,21], ⟨0, 0, [(21,1),(34,-1),(44,-1),(49,-1),(51,1)]⟩),
  (scl [40,34], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [80,57,161,14], ⟨0, 0, [(57,1),(80,-1)]⟩),
  (scl [75,62,161,49,21,14], ⟨0, 0, [(14,-1),(21,1),(49,-1),(62,-1),(75,1)]⟩),
  (scl [60,75,21,14], ⟨0, 0, [(14,-1),(21,1),(60,-1),(75,1)]⟩),
  (scl [75,55,14], ⟨0, 0, [(14,-1),(55,1),(75,1)]⟩),
  (scl [75,57,47,21,14], ⟨0, 0, [(21,1),(47,-1),(57,1),(75,-1)]⟩),
  (scl [62,47,44,37,21,14,8,183], ⟨0, 0, [(8,1),(14,1),(21,1),(47,-1),(62,1),(183,-1)]⟩),
  (scl [75,62,47,44,37,21,14], ⟨0, 0, [(14,-1),(21,-1),(47,2),(62,-1),(75,1)]⟩),
  (scl [55,47,44,37,21,14,8,183], ⟨0, 0, [(8,1),(14,1),(21,1),(55,-1),(183,-1)]⟩),
  (scl [55,161,44,21,14,8,183], ⟨0, 0, [(8,2),(14,1),(21,2),(44,-3),(55,-2),(161,1),(183,-2)]⟩),
  (scl [67,55,161,37], ⟨0, 0, [(37,3),(55,1),(67,1),(161,-1)]⟩),
  (scl [70,55,161,37,21], ⟨0, 0, [(21,1),(55,-1),(70,-1)]⟩),
  (scl [120,161,37,21], ⟨0, 0, [(21,1),(37,1),(120,1),(161,-1)]⟩)
]
noncomputable def conflictTableC50 : List (Clause × Conflict) := [
  (scl [-47,25,21,9], ⟨47, 1, [(9,-1),(21,1),(25,1)]⟩),
  (scl [25,14,-28], ⟨28, 1, [(14,1),(25,-1)]⟩),
  (scl [118,37,21,185], ⟨0, 0, [(21,-4),(37,-3),(118,-4),(185,1)]⟩),
  (scl [117,161,37,21,185], ⟨0, 0, [(21,-3),(117,-3),(161,-1),(185,1)]⟩),
  (scl [116,161,37,21,185], ⟨0, 0, [(21,-3),(116,3),(161,-4),(185,1)]⟩),
  (scl [124,162,21,183], ⟨0, 0, [(21,-2),(124,-2),(162,-1),(183,2)]⟩),
  (scl [125,21,183,185], ⟨0, 0, [(21,4),(125,4),(183,-4),(185,1)]⟩),
  (scl [121,21,183], ⟨0, 0, [(21,-1),(121,1)]⟩),
  (scl [161,21,123,183], ⟨0, 0, [(21,-5),(123,-5),(161,-1),(183,3)]⟩),
  (scl [126,161,37,21,183,185], ⟨0, 0, [(21,3),(126,3),(161,-1),(183,-3),(185,1)]⟩),
  (scl [119,161,142,37,21,185], ⟨0, 0, [(21,3),(37,3),(119,3),(142,3),(161,-2),(185,-1)]⟩),
  (scl [73,48,21], ⟨0, 0, [(48,1),(73,1)]⟩),
  (scl [48,45,21,14], ⟨0, 0, [(14,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [48,42,14], ⟨0, 0, [(14,-1),(42,1),(48,1)]⟩),
  (scl [48,3,28,21], ⟨0, 0, [(3,-1),(21,1),(28,-1),(48,1)]⟩),
  (scl [4,48,28,21], ⟨0, 0, [(4,-1),(21,1),(28,-1),(48,1)]⟩)
]
noncomputable def conflictTableC51 : List (Clause × Conflict) := [
  (scl [51,10,-26], ⟨26, 1, [(10,1),(51,-1)]⟩),
  (scl [48,35,14], ⟨0, 0, [(14,-1),(35,1),(48,1)]⟩),
  (scl [165,161,47,-206], ⟨206, 3, [(47,3),(161,1),(165,1)]⟩),
  (scl [81,103,161,28], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [104,81,161,28], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [81,102,161,28], ⟨0, 0, [(81,1),(102,1),(161,-1)]⟩),
  (scl [146,142,8,-17], ⟨17, 1, [(8,-1),(142,-1),(146,1)]⟩),
  (scl [51,47,41,38], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [51,42,14], ⟨0, 0, [(14,-1),(42,1),(51,1)]⟩),
  (scl [-3,162,161,44,9], ⟨3, 3, [(9,3),(44,3),(161,-2),(162,1)]⟩),
  (scl [71,163,44,28,9,-165], ⟨165, 1, [(9,3),(28,2),(44,-1),(71,1),(163,2)]⟩),
  (scl [52,44,28,9], ⟨0, 0, [(9,-1),(52,1)]⟩),
  (scl [71,3,-9], ⟨9, 1, [(3,1),(71,-1)]⟩),
  (scl [5,25], ⟨0, 0, [(5,-1),(25,1)]⟩),
  (scl [32,24], ⟨0, 0, [(24,-1),(32,1)]⟩)
]
noncomputable def conflictTableC52 : List (Clause × Conflict) := [
  (scl [74,80,14], ⟨0, 0, [(14,-1),(74,1),(80,1)]⟩),
  (scl [142,3,45,38,14,9,-184], ⟨184, 1, [(3,2),(9,1),(14,1),(38,1),(45,1),(142,1)]⟩),
  (scl [49,48], ⟨0, 0, [(48,1),(49,-1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [48,35,9], ⟨0, 0, [(9,-1),(35,1),(48,1)]⟩),
  (scl [-56,2,26], ⟨56, 1, [(2,1),(26,-1)]⟩),
  (scl [47,26,9], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [3,9,-29,183], ⟨29, 1, [(3,-1),(9,-1),(183,1)]⟩),
  (scl [92,3,38,9,-183], ⟨183, 1, [(3,1),(9,1),(38,1),(92,-1)]⟩),
  (scl [4,38,-163], ⟨163, 1, [(4,1),(38,1)]⟩),
  (scl [71,-3,9], ⟨3, 1, [(9,1),(71,1)]⟩),
  (scl [64,2,38,8], ⟨0, 0, [(8,-1),(38,1),(64,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [65,14], ⟨0, 0, [(14,-1),(65,1)]⟩),
  (scl [62,78,161,49,14], ⟨0, 0, [(14,1),(49,3),(62,2),(78,-2),(161,-1)]⟩)
]
noncomputable def conflictTableC53 : List (Clause × Conflict) := [
  (scl [80,56,14], ⟨0, 0, [(56,1),(80,-1)]⟩),
  (scl [61,78,3,30,14,9,-209], ⟨209, 1, [(3,1),(9,2),(14,1),(30,3),(61,1),(78,1)]⟩),
  (scl [30,9,-127], ⟨127, 1, [(9,1),(30,1)]⟩),
  (scl [142,35,21,14], ⟨0, 0, [(14,1),(21,1),(35,-1),(142,-1)]⟩),
  (scl [81,142,21,186], ⟨0, 0, [(21,1),(81,1),(142,-1)]⟩),
  (scl [142,3,43,21,9], ⟨0, 0, [(21,1),(43,1),(142,-1)]⟩),
  (scl [104,3,21], ⟨0, 0, [(3,-1),(21,1),(104,1)]⟩),
  (scl [105,142,38,21,183], ⟨0, 0, [(21,1),(105,1),(142,1),(183,-1)]⟩),
  (scl [81,142,3,42,38,21,14,183], ⟨0, 0, [(21,1),(81,1),(142,-1)]⟩),
  (scl [71,98,144,21,14], ⟨0, 0, [(14,1),(21,1),(71,1),(98,1),(144,-1)]⟩),
  (scl [71,96,144,142,2,38,21,14], ⟨0, 0, [(2,1),(14,-1),(21,-1),(71,-1),(96,-1),(142,1)]⟩),
  (scl [71,97,144,142,2,38,21,14], ⟨0, 0, [(2,-1),(21,1),(97,1)]⟩),
  (scl [60,127,14], ⟨0, 0, [(14,-1),(60,-1),(127,1)]⟩),
  (scl [71,77,61,127,14], ⟨0, 0, [(14,-1),(77,-1),(127,1)]⟩),
  (scl [71,73,127,14], ⟨0, 0, [(14,-2),(73,1),(127,1)]⟩),
  (scl [71,75,61,127,81,21,14], ⟨0, 0, [(14,-1),(21,1),(71,-1),(81,1)]⟩)
]
noncomputable def conflictTableC54 : List (Clause × Conflict) := [
  (scl [127,81,21,209], ⟨0, 0, [(21,1),(81,1),(127,3),(209,-1)]⟩),
  (scl [77,142,17], ⟨0, 0, [(17,-1),(77,-1),(142,1)]⟩),
  (scl [73,142,17], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [51,28,21,9], ⟨0, 0, [(9,-1),(21,1),(28,-1),(51,1)]⟩),
  (scl [51,38,21,9], ⟨0, 0, [(9,-1),(21,1),(38,-1),(51,1)]⟩),
  (scl [43,38,28,21,17,9], ⟨0, 0, [(9,-1),(17,-1),(21,2),(28,-1),(38,-1),(43,2)]⟩),
  (scl [42,38,28,21,17,9], ⟨0, 0, [(9,-1),(17,1),(21,1),(28,-1),(42,-1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48,conflictTableC49,conflictTableC50,conflictTableC51,conflictTableC52,conflictTableC53,conflictTableC54].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-11],[249,251]),
  (scl [-15],[249,253]),
  (scl [-18],[249,254]),
  (scl [-20],[249,255]),
  (scl [227],[1124,247,11]),
  (scl [-47,-41,-13],[249,259]),
  (scl [-35,-25,-8],[249,267]),
  (scl [-39,-26],[249,269]),
  (scl [-35,-31],[249,273]),
  (scl [-47,-25,-13],[249,282]),
  (scl [-50],[249,283]),
  (scl [-51,-31,-17,-8],[249,285]),
  (scl [-51,-37,-8],[249,286]),
  (scl [-51,-44,-17],[249,287]),
  (scl [-42,-39],[249,468]),
  (scl [-45,-35],[249,472]),
  (scl [-47,-45],[249,473]),
  (scl [-47,-39],[249,475]),
  (scl [-47,-41,-33,-29],[249,478]),
  (scl [-49,-42],[249,480]),
  (scl [-49,-35],[249,481]),
  (scl [-73,-47],[249,484]),
  (scl [-77,-47],[249,485]),
  (scl [-54,-68,-37],[249,487]),
  (scl [-51,-102,-22],[249,497]),
  (scl [-51,-103,-22],[249,498]),
  (scl [-60,-81,-41],[249,501]),
  (scl [-80,-127],[249,502])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-51,-37,-14],[249,508]),
  (scl [-51,-37,-13],[249,509]),
  (scl [-51,-44,-13],[249,510]),
  (scl [-61,-51,-69,-13],[249,529]),
  (scl [-51,-3,-28],[249,531]),
  (scl [-51,-2,-23,-13],[249,533]),
  (scl [-51,-39,-17],[249,535]),
  (scl [-81,-2],[249,537]),
  (scl [-98,-17,-13,-8],[249,546]),
  (scl [-105,-8],[249,547]),
  (scl [-3,-42,-25],[249,554]),
  (scl [-42,-31],[249,556]),
  (scl [-62,-13],[244,581]),
  (scl [-44,-35],[249,609]),
  (scl [-44,-36],[249,610]),
  (scl [-141,-48],[249,611]),
  (scl [-43,-37,-13],[249,613]),
  (scl [-43,-39,-13],[249,615]),
  (scl [-72,-85,-22],[249,616]),
  (scl [-72,-84,-22],[249,618]),
  (scl [-72,-86,-22],[249,619]),
  (scl [-47,-44,-13,-8,101],[249,620]),
  (scl [-141,-142,-23,-17,175],[249,638]),
  (scl [-104,-142,-22],[249,639]),
  (scl [-81,-142,-37,-17,-13],[1124,640]),
  (scl [-90,-55,-141,-37,-22,-17,-13],[249,642]),
  (scl [-88,-55,-141,-37,-22,-17,-13],[249,643]),
  (scl [-82,-55,-141,-37,-22,-17,-13],[249,644])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-100,-55,-141,-37,-23,-13],[249,646]),
  (scl [-60,-97,-141,-37,-23,-13],[249,647]),
  (scl [-60,-96,-37,-23,-13],[249,649]),
  (scl [-104,-128,-141,-37,-8],[249,654]),
  (scl [-128,-103,-141,-37,-8],[249,655]),
  (scl [-49,-41],[248,742]),
  (scl [-61,-127,-68,-45,-13],[249,759]),
  (scl [-57,-127,-65],[249,760]),
  (scl [-61,-67,-45,-13],[249,761]),
  (scl [-66,-49,-3,-13],[249,781]),
  (scl [-68,-142,-49,-3,-44,-13],[249,782]),
  (scl [-67,-49,-3,-13],[249,783]),
  (scl [-51,-30,-13],[249,784]),
  (scl [-75,-49,-2],[249,785]),
  (scl [-74,-34,-13],[249,786]),
  (scl [-66,-142,-2,-34,-8,141],[249,787]),
  (scl [-68,-142,-2,-34,-8],[249,788]),
  (scl [-72,-109,-142,-2,-34,-24,-8],[249,789]),
  (scl [-72,-107,-142,-2,-34,-24,-8],[249,790]),
  (scl [-72,-108,-142,-2,-34,-24,-8],[249,791]),
  (scl [-72,-111,-142,-2,-34,-24,-8],[249,792]),
  (scl [-72,-85,-142,-2,-34,-8],[249,793]),
  (scl [-63,-66,-44,-13],[249,794]),
  (scl [-60,-66],[249,795]),
  (scl [-63,-68,-13],[249,796]),
  (scl [-80,-58,-28,-8],[249,797]),
  (scl [-79],[249,798]),
  (scl [-70,-58,-81,-34,-28,-8],[249,799])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-71,-75,-34,-13],[249,800]),
  (scl [-72,-75,-102,-34,-13,-8],[249,801]),
  (scl [-72,-75,-104,-34,-28,-13,-8],[249,802]),
  (scl [-72,-75,-103,-34,-13,-8],[249,803]),
  (scl [-70,-75,-13],[249,804]),
  (scl [-70,-142,-8,155],[249,806]),
  (scl [-60,-67,-8],[249,808]),
  (scl [-61,-67,-34,-13],[249,809]),
  (scl [-63,-127,-66],[249,810]),
  (scl [-68,-78],[249,813]),
  (scl [74,-156,-141,-142,-2,-13],[249,819]),
  (scl [-175,-141,-142,-28,-13],[249,247,820]),
  (scl [-98,-141,-142,-28,-13,-202],[249,822]),
  (scl [-96,-141,-142,-28,-13,-202],[249,823]),
  (scl [-97,-141,-142,-28,-13,-202],[249,825]),
  (scl [-71,-57,-141,-46,-37],[249,826]),
  (scl [-60,-74,-13],[249,827]),
  (scl [-60,-80,-141,-46,-13],[249,828]),
  (scl [-74,-142,-46],[249,829]),
  (scl [-141,-143,-46,-13,201],[249,830]),
  (scl [-97,-146,-142,-2,-13],[249,832]),
  (scl [-54,-47,-13],[249,834]),
  (scl [-60,-80,-141,-47,-13],[249,835]),
  (scl [-60,-71,-47],[249,836]),
  (scl [-65,-47,-13],[249,837]),
  (scl [-74,-61,-65,-46,-13],[249,841]),
  (scl [-54,-127,-68,-13],[249,843]),
  (scl [-61,-127,-68,-46,-13],[249,844])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-54,-67,-13],[249,845]),
  (scl [-54,-66,-13],[249,846]),
  (scl [-127,-67,-159,-46,-13,-8],[249,848]),
  (scl [-127,-66,-159,-46,-13,-8],[249,849]),
  (scl [-75,-127,-65,-159,-46,-13,-8],[249,851]),
  (scl [-74,-127,-160,-46],[249,853]),
  (scl [-75,-127,-160,-46],[249,854]),
  (scl [-2,-35,-30,-17,-13,-8,179],[249,856]),
  (scl [-2,-30,-17,-13,-8,201],[249,857]),
  (scl [-2,-35,-30,-17,-13,-8,177],[249,858]),
  (scl [-35,-30,-17,-13,-8,180],[249,860]),
  (scl [-61,-67,-3,-30,-17,-13],[249,861]),
  (scl [-3,-35,-28,-17],[249,862]),
  (scl [-61,-127,-68,-41,-13],[249,863]),
  (scl [-65,-42],[249,864]),
  (scl [-70,-42],[249,865]),
  (scl [-95,-159,-13,-202],[249,867]),
  (scl [-127,-97,-159,-13,-202],[249,868]),
  (scl [-98,-160,-159,-13,-202],[249,869]),
  (scl [-96,-159,-13,-202],[249,870]),
  (scl [-54,-81,-41,-8],[249,874]),
  (scl [-60,-81,-42,-8],[249,875]),
  (scl [-54,-81,-42,-8],[249,876]),
  (scl [-51,-142],[249,878]),
  (scl [-125,-33],[249,879]),
  (scl [-74,-49],[249,880]),
  (scl [-95,99],[249,881]),
  (scl [-127,51],[249,882])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-98,-37,-23],[249,883]),
  (scl [-41,-26],[249,884]),
  (scl [-128,-102],[249,885]),
  (scl [-2,-35,-25],[249,886]),
  (scl [-51,-28,-8],[249,887]),
  (scl [-69,-42],[249,888]),
  (scl [-42,-34,-8],[249,889]),
  (scl [-3,-42,-34],[249,890]),
  (scl [-41,-27],[249,895]),
  (scl [-44,-27],[249,897]),
  (scl [-44,-26],[249,898]),
  (scl [-2,-35,-24],[249,899]),
  (scl [-67,-41,-2],[249,901]),
  (scl [-42,-33,-8],[249,902]),
  (scl [-51,-44,-9],[249,903]),
  (scl [-4,-51,-40],[249,904]),
  (scl [-4,-51,-29],[249,905]),
  (scl [-51,-190],[249,906]),
  (scl [-47,-41,-9],[249,907]),
  (scl [-60,-75,-9],[249,909]),
  (scl [-47,-28,-17,-9],[249,910]),
  (scl [-48,-45,-9],[249,911]),
  (scl [-142,-48],[249,913]),
  (scl [-48,-44,-14],[249,914]),
  (scl [-142,-47,-3,-14,-9],[249,915]),
  (scl [-58,-81,-47,-3,-44,-14,-9],[249,916]),
  (scl [-80,-58,-47,-3,-14,-9],[249,917]),
  (scl [-55,-3,-25],[249,918])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-51,-31,-14],[249,919]),
  (scl [-51,-45,-14],[249,921]),
  (scl [-51,-49,-14],[249,922]),
  (scl [-48,-31,-8],[249,923]),
  (scl [-71,-75,-61,-3,-25],[249,924]),
  (scl [-45,-26],[249,925]),
  (scl [-42,-34,-9],[249,926]),
  (scl [-122,-2,-37,-24,-8],[249,927]),
  (scl [-49,-36],[249,931]),
  (scl [-49,-27],[249,932]),
  (scl [-49,-26],[249,933]),
  (scl [-38,-26],[249,934]),
  (scl [-75,-142],[249,935]),
  (scl [-2,-33,-123],[249,937]),
  (scl [-124,-142,-2,-33],[249,938]),
  (scl [-122,-2,-33],[249,939]),
  (scl [-121,-2,-33],[249,940]),
  (scl [-76,-2],[249,941]),
  (scl [-75,-65,-37,-24],[249,942]),
  (scl [-70,-75,-37,-24],[249,943]),
  (scl [-37,-26],[249,945]),
  (scl [-47,-44,-25,-190],[249,946]),
  (scl [-6],[249,948]),
  (scl [-48,-29,-9],[249,950]),
  (scl [-43,-30,-9],[249,951]),
  (scl [-105,-161,-49,-14,-9],[249,955]),
  (scl [-48,-30,-9],[249,984]),
  (scl [-47,-34,-9],[249,986])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-81,-190],[249,992]),
  (scl [-81,-163],[249,993]),
  (scl [-4,-47,-28,-17],[249,994]),
  (scl [-62,-104,-47,-44,-17,-8],[249,995]),
  (scl [-104,-55,-47,-44,-17,-8],[249,997]),
  (scl [-104,-159,-47,-44,-17],[249,998]),
  (scl [-47,-44,-2,-17,143],[249,999]),
  (scl [-70,-47,-2,-37,24],[249,1001]),
  (scl [70,-47,-2,-37,-24],[249,1002]),
  (scl [-105,-49,-44,-22,-17],[249,1003]),
  (scl [-87,-49,-44,-22,-17],[249,1004]),
  (scl [-126,-49,-44,-17],[249,1006]),
  (scl [-48,-45,-17],[249,1007]),
  (scl [-48,-44,-17],[249,1008]),
  (scl [-120,-141,-32],[249,1009]),
  (scl [-119,-141,-143,-142,-32],[249,1010]),
  (scl [-118,-141,-2,-32],[249,1011]),
  (scl [-117,-2,-32],[249,1012]),
  (scl [-116,-2,-32],[249,1013]),
  (scl [-119,-142,-49,-44,-2,-32,-17],[249,1014]),
  (scl [-120,-49,-44,-32,-17],[249,1015]),
  (scl [-118,-49,-44,-2,-32,-17],[249,1016]),
  (scl [-51,-5,-24],[249,1018]),
  (scl [-51,-5,-23],[249,1019]),
  (scl [-80,-163],[249,1021]),
  (scl [-80,-49,-44,-2,-37,-8,146],[249,1022]),
  (scl [-80,-2,28],[249,1023]),
  (scl [-80,-124,-2,-40,-37,-8],[249,1024])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-80,-126,-2,-40,-37,-8],[249,1026]),
  (scl [-80,-122,-2,-40,-37,-8],[249,1027]),
  (scl [-80,-121,-2,-40,-37,-8],[249,1028]),
  (scl [-142,-47,-41,-2,-38,-8],[249,1030]),
  (scl [-142,-47,-41,-2,-33,-8,143],[249,1031]),
  (scl [-80,-37,-28,-190],[249,1032]),
  (scl [-51,-37,-28,23],[249,1035]),
  (scl [-51,-49,-44,-34],[249,1036]),
  (scl [-75,-62,-161,-49,-14],[249,1039]),
  (scl [-60,-75,-14],[249,1040]),
  (scl [-75,-57,-47,-14],[249,1042]),
  (scl [-62,-47,-44,-37,-14,-8,-183],[249,1043]),
  (scl [-75,-62,-47,-44,-37,-14],[249,1044]),
  (scl [-55,-47,-44,-37,-14,-8,-183],[249,1045]),
  (scl [-55,-161,-44,-14,-8,-183],[249,1046]),
  (scl [-70,-55,-161,-37],[249,1048]),
  (scl [-120,-161,-37],[249,1049]),
  (scl [47,-25,-9],[249,1050]),
  (scl [-118,-37,-185],[249,1052]),
  (scl [-117,-161,-37,-185],[249,1053]),
  (scl [-116,-161,-37,-185],[249,1054]),
  (scl [-124,-162,-183],[249,1055]),
  (scl [-125,-183,-185],[249,1056]),
  (scl [-121,-183],[249,1057]),
  (scl [-161,-123,-183],[249,1058]),
  (scl [-126,-161,-37,-183,-185],[249,1059]),
  (scl [-119,-161,-142,-37,-185],[249,1060]),
  (scl [-73,-48],[249,1061])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-48,-45,-14],[249,1062]),
  (scl [-48,-3,-28],[249,1064]),
  (scl [-4,-48,-28],[249,1065]),
  (scl [-142,-35,-14],[249,1101]),
  (scl [-81,-142,-186],[249,1102]),
  (scl [-142,-3,-43,-9],[249,1103]),
  (scl [-104,-3],[249,1104]),
  (scl [-105,-142,-38,-183],[249,1105]),
  (scl [-81,-142,-3,-42,-38,-14,-183],[249,1106]),
  (scl [-71,-98,-144,-14],[249,1107]),
  (scl [-71,-96,-144,-142,-2,-38,-14],[249,1108]),
  (scl [-71,-97,-144,-142,-2,-38,-14],[249,1109]),
  (scl [-71,-75,-61,-127,-81,-14],[249,1113]),
  (scl [-127,-81,-209],[249,1114]),
  (scl [-51,-28,-9],[249,1117]),
  (scl [-51,-38,-9],[249,1118]),
  (scl [-43,-38,-28,-17,-9],[249,1119]),
  (scl [-42,-38,-28,-17,-9],[249,1120]),
  (scl [-17,232,-51],[292,290,532,679,15,1140]),
  (scl [-49,231,225,-51],[1122,246,608,462,1140,1182,1291,9,277,1151,14]),
  (scl [-40,225],[1122,246,277,436,9]),
  (scl [-41,49,225,232,48],[1122,246,506,605,9,15,1126]),
  (scl [-14,49,232,-51],[292,507,920,15]),
  (scl [-45,49,232,48],[1137,606,15]),
  (scl [-34,-28,-61,-17,-8,-13],[337,681,1210,335,334,331,332,333,1]),
  (scl [-80,-2,-17,-8,-13,232],[412,290,817,1343,957,337,681,1210,1397,491,526,685,15,660]),
  (scl [-28,34,230,-2,-17,-8,38,-13],[491,549,263,291,513,447,1272,13]),
  (scl [-35,44,231,45,41,-13,40],[471,612,14])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-81,72,71,70,-44,-34,235,-17,64],[378,716,357,815,400,18]),
  (scl [-34,231,236,235,237,2,45,-17,-8,-13,40],[1203,336,579,278,1161,534,311,347,490,1191,1267,694,483,488,14,338,996,512,511,576,582,562,580,565,586,1401,20,622,771,19]),
  (scl [-8,237,231,223,-14,232,40],[1311,244,1203,507,506,458,409,410,7,1156,412,20,1343,1098,337,401,738,1087,1283,1396,15,694,474,14]),
  (scl [-2,-9,237,236,231,-14,40],[1203,506,1156,1306,431,20,1343,1082,392,429,753,1301,380,383,466,1140,488,19,14,390]),
  (scl [-163,237],[1203,1318,1341,20]),
  (scl [-49,37,231,230,41,32,33,34,40],[462,466,1140,1141,721,1297,14,13,386]),
  (scl [-44,37,230,32,33,34],[386,437,1162,1163,13]),
  (scl [-39,25,30,-9,229,-14],[753,384,373,372,1128,272,308,465,12]),
  (scl [-35,49,-14,232],[507,476,1067,15]),
  (scl [-36,45,44,231,41,40],[364,470,14]),
  (scl [-29,49,-3,-9,-14,232],[507,691,1312,1285,15]),
  (scl [48,44,49,231,46,41,232,40],[1396,15,260,474,14]),
  (scl [32,33,37,-17,231,232,230],[490,290,279,278,1406,1407,1412,463,680,1329,14]),
  (scl [-32,10,224],[1121,245,362,376,8]),
  (scl [-33,10,40,41,231,224],[1121,245,257,449,715,958,8,694,1274,969,673,14]),
  (scl [-9,-34,-17,232,231],[290,279,278,729,1295,1316,15,463,1329,1330,14]),
  (scl [-2,24,28,229,25,-37],[1309,598,455,444,258,453,454,12]),
  (scl [-60,-72,93,87,92,-22,238,83,-141,-13,-17,-37],[1169,1168,617,1167,641,650,651,652,21]),
  (scl [-81,-22,238,235,234,-44,-13,-17,-37],[512,641,491,347,1005,1327,489,522,1161,534,751,350,351,349,1173,358,756,514,519,576,580,1401,305,1167,617,1168,1169,1418,17,1174,1175,1176,21]),
  (scl [-22,238,236,235,234,-44,-13,240,237,-17,-37],[1203,512,491,347,488,1191,355,1326,1419,20,622,964,965,771,23,19,1172,579,519]),
  (scl [-61,-23,-44,-13,-17,-37],[512,519,518,520,521,1171,517,2]),
  (scl [-80,78,236,-141,73,-13,-34],[347,488,1191,622,771,19]),
  (scl [-55,101,99,94,-23,239,-141,-13,-37],[1259,1261,645,1177,814,22]),
  (scl [236,237,-13,-8,-17,231,-37,-233],[244,1311,1125,1203,409,709,410,491,278,279,1309,694,369,673,1267,14,338,1397,412,7,579,969,342,355,1158,1402,1422,110,20,402,403,956,23]),
  (scl [237,-13,-8,-17,231,-37,-233],[244,1311,1125,1203,278,279,1309,694,369,673,491,1267,14,338,1397,412,996,576,580,1161,969,342,582,341,562,565,586,409,709,410,7,564,312,751,350,351,349,1424,106,108,1401,20,636,817,653,967,1199,17]),
  (scl [-57,235,71,70,72,-13,-44,65],[378,312,302,306,583,18]),
  (scl [-128,240,-141,-8,-37],[1158,1180,1181,1263,23]),
  (scl [-13,-8,-17,231,-37,-233],[1311,244,1125,278,279,1309,694,369,673,491,1267,14,969,312,410,409,751,350,716,709,351,349,1161,355,347,1191,342,338,488,341,582,1397,562,412,579,564,565,7,996,586,576,580,1425,112,107,109,111,1401,818,344,1426,1427,588,17,405,523,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-56,237,-34,-17],[1203,756,812,20,817]),
  (scl [81,62,59,61,63,237,236,234,77,73,74,-24,-8,-17,-37],[1203,491,1429,751,350,351,349,20,818,622,817,344,1200,944,17,19,663,415]),
  (scl [62,61,63,240,237,236,234,-47,-44,-8,-17,-37],[412,996,491,1429,1143,1142,482,969,1158,751,350,351,349,1430,358,402,403,23,1322,1321,564,17]),
  (scl [-225,-81,237,-223,-233,-17,-37],[1125,1121,245,1156,491,369,290,281,279,278,1309,58,59,30,62,63,64,66,1416,8,1158,673,1267,694,1428,402,403,336,14,492,23,312,1330,15,1320,1431,304,305,1094,1401]),
  (scl [231,-81,237,-223,-233,-17,-37],[246,1122,1121,245,1125,280,1432,9,1173,514,576,580,491,347,1140,462,1165,1161,534,261,815,358,357,1429,751,369,350,716,281,279,278,1309,598,455,444,351,349,258,1428,14,8,515,378,400,512,519,48,42,43,44,46,47,35,516,18,1420,305,12,572,574,1261,614,1259,1423,17,1179,1178,648,22]),
  (scl [-44,-8,235,-13,-81,-17,-37],[1173,514,576,580,1161,534,491,512,338,1401,341,582,586,562,565]),
  (scl [-81,237,-223,-233,-17,-37],[1122,246,1125,1121,245,491,369,281,280,1309,598,455,444,258,1432,9,261,1433,97,38,90,8,262,264,1434,346,697,331,12]),
  (scl [-231,81,-223,-233,-17,-37],[1125,1203,1122,246,1121,245,491,281,280,96,98,99,38,58,20,9,622,623,817,261,355,347,811,8,488,19,1398,579,336]),
  (scl [-8,81,-223,-233,-17,-37],[1122,246,1125,1203,1436,491,369,290,280,279,278,1309,1158,673,1267,694,1428,14,9,492,970,1330,969,59,62,64,65,66,15,20,482,1142,1143,817,964,965,1343,635,23,336,996,1320,1430]),
  (scl [-225,8,231,-223,-233,-34,-17],[1125,1121,245,281,59,30,1416,8]),
  (scl [81,-223,-233,-17,-37],[1122,246,1121,245,1125,1203,491,369,281,280,279,278,1309,598,455,444,258,1436,1437,1438,9,261,355,1165,347,8,462,1140,45,48,42,43,44,46,35,14,20,1420,512,515,1422,516,579,12,1421]),
  (scl [-223,-233,-17,-37],[1125,1122,246,1121,245,491,281,280,1439,1435,45,65,99,100,9,1416,1428,8]),
  (scl [-81,-233,-17,-37],[1311,244,1121,245,1122,246,1125,1440,369,709,290,281,280,279,278,1309,598,455,444,258,1156,1317,1318,551,7,410,418,459,460,527,687,461,8,9,492,121,125,126,12,1412,1375]),
  (scl [-28,-44,-47,3,13,223,-17,-37],[1311,244,709,1319,7,429,743,681,892,1324,1000]),
  (scl [-224,13,231,-233,-17,-37],[246,1122,1125,1203,1311,244,492,280,9,1441,1440,369,709,290,279,278,1309,598,455,444,258,121,129,126,1405,20,551,817,957,15,1412,1442,1343,7,459,460,687,12]),
  (scl [13,8,231,-233,-17,-37],[1122,246,1121,245,1125,1203,1311,244,1441,1440,491,369,709,281,280,1309,598,455,444,258,9,1443,8,372,373,384,418,1416,196,197,198,181,1405,20,12,551,622,623,7,429,430,1301,1115,1116,19,718,990,989,432,1361,1371,1363,1364,1365,25]),
  (scl [-3,28,-224,-13,-233,-17,-37],[1125,516,369,1309,598,455,444,258,536,548,551,12,1405,152]),
  (scl [-13,231,-233,-17,-37],[1121,245,1311,244,1203,1125,1441,1440,491,369,709,281,279,278,261,527,1165,347,1428,8,462,1140,14,515,516,1445,7,1343,1417,20,152]),
  (scl [231,-233,-17,-37],[1122,246,1311,244,1203,1125,1441,1440,491,369,709,290,280,279,278,1309,1446,9,492,1444,409,410,673,1267,694,7,14,1330,969,970,1343,528,20,1325,197,15]),
  (scl [13,-233,-17,-37],[1122,246,1125,1203,1121,245,1311,244,1447,1441,1440,491,709,290,281,280,9,492,125,194,195,191,1405,20,551,622,623,817,957,15,1142,1143,1316,8,410,7,707,768,19]),
  (scl [28,-2,-13,-231,81,-233,25,-37],[1203,1125,454,453,1309,598,455,444,258,516,1343,12,20,238]),
  (scl [-8,-28,-2,-13,-34,-17],[412,1397]),
  (scl [-2,-233,-17,-37],[1121,245,1125,491,1448,347,488,1191,355,261,1447,1441,369,281,1306,1190,1449,429,1450,8,515,159,577,19,579]),
  (scl [-233,-17,-37],[1311,244,1121,245,1125,709,281,1440,1447,1448,261,527,1451,7,409,551,8,1405,160]),
  (scl [-17,-37],[1131,1122,246,1121,245,1125,1203,1311,244,1309,598,455,444,258,280,281,709,369,491,1452,16,294,1133,1150,679,1391,9,1295,1268,8,29,127,120,20,1156,7,459,460,687,1351,12]),
  (scl [-4,-224,-51,-37],[248,1123,1125,246,1122,1149,1150,9,1453,10,115,113,116,1278,608,292,1309,598,455,444,258,459,460,687,1276,461,1351,12,599,740,750,14,1412,764]),
  (scl [-224,2,-51,-37],[248,1123,246,1122,1125,1311,244,1149,1150,9,1453,10,1309,598,455,444,258,118,27,113,119,1405,551,1454,7,1339,1340,1080,1351,12,493,1145,1146,499,23]),
  (scl [-3,-9,-51,-37],[248,1123,246,1122,1125,1275,1387,755,384,373,372,1149,1150,9,608,1453,10,1309,598,455,444,258,551,1405,164,171,12,377,599,1159,14])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [2,-51,-37],[248,1123,246,1122,1121,245,1311,244,1125,1149,1150,9,1309,1066,1133,608,1453,10,598,455,444,258,1455,8,372,373,384,418,457,755,1387,1275,1456,7,51,49,12,377,380,599,1140,14]),
  (scl [-51,-37],[248,1123,1122,246,1203,1125,1121,245,1453,10,1309,294,608,1256,1133,1149,1150,1066,9,1457,1156,429,20,118,164,171,8,384,755,1275,1417,377,380,599,1140,14]),
  (scl [28,-9,-2,-37],[248,1123,1131,1203,1125,1122,246,384,261,454,1156,453,1458,16,1453,10,1309,598,455,444,258,596,1343,20,175,206,9,12,456]),
  (scl [-25,-9,-2,-37],[248,1123,1131,1125,1459,429,1301,755,1306,1458,16,1453,10,377,380,383,599,1362,396,466,1140,488,1258,987,977,19,748,235,221,14,503,432,1371,1363,1364,1365,25]),
  (scl [-161,-9,-2,-37],[246,1122,1125,1131,248,1123,1453,10,1458,16,261,1459,1460,753,9,176,429,432,1361,1371,1363,1364,1365,25]),
  (scl [41,42,44,232,231,49,48,40],[1396,14,1412,763]),
  (scl [-41,232,49,48,-9],[605,1279,15]),
  (scl [41,231,40,48,49,44,232],[1412,1462,764]),
  (scl [-9,-2,-37],[248,1123,1131,1122,246,1125,1458,16,1453,10,261,755,1459,429,1283,1460,753,9,987,170,172,1461,421,1463,1464]),
  (scl [-48,8,-2,-37],[248,1123,1131,1203,1125,1121,245,1465,1306,1156,1458,16,1453,10,676,1283,929,1372,1085,429,1343,20,146,233,8,19,981]),
  (scl [-232,8,9,-37],[248,1123,1131,1125,1121,245,1122,246,1458,16,1453,10,172,142,8,361,371,9]),
  (scl [41,40,231,48,232,44],[1464,462,466,1140,14]),
  (scl [-41,48,8,9,-37],[248,1123,1131,1121,245,1125,1467,1458,16,1453,10,1182,1034,1394,8,117]),
  (scl [-40,8,9,-37],[248,1123,1131,1121,245,1125,1458,16,1453,10,952,1393,8,117]),
  (scl [-231,8,9,-37],[248,1123,1131,1125,1121,245,1122,246,1458,16,1453,10,170,139,8,361,371,9]),
  (scl [-47,75,236,78,76],[482,1142,1143,19]),
  (scl [-10,8,-2,-37],[248,1123,1131,1122,246,1125,1465,1467,1466,454,1306,453,1458,16,1453,10,1309,598,455,444,258,361,371,450,757,979,981,9,174,163,12,429,1301,1472,15,483,488,1258,19]),
  (scl [8,-2,-37],[248,1123,1131,1121,245,1125,1203,1122,246,1465,1306,1156,1458,16,1453,10,1466,1467,1469,1470,1471,1468,1473,8,117,145,146,20,1343,429,515,1301,9,507,753,1082,747,396,973,1472,19,15,483]),
  (scl [-142,-49,225,-2,-37],[1122,246,1474,1453,596,1072,590,738,772,9,526]),
  (scl [-49,225,48,232,-2,-37],[248,1123,1131,1203,1125,1122,246,1393,1474,412,454,1306,1156,453,1458,16,1453,10,1309,598,455,444,258,483,488,1182,1258,393,1190,1475,429,1343,20,222,236,206,233,1468,12,19,519,1296,9,416,504,503,414,1368,1366,1369,1370,1367,26]),
  (scl [142,225,48,232,-2,-37],[248,1123,1131,1203,1125,1122,246,1474,1476,413,1394,1393,412,1306,1156,1458,16,1453,10,429,1343,20,222,233,1468,519,9,507,15,768,1472]),
  (scl [-14,225,48,232,-2,-37],[248,1123,1131,1125,1477,1301,596,1474,1476,413,1394,1393,1306,1458,16,1453,10,507,401,15,1468,1472,221]),
  (scl [225,48,232,-2,-37],[1122,246,1474,412,1453,1476,1477,596,1072,894,892,590,807,1478,9,513,353,1325,15,595,1224,4]),
  (scl [49,48,232,-2,-37],[1125,1131,248,1123,1203,1156,1453,10,1458,16,1479,175,20,1343,429,1301,174,1474,1306,413,1472,15,496,594,1223,19]),
  (scl [48,232,-2,-37],[248,1123,1131,1125,1203,1474,1156,1458,16,1453,10,1479,175,177,170,20,1343,429,1072,1480,1182,1342,1468,1029,1344,1025,1345,1346,1347,26]),
  (scl [-48,-2,-37],[248,1123,1131,1203,1125,1474,1306,1156,1458,16,1453,10,1164,676,929,1372,1084,1085,590,413,1343,19,20,233]),
  (scl [-74,-141,-80,225,-2],[1122,246,1343,429,1082,9,1216,769]),
  (scl [-77,-2,-37],[1203,1125,1131,248,1123,1122,246,1453,10,1458,16,1482,1481,172,1156,227,20,1474,1343,590,1483,412,335,429,370,753,9,775,1215,893])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-2,-37],[248,1123,1131,1125,1203,1122,246,1458,16,1453,10,1156,1306,1474,412,1482,1481,172,226,227,228,20,1343,429,335,590,1301,1475,413,1483,1484,19,427,776,777,9,1259,778,821,1217,1218,824,1219,22]),
  (scl [-73,47,232,48],[483,496,15]),
  (scl [-71,63,60,56,55,62,53,59,-46,-8,-28,-37],[244,1311,1125,1131,248,1123,1453,10,1458,16,409,410,1485,411,7,84,590,336,351,349,591,1220,17]),
  (scl [-54,71,70,68,66,67,-44,235,-37],[378,312,486,842,18]),
  (scl [63,70,-74,55,-44,-46,-8,-28,-37],[244,1311,1125,1131,248,1123,970,1221,765,300,816,297,1161,969,713,1485,996,1453,10,1458,16,409,410,411,7,85,84,336,351,349,1487,1488,17,634,656,1426]),
  (scl [70,-74,55,-44,-46,-8,-28,-37],[244,1311,1125,1131,248,1123,970,765,816,297,378,312,1453,10,1458,16,409,410,1485,411,7,85,1489,304,305,733,18]),
  (scl [-74,55,-44,-46,-8,-28,-37],[244,1311,1125,1131,248,1123,970,1161,969,713,1485,996,1453,10,1458,16,409,410,411,7,84,336,351,349,300,1221,1490,663,839,1094,17]),
  (scl [-70,56,60,63,55,53,59,-13,-8,-37],[244,1311,1125,1131,248,1123,1161,1453,10,1458,16,409,410,1485,411,7,84,336,351,349,663,839,17]),
  (scl [-54,70,71,-13,-44,235,-37],[1144,1233,1234,1488]),
  (scl [49,75,76,78,-8,-28,-37],[244,1311,1125,248,1123,1131,590,1164,1458,16,1453,10,409,410,1485,411,7,79,86,1472,1486,53,1393,74,85,84,336,351,349,1394,15,1468,969,970,996,713,1161,345,1491,19,972,973,593,629,1487,1492,1493,17,656,1426]),
  (scl [75,76,78,-8,-28,-37],[244,1311,1125,1131,248,1123,1453,10,1458,16,409,410,1485,411,7,86,79,590,1164,1472,1486,1494,488,1258,19]),
  (scl [-49,-75,-8,-28,-37],[244,1311,248,1123,1125,1131,1122,246,982,296,1458,16,1453,10,409,410,1485,411,7,53,1393,74,88,85,1309,694,1158,462,1140,1182,738,14,9,312,378,969,526,1205,1209,811,1307,18,1206,1207,1208,23]),
  (scl [-102,-8,-37],[244,1311,1125,1131,248,1123,1203,1453,10,1458,16,409,410,1485,411,7,87,402,964,20]),
  (scl [-103,-8,-37],[244,1311,1125,1131,248,1123,1203,1453,10,1458,16,409,410,1485,411,7,87,403,965,20]),
  (scl [-60,-13,49,-80,232,-141],[1164,1222,1227,15]),
  (scl [63,-46,-75,-8,-28,-37],[1203,244,1311,1125,248,1123,1131,590,1458,16,1453,10,409,410,1485,411,7,79,87,88,1158,1497,1498,23,956,20,1496,74,1164,53,1393,1394,1468,970,1499,636,1161,969,1308,406,713,996,405,85,84,336,351,349,1487,17,1493]),
  (scl [-63,66,70,65,69,64,68,67,235],[304,305,18]),
  (scl [-75,-8,-28,-37],[1203,244,1311,1125,1131,248,1123,1453,10,1458,16,409,410,1485,411,7,87,590,88,1158,1497,1498,23,956,20,53,1393,74,85,84,79,1164,336,351,349,296,405,982,1496,1394,1468,312,378,969,970,996,713,406,1307,1308,944,1161,636,1499,1501,17,1500,1226,15]),
  (scl [-44,-8,-28,-37],[1203,244,1311,1125,1131,248,1123,1453,10,1458,16,409,410,1485,411,7,87,590,88,1158,1497,1498,23,956,20,622,1502,1495,395,969,970,996,968,713,415,345,735,1492]),
  (scl [-8,-28,-37],[248,1123,1131,1311,244,1125,1485,1458,16,1453,10,409,410,411,590,7,1164,79,53,74,1393,1503,1468,1182,1394]),
  (scl [-41,48,232,49,8,-37],[1463,1469]),
  (scl [9,41,48,232,44,8,-37],[1470,1471,1468]),
  (scl [48,232,49,44,-28,-37],[248,1123,1131,1125,1122,246,1504,1458,16,1453,10,1505,1506,261,755,380,1468,753,170,9]),
  (scl [-9,-48,49,-28,-37],[248,1123,1131,1311,244,1125,1122,246,1375,1374,1485,1458,16,1453,10,261,457,380,7,753,53,9]),
  (scl [-14,41,231,40,-48,44],[463,1373,1063,14]),
  (scl [-13,41,231,40,-48,44],[631,1136,1400]),
  (scl [-225,9,4,3,8,-37],[248,1123,1131,1125,1311,244,1121,245,1485,1458,16,1453,10,53,117,7,8,737]),
  (scl [-14,231,40,-48,44],[506,1509])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-48,49,44,-28,-37],[1122,246,1504,1374,1375,1508,1470,1471,1511,1512,9,631,1510,754]),
  (scl [-232,8,-37],[248,1123,1131,1125,1311,244,1485,1458,16,1453,10,79,227,1467,1405,418,457,551,7]),
  (scl [49,44,-28,-37],[1504,1514,1513,1507]),
  (scl [44,-28,-37],[248,1123,1131,1125,1311,244,1504,1514,1485,1458,16,1453,10,1515,1182,1084,1506,418,457,755,1468,74,222,7,1405,551]),
  (scl [-3,-14,-9,-28,-37],[753,1362,1516,421,749,551,752,423,1077,422,1068,6]),
  (scl [-81,240,105,-161,-28],[1069,1070,1071,23]),
  (scl [-9,-49,-28,-37],[248,1123,1131,1311,244,1125,1203,1516,378,312,1485,1458,16,1453,10,351,349,418,457,387,987,421,388,1096,753,1314,1362,1517,7,1092,1076,84,85,86,87,88,504,422,381,1518,20,622,991,1098,1038,1472,394,395,1214,389,390,17,661,1047,1360,18]),
  (scl [-14,-49,-28,-37],[248,1123,1131,1121,245,1125,1311,244,1519,1504,1485,1458,16,1453,10,371,458,739,8,146,33,1405,7,551]),
  (scl [-49,-28,-37],[248,1123,1131,1122,246,1125,1203,1504,1516,515,1458,16,1453,10,1519,1520,9,175,1405,551,1511,461,1317,1350,20]),
  (scl [-225,9,-28,-37],[248,1123,1131,1125,1203,1516,1504,1458,16,1453,10,175,1405,551,1511,461,1317,1350,20]),
  (scl [9,-28,-37],[248,1123,1131,1122,246,1121,245,1125,1311,244,1521,1504,1516,515,1514,1485,1458,16,1453,10,1522,9,371,458,507,753,1284,8,15,146,33,1310,1405,461,551,7]),
  (scl [-28,-37],[248,1123,1131,1122,246,1125,1311,244,1485,1458,16,1453,10,1504,1516,515,1521,1523,418,457,380,753,9,175,53,1405,7,551]),
  (scl [-225,-9,-37],[248,1123,1131,1125,1311,244,457,418,1485,1458,16,1453,10,175,53,1405,7,551]),
  (scl [-9,-37],[248,1123,1131,1122,246,1125,1311,244,1524,1485,1458,16,1453,10,1309,598,455,444,258,261,372,373,384,418,457,1525,9,1051,12,206,69,1405,7,551]),
  (scl [-78,55,57,-47,-223,-14,-37],[248,1123,1125,1131,245,1121,371,1526,1458,16,1453,10,33,8,1485,1524,1051,598,455,262,444,69,258,1309,264,12,697,996,713,336,84,388,351,349,395,416,971,415,1356,735,17]),
  (scl [55,-81,-47,-223,-14,-37],[248,1123,1125,1131,245,1121,371,1526,1458,16,1453,10,33,8,1524,1051,598,455,262,444,69,258,1309,264,12,697,400,407,299,1485,996,378,312,713,336,86,85,84,1096,388,351,349,1527,1472,405,982,1357,1354,1308,944,17,1501]),
  (scl [-81,-47,-223,-14,-37],[248,1123,1125,1131,245,1121,371,1526,1458,16,1453,10,33,8,1524,1051,598,455,262,444,69,258,1309,264,12,697,86,299,1528,1041,1358,1472,416]),
  (scl [-78,56,-47,-223,-14,-37],[248,1123,1125,1131,245,1121,371,1526,1458,16,1453,10,33,8,1485,1524,1051,598,455,262,444,69,258,1309,264,12,697,996,713,336,84,388,351,349,395,416,971,415,1356,1358,663,17]),
  (scl [-47,-223,237,-14,-37],[248,1123,1125,1131,245,1121,1203,371,1526,1458,16,1453,10,33,8,1485,1524,1051,598,455,262,444,69,258,1309,264,12,697,996,378,312,713,336,86,85,84,1096,388,351,349,1529,20,622,1098,1530,1472,296,982,1357,1354,1041,1355,1308,944,17,1501]),
  (scl [-75,-49,-24,-8,235,234,-14,-37],[697,503,1485,996,378,312,713,336,1096,388,351,349,296,405,982,1354,1041,1353,406,1308,944,17,1501]),
  (scl [-76,237],[1203,299,622,20]),
  (scl [-223,237,-14,-37],[248,1123,1131,1125,1121,245,1533,1524,1051,507,388,371,1526,1485,1458,16,1453,10,1309,598,455,444,351,349,258,79,33,69,84,85,86,8,262,264,336,12,713,697,996,1284,1531,1486,15,488,1258,503,1532,19,395,416,971,1097,415,1359,663,735,17]),
  (scl [-4,-14,-37],[248,1123,1131,1121,245,1125,1524,1051,371,1526,1458,16,1453,10,1309,598,455,444,258,410,459,460,687,8,12,134]),
  (scl [-3,10,-37],[248,1123,1131,1121,245,1125,1526,1458,16,1453,10,409,551,8,1405,146]),
  (scl [-14,-37],[248,1123,1131,1311,244,1125,1485,1458,16,1453,10,371,458,1535,1536,7,87,1534]),
  (scl [-223,-37],[248,1123,1131,1125,1122,246,1121,245,1537,1526,1524,1458,16,1453,10,1309,598,455,444,258,79,53,33,69,9,361,516,8,262,264,12,1127,1130,288,289,631,15]),
  (scl [-8,3,-37],[1311,244,1538,1485,410,411,7]),
  (scl [10,-37],[248,1123,1131,1121,245,1125,1122,246,1311,244,1538,1537,1526,1485,1458,16,1453,10,1536,1539,8,117,9,527,530,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-37],[1123,248,1131,1122,246,1125,1311,244,258,444,455,598,1309,1453,10,1458,16,1485,1524,1537,1538,1540,361,450,737,757,9,175,163,1405,551,7,459,460,12]),
  (scl [-39,43,44,231,-10],[1034,952,310,1135,14]),
  (scl [-233,-4,-10],[248,1123,246,1122,1125,1541,988,371,361,9,281,10,1034,954,952,736,175,167,170,172,1405,1407,1091,1468,463,930,1542,13,471,1136,14]),
  (scl [-4,-10],[248,1123,246,1122,1131,1541,1125,371,361,9,281,10,1034,954,952,736,988,1543,16,608,1278,1020,1066,452,461,1128,698,1294,1300,13,14,165]),
  (scl [-51,81,-10],[248,1123,246,1122,1203,1125,371,361,9,281,10,1034,952,294,608,1066,20,698,1271,1294,171,14]),
  (scl [-2,-10],[248,1123,246,1122,1131,1125,1203,1541,371,361,9,281,10,1034,954,952,736,1156,1545,16,175,167,170,172,20,1343,953,429,1407,1283,1468]),
  (scl [-233,78,32,-225,-226,41,33,40,34],[1125,1541,174,175,167,170,172,1533,1407,1468,676,929,1372,1085,19]),
  (scl [-10,223],[1123,248,1122,246,1311,244,1131,1541,1125,281,361,371,736,737,952,954,1034,10,9,1544,1546,7,710,980,1547,16,608,1020,1066,452,1128,698,1271,1294,1300,14,13,165]),
  (scl [-26,38,33,34,32,230,36],[1541,1128,270,13]),
  (scl [-39,232,48],[1138,721,985,15]),
  (scl [-38,2,163,224,-51,223],[1121,245,1311,244,1548,1091,1388,8,409,411,7]),
  (scl [-35,232,48],[476,1141,1074,15]),
  (scl [-33,2,224,223],[1311,244,1121,245,1548,682,715,961,7,8,409]),
  (scl [-8,2,223],[1311,244,409,410,411,7]),
  (scl [-231,-225,-226,-51,223],[1125,1203,1541,1121,245,1020,294,292,1548,169,171,165,115,1405,20,1414,1156,1550,1551,1552,1553,13,949,1554,8,729,1316,15]),
  (scl [-34,-3,-9,41,44,231,43],[755,1295,711,14]),
  (scl [-42,34,230,38,33,32,36],[1541,1135,471,13]),
  (scl [-9,41,44,-225,-226,-51,223],[1125,1203,1311,244,1541,1555,1020,608,294,292,376,418,457,715,755,1388,1468,173,166,20,1156,7,1556,1557,14,310,1136,13]),
  (scl [-3,34,9,41,44,231,-225,-226,-51,10],[1121,245,1125,1541,1020,292,409,710,8,116,114,1468,1550,1552,420,477,13]),
  (scl [-40,3,34,-225,-226,-51,223],[1311,244,1203,1125,1541,1020,294,292,1548,420,477,719,947,1276,7,1156,20,118,173,168,1414,1552,13]),
  (scl [-232,9,-225,-226,80,223],[1125,1203,1121,245,1548,173,116,20,8,1156,1554]),
  (scl [41,44,-225,-226,-51,223],[1555,294,292,1548,1558,1561,1468,1037,1560,1559]),
  (scl [-3,38,9,-41,-225,-226,-51,10],[1121,245,1125,1541,1269,1262,754,599,479,469,365,1020,1256,409,536,603,710,1153,691,8,113,114,13,256,257,12]),
  (scl [-22,240,-51],[493,1145,1146,499,23]),
  (scl [-23,2,3,-51,223],[1311,244,460,1340,7]),
  (scl [-24,230,38,-41,36],[1541,754,479,365,257,1081,13]),
  (scl [-32,2,3,223],[1311,244,988,1017,7]),
  (scl [-224,9,-41,-225,-226,-51,223],[1125,1203,1541,1311,244,1548,292,1182,605,294,1561,15,1073,1563,754,479,365,1020,118,114,20,1156,1567,13,682,961,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [9,-41,-225,-226,-51,223],[1121,245,1203,1125,1541,754,1182,605,479,365,1020,294,292,1548,1561,15,1073,1568,1414,8,1554,1156,766,20,959,168,13]),
  (scl [-41,-225,-226,-51,223],[1541,1125,1020,292,365,479,1182,754,1569,376,715,1388,1463,13,166]),
  (scl [-230,-51,-225,-226,223],[1125,1121,245,1203,1570,1562,1275,294,1548,114,168,8,20,1554,1156]),
  (scl [224,34,230,-44,41,231,10],[1541,250,1414,1415,1407]),
  (scl [-32,2,223],[710,1567]),
  (scl [34,-51,-225,-226,223],[1125,1203,1541,1311,244,1571,1278,1570,1562,461,1555,294,1548,1572,118,20,1156,1573,1407,682,683,7]),
  (scl [-51,-225,-226,223],[292,294,1570,1562,1275,1561,1574,949,604,1352,15]),
  (scl [-81,-44,-34,232,229,224,223],[1121,245,1311,244,451,949,311,309,274,268,1548,1156,1317,1554,461,8,372,373,384,457,729,1316,7,15,1374,1312,12]),
  (scl [-9,30,-34,232,229,223],[1311,244,949,311,309,274,268,372,373,384,418,457,729,1316,15,1283,1312,12,429,1374,7]),
  (scl [-44,-34,232,229,224,237,236,223],[1541,1203,1121,245,490,479,1533,1548,451,1576,20,1577,8,1554,412,1343,335,429,970,1301,775,770,758,347,19,483]),
  (scl [-8,43,44,-34,231],[1037,479,268,1267,673,14]),
  (scl [-34,232,231,229,224,237,236,223],[1121,245,1548,479,1037,1578,1468,463,1579,8,1315,1577]),
  (scl [41,30,-9,44,34,32,232,231,230,229,223],[1541,1311,244,755,715,457,418,384,373,372,1406,1468,380,463,1283,1282,1312,14,555,1160,698,12,429,1374,7]),
  (scl [-9,44,34,32,232,231,230,229,127,223],[1311,244,372,373,384,418,457,1100,1581,469,599,1182,1262,1269,1463,1283,1312,12,429,1374,7]),
  (scl [-41,143,-142,36,-2,-8,34,32,232,230],[1541,1283,1552,1550,605,1182,15,1348,1349,13]),
  (scl [44,34,232,231,230,229,224,237,127,223],[1121,245,1203,1541,1548,1414,1582,8,1554,1156,20,1033,1343,685,429,717,1283,1550,1552,1583,1468,420,477,13]),
  (scl [-225,-226,223],[1131,1125,1541,1121,245,1548,1575,16,1260,174,175,117,163,167,170,172,1414,1580,1584,386,1163,1572,1407,1566,715,969,8]),
  (scl [-41,48,232,225],[1182,1394]),
  (scl [-13,236,49,41,-80,-2,-8,232],[1343,429,1301,1283,412,335,1306,1398,775,758,1472,15,1486,1223,19]),
  (scl [-14,49,237,-8,-233,232,-226,223],[1203,1541,1125,1554,1156,20,1343,429,1283,412,335,1585,1393,507,1096,435,753,1403,433,726,428,15,747,220,974,977,1200,1228,18]),
  (scl [49,237,-8,32,-233,232,34,-226,223],[1203,1122,246,1541,1125,1585,1554,1156,20,1343,429,1283,1586,1552,1550,1033,1148,1588,9,263,545,1587,13,212]),
  (scl [237,-8,32,-233,232,34,-226,223],[1203,1122,246,1554,1156,1585,20,1343,1589,738,526,9]),
  (scl [-14,-237,32,-49,40],[1123,248,1131,1125,1541,1182,280,385,398,1291,10,16,222,213,1406]),
  (scl [-237,-2,-8,32,-49,225],[1122,246,1541,1123,248,1125,1131,1190,1306,1258,488,483,1393,1591,9,526,490,10,758,19,233,224,16,1392]),
  (scl [224,9,-49,232,225,223],[1121,245,1203,1131,1122,246,1123,248,1541,1125,1258,488,483,1548,1414,8,1554,412,1156,1306,1190,1592,20,294,1343,16,685,429,335,738,9,534,526,1212,1398,513,668,368,664,1192,1193,805,774,10,758,1072,417,19,773,234,232,18,779,780,1194,1195,1196,1197,1198,24,686]),
  (scl [-8,223,236,-13,76,-49],[1541,526,490,1258,488,483,1554,758,1190,19]),
  (scl [-2,28,237],[1203,1156,1343,20]),
  (scl [-233,-13,237,-224,-49,40],[1541,248,1123,1125,1311,244,526,490,10,664,288,525,534,530,527,261,1533,1299,1298,1182,1140,466,462,144,145,134,139,33,14,378,451,1594,515,516,1595,7,536,603,1079,601,1186,1188,12,691,602,1187,18])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-13,237,-224,-49,225],[1541,1123,248,1131,1203,1125,1311,244,1299,1298,1393,527,530,526,525,288,490,10,1596,16,294,1256,1392,1189,20,141,31,132,1156,1564,7,536,1153,691,516,12]),
  (scl [-14,-224,-49,40],[1123,248,1131,1125,1541,1182,280,385,398,505,1291,10,16,137,139,1406]),
  (scl [-224,-49,225],[1122,246,1541,1123,248,1125,1131,1393,1598,9,526,1597,490,10,146,140,16,1392]),
  (scl [-237,225,-231,-8,-226,-49,32],[1125,1592,78,1554]),
  (scl [-72,63,-29,234,61,56,-51,-8,54,-13],[314,1256,514,659,1161,360,318,321,634,17]),
  (scl [68,67,70,237,-51,-8,-49,-13],[1203,1125,1541,248,1123,264,1189,1298,262,526,1352,697,1299,525,1265,288,462,277,1182,1140,466,14,490,10,1595,1554,67,12,566,568,734,314,76,75,336,294,20,815,756,1256,514,664,524,659,1161,534,360,1501,1601,18,323,1095,669,17]),
  (scl [-68,-127,-29,234,61,56,-51,54,-13],[314,1256,514,659,1161,360,306,320,1201,571,17]),
  (scl [-67,58,234,61,56,-51,-8,54,-13],[1256,514,659,1161,360,303,583,1211,326,17]),
  (scl [237,-51,-8,-49,-13],[1541,248,1123,1203,1125,526,1352,697,462,277,1182,1140,466,14,1256,514,1265,1189,294,264,262,490,10,524,288,525,1299,1298,659,1161,360,20,1595,756,1554,336,75,67,12,314,566,1603,1604,1602,573,663,670,1094,17]),
  (scl [-51,-8,-49,-13],[1541,248,1123,1125,526,490,10,1182,1140,466,462,549,277,1352,14,1605,171,1600]),
  (scl [-233,-231,-226,-49,9],[1125,139,74,214,170,1593]),
  (scl [-231,-49,-13],[1541,248,1123,1131,1121,245,1125,526,490,10,361,261,1607,16,1606,8,115,1599]),
  (scl [-224,-233,-226,-49],[1125,117,1599]),
  (scl [223,-13,225,-233,-226,-49],[245,1121,1125,361,1609,261,8,1554,1593,1306,226,1594]),
  (scl [-2,76,236,-8,-13,17,-49],[1258,488,483,1190,758,19]),
  (scl [-75,240,235,69,-28,-8,-34,-13],[1158,664,534,296,982,1209,811,1205,18,1206,1207,1208,23]),
  (scl [-13,17,225,-233,-226,-49],[1121,245,1125,1203,1393,1609,1258,1182,488,483,1140,466,462,261,360,361,1161,659,526,524,1608,8,14,969,338,378,1610,84,85,86,87,88,1533,1611,336,996,1612,345,19,330,665,391,415,735,17,1202,1204,20]),
  (scl [-10,13,-233,-226],[1122,246,1125,371,1548,9,53]),
  (scl [-224,13,-233,-226],[1125,1122,246,1541,117,139,137,142,1393,9,385,398,505,506,1407,1468,1512]),
  (scl [-232,-14,-8,32,-233,-226],[1125,1203,1541,440,1096,398,385,79,209,225,226,227,228,1554,1533,1156,1595,429,435,412,419,20,753,433,1301,726,1376,892,1033,1082,370,397,441,443,747,13,1259,1200,1211,439,442,19,1214,18,1382,1383,1384,22]),
  (scl [44,231,232,-14,40],[506,1512,1468]),
  (scl [-44,-14,-8,13,-233,-226],[1541,1125,398,385,1614,1615,1414,1407,970,72,213,1595,1554]),
  (scl [225,-8,13,-233,-226],[1122,246,1125,1614,1615,1414,1393,9,385,1616,1618,1617,74,222,1590]),
  (scl [-225,-233,-226],[1125,53,1585]),
  (scl [-49,28,229,-9,-14],[1051,384,373,372,1298,1299,689,464,732,12]),
  (scl [48,30,29,49,25,28,230,229,232,-9,46,33,34,32],[1541,384,373,372,1550,1552,15,978,1088,13,363,366,12]),
  (scl [28,230,229,237,236,232,-9,32,-14,223],[1311,244,1541,1533,418,507,458,398,385,1051,1595,7,1621,1395,1411,1260,1089,1100,1622,1409,1408,676,929,930,1372,1085,19,13,728,1090]),
  (scl [-3,-38,59,-28,44,76,236,234,-9,-14],[753,380,1258,488,1362,383,387,388,434,749,425,730,720,725,731,1288,975,723,19,735,17,1293])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-231,-9,-14,-233,-226],[1125,1311,244,1541,727,418,1096,505,458,398,385,74,214,219,220,221,222,204,207,1405,1533,1407,1623,381,753,380,746,1362,1141,721,13,734,1624,1092,7,431,976,433,977,678,960,18]),
  (scl [-28,-3,237,234,-44,-9,-14],[1203,720,434,1405,382,381,388,387,753,1078,725,1362,731,1288,975,735,17,1286,1287,20]),
  (scl [232,-9,-14,-233,-226],[1541,1125,1311,244,1625,418,384,373,372,505,458,398,385,1620,1393,1617,451,896,1270,1271,1407,72,202,211,212,213,1404,7,1626,1051,1621,12,1411]),
  (scl [-80,35,-142,-183,39,104,240,230,32,33,34],[1541,964,965,1033,23,13,1380]),
  (scl [-38,-81,-142,-183,-3,44,231,-9,-14,40],[1377,692,1378,506,1083,1381,14]),
  (scl [-36,44,231,41,40],[762,1410]),
  (scl [-43,38,36,-3,25,230,229,-9,-14],[1541,398,385,505,1549,753,384,373,372,1313,1378,1408,691,13,265,1129,12]),
  (scl [38,-3,230,229,231,-9,-14,40],[1541,506,398,385,505,1407,1630,1406,380,1557,1631,14,310,1136,13]),
  (scl [-14,8,-233,-226],[1121,245,1125,1541,1311,244,1203,1620,1393,252,371,385,398,458,505,506,1615,8,372,373,384,418,1625,1627,79,205,209,226,227,229,1407,1406,1404,380,7,753,1379,1632,271,363,366,1300,1408,12,690,691,1376,1629,1628,20]),
  (scl [48,44,232,231,225],[1393,1586,1468]),
  (scl [-48,44,231,40,-13],[1510,631,754]),
  (scl [8,-233,-226],[1122,246,1121,245,1125,1541,1620,1393,1633,9,261,263,361,549,8,139,137,142,1609,347,1407,1634,1635]),
  (scl [44,231,-233,-226],[1125,1620,1636,1619,1393,697,1635,513,1634,79,227,1554,1595]),
  (scl [-232,-44,-233,-226],[1125,1541,1620,1636,1619,263,362,79,209,1610,1407,347]),
  (scl [223,-44,-233,-226],[1541,1125,1638,1620,1636,1619,263,362,1610,347,1407,1590,213]),
  (scl [231,-233,-226],[1125,1541,1620,1636,1619,361,263,362,1637,1162,631,1638,1586,1639,33,72,1572,1413,347,1613]),
  (scl [-233,-226],[1125,1620,1636,362,1619,261,1640,1607,74,214,222,347,1590]),
  (scl [-56,73,236,78,76,-13],[300,405,629,19]),
  (scl [-74,-46,-38,69,235,-2,-8,-13],[540,545,1236,1235,412,840,1232,838,534,1230,1238,18,542]),
  (scl [-77,-46,-38,69,235,-2,-8,-13],[540,545,1236,1235,412,840,1232,838,534,850,852,18,542]),
  (scl [47,-38,69,236,235,78,-2,-8,232,49,-13,48],[540,545,412,1306,534,15,1486,838,1232,840,1235,1236,1643,1644,19,1239,1237,542,18]),
  (scl [-8,223,232,-13,-231,-226],[1131,1125,1541,1641,16,292,1550,1391,1608,347,327,549,263,1020,1265,1554,1306,1595,412,758,223,224,208,1152,13,1645,768,1472]),
  (scl [-25,232,49,-13,48],[1130,600,15]),
  (scl [-22,-13,-226],[1131,1121,245,1311,244,1125,530,527,361,261,1641,16,264,453,603,1564,8,7,34]),
  (scl [-23,-13,-231,-226],[1131,1121,245,1125,361,261,1641,16,262,536,1154,8,1565,31]),
  (scl [-230,232,-13,-231,-226],[1125,1121,245,361,261,70,135,1646,8]),
  (scl [-70,60,63,56,55,61,234,58,59,-13],[659,1161,360,663,839,17]),
  (scl [54,-74,56,55,61,235,234,-29,-38,-13,-51],[1256,514,545,628,589,1221,1651,559,765,816,297,734,659,1161,534,360,1601,17,323,1184,18])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-74,56,55,61,235,234,-29,-46,-38,-13,-51],[545,559,628,734,1256,514,534,297,589,816,765,1221,1651,1652,584,842,847,18]),
  (scl [-54,70,235,-8,-46,-38,-13],[545,734,534,584,842,1233,1234,847,1231,18]),
  (scl [-29,28,47,232,-13,-231,-226],[1541,1131,1125,1203,1641,16,292,1486,1608,15,327,1550,347,549,263,1020,1650,13,545,628,734,1256,514,659,1161,534,360,294,559,1646,75,76,77,78,1533,20,1595,494,495,336,345,1642,1653,19,301,328,1651,1654,1603,1601,1604,17,323,624,1184,18]),
  (scl [-229,232,-13,-231,-226],[1125,1121,245,361,261,67,132,1646,8]),
  (scl [8,232,-13,-231,-226],[1541,1131,1121,245,1125,1203,1311,244,1656,1641,16,327,292,1550,1608,347,549,263,1020,1650,13,545,363,1647,1649,1648,607,367,1189,530,527,361,261,294,8,559,140,31,20,1156,7,1153,712,12]),
  (scl [-63,67,68,70,65,235,-127,69,64],[1213,1501]),
  (scl [-55,72,67,68,70,65,-47,235,69,64],[661,662,18]),
  (scl [56,70,61,57,-47,235,234,-29,-8,-127,69,-13,-51],[1229,1226,628,1256,514,659,1161,534,360,1603,1604,1658,1601,1659,17,671,1228,18]),
  (scl [-56,73,76,236,-13,-51],[329,1642]),
  (scl [232,-13,-231,-226],[1131,1541,1125,1203,1649,1648,1608,347,1641,16,1256,514,607,367,327,1189,1151,549,263,1020,294,292,1550,1647,1650,13,363,734,545,628,1656,1657,1265,697,1646,12,75,76,77,78,1655,1533,20,1595,1142,592,336,1661,1660,573,670,1094,1651]),
  (scl [-13,-231,-226],[1131,1125,1203,1121,245,1641,16,294,261,361,1662,217,73,138,20,8,1156,1554]),
  (scl [-14,-231,-226],[1131,1125,1203,1121,245,1311,244,1641,16,1256,294,371,388,458,1291,379,1289,374,983,1395,215,216,217,218,73,138,203,1405,1533,20,1564,1156,407,1554,8,373,384,418,375,1387,380,381,7,434,749,720,691,724,12,700,1100,699,702,1110,1386,1112,17,1099,1385,1111,19]),
  (scl [-231,-226],[1125,246,1122,1663,1664,9,1585,51]),
  (scl [3,4,5,2,223],[244,1311,7]),
  (scl [8,9,224,10],[245,1121,8]),
  (scl [14,225,13],[246,1122,9]),
  (scl [226,17],[248,1123,10]),
  (scl [39,35,36,33,32,34,230,38],[1541,13]),
  (scl [233,51],[1131,16]),
  (scl [81,237,80],[1203,20]),
  (scl [-223,-225,-226,-224],[1125,27]),
  (scl [-223,-224,-225,-231],[1125,28]),
  (scl [-223,-232,-224,-225],[1125,29]),
  (scl [-224,-223,-225,-233],[1125,30]),
  (scl [-223,-224,-226,-232],[1125,32]),
  (scl [-230,-232,-223,-224],[1125,36]),
  (scl [-223,-224,-230,-233],[1125,37]),
  (scl [-223,-224,-231,-233],[1125,38])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-232,-223,-224,-233],[1125,39]),
  (scl [-223,-236,-224,-232],[1125,40]),
  (scl [-223,-232,-224,-237],[1125,41]),
  (scl [-229,-223,-226,-225],[1125,49]),
  (scl [-230,-223,-226,-225],[1125,50]),
  (scl [-232,-223,-226,-225],[1125,52]),
  (scl [-240,-223,-225,-226],[1125,54]),
  (scl [-229,-232,-223,-225],[1125,55]),
  (scl [-230,-232,-223,-225],[1125,56]),
  (scl [-230,-223,-225,-233],[1125,57]),
  (scl [-225,-223,-231,-233],[1125,58]),
  (scl [-232,-223,-225,-233],[1125,59]),
  (scl [-232,-236,-223,-225],[1125,60]),
  (scl [-232,-223,-237,-225],[1125,61]),
  (scl [-229,-232,-226,-223],[1125,68]),
  (scl [-230,-232,-226,-223],[1125,71]),
  (scl [-234,-223,-226,-232],[1125,80]),
  (scl [-235,-223,-226,-232],[1125,81]),
  (scl [-236,-223,-226,-232],[1125,82]),
  (scl [-223,-237,-226,-232],[1125,83]),
  (scl [-230,-229,-223,-232],[1125,89]),
  (scl [-230,-223,-231,-233],[1125,91]),
  (scl [-230,-232,-223,-233],[1125,92]),
  (scl [-230,-232,-223,-237],[1125,93]),
  (scl [-230,-232,-223,-240],[1125,94]),
  (scl [-223,-237,-233,-230],[1125,95]),
  (scl [-223,-232,-231,-233],[1125,96]),
  (scl [-236,-223,-233,-231],[1125,98])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-223,-237,-233,-231],[1125,99]),
  (scl [-232,-223,-233,-237],[1125,100]),
  (scl [-234,-232,-223,-236],[1125,101]),
  (scl [-234,-232,-223,-237],[1125,102]),
  (scl [-235,-232,-223,-237],[1125,103]),
  (scl [-232,-223,-236,-237],[1125,104]),
  (scl [-239,-232,-223,-237],[1125,105]),
  (scl [-229,-224,-232,-225],[1125,120]),
  (scl [-230,-224,-232,-225],[1125,122]),
  (scl [-230,-224,-225,-233],[1125,123]),
  (scl [-232,-224,-225,-231],[1125,124]),
  (scl [-225,-231,-233,-224],[1125,125]),
  (scl [-232,-225,-233,-224],[1125,126]),
  (scl [-232,-237,-224,-225],[1125,127]),
  (scl [-240,-232,-224,-225],[1125,128]),
  (scl [-237,-225,-233,-224],[1125,129]),
  (scl [-242,-225,-224,-233],[1125,130]),
  (scl [-243,-225,-224,-233],[1125,131]),
  (scl [-229,-224,-226,-232],[1125,133]),
  (scl [-230,-232,-226,-224],[1125,136]),
  (scl [-232,-237,-224,-226],[1125,143]),
  (scl [-229,-230,-224,-232],[1125,147]),
  (scl [-230,-229,-224,-233],[1125,148]),
  (scl [-229,-231,-224,-233],[1125,149]),
  (scl [-229,-236,-232,-224],[1125,150]),
  (scl [-229,-232,-237,-224],[1125,151]),
  (scl [-224,-231,-230,-233],[1125,153]),
  (scl [-230,-224,-232,-233],[1125,154])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-230,-232,-237,-224],[1125,155]),
  (scl [-230,-237,-233,-224],[1125,156]),
  (scl [-232,-224,-231,-233],[1125,157]),
  (scl [-235,-224,-233,-231],[1125,158]),
  (scl [-236,-224,-233,-231],[1125,159]),
  (scl [-237,-231,-233,-224],[1125,160]),
  (scl [-232,-237,-233,-224],[1125,161]),
  (scl [-240,-236,-232,-224],[1125,162]),
  (scl [-229,-230,-225,-232],[1125,178]),
  (scl [-229,-230,-225,-233],[1125,179]),
  (scl [-229,-225,-233,-231],[1125,180]),
  (scl [-229,-232,-225,-233],[1125,181]),
  (scl [-229,-232,-225,-237],[1125,182]),
  (scl [-230,-225,-231,-233],[1125,183]),
  (scl [-230,-232,-225,-233],[1125,184]),
  (scl [-234,-232,-225,-230],[1125,185]),
  (scl [-236,-232,-225,-230],[1125,186]),
  (scl [-232,-230,-225,-237],[1125,187]),
  (scl [-240,-232,-225,-230],[1125,188]),
  (scl [-234,-230,-233,-225],[1125,189]),
  (scl [-230,-225,-233,-237],[1125,190]),
  (scl [-232,-225,-233,-231],[1125,191]),
  (scl [-232,-237,-231,-225],[1125,192]),
  (scl [-234,-231,-233,-225],[1125,193]),
  (scl [-236,-225,-233,-231],[1125,194]),
  (scl [-237,-231,-233,-225],[1125,195]),
  (scl [-236,-232,-233,-225],[1125,196]),
  (scl [-232,-237,-233,-225],[1125,197])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-235,-232,-225,-237],[1125,199]),
  (scl [-235,-237,-233,-225],[1125,200]),
  (scl [-230,-237,-226,-232],[1125,210]),
  (scl [-235,-232,-226,-237],[1125,230]),
  (scl [-232,-239,-226,-237],[1125,231]),
  (scl [-229,-232,-230,-237],[1125,237]),
  (scl [-229,-237,-233,-231],[1125,238]),
  (scl [-230,-237,-233,-231],[1125,239]),
  (scl [-232,-230,-233,-237],[1125,240]),
  (scl [-239,-230,-233,-232],[1125,241]),
  (scl [-232,-237,-233,-231],[1125,242]),
  (scl [-235,-232,-237,-239],[1125,243]),
  (scl [-163,-3],[1541,424]),
  (scl [-34,-17],[1541,490]),
  (scl [-141,-28,-8],[1541,685]),
  (scl [-49,230,32,34,41,33,231,40],[1541,1406]),
  (scl [230,-44,32,34,33],[1541,1407]),
  (scl [-17,230,32,231,232,33],[1541,1413]),
  (scl [-9,232,230,-226],[1641,1671,292,1552,1550,1665,1020,376,715,755,1388,1275,1670,1468,479]),
  (scl [-10,232,-226],[1665,1641,1671,292,952,1034,1066,1468,1271]),
  (scl [-44,-8,32,232,230,-51],[292,1552,1550,1020,386,969,257,1670,949,604,1352,15]),
  (scl [-33,24,28,26,23,22,232,229,224,-226],[1784,1665,1641,1671,292,256,445,446,449,477,1415,12,605,1182,1139,15]),
  (scl [-225,-223,13,-226],[1665,1641,1671,1020,608,292,1673,1685,1687,1684,1686,1564,1550,1552,1783,1784,1414,1667,262,448,1265,1785,697,1579,1786,1670,271,363,366,420,695,1468,566,599,12]),
  (scl [-223,13,-226],[1665,1641,1671,608,1787,1393,1668,1392,385,398,505,506,1290,1075,1395,14,1696,1781]),
  (scl [13,-226],[1665,1641,1671,608,294,1788,1548,1585,1393,1668,1392,385,398,505,506,1290,1075,1395,14,1275,1781,1728,1767,1667,1672,1554,1156]),
  (scl [-230,223,-226],[1665,1641,1671,292,1789,1151,1585,1634,361,261,294,1728,1767,1667,1672,1554,1156]),
  (scl [45,41,-8,223,-226],[1554,1790,1789,1665,1641,1671,1585,1392,347,1151,549,277,263,1020,608,14,1557,544,545,540,758,672,666]),
  (scl [-45,-8,223,-226],[1641,1671,1789,1554,412,1152,1665,292,1151,1585,1634,1265,1595,1768,1790,1392,347,327,549,534,263,1020,310,404,963,673,675,1185,1670,438,1200,545,540,541,744,1183,560,18,538,539,542,557,3])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-8,223,-226],[1790,1789,1665,1641,1671,1585,1392,347,292,1151,1634,327,549,534,263,1020,1265,1554,1595,412,1768,1769,1152,1792,1791,365,745,766,900,1273,1670,584,1234,545,540,1246,18,542,767,1251,1252,871,866,1249,1250,873,872,22]),
  (scl [-41,223,-226],[1789,1641,1671,527,530,294,1665,292,1151,1585,1634,361,261,1793,1667,1729,1672,1156,1666,1153,516,1256,691,536,1727,1648,607,367,1189,469,599,12]),
  (scl [-31,223,-226],[1790,1789,1665,1641,1671,1585,1392,347,327,549,263,1020,272,363,1670]),
  (scl [223,-226],[1789,1648,1641,1671,607,367,1189,1151,530,527,361,277,261,1665,1256,608,294,292,1585,1634,1793,1667,1727,1729,1672,1156,1666,536,1153,691,516,1794,1795,12,553,1159,14]),
  (scl [-25,29,-226],[1796,1641,1671,1789,327,1151,549,361,277,263,261,1665,1020,292,268,599,560,1468,1696,1677,1667,266,744,1670,545]),
  (scl [41,29,28,-226],[1797,1789,516,1796,1648,1641,1671,607,367,1189,1151,361,277,261,1665,608,292,1468,1695,1677,1667,262,673,12,14,1160]),
  (scl [29,28,-226],[1789,516,1796,1648,1641,1671,607,367,1189,361,261,292,1797,1798,469,605,1182,1126,15,1695,1677,12,1667,262]),
  (scl [-68,54,61,-127,234,-29,-226],[1789,1641,1671,317,1603]),
  (scl [-67,54,61,-8,234,58,-226],[1789,1641,1671,307,1604]),
  (scl [-56,-232,-226],[1796,1700,1533,1699,1789,1641,1671,329,627,1642]),
  (scl [63,56,54,61,60,55,-127,69,-8,235,234,65,-29,-226],[314,1801,1800,1641,1671,1256,1789,514,659,1161,534,360,1651,17,1601,323,624,18]),
  (scl [-41,28,-226],[1799,314,1796,1641,1671,1789,327,549,534,361,263,261,1020,294,292,365,479,605,1182,745,1126,15,1696,1700,1677,1697,1698,1670,1672,1595,1667,734,545,500,1147,336,1253,1800,1801,1802,1803,1094,1213,1501]),
  (scl [-42,28,-226],[1799,1789,361,261,1796,1641,1671,1151,1665,277,292,1804,1468,1677,1667,566,1700,1595,336,294,1672,1802,1698,1697,314,534,293,1247,1248,1266,1254,1255,578,1800,1801,345,1501,1803]),
  (scl [28,-226],[1796,1641,1671,1789,1151,361,277,261,1665,608,292,1799,1804,1468,1677,1667,566,1805,14,679,673,744]),
  (scl [-226],[1641,1671,292,1665,1789,261,361,1151,1796,1806,1265,1667,1677,1673,1634]),
  (scl [17],[1807,1669]),
  (scl [-41],[1808,278]),
  (scl [-40],[1808,279]),
  (scl [-14],[1808,280]),
  (scl [-10],[1808,281]),
  (scl [-46],[1808,290]),
  (scl [-5],[1808,709]),
  (scl [-65],[1808,716]),
  (scl [-34],[1808,1778]),
  (scl [-9,-28,-25],[1808,467,380]),
  (scl [-233,-224,-225,-29],[1808,558,449,275,1718,1721,1720,1782]),
  (scl [-28,8,-29],[1811,1812,1808,1814,558,741,513,1668,1817,1667,1818,1671,1256,1391,1277,1153,429,1675,1666]),
  (scl [-225,3,4,-232,-224,28],[1814,1675,1722,1666,1595])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-51,-232,-224,8,-29],[1808,1811,1816,1814,1819,559,558,449,275,1256,1020,1155,679,1277,691,471,1820,1668,545,1670,1678,1737,1666,1595]),
  (scl [-232,-224,8,-29],[1808,1811,1814,1816,1810,1809,1819,559,558,449,275,1821,1671,1818,1736,1681,1739,1743,1668,1781,1630,1595,527,545,1666,1557,553,597,14]),
  (scl [-224,8,-29],[1811,1808,1810,1809,1814,558,1822,1391,1671,1818,1668,1599,527,1647,463,1283,680,1329,1330,631,691,14,1264,1680,1666]),
  (scl [-231,-3,-9,-29],[1811,1808,558,731,735,691,1301,749,714,1777,381,1362,975,706,1288,722,434,532,1671,261,1668,315,314,313,1762,1760,1761,1533,17,1472,704]),
  (scl [-3,232,-9,-29],[1811,1809,1810,1808,558,1362,532,1671,261,1668,1312,449,315,314,313,275,1777,434,749,722,731,1288,706,975,381,714,735,1824,1468,1782,382,1756,17]),
  (scl [-2,71,-47,-9,28],[1811,1808,1815,532,1671,261,1668,727,966,976,1595,708,877,528,977,1766,18]),
  (scl [232,8,-29],[1811,1812,1814,1808,558,1823,1667,1362,532,1671,261,1668,418,1819,449,275,1825,1092,1826,1666,1690,1691,1782]),
  (scl [8,-29],[1812,1811,1808,1810,1816,1809,558,449,275,1823,1667,261,380,1362,1668,532,1671,1827,1751,1758,1780]),
  (scl [-2,-225,-29],[1816,1815,1808,1828,566,1260,1265,1391,679,359,558,658,322,316,449,275,1595,708,877,891,567,1754,1765,1557,1093,695,541,18,538,539,542,557,3]),
  (scl [-225,-29],[1808,1828,566,1260,1391,298,1148,558,370,1829,1554,1693,1694,1533,1672,399,570,569,19]),
  (scl [237,2,-223,-29],[1811,1808,1830,1668,1828,566,1260,679,336,578,579,568,544,674,343,319,1161,360,1391,298,1148,558,370,315,314,313,1533,1672,358,633,569,356,17,19,1711]),
  (scl [-73,235,234,61,-29],[1811,1808,1815,1830,1668,1828,566,568,544,534,1260,359,322,316,315,569,632,627,677,630,1603,18]),
  (scl [56,57,67,235,234,60,61,55,-29],[1808,1811,1815,1828,1830,1668,319,1161,534,360,566,1260,359,322,316,315,314,313,1603,17,1501]),
  (scl [2,-223,-29],[1811,1808,1815,1830,1668,1828,566,568,544,534,1260,1391,679,359,298,558,370,322,316,343,336,674,579,578,1831,1714,1712,1713,1832,19,295,587,1833,317,324,325,18]),
  (scl [-223,-29],[1811,1815,1808,1828,566,1830,1668,568,1157,534,1260,1265,1391,679,359,426,352,322,316,558,1834,1595,412,441,443,708,877,891,567,575,550,541,1715,1713,340,339,22,18,562,563,561,557,3]),
  (scl [-71,-29],[1814,1811,1808,1828,566,1830,1668,568,409,410,1835,1666,541,567,1260,538,539,542,557,3]),
  (scl [-29],[1811,1814,1815,1808,558,1828,409,410,566,316,322,426,1260,352,359,679,1391,1265,1830,1668,534,1157,568,1835,1666,1595,412,441,443,708,877,891,567,575,550,541,340,339,1836,18,625,1776,561,22]),
  (scl [-25],[1837,1808,560]),
  (scl [-13,-127,-8],[1808,1838,568,543]),
  (scl [-127,33,35,-237,-232,39,36,-8],[1811,1816,362,1839,1668,695,1754,1670]),
  (scl [-225,24,-237,26,31,27,28,-232,-42,36,-8,22],[1816,1838,1837,1274,362,262,1754,1749,1557,12,271]),
  (scl [-51,-8,-2],[1808,1811,1838,1837,1816,362,262,1156,453,294,1020,1134,1155,679,1391,1265,284,1132,448,1672,697,471,1274,1840,1841,1668,1189,545,12,1670,1770]),
  (scl [-237,-232,38,33,-233,-8],[1838,1816,1810,1809,673,362,1775,1773,1781,1630,1557,1549,14,694]),
  (scl [-232,-13,-8,-2],[1816,1808,575,1842,1260,545,1157,263,1671,412,936,1259,1843,1595,1779,334,337,1399,585,831,1225,681,1774,1210,22,833]),
  (scl [-28,-13,-8,-2],[1816,1808,1813,1844,526,412,1779,513,337,717,697,1283,1323,15]),
  (scl [231,44,232,-13],[1809,1810,1635,1468]),
  (scl [48,230,232,38,49,33,32],[1813,1816,1550,1552,15,1670,978]),
  (scl [-13,-8,-2],[1816,1838,1837,1808,1842,1260,1671,362,262,1156,453,263,526,545,1844,1398,1672,1845,516,338,1846,1772,1771,1847,621,1292,631,626,12,855,1241,859,1240,1242,1243,657,5])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [-48,-8,-2],[1838,1811,1808,1810,1809,1848,707,1668,1842,1671,673,1306,463,676,1283,929,1372,1085,680,1330,429,19,14,1595,201]),
  (scl [-237,232,-225,-233,32],[1812,1809,1810,1808,1762,1724,1757,1415,1782]),
  (scl [232,-8,-2],[1811,1809,1810,1808,1849,1848,707,1668,1842,1671,412,362,1306,1156,1850,1595,1672,970,337,623,1468,1301,1115,1116,19,1761]),
  (scl [-8,-2],[1811,1808,1306,1156,412,1842,1671,1848,1668,707,1851,1764,1763,1595,1672,337,623,1301,1115,1116,19]),
  (scl [-232,-225,45,35,42,-233,39,36,-28,8],[1812,1810,1809,1816,1808,1721,1751,1758,1414,1667,1572,1415,14,1670,1389]),
  (scl [-126,-44,232,48],[1808,1813,912,1328,15]),
  (scl [-224,32,231,-225,237,-2],[1810,1809,1808,1595,429,1283,1852,1156,1672,1033,693,294,1671,817,293,637,681,404,1853,1468,1854,1718,1726,1782,1257,1302,1304,1305,1303,26]),
  (scl [-9,232,48,-28],[1808,1813,467,1281,15]),
  (scl [-143,-32,242,-142,-2],[1335,1334,717,1332,1331,1333,25]),
  (scl [-225,237,-2],[1812,1809,1810,1813,1808,1595,429,681,404,1156,1672,817,637,293,294,1671,693,1283,1033,1852,1853,1856,1667,1725,1720,1855,1468,1334,1335,1857,1323,15,1337,1336,1338,25]),
  (scl [237,-2],[1808,1811,1812,1816,1852,1156,1595,1672,429,294,1148,1033,817,1283,693,1671,637,1858,1668,261,263,549,545,515,1667,1670,1736,1735,1634]),
  (scl [-13,-233,-2],[1812,1808,1859,1852,261,263,549,1667,1742,1738,1743,1782]),
  (scl [-225,-233,-237],[1812,1764,1724,1850,1414]),
  (scl [-233,-2],[1811,1859,1860,1668,1861]),
  (scl [-225,-2],[1808,1812,1809,1810,1816,1862,1671,679,471,1391,1155,1020,1859,1852,1722,1759,1754,1414,1667,1415,1670,1388]),
  (scl [-2],[1808,1811,1812,1838,1837,453,1852,1859,1862,1671,1256,679,1391,429,555,1160,698,1863,1668,261,1154,1189,354,1667,12,1734]),
  (scl [-232,-224,-237,-13],[1864,1814,1808,1838,1837,527,1743,1683,1734,1671,1666,679,1189,367,607,536,603,1153,1160,12,516]),
  (scl [-224,-237,-13],[1808,549,263,1865,1391,1671,1742,1738,1782]),
  (scl [232,-237,-13],[1812,1864,1808,261,1866,1667,1554,549,263,1391,1671,1706,1709,1782]),
  (scl [-237,-13],[1812,1864,1838,1808,1816,549,263,261,1866,1667,1554,543,1867,1710,1704,1671,1020,679,1557]),
  (scl [-38,-51,-232,-13],[1808,1812,1864,1814,1838,1837,679,1160,1868,294,1672,607,367,1189,298,1533,527,261,545,543,544,570,569,1667,962,408,19,1733,1744,1682,1564,1666,536,1153,712,12]),
  (scl [223,-51,-232,-13],[1816,1808,1814,1864,1812,1838,1837,263,1020,679,549,1869,1557,1160,607,367,1189,527,261,1666,1554,536,603,1153,1667,516,1730,12]),
  (scl [-51,-232,-13],[1808,1816,1812,1838,1837,549,263,261,1020,1134,679,1189,367,607,1160,1869,1557,1870,1678,1701,1705,1667,1564,262,1265,697,12]),
  (scl [-230,-233,-232,9],[1812,1864,1736,1703,1667,1554]),
  (scl [45,231,-232,-13],[1810,1809,1816,263,261,1871,1671,1872,1260,545,549,1781,1630,1557,14,1400,1166,1670]),
  (scl [231,-232,-13],[1810,1809,1816,263,549,261,1871,1671,1872,1781,1260,545,1630,1873,310,1136,1670]),
  (scl [-232,-13],[1812,1864,261,1871,1671,1874,1739,1707,1667,1554]),
  (scl [-8,-231,-13],[1816,1864,1808,1875,1391,1260,545,1671,1868,1405,667,1533,526,549,263,1554,336,696,1702,1708,579,1847,676,929,1372,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC27 : List Step := [
  (scl [-231,-13],[1816,1812,1864,1814,1838,1837,1815,1808,1875,1391,1260,545,1671,1868,1533,526,549,534,527,263,261,1876,1667,1735,1740,1680,1741,1732,1847,1666,676,1283,929,1372,1085,957,631,626,1374,536,603,1079,514,19,265,1129,516,12,576,394,1214,579,552,18,1244]),
  (scl [-224,-13],[1808,1814,1864,1838,1837,1875,1877,1846,1271,1270,896,451,263,549,1782,1391,1671,527,1679,1731,1666,1554,536,603,928,515,12]),
  (scl [-13],[1816,1813,1812,1808,261,526,1875,1877,1846,1330,15,1878,1667,338,1170,1779,585]),
  (scl [225],[1879,1811,1668]),
  (scl [-223,-233,224],[1880,1812,1809,1810,1808,1414,1691,1692,1690,1415,1782]),
  (scl [-28,232,-3,-9],[1374,1856]),
  (scl [-49,28,30,229,-9],[1838,1837,384,373,372,1298,1299,689,12]),
  (scl [-27,35,36,230,33,32],[1816,308,366,1670]),
  (scl [-31,35,36,230,33,32],[1816,272,363,1670]),
  (scl [232,230,-3,-9,33,-233,32],[1808,1880,1813,1838,1837,1816,384,373,372,1391,1782,1260,1747,1100,1882,1883,1622,930,1086,1884,1885,12,1300,1549]),
  (scl [-48,231,44],[1808,1810,1809,463,680,1329,14]),
  (scl [-27,36,230,33,32],[265,1884]),
  (scl [-31,36,230,33,32],[1129,1885]),
  (scl [-26,36,230,33,32],[1816,1300,1549]),
  (scl [-30,36,230,-9,33,32],[1816,1808,271,1100,1557,1260,679]),
  (scl [230,-3,-9,33,8,-233,32],[1810,1809,1838,1837,1880,1816,1808,384,373,372,1781,1886,1748,1758,1630,1888,1889,1890,1891,12,684,1245,688,1853,1670,1390]),
  (scl [44,232,231],[1810,1809,1468,1887]),
  (scl [-233,224],[1812,1864,1814,1880,1808,1838,1837,1414,1881,1554,1553,1667,372,373,384,418,1666,1892,1751,1750,1746,1391,1882,1260,1100,1893,896,1270,1271,12]),
  (scl [-230,224],[1880,1812,1838,1837,1864,1814,1808,1894,1671,679,698,1160,555,1391,298,294,1754,1752,1753,1755,1689,1745,1405,1533,1672,1564,1554,358,1667,373,384,418,381,1387,12,1666,700,1100,699,701,702,703,705,434,706,633,570,19,908,1280,348,17]),
  (scl [-30,224],[1812,1808,1816,1895,1894,1671,679,471,1155,1020,1414,256,271,1670]),
  (scl [-38,28,224],[1808,1812,1864,1880,1838,1837,1896,1894,1671,679,698,1160,555,1391,1388,1667,262,264,1554,276,1688,12]),
  (scl [-33,224],[1808,1812,1894,1671,679,715,1274,1667]),
  (scl [224],[1808,1816,1812,1414,1894,1671,1020,1155,679,471,1895,1898,1670,1388,1897,1667,1265]),
  (scl [-223,33,32,230],[1880,1899,1808,1675,1674,1782]),
  (scl [232,33,32,230],[1808,1880,1899,1391,1782,1671,1720]),
  (scl [-38,26,31,27,22,-51,163,229,223],[1864,1814,1838,1837,271,1091,1666,536,712,1153,12]),
  (scl [36,33,32,230],[1808,1899,1880,1816,1901,1723,1721,1671,1564,679,1722,1405,1716,1900,1888,1889,1890,1902,1557]),
  (scl [33,32,230],[1809,1810,1880,1899,1816,1781,1901,1719,1903,1630])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC28 : List Step := [
  (scl [-232,-33],[1880,1899,1864,1814,1838,1837,961,958,446,445,257,256,1723,1721,1675,1716,1671,1666,1564,536,1153,12]),
  (scl [-33],[1808,1880,1899,1864,1814,961,1905,1391,1671,1676,1720,1666,1893,683]),
  (scl [-223],[1880,1899,1808,1675,1676,1391,1671]),
  (scl [-32],[1907,1864,1573]),
  (scl [230],[1908,1906,1904]),
  (scl [-232],[1909,1899,1880,1717]),
  (scl [-233],[1909,1880,1899,1718]),
  (scl [-51],[1910,1808,1391]),
  ([],[1911,1912,1671])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24,traceTableC25,traceTableC26,traceTableC27,traceTableC28].flatten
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
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L000001
namespace FLTrial.K9L000001
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,4,5,6,7,8,10] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨146,-2⟩,⟨155,-2⟩],
  .ray [0,2,3,4,6,7,8,9,11] [⟨141,-1⟩,⟨142,-2⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨175,-1⟩],
  .ray [0,2,4,5,6,7,8,9,11] [⟨127,-2⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨175,-1⟩],
  .ray [0,2,3,4,5,6,7,10,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨176,-2⟩,⟨201,-2⟩],
  .ray [0,2,5,6,7,8,9,10,12] [⟨180,-1⟩,⟨128,-2⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨201,-2⟩],
  .ray [0,3,4,5,6,7,8,9,12] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨165,-1⟩,⟨166,-3⟩,⟨206,-3⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,2,3,4],
  .capacity [0,1,2,4,8],
  .capacity [0,1,2,4,9],
  .capacity [0,1,2,4,10],
  .capacity [0,1,3,4,8],
  .capacity [0,1,3,4,9]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,3,4,10],
  .capacity [0,1,3,4,17],
  .capacity [0,1,4,6,10],
  .capacity [0,1,4,7,9],
  .capacity [0,1,4,7,10],
  .capacity [0,1,4,8,10],
  .capacity [0,1,4,9,10],
  .capacity [0,1,4,9,13],
  .capacity [0,1,4,9,14],
  .capacity [0,1,4,10,11],
  .capacity [0,1,4,10,12],
  .capacity [0,1,4,10,13],
  .capacity [0,1,4,10,14],
  .capacity [0,1,4,10,15],
  .capacity [0,1,4,10,16],
  .capacity [0,1,4,10,17]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,2,3,4,6],
  .capacity [0,2,3,4,7],
  .capacity [0,2,3,4,8],
  .capacity [0,2,3,4,9],
  .capacity [0,2,3,4,10],
  .capacity [0,2,3,4,17],
  .capacity [0,2,4,6,9],
  .capacity [0,2,4,7,9],
  .capacity [0,2,4,7,10],
  .capacity [0,2,4,8,10],
  .capacity [0,2,4,9,10],
  .capacity [0,2,4,9,13],
  .capacity [0,2,4,9,14],
  .capacity [0,2,4,10,11],
  .capacity [0,2,4,10,12],
  .capacity [0,2,4,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,2,4,10,14],
  .capacity [0,2,4,10,17],
  .capacity [0,3,4,6,8],
  .capacity [0,3,4,6,9],
  .capacity [0,3,4,6,10],
  .capacity [0,3,4,7,8],
  .capacity [0,3,4,7,9],
  .capacity [0,3,4,7,10],
  .capacity [0,3,4,8,9],
  .capacity [0,3,4,8,10],
  .capacity [0,3,4,8,11],
  .capacity [0,3,4,8,12],
  .capacity [0,3,4,8,13],
  .capacity [0,3,4,8,14],
  .capacity [0,3,4,9,10],
  .capacity [0,3,4,9,11]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,3,4,9,12],
  .capacity [0,3,4,9,13],
  .capacity [0,3,4,9,14],
  .capacity [0,3,4,10,11],
  .capacity [0,3,4,10,12],
  .capacity [0,3,4,10,13],
  .capacity [0,3,4,10,14],
  .capacity [0,3,4,10,17],
  .capacity [0,4,6,7,9],
  .capacity [0,4,6,8,10],
  .capacity [0,4,7,8,10],
  .capacity [0,4,7,9,10],
  .capacity [0,4,7,9,14],
  .capacity [0,4,7,9,17],
  .capacity [0,4,7,10,14],
  .capacity [0,4,8,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,4,8,10,12],
  .capacity [0,4,8,10,13],
  .capacity [0,4,8,10,14],
  .capacity [0,4,9,10,14],
  .capacity [0,4,9,11,13],
  .capacity [0,4,9,11,14],
  .capacity [0,4,9,12,14],
  .capacity [0,4,9,13,14],
  .capacity [0,4,9,14,16],
  .capacity [0,4,10,11,13],
  .capacity [0,4,10,11,14],
  .capacity [0,4,10,12,13],
  .capacity [0,4,10,12,14],
  .capacity [0,4,10,12,17],
  .capacity [0,4,10,13,14],
  .capacity [0,4,10,14,17]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,2,3,4,6],
  .capacity [1,2,3,4,7],
  .capacity [1,2,3,4,8],
  .capacity [1,2,3,4,9],
  .capacity [1,2,3,4,10],
  .capacity [1,2,3,4,14],
  .capacity [1,2,3,4,17],
  .capacity [1,2,4,6,9],
  .capacity [1,2,4,6,10],
  .capacity [1,2,4,7,9],
  .capacity [1,2,4,7,10],
  .capacity [1,2,4,8,9],
  .capacity [1,2,4,8,10],
  .capacity [1,2,4,9,10],
  .capacity [1,2,4,9,14],
  .capacity [1,2,4,9,17]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,2,4,10,14],
  .capacity [1,2,4,10,19],
  .capacity [1,2,4,10,20],
  .capacity [1,3,4,6,8],
  .capacity [1,3,4,6,9],
  .capacity [1,3,4,6,10],
  .capacity [1,3,4,7,8],
  .capacity [1,3,4,7,9],
  .capacity [1,3,4,7,10],
  .capacity [1,3,4,8,9],
  .capacity [1,3,4,8,10],
  .capacity [1,3,4,8,14],
  .capacity [1,3,4,8,17],
  .capacity [1,3,4,9,10],
  .capacity [1,3,4,9,14],
  .capacity [1,3,4,10,12]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,3,4,10,13],
  .capacity [1,3,4,10,14],
  .capacity [1,4,6,7,9],
  .capacity [1,4,6,7,10],
  .capacity [1,4,6,8,10],
  .capacity [1,4,6,9,13],
  .capacity [1,4,6,9,14],
  .capacity [1,4,6,10,14],
  .capacity [1,4,7,8,10],
  .capacity [1,4,7,9,10],
  .capacity [1,4,7,9,14],
  .capacity [1,4,7,10,14],
  .capacity [1,4,8,9,10],
  .capacity [1,4,8,10,12],
  .capacity [1,4,8,10,13],
  .capacity [1,4,8,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [1,4,9,10,14],
  .capacity [1,4,9,13,17],
  .capacity [2,3,4,6,10],
  .capacity [2,3,4,6,14],
  .capacity [2,3,4,7,8],
  .capacity [2,3,4,7,9],
  .capacity [2,3,4,7,10],
  .capacity [2,3,4,7,14],
  .capacity [2,3,4,8,9],
  .capacity [2,3,4,8,10],
  .capacity [2,3,4,8,14],
  .capacity [2,3,4,9,10],
  .capacity [2,3,4,9,14],
  .capacity [2,3,4,10,13],
  .capacity [2,3,4,10,14],
  .capacity [2,3,4,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,3,4,10,20],
  .capacity [2,4,6,7,9],
  .capacity [2,4,6,7,10],
  .capacity [2,4,6,8,10],
  .capacity [2,4,6,9,10],
  .capacity [2,4,6,9,14],
  .capacity [2,4,7,8,10],
  .capacity [2,4,7,9,10],
  .capacity [2,4,7,9,11],
  .capacity [2,4,7,9,13],
  .capacity [2,4,7,9,14],
  .capacity [2,4,7,9,17],
  .capacity [2,4,7,10,11],
  .capacity [2,4,7,10,14],
  .capacity [2,4,8,9,10],
  .capacity [2,4,8,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,4,8,10,11],
  .capacity [2,4,8,10,13],
  .capacity [2,4,8,10,14],
  .capacity [2,4,9,10,13],
  .capacity [2,4,9,10,14],
  .capacity [2,4,9,10,19],
  .capacity [2,4,9,12,14],
  .capacity [2,4,10,12,14],
  .capacity [2,8,10,13,14],
  .capacity [3,4,6,7,10],
  .capacity [3,4,6,8,9],
  .capacity [3,4,6,8,10],
  .capacity [3,4,6,9,10],
  .capacity [3,4,6,10,14],
  .capacity [3,4,7,8,10],
  .capacity [3,4,7,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [3,4,7,9,10],
  .capacity [3,4,7,9,14],
  .capacity [3,4,7,10,11],
  .capacity [3,4,7,10,13],
  .capacity [3,4,7,10,14],
  .capacity [3,4,8,9,10],
  .capacity [3,4,8,9,11],
  .capacity [3,4,8,9,13],
  .capacity [3,4,8,9,14],
  .capacity [3,4,8,9,17],
  .capacity [3,4,8,10,11],
  .capacity [3,4,8,10,12],
  .capacity [3,4,8,10,13],
  .capacity [3,4,8,10,14],
  .capacity [3,4,8,12,14],
  .capacity [3,4,8,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [3,4,9,10,12],
  .capacity [3,4,9,10,13],
  .capacity [3,4,9,10,14],
  .capacity [3,4,9,10,16],
  .capacity [3,4,9,10,17],
  .capacity [3,4,9,12,14],
  .capacity [3,4,9,14,16],
  .capacity [3,4,10,12,13],
  .capacity [3,4,10,13,14],
  .capacity [3,4,10,13,18],
  .capacity [3,4,10,13,19],
  .capacity [3,4,10,14,20],
  .capacity [4,6,7,9,14],
  .capacity [4,6,8,10,14],
  .capacity [4,7,8,10,14],
  .capacity [4,7,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [4,7,9,10,16],
  .capacity [4,8,9,10,14],
  .capacity [4,9,12,14,16]
]
set_option maxHeartbeats 0 in
theorem oksource15 : source15.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14,source15].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [-1,-7,-12,-19,-16,21]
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

end FLTrial.K9L000001

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L000001_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000001_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000001_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000001_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000001_16 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 16 = true ↔ a 1 + a 5 = a 6 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(5,1),(6,-1)] (by decide) ⟨16,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L000001_21 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L000001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 21 = true ↔ a 1 + a 7 = a 8 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L000001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(7,1),(8,-1)] (by decide) ⟨21,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L000001 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ a 1 + a 7 = a 8)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hb
  apply FLTrial.K9L000001.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,false), (19,false), (16,false), (21,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9L000001_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9L000001_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9L000001_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9L000001_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9L000001_16 a h0).1 h))
  · exact (br_K9L000001_21 a h0).2 c5

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1_H3_R1.H3 := FLTrial.Step.S9_K9L000001
