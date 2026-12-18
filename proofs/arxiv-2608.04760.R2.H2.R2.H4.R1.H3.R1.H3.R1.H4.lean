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
namespace FLTrial.K9RefinedL00100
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
  scl [-127,-160,-159,-178,-177,-176,-175],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [226,16,17,18],
  scl [227,19,20],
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
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120]
]
noncomputable def baseTableC1 : List Clause := [
  scl [243,121,122,123,124,125,126],
  scl [-223,-224,-226,-227,-228],
  scl [-223,-224,-226,-227,-229],
  scl [-223,-224,-226,-227,-231],
  scl [-223,-224,-226,-227,-232],
  scl [-223,-224,-226,-227,-233],
  scl [-223,-224,-226,-227,-237],
  scl [-223,-224,-226,-227,-240],
  scl [-223,-224,-226,-228,-229],
  scl [-223,-224,-226,-228,-230],
  scl [-223,-224,-226,-228,-231],
  scl [-223,-224,-226,-228,-232],
  scl [-223,-224,-226,-228,-233],
  scl [-223,-224,-226,-228,-237],
  scl [-223,-224,-226,-228,-240],
  scl [-223,-224,-226,-229,-243],
  scl [-223,-224,-226,-233,-243],
  scl [-223,-224,-226,-240,-243],
  scl [-223,-224,-227,-228,-229],
  scl [-223,-224,-227,-228,-230]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-224,-227,-228,-231],
  scl [-223,-224,-227,-228,-232],
  scl [-223,-224,-227,-228,-233],
  scl [-223,-224,-227,-228,-234],
  scl [-223,-224,-227,-228,-235],
  scl [-223,-224,-227,-228,-236],
  scl [-223,-224,-227,-228,-237],
  scl [-223,-224,-227,-228,-238],
  scl [-223,-224,-227,-228,-239],
  scl [-223,-224,-227,-228,-240],
  scl [-223,-224,-227,-228,-241],
  scl [-223,-224,-227,-228,-242],
  scl [-223,-224,-227,-228,-243],
  scl [-223,-224,-227,-229,-233],
  scl [-223,-224,-227,-229,-237],
  scl [-223,-224,-227,-230,-233],
  scl [-223,-224,-227,-231,-233],
  scl [-223,-224,-227,-232,-233],
  scl [-223,-224,-227,-232,-235],
  scl [-223,-224,-227,-232,-236]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-224,-227,-232,-237],
  scl [-223,-224,-227,-233,-234],
  scl [-223,-224,-227,-233,-235],
  scl [-223,-224,-227,-233,-236],
  scl [-223,-224,-227,-233,-237],
  scl [-223,-224,-227,-233,-238],
  scl [-223,-224,-227,-233,-240],
  scl [-223,-224,-227,-237,-240],
  scl [-223,-224,-227,-242,-243],
  scl [-223,-224,-228,-229,-230],
  scl [-223,-224,-228,-229,-232],
  scl [-223,-224,-228,-229,-233],
  scl [-223,-224,-228,-229,-237],
  scl [-223,-224,-228,-229,-242],
  scl [-223,-224,-228,-230,-232],
  scl [-223,-224,-228,-230,-233],
  scl [-223,-224,-228,-230,-237],
  scl [-223,-224,-228,-230,-240],
  scl [-223,-224,-228,-230,-242],
  scl [-223,-224,-228,-231,-232]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-224,-228,-231,-233],
  scl [-223,-224,-228,-231,-237],
  scl [-223,-224,-228,-232,-233],
  scl [-223,-224,-228,-232,-234],
  scl [-223,-224,-228,-232,-236],
  scl [-223,-224,-228,-232,-237],
  scl [-223,-224,-228,-232,-240],
  scl [-223,-224,-228,-232,-242],
  scl [-223,-224,-228,-233,-234],
  scl [-223,-224,-228,-233,-236],
  scl [-223,-224,-228,-233,-237],
  scl [-223,-224,-228,-233,-238],
  scl [-223,-224,-228,-233,-239],
  scl [-223,-224,-228,-233,-240],
  scl [-223,-224,-228,-233,-242],
  scl [-223,-224,-228,-233,-243],
  scl [-223,-224,-228,-234,-237],
  scl [-223,-224,-228,-235,-237],
  scl [-223,-224,-228,-236,-237],
  scl [-223,-224,-228,-237,-240]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-224,-228,-237,-242],
  scl [-223,-224,-228,-240,-242],
  scl [-223,-224,-237,-242,-243],
  scl [-223,-226,-228,-229,-243],
  scl [-223,-226,-228,-232,-243],
  scl [-224,-226,-227,-228,-229],
  scl [-224,-226,-227,-228,-230],
  scl [-224,-226,-227,-228,-231],
  scl [-224,-226,-227,-228,-232],
  scl [-224,-226,-227,-228,-233],
  scl [-224,-226,-227,-228,-234],
  scl [-224,-226,-227,-228,-235],
  scl [-224,-226,-227,-228,-236],
  scl [-224,-226,-227,-228,-237],
  scl [-224,-226,-227,-228,-243],
  scl [-224,-226,-227,-229,-233],
  scl [-224,-226,-227,-229,-237],
  scl [-224,-226,-227,-231,-237],
  scl [-224,-226,-227,-232,-237],
  scl [-224,-226,-227,-232,-243]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-226,-227,-233,-237],
  scl [-224,-226,-227,-233,-243],
  scl [-224,-226,-228,-229,-233],
  scl [-224,-226,-228,-230,-233],
  scl [-224,-226,-228,-231,-233],
  scl [-224,-226,-228,-232,-233],
  scl [-224,-226,-228,-232,-240],
  scl [-224,-226,-228,-232,-243],
  scl [-224,-226,-228,-233,-237],
  scl [-224,-226,-228,-233,-240],
  scl [-224,-226,-228,-233,-242],
  scl [-224,-226,-228,-237,-240],
  scl [-224,-226,-228,-237,-243],
  scl [-224,-226,-228,-242,-243],
  scl [-224,-226,-233,-240,-243],
  scl [-224,-227,-228,-229,-230],
  scl [-224,-227,-228,-229,-231],
  scl [-224,-227,-228,-229,-232],
  scl [-224,-227,-228,-229,-233],
  scl [-224,-227,-228,-229,-234]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-224,-227,-228,-229,-235],
  scl [-224,-227,-228,-229,-236],
  scl [-224,-227,-228,-229,-237],
  scl [-224,-227,-228,-229,-240],
  scl [-224,-227,-228,-229,-243],
  scl [-224,-227,-228,-230,-231],
  scl [-224,-227,-228,-230,-232],
  scl [-224,-227,-228,-230,-233],
  scl [-224,-227,-228,-230,-234],
  scl [-224,-227,-228,-230,-235],
  scl [-224,-227,-228,-230,-236],
  scl [-224,-227,-228,-230,-237],
  scl [-224,-227,-228,-230,-243],
  scl [-224,-227,-228,-231,-232],
  scl [-224,-227,-228,-231,-233],
  scl [-224,-227,-228,-231,-234],
  scl [-224,-227,-228,-231,-235],
  scl [-224,-227,-228,-231,-237],
  scl [-224,-227,-228,-231,-243],
  scl [-224,-227,-228,-232,-233]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-224,-227,-228,-232,-234],
  scl [-224,-227,-228,-232,-235],
  scl [-224,-227,-228,-232,-236],
  scl [-224,-227,-228,-232,-237],
  scl [-224,-227,-228,-233,-234],
  scl [-224,-227,-228,-233,-235],
  scl [-224,-227,-228,-233,-236],
  scl [-224,-227,-228,-233,-237],
  scl [-224,-227,-228,-233,-240],
  scl [-224,-227,-228,-233,-242],
  scl [-224,-227,-228,-233,-243],
  scl [-224,-227,-228,-234,-243],
  scl [-224,-227,-228,-236,-243],
  scl [-224,-227,-228,-237,-243],
  scl [-224,-227,-229,-232,-236],
  scl [-224,-227,-229,-232,-237],
  scl [-224,-227,-229,-233,-237],
  scl [-224,-227,-229,-233,-243],
  scl [-224,-227,-229,-234,-237],
  scl [-224,-227,-229,-235,-237]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-224,-227,-229,-236,-237],
  scl [-224,-227,-230,-232,-233],
  scl [-224,-227,-230,-232,-237],
  scl [-224,-227,-230,-233,-237],
  scl [-224,-227,-230,-233,-243],
  scl [-224,-227,-231,-232,-237],
  scl [-224,-227,-231,-233,-237],
  scl [-224,-227,-232,-233,-237],
  scl [-224,-227,-232,-233,-243],
  scl [-224,-227,-232,-234,-237],
  scl [-224,-227,-232,-236,-237],
  scl [-224,-227,-232,-237,-243],
  scl [-224,-227,-232,-242,-243],
  scl [-224,-227,-233,-235,-237],
  scl [-224,-227,-233,-237,-243],
  scl [-224,-227,-233,-242,-243],
  scl [-224,-227,-237,-242,-243],
  scl [-224,-228,-229,-230,-233],
  scl [-224,-228,-229,-231,-233],
  scl [-224,-228,-229,-232,-233]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-224,-228,-229,-232,-240],
  scl [-224,-228,-229,-233,-237],
  scl [-224,-228,-229,-233,-240],
  scl [-224,-228,-229,-233,-242],
  scl [-224,-228,-229,-233,-243],
  scl [-224,-228,-229,-237,-240],
  scl [-224,-228,-230,-231,-233],
  scl [-224,-228,-230,-232,-233],
  scl [-224,-228,-230,-232,-240],
  scl [-224,-228,-230,-233,-237],
  scl [-224,-228,-230,-233,-240],
  scl [-224,-228,-230,-233,-242],
  scl [-224,-228,-230,-237,-240],
  scl [-224,-228,-230,-242,-243],
  scl [-224,-228,-231,-232,-233],
  scl [-224,-228,-231,-232,-240],
  scl [-224,-228,-231,-233,-240],
  scl [-224,-228,-231,-237,-240],
  scl [-224,-228,-231,-242,-243],
  scl [-224,-228,-232,-233,-235]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-224,-228,-232,-233,-236],
  scl [-224,-228,-232,-233,-237],
  scl [-224,-228,-232,-233,-240],
  scl [-224,-228,-232,-233,-242],
  scl [-224,-228,-233,-236,-240],
  scl [-224,-228,-233,-237,-240],
  scl [-224,-228,-233,-237,-242],
  scl [-224,-228,-233,-237,-243],
  scl [-224,-229,-240,-242,-243],
  scl [-226,-228,-231,-233,-243],
  scl [-228,-233,-237,-242,-243],
  scl [-1],
  scl [-7],
  scl [12],
  scl [-19],
  scl [-28]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [12,8], ⟨0, 0, [(8,-1),(12,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [32,12], ⟨0, 0, [(12,-1),(32,1)]⟩),
  (scl [92,33,22,12], ⟨0, 0, [(22,1),(33,-1),(92,-1)]⟩),
  (scl [33,16,12,-127], ⟨127, 1, [(12,1),(16,1),(33,-1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [23,12,-28], ⟨28, 1, [(12,1),(23,-1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩),
  (scl [12,9], ⟨0, 0, [(9,-1),(12,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [36,27], ⟨0, 0, [(27,1),(36,-1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [51,127,20], ⟨0, 0, [(20,-1),(51,-1),(127,1)]⟩),
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [35,30,20], ⟨0, 0, [(20,-1),(30,1),(35,1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [45,35,12], ⟨0, 0, [(12,1),(35,-1),(45,-1)]⟩),
  (scl [41,36,12], ⟨0, 0, [(36,1),(41,1)]⟩),
  (scl [49,36,16,12], ⟨0, 0, [(36,1),(49,-1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [49,35,16,12], ⟨0, 0, [(16,1),(35,-1),(49,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [75,55,16,12], ⟨0, 0, [(12,1),(55,-1),(75,-1)]⟩),
  (scl [72,55,50,12], ⟨0, 0, [(50,1),(55,-1),(72,-1)]⟩),
  (scl [72,56,50,12], ⟨0, 0, [(50,1),(56,1),(72,-1)]⟩),
  (scl [57,68,12], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [60,70,12], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [63,66,50,12], ⟨0, 0, [(50,-1),(63,1),(66,1)]⟩),
  (scl [72,63,12], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [73,54,16,12], ⟨0, 0, [(54,-1),(73,1)]⟩),
  (scl [72,51,56,12], ⟨0, 0, [(51,-1),(56,1),(72,-1)]⟩),
  (scl [63,51,66,12], ⟨0, 0, [(51,1),(63,1),(66,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [74,81,45,16], ⟨0, 0, [(45,1),(74,1),(81,1)]⟩),
  (scl [45,12,-34], ⟨34, 1, [(12,1),(45,-1)]⟩),
  (scl [81,-61,48,45,16,12], ⟨61, 1, [(12,-1),(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [81,-1,48,45,16], ⟨1, 1, [(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [21,16,-126], ⟨126, 1, [(16,1),(21,-1)]⟩),
  (scl [60,66,21,12], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [42,21,12,-34], ⟨34, 1, [(12,1),(21,-1),(42,1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [73,55,16,12], ⟨0, 0, [(55,-1),(73,1)]⟩),
  (scl [77,55,16,12], ⟨0, 0, [(16,1),(55,-1),(77,-1)]⟩),
  (scl [70,56,12], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [72,57,12], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [80,55,16,12], ⟨0, 0, [(12,1),(55,-1),(80,-1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [103,117,12], ⟨0, 0, [(103,1),(117,-1)]⟩),
  (scl [63,68,20,12], ⟨0, 0, [(12,1),(20,-1),(63,1),(68,-1)]⟩),
  (scl [56,81,41,12], ⟨0, 0, [(41,1),(56,1),(81,-1)]⟩),
  (scl [70,55,12], ⟨0, 0, [(12,1),(55,-1),(70,-1)]⟩),
  (scl [65,55,12], ⟨0, 0, [(55,-1),(65,1)]⟩),
  (scl [52,12], ⟨0, 0, [(12,-1),(52,1)]⟩),
  (scl [70,34,12], ⟨0, 0, [(12,1),(34,-1),(70,-1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [72,62,17,12], ⟨0, 0, [(12,1),(17,-1),(62,1),(72,-1)]⟩),
  (scl [71,56,42,17,12], ⟨0, 0, [(12,1),(17,-2),(42,1),(56,1),(71,-1)]⟩),
  (scl [74,55,12], ⟨0, 0, [(55,-1),(74,1)]⟩),
  (scl [75,55,12], ⟨0, 0, [(12,1),(55,-1),(75,-1)]⟩),
  (scl [77,59,17,12], ⟨0, 0, [(12,1),(17,-1),(59,1),(77,-1)]⟩),
  (scl [74,56,12], ⟨0, 0, [(56,1),(74,1)]⟩),
  (scl [60,64,12], ⟨0, 0, [(60,1),(64,1)]⟩),
  (scl [60,73,12], ⟨0, 0, [(60,1),(73,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [60,77,12], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [73,63,127,12], ⟨0, 0, [(63,1),(73,1)]⟩),
  (scl [63,78,12], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩),
  (scl [62,66,50,17,12], ⟨0, 0, [(12,1),(17,-1),(50,-1),(62,1),(66,1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [71,51,56,12], ⟨0, 0, [(51,-1),(56,1),(71,-1)]⟩),
  (scl [51,56,78,12], ⟨0, 0, [(51,-1),(56,1),(78,-1)]⟩),
  (scl [51,78,55,12], ⟨0, 0, [(12,1),(51,-1),(55,-1),(78,-1)]⟩),
  (scl [56,78,50,12], ⟨0, 0, [(50,1),(56,1),(78,-1)]⟩),
  (scl [60,75,51,127,12], ⟨0, 0, [(12,1),(51,1),(60,1),(75,-1),(127,-1)]⟩),
  (scl [75,63,51,12], ⟨0, 0, [(51,1),(63,1),(75,-1)]⟩),
  (scl [60,74,127,50,12], ⟨0, 0, [(12,1),(50,-1),(60,1),(74,1),(127,-1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [63,81,50,41,12], ⟨0, 0, [(41,1),(50,-1),(63,1),(81,-1)]⟩),
  (scl [63,127,81,50,16,12], ⟨0, 0, [(12,1),(16,1),(50,-1),(63,1),(81,-1),(127,-1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [127,12,-37], ⟨37, 1, [(12,-1),(127,1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [72,75,51,16], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [51,127,81,-71,16], ⟨71, 1, [(16,-1),(51,-1),(81,1),(127,1)]⟩),
  (scl [12,11], ⟨0, 0, [(11,-1),(12,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [37,27,17], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [54,34], ⟨0, 0, [(34,-1),(54,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [34,29,17], ⟨0, 0, [(17,-1),(29,1),(34,1)]⟩),
  (scl [56,68,29], ⟨0, 0, [(29,1),(56,-1),(68,1)]⟩),
  (scl [68,55,29], ⟨0, 0, [(29,1),(55,1),(68,1)]⟩),
  (scl [63,51,68,29], ⟨0, 0, [(29,1),(51,-1),(63,-1),(68,1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩),
  (scl [51,55,-61,17], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩),
  (scl [60,39], ⟨0, 0, [(39,1),(60,-1)]⟩),
  (scl [54,39], ⟨0, 0, [(39,1),(54,1)]⟩),
  (scl [81,55,39], ⟨0, 0, [(39,1),(55,1),(81,1)]⟩),
  (scl [68,81,17], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [57,81,17], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [51,66,17], ⟨0, 0, [(17,-1),(51,1),(66,1)]⟩),
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [41,18], ⟨0, 0, [(18,-1),(41,1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [65,2,25], ⟨0, 0, [(25,-1),(65,1)]⟩),
  (scl [12,10], ⟨0, 0, [(10,-1),(12,1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [68,2,18], ⟨0, 0, [(2,-1),(18,1),(68,1)]⟩),
  (scl [71,2,24,-37], ⟨37, 1, [(2,1),(24,-1),(71,-1)]⟩),
  (scl [18,6], ⟨0, 0, [(6,-1),(18,1)]⟩),
  (scl [55,35], ⟨0, 0, [(35,-1),(55,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [51,102,2], ⟨0, 0, [(2,-1),(51,1),(102,1)]⟩),
  (scl [51,103,2], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [34,30,18], ⟨0, 0, [(18,-1),(30,1),(34,1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [2,36,24], ⟨0, 0, [(2,-1),(24,1),(36,1)]⟩),
  (scl [34,29,18], ⟨0, 0, [(18,-1),(29,1),(34,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [44,35,12], ⟨0, 0, [(12,1),(35,-1),(44,-1)]⟩),
  (scl [51,2,35,24,18,12], ⟨0, 0, [(12,1),(35,-1),(51,-1)]⟩),
  (scl [2,22], ⟨0, 0, [(2,-1),(22,1)]⟩),
  (scl [66,18], ⟨0, 0, [(18,-1),(66,1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [-72,2,37,25], ⟨72, 1, [(2,1),(25,-1),(37,-1)]⟩),
  (scl [4,12], ⟨0, 0, [(4,-1),(12,1)]⟩),
  (scl [3,12], ⟨0, 0, [(3,-1),(12,1)]⟩),
  (scl [5,12], ⟨0, 0, [(5,-1),(12,1)]⟩),
  (scl [44,24,12], ⟨0, 0, [(12,1),(24,-1),(44,-1)]⟩),
  (scl [44,34,12], ⟨0, 0, [(12,1),(34,-1),(44,-1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [47,45,21], ⟨0, 0, [(21,-1),(45,1),(47,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [56,78,33,21], ⟨0, 0, [(33,1),(56,1),(78,-1)]⟩),
  (scl [73,47,21], ⟨0, 0, [(47,-1),(73,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [77,47,21], ⟨0, 0, [(21,1),(47,-1),(77,-1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (scl [59,-71,34,17], ⟨71, 1, [(17,-1),(34,1),(59,1)]⟩),
  (scl [59,-61,42,20], ⟨61, 1, [(20,-1),(42,1),(59,1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (scl [33,26,20], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [70,63,49,42,33,20,17], ⟨0, 0, [(17,-1),(33,1),(63,1),(70,-1)]⟩),
  (scl [53,33], ⟨0, 0, [(33,-1),(53,1)]⟩),
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩),
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [98,49,44,22,20,17], ⟨0, 0, [(20,-1),(22,1),(98,-1)]⟩),
  (scl [49,44,33,29,17], ⟨0, 0, [(17,-1),(29,2),(33,1),(49,-1)]⟩),
  (scl [71,94,49,44,17], ⟨0, 0, [(17,-1),(94,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [71,96,49,20,17], ⟨0, 0, [(17,1),(20,-1),(49,1),(71,1),(96,-1)]⟩),
  (scl [70,59,49,44,33,17], ⟨0, 0, [(17,-1),(33,1),(59,1),(70,-1)]⟩),
  (scl [70,82,44,22,17], ⟨0, 0, [(22,1),(44,1),(82,1)]⟩),
  (scl [70,83,49,44,22,17], ⟨0, 0, [(17,-2),(22,1),(83,1)]⟩),
  (scl [70,95,49,44,22,20,17], ⟨0, 0, [(20,-2),(22,1),(95,1)]⟩),
  (scl [70,99,49,22,17], ⟨0, 0, [(17,-1),(22,1),(99,-1)]⟩),
  (scl [49,44,20,16], ⟨0, 0, [(16,1),(20,-1),(44,1),(49,-1)]⟩),
  (scl [53,37,16], ⟨0, 0, [(16,-1),(37,1),(53,1)]⟩),
  (scl [62,78,49,33], ⟨0, 0, [(33,1),(49,1),(62,1),(78,-1)]⟩),
  (scl [60,78,33], ⟨0, 0, [(33,1),(60,1),(78,-1)]⟩),
  (scl [65,49,16], ⟨0, 0, [(16,-1),(49,1),(65,1)]⟩),
  (scl [54,-61,47,21,16], ⟨61, 1, [(16,1),(21,-1),(47,1),(54,-1)]⟩),
  (scl [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [51,69,21,16], ⟨0, 0, [(16,-1),(21,1),(51,1),(69,-1)]⟩),
  (scl [65,47,21,16], ⟨0, 0, [(16,-1),(21,1),(47,-1),(65,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [75,81,46], ⟨0, 0, [(46,1),(75,1),(81,-1)]⟩),
  (scl [73,46], ⟨0, 0, [(46,-1),(73,1)]⟩),
  (scl [51,102,22,21], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩),
  (scl [51,103,22,21], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [51,104,22], ⟨0, 0, [(22,1),(51,1),(104,-1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [59,-71,33,16], ⟨71, 1, [(16,-1),(33,1),(59,1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [81,97,41,22,16], ⟨0, 0, [(22,1),(41,-1),(81,1),(97,-1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [60,81,41,21], ⟨0, 0, [(21,-1),(41,1),(60,1),(81,-1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [51,37,21,13], ⟨0, 0, [(13,-1),(21,1),(37,-1),(51,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [51,102,142,22], ⟨0, 0, [(22,1),(51,1),(102,1),(142,-2)]⟩),
  (scl [51,103,142,22], ⟨0, 0, [(22,1),(51,1),(103,-1),(142,-1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [70,2,17,-28], ⟨28, 1, [(2,-1),(17,1),(70,1)]⟩),
  (scl [51,69,20,17], ⟨0, 0, [(17,-1),(20,1),(51,1),(69,-1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [81,2,21], ⟨0, 0, [(2,-1),(21,1),(81,1)]⟩),
  (scl [2,39,25], ⟨0, 0, [(2,-1),(25,1),(39,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [17,6], ⟨0, 0, [(6,-1),(17,1)]⟩),
  (scl [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (scl [127,-8,29], ⟨8, 1, [(29,-1),(127,1)]⟩),
  (scl [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩),
  (scl [159,2,-127], ⟨127, 1, [(2,-1),(159,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [157,13,-159], ⟨159, 1, [(13,-1),(157,1)]⟩),
  (scl [127,2,-159], ⟨159, 1, [(2,1),(127,1)]⟩),
  (scl [127,81,102], ⟨0, 0, [(81,1),(102,1)]⟩),
  (scl [42,30,20], ⟨0, 0, [(20,-1),(30,1),(42,1)]⟩),
  (scl [142,2,-28], ⟨28, 1, [(2,-1),(142,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [72,83,22], ⟨0, 0, [(22,1),(72,1),(83,1)]⟩),
  (scl [72,88,47,22,21], ⟨0, 0, [(72,1),(88,-1)]⟩),
  (scl [72,85,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(85,-1)]⟩),
  (scl [72,89,22], ⟨0, 0, [(22,1),(72,1),(89,-1)]⟩),
  (scl [72,82,47,22,21], ⟨0, 0, [(22,1),(72,1),(82,1)]⟩),
  (scl [72,84,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(84,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [72,86,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(86,-1)]⟩),
  (scl [87,47,22], ⟨0, 0, [(22,-1),(47,1),(87,1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [71,57,20], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [80,127,20], ⟨0, 0, [(20,-1),(80,-1),(127,1)]⟩),
  (scl [127,103,20], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  (scl [80,67,17], ⟨0, 0, [(67,1),(80,-1)]⟩),
  (scl [71,73,127,17], ⟨0, 0, [(17,-2),(73,1),(127,1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [50,26,17], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [127,81,159,50], ⟨0, 0, [(50,1),(81,1),(127,1),(159,-1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [104,142,22,21], ⟨0, 0, [(21,-1),(22,1),(104,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [45,44], ⟨0, 0, [(44,-1),(45,1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [81,142,50], ⟨0, 0, [(50,1),(81,1),(142,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [34,30,20], ⟨0, 0, [(20,-1),(30,1),(34,1)]⟩),
  (scl [127,159,34,-176], ⟨176, 1, [(34,1),(127,1),(159,1)]⟩),
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [43,39,20,12], ⟨0, 0, [(12,1),(20,-1),(39,1),(43,-1)]⟩),
  (scl [77,56,16,12], ⟨0, 0, [(56,1),(77,-1)]⟩),
  (scl [73,56,16,12], ⟨0, 0, [(56,1),(73,1)]⟩),
  (scl [60,69,12], ⟨0, 0, [(60,1),(69,-1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [48,44,20,17], ⟨0, 0, [(17,-1),(20,1),(44,-1),(48,1)]⟩),
  (scl [62,81,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-2),(62,1),(81,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [57,81,16,12], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [127,81,55,16,12], ⟨0, 0, [(12,1),(16,1),(55,-1),(81,-1),(127,-1)]⟩),
  (scl [72,73,37,12], ⟨0, 0, [(72,1),(73,1)]⟩),
  (scl [44,36,12], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [62,65,49,12], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [60,75,20,17,12], ⟨0, 0, [(12,1),(20,-1),(60,1),(75,-1)]⟩),
  (scl [58,-75,20,12], ⟨75, 1, [(12,1),(20,-1),(58,1)]⟩),
  (scl [54,-70,12], ⟨70, 1, [(12,1),(54,-1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [51,54,103,22,17,12], ⟨0, 0, [(17,-1),(22,1),(51,1),(103,-1)]⟩),
  (scl [51,54,102,22,17,12], ⟨0, 0, [(17,-2),(22,1),(51,1),(102,1)]⟩),
  (scl [51,56,68,49,20,12], ⟨0, 0, [(12,1),(20,-1),(49,-1),(56,1),(68,-1)]⟩),
  (scl [60,76,51,49,20,17,12], ⟨0, 0, [(12,1),(20,-1),(49,-1),(60,1),(76,-1)]⟩),
  (scl [104,86,17], ⟨0, 0, [(86,1),(104,-1)]⟩),
  (scl [49,2,17,12,-157], ⟨157, 1, [(2,1),(12,1),(17,1),(49,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [2,20,-97], ⟨97, 1, [(2,1),(20,-1)]⟩),
  (scl [51,24,20,17,12], ⟨0, 0, [(12,1),(17,1),(20,-1),(24,-1),(51,-1)]⟩),
  (scl [51,49,29,20,12], ⟨0, 0, [(12,1),(20,-1),(29,2),(49,-1),(51,-1)]⟩),
  (scl [51,53,20,17,12], ⟨0, 0, [(12,-1),(17,-1),(20,1),(51,1),(53,1)]⟩),
  (scl [58,12,-142], ⟨142, 1, [(12,1),(58,1)]⟩),
  (scl [51,64,20,17], ⟨0, 0, [(17,-1),(64,1)]⟩),
  (scl [51,119,49,20,12], ⟨0, 0, [(12,1),(20,-1),(49,-1),(51,1),(119,-2)]⟩),
  (scl [51,118,49,20,12], ⟨0, 0, [(12,1),(20,-1),(49,-1),(51,1),(118,-2)]⟩),
  (scl [116,51,54,49,20,17,12], ⟨0, 0, [(12,1),(20,-2),(116,1)]⟩),
  (scl [51,54,117,49,20,17,12], ⟨0, 0, [(12,1),(20,-1),(117,-1)]⟩),
  (scl [76,62,51,49,20,17,12], ⟨0, 0, [(12,1),(20,-1),(62,1),(76,-1)]⟩),
  (scl [60,71,49,12], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [100,49,22], ⟨0, 0, [(22,1),(49,1),(100,-1)]⟩),
  (scl [157,2,30,12], ⟨0, 0, [(2,1),(12,2),(30,1),(157,-1)]⟩),
  (scl [157,2,35,20,12], ⟨0, 0, [(2,1),(12,2),(20,1),(35,-1),(157,-1)]⟩),
  (scl [157,2,36,20,12], ⟨0, 0, [(2,1),(12,2),(36,1),(157,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [157,2,31,17,12], ⟨0, 0, [(2,1),(12,2),(31,1),(157,-1)]⟩),
  (scl [157,-49,2,17,12], ⟨49, 1, [(2,-1),(12,-1),(17,-1),(157,1)]⟩),
  (scl [2,36,30,20], ⟨0, 0, [(2,-1),(20,1),(30,-1),(36,1)]⟩),
  (scl [35,31,20], ⟨0, 0, [(20,-1),(31,1),(35,1)]⟩),
  (scl [48,35,12], ⟨0, 0, [(12,1),(35,-1),(48,-1)]⟩),
  (scl [48,30,20,12], ⟨0, 0, [(12,1),(20,-1),(30,1),(48,-1)]⟩),
  (scl [73,2,24,17,12], ⟨0, 0, [(12,1),(17,-1),(24,-1),(73,1)]⟩),
  (scl [78,119,2,20,12], ⟨0, 0, [(12,1),(20,-1),(119,-1)]⟩),
  (scl [78,118,2,20,12], ⟨0, 0, [(12,1),(20,-1),(118,-1)]⟩),
  (scl [116,78,48,2,12], ⟨0, 0, [(2,-2),(12,1),(48,1),(116,1)]⟩),
  (scl [78,117,48,2,12], ⟨0, 0, [(2,-1),(12,1),(48,1),(117,-1)]⟩),
  (scl [-55,2,24,20], ⟨55, 1, [(2,-1),(20,1),(24,1)]⟩),
  (scl [78,48,2,24,20,17,12,-177], ⟨177, 1, [(2,1),(12,1),(17,1),(20,3),(24,1),(48,3),(78,1)]⟩),
  (scl [78,48,2,24,20,17,12,-175], ⟨175, 1, [(2,1),(12,1),(17,1),(20,5),(24,1),(48,3),(78,1)]⟩),
  (scl [48,2,20,12,-178], ⟨178, 1, [(2,1),(12,1),(20,1),(48,1)]⟩),
  (scl [48,2,20,-159], ⟨159, 1, [(2,1),(20,1),(48,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [-67,2,24,20,12], ⟨67, 1, [(2,1),(12,1),(20,-1),(24,-1)]⟩),
  (scl [78,48,2,24,20,17,12,-160], ⟨160, 1, [(2,1),(12,1),(17,1),(20,1),(24,-1),(48,1),(78,1)]⟩),
  (scl [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (scl [104,2,20], ⟨0, 0, [(2,1),(20,-1),(104,-1)]⟩),
  (scl [2,38,24], ⟨0, 0, [(2,-1),(24,1),(38,1)]⟩),
  (scl [62,2,12], ⟨0, 0, [(2,-1),(12,1),(62,1)]⟩),
  (scl [57,2,17,12], ⟨0, 0, [(2,-1),(12,1),(57,1)]⟩),
  (scl [116,2,35,17,12], ⟨0, 0, [(12,2),(17,-2),(35,-1),(116,1)]⟩),
  (scl [66,38,20,12], ⟨0, 0, [(12,1),(20,-2),(38,1),(66,1)]⟩),
  (scl [68,2,20], ⟨0, 0, [(2,-1),(20,1),(68,1)]⟩),
  (scl [38,26,20], ⟨0, 0, [(20,1),(26,-1),(38,-1)]⟩),
  (scl [142,35,20,12], ⟨0, 0, [(12,1),(20,1),(35,-1),(142,-1)]⟩),
  (scl [142,38,12], ⟨0, 0, [(12,1),(38,1),(142,-1)]⟩),
  (scl [43,33,20,12], ⟨0, 0, [(12,-1),(33,1),(43,1)]⟩),
  (scl [142,-54,17,12], ⟨54, 1, [(12,1),(17,1),(142,-1)]⟩),
  (scl [81,-71,20,17], ⟨71, 1, [(17,-1),(20,1),(81,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [43,2,24,20,12], ⟨0, 0, [(2,-1),(12,-1),(20,1),(24,1),(43,1)]⟩),
  (scl [71,78,117,2,24,20,17,12], ⟨0, 0, [(12,2),(20,-1),(24,-1),(117,-1)]⟩),
  (scl [71,78,118,24,20,17], ⟨0, 0, [(17,1),(20,-1),(71,1),(118,-1)]⟩),
  (scl [71,104,20,17], ⟨0, 0, [(17,1),(20,-1),(71,1),(104,-1)]⟩),
  (scl [71,78,102,24,20,17,12], ⟨0, 0, [(12,1),(20,-1),(24,-1),(102,1)]⟩),
  (scl [71,78,103,24,20,17,12], ⟨0, 0, [(12,1),(17,1),(20,-1),(24,-1),(103,-1)]⟩),
  (scl [71,78,91,37,22,17,12], ⟨0, 0, [(12,1),(17,-2),(22,1),(37,1),(91,-1)]⟩),
  (scl [71,78,92,37,22,17,12], ⟨0, 0, [(12,1),(17,-2),(22,1),(37,1),(92,-1)]⟩),
  (scl [71,78,87,37,22,20,17,12], ⟨0, 0, [(12,1),(17,-1),(20,-1),(22,1),(37,1),(87,-1)]⟩),
  (scl [71,78,83,37,22,17,12], ⟨0, 0, [(12,2),(17,-4),(22,1),(37,2),(83,1)]⟩),
  (scl [71,78,89,37,22,17,12], ⟨0, 0, [(12,2),(17,-3),(22,1),(37,2),(89,-1)]⟩),
  (scl [71,82,37,22,12], ⟨0, 0, [(22,1),(71,1),(82,1)]⟩),
  (scl [71,84,37,22,20,12], ⟨0, 0, [(12,2),(20,-4),(22,1),(37,2),(71,1),(84,1)]⟩),
  (scl [71,86,37,22,20,12], ⟨0, 0, [(12,1),(20,-2),(22,1),(37,1),(71,1),(86,-1)]⟩),
  (scl [71,88,37,22,12], ⟨0, 0, [(22,1),(71,1),(88,-1)]⟩),
  (scl [93,37,22,17,12], ⟨0, 0, [(12,1),(17,-2),(22,1),(37,1),(93,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [71,85,37,22,20,12], ⟨0, 0, [(12,2),(20,-3),(22,1),(37,2),(71,1),(85,-1)]⟩),
  (scl [71,78,117,37,24,20,17,12], ⟨0, 0, [(12,2),(17,-1),(20,-1),(37,1),(117,-1)]⟩),
  (scl [71,73,37,17,12], ⟨0, 0, [(12,1),(17,-2),(37,1),(73,1)]⟩),
  (scl [71,116,78,37,24,20,17,12], ⟨0, 0, [(12,2),(17,-2),(20,-1),(37,1),(116,1)]⟩),
  (scl [59,78,49,33,17,12], ⟨0, 0, [(17,-1),(33,1),(59,1),(78,-1)]⟩),
  (scl [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (scl [120,20,12], ⟨0, 0, [(12,1),(20,-1),(120,-1)]⟩),
  (scl [101,33,22,17,12], ⟨0, 0, [(17,-1),(22,1),(101,-1)]⟩),
  (scl [142,-70,17], ⟨70, 1, [(17,-1),(142,1)]⟩),
  (scl [103,49,2,20], ⟨0, 0, [(2,1),(20,-1),(103,-1)]⟩),
  (scl [2,36,26], ⟨0, 0, [(2,-1),(26,1),(36,1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩),
  (scl [55,38,20], ⟨0, 0, [(20,-1),(38,1),(55,1)]⟩),
  (scl [102,159,20], ⟨0, 0, [(20,-1),(102,1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [53,30], ⟨0, 0, [(30,1),(53,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [45,27,20,17], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [72,2,17], ⟨0, 0, [(2,-1),(17,1),(72,1)]⟩),
  (scl [71,90], ⟨0, 0, [(71,1),(90,-1)]⟩),
  (scl [141,31,17], ⟨0, 0, [(17,1),(31,2),(141,-1)]⟩),
  (scl [53,24], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [65,17], ⟨0, 0, [(17,-1),(65,1)]⟩),
  (scl [78,-75,42,17], ⟨75, 1, [(17,1),(42,-1),(78,1)]⟩),
  (scl [78,42,2,20,17,-28], ⟨28, 1, [(2,-1),(17,1),(20,1),(42,-1),(78,1)]⟩),
  (scl [105,-78,2,20], ⟨78, 1, [(2,1),(20,-1),(105,-1)]⟩),
  (scl [51,39,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-2),(39,1),(51,-1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [20,6], ⟨0, 0, [(6,-1),(20,1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [37,26,20], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [72,62,49,38], ⟨0, 0, [(38,1),(49,-1),(62,-1),(72,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [142,-75,20], ⟨75, 1, [(20,-1),(142,1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [81,49,20,-142], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [40,35,20], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [51,105,2,-142], ⟨142, 1, [(2,1),(51,1),(105,-1)]⟩),
  (scl [44,25,12], ⟨0, 0, [(12,1),(25,-1),(44,-1)]⟩),
  (scl [60,49,2,24], ⟨0, 0, [(2,-1),(24,1),(60,1)]⟩),
  (scl [59,2,33], ⟨0, 0, [(2,-1),(33,1),(59,1)]⟩),
  (scl [65,41], ⟨0, 0, [(41,-1),(65,1)]⟩),
  (scl [2,38,29,16], ⟨0, 0, [(2,-1),(16,1),(29,-1),(38,1)]⟩),
  (scl [49,29,20,12], ⟨0, 0, [(12,1),(20,-1),(29,1),(49,-1)]⟩),
  (scl [-60,2,25], ⟨60, 1, [(2,1),(25,-1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [63,2,16,12], ⟨0, 0, [(2,-2),(12,1),(16,1),(63,1)]⟩),
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [73,34,16,12], ⟨0, 0, [(34,-1),(73,1)]⟩),
  (scl [78,117,2,29,20,12], ⟨0, 0, [(12,2),(20,-2),(29,1),(117,-1)]⟩),
  (scl [116,78,2,29,20,12], ⟨0, 0, [(12,2),(20,-3),(29,1),(116,1)]⟩),
  (scl [51,34,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-1),(34,-1),(51,-1)]⟩),
  (scl [41,38,20,12], ⟨0, 0, [(12,1),(20,-2),(38,1),(41,1)]⟩),
  (scl [49,30,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-2),(30,1),(49,-1)]⟩),
  (scl [49,27,16,12], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,16,12], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [127,78,81,97,22,20], ⟨0, 0, [(20,-1),(22,2),(78,1),(81,1),(97,-2)]⟩),
  (scl [127,78,94,22], ⟨0, 0, [(22,1),(78,1),(94,1)]⟩),
  (scl [127,78,100,22], ⟨0, 0, [(78,1),(100,-1)]⟩),
  (scl [127,78,81,95,22,20], ⟨0, 0, [(20,-4),(22,1),(95,1),(127,2)]⟩),
  (scl [127,78,99,22], ⟨0, 0, [(78,1),(99,-1)]⟩),
  (scl [127,78,81,96,22,20], ⟨0, 0, [(20,-3),(22,1),(96,-1),(127,2)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [127,101,22,20], ⟨0, 0, [(20,-2),(22,1),(101,-1),(127,1)]⟩),
  (scl [60,100,24], ⟨0, 0, [(24,1),(60,1),(100,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [142,-69,16], ⟨69, 1, [(16,-1),(142,1)]⟩),
  (scl [51,45,20,16], ⟨0, 0, [(16,1),(20,-1),(45,1),(51,-1)]⟩),
  (scl [72,2,16], ⟨0, 0, [(2,-1),(16,1),(72,1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [41,2,-89], ⟨89, 1, [(2,1),(41,-1)]⟩),
  (scl [75,47,2], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  (scl [72,51,42,2], ⟨0, 0, [(2,-1),(42,1),(51,1),(72,1)]⟩),
  (scl [71,81,50,44], ⟨0, 0, [(44,1),(50,1),(71,-1),(81,1)]⟩),
  (scl [70,81,50,49,44], ⟨0, 0, [(44,1),(49,1),(50,1),(70,-1),(81,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [68,78,21], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [60,71,47,21], ⟨0, 0, [(21,-1),(47,1),(60,1),(71,-1)]⟩),
  (scl [65,42,21], ⟨0, 0, [(42,-1),(65,1)]⟩),
  (scl [70,42,21], ⟨0, 0, [(21,1),(42,-1),(70,-1)]⟩),
  (scl [51,142,21], ⟨0, 0, [(21,1),(51,1),(142,-1)]⟩),
  (scl [69,90,29,12], ⟨0, 0, [(29,1),(69,-1),(90,1)]⟩),
  (scl [51,29,21,12], ⟨0, 0, [(12,1),(21,-1),(29,1),(51,-1)]⟩),
  (scl [98,48,22], ⟨0, 0, [(22,1),(48,1),(98,-1)]⟩),
  (scl [49,36,21,12], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [43,26,12], ⟨0, 0, [(12,1),(26,-1),(43,-1)]⟩),
  (scl [46,25,16,12], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [34,12,-45], ⟨45, 1, [(12,1),(34,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [67,-55,12], ⟨55, 1, [(12,1),(67,-1)]⟩),
  (scl [68,-63,21,12], ⟨63, 1, [(12,-1),(21,1),(68,1)]⟩),
  (scl [62,81,21,16,12], ⟨0, 0, [(12,1),(21,-1),(62,1),(81,-1)]⟩),
  (scl [61,-1,12], ⟨1, 1, [(12,1),(61,1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [101,41,16,-28], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [60,72,16,-33], ⟨33, 1, [(16,1),(60,-1),(72,1)]⟩),
  (scl [49,25,16], ⟨0, 0, [(16,1),(25,-1),(49,-1)]⟩),
  (scl [49,31,16], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [65,-81,46,21,16], ⟨81, 1, [(16,1),(21,-1),(46,1),(65,-1)]⟩),
  (scl [46,31,16,12], ⟨0, 0, [(31,1),(46,1)]⟩),
  (scl [53,44,12], ⟨0, 0, [(12,-1),(44,1),(53,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [44,16,12,-37], ⟨37, 1, [(12,-1),(16,1),(44,1)]⟩),
  (scl [51,53,21,16,12], ⟨0, 0, [(12,-1),(16,-1),(21,1),(51,1),(53,1)]⟩),
  (scl [51,21,12,-37], ⟨37, 1, [(12,-1),(21,1),(51,1)]⟩),
  (scl [69,34,12], ⟨0, 0, [(12,1),(34,-1),(69,-1)]⟩),
  (scl [80,45,21,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(80,-1)]⟩),
  (scl [69,42,21], ⟨0, 0, [(21,1),(42,-1),(69,-1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩),
  (scl [58,38,16], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [75,63,38,21,16,12], ⟨0, 0, [(12,1),(21,-1),(63,1),(75,-1)]⟩),
  (scl [59,2,30], ⟨0, 0, [(30,1),(59,-1)]⟩),
  (scl [67,42,2], ⟨0, 0, [(2,-1),(42,1),(67,1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [57,2,21,16,12], ⟨0, 0, [(2,-3),(12,1),(16,1),(21,1),(57,1)]⟩),
  (scl [70,41,2], ⟨0, 0, [(2,-1),(41,1),(70,1)]⟩),
  (scl [2,16,-90], ⟨90, 1, [(2,1),(16,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [70,62,41,16], ⟨0, 0, [(16,1),(41,-1),(62,1),(70,-1)]⟩),
  (scl [68,55,30,16], ⟨0, 0, [(30,1),(55,1),(68,1)]⟩),
  (scl [70,127,159,46,16], ⟨0, 0, [(16,1),(46,1),(70,1),(127,2),(159,-2)]⟩),
  (scl [127,66,159,46,21,16], ⟨0, 0, [(16,1),(21,1),(46,1),(66,-1),(127,2),(159,-2)]⟩),
  (scl [68,2,21,16], ⟨0, 0, [(2,-2),(16,1),(21,1),(68,1)]⟩),
  (scl [67,159,21,16], ⟨0, 0, [(16,1),(21,1),(67,1),(159,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [51,26,12], ⟨0, 0, [(12,1),(26,-1),(51,-1)]⟩),
  (scl [69,59], ⟨0, 0, [(59,1),(69,-1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [64,59], ⟨0, 0, [(59,1),(64,1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩),
  (scl [60,63], ⟨0, 0, [(60,-1),(63,1)]⟩),
  (scl [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [47,41,37,24,21], ⟨0, 0, [(21,1),(24,-1),(37,-1),(41,1),(47,-1)]⟩),
  (scl [62,66,47,12], ⟨0, 0, [(47,-1),(62,1),(66,1)]⟩),
  (scl [59,66,47,33,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(59,1),(66,1)]⟩),
  (scl [93,47,33,22,21,17,12], ⟨0, 0, [(17,-1),(22,1),(93,-1)]⟩),
  (scl [75,91,47,33,22,21,17,12], ⟨0, 0, [(17,-1),(22,2),(33,-1),(75,1),(91,-2)]⟩),
  (scl [83,47,33,22,21,12], ⟨0, 0, [(22,1),(33,-1),(47,-1),(83,1)]⟩),
  (scl [54,84,47,33,22,21,17,12], ⟨0, 0, [(21,-1),(22,1),(54,-1),(84,1)]⟩),
  (scl [54,89,47,33,22,21,17,12], ⟨0, 0, [(17,-1),(22,1),(89,-1)]⟩),
  (scl [54,88,33,22,17,12], ⟨0, 0, [(17,-1),(22,1),(88,-1)]⟩),
  (scl [54,91,22,12], ⟨0, 0, [(22,1),(54,-1),(91,-1)]⟩),
  (scl [70,59,47,33,21,17,12], ⟨0, 0, [(12,1),(17,-1),(59,1),(70,-1)]⟩),
  (scl [71,59,47,33,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(47,1),(59,1),(71,-1)]⟩),
  (scl [54,81,47,33,21,17,12], ⟨0, 0, [(12,-1),(17,-1),(21,1),(54,1),(81,1)]⟩),
  (scl [105,47,33,22,21,17,12], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (scl [54,85,47,33,22,21,17,12], ⟨0, 0, [(12,1),(22,1),(33,-1),(47,-1),(85,-1)]⟩),
  (scl [47,38,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(38,1),(47,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [2,39,24], ⟨0, 0, [(2,-1),(24,1),(39,1)]⟩),
  (scl [66,34,21,12], ⟨0, 0, [(12,1),(21,-1),(34,-1),(66,1)]⟩),
  (scl [76,2,21], ⟨0, 0, [(2,-1),(21,1),(76,1)]⟩),
  (scl [75,2,24,21,17,12,123], ⟨0, 0, [(12,1),(21,-1),(123,-1)]⟩),
  (scl [75,122,2,37,24,21,17,12], ⟨0, 0, [(12,2),(17,-1),(21,-1),(37,1),(122,-1)]⟩),
  (scl [75,121,2,37,24,21,17,12], ⟨0, 0, [(2,-2),(12,2),(21,-1),(37,1),(121,1)]⟩),
  (scl [75,126,2,24,21,17,12], ⟨0, 0, [(17,-1),(21,1),(126,1)]⟩),
  (scl [44,37,12,-16], ⟨16, 1, [(12,1),(37,1),(44,-1)]⟩),
  (scl [40,25], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,31], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [21,6], ⟨0, 0, [(6,-1),(21,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [66,91,22,21], ⟨0, 0, [(22,1),(66,-1),(91,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [54,126,-75,12], ⟨75, 1, [(12,1),(54,-1),(126,1)]⟩),
  (scl [75,62,42,12], ⟨0, 0, [(12,1),(42,-1),(62,1),(75,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [75,62,47,16,12], ⟨0, 0, [(12,1),(47,-1),(62,1),(75,-1)]⟩),
  (scl [66,48,17], ⟨0, 0, [(17,-1),(48,1),(66,1)]⟩),
  (scl [49,38,17,12], ⟨0, 0, [(12,1),(17,-1),(38,1),(49,-1)]⟩),
  (scl [77,34,12], ⟨0, 0, [(12,1),(34,-1),(77,-1)]⟩),
  (scl [62,66,50,41,38], ⟨0, 0, [(38,1),(41,1),(50,1),(62,-1),(66,-1)]⟩),
  (scl [60,66,50,38,16], ⟨0, 0, [(38,1),(50,1),(60,-1),(66,-1)]⟩),
  (scl [72,62,51,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(62,1),(72,-1)]⟩),
  (scl [71,57,51,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(57,1),(71,-1)]⟩),
  (scl [57,51,65,49,33,18,12], ⟨0, 0, [(12,1),(18,-2),(57,1),(65,1)]⟩),
  (scl [75,51,59,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(59,1),(75,-1)]⟩),
  (scl [51,59,78,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(51,-1),(59,1),(78,-1)]⟩),
  (scl [75,51,59,49,33,17,12], ⟨0, 0, [(17,-1),(33,1),(51,1),(59,1),(75,-1)]⟩),
  (scl [60,72,49,33,17,12], ⟨0, 0, [(12,1),(17,-1),(49,-1),(60,1),(72,-1)]⟩),
  (scl [60,66,50,49,33,17,12], ⟨0, 0, [(12,1),(17,-1),(49,-1),(50,-1),(60,1),(66,1)]⟩),
  (scl [75,59,50,49,33,17,12], ⟨0, 0, [(33,-1),(50,1),(59,-1),(75,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [74,59,50,49,33,17,12], ⟨0, 0, [(17,-1),(33,1),(50,-1),(59,1),(74,1)]⟩),
  (scl [60,75,51,33], ⟨0, 0, [(33,1),(51,1),(60,1),(75,-1)]⟩),
  (scl [57,66,12], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [50,33,6], ⟨0, 0, [(6,-1),(50,1)]⟩),
  (scl [51,33,6], ⟨0, 0, [(6,-1),(33,1)]⟩),
  (scl [51,54,88,49,33,22,18,12], ⟨0, 0, [(22,1),(33,-1),(88,-1)]⟩),
  (scl [51,93,49,33,22,18,12], ⟨0, 0, [(18,-1),(22,1),(93,-1)]⟩),
  (scl [51,87,49,33,22,18,12], ⟨0, 0, [(18,-1),(22,1),(49,1),(87,-1)]⟩),
  (scl [51,54,86,49,33,22,18,12], ⟨0, 0, [(18,-1),(22,1),(86,-1)]⟩),
  (scl [51,54,82,49,33,22,18,12], ⟨0, 0, [(22,1),(33,-1),(82,1)]⟩),
  (scl [51,54,89,49,33,22,18,12], ⟨0, 0, [(22,1),(33,-1),(49,1),(89,-1)]⟩),
  (scl [51,54,83,49,33,22,18,12], ⟨0, 0, [(18,-2),(22,1),(83,1)]⟩),
  (scl [51,54,84,22,12], ⟨0, 0, [(22,1),(51,1),(54,-1),(84,1)]⟩),
  (scl [118,50,22,12], ⟨0, 0, [(22,1),(50,-1),(118,-1)]⟩),
  (scl [62,116,127,50,33,22,12], ⟨0, 0, [(22,1),(50,-1),(116,1)]⟩),
  (scl [62,127,117,50,33,22,12], ⟨0, 0, [(22,1),(50,-1),(117,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [62,127,104,50,33,22], ⟨0, 0, [(22,1),(50,-1),(62,1),(104,-1)]⟩),
  (scl [96,50,49,22], ⟨0, 0, [(22,1),(49,1),(50,-1),(96,-1)]⟩),
  (scl [95,50,49,22], ⟨0, 0, [(22,1),(49,1),(50,-1),(95,1)]⟩),
  (scl [60,90,49,12], ⟨0, 0, [(49,-1),(60,1),(90,-1)]⟩),
  (scl [60,89,12], ⟨0, 0, [(60,1),(89,-1)]⟩),
  (scl [127,98,50,49,22], ⟨0, 0, [(22,-1),(50,1),(98,1)]⟩),
  (scl [90,33,22,12], ⟨0, 0, [(22,1),(33,-1),(90,-1)]⟩),
  (scl [112,54,127,33,22,12], ⟨0, 0, [(22,1),(54,-1),(112,-1)]⟩),
  (scl [54,127,106,33,22,12], ⟨0, 0, [(22,1),(54,-1),(106,1)]⟩),
  (scl [54,127,108,50,33,22,12], ⟨0, 0, [(12,1),(22,1),(50,-1),(54,-1),(108,-1)]⟩),
  (scl [54,127,113,33,22,12], ⟨0, 0, [(12,2),(54,-1),(113,-1),(127,-1)]⟩),
  (scl [54,127,107,50,33,22,12], ⟨0, 0, [(22,1),(50,-1),(54,-1),(107,1)]⟩),
  (scl [114,46,22,12], ⟨0, 0, [(22,1),(46,-1),(114,-1)]⟩),
  (scl [127,111,50,46,12], ⟨0, 0, [(12,-1),(46,1),(50,1),(111,1)]⟩),
  (scl [110,127,50,46,22,12], ⟨0, 0, [(12,-1),(22,-1),(46,1),(50,1),(110,1)]⟩),
  (scl [54,109,50,33,22,12], ⟨0, 0, [(22,1),(33,1),(50,-1),(54,-1),(109,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [127,115,46,12], ⟨0, 0, [(12,-1),(46,1),(115,1)]⟩),
  (scl [62,127,103,50,33,22], ⟨0, 0, [(22,1),(50,-1),(62,1),(103,-1)]⟩),
  (scl [60,66,98,49,22,12], ⟨0, 0, [(22,-1),(49,-1),(60,1),(66,1),(98,1)]⟩),
  (scl [62,66,98,22,12], ⟨0, 0, [(22,-1),(62,1),(66,1),(98,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [51,104,49,2,33,18,12], ⟨0, 0, [(2,1),(12,-1),(18,-1),(33,1),(49,-1),(51,2),(104,-3)]⟩),
  (scl [54,46,2,33], ⟨0, 0, [(2,-1),(33,1),(46,1),(54,-1)]⟩),
  (scl [63,46,2,33,29,12], ⟨0, 0, [(2,-4),(12,2),(29,2),(33,1),(46,1),(63,1)]⟩),
  (scl [60,46,2,33,29,12], ⟨0, 0, [(2,-3),(12,1),(29,1),(33,1),(46,1),(60,1)]⟩),
  (scl [57,50,46,2,33,29,12], ⟨0, 0, [(2,-6),(12,3),(29,3),(33,1),(46,1),(50,1),(57,1)]⟩),
  (scl [51,55,46,2,33,29,12], ⟨0, 0, [(2,-3),(12,2),(29,2),(33,1),(46,1),(51,-1),(55,-1)]⟩),
  (scl [55,47,2,33,29,12], ⟨0, 0, [(2,-2),(12,1),(29,1),(33,1),(47,1),(55,-1)]⟩),
  (scl [51,54,47,2,33], ⟨0, 0, [(2,-1),(33,1),(47,1),(51,1),(54,-1)]⟩),
  (scl [63,51,47,2,33,29,12], ⟨0, 0, [(2,-3),(12,1),(29,1),(33,1),(47,1),(51,1),(63,1)]⟩),
  (scl [57,51,46,2,33,29,12], ⟨0, 0, [(2,-5),(12,3),(29,3),(33,1),(46,1),(51,-1),(57,1)]⟩),
  (scl [57,47,2,33,29,12], ⟨0, 0, [(2,-4),(12,2),(29,2),(33,1),(47,1),(57,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [33,29,18], ⟨0, 0, [(18,-1),(29,1),(33,1)]⟩),
  (scl [60,49,2,33,29,12], ⟨0, 0, [(2,-2),(12,1),(29,1),(33,1),(49,-1),(60,1)]⟩),
  (scl [57,50,49,2,33,29,12], ⟨0, 0, [(2,-5),(12,3),(29,3),(33,1),(49,-1),(50,1),(57,1)]⟩),
  (scl [51,49,42,33,29,12], ⟨0, 0, [(29,2),(33,1),(42,-1),(49,-1),(51,-1)]⟩),
  (scl [54,49,2,33,29,12], ⟨0, 0, [(2,-1),(12,1),(29,1),(33,1),(49,-1),(54,-1)]⟩),
  (scl [63,49,2,33,29,12], ⟨0, 0, [(2,-3),(12,2),(29,2),(33,1),(49,-1),(63,1)]⟩),
  (scl [57,51,49,2,33,29,12], ⟨0, 0, [(2,-4),(12,3),(29,3),(33,1),(49,-1),(51,-1),(57,1)]⟩),
  (scl [51,49,35,29,12], ⟨0, 0, [(12,1),(29,1),(35,-1),(49,-1),(51,-1)]⟩),
  (scl [51,47,41,38,12], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [51,47,2,34,29,16], ⟨0, 0, [(2,-1),(16,1),(29,-1),(34,-1),(47,1),(51,1)]⟩),
  (scl [51,29,18,12], ⟨0, 0, [(12,1),(18,-1),(29,1),(51,-1)]⟩),
  (scl [62,51,96,41,29,16], ⟨0, 0, [(16,2),(29,-1),(41,-1),(51,1),(62,1),(96,-1)]⟩),
  (scl [62,51,97,41,38,29,16,12], ⟨0, 0, [(16,-1),(29,1),(38,1),(41,1),(51,-1),(62,-1),(97,1)]⟩),
  (scl [62,99,41,38,29,16,12], ⟨0, 0, [(12,1),(41,-1),(62,1),(99,-1)]⟩),
  (scl [62,100,41,29,16], ⟨0, 0, [(16,2),(29,-1),(41,-1),(62,1),(100,-1)]⟩),
  (scl [51,98,41,38,29,12], ⟨0, 0, [(29,1),(38,1),(41,1),(51,-1),(98,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [62,94,41,38,29,16,12], ⟨0, 0, [(41,-1),(62,1),(94,1)]⟩),
  (scl [60,51,96,29,16], ⟨0, 0, [(29,-1),(51,1),(60,1),(96,-1)]⟩),
  (scl [60,51,97,38,29,12], ⟨0, 0, [(29,1),(38,1),(51,-1),(60,-1),(97,1)]⟩),
  (scl [60,99,38,29,16,12], ⟨0, 0, [(60,1),(99,-1)]⟩),
  (scl [60,94,38,29,16,12], ⟨0, 0, [(60,1),(94,1)]⟩),
  (scl [51,66,41,2,29,12], ⟨0, 0, [(2,-1),(12,1),(29,1),(41,1),(51,-1),(66,-1)]⟩),
  (scl [71,51,81,38,12], ⟨0, 0, [(38,1),(51,-1),(71,-1),(81,1)]⟩),
  (scl [51,55,2,16,12], ⟨0, 0, [(2,-1),(12,1),(16,1),(51,-1),(55,-1)]⟩),
  (scl [60,51,96,22,16,12], ⟨0, 0, [(22,1),(51,1),(60,1),(96,-1)]⟩),
  (scl [60,99,38,22,16,12], ⟨0, 0, [(22,1),(38,1),(60,1),(99,-1)]⟩),
  (scl [60,94,38,22,16,12], ⟨0, 0, [(22,1),(60,1),(94,1)]⟩),
  (scl [51,47,45,30,12], ⟨0, 0, [(12,1),(30,1),(45,-1),(47,-1),(51,-1)]⟩),
  (scl [62,51,96,41,22,16,12], ⟨0, 0, [(22,1),(41,-1),(51,1),(96,-1)]⟩),
  (scl [62,99,41,38,22,16,12], ⟨0, 0, [(22,1),(38,1),(41,-1),(62,1),(99,-1)]⟩),
  (scl [62,94,41,38,22,16,12], ⟨0, 0, [(22,1),(38,1),(41,-1),(62,1),(94,1)]⟩),
  (scl [51,27,12], ⟨0, 0, [(27,1),(51,-1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [51,49,42,38,12], ⟨0, 0, [(12,1),(38,1),(42,-1),(49,-1),(51,-1)]⟩),
  (scl [51,49,42,37,12], ⟨0, 0, [(12,1),(37,1),(42,-1),(49,-1),(51,-1)]⟩),
  (scl [51,49,12,6], ⟨0, 0, [(6,-1),(12,1)]⟩),
  (scl [49,25,12], ⟨0, 0, [(12,1),(25,-1),(49,-1)]⟩),
  (scl [51,30,18,12], ⟨0, 0, [(12,1),(18,-1),(30,1),(51,-1)]⟩),
  (scl [51,31,18,12], ⟨0, 0, [(12,1),(18,-1),(31,1),(51,-1)]⟩),
  (scl [51,37,18,12], ⟨0, 0, [(12,1),(18,-1),(37,1),(51,-1)]⟩),
  (scl [51,47,38,25], ⟨0, 0, [(25,-1),(38,-1),(47,1),(51,1)]⟩),
  (scl [51,47,41,24,12], ⟨0, 0, [(12,1),(24,-1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [47,37,12,6], ⟨0, 0, [(6,-1),(12,1)]⟩),
  (scl [63,2,17,12], ⟨0, 0, [(2,-1),(12,1),(63,1)]⟩),
  (scl [51,56,2,17,12], ⟨0, 0, [(2,-1),(12,1),(51,-1),(56,1)]⟩),
  (scl [72,51,2,24,18,12], ⟨0, 0, [(2,1),(12,1),(18,-1),(24,-1),(51,-1),(72,-1)]⟩),
  (scl [55,2,24,18], ⟨0, 0, [(2,1),(18,-1),(24,-1),(55,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [-66,47,2,37,24], ⟨66, 1, [(2,-1),(24,1),(37,1),(47,1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [81,47,41,2,37,-24], ⟨24, 1, [(2,1),(37,-1),(41,1),(47,-1),(81,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [66,95,16], ⟨0, 0, [(66,-1),(95,1)]⟩),
  (scl [80,102], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [67,47,2], ⟨0, 0, [(2,-1),(47,1),(67,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [75,99,50,37,22,12], ⟨0, 0, [(22,1),(50,1),(75,1),(99,-1)]⟩),
  (scl [75,94,50,37,22,12], ⟨0, 0, [(22,1),(50,1),(75,1),(94,1)]⟩),
  (scl [75,97,22], ⟨0, 0, [(22,1),(75,1),(97,-1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [66,50,2,17], ⟨0, 0, [(2,-1),(17,1),(50,1),(66,-1)]⟩),
  (scl [51,47,2,39,30], ⟨0, 0, [(2,-1),(30,-1),(39,1),(47,1),(51,1)]⟩),
  (scl [16,6], ⟨0, 0, [(6,-1),(16,1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [46,26,16,12], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [54,81,49,44,21,17,12], ⟨0, 0, [(12,-1),(17,-1),(21,1),(54,1),(81,1)]⟩),
  (scl [105,49,44,22,21,17], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (scl [54,84,49,44,22,21,17,12], ⟨0, 0, [(21,-1),(22,1),(44,1),(49,1),(84,1)]⟩),
  (scl [87,49,44,22,21,17], ⟨0, 0, [(21,1),(22,-1),(44,-1),(87,1)]⟩),
  (scl [93,49,44,22,17], ⟨0, 0, [(17,-1),(22,1),(93,-1)]⟩),
  (scl [54,89,49,44,22,17,12], ⟨0, 0, [(17,-1),(22,1),(89,-1)]⟩),
  (scl [54,85,49,44,22,21,17,12], ⟨0, 0, [(21,-1),(22,1),(44,1),(49,1),(85,-1)]⟩),
  (scl [71,55,49,21,12], ⟨0, 0, [(21,1),(49,-1),(55,-1),(71,-1)]⟩),
  (scl [62,66,49,21,12], ⟨0, 0, [(21,-1),(49,1),(62,1),(66,1)]⟩),
  (scl [71,59,49,44,17,12], ⟨0, 0, [(12,1),(17,-1),(49,-1),(59,1),(71,-1)]⟩),
  (scl [59,88,49,44,22,17,12], ⟨0, 0, [(12,1),(17,-2),(22,1),(44,1),(59,1),(88,-1)]⟩),
  (scl [59,82,49,44,22,17,12], ⟨0, 0, [(22,1),(44,1),(82,1)]⟩),
  (scl [59,91,49,44,22,17,12], ⟨0, 0, [(17,-1),(22,2),(44,1),(49,1),(91,-2)]⟩),
  (scl [59,66,49,44,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(59,1),(66,1)]⟩),
  (scl [63,66,49,44,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(63,1),(66,1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [48,45,21,17], ⟨0, 0, [(17,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [48,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,2,21,-28], ⟨28, 1, [(2,-1),(21,1),(80,1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [70,62,47,21,12], ⟨0, 0, [(21,1),(47,-1),(62,1),(70,-1)]⟩),
  (scl [60,80,47,41,38,12], ⟨0, 0, [(38,1),(41,2),(47,-1),(60,1),(80,-1)]⟩),
  (scl [60,-61,34,12], ⟨61, 1, [(12,-1),(34,1),(60,1)]⟩),
  (scl [78,55,33,21], ⟨0, 0, [(33,1),(55,-1),(78,-1)]⟩),
  (scl [37,18,-35], ⟨35, 1, [(18,1),(37,-1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [73,51,47], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [120,50,33,16], ⟨0, 0, [(33,-1),(50,1),(120,1)]⟩),
  (scl [40,26,12], ⟨0, 0, [(26,-1),(40,1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  (scl [40,37,12,6], ⟨0, 0, [(6,-1),(40,1)]⟩),
  (scl [56,47,2,16,12], ⟨0, 0, [(2,-3),(12,1),(16,1),(47,1),(56,1)]⟩),
  (scl [68,47,2,29,16,12], ⟨0, 0, [(2,-3),(12,1),(16,1),(29,1),(47,1),(68,1)]⟩),
  (scl [68,48,2,29,16,12], ⟨0, 0, [(2,-1),(16,1),(68,1)]⟩),
  (scl [56,48,2,16,12], ⟨0, 0, [(2,-2),(12,1),(16,1),(48,-1),(56,1)]⟩),
  (scl [68,48,2,38,16,12], ⟨0, 0, [(2,-1),(16,1),(68,1)]⟩),
  (scl [57,48,2,30,16,12], ⟨0, 0, [(2,-4),(12,2),(16,2),(30,1),(48,-1),(57,1)]⟩),
  (scl [78,104,48,2,34,24,17,12], ⟨0, 0, [(2,1),(12,-1),(17,-1),(34,1),(48,1),(104,-1)]⟩),
  (scl [78,118,48,2,34,24,17], ⟨0, 0, [(17,-1),(34,1),(48,1),(118,-1)]⟩),
  (scl [78,120,48,2,34,24,17], ⟨0, 0, [(17,-1),(34,1),(48,1),(120,-1)]⟩),
  (scl [78,102,48,2,34,24], ⟨0, 0, [(2,-1),(48,1),(102,1)]⟩),
  (scl [78,103,48,2,34,24], ⟨0, 0, [(48,1),(103,-1)]⟩),
  (scl [105,78,47,2,34,17,12], ⟨0, 0, [(2,-1),(47,1),(78,1),(105,1)]⟩),
  (scl [78,104,47,2,34,24,17,12], ⟨0, 0, [(2,-1),(12,1),(34,-1),(47,1),(104,1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [67,48,2,34,24,18], ⟨0, 0, [(2,1),(18,-1),(24,-1),(34,1),(48,1),(67,-1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [105,35,24], ⟨0, 0, [(24,1),(35,-1),(105,-1)]⟩),
  (scl [-56,2,26], ⟨56, 1, [(2,1),(26,-1)]⟩),
  (scl [75,50,49,2], ⟨0, 0, [(2,-1),(50,1),(75,1)]⟩),
  (scl [102,97,49], ⟨0, 0, [(97,1),(102,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [51,124,24], ⟨0, 0, [(24,1),(51,1),(124,-1)]⟩),
  (scl [81,50,45,2,17], ⟨0, 0, [(2,-1),(45,1),(50,1),(81,1)]⟩),
  (scl [81,50,45,2,16], ⟨0, 0, [(2,-2),(16,1),(45,1),(50,1),(81,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-8],[234,239]),
  (scl [-32],[234,241]),
  (scl [-92,-33,-22],[234,242]),
  (scl [-33,-16,127],[234,243]),
  (scl [-23],[234,236,246]),
  (scl [-9],[234,249]),
  (scl [-45,-35],[234,266]),
  (scl [-41,-36],[234,267]),
  (scl [-49,-36,-16],[234,268]),
  (scl [-49,-35,-16],[234,269]),
  (scl [-75,-55,-16],[234,273]),
  (scl [-72,-55,-50],[234,274]),
  (scl [-72,-56,-50],[234,275]),
  (scl [-57,-68],[234,276]),
  (scl [-60,-70],[234,277]),
  (scl [-63,-66,-50],[234,278]),
  (scl [-72,-63],[234,279]),
  (scl [-73,-54,-16],[234,280]),
  (scl [-72,-51,-56],[234,281]),
  (scl [-63,-51,-66],[234,282]),
  (scl [-45,34],[234,286]),
  (scl [-81,61,-48,-45,-16],[234,287]),
  (scl [-81,-48,-45,-16],[232,289]),
  (scl [-60,-66,-21],[234,291]),
  (scl [-42,-21,34],[234,292]),
  (scl [-73,-55,-16],[234,294]),
  (scl [-77,-55,-16],[234,295]),
  (scl [-70,-56],[234,296])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-72,-57],[234,298]),
  (scl [-80,-55,-16],[234,299]),
  (scl [-103,-117],[234,301]),
  (scl [-63,-68,-20],[234,302]),
  (scl [-56,-81,-41],[234,303]),
  (scl [-70,-55],[234,304]),
  (scl [-65,-55],[234,305]),
  (scl [-52],[234,306]),
  (scl [-70,-34],[234,307]),
  (scl [-72,-62,-17],[234,309]),
  (scl [-71,-56,-42,-17],[234,310]),
  (scl [-74,-55],[234,311]),
  (scl [-75,-55],[234,312]),
  (scl [-77,-59,-17],[234,313]),
  (scl [-74,-56],[234,314]),
  (scl [-60,-64],[234,315]),
  (scl [-60,-73],[234,316]),
  (scl [-60,-77],[234,317]),
  (scl [-73,-63,-127],[234,318]),
  (scl [-63,-78],[234,319]),
  (scl [-62,-66,-50,-17],[234,321]),
  (scl [-71,-51,-56],[234,323]),
  (scl [-51,-56,-78],[234,324]),
  (scl [-51,-78,-55],[234,325]),
  (scl [-56,-78,-50],[234,326]),
  (scl [-60,-75,-51,-127],[234,327]),
  (scl [-75,-63,-51],[234,328]),
  (scl [-60,-74,-127,-50],[234,329])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-63,-81,-50,-41],[234,333]),
  (scl [-63,-127,-81,-50,-16],[234,334]),
  (scl [-127,37],[234,336]),
  (scl [-80,-50],[232,337]),
  (scl [-11],[234,342]),
  (scl [-10],[234,369]),
  (scl [224],[1043,233,982,987,1042,3]),
  (scl [-44,-35],[234,397]),
  (scl [-51,-2,-35,-24,-18],[234,398]),
  (scl [-4],[234,403]),
  (scl [-3],[234,404]),
  (scl [-5],[234,405]),
  (scl [-44,-24],[234,406]),
  (scl [-44,-34],[234,407]),
  (scl [-70,-2,-17],[236,481]),
  (scl [-127,-29],[982,490]),
  (scl [-142,-2],[236,497]),
  (scl [-43,-39,-20],[234,534]),
  (scl [-77,-56,-16],[234,535]),
  (scl [-73,-56,-16],[234,536]),
  (scl [-60,-69],[234,537]),
  (scl [-62,-81,-20,-16],[234,540]),
  (scl [-57,-81,-16],[234,541]),
  (scl [-127,-81,-55,-16],[234,542]),
  (scl [-72,-73,-37],[234,543]),
  (scl [-44,-36],[234,544]),
  (scl [-62,-65,-49],[234,545]),
  (scl [-60,-75,-20,-17],[234,547])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-58,75,-20],[234,548]),
  (scl [-54,70],[234,549]),
  (scl [-51,-54,-103,-22,-17],[234,551]),
  (scl [-51,-54,-102,-22,-17],[234,552]),
  (scl [-51,-56,-68,-49,-20],[234,553]),
  (scl [-60,-76,-51,-49,-20,-17],[234,554]),
  (scl [-49,-2,-17,157],[234,556]),
  (scl [-51,-24,-20,-17],[234,558]),
  (scl [-51,-49,-29,-20],[234,559]),
  (scl [-51,-53,-20,-17],[234,560]),
  (scl [-58,142],[234,561]),
  (scl [-51,-119,-49,-20],[234,563]),
  (scl [-51,-118,-49,-20],[234,564]),
  (scl [-116,-51,-54,-49,-20,-17],[234,565]),
  (scl [-51,-54,-117,-49,-20,-17],[234,566]),
  (scl [-76,-62,-51,-49,-20,-17],[234,567]),
  (scl [-60,-71,-49],[234,568]),
  (scl [-157,-2,-30],[234,570]),
  (scl [-157,-2,-35,-20],[234,571]),
  (scl [-157,-2,-36,-20],[234,572]),
  (scl [-157,-2,-31,-17],[234,573]),
  (scl [-157,49,-2,-17],[234,574]),
  (scl [-48,-35],[234,577]),
  (scl [-48,-30,-20],[234,578]),
  (scl [-73,-2,-24,-17],[234,579]),
  (scl [-78,-119,-2,-20],[234,580]),
  (scl [-78,-118,-2,-20],[234,581]),
  (scl [-116,-78,-48,-2],[234,582])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-78,-117,-48,-2],[234,583]),
  (scl [-78,-48,-2,-24,-20,-17,177],[234,585]),
  (scl [-78,-48,-2,-24,-20,-17,175],[234,586]),
  (scl [-48,-2,-20,178],[234,587]),
  (scl [67,-2,-24,-20],[234,589]),
  (scl [-78,-48,-2,-24,-20,-17,160],[234,590]),
  (scl [-105,-119],[234,591]),
  (scl [-62,-2],[234,594]),
  (scl [-57,-2,-17],[234,595]),
  (scl [-116,-2,-35,-17],[234,596]),
  (scl [-66,-38,-20],[234,597]),
  (scl [-142,-35,-20],[234,600]),
  (scl [-142,-38],[234,601]),
  (scl [-43,-33,-20],[234,602]),
  (scl [-142,54,-17],[234,603]),
  (scl [-43,-2,-24,-20],[234,605]),
  (scl [-71,-78,-117,-2,-24,-20,-17],[234,606]),
  (scl [-71,-78,-102,-24,-20,-17],[234,609]),
  (scl [-71,-78,-103,-24,-20,-17],[234,610]),
  (scl [-71,-78,-91,-37,-22,-17],[234,611]),
  (scl [-71,-78,-92,-37,-22,-17],[234,612]),
  (scl [-71,-78,-87,-37,-22,-20,-17],[234,613]),
  (scl [-71,-78,-83,-37,-22,-17],[234,614]),
  (scl [-71,-78,-89,-37,-22,-17],[234,615]),
  (scl [-71,-82,-37,-22],[234,616]),
  (scl [-71,-84,-37,-22,-20],[234,617]),
  (scl [-71,-86,-37,-22,-20],[234,618]),
  (scl [-71,-88,-37,-22],[234,619])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-93,-37,-22,-17],[234,620]),
  (scl [-71,-85,-37,-22,-20],[234,621]),
  (scl [-71,-78,-117,-37,-24,-20,-17],[234,622]),
  (scl [-71,-73,-37,-17],[234,623]),
  (scl [-71,-116,-78,-37,-24,-20,-17],[234,624]),
  (scl [-59,-78,-49,-33,-17],[234,625]),
  (scl [-120,-20],[234,627]),
  (scl [-101,-33,-22,-17],[234,628]),
  (scl [-78,-42,-2,-20,-17],[236,644]),
  (scl [-51,-39,-20,-16],[234,646]),
  (scl [-44,-25],[234,662]),
  (scl [-49,-29,-20],[234,667]),
  (scl [-63,-2,-16],[234,669]),
  (scl [-73,-34,-16],[234,671]),
  (scl [-78,-117,-2,-29,-20],[234,672]),
  (scl [-116,-78,-2,-29,-20],[234,673]),
  (scl [-51,-34,-20,-16],[234,674]),
  (scl [-41,-38,-20],[234,675]),
  (scl [-49,-30,-20,-16],[234,676]),
  (scl [-49,-27,-16],[234,677]),
  (scl [-49,-26,-16],[234,678]),
  (scl [-69,-90,-29],[234,709]),
  (scl [-51,-29,-21],[234,710]),
  (scl [-49,-36,-21],[234,712]),
  (scl [-43,-26],[234,713]),
  (scl [-46,-25,-16],[234,714]),
  (scl [-34,45],[234,715]),
  (scl [-67,55],[234,719])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-68,63,-21],[234,720]),
  (scl [-62,-81,-21,-16],[234,721]),
  (scl [-61],[232,234,722]),
  (scl [-101,-41,-16],[236,724]),
  (scl [-71,-16],[232,725]),
  (scl [-46,-31,-16],[234,731]),
  (scl [-53,-44],[234,732]),
  (scl [-44,-16,37],[234,733]),
  (scl [-51,-53,-21,-16],[234,734]),
  (scl [-51,-21,37],[234,735]),
  (scl [-69,-34],[234,736]),
  (scl [-75,-63,-38,-21,-16],[234,742]),
  (scl [-57,-2,-21,-16],[234,746]),
  (scl [-51,-26],[234,756]),
  (scl [-125,-21],[234,763]),
  (scl [-62,-66,-47],[234,766]),
  (scl [-59,-66,-47,-33,-21,-17],[234,767]),
  (scl [-93,-47,-33,-22,-21,-17],[234,768]),
  (scl [-75,-91,-47,-33,-22,-21,-17],[234,769]),
  (scl [-83,-47,-33,-22,-21],[234,770]),
  (scl [-54,-84,-47,-33,-22,-21,-17],[234,771]),
  (scl [-54,-89,-47,-33,-22,-21,-17],[234,772]),
  (scl [-54,-88,-33,-22,-17],[234,773]),
  (scl [-54,-91,-22],[234,774]),
  (scl [-70,-59,-47,-33,-21,-17],[234,775]),
  (scl [-71,-59,-47,-33,-21,-17],[234,776]),
  (scl [-54,-81,-47,-33,-21,-17],[234,777]),
  (scl [-105,-47,-33,-22,-21,-17],[234,778])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-54,-85,-47,-33,-22,-21,-17],[234,779]),
  (scl [-47,-38,-21,-17],[234,780]),
  (scl [-66,-34,-21],[234,782]),
  (scl [-75,-2,-24,-21,-17,-123],[234,784]),
  (scl [-75,-122,-2,-37,-24,-21,-17],[234,785]),
  (scl [-75,-121,-2,-37,-24,-21,-17],[234,786]),
  (scl [-75,-126,-2,-24,-21,-17],[234,787]),
  (scl [-44,-37,16],[234,788]),
  (scl [-54,-126,75],[234,795]),
  (scl [-75,-62,-42],[234,796]),
  (scl [-75,-62,-47,-16],[234,798]),
  (scl [-49,-38,-17],[234,800]),
  (scl [-77,-34],[234,801]),
  (scl [-72,-62,-51,-49,-33,-18],[234,804]),
  (scl [-71,-57,-51,-49,-33,-18],[234,805]),
  (scl [-57,-51,-65,-49,-33,-18],[234,806]),
  (scl [-75,-51,-59,-49,-33,-18],[234,807]),
  (scl [-51,-59,-78,-49,-33,-18],[234,808]),
  (scl [-75,-51,-59,-49,-33,-17],[234,809]),
  (scl [-60,-72,-49,-33,-17],[234,810]),
  (scl [-60,-66,-50,-49,-33,-17],[234,811]),
  (scl [-75,-59,-50,-49,-33,-17],[234,812]),
  (scl [-74,-59,-50,-49,-33,-17],[234,813]),
  (scl [-57,-66],[234,815]),
  (scl [-51,-54,-88,-49,-33,-22,-18],[234,818]),
  (scl [-51,-93,-49,-33,-22,-18],[234,819]),
  (scl [-51,-87,-49,-33,-22,-18],[234,820]),
  (scl [-51,-54,-86,-49,-33,-22,-18],[234,821])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-51,-54,-82,-49,-33,-22,-18],[234,822]),
  (scl [-51,-54,-89,-49,-33,-22,-18],[234,823]),
  (scl [-51,-54,-83,-49,-33,-22,-18],[234,824]),
  (scl [-51,-54,-84,-22],[234,825]),
  (scl [-118,-50,-22],[234,826]),
  (scl [-62,-116,-127,-50,-33,-22],[234,827]),
  (scl [-62,-127,-117,-50,-33,-22],[234,828]),
  (scl [-60,-90,-49],[234,832]),
  (scl [-60,-89],[234,833]),
  (scl [-90,-33,-22],[234,835]),
  (scl [-112,-54,-127,-33,-22],[234,836]),
  (scl [-54,-127,-106,-33,-22],[234,837]),
  (scl [-54,-127,-108,-50,-33,-22],[234,838]),
  (scl [-54,-127,-113,-33,-22],[234,839]),
  (scl [-54,-127,-107,-50,-33,-22],[234,840]),
  (scl [-114,-46,-22],[234,841]),
  (scl [-127,-111,-50,-46],[234,842]),
  (scl [-110,-127,-50,-46,-22],[234,843]),
  (scl [-54,-109,-50,-33,-22],[234,844]),
  (scl [-127,-115,-46],[234,845]),
  (scl [-60,-66,-98,-49,-22],[234,847]),
  (scl [-62,-66,-98,-22],[234,848]),
  (scl [-51,-104,-49,-2,-33,-18],[234,850]),
  (scl [-63,-46,-2,-33,-29],[234,852]),
  (scl [-60,-46,-2,-33,-29],[234,853]),
  (scl [-57,-50,-46,-2,-33,-29],[234,854]),
  (scl [-51,-55,-46,-2,-33,-29],[234,855]),
  (scl [-55,-47,-2,-33,-29],[234,856])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-63,-51,-47,-2,-33,-29],[234,858]),
  (scl [-57,-51,-46,-2,-33,-29],[234,859]),
  (scl [-57,-47,-2,-33,-29],[234,860]),
  (scl [-60,-49,-2,-33,-29],[234,862]),
  (scl [-57,-50,-49,-2,-33,-29],[234,863]),
  (scl [-51,-49,-42,-33,-29],[234,864]),
  (scl [-54,-49,-2,-33,-29],[234,865]),
  (scl [-63,-49,-2,-33,-29],[234,866]),
  (scl [-57,-51,-49,-2,-33,-29],[234,867]),
  (scl [-51,-49,-35,-29],[234,868]),
  (scl [-51,-47,-41,-38],[234,869]),
  (scl [-51,-29,-18],[234,871]),
  (scl [-62,-51,-97,-41,-38,-29,-16],[234,873]),
  (scl [-62,-99,-41,-38,-29,-16],[234,874]),
  (scl [-51,-98,-41,-38,-29],[234,876]),
  (scl [-62,-94,-41,-38,-29,-16],[234,877]),
  (scl [-60,-51,-97,-38,-29],[234,879]),
  (scl [-60,-99,-38,-29,-16],[234,880]),
  (scl [-60,-94,-38,-29,-16],[234,881]),
  (scl [-51,-66,-41,-2,-29],[234,882]),
  (scl [-71,-51,-81,-38],[234,883]),
  (scl [-51,-55,-2,-16],[234,884]),
  (scl [-60,-51,-96,-22,-16],[234,885]),
  (scl [-60,-99,-38,-22,-16],[234,886]),
  (scl [-60,-94,-38,-22,-16],[234,887]),
  (scl [-51,-47,-45,-30],[234,888]),
  (scl [-62,-51,-96,-41,-22,-16],[234,889]),
  (scl [-62,-99,-41,-38,-22,-16],[234,890])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-62,-94,-41,-38,-22,-16],[234,891]),
  (scl [-51,-27],[234,892]),
  (scl [-51,-49,-42,-38],[234,893]),
  (scl [-51,-49,-42,-37],[234,894]),
  (scl [-51,-49,-6],[234,895]),
  (scl [-49,-25],[234,896]),
  (scl [-51,-30,-18],[234,897]),
  (scl [-51,-31,-18],[234,898]),
  (scl [-51,-37,-18],[234,899]),
  (scl [-51,-47,-41,-24],[234,901]),
  (scl [-47,-37,-6],[234,902]),
  (scl [-63,-2,-17],[234,903]),
  (scl [-51,-56,-2,-17],[234,904]),
  (scl [-72,-51,-2,-24,-18],[234,905]),
  (scl [-75,-99,-50,-37,-22],[234,917]),
  (scl [-75,-94,-50,-37,-22],[234,918]),
  (scl [-46,-26,-16],[234,925]),
  (scl [-54,-81,-49,-44,-21,-17],[234,926]),
  (scl [-54,-84,-49,-44,-22,-21,-17],[234,928]),
  (scl [-54,-89,-49,-44,-22,-17],[234,931]),
  (scl [-54,-85,-49,-44,-22,-21,-17],[234,932]),
  (scl [-71,-55,-49,-21],[234,933]),
  (scl [-62,-66,-49,-21],[234,934]),
  (scl [-71,-59,-49,-44,-17],[234,935]),
  (scl [-59,-88,-49,-44,-22,-17],[234,936]),
  (scl [-59,-82,-49,-44,-22,-17],[234,937]),
  (scl [-59,-91,-49,-44,-22,-17],[234,938]),
  (scl [-59,-66,-49,-44,-21,-17],[234,939])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-63,-66,-49,-44,-21,-17],[234,940]),
  (scl [-80,-2,-21],[236,944]),
  (scl [-70,-62,-47,-21],[234,946]),
  (scl [-60,-80,-47,-41,-38],[234,947]),
  (scl [-60,-34],[1152,234,948]),
  (scl [-40,-26],[234,956]),
  (scl [-40,-37,-6],[234,957]),
  (scl [-56,-47,-2,-16],[234,958]),
  (scl [-68,-47,-2,-29,-16],[234,959]),
  (scl [-68,-48,-2,-29,-16],[234,960]),
  (scl [-56,-48,-2,-16],[234,961]),
  (scl [-68,-48,-2,-38,-16],[234,962]),
  (scl [-57,-48,-2,-30,-16],[234,963]),
  (scl [-78,-104,-48,-2,-34,-24,-17],[234,964]),
  (scl [-105,-78,-47,-2,-34,-17],[234,969]),
  (scl [-78,-104,-47,-2,-34,-24,-17],[234,970]),
  (scl [-21,-242,-243],[235,1044,1049,1047,1048,232,238,701,791,5,69,197,2,484,1291,15]),
  (scl [-79,233],[300,338,11]),
  (scl [-80,233],[308,1041,11]),
  (scl [-17,33,-157,13,-2,-50,-81,230],[983,952,951,980,1087,1148,440,649,1189,8]),
  (scl [-17,157,-2,-50,232],[272,271,264,1072,10]),
  (scl [-17,13,24,-2,-50,-81,229,232,231,230],[236,986,399,693,692,272,271,258,259,264,518,980,1310,9,10,1083,1086,1309,1132,443,392,7]),
  (scl [-127,-2,-50,-81],[494,519]),
  (scl [-16,-2,-50,-81,232,231],[1312,693,692,272,271,240,981,985,458,1157,9,500,472,10,976]),
  (scl [-2,-50,-81,229,232,231,230,226],[693,692,332,1312,492,1313,4,258,259,980,1310,9,493,1050,1311]),
  (scl [-50,-81,229,232,223,231,230,226],[1049,1047,1048,232,332,1314,2,488,924,4]),
  (scl [-6,226],[383,488,924,4]),
  (scl [-17,-2,-51,229,232,230],[983,236,986,399,943,1263,1163,270,264,550,483,10,416,409,1072,649,1189,1265,1267,1148,1083,1086,8,489,245,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-18,22,-51,229,232,231],[236,986,1263,1163,502,270,320,366,408,410,526,1245,1268,1269,10,409,1267,9,7,1050]),
  (scl [45,33,42,-16,-2,36,27,26,43,229,231,230],[983,236,986,458,1157,240,399,1148,9,365,414,499,687,8,255,593,666,7]),
  (scl [-227,-242,-243],[1044,1049,1047,1048,232,1306,6,134,1316,219,214,52,193,196,197,145,173,1307,1308,15,339,1315,11,502,1163,794,1263,943,2,399,1317,1318,4,265,985,1319,1002,907,285,380,914,1135,14]),
  (scl [-51,-16,-20,231,230],[983,240,261,502,1131,1138,689,943,265,985,657,458,9,1139,687,8]),
  (scl [42,45,-2,232,229,-16,-20,231,230],[533,441,657,288,729,10,985,990,412,1141,1142,1319]),
  (scl [-42,22,229,-16,-20],[236,986,486,496,635,659,1050,1132,745,7,716]),
  (scl [-16,-20,6,231,230,-228,-242],[1044,1049,1047,1048,232,533,441,262,1321,11,204,224,95,2,399,1323,288,1322,10,409]),
  (scl [-78,-176,-24,-2,-48,-17,-20],[588,492,1097,1095,1096,1099,1]),
  (scl [-45,-242,-243],[235,1049,1047,1048,232,236,986,1044,1320,5,413,1306,6,134,214,219,1316,1324,4,533,532,531,441,262,1002,409,487,525,637,907,253,348,351,529,659,550,11,231,204,224,95,10,2,538,588,799,399,592,492,634,704,7,514,530,15,1090,339,1325,645,14,18,225]),
  (scl [-49,229,-2,34,-17,-20,230],[983,236,986,399,439,1072,649,1133,1189,1267,1083,1084,1085,1086,8,245,392,436,7]),
  (scl [229,-2,34,-17,-20,230,-228,-242],[1044,236,986,439,1040,492,588,399,533,441,262,1327,10,224,11,1073,1163,1263,550,496,659,1132,745,489,7]),
  (scl [-2,-242,-243],[235,1044,1326,1148,1320,5,413,1306,6,134,214,219,1316,1324,4,262,1054,592,1328,229,204,11,387,388,661,18]),
  (scl [-228,-242,-243],[986,236,1044,232,1048,1047,1049,235,134,214,219,1316,1320,5,262,413,441,531,533,1324,4,1329,2,103,74,88,95,102,1308,11,15,270,1073,1163,1263,550,604,10,432,496,608,1074,658,1267,640,1108,7,1068,1069,457,18]),
  (scl [-242,-243],[1306,6,1330]),
  (scl [-71,234,-49,58,54,55,-42,53,-17,-20],[1152,1017,434,1020,343,344,512,1082,12]),
  (scl [-56,71,235,-49,-17,-51,-20],[1152,356,1149,362,562,482,642,1009,1070,1000,13]),
  (scl [-57,71,235,67,66,64,69,65],[995,1010,523,13]),
  (scl [-60,236,-49,-17,-51,-20],[430,425,550,659,532,373,1065,1071,14]),
  (scl [-62,236,-49,-33,-17,-51,-20],[430,425,550,532,453,1081,1187,14]),
  (scl [-49,54,142,-33,-17,-51,80,-223,-20,-228],[1044,1152,1017,1076,356,1149,550,434,362,562,1075,482,642,531,658,15,97,98,99,1332,1333,1334,1335,1336,12,998,1013,437,13]),
  (scl [-102,-33,-22,-17,-51,80,-223,-20,-228],[1044,1152,1017,550,434,659,356,1075,270,533,532,531,441,477,1069,1076,1337,10,86,84,85,15,339,604,361,1020,343,344,12,1026,1027,373,1065,14]),
  (scl [-103,-33,-22,-17,-51,80,-223,-20,-228],[1044,1152,1017,550,434,659,356,1075,270,533,532,531,441,478,1068,1076,1337,10,86,84,85,15,339,604,361,1020,343,344,12,1026,1027,373,1065,14]),
  (scl [-240,-17,-51,80,-223,-20,-228,242],[1044,270,1128,533,531,441,87,100,10,15,1077,1078,658,1108,1080,1079,20]),
  (scl [-142,240,-22,-51],[465,457,477,478,18]),
  (scl [-33,240,-22,-17,-51,80,-223,-20,-228],[465,457,1338,1339,18]),
  (scl [-17,229,-51,80,-223,-20,-228,242],[236,986,983,1044,943,1263,1163,270,533,531,441,1073,550,265,416,435,475,496,659,1051,1132,745,1185,489,7,1340,1341,1342,8,75,77,10,15,658]),
  (scl [-230,142,48,80,-223,-20,-228],[1044,533,531,441,75,77,10,15,658]),
  (scl [-237,230,17,-223,-20,-228,-243],[1044,262,96,11,413,133,82,4,1321])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [142,17,-223,-20,-228,-243],[1044,262,96,11,270,1308,533,531,441,413,1344,1345,15,658,10,128,80,4,1321]),
  (scl [-16,34,230,-142,-51,-20],[983,1106,1105,943,261,1131,985,458,8]),
  (scl [-37,29,-49,231,16,45,22,229,-51],[236,986,656,1267,1263,1163,502,389,401,1185,1265,7,9,426]),
  (scl [230,22,229,-223,-20,-228,-243],[1044,983,236,986,1331,96,1308,262,11,1343,1346,655,1106,1105,943,1263,1163,270,533,531,441,413,1345,15,380,1148,1347,4,105,31,10,1074,649,1267,1348,8,244,245,391,7]),
  (scl [22,229,-223,-20,-228,-243],[1044,236,986,1331,96,1308,262,11,1343,1263,1163,270,533,441,413,1349,75,30,10,4,1074,1140,727,728,474,7]),
  (scl [229,-223,-20,-228,-243],[1044,262,96,11,1308,413,1331,1343,1346,1350,1341,38,78,4,1138,1347]),
  (scl [-223,-20,-228,-243],[1044,1128,533,531,441,413,262,1331,96,1308,11,270,1351,70,73,104,71,15,10,409,1077,1078,658,1148,1347,4,1108,1080,1079,20]),
  (scl [-229,-240,80,48,142,-20,-228],[1044,533,531,441,201,206,10,15,658]),
  (scl [-49,16,230,-51,-2,-20,-228],[1044,1054,270,308,387,592,661,388,18,1353,531,413,409,658,1148,15,1327,132,4]),
  (scl [-17,229,-51,22,-20],[236,986,1263,1163,1073,550,496,659,1132,745,489,7]),
  (scl [16,230,-51,-2,-20,-228],[1044,399,1054,270,308,387,592,661,388,18,1353,1355,533,441,413,1354,4,10,127]),
  (scl [-231,-240,80,48,142,-20,-228],[1044,533,531,441,216,218,10,15,658]),
  (scl [-230,-240,80,48,142,-20,-228],[1044,533,531,441,209,213,10,15,658]),
  (scl [-51,-2,-20,-228],[592,1054,270,308,387,388,661,18,1357,1358,1356,1321]),
  (scl [-16,232,231,230,229,-2,-20],[399,533,441,1323,288,1322,10,409]),
  (scl [-49,-17,230,229,-2,-20],[409,1327,1148]),
  (scl [-240,-20,-228,-243],[232,1048,1047,1049,1044,236,986,262,648,1352,2,1359,11,205,228,399,533,532,531,441,413,135,211,217,223,225,1360,4,258,259,1361,10,411,538,539,1089,588,626,799,973,9,492,704,1002,487,637,1053,530,15,253,348,339,604,7,516,1325,14]),
  (scl [-48,240,-2,-20,242],[592,1128,588,492,634,514,18,1100,645,1092,1093,1094,20]),
  (scl [-24,-71,-17,-116,-78,-2,-20],[382,1126]),
  (scl [-37,26,27,24,25,29,229,22],[236,986,389,401,7]),
  (scl [26,27,24,35,42,-17,231,230,29,229,22,-20],[983,236,986,657,491,259,258,1365,431,1002,9,364,1055,1107,8,255,363,7]),
  (scl [-26,44,42,40,41,231],[348,1146,1002,9]),
  (scl [-27,35,-17,230],[983,251,345,346,347,367,392,8]),
  (scl [-232,-116,-78,16,-20,-228,-243],[232,1048,1047,1049,1044,648,1352,2,1137,262,1359,11,205,228,399,531,413,208,128,215,4,258,259,1130,1103,657,1367,1368,1366,1098,1364,515,604,15]),
  (scl [-17,41,-49,-78,229,-2,-20,-228],[1044,412,409,262,1359,11,259,1361,1130,207,657,9]),
  (scl [-40,230,36,34,25,39,29,229,22,-20],[983,236,986,370,385,421,426,660,790,1295,8,7,498]),
  (scl [42,40,231,41,43,45,-20],[657,9]),
  (scl [-116,-78,16,-20,-228,-243],[232,1048,1047,1049,1044,236,986,1331,648,1352,2,1362,1363,262,1359,11,205,228,1054,399,533,531,441,413,1137,1369,10,409,412,649,1267,658,656,1148,15,945,1370,4,124,125,1371,1372,486,496,635,659,1050,745,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-42,29,229,22,-20],[236,986,486,496,635,659,1050,1132,745,7]),
  (scl [-30,37,231,230,42,-2,-20],[983,657,244,255,263,370,529,575,8,1002,365,1055,9]),
  (scl [26,27,24,25,231,230,29,229,-2,-20],[236,986,983,399,1374,1365,1375,7,256,257,363,391,414,487,576,790,8,1372,364]),
  (scl [-26,231,230,42,-2,-20],[983,254,348,436,599,650,1146,1295,631,1002,1372,8,365]),
  (scl [-27,230],[983,251,252,345,346,367,392,498,8]),
  (scl [34,35,39,43,38,36,40,33,231,230,44,42,16,48,-233,46,47,18,-228],[983,1044,1002,8,9,439,656,4,10,126]),
  (scl [-24,231,230,-105,-78,16,-20,-228,-243],[232,1048,1047,1049,1044,648,1352,2,399,262,1359,11,205,1128,1091,1092,1331,1373,20,1136,1374,657,1362,1363,228,533,531,441,413,245,426,393,1098,593,1109,781,974,1379,1148,409,10,128,4,515,1110,15,604]),
  (scl [-25,29,16,48,-233,46,47,18,-228],[1044,491,1267,4,10,126]),
  (scl [231,230,24,25,29,229,-2,-20],[1378,399,1374,1377,1376]),
  (scl [230,24,29,16,-20,-228,-243],[232,1048,1047,1049,1044,413,441,533,262,648,1352,2,1359,11,1331,1362,1363,1381,205,1382,230,215,4,10,1361]),
  (scl [-230,-78,16,48,229,-2,-20,-228],[1044,262,1359,11,533,441,413,124,208,4,10,258,1370]),
  (scl [-231,230,16,-20,-228,-243],[232,1048,1047,1049,1044,1331,648,1352,2,1362,1363,262,1359,11,205,533,441,413,230,215,4,10,1361]),
  (scl [-78,16,-20,-228,-243],[232,1048,1047,1049,1044,1331,648,1352,2,1362,1363,262,1359,11,205,228,592,557,1128,533,531,441,413,1091,1092,1373,20,1136,1384,1383,1385,1012,1380,18,912,977,15,10,128,4,1110,604]),
  (scl [-34,-24,16,-20,-228,-243],[232,1048,1047,1049,1044,245,648,1352,2,584,764,1022,1386,1331,1362,1363,262,1359,11,533,532,441,413,1148,1190,409,10,128,221,4,14,1090]),
  (scl [230,-24,16,-20,-228,-243],[232,1048,1047,1049,1387,648,1352,2,584,384,1050,659,781,1109,593,393,426,245,1331,1362,1363,262,1359,11,533,441,413,1385,1379]),
  (scl [-24,16,-20,-228,-243],[232,1048,1047,1049,1044,262,648,1352,2,1359,11,413,1050,426,1109,659,1387,1002,1388,207,124,9,4,258]),
  (scl [-49,105,240,-2,-20],[592,557,630,977,18]),
  (scl [-76,237,79],[339,511,15]),
  (scl [24,25,231,226,230,229,-2,-20],[413,1382,489,716,4]),
  (scl [-73,-232,-20,-228,-243],[1044,232,1048,1047,1049,262,648,1352,2,1359,11,215,128,208,205,1026,668,1392,584,1389,1007]),
  (scl [-77,-232,-20,-228,-243],[1044,232,1048,1047,1049,262,648,1352,2,1359,11,215,128,208,205,1027,668,1392,584,1389,1008]),
  (scl [78,-20,-228,-243],[232,1048,1047,1049,1044,531,262,648,1352,2,1359,11,228,1391,1331,1362,1363,205,533,532,441,645,1390,10,208,128,215,221,1393,1394,14,1022,379,584,1392,253,499,1132,789,1002,659,9]),
  (scl [-66,36,39,34,230,37,33,-20],[983,520,1104,8]),
  (scl [-25,235,231,230,37,33,42,64,71,40,72,-2,-20],[983,657,598,253,499,368,485,668,1002,9,996,1058,364,1396,13,1149,384,633,8]),
  (scl [-29,-78,-2,-20,242],[1092,1091,1128,1136,1137,20]),
  (scl [-232,24,29,37,33,42,64,71,40,72,229,-2,-20,-228],[1044,262,1359,11,208,215,220,1382,1397]),
  (scl [-20,-228,-243],[1049,1047,1048,232,1044,236,986,1331,262,441,533,648,1352,2,399,1359,11,205,1362,1363,1395,374,1386,240,1154,739,1323,657,729,985,458,1398,474,1399,10,1141,1142,1267,1140,728,7]),
  (scl [-51,-78,-16,21,-81,-2,231,230,229],[1378,502,1163,794,943,914,265,985,1319])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-78,-16,21,-81,-2,233,231,230,229],[1378,1401,11,692,693,952,1312,981,1034,985,975,1319]),
  (scl [-50,26,42,33,-16,-81,-2,231,230,229],[1378,692,952,981,1319]),
  (scl [-45,78,-16,-81,76,236],[1002,907,285,380,1135,14]),
  (scl [26,42,33,45,-16,-81,-2,233,231,230,229],[1378,1403,11,502,943,1319]),
  (scl [42,33,45,-16,-81,-2,233,231,230,229],[458,1157,240,1405,975,1367,1014]),
  (scl [-42,-16,233],[265,693,11]),
  (scl [24,26,25,31,30,-16,22,27,229],[236,986,716,7]),
  (scl [-16,21,-81,-2,76,236,233,231,230,229],[399,1378,1402,1404,1407,1406,244,391,395,849,1408,245]),
  (scl [-33,16,22,27,229,226],[236,986,244,245,391,395,849,7,489,861,4]),
  (scl [-29,25,16,233,226],[489,4,332,1245,11]),
  (scl [-18,-30,233],[332,1268,11]),
  (scl [-50,45,41,44,40,231],[692,693,9]),
  (scl [-30,37,33,16,-2,234,233,231,230,226],[1152,1017,983,1054,1076,1101,255,370,396,636,743,1412,4,258,1052,1102,1273,431,1067,1002,1413,11,943,550,356,1274,416,12,8,357]),
  (scl [25,24,26,16,-2,234,233,231,230,229,226],[236,986,983,1378,399,1410,1411,1365,1414,7,256,257,363,414,487,745,790,1413,11,502,943,9,8,416]),
  (scl [-25,33,16,-81,-2,233,231,230,226,-227,-228],[1044,983,253,499,1132,789,1267,368,485,668,1002,996,1025,1058,1413,11,270,502,943,9,297,320,416,418,695,744,698,4,10,402,360,162,8,13,1254]),
  (scl [34,-17,35,39,38,36,33,230],[983,8,439]),
  (scl [-42,-51,-24,33,16,-81,-2,76,236,230,226],[781,593,393,320,416,797,4,1090,1417,1148,1190,380,914,14]),
  (scl [-51,-24,16,-81,-2,76,236,231,230,229,226,-227,-228],[983,1044,781,593,393,426,1050,1378,399,1410,502,1418,550,4,366,400,381,1270,1318,906,1046,1275,9,382,8,162,1149,376,377,910,13,1160]),
  (scl [-24,16,-81,-2,76,236,233,231,230,229,226,-227,-228],[1050,426,1419,11,332,692,693,4,258,980,9]),
  (scl [24,25,226,16,-2,234,233,231,230,229],[1415,1163,11,332,518,4]),
  (scl [16,-81,-2,76,236,234,233,231,230,229,226,-227,-228],[399,1378,1410,1416,1420,1421]),
  (scl [-81,-228,-2,76,236,234,233,231,230,229,226,-227],[1422,484,1409]),
  (scl [-227,-228,-243],[232,1048,1047,1049,1044,53,115,145,153,159,171,172,173,174,1316,1307,1308,1391,2,15,1423]),
  (scl [-228,-243],[235,1400,5,1424]),
  (scl [-16,27,26,-37,29,-2,229],[401,389,399,690,474,402,1408]),
  (scl [-25,231,44,43,-21],[253,499,789,1002,1006,9]),
  (scl [45,42,231,16,-51,232,22,229,-21],[1159,1144,1163,1263,502,1185,1427,1365,426,270,9,1348,500,765,10]),
  (scl [-45,48,232,-21],[409,417,501,10])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-2,229,-243],[235,1044,1425,6,238,5,701,260,237,399,1291,484,15,192,195,11,270,1144,1159,1163,1263,1426,1429,1148,1006,439,1428,4,118]),
  (scl [-231,-51,16,-223,-21],[235,1152,1044,1159,476,308,270,238,5,701,237,24,4,264,642,550,330,483,356,362,439,440,707,738,1149,1148,1190,10,377,186,59,60,1391,15,360,380,914,14,1062,1125,13]),
  (scl [-42,237,-51,16,-223,-243],[235,1044,1152,1425,6,701,308,15,1391,1159,270,238,5,237,1006,297,418,422,695,706,707,738,797,1148,1190,10,377,380,914,59,60,120,14,4,1062,1125,356,360,13,1149]),
  (scl [42,-51,22,16,229,-243],[235,232,1048,1047,1049,1044,1425,6,791,1430,2,1431,270,238,5,237,550,4,120,1429,1428]),
  (scl [-51,22,16,229,-243],[235,232,1048,1047,1049,1044,1425,6,791,1430,2,238,5,270,1433,418,422,695,1432,10,192]),
  (scl [-42,-17,232,-21],[264,418,422,626,10]),
  (scl [-49,34,33,-17,230,-21],[983,439,423,649,1145,1189,8]),
  (scl [48,33,-17,232,230,-21],[983,264,1429,1148,439,1436,10,419,420,1179,916,8]),
  (scl [22,16,229,-243],[235,232,1048,1047,1049,1044,1425,6,791,1430,2,238,5,260,237,1434,11,185,189,122,57,1378,4,1410,258,259,1435,1437,411,941,942,9]),
  (scl [-48,232,16,-223,-243],[235,1044,1425,6,238,5,260,237,270,411,11,122,57,4,258,259,1435,941,942,9]),
  (scl [-43,46,48,232],[250,412,10]),
  (scl [-66,-81,-49,-44,53,234,-17,-21],[1152,1017,1279,1108,1076,361,1005,522,702,1284,1289,1290,12]),
  (scl [-56,-49,76,-33,236,-21],[717,430,425,378,427,14]),
  (scl [-59,72,66,67,68,-49,-44,-33,235,-17],[371,761,642,446,1285,13]),
  (scl [-62,72,66,67,68,-49,69,64,235,65],[344,546,13]),
  (scl [-63,72,66,67,68,69,64,235,65],[343,978,13]),
  (scl [-60,72,66,67,68,-49,69,64,235,65],[996,1082,13]),
  (scl [72,-81,56,-49,-44,-33,235,234,-17,-21],[1152,1017,438,1441,1279,1108,1076,375,361,360,371,761,642,1443,1444,1445,1446,12,1015,1283,13]),
  (scl [-81,-49,-44,76,-33,238,236,235,234,-17,-22,-21],[1152,1017,1442,929,930,717,430,425,1215,438,984,361,1279,1108,1076,1447,998,1019,374,503,505,506,508,509,1197,14,1022,12,1286,1287,1288,16]),
  (scl [-49,-44,-33,240,238,237,236,235,234,-17,-22,-21],[1152,1017,1215,438,984,701,1391,927,930,929,1442,1448,15,912,913,704,18,1005,522,793,1201,1284,1289,1290,521,555,1076,12,1067,1172,1280,1281,1282,447,448,16]),
  (scl [-54,-47,-44,-33,240,238,237,-17,-22,-21],[1177,1169,1167,510,1215,984,701,1067,1170,1171,1172,1173,1176,1178,447,16,15,555,912,913,18]),
  (scl [-66,56,60,55,54,-47,-33,234,-17,-21],[1152,1017,1108,1076,438,517,1165,1166,1201,12]),
  (scl [-72,-47,76,-33,238,236,-17,-22,-21],[1169,1167,510,429,428,424,1215,984,374,504,505,506,507,508,509,14,16,1168]),
  (scl [-59,68,66,67,72,-47,69,-33,235,-17,-21],[761,642,1174,1175,13]),
  (scl [56,60,55,72,54,-47,69,-33,237,235,234,-17,-21],[1152,1017,1149,1108,1076,761,438,642,701,1451,704,15,360,361,1445,1453,12,344,1292,13]),
  (scl [-56,77,73,74,76,-33,236,-21],[378,427,14]),
  (scl [55,56,72,54,-47,69,-33,237,235,234,-17,-21],[761,642,1149,1454,996,1005,762,705,1150,13]),
  (scl [-17,48,232,-22,-223,-243],[235,1044,1425,6,1429,1148,1006,238,5,701,260,258,259,264,550,11,185,62,63,64,65,66,67,57,1437,1391,1440,9,371,1449,10,424,428,429,1450,1452,1455,1456,1022,949,14])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-226,-22,-223,-243],[1044,1425,6,260,37,38,11,457,463,464,465,18]),
  (scl [-51,-22,16,-223,-243],[235,1044,1425,6,237,1458,4,238,5,270,550,1457,1432,61]),
  (scl [16,229,-243],[235,232,1048,1047,1049,1044,1425,6,791,1430,2,238,5,260,237,1438,1458,4,1459,11,189,1439,1457]),
  (scl [233,-16,-223,229,-21],[235,1044,1154,238,5,701,260,1308,11,1144,1159,1163,1263,474,458,985,395,341,1365,15,457,463,464,465,68,18]),
  (scl [-51,237,-16,-21],[1154,701,308,1159,15,458,341,985]),
  (scl [47,42,44,231,232,-16,-21],[288,1429,240,473,755,9,10,694]),
  (scl [42,-81,33,231,234,232,230,-16,-21],[983,1152,1017,1060,1151,458,1157,240,288,1429,1148,1463,250,419,420,456,916,9,8,471,472,1014,470,632,740,741,1161,12]),
  (scl [-81,33,-21,231,234,232,230,-16],[1152,1464,1006,418,422,695,1148,10,1003]),
  (scl [-78,56,59,58,69,53,60,-41,54,65,66,55,235,234,-16,-21],[1152,1017,1154,739,1149,1334,1029,374,703,12,13,749]),
  (scl [56,60,-38,-41,-47,66,55,76,236,235,234,-16,-21],[1152,1017,460,1154,739,1149,653,1334,741,740,632,456,429,428,424,1466,14,1188,1161,12]),
  (scl [229,-243],[235,1049,1047,1048,232,1044,983,1425,6,238,5,791,701,1430,2,1460,240,1154,739,1461,185,189,62,63,64,65,57,1391,1462,723,985,458,1157,1465,15,737,945,1011,335,1148,1149,1006,1463,250,419,420,424,428,429,460,9,8,1293,653,1467,1009,378,14,374,703,13]),
  (scl [-47,-16,-243],[1044,235,232,1048,1047,1049,1152,1017,1425,6,791,1468,238,5,260,178,11,1462,55,2,1162,1134,1255,783,1101,1154,1159,458,467,181,179,1158,708,1076,424,428,429,697,456,1297,14,12,454]),
  (scl [-16,-243],[235,1044,1049,1047,1048,232,1425,6,260,238,5,1468,178,11,1159,270,791,1154,739,459,1462,458,192,55,180,985,2,341,494,753,690,754,1469,473,755,10,730,751,752,13]),
  (scl [-237,-243],[235,1044,1470,1425,6,260,238,5,1468,178,11,1159,270,237,192,117,1429,4,1148,439]),
  (scl [-243],[235,1049,1047,1048,232,1044,1425,6,237,238,260,701,791,5,1468,178,1308,11,1470,1471,15,484,2,36,1432,4,550]),
  (scl [-226,-229,-21],[235,1044,1049,1047,1048,232,238,5,791,701,23,116,117,2,1308,15,484]),
  (scl [-233,-229,-21],[235,1044,1049,1047,1048,232,238,5,791,701,177,54,2,1291,484,15]),
  (scl [-229,-21,16],[235,1152,1049,1047,1048,232,1044,238,5,791,701,260,237,1473,4,642,1474,1308,11,1159,550,330,356,362,439,707,738,1435,1149,1148,1190,175,176,377,1391,15,484,360,380,914,2,14,59,1062,1125,13]),
  (scl [-17,-51,-81,76,-21],[235,232,1048,1047,1049,1152,1044,1159,791,484,2,238,5,642,360,550,330,356,362,439,707,738,1435,1149,1148,1190,60,59,377,380,914,14,1062,1125,13]),
  (scl [-51,-81,76,-21,16],[235,232,1048,1047,1049,1044,791,484,2,1475,238,5,237,270,1431,1476,4,28,25,1429,1148,1006,1428,457,463,464,465,18]),
  (scl [48,45,-81,237,-21,16],[1044,232,1048,1047,1049,235,237,238,5,791,484,2,260,701,1391,1477,11,26,4,264,259,258,56,1378,58,1435,57,63,62,67,66,64,1475,1440,1437,9,1410,371,1448,10,424,428,429,1450,1452,1455,1456,1022,949,14]),
  (scl [45,-81,237,-21,16],[1044,232,1048,1047,1049,235,237,238,5,791,484,2,260,701,1391,1477,11,26,4,259,258,58,1435,57,1478,411,942,9]),
  (scl [-81,237,-21,16],[235,1049,1047,1048,232,1044,701,1391,238,5,791,260,237,484,2,1477,11,26,58,4,1479,941,1429]),
  (scl [237,-21,16],[235,1049,1047,1048,232,1044,1475,238,5,791,701,237,1480,15,1291,1308,2,64,66,67,26,58,62,63,56,57,4,1435,1378,258,259,264,704,1005,522,702,1180,799,1002,1440,1437,9,1410,1449,10,1450,1451]),
  (scl [45,-17,-21,16],[235,1044,1049,1047,1048,232,259,258,1481,1475,238,5,791,260,1148,1006,550,11,65,121,184,187,188,2,1378,399,1410,1437,411,942,9]),
  (scl [75,73,74,-42,76,236,77,-17],[643,14]),
  (scl [-17,-21,16],[235,1044,1049,1047,1048,232,1472,1481,1475,238,5,791,1164,260,264,1482,1002,409,417,907,941,253,431,10,61,119,188,190,191,186,183,2,11,1421,783,550,330,979,1090,1483,1184,1182,1183,1181,21]),
  (scl [-21,16],[235,1044,1049,1047,1048,232,237,238,260,791,5,1475,1481,1484,4,118,119,121,27,11,2,270,399,1429,1148,1428,1006])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-227,232,17,-237,16],[1044,1049,1047,1048,232,1485,6,143,168,47,114,158,1316,4,2,332,399,11,1318]),
  (scl [-20,17,-237,16],[1044,1049,1047,1048,232,1485,6,262,413,648,4,129,34,11,2,1359]),
  (scl [17,-237,16],[235,1044,1485,6,1487,5,164,1486]),
  (scl [-227,-237,16],[1044,1049,1047,1048,232,1488,488,264,1485,6,143,168,47,114,152,164,2,1378,399,1317,1410,11,271,272,951,952,10,409,649,1189,1148,1417]),
  (scl [-2,232,-20,-17,-237,-228],[1044,441,262,264,1359,11,202,210,226,227,1361,1363,10]),
  (scl [-223,-20,-17,-237,-228],[1044,262,101,73,91,1308,11,1343]),
  (scl [-237,16],[235,1049,1047,1048,232,1044,1485,6,1488,488,1489,5,262,1491,2,1359,1490,11,222]),
  (scl [-25,236,242,-2,76,-20,-17],[532,668,491,1026,1027,1065,1398,14]),
  (scl [-71,-78,-24,242,-2,-20,-17],[1092,1091,1128,1110,1364,20]),
  (scl [-232,-2,-20,-17,16],[1044,262,1485,6,1359,11,399,1492,531,1391,532,259,258,126,200,224,208,215,221,1493,1392,489,1050,584,1098,1109,1090,1374,1022,9,907,14,1494,515,604,15]),
  (scl [230,242,229,232,-2,76,-20,-17,-228],[1044,262,1359,11,399,532,441,264,259,258,1378,1361,10,411,538,1088,588,973,1363,626,492,217,225,1377,1372,1053,1366,1002,1090,530,14,1325]),
  (scl [242,229,-2,-20,-17,16],[1044,1495,262,1485,6,1359,11,1492,531,1391,441,264,1496,211,1363,10,1384,1390,645]),
  (scl [229,-2,-20,-17,16],[1044,1495,262,1485,6,1359,11,592,399,1492,531,1391,532,441,264,1497,212,1378,1361,1328,10,253,348,1190,431,351,538,588,1365,492,634,1090,514,530,1325,645,14,18,225]),
  (scl [-2,-20,-17,16],[1044,441,262,264,259,258,1485,6,1359,11,1495,1498,203,204,199,1363,1440,10,409,1390,1372,645,1130]),
  (scl [48,230,231,232,239,236,229,-20,-17,237],[531,1391,532,441,264,259,258,1440,10,409,425,430,649,1133,1189,1148,1372,1483,297,415,416,659,1374,919,704,1417,442,1129,569,15,658,604,629,444,445,449,450,17]),
  (scl [-22,-78,-71,-37,238,-20,-17],[639,1122,1113,1114,1119,1118,1121,1120,1123,1115,1116,1117,16]),
  (scl [-78,-71,29,-37,26,42,35,230,242,231,240,238,229,-20,-17],[608,1378,1128,1501,1366,1124,1126,1111,1112,607,20,18,1100]),
  (scl [-233,-20,-17,16],[232,1048,1047,1049,1044,488,1499,2,1492,531,1391,532,259,258,1485,6,72,90,92,93,94,83,81,95,76,1500,411,538,1088,973,626,799,539,1372,704,1367,1002,15,431,351,604,1125,1502,14]),
  (scl [229,-51,80,-223,-20,-17,-228],[1044,550,659,1051,475,435,416,943,1355,1343,79,102,1417,1342]),
  (scl [-20,-17,16],[1049,1047,1048,232,1044,488,264,1492,1485,6,262,441,531,1128,1499,2,1503,1308,11,15,270,1504,71,74,10,1077,1078,658,1108,1080,1079,20]),
  (scl [-51,-223,233,-17,16],[1044,235,983,1152,1017,1505,5,1485,6,40,1378,50,46,44,42,22,39,1307,1492,1308,15,361,1391,264,270,943,550,330,483,356,10,416,1264,409,425,430,649,1265,1148,1483,8,1036,378,1187,1196,814,438,1410,457,465,1341,1076,12,1068,1069,18]),
  (scl [-62,67,69,64,-49,-50,235,68,-17],[642,1019,1030,1444]),
  (scl [-60,67,69,64,-33,-49,-50,235,68,-17],[642,1197,1198,1446]),
  (scl [-59,-33,-49,-50,236,76,-17],[430,425,1127,1199,1200,14]),
  (scl [-63,67,69,64,-50,235,68,65],[997,998,1445]),
  (scl [-56,70,67,71,69,64,-50,235,68,65],[994,702,13]),
  (scl [-223,233,-17,16],[235,1044,1152,1017,1307,1492,1308,15,361,360,1391,1505,5,642,264,259,258,1485,6,42,44,45,40,41,46,1506,11,271,272,951,952,527,10,1076,409,649,1189,1148,1413,1417,350,371,1156,699,375,700,1067,1507,1508,1509,1510,1511,12,993,522,13]),
  (scl [-235,-50,-2,-81,-227,-228],[1044,112,141,150,157,162,1314])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-64,13,-50,-2,-81,-227,-17,-228],[1044,980,259,258,350,761,1413,154,146,1310,1309]),
  (scl [-69,39,45,-50,22,-17,16],[235,1044,1148,952,951,1505,5,259,258,1485,6,371,653,1413,108,137,146,1378,1417,1410]),
  (scl [-231,13,-50,233,-17,16],[235,232,1048,1047,1049,1044,488,1512,2,399,1307,1492,1308,15,1505,5,1485,6,154,108,137,146,1310,1378,1309,1410]),
  (scl [-55,-50,233,-17,16],[232,1048,1047,1049,235,1485,6,1505,5,1307,1492,1308,15,488,1512,2,1513,922,980,638,1052,399,360,642,259,258,1022,355,359,1514,1515,1516,1413,699,375,13]),
  (scl [-44,67,235,66,-50,72,70,68,-81,65],[350,371,699,13]),
  (scl [-50,233,-17,16],[235,232,1048,1047,1049,1044,488,1512,2,638,1052,1307,1492,1308,15,360,1505,5,642,264,259,258,1485,6,271,272,980,922,1148,1513,1517,1149,1518,1413,154,1516,10,480]),
  (scl [-231,-51,-2,-227,-17,-228],[1044,154,137,146,1317]),
  (scl [230,232,-51,-2,57,76,-227,-17,-228],[1044,1152,1017,270,483,264,10,409,1148,1189,649,430,425,550,416,1274,356,330,943,1052,1067,1054,1076,1273,1101,1317,1417,140,142,438,664,1483,12,814]),
  (scl [232,-51,-2,57,68,76,-227,-17,-228],[1044,236,986,1152,1017,550,744,1274,362,356,483,1263,1163,270,1052,1067,1054,1076,1273,638,1101,399,642,264,10,1267,1072,1265,489,1083,1086,1521,136,149,150,7,641,382,663,12,757,760,13]),
  (scl [233,-17,16],[235,1049,1047,1048,232,1044,1505,5,488,1492,1485,6,1307,1308,1391,15,360,361,1512,2,1519,11,1520,1522,138,163,109,147,161,1423]),
  (scl [-42,38,33,232,230,-17],[264,415,416,418,626,10,409,649,1148,1417]),
  (scl [-49,42,30,26,25,27,-2,231,229,-17],[236,986,489,399,259,258,409,412,1072,9,1086,1050,7]),
  (scl [-43,232,46],[411,1440]),
  (scl [45,42,38,43,33,231,230,-17],[259,258,1148,9,386,1045,1063,1417]),
  (scl [-59,26,25,-81,33,-2,240,232,231,230,242,236,229,-17],[236,986,489,339,264,1526,399,1378,1023,741,743,1524,1525,1527,1002,487,284,380,431,433,7,908,1125,10,758,14,1303,965,966,1093,1094,967,968,20,18,1100]),
  (scl [-53,33,232,231,230,-17],[264,1526,259,258,632,670,1156,1524,1002,9]),
  (scl [45,42,43,33,231,230,-17],[259,258,9,1527,372]),
  (scl [-34,60,55,-81,33,-2,240,234,232,231,230,242,236,229,-17],[1152,1017,668,1529,1052,1067,1054,1076,1273,1102,1101,348,691,1528,12]),
  (scl [-42,33,232,230,-17],[264,418,626,1524,10,1189]),
  (scl [-81,33,-2,240,234,232,231,230,242,236,229,-17],[264,1526,1532,1530,1002,351,253,399,348,1378,431,1365,1090,1294,907,409,339,284,380,1531,1021,908,14,10,1303,965,966,1093,1094,967,968,20,18,1100]),
  (scl [-48,81,-24,77,-34,-2,240,242,236,-17,237],[1090,538,758,799,704,15,528,14,1303,965,966,1093,1094,967,968,20,18,1100]),
  (scl [-17,16],[235,1044,1049,1047,1048,232,1492,1485,6,264,488,1505,5,1523,139,167,43,170,110,148,155,160,165,169,2,1378,399,1410,1526,1532,1530,1002,409,907,253,348,431,351,1365,1090,1533,1534,10,283,424,697,1391,15,14,912,913,1305,1304,18]),
  (scl [-76,237],[528,1391]),
  (scl [-45,72,-2,27,-18,235,232,229],[236,986,399,381,526,408,400,988,1002,376,377,409,487,910,950,253,348,1160,390,394,10,7,972,382,13]),
  (scl [45,33,43,40,41,42,231,230,16],[983,1148,9,372,386,1045,1063,1185,8]),
  (scl [-227,-233,16],[1044,1049,1047,1048,232,1492,1536,1535,1485,6,139,167,43,110,148,155,160,166,1316,4,1378,2,320,331,366,408,410,526,971,399,1526,1410,1538,409,907,1537,10,374,538,14]),
  (scl [-233,16],[235,1044,1049,1047,1048,232,1535,1485,6,1539,5,413,441,533,648,4,126,130,131,33,123,124,125,1526,2,399,1363,10,409,1133,1267,656,1374,1382,1372,426]),
  (scl [-20,16],[1049,1047,1048,232,1044,1540,1307,1492,1308,15,1535,1485,6,262,413,441,533,648,11,4,270,502,943,1359,2,32,35,29,30,31,10,409,649,1133,1267,656,658,1148,1341,1371,1374,1372])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-36,233],[943,952,11]),
  (scl [-41,-50,232,16],[272,271,500,656,10]),
  (scl [33,41,223,231,229,35,42,43,230,45,16],[983,1049,1047,1048,232,1378,1148,1540,1542,1538,385,426,647,789,1295,8,247,1296,1365,2,399]),
  (scl [-72,60,63,54,57,59,62,53,234,58,-50],[1152,1017,993,994,12]),
  (scl [-56,70,-29,67,71,69,64,235,-50],[654,1511,352]),
  (scl [-49,-29,-2,-44,-33,235,234,-50,-81],[1152,1017,664,1101,375,699,371,761,438,527,1076,1238,700,1240,1241,1237,1545,1546,12,1016,353,522,13]),
  (scl [-55,72,-29,67,71,69,64,235],[1015,1016,353,522,13]),
  (scl [-50,230,45,232,16],[235,1044,1049,1047,1048,232,236,986,1152,1017,1378,1541,5,1540,1307,1492,1308,15,1535,1485,6,271,272,332,692,693,951,527,4,1076,106,108,22,111,112,1543,1544,244,245,391,395,421,438,761,816,849,9,2,371,699,375,399,1101,664,7,1547,10,851,1229,1230,1231,1545,1548,12,1009,654,1511,352]),
  (scl [-42,-29,-33,-51,232],[270,418,695,1239,10]),
  (scl [-41,54,57,55,60,-29,-2,234,-33,-51,232,16],[1152,1017,1054,1076,664,1101,438,270,1540,1307,1492,1308,15,500,656,1014,10,12,1234]),
  (scl [-56,69,67,-29,235,64,-51],[1009,654,702,1000,1031,352,13]),
  (scl [54,57,55,60,-29,-2,235,234,231,-33,-51,45,232,16],[1152,1017,1149,1550,1054,1076,664,1101,761,438,421,502,1551,9,371,1552,12,998,1001,354,651,1445]),
  (scl [-54,-29,-2,-33,-51,232],[270,851,857,1240,10]),
  (scl [-57,-29,-2,-33,-51,232],[270,1235,1236,1242,10]),
  (scl [-55,-29,-2,236,-33,-51,232,76],[270,1021,1022,1232,1233,1033,10,425,430,14]),
  (scl [-226,-33,230,45,232,16],[235,1044,1049,1047,1048,232,236,986,1540,1549,11,817,395,391,245,244,1163,270,1378,1541,5,1492,1536,1485,6,106,108,22,111,112,113,2,399,7,1554,1555,1556,1553,1026,1027,454,814,1230,1237,14,10,424]),
  (scl [-60,236,77,73,74,-33,-51,76],[454,814,14]),
  (scl [-62,68,67,69,235,-49,-18,-33,-51],[400,761,1064,1191,1444]),
  (scl [-54,238,-22,-49,-18,-33,-51],[1204,1203,1215,984,1173,1205,1206,1207,1208,1209,1202,479,16]),
  (scl [-75,54,60,58,67,69,235,234,-49,-18,-33,-51],[1152,1017,400,761,438,1022,1036,378,920,1194,1559,12,1010,523,1192,1193,13]),
  (scl [-22,-49,-18,-33,-51,45,16],[235,1049,1047,1048,232,1044,1152,1017,430,971,400,366,331,320,817,761,438,421,502,1541,5,1540,1307,1492,1308,15,1536,1485,6,399,2,44,45,48,41,46,50,9,1341,371,375,1076,1558,1560,1561,14,1029,374,1032,453,1033,1195,12,995,523,1192,1193,13]),
  (scl [-33,230,45,232,16],[235,236,986,1044,1049,1047,1048,232,1540,1549,11,1163,270,1378,1541,5,1535,1485,6,244,245,391,395,817,1557,4,1411,408,526,10,1562,7,144,39,2,1054,388,661,387,1228,18]),
  (scl [-18,-2,41,25,39,33,-51,230,45,16],[235,1044,236,986,983,399,1163,502,1378,1148,1540,1542,1541,5,1485,6,320,410,1412,1245,1269,1270,1538,137,7,593,1046,8]),
  (scl [-24,37,231,-2,41,39,33,43,230,45,16],[983,1148,1540,1542,426,593,1538,8,416]),
  (scl [-42,37,-49,33,-51,230,34,36],[983,649,416,1264,8]),
  (scl [29,-2,-49,33,-51,230,45,16],[1044,235,236,986,1541,5,1485,6,1535,649,1267,656,1564,4,108,106,399,1163,502,1378,1148,1540,1542,1348,1565,1566,1538,370,790,7]),
  (scl [-49,223,33,-51,230,45,16],[235,1049,1047,1048,232,1044,502,1148,1540,1542,1541,5,1535,1485,6,649,1266,1267,656,2,1564,4,106,108,1567,247,1243,1566,1544]),
  (scl [-35,49,48,232],[420,954,10])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-41,49,223,33,-51,230,34,232,16],[983,1049,1047,1048,232,270,1569,1540,1542,1307,1492,1308,15,365,500,10,1244,1271,8,1272,909,2]),
  (scl [-42,49,48,232],[418,695,10]),
  (scl [-18,49,48,232],[408,526,10]),
  (scl [223,230,45,232,16],[235,1044,1563,1540,1549,11,502,270,1148,1541,5,1535,1485,6,1568,1569,1570,1571,1572,4,106,108,1544]),
  (scl [230,45,232,16],[235,1044,1541,5,1540,1535,1485,6,1549,11,502,1563,1573,22,41,4,320,366,410,1538]),
  (scl [-230,232,16],[235,1044,1049,1047,1048,232,1541,5,1540,1535,1485,6,146,40,107,136,1316,4,2,332,399,11,1318]),
  (scl [-51,232,16],[235,1044,1540,1307,1492,1308,15,1575,1574,380,907,501,409,1541,5,1536,1535,1485,6,270,914,1572,10,4,424,953,113,14]),
  (scl [232,16],[1540,1575,1574,409,501,1576,11,271,272,10]),
  (scl [16],[235,1044,1049,1047,1048,232,1485,6,1492,1536,1540,1307,1308,15,1541,5,1577,138,163,42,109,147,161,154,1423,1316,2]),
  (scl [-40],[1578,240]),
  (scl [-71],[1578,1154]),
  (scl [-64],[1578,739]),
  (scl [-6],[1578,924]),
  (scl [233,230,-232,51],[235,1044,1582,1049,1047,1048,232,1307,1308,11,260,262,6,5,164,138,163,42,109,161,154,1536,15,1423,2]),
  (scl [-227,-233,-45,-232],[1044,1582,1049,1047,1048,232,1578,160,58,188,6,2,701,737,484,15]),
  (scl [230,-45,-232,51],[235,1044,1582,1049,1047,1048,232,1578,1002,1135,253,907,1583,1584,5,238,532,6,222,126,83,200,224,215,221,1536,2,1392,584,474,992,1398,14]),
  (scl [-233,-230,-232],[235,1044,182,208,5,6,238]),
  (scl [-230,-232,51],[235,1044,1586,11,260,262,6,5,147]),
  (scl [-227,-233,-232],[232,1048,1047,1049,1582,1044,160,58,188,6,2,701,1291,484,15]),
  (scl [-232,51],[1578,1579,1581,1580,232,1048,1047,1049,1582,1044,235,1587,1378,1583,1585,1588,5,238,6,126,83,200,215,220,2,399,690,1323,657,1377,729,985,458,1397,1392,393,1109,1319]),
  (scl [-49,34,-20,230],[1578,983,990,649,991,755,451,1139,729,985,458,8]),
  (scl [-48,-2,-20,-233],[1578,1044,399,238,6,288,1323,203,204,1363]),
  (scl [-49,-20,230],[1578,466,1590]),
  (scl [-78,-81,98,-127,-22,239,-20],[685,682,684,679,680,681,683,17]),
  (scl [-20,-233,230,232],[1582,1049,1047,1048,232,1044,1578,1152,1017,1378,238,441,531,532,533,6,1592,10,288,538,973,1591,635,659,434,1066,2,1050,1132,1156,1157,91,72,90,93,89,716,458,1365,1536,985,711,513,15,1059,1060,1061,1593,14,1026,999,1057,1028,12]),
  (scl [2,223],[232,1048,1047,1049,1582,2]),
  (scl [227,20],[235,5]),
  (scl [229,22,25,30,29,31,27,26,24],[986,236,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [37,33,36,34,230,39,35,38],[983,8]),
  (scl [41,42,44,45,43,231],[1579,9]),
  (scl [56,54,59,58,55,57,63,53,234,62,60],[1017,1152,12]),
  (scl [70,68,235,67,69,72,65,66],[1580,1581,13]),
  (scl [-223,-229,-228,-227],[1044,39]),
  (scl [-223,-227,-228,-230],[1044,40]),
  (scl [-231,-223,-228,-227],[1044,41]),
  (scl [-223,-227,-228,-232],[1044,42]),
  (scl [-223,-228,-227,-233],[1044,43]),
  (scl [-234,-223,-228,-227],[1044,44]),
  (scl [-235,-223,-228,-227],[1044,45]),
  (scl [-236,-223,-228,-227],[1044,46]),
  (scl [-223,-237,-228,-227],[1044,47]),
  (scl [-239,-223,-228,-227],[1044,49]),
  (scl [-240,-223,-228,-227],[1044,50]),
  (scl [-241,-223,-228,-227],[1044,51]),
  (scl [-242,-223,-227,-228],[1044,52]),
  (scl [-223,-229,-227,-237],[1044,55]),
  (scl [-227,-233,-230,-223],[1044,56]),
  (scl [-231,-223,-233,-227],[1044,57]),
  (scl [-234,-223,-233,-227],[1044,62]),
  (scl [-235,-223,-233,-227],[1044,63]),
  (scl [-236,-223,-233,-227],[1044,64]),
  (scl [-223,-237,-227,-233],[1044,65]),
  (scl [-229,-223,-228,-230],[1044,70]),
  (scl [-223,-228,-230,-232],[1044,75]),
  (scl [-223,-233,-228,-230],[1044,76]),
  (scl [-240,-223,-228,-230],[1044,78])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-231,-223,-228,-232],[1044,80]),
  (scl [-229,-227,-230,-228],[1044,136]),
  (scl [-231,-229,-227,-228],[1044,137]),
  (scl [-229,-228,-233,-227],[1044,139]),
  (scl [-234,-229,-227,-228],[1044,140]),
  (scl [-236,-229,-227,-228],[1044,142]),
  (scl [-229,-237,-227,-228],[1044,143]),
  (scl [-231,-228,-227,-230],[1044,146]),
  (scl [-227,-228,-232,-230],[1044,147]),
  (scl [-227,-233,-230,-228],[1044,148]),
  (scl [-234,-227,-230,-228],[1044,149]),
  (scl [-235,-227,-230,-228],[1044,150]),
  (scl [-236,-227,-230,-228],[1044,151]),
  (scl [-227,-237,-230,-228],[1044,152]),
  (scl [-231,-228,-232,-227],[1044,154]),
  (scl [-231,-228,-233,-227],[1044,155]),
  (scl [-234,-231,-227,-228],[1044,156]),
  (scl [-235,-231,-227,-228],[1044,157]),
  (scl [-231,-237,-227,-228],[1044,158]),
  (scl [-236,-228,-232,-227],[1044,163]),
  (scl [-237,-228,-232,-227],[1044,164]),
  (scl [-234,-228,-233,-227],[1044,165]),
  (scl [-235,-228,-233,-227],[1044,166]),
  (scl [-237,-228,-233,-227],[1044,168]),
  (scl [-229,-237,-227,-232],[1044,176]),
  (scl [-234,-229,-227,-237],[1044,179]),
  (scl [-235,-229,-227,-237],[1044,180]),
  (scl [-236,-229,-227,-237],[1044,181])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-237,-227,-230,-232],[1044,183]),
  (scl [-237,-227,-233,-230],[1044,184]),
  (scl [-231,-237,-227,-233],[1044,187]),
  (scl [-235,-237,-227,-233],[1044,194]),
  (scl [-229,-228,-233,-230],[1044,198]),
  (scl [-237,-228,-233,-230],[1044,210]),
  (scl [-33,127],[1578,985]),
  (scl [-24,-37],[1578,248]),
  (scl [-42,-51],[1578,265]),
  (scl [-35,-49],[1578,991]),
  (scl [-48,42],[1578,288]),
  (scl [-81,-45,-48],[1578,1004]),
  (scl [126,-21],[1578,290]),
  (scl [-42,-79],[1578,293]),
  (scl [-55,-80],[1578,1011]),
  (scl [-63,-50,-127,-81],[1578,1039]),
  (scl [-66,-80],[1578,335]),
  (scl [-72,-75,-51],[1578,340]),
  (scl [-127,-81,-51],[1580,1578,341]),
  (scl [-53,-37],[1578,452]),
  (scl [-65,-49],[1578,455]),
  (scl [33,-37],[1578,458]),
  (scl [-69,-51,-21],[1578,459]),
  (scl [-65,-47,-21],[1578,460]),
  (scl [-34,-49],[1578,466]),
  (scl [-59,-33],[1580,1578,467]),
  (scl [-33,37],[1578,468]),
  (scl [-97,-41,-81,-22],[1578,469])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-41,-81,75],[1578,472]),
  (scl [-24,29],[1578,474]),
  (scl [-56,-77],[1578,1056]),
  (scl [-57,-81],[1578,1060]),
  (scl [-55,-81,-127],[1578,1061]),
  (scl [-63,-2],[1578,1134]),
  (scl [-30,-49,-20],[1578,1140]),
  (scl [-49,-27],[1578,1141]),
  (scl [-49,-26],[1578,1142]),
  (scl [69,-142],[1578,688]),
  (scl [-72,-2],[1578,690]),
  (scl [-46,-25],[1578,1147]),
  (scl [-29,24],[1578,716]),
  (scl [-54,-49],[1152,1578,718]),
  (scl [-101,-41],[1578,1153]),
  (scl [-60,-72,33],[1578,726]),
  (scl [-25,-49],[1578,727]),
  (scl [-31,-49],[1578,728]),
  (scl [-65,-46,81,-21],[1578,730]),
  (scl [-46,-31],[1578,1155]),
  (scl [-44,37],[1578,1157]),
  (scl [-53,-51,-21],[1578,1158]),
  (scl [-80,-21,-45],[1578,737]),
  (scl [-58,-38],[1578,740]),
  (scl [-57,-2,-21],[1578,1162]),
  (scl [90,-2],[1578,748]),
  (scl [-68,-55,-30],[1578,750]),
  (scl [-70,-46,-159,-127],[1578,751])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [-66,-46,-159,-127,-21],[1578,752]),
  (scl [-68,-2,-21],[1578,753]),
  (scl [41,-49],[1578,755]),
  (scl [-66,-38,-50,-60],[1578,803]),
  (scl [-47,-29,-51,-2,-34],[1578,870]),
  (scl [-62,-96,-51,-41,-29],[1578,872]),
  (scl [-62,-97,-51,-41,-38,-29],[1578,1246]),
  (scl [-62,-99,-41,-38,-29],[1578,1247]),
  (scl [-62,-100,-41,-29],[1578,875]),
  (scl [-62,-94,-41,-38,-29],[1578,1249]),
  (scl [-96,-29,-60,-51],[1578,878]),
  (scl [-99,-38,-60,-29],[1578,1251]),
  (scl [-94,-38,-60,-29],[1578,1252]),
  (scl [-55,-2,-51],[1578,1255]),
  (scl [-96,-60,-51,-22],[1578,1256]),
  (scl [-99,-38,-60,-22],[1578,1257]),
  (scl [-94,-38,-60,-22],[1578,1258]),
  (scl [-62,-96,-51,-41,-22],[1578,1260]),
  (scl [-62,-99,-41,-38,-22],[1578,1261]),
  (scl [-62,-94,-41,-38,-22],[1578,1262]),
  (scl [-66,-95],[1578,911]),
  (scl [-46,-26],[1578,1278]),
  (scl [-120,-33,-50],[1578,955]),
  (scl [-56,-47,-2],[1578,1297]),
  (scl [-68,-47,-2,-29],[1578,1298]),
  (scl [-68,-29,-2,-48],[1578,1299]),
  (scl [-56,-2,-48],[1578,1300]),
  (scl [-68,-38,-2,-48],[1578,1301])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC27 : List Step := [
  (scl [-57,-30,-2,-48],[1578,1302]),
  (scl [-50,231,-2,-81,232],[1578,1313]),
  (scl [33,42,231,229,43,-2,27,36,26,45,230],[1578,1319]),
  (scl [-51,-20,230,231],[1578,1321]),
  (scl [-57,65,67,69,66,235],[1581,1580,1334]),
  (scl [78,-81,-45,76,236],[1578,1404]),
  (scl [-42,233],[1578,1407]),
  (scl [229,22,31,25,26,24,27,30],[1578,1408]),
  (scl [-50,45,231,41,44],[1579,1413]),
  (scl [29,-37,27,26,-2,229],[1578,1426]),
  (scl [-62,72,66,67,68,-49,69,235,65],[1581,1444]),
  (scl [-60,67,68,72,69,66,-49,235,65],[1581,1446]),
  (scl [-223,229,233,-21],[1578,1461]),
  (scl [237,-51,-21],[1578,1462]),
  (scl [-21,42,44,47,232,231],[1578,1463]),
  (scl [234,-81,33,-21,231,232,230],[1578,1465]),
  (scl [56,-47,60,-38,-41,66,55,76,236,235,234,-21],[1578,1467]),
  (scl [-33,22,229,26,27],[244,245,391,395,1745]),
  (scl [-31,33,-48,230],[1675,759,1088,256,257,363,1598]),
  (scl [-39,57,59,53,58,56,63,62,234,237,79],[357,358,1600,1668,359,15]),
  (scl [-30,33,-2,235,234,237,-48,230],[1675,1054,1076,1664,744,1736,1692,1687,1101,297,1667,759,1088,255,636,743,1738,1757,1598,1018,349,524,1160,1294,1601,1600,1708]),
  (scl [-25,33,-2,235,-48,230],[1675,1664,744,1692,297,759,1088,253,368,485,668,1598,996,1058,1737,1601]),
  (scl [-228,-48,-227,-233,230],[1664,635,297,759,1088,1378,1649,1629,1606,1647,1648,1595,399,1707,1692,744,1755,1675,1756,1758,1759,1745,1683,593,781,1143,1735,1598,1018,524,1601]),
  (scl [-48,-227,-233,230],[1664,1667,297,1760,6,1006,706,707,738,1148,1665,1704,15,1621,1657,1595,1692,744,1711,1601]),
  (scl [-66,237,79,-45],[1670,284,15]),
  (scl [-34,48,-227,-233,27,232],[253,257,1018,348,349,1678,524,670,1148,1160,792,1294,10,1429,1691,283,6,1076,1649,1629,1606,1647,1648,1595,399,1101,1687,1692,1733,915,1762,1742,1601,1734,1683,1745,743,1708,1600]),
  (scl [-47,-2,231,229,45,230],[399,1378,250,418,916,1733,975,1755,1740]),
  (scl [-43,48,232],[694,1440])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC28 : List Step := [
  (scl [42,26,-2,231,229,43,45,230],[1378,399,1755,1675,1702,1740,1599,989]),
  (scl [26,-228,-233,230,232],[1594,1596,1606,1595,399,1641,1629,1761,1765,1378,1763,1002,1755,1675,1766,415,416,1571,649,1267,1699,1598,255,593,1745]),
  (scl [-228,-233,230,232],[1378,1594,1596,1761,1763,1002,1629,1606,1641,1595,1764,1767,1690,1731,10]),
  (scl [-2,44,-233,230,232],[1378,1594,1596,1761,1763,1768,6,1006,1474,701,1002,1291,484,15,1656,1752,1764]),
  (scl [-233,230,51],[1378,1589,1594,1596,1761,1763,1002,1765,1768,6,701,723,1006,1660,1675,1702,1769,1595,1621,1620,1618,1619,1617,1536,1753,1752,1599,15,420,424,916,419,428,429,1677,1668,1670,1598,1149,653,1293,1754,1009,378,14,374,703,1601]),
  (scl [66,72,59,69,53,68,67,-49,55,56,63,65,58,57,235,234],[1695,1749,1748,1600]),
  (scl [-66,54,-38,55,56,63,-41,58,57,234,-50],[741,632,802,1713,1600]),
  (scl [37,-81,231,235,234,45,48,-50,36,230,232],[527,1076,1685,1148,951,271,1680,1702,1746,365,500,665,1038,1682,1014,470,1598,10,322,920,632,653,741,1695,1772,1771,652,1697,1545]),
  (scl [-41,-22,-37,-81,239,48,-50,232],[1675,1660,271,500,1696,1682,1681,10,1276,1277,834,830,831,569,17]),
  (scl [-62,102,-22,-33,240,242,-50],[1210,1732,1660,1211,1212,829,846,20,18,1100]),
  (scl [-54,110,111,115,114,-22,-33,241,-50],[1660,1216,1217,1218,1219,1220,1224,19]),
  (scl [-60,75,73,-33,76,236,-50],[1660,1027,454,1037,14]),
  (scl [-223,45,48,-50,36,80,79,230,232],[262,1596,260,6,271,1378,1602,1610,1614,1607,1608,1611,1613,1604,1609,1612,1536,15,1685,527,1076,1773,389,401,1675,1673,1661,1660,395,849,1679,1745,1669,1686,495,1774,1712,10,462,1221,461,1225,1222,1223,1775,1776,1777,1600,1024,1684,1034,14]),
  (scl [-33,-2,-50,80,79,27],[399,262,1596,260,6,1660,849,1312,1755,15,1632]),
  (scl [-26,47,48,232],[1690,1731,10]),
  (scl [-49,-81,-2,-50],[1712,976,1682]),
  (scl [229,45,-50,42,36,80,79,230,232],[1378,1664,1778,1595,1779,1675,399,1148,271,1780,262,1596,260,6,951,692,1766,1644,15,1781,10,1693,1701,921,1598,255,593,1745]),
  (scl [45,-50,42,36,80,79,230,232],[262,1596,260,6,1664,1778,1595,1782,1628,1632,1739,15]),
  (scl [230,51],[1589,1770,1307,1308,1542,1744,11,1664,271,1783,409,501,10]),
  (scl [-50,51],[1784,1589,260,262,1041,338,6,1596,1633,1639,1603,15,1595,1739]),
  (scl [-81,-2,51],[1054,1785,11,1784,1589,484,6,1635,1596,441,533,1591,658,10]),
  (scl [-237,-230,-233],[1655,1659,1596,6,238]),
  (scl [-223,-230,-233],[1624,1616,6,1596,238]),
  (scl [-80,51],[1785,11,1784,1788,1595,399,1589,1668,1291,6,1635,1658,1596,441,533,1591,584,1780,10,1694,1689,1267,1699,1688,1597]),
  (scl [51],[1784,1785,11,1787,1788,1595,1786,1789,15,531,701,1596,6,1635]),
  (scl [-48],[1790,270]),
  (scl [-79],[1790,300]),
  (scl [-80],[1790,308])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC29 : List Step := [
  (scl [-43],[1790,502]),
  (scl [-26],[1790,1163]),
  (scl [-27],[1790,1263]),
  (scl [-36],[1790,943]),
  (scl [-42],[1790,1662]),
  (scl [-29,68,65,-41,-2,235],[1790,747,1723,1149,1692,1707,1253,1143,1601]),
  (scl [-49,-2,-81,235,234,229],[1790,1795,1796,1054,1076,1723,1687,1707,1101,399,1685,1267,1699,1712,1674,1695,1213,1682,1014,920,1799,1683,1745,636,743,1600]),
  (scl [-45,236,-81,76],[1790,1743,914]),
  (scl [-228,-227,-230],[1791,1794,1798,1790,1793,1792,1634,1639,1603,1638,1627,1636,1637,1633,1536,1751,15,1595,794,1660,1675,1702,1800,1801,1599,500,1682,10,697]),
  (scl [-75,49,234,57,-2,232,-33,58,53],[1790,1791,1723,1687,1101,1679,1660,378,697,1035,1600,10,851]),
  (scl [-46,235,67,-159,68,72,-21],[1790,1159,1675,1660,1672,1676,1700,1709,1710,1601]),
  (scl [49,46,234,-2,76,236,232,-21],[1791,1790,1706,1723,1687,1101,1159,1675,1679,708,1076,1703,1666,1803,1186,10,424,428,429,1733,1558,1600]),
  (scl [-2,76,236,232,-21,-227],[1790,1795,1796,1159,1675,1679,1660,708,1076,1751,1703,1144,1101,1707,1687,1692,1723,1711,1706,1747,494,1149,1651,1652,1804,1805,1695,1213,1442,1600]),
  (scl [-223,233,-21,-227],[1790,1751,1615,1750]),
  (scl [-227,-230],[1796,1795,1790,1802,6,1144,1159,1751,1654,1787,1807,1595,783,1747,1806,1653]),
  (scl [-230],[1793,1790,1791,1795,1796,1808,1596,238,441,533,6,1359,1595,1344,1623,1625,1622,1341,10,1267,1699,1133,1688,1745,1683]),
  (scl [-20],[1809,1791,1790,238,441,533,1741,1592,6,10,1359,1626,1595]),
  (scl [227],[1810,1596]),
  (scl [-62,100,97,-22,-66,-38,-41,239],[1790,1730,1696,1227,1727,1728,1729,17]),
  (scl [-22,-66,-49,-38,-41,239,234,-81],[1790,1730,1695,741,1705,632,1682,1036,470,1014,1696,1685,1681,569,1812,1600,1724,1226,1725,1726,17]),
  (scl [-60,98,-24,95,-38,101,239],[1790,1683,686,1720,1250,1721,1722,17]),
  (scl [-223,237],[1793,1792,1811,1798,1794,1809,1797,1791,1795,1796,1790,1751,794,1660,1675,1702,15,1685,6,1536,1605,1602,1607,1608,1611,1604,1609,1801,1148,1599,365,414,499,500,665,687,1696,1682,1014,470,1598,322,920,1036,1671,255,632,653,1705,741,1244,10,1695,1771,1730,1813,1745,1683,1248,1814,1600,1715,1716,1717,1718,1719,17]),
  (scl [-39,-47,24,25,229,-2],[1790,1795,1796,399,256,923,1745]),
  (scl [-38,24,25,229,22],[1795,1796,255,363,1745]),
  (scl [34,24,25,229,237],[1793,1792,1790,1796,1794,1798,1795,1811,1809,1797,1791,1815,1595,399,1817,1751,794,1660,1675,6,15,1002,1740,1640,1642,1643,1800,1569,1598,921,1816,10]),
  (scl [24,25,229,237],[1793,1792,1795,1796,1790,1811,1791,1815,1595,399,1751,6,15,1536,1818,257,1678,1148,792,1745,1801,1259,1645,10]),
  (scl [-34,-29,237],[1793,1792,1790,1791,1811,1815,1595,1751,6,15,1536,1678,1148,792,1714,1801,10,1645]),
  (scl [-24,229,237],[1790,1796,1794,1798,1797,1795,1809,1791,1811,1815,1595,1751,794,1660,1675,6,1683,593,781,1820,1002,1598,1740,1663,1569,1640])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC30 : List Step := [
  (scl [229,237],[1796,1794,1798,1795,1811,1791,1809,1797,1790,1815,1595,1751,794,1660,1675,6,1821,1819,253,1693,1698,485,1002,1740,1640,1569,10,1598,900]),
  (scl [237],[1792,1793,1790,1811,1798,1794,1809,1797,1536,1751,15,6,794,1685,1660,1675,1702,1815,1595,1054,1101,1687,1723,1076,1822,1628,1630,1631,1801,1148,1599,365,687,1014,696,747,1598,1214,1067,632,741,1600]),
  (scl [-228,45,-2],[1823,1811,1796,1794,1798,1797,1795,1809,399,1632,1644,1755,1740]),
  (scl [-21,29,-2],[1790,1795,1796,1823,1811,1159,783,1747,1653,1650,1806]),
  (scl [24,-2],[1823,1811,1795,1796,1791,1790,399,1694,1825,6,1646,1632,1824,1002,409,487,501,253,1745,10,1259]),
  (scl [-2],[1811,1823,1790,1791,1826,1661,1683,1159,6,1646,1824,1002,409,501,1714,10]),
  (scl [223],[1827,1595]),
  (scl [-228],[1828,1823,1811,1610]),
  (scl [-233],[1828,1811,1823,1621]),
  (scl [21],[1829,6]),
  ([],[1830,1831,1828,1811,1807])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24,traceTableC25,traceTableC26,traceTableC27,traceTableC28,traceTableC29,traceTableC30].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL00100
namespace FLTrial.K9RefinedL00100
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,4,5,6,8,9,10,11] [⟨127,-2⟩,⟨160,-1⟩,⟨159,-2⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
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
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,3,4,5],
  .capacity [0,1,3,4,6],
  .capacity [0,1,3,4,8],
  .capacity [0,1,3,4,9],
  .capacity [0,1,3,4,10],
  .capacity [0,1,3,4,14],
  .capacity [0,1,3,4,17],
  .capacity [0,1,3,5,6],
  .capacity [0,1,3,5,7],
  .capacity [0,1,3,5,8],
  .capacity [0,1,3,5,9]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,3,5,10],
  .capacity [0,1,3,5,14],
  .capacity [0,1,3,5,17],
  .capacity [0,1,3,6,20],
  .capacity [0,1,3,10,20],
  .capacity [0,1,3,17,20],
  .capacity [0,1,4,5,6],
  .capacity [0,1,4,5,7],
  .capacity [0,1,4,5,8],
  .capacity [0,1,4,5,9],
  .capacity [0,1,4,5,10],
  .capacity [0,1,4,5,11],
  .capacity [0,1,4,5,12],
  .capacity [0,1,4,5,13],
  .capacity [0,1,4,5,14],
  .capacity [0,1,4,5,15]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,1,4,5,16],
  .capacity [0,1,4,5,17],
  .capacity [0,1,4,5,18],
  .capacity [0,1,4,5,19],
  .capacity [0,1,4,5,20],
  .capacity [0,1,4,6,10],
  .capacity [0,1,4,6,14],
  .capacity [0,1,4,7,10],
  .capacity [0,1,4,8,10],
  .capacity [0,1,4,9,10],
  .capacity [0,1,4,9,12],
  .capacity [0,1,4,9,13],
  .capacity [0,1,4,9,14],
  .capacity [0,1,4,10,11],
  .capacity [0,1,4,10,12],
  .capacity [0,1,4,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,1,4,10,14],
  .capacity [0,1,4,10,15],
  .capacity [0,1,4,10,17],
  .capacity [0,1,4,14,17],
  .capacity [0,1,4,19,20],
  .capacity [0,1,5,6,7],
  .capacity [0,1,5,6,9],
  .capacity [0,1,5,6,10],
  .capacity [0,1,5,6,14],
  .capacity [0,1,5,6,19],
  .capacity [0,1,5,7,9],
  .capacity [0,1,5,7,10],
  .capacity [0,1,5,7,14],
  .capacity [0,1,5,7,17],
  .capacity [0,1,5,7,19],
  .capacity [0,1,5,8,9]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,1,5,8,10],
  .capacity [0,1,5,8,14],
  .capacity [0,1,5,9,10],
  .capacity [0,1,5,9,11],
  .capacity [0,1,5,9,13],
  .capacity [0,1,5,9,14],
  .capacity [0,1,5,9,17],
  .capacity [0,1,5,9,19],
  .capacity [0,1,5,10,11],
  .capacity [0,1,5,10,13],
  .capacity [0,1,5,10,14],
  .capacity [0,1,5,10,15],
  .capacity [0,1,5,10,16],
  .capacity [0,1,5,10,17],
  .capacity [0,1,5,10,19],
  .capacity [0,1,5,10,20]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,1,5,11,14],
  .capacity [0,1,5,12,14],
  .capacity [0,1,5,13,14],
  .capacity [0,1,5,14,17],
  .capacity [0,1,5,14,19],
  .capacity [0,1,5,17,19],
  .capacity [0,1,14,19,20],
  .capacity [0,3,5,6,20],
  .capacity [0,3,5,9,20],
  .capacity [1,3,4,5,6],
  .capacity [1,3,4,5,7],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,10],
  .capacity [1,3,4,5,11],
  .capacity [1,3,4,5,12]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,3,4,5,13],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,20],
  .capacity [1,3,4,6,10],
  .capacity [1,3,4,6,14],
  .capacity [1,3,4,8,14],
  .capacity [1,3,4,9,14],
  .capacity [1,3,4,9,20],
  .capacity [1,3,4,10,14],
  .capacity [1,3,4,10,20],
  .capacity [1,3,5,6,10],
  .capacity [1,3,5,7,10],
  .capacity [1,3,5,8,10],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,9,17],
  .capacity [1,3,5,9,20]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,3,5,10,14],
  .capacity [1,3,5,10,17],
  .capacity [1,3,5,10,19],
  .capacity [1,3,5,14,17],
  .capacity [1,3,5,14,20],
  .capacity [1,3,5,19,20],
  .capacity [1,3,10,17,20],
  .capacity [1,4,5,6,7],
  .capacity [1,4,5,6,8],
  .capacity [1,4,5,6,9],
  .capacity [1,4,5,6,10],
  .capacity [1,4,5,6,11],
  .capacity [1,4,5,6,12],
  .capacity [1,4,5,6,13],
  .capacity [1,4,5,6,14],
  .capacity [1,4,5,6,17]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,4,5,6,20],
  .capacity [1,4,5,7,8],
  .capacity [1,4,5,7,9],
  .capacity [1,4,5,7,10],
  .capacity [1,4,5,7,11],
  .capacity [1,4,5,7,12],
  .capacity [1,4,5,7,13],
  .capacity [1,4,5,7,14],
  .capacity [1,4,5,7,20],
  .capacity [1,4,5,8,9],
  .capacity [1,4,5,8,10],
  .capacity [1,4,5,8,11],
  .capacity [1,4,5,8,12],
  .capacity [1,4,5,8,14],
  .capacity [1,4,5,8,20],
  .capacity [1,4,5,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [1,4,5,9,11],
  .capacity [1,4,5,9,12],
  .capacity [1,4,5,9,13],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,10,11],
  .capacity [1,4,5,10,12],
  .capacity [1,4,5,10,13],
  .capacity [1,4,5,10,14],
  .capacity [1,4,5,10,17],
  .capacity [1,4,5,10,19],
  .capacity [1,4,5,10,20],
  .capacity [1,4,5,11,20],
  .capacity [1,4,5,13,20],
  .capacity [1,4,5,14,20],
  .capacity [1,4,6,9,13],
  .capacity [1,4,6,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [1,4,6,10,14],
  .capacity [1,4,6,10,20],
  .capacity [1,4,6,11,14],
  .capacity [1,4,6,12,14],
  .capacity [1,4,6,13,14],
  .capacity [1,4,7,9,10],
  .capacity [1,4,7,9,14],
  .capacity [1,4,7,10,14],
  .capacity [1,4,7,10,20],
  .capacity [1,4,8,9,14],
  .capacity [1,4,8,10,14],
  .capacity [1,4,9,10,14],
  .capacity [1,4,9,10,20],
  .capacity [1,4,9,11,14],
  .capacity [1,4,9,13,14],
  .capacity [1,4,9,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [1,4,9,19,20],
  .capacity [1,4,10,12,14],
  .capacity [1,4,10,14,20],
  .capacity [1,4,10,19,20],
  .capacity [1,4,14,19,20],
  .capacity [1,5,6,7,10],
  .capacity [1,5,6,8,10],
  .capacity [1,5,6,9,10],
  .capacity [1,5,6,9,17],
  .capacity [1,5,6,10,14],
  .capacity [1,5,6,10,17],
  .capacity [1,5,6,10,19],
  .capacity [1,5,6,10,20],
  .capacity [1,5,6,14,17],
  .capacity [1,5,7,8,10],
  .capacity [1,5,7,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [1,5,7,9,17],
  .capacity [1,5,7,10,14],
  .capacity [1,5,7,10,17],
  .capacity [1,5,7,10,19],
  .capacity [1,5,7,14,17],
  .capacity [1,5,7,19,20],
  .capacity [1,5,8,9,10],
  .capacity [1,5,8,9,17],
  .capacity [1,5,8,10,17],
  .capacity [1,5,8,14,17],
  .capacity [1,5,8,19,20],
  .capacity [1,5,9,10,12],
  .capacity [1,5,9,10,13],
  .capacity [1,5,9,10,14],
  .capacity [1,5,9,10,17],
  .capacity [1,5,9,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [1,5,10,13,17],
  .capacity [1,5,10,14,17],
  .capacity [1,5,10,14,19],
  .capacity [1,5,10,14,20],
  .capacity [1,6,17,19,20],
  .capacity [3,5,8,10,20],
  .capacity [5,10,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [-1,-7,12,-19,-28]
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

end FLTrial.K9RefinedL00100

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL00100_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00100_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00100_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00100_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00100_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL00100 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 4 = a 2 + a 3))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hb
  apply FLTrial.K9RefinedL00100.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,true), (19,false), (28,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL00100_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL00100_7 a h0).1 h))
  · exact (br_K9RefinedL00100_12 a h0).2 c2
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL00100_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL00100_28 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1_H3_R1.H4 := FLTrial.Step.S9_K9RefinedL00100
