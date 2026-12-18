import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H3_R1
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
namespace FLTrial.K8L100
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0],
  [1,0,-1,-1,0,0,0],
  [1,0,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0],
  [1,0,0,-1,-1,0,0],
  [1,0,0,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0],
  [1,0,0,0,-1,-1,0],
  [1,0,0,0,-1,-1,-1],
  [1,0,0,0,0,-1,0],
  [1,0,0,0,0,-1,-1],
  [1,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0],
  [1,1,0,-1,-1,0,0],
  [1,1,0,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [0,-1,0,1,0,0,0],
  [0,-1,0,1,1,0,0],
  [0,-1,0,1,1,1,0],
  [1,1,0,0,-1,0,0],
  [1,1,0,0,-1,-1,0],
  [1,1,0,0,-1,-1,-1],
  [0,-1,0,0,1,1,1],
  [0,-1,0,0,1,0,0],
  [0,-1,0,0,1,1,0],
  [1,1,0,0,0,-1,0],
  [1,1,0,0,0,-1,-1],
  [0,-1,0,0,0,1,1],
  [0,-1,0,0,0,1,0],
  [1,1,0,0,0,0,-1],
  [0,-1,0,0,0,0,1],
  [1,1,1,0,-1,0,0],
  [1,1,1,0,-1,-1,0],
  [1,1,1,0,-1,-1,-1],
  [0,-1,-1,0,1,1,1],
  [0,0,-1,0,1,1,1]
]
noncomputable def rowTableC2 : List (List Int) := [
  [0,-1,-1,0,1,0,0],
  [0,-1,-1,0,1,1,0],
  [0,0,-1,0,1,0,0],
  [0,0,-1,0,1,1,0],
  [1,1,1,0,0,-1,0],
  [1,1,1,0,0,-1,-1],
  [0,-1,-1,0,0,1,1],
  [0,0,-1,0,0,1,1],
  [0,-1,-1,0,0,1,0],
  [0,0,-1,0,0,1,0],
  [1,1,1,0,0,0,-1],
  [0,-1,-1,0,0,0,1],
  [0,0,-1,0,0,0,1],
  [1,1,1,1,0,-1,0],
  [1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,0,1,1],
  [0,0,-1,-1,0,1,1],
  [0,0,0,-1,0,1,1],
  [0,-1,-1,-1,0,1,0],
  [0,0,-1,-1,0,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,0,-1,0,1,0],
  [1,1,1,1,0,0,-1],
  [0,-1,-1,-1,0,0,1],
  [0,0,-1,-1,0,0,1],
  [0,0,0,-1,0,0,1],
  [1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,0,1],
  [0,0,0,-1,-1,0,1],
  [0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0],
  [2,-1,-1,0,0,0,0],
  [3,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1],
  [6,-1,-1,-1,-1,-1,0],
  [5,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,0,0,0]
]
noncomputable def rowTableC4 : List (List Int) := [
  [3,-1,-1,0,0,0,0],
  [2,-1,0,0,0,0,0],
  [1,-2,0,0,0,0,0],
  [1,-1,-1,0,0,0,0],
  [3,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,0,0],
  [4,-1,-1,0,0,0,0],
  [5,-1,-1,-1,0,0,0],
  [3,-1,0,0,0,0,0],
  [7,-2,-2,-2,-2,-2,-2],
  [3,-1,-1,-1,-1,-1,0],
  [5,-2,-2,-2,-2,0,0],
  [2,-1,-1,-1,0,0,0],
  [3,-2,-2,0,0,0,0],
  [1,-3,0,0,0,0,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [2,-3,-3,0,0,0,0],
  [1,-1,-1,-1,0,0,0],
  [4,-3,-3,-3,-3,0,0],
  [5,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,0],
  [4,-1,0,0,0,0,0],
  [5,-1,-1,0,0,0,0],
  [6,-1,-1,-1,0,0,0],
  [7,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,0],
  [5,-2,-2,-2,0,0,0],
  [3,-1,-1,-1,-1,0,0],
  [3,-2,0,0,0,0,0],
  [7,-3,-3,-3,-3,-3,-3],
  [2,-1,-1,-1,-1,-1,0],
  [4,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,0,0]
]
noncomputable def rowTableC6 : List (List Int) := [
  [2,-3,0,0,0,0,0],
  [1,-4,0,0,0,0,0],
  [1,-2,-2,0,0,0,0],
  [3,-4,-4,-4,0,0,0],
  [1,-1,-1,-1,-1,0,0],
  [5,-4,-4,-4,-4,-4,0],
  [3,-2,-2,-2,-2,-2,-2]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6].flatten
noncomputable def rows (i : ℕ) : Row 7 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [-71,-72,-73,-74,-75,-76],
  scl [-71,-72,-73,-74,-75,-77],
  scl [-71,-72,-73,-74,-78,-77],
  scl [-71,-72,-73,-79,-78,-77],
  scl [-71,-72,-80,-79,-78,-77],
  scl [-82,-81,-80,-79,-78,-77],
  scl [-71,-72,-73,-74,-75,-89],
  scl [-71,-72,-73,-74,-78,-89],
  scl [-71,-72,-73,-74,-90,-89],
  scl [-71,-72,-73,-79,-78,-89],
  scl [-71,-72,-73,-79,-90,-89],
  scl [-71,-72,-73,-91,-90,-89],
  scl [-71,-72,-80,-79,-78,-89],
  scl [-71,-72,-80,-79,-90,-89],
  scl [-82,-81,-80,-79,-78,-89],
  scl [-82,-81,-80,-79,-90,-89],
  scl [-82,-81,-80,-91,-90,-89],
  scl [-82,-81,-93,-91,-90,-89],
  scl [-94,-92,-93,-91,-90,-89],
  scl [-71,-72,-73,-74,-75,-106]
]
noncomputable def baseTableC1 : List Clause := [
  scl [-71,-72,-73,-74,-78,-106],
  scl [-71,-72,-73,-74,-90,-106],
  scl [-71,-72,-73,-74,-107,-106],
  scl [-71,-72,-73,-79,-78,-106],
  scl [-71,-72,-73,-79,-90,-106],
  scl [-71,-72,-80,-79,-78,-106],
  scl [-71,-72,-80,-91,-90,-106],
  scl [-82,-81,-80,-79,-78,-106],
  scl [-82,-81,-80,-79,-90,-106],
  scl [-82,-81,-80,-79,-107,-106],
  scl [-82,-81,-80,-91,-90,-106],
  scl [-94,-92,-93,-91,-90,-106],
  scl [-94,-92,-93,-91,-107,-106],
  scl [-108,-109,-110,-111,-107,-106],
  scl [-83,-99,-114,-115,-113,-112],
  scl [129,6,7,8,9],
  scl [130,10,11,12],
  scl [131,13,14],
  scl [132,15],
  scl [133,16,17,18,19,20,21,22,23]
]
noncomputable def baseTableC2 : List Clause := [
  scl [134,24,25,26,27,28,29],
  scl [135,30,31,32,33],
  scl [136,34,35],
  scl [137,36,37,38,39,40,41,42,43,44],
  scl [138,45,46,47,48,49,50],
  scl [139,51,52,53],
  scl [140,54,55,56,57,58,59,60,61],
  scl [141,62,63,64,65],
  scl [142,66,67,68,69,70],
  scl [-129,-130,-131,-132],
  scl [-129,-130,-131,-136],
  scl [-129,-130,-131,-141],
  scl [-129,-130,-132,-133],
  scl [-129,-130,-132,-134],
  scl [-129,-130,-132,-135],
  scl [-129,-130,-132,-136],
  scl [-129,-130,-132,-139],
  scl [-129,-130,-132,-142],
  scl [-129,-130,-133,-141],
  scl [-129,-130,-134,-141]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-129,-130,-135,-136],
  scl [-129,-130,-136,-141],
  scl [-129,-130,-136,-142],
  scl [-129,-130,-141,-142],
  scl [-129,-131,-132,-133],
  scl [-129,-131,-132,-134],
  scl [-129,-131,-132,-135],
  scl [-129,-131,-132,-136],
  scl [-129,-131,-132,-138],
  scl [-129,-131,-132,-139],
  scl [-129,-131,-132,-142],
  scl [-129,-131,-133,-136],
  scl [-129,-131,-133,-141],
  scl [-129,-131,-134,-136],
  scl [-129,-131,-135,-136],
  scl [-129,-131,-135,-141],
  scl [-129,-131,-136,-138],
  scl [-129,-131,-136,-139],
  scl [-129,-131,-136,-140],
  scl [-129,-131,-136,-141]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-129,-131,-136,-142],
  scl [-129,-131,-141,-142],
  scl [-129,-132,-133,-135],
  scl [-129,-132,-133,-136],
  scl [-129,-132,-133,-139],
  scl [-129,-132,-133,-142],
  scl [-129,-132,-134,-135],
  scl [-129,-132,-134,-136],
  scl [-129,-132,-134,-139],
  scl [-129,-132,-135,-136],
  scl [-129,-132,-135,-139],
  scl [-129,-132,-135,-140],
  scl [-129,-132,-135,-142],
  scl [-129,-132,-136,-139],
  scl [-129,-132,-136,-140],
  scl [-129,-132,-136,-141],
  scl [-129,-132,-136,-142],
  scl [-129,-132,-139,-140],
  scl [-129,-132,-139,-141],
  scl [-129,-132,-139,-142]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-129,-132,-141,-142],
  scl [-129,-133,-135,-136],
  scl [-129,-133,-136,-141],
  scl [-129,-133,-140,-141],
  scl [-129,-133,-141,-142],
  scl [-129,-134,-135,-136],
  scl [-129,-135,-136,-141],
  scl [-129,-135,-136,-142],
  scl [-129,-136,-140,-141],
  scl [-129,-136,-141,-142],
  scl [-129,-139,-141,-142],
  scl [-130,-131,-132,-133],
  scl [-130,-131,-132,-134],
  scl [-130,-131,-132,-135],
  scl [-130,-131,-132,-136],
  scl [-130,-131,-132,-137],
  scl [-130,-131,-132,-138],
  scl [-130,-131,-132,-139],
  scl [-130,-131,-132,-141],
  scl [-130,-131,-132,-142]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-130,-131,-133,-136],
  scl [-130,-131,-134,-136],
  scl [-130,-131,-134,-142],
  scl [-130,-131,-135,-136],
  scl [-130,-131,-135,-141],
  scl [-130,-131,-135,-142],
  scl [-130,-131,-136,-137],
  scl [-130,-131,-136,-138],
  scl [-130,-131,-136,-139],
  scl [-130,-131,-136,-140],
  scl [-130,-131,-136,-141],
  scl [-130,-131,-136,-142],
  scl [-130,-131,-141,-142],
  scl [-130,-132,-133,-139],
  scl [-130,-132,-134,-135],
  scl [-130,-132,-134,-136],
  scl [-130,-132,-134,-137],
  scl [-130,-132,-134,-139],
  scl [-130,-132,-134,-142],
  scl [-130,-132,-135,-136]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-130,-132,-135,-139],
  scl [-130,-132,-135,-141],
  scl [-130,-132,-135,-142],
  scl [-130,-132,-136,-139],
  scl [-130,-132,-136,-141],
  scl [-130,-132,-136,-142],
  scl [-130,-132,-139,-141],
  scl [-130,-132,-139,-142],
  scl [-130,-132,-141,-142],
  scl [-130,-133,-134,-136],
  scl [-130,-133,-135,-136],
  scl [-130,-133,-136,-142],
  scl [-130,-134,-135,-136],
  scl [-130,-134,-136,-142],
  scl [-130,-134,-137,-142],
  scl [-130,-134,-141,-142],
  scl [-130,-135,-136,-137],
  scl [-130,-135,-136,-142],
  scl [-130,-136,-139,-142],
  scl [-130,-136,-141,-142]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-130,-139,-141,-142],
  scl [-131,-132,-133,-136],
  scl [-131,-132,-133,-139],
  scl [-131,-132,-134,-136],
  scl [-131,-132,-134,-139],
  scl [-131,-132,-134,-141],
  scl [-131,-132,-134,-142],
  scl [-131,-132,-135,-136],
  scl [-131,-132,-135,-138],
  scl [-131,-132,-135,-139],
  scl [-131,-132,-135,-141],
  scl [-131,-132,-135,-142],
  scl [-131,-132,-136,-138],
  scl [-131,-132,-136,-139],
  scl [-131,-132,-136,-140],
  scl [-131,-132,-136,-141],
  scl [-131,-132,-136,-142],
  scl [-131,-132,-138,-139],
  scl [-131,-132,-138,-141],
  scl [-131,-132,-139,-141]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-131,-132,-139,-142],
  scl [-131,-132,-141,-142],
  scl [-131,-133,-134,-136],
  scl [-131,-133,-135,-136],
  scl [-131,-133,-136,-138],
  scl [-131,-133,-136,-140],
  scl [-131,-133,-136,-141],
  scl [-131,-134,-135,-136],
  scl [-131,-134,-136,-138],
  scl [-131,-134,-136,-142],
  scl [-131,-135,-136,-138],
  scl [-131,-135,-136,-142],
  scl [-131,-135,-138,-140],
  scl [-131,-135,-138,-142],
  scl [-131,-135,-141,-142],
  scl [-131,-136,-138,-140],
  scl [-131,-136,-138,-142],
  scl [-131,-136,-139,-142],
  scl [-131,-136,-140,-141],
  scl [-131,-136,-140,-142]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-131,-136,-141,-142],
  scl [-131,-139,-141,-142],
  scl [-132,-133,-134,-136],
  scl [-132,-133,-135,-136],
  scl [-132,-133,-135,-139],
  scl [-132,-133,-136,-139],
  scl [-132,-133,-139,-141],
  scl [-132,-134,-135,-136],
  scl [-132,-134,-135,-139],
  scl [-132,-134,-135,-141],
  scl [-132,-134,-136,-139],
  scl [-132,-134,-136,-141],
  scl [-132,-134,-139,-141],
  scl [-132,-135,-136,-138],
  scl [-132,-135,-136,-139],
  scl [-132,-135,-136,-141],
  scl [-132,-135,-136,-142],
  scl [-132,-135,-139,-141],
  scl [-132,-135,-139,-142],
  scl [-132,-135,-141,-142]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-132,-136,-139,-141],
  scl [-132,-136,-139,-142],
  scl [-132,-136,-141,-142],
  scl [-132,-139,-141,-142],
  scl [-133,-134,-135,-136],
  scl [-134,-135,-136,-142],
  scl [-135,-136,-141,-142],
  scl [1],
  scl [-7],
  scl [-12]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [32,31], ⟨0, 0, [(31,1),(32,1)]⟩),
  (scl [15,9], ⟨0, 0, [(9,-1),(15,1)]⟩),
  (scl [15,14], ⟨0, 0, [(14,-1),(15,1)]⟩),
  (scl [13,11], ⟨0, 0, [(11,-1),(13,1)]⟩),
  (scl [16,6], ⟨0, 0, [(6,-1),(16,1)]⟩),
  (scl [10,19,6,31], ⟨0, 0, [(19,-1),(31,1)]⟩),
  (scl [13,1,17,10,6,-75], ⟨75, 1, [(1,1),(6,2),(10,2),(13,1),(17,-1)]⟩),
  (scl [17,6,-28], ⟨28, 1, [(6,1),(17,-1)]⟩),
  (scl [13,17,10,6,-33], ⟨33, 1, [(6,1),(10,1),(13,-1),(17,-1)]⟩),
  (scl [17,10,6,-71], ⟨71, 1, [(6,1),(10,1),(17,-1)]⟩),
  (scl [72,1,10,6,-17], ⟨17, 1, [(1,1),(6,1),(10,1),(72,-1)]⟩),
  (scl [13,1,42,6,-17], ⟨17, 1, [(1,1),(6,1),(13,-1),(42,-1)]⟩),
  (scl [1,73,10,6,-17], ⟨17, 1, [(1,1),(6,2),(10,1),(73,-1)]⟩),
  (scl [13,1,15,6,38,-17], ⟨17, 1, [(1,1),(6,1),(13,-1),(15,-1),(38,1)]⟩),
  (scl [13,6,25,-17], ⟨17, 1, [(6,1),(13,-1),(25,1)]⟩),
  (scl [10,15,6,35,-17], ⟨17, 1, [(6,1),(10,1),(15,-1),(35,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [15,34], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [1,10,6,21,-74], ⟨74, 1, [(1,1),(6,2),(10,1),(21,1)]⟩),
  (scl [1,6,21,-72], ⟨72, 1, [(1,1),(6,1),(21,1)]⟩),
  (scl [43,1,-10], ⟨10, 1, [(1,1),(43,-1)]⟩),
  (scl [13,6,21,29], ⟨0, 0, [(6,-1),(13,1),(21,-1),(29,1)]⟩),
  (scl [1,6,21,-73], ⟨73, 1, [(1,1),(6,2),(21,1)]⟩),
  (scl [1,24,-41], ⟨41, 1, [(1,1),(24,-1)]⟩),
  (scl [13,1,15,6,21,24,-77], ⟨77, 1, [(1,1),(6,3),(13,1),(15,1),(21,2),(24,1)]⟩),
  (scl [13,1,6,21,24,-78], ⟨78, 1, [(1,1),(6,3),(13,1),(21,2),(24,1)]⟩),
  (scl [1,6,21,24,-79], ⟨79, 1, [(1,1),(6,3),(21,2),(24,1)]⟩),
  (scl [6,21,-71], ⟨71, 1, [(6,1),(21,1)]⟩),
  (scl [1,6,21,28,-43], ⟨43, 1, [(1,1),(6,-1),(21,-1),(28,1)]⟩),
  (scl [72,1,6,-21], ⟨21, 1, [(1,-1),(6,-1),(72,1)]⟩),
  (scl [1,73,6,-21], ⟨21, 1, [(1,-1),(6,-2),(73,1)]⟩),
  (scl [71,6,-21], ⟨21, 1, [(6,-1),(71,1)]⟩),
  (scl [13,6,33,-21], ⟨21, 1, [(6,-1),(13,1),(33,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [13,15,6,31,-21], ⟨21, 1, [(6,-1),(13,1),(15,1),(31,-1)]⟩),
  (scl [13,30], ⟨0, 0, [(13,-1),(30,1)]⟩),
  (scl [1,10,-43], ⟨43, 1, [(1,1),(10,-1)]⟩),
  (scl [13,1,18,10,6,-80], ⟨80, 1, [(1,1),(6,2),(10,1),(13,1),(18,-1)]⟩),
  (scl [13,1,18,10,15,6,-77], ⟨77, 1, [(1,1),(6,2),(10,2),(13,2),(15,1),(18,-1)]⟩),
  (scl [13,1,10,6,-18,80], ⟨18, 1, [(1,1),(6,2),(10,1),(13,1),(80,-1)]⟩),
  (scl [1,15,6,39,-18], ⟨18, 1, [(1,1),(6,1),(15,-1),(39,-1)]⟩),
  (scl [10,15,6,32,-18], ⟨18, 1, [(6,1),(10,1),(15,-1),(32,-1)]⟩),
  (scl [1,18,15,6,-39], ⟨39, 1, [(1,1),(6,1),(15,-1),(18,-1)]⟩),
  (scl [13,1,18,10,6,-78], ⟨78, 1, [(1,1),(6,2),(10,2),(13,2),(18,-1)]⟩),
  (scl [13,1,18,10,6,-79], ⟨79, 1, [(1,1),(6,2),(10,2),(13,1),(18,-1)]⟩),
  (scl [13,18,10,6,-82], ⟨82, 1, [(6,1),(10,1),(13,1),(18,-1)]⟩),
  (scl [11,17,15,6,32], ⟨0, 0, [(6,-1),(11,-1),(15,1),(17,1),(32,1)]⟩),
  (scl [11,35,31], ⟨0, 0, [(11,-1),(31,1),(35,1)]⟩),
  (scl [35,32], ⟨0, 0, [(32,1),(35,-1)]⟩),
  (scl [1,31,-47], ⟨47, 1, [(1,1),(31,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [15,31,-33], ⟨33, 1, [(15,1),(31,-1)]⟩),
  (scl [35,31,-13], ⟨13, 1, [(31,1),(35,1)]⟩),
  (scl [47,1,-31], ⟨31, 1, [(1,1),(47,-1)]⟩),
  (scl [15,35,30,74,-77], ⟨77, 1, [(15,2),(30,1),(35,1),(74,1)]⟩),
  (scl [33,29], ⟨0, 0, [(29,1),(33,-1)]⟩),
  (scl [15,33,26], ⟨0, 0, [(15,1),(26,-1),(33,-1)]⟩),
  (scl [10,15,22,35], ⟨0, 0, [(10,1),(15,-1),(22,1),(35,-1)]⟩),
  (scl [1,16,56,35,33], ⟨0, 0, [(16,1),(33,1),(35,1),(56,-1)]⟩),
  (scl [1,16,55,35,33], ⟨0, 0, [(16,1),(33,1),(35,1),(55,1)]⟩),
  (scl [1,16,10,15,35,-79], ⟨79, 1, [(1,1),(10,1),(15,2),(16,1),(35,2)]⟩),
  (scl [10,19,15,33], ⟨0, 0, [(10,1),(19,-1),(33,-1)]⟩),
  (scl [18,10,33], ⟨0, 0, [(10,1),(18,-1),(33,-1)]⟩),
  (scl [1,15,35,33,-50], ⟨50, 1, [(1,1),(15,-1),(33,1),(35,-1)]⟩),
  (scl [10,15,35,-28], ⟨28, 1, [(10,-1),(15,1),(35,1)]⟩),
  (scl [10,79,-80], ⟨80, 1, [(10,-1),(79,1)]⟩),
  (scl [15,35,-71], ⟨71, 1, [(15,1),(35,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [1,15,35,-72], ⟨72, 1, [(1,1),(15,1),(35,1)]⟩),
  (scl [10,8], ⟨0, 0, [(8,-1),(10,1)]⟩),
  (scl [72,1,35,-15], ⟨15, 1, [(1,-1),(35,-1),(72,1)]⟩),
  (scl [53,72,1,34], ⟨0, 0, [(1,-1),(34,1),(53,1)]⟩),
  (scl [72,1,70,10,34], ⟨0, 0, [(10,-1),(34,1),(70,1)]⟩),
  (scl [10,9], ⟨0, 0, [(9,-1),(10,1)]⟩),
  (scl [6,23,24], ⟨0, 0, [(23,1),(24,1)]⟩),
  (scl [14,6,23,26], ⟨0, 0, [(6,1),(14,-2),(23,1),(26,1)]⟩),
  (scl [10,19,6,30], ⟨0, 0, [(19,-1),(30,1)]⟩),
  (scl [20,6,29], ⟨0, 0, [(20,1),(29,-1)]⟩),
  (scl [14,31], ⟨0, 0, [(14,-1),(31,1)]⟩),
  (scl [10,14,6,22,33], ⟨0, 0, [(6,1),(10,1),(14,-2),(22,1),(33,-1)]⟩),
  (scl [11,6,22,33], ⟨0, 0, [(6,1),(11,-1),(22,1),(33,-1)]⟩),
  (scl [18,6,28], ⟨0, 0, [(6,1),(18,-1),(28,-1)]⟩),
  (scl [14,9], ⟨0, 0, [(9,-1),(14,1)]⟩),
  (scl [11,8], ⟨0, 0, [(8,-1),(11,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [11,24,33], ⟨0, 0, [(11,-1),(24,1)]⟩),
  (scl [51,1,11,26], ⟨0, 0, [(1,1),(11,-1),(26,-1),(51,1)]⟩),
  (scl [20,27], ⟨0, 0, [(20,1),(27,-1)]⟩),
  (scl [52,1,14], ⟨0, 0, [(1,1),(14,-1),(52,-1)]⟩),
  (scl [19,14,28], ⟨0, 0, [(14,1),(19,-1),(28,-1)]⟩),
  (scl [22,28], ⟨0, 0, [(22,1),(28,-1)]⟩),
  (scl [19,6,32], ⟨0, 0, [(6,1),(19,-1),(32,-1)]⟩),
  (scl [22,24], ⟨0, 0, [(22,1),(24,1)]⟩),
  (scl [14,22,26], ⟨0, 0, [(14,-1),(22,1),(26,1)]⟩),
  (scl [19,14,24], ⟨0, 0, [(19,-1),(24,1)]⟩),
  (scl [19,26], ⟨0, 0, [(19,-1),(26,1)]⟩),
  (scl [20,26], ⟨0, 0, [(20,1),(26,1)]⟩),
  (scl [11,25], ⟨0, 0, [(11,-1),(25,1)]⟩),
  (scl [23,29], ⟨0, 0, [(23,1),(29,-1)]⟩),
  (scl [14,34], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [11,30], ⟨0, 0, [(11,-1),(30,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [53,1,14], ⟨0, 0, [(1,1),(14,-1),(53,-1)]⟩),
  (scl [51,1,71,14], ⟨0, 0, [(1,1),(14,-3),(51,1),(71,1)]⟩),
  (scl [14,30], ⟨0, 0, [(14,-1),(30,1)]⟩),
  (scl [10,24], ⟨0, 0, [(10,-1),(24,1)]⟩),
  (scl [54,1,6,33], ⟨0, 0, [(33,1),(54,1)]⟩),
  (scl [64,1,14,6,35,33], ⟨0, 0, [(1,1),(6,1),(14,-2),(64,-1)]⟩),
  (scl [1,62,6,35], ⟨0, 0, [(35,1),(62,1)]⟩),
  (scl [1,63,6,35], ⟨0, 0, [(35,1),(63,-1)]⟩),
  (scl [65,14,6,35,33], ⟨0, 0, [(6,1),(14,-1),(65,-1)]⟩),
  (scl [1,11,-44], ⟨44, 1, [(1,1),(11,-1)]⟩),
  (scl [1,14,35,33,-99], ⟨99, 1, [(1,2),(14,1),(33,1),(35,1)]⟩),
  (scl [11,35,-26], ⟨26, 1, [(11,1),(35,-1)]⟩),
  (scl [14,35,33,-83], ⟨83, 1, [(14,1),(33,1),(35,1)]⟩),
  (scl [51,1,11,14,29], ⟨0, 0, [(1,1),(14,-2),(29,1),(51,1)]⟩),
  (scl [20,6,24], ⟨0, 0, [(20,1),(24,1)]⟩),
  (scl [19,6,31], ⟨0, 0, [(19,-1),(31,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [19,6,33], ⟨0, 0, [(6,1),(19,-1),(33,-1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,-1)]⟩),
  (scl [31,27], ⟨0, 0, [(27,1),(31,1)]⟩),
  (scl [18,6,33], ⟨0, 0, [(6,1),(18,-1),(33,-1)]⟩),
  (scl [1,46,26], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [11,9], ⟨0, 0, [(9,-1),(11,1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,-1),(34,1)]⟩),
  (scl [48,1,11,34,28], ⟨0, 0, [(1,-1),(34,1),(48,1)]⟩),
  (scl [34,32], ⟨0, 0, [(32,1),(34,1)]⟩),
  (scl [1,25,-42], ⟨42, 1, [(1,1),(25,-1)]⟩),
  (scl [1,17,10,6,25,-75], ⟨75, 1, [(1,1),(6,3),(10,2),(17,-2),(25,1)]⟩),
  (scl [1,42,-25], ⟨25, 1, [(1,1),(42,-1)]⟩),
  (scl [19,6,35], ⟨0, 0, [(6,1),(19,-1),(35,-1)]⟩),
  (scl [18,6,30], ⟨0, 0, [(18,-1),(30,1)]⟩),
  (scl [20,35], ⟨0, 0, [(20,1),(35,-1)]⟩),
  (scl [16,8], ⟨0, 0, [(8,-1),(16,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [17,8], ⟨0, 0, [(8,-1),(17,1)]⟩),
  (scl [23,25], ⟨0, 0, [(23,1),(25,1)]⟩),
  (scl [23,28], ⟨0, 0, [(23,1),(28,-1)]⟩),
  (scl [23,30], ⟨0, 0, [(23,1),(30,1)]⟩),
  (scl [30,29], ⟨0, 0, [(29,1),(30,1)]⟩),
  (scl [23,33], ⟨0, 0, [(23,1),(33,-1)]⟩),
  (scl [18,8], ⟨0, 0, [(8,-1),(18,1)]⟩),
  (scl [8,25], ⟨0, 0, [(8,-1),(25,1)]⟩),
  (scl [8,21,24], ⟨0, 0, [(8,-1),(24,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,-1)]⟩),
  (scl [30,25], ⟨0, 0, [(25,-1),(30,1)]⟩),
  (scl [71,30,79,-90], ⟨90, 1, [(30,1),(71,1),(79,1)]⟩),
  (scl [71,35,30,79,-89], ⟨89, 1, [(30,1),(35,-1),(71,2),(79,1)]⟩),
  (scl [71,15,32], ⟨0, 0, [(15,1),(32,1),(71,-1)]⟩),
  (scl [15,6,23,32], ⟨0, 0, [(6,1),(15,-1),(23,1),(32,-1)]⟩),
  (scl [11,18,15,6,32], ⟨0, 0, [(6,-1),(11,-1),(15,1),(18,1),(32,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [1,56,15,6,33], ⟨0, 0, [(1,1),(15,-1),(33,1),(56,-1)]⟩),
  (scl [1,55,15,6,33], ⟨0, 0, [(15,-1),(33,1),(55,1)]⟩),
  (scl [1,59,6,33], ⟨0, 0, [(33,1),(59,-1)]⟩),
  (scl [1,11,60,17,6,33], ⟨0, 0, [(1,1),(6,1),(11,-2),(60,-1)]⟩),
  (scl [45,1,11,71], ⟨0, 0, [(1,1),(11,-3),(45,1),(71,1)]⟩),
  (scl [49,1,11,71], ⟨0, 0, [(1,1),(11,-2),(49,-1),(71,1)]⟩),
  (scl [48,1,15], ⟨0, 0, [(1,-1),(15,1),(48,1)]⟩),
  (scl [45,1,71,15,74,-89], ⟨89, 1, [(1,1),(15,1),(45,1),(71,1),(74,1)]⟩),
  (scl [45,1,71,74,-90], ⟨90, 1, [(1,1),(45,1),(71,1),(74,1)]⟩),
  (scl [49,1,71,74,-78], ⟨78, 1, [(1,1),(49,-1),(71,1),(74,1)]⟩),
  (scl [1,73,71,56,15,-49], ⟨49, 1, [(1,1),(15,1),(56,1),(71,1),(73,-1)]⟩),
  (scl [1,71,46,74,-77], ⟨77, 1, [(1,1),(46,1),(71,1),(74,1)]⟩),
  (scl [1,71,46,15,74,-78], ⟨78, 1, [(1,1),(15,-1),(46,1),(71,1),(74,1)]⟩),
  (scl [13,8], ⟨0, 0, [(8,-1),(13,1)]⟩),
  (scl [13,1,10,38,34], ⟨0, 0, [(1,-1),(13,1),(34,1),(38,-1)]⟩),
  (scl [1,46,10,19,6], ⟨0, 0, [(19,-1),(46,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [13,1,62,10,19,6], ⟨0, 0, [(19,-1),(62,1)]⟩),
  (scl [13,1,63,10,19,6], ⟨0, 0, [(1,1),(19,-1),(63,-1)]⟩),
  (scl [13,1,10,19,15,6,-93], ⟨93, 1, [(1,1),(6,2),(10,1),(13,1),(15,1),(19,-1)]⟩),
  (scl [13,1,10,19,15,6,-91], ⟨91, 1, [(1,1),(6,2),(10,2),(13,1),(15,1),(19,-1)]⟩),
  (scl [13,1,10,19,15,6,-92], ⟨92, 1, [(1,1),(6,1),(10,1),(13,1),(15,1),(19,-1)]⟩),
  (scl [13,1,10,19,15,6,-89], ⟨89, 1, [(1,1),(6,2),(10,2),(13,2),(15,2),(19,-1)]⟩),
  (scl [13,1,10,19,15,6,-90], ⟨90, 1, [(1,1),(6,2),(10,2),(13,2),(15,1),(19,-1)]⟩),
  (scl [13,10,19,15,6,-94], ⟨94, 1, [(6,1),(10,1),(13,1),(15,1),(19,-1)]⟩),
  (scl [13,1,10,15,6,-19,93], ⟨19, 1, [(1,1),(6,2),(10,1),(13,1),(15,1),(93,-1)]⟩),
  (scl [13,6,-61], ⟨61, 1, [(6,1),(13,-1)]⟩),
  (scl [6,27,-19], ⟨19, 1, [(6,1),(27,-1)]⟩),
  (scl [13,1,10,15,6,26,-80], ⟨80, 1, [(1,1),(6,1),(10,1),(13,1),(15,1),(26,-1)]⟩),
  (scl [13,15,6,22,-26], ⟨26, 1, [(6,-1),(13,1),(15,1),(22,-1)]⟩),
  (scl [53,1,34,82], ⟨0, 0, [(1,-1),(34,1),(53,1),(82,1)]⟩),
  (scl [1,62,6,34], ⟨0, 0, [(34,-1),(62,1)]⟩),
  (scl [1,63,6,34], ⟨0, 0, [(1,1),(34,-1),(63,-1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [13,18,24], ⟨0, 0, [(18,-1),(24,1)]⟩),
  (scl [13,1,71,15,39], ⟨0, 0, [(1,-1),(13,1),(15,1),(39,1),(71,-1)]⟩),
  (scl [13,1,15,40], ⟨0, 0, [(1,-1),(13,1),(40,1)]⟩),
  (scl [44,13,1], ⟨0, 0, [(1,-1),(13,1),(44,1)]⟩),
  (scl [72,62,15], ⟨0, 0, [(15,-1),(62,1)]⟩),
  (scl [13,1,71,25,-43], ⟨43, 1, [(1,1),(13,1),(25,-1),(71,-1)]⟩),
  (scl [13,1,71,25,-6,74], ⟨6, 1, [(1,-1),(13,1),(25,-1),(71,-2),(74,1)]⟩),
  (scl [1,61,71,25,-74], ⟨74, 1, [(1,1),(25,1),(61,1),(71,2)]⟩),
  (scl [1,71,21,-73], ⟨73, 1, [(1,1),(21,-1),(71,2)]⟩),
  (scl [64,13,16,10,38], ⟨0, 0, [(16,1),(38,-1),(64,-1)]⟩),
  (scl [54,13,1,16], ⟨0, 0, [(13,-1),(16,1),(54,1)]⟩),
  (scl [15,20,29], ⟨0, 0, [(20,1),(29,-1)]⟩),
  (scl [1,15,29,-39], ⟨39, 1, [(1,1),(15,-1),(29,1)]⟩),
  (scl [13,1,10,22,29,-78], ⟨78, 1, [(1,1),(10,2),(13,3),(22,-1),(29,2)]⟩),
  (scl [13,1,10,29,-81], ⟨81, 1, [(1,1),(10,1),(13,1),(29,1)]⟩),
  (scl [13,10,29,-82], ⟨82, 1, [(10,1),(13,1),(29,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [1,15,39,-29], ⟨29, 1, [(1,-1),(15,1),(39,1)]⟩),
  (scl [1,57,15,22,-29], ⟨29, 1, [(1,-1),(15,1),(22,1),(57,1)]⟩),
  (scl [13,10,-29,82], ⟨29, 1, [(10,-1),(13,-1),(82,1)]⟩),
  (scl [10,15,32,-29], ⟨29, 1, [(10,-1),(15,1),(32,1)]⟩),
  (scl [13,18,28], ⟨0, 0, [(13,1),(18,-1),(28,-1)]⟩),
  (scl [1,-6,80,82], ⟨6, 1, [(1,-1),(80,1),(82,-1)]⟩),
  (scl [13,1,10,-6,78,82], ⟨6, 1, [(1,-1),(10,-1),(13,-1),(78,1),(82,-1)]⟩),
  (scl [13,1,57,15,-6], ⟨6, 1, [(1,-1),(13,1),(15,1),(57,1)]⟩),
  (scl [13,18,10,-6,82], ⟨6, 1, [(10,-1),(13,-1),(18,1),(82,1)]⟩),
  (scl [1,62,15,82], ⟨0, 0, [(15,-1),(62,1),(82,1)]⟩),
  (scl [1,10,21,82,-91], ⟨91, 1, [(1,1),(10,1),(21,-1),(82,2)]⟩),
  (scl [13,1,10,15,21,82,-89], ⟨89, 1, [(1,1),(10,1),(13,1),(15,1),(21,-1),(82,2)]⟩),
  (scl [13,1,10,21,82,-90], ⟨90, 1, [(1,1),(10,1),(13,1),(21,-1),(82,2)]⟩),
  (scl [1,21,82,-93], ⟨93, 1, [(1,1),(21,-1),(82,2)]⟩),
  (scl [64,1,15], ⟨0, 0, [(1,1),(15,-1),(64,-1)]⟩),
  (scl [54,13,81], ⟨0, 0, [(13,-1),(54,1),(81,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [13,59,81], ⟨0, 0, [(13,-3),(59,-3),(81,1)]⟩),
  (scl [13,61,10,-22,82], ⟨22, 1, [(10,-1),(13,-1),(61,-1),(82,1)]⟩),
  (scl [13,62,58,81], ⟨0, 0, [(58,1),(62,1),(81,1)]⟩),
  (scl [13,1,60], ⟨0, 0, [(1,1),(13,-1),(60,-1)]⟩),
  (scl [13,1,62,18,10,15,27], ⟨0, 0, [(18,1),(27,2),(62,1)]⟩),
  (scl [18,25], ⟨0, 0, [(18,-1),(25,1)]⟩),
  (scl [1,63,15], ⟨0, 0, [(1,1),(15,-1),(63,-1)]⟩),
  (scl [61,16,33], ⟨0, 0, [(16,1),(33,1),(61,-1)]⟩),
  (scl [13,1,10,15,27,-92], ⟨92, 1, [(1,1),(10,1),(13,1),(15,1),(27,1)]⟩),
  (scl [13,1,23,27,-57], ⟨57, 1, [(1,1),(13,-1),(23,-1),(27,1)]⟩),
  (scl [1,26,-39], ⟨39, 1, [(1,1),(26,-1)]⟩),
  (scl [13,1,19,15,27,-57], ⟨57, 1, [(1,1),(13,-1),(15,-1),(19,1),(27,1)]⟩),
  (scl [13,1,33,-72], ⟨72, 1, [(1,1),(13,1),(33,1)]⟩),
  (scl [13,1,10,21,33,-74], ⟨74, 1, [(1,1),(10,1),(13,2),(21,-1),(33,2)]⟩),
  (scl [1,15,33,-47], ⟨47, 1, [(1,1),(15,-1),(33,1)]⟩),
  (scl [1,10,33,-42], ⟨42, 1, [(1,1),(10,-1),(33,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [1,10,15,25,-47], ⟨47, 1, [(1,1),(10,1),(15,-1),(25,-1)]⟩),
  (scl [13,10,25,-71], ⟨71, 1, [(10,1),(13,1),(25,-1)]⟩),
  (scl [54,1,10,25], ⟨0, 0, [(25,-1),(54,1)]⟩),
  (scl [1,59,10,25], ⟨0, 0, [(10,1),(25,-1),(59,-1)]⟩),
  (scl [13,1,16,10,25,-78], ⟨78, 1, [(1,1),(10,3),(13,3),(16,1),(25,-2)]⟩),
  (scl [13,1,16,10,25,-80], ⟨80, 1, [(1,1),(10,2),(13,2),(16,1),(25,-2)]⟩),
  (scl [13,1,16,10,25,-79], ⟨79, 1, [(1,1),(10,3),(13,2),(16,1),(25,-2)]⟩),
  (scl [13,1,16,10,15,25,-77], ⟨77, 1, [(1,1),(10,3),(13,3),(15,1),(16,1),(25,-2)]⟩),
  (scl [58,10,15,25,-16], ⟨16, 1, [(10,-1),(15,1),(25,1),(58,1)]⟩),
  (scl [13,1,65,-57], ⟨57, 1, [(1,1),(13,-1),(65,1)]⟩),
  (scl [67,1,71,16,15,24], ⟨0, 0, [(15,-1),(16,1),(24,1),(67,-1)]⟩),
  (scl [1,71,68,16,15,24], ⟨0, 0, [(15,-1),(16,1),(24,1),(68,-1)]⟩),
  (scl [71,16,15,24,69], ⟨0, 0, [(15,-1),(16,1),(24,1),(69,-1)]⟩),
  (scl [17,24], ⟨0, 0, [(17,-1),(24,1)]⟩),
  (scl [16,58,32], ⟨0, 0, [(16,1),(32,1),(58,-1)]⟩),
  (scl [54,1,18,15,32,29], ⟨0, 0, [(29,1),(54,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [1,18,56,32,29], ⟨0, 0, [(32,1),(56,-1)]⟩),
  (scl [1,18,59,15,32,29], ⟨0, 0, [(29,1),(59,-1)]⟩),
  (scl [13,1,15,32,-81], ⟨81, 1, [(1,1),(13,1),(15,1),(32,1)]⟩),
  (scl [1,15,32,29,-43], ⟨43, 1, [(1,1),(15,-1),(29,1),(32,-1)]⟩),
  (scl [1,62,15,6], ⟨0, 0, [(15,-1),(62,1)]⟩),
  (scl [13,1,18,66,15], ⟨0, 0, [(1,1),(15,-1),(18,-1),(66,1)]⟩),
  (scl [13,67,1,18,15], ⟨0, 0, [(1,1),(13,1),(15,-1),(18,-1),(67,-1)]⟩),
  (scl [1,68,15,6], ⟨0, 0, [(1,1),(15,-1),(68,-1)]⟩),
  (scl [15,6,69], ⟨0, 0, [(6,1),(15,-1),(69,-1)]⟩),
  (scl [1,81,-82], ⟨82, 1, [(1,-1),(81,1)]⟩),
  (scl [1,18,81,-78], ⟨78, 1, [(1,-1),(18,1),(81,2)]⟩),
  (scl [13,1,15,-32,81], ⟨32, 1, [(1,-1),(13,-1),(15,-1),(81,1)]⟩),
  (scl [19,15,29], ⟨0, 0, [(15,1),(19,-1),(29,-1)]⟩),
  (scl [13,1,66,15,6,25], ⟨0, 0, [(15,-1),(66,1)]⟩),
  (scl [70,15,-10], ⟨10, 1, [(15,1),(70,1)]⟩),
  (scl [13,67,1,15,6,25], ⟨0, 0, [(6,1),(15,-1),(67,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [13,1,15,36,27], ⟨0, 0, [(27,1),(36,1)]⟩),
  (scl [1,15,37,27], ⟨0, 0, [(27,1),(37,1)]⟩),
  (scl [13,1,10,15,20,6,-111], ⟨111, 1, [(1,1),(6,2),(10,2),(13,1),(15,1),(20,1)]⟩),
  (scl [13,1,10,15,20,6,-110], ⟨110, 1, [(1,1),(6,2),(10,1),(13,1),(15,1),(20,1)]⟩),
  (scl [13,1,10,15,20,6,-106], ⟨106, 1, [(1,1),(6,2),(10,2),(13,2),(15,2),(20,1)]⟩),
  (scl [13,1,10,15,20,6,-107], ⟨107, 1, [(1,1),(6,2),(10,2),(13,2),(15,1),(20,1)]⟩),
  (scl [13,1,10,15,20,6,-109], ⟨109, 1, [(1,1),(6,1),(10,1),(13,1),(15,1),(20,1)]⟩),
  (scl [13,10,15,20,6,-108], ⟨108, 1, [(6,1),(10,1),(13,1),(15,1),(20,1)]⟩),
  (scl [13,1,10,6,23,-91], ⟨91, 1, [(1,1),(6,2),(10,2),(13,1),(23,1)]⟩),
  (scl [13,1,10,6,23,-93], ⟨93, 1, [(1,1),(6,2),(10,1),(13,1),(23,1)]⟩),
  (scl [67,1,71,15,6], ⟨0, 0, [(15,-1),(67,-1),(71,1)]⟩),
  (scl [13,1,71,15,6,36,-89], ⟨89, 1, [(1,2),(6,1),(13,1),(15,1),(36,1),(71,2)]⟩),
  (scl [1,71,6,36,-91], ⟨91, 1, [(1,2),(6,1),(36,1),(71,2)]⟩),
  (scl [13,1,71,6,36,-90], ⟨90, 1, [(1,2),(6,1),(13,1),(36,1),(71,2)]⟩),
  (scl [13,1,71,6,37,-79], ⟨79, 1, [(1,2),(6,1),(13,-1),(37,1),(71,2)]⟩),
  (scl [1,71,6,-37,78], ⟨37, 1, [(1,-2),(6,-1),(71,-2),(78,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [13,41,-37], ⟨37, 1, [(13,1),(41,-1)]⟩),
  (scl [13,1,42,6,82,-91], ⟨91, 1, [(1,2),(6,1),(13,-1),(42,-1),(82,2)]⟩),
  (scl [1,6,82,-80], ⟨80, 1, [(1,1),(6,1),(82,1)]⟩),
  (scl [1,15,42,6,82,-89], ⟨89, 1, [(1,2),(6,1),(15,1),(42,-1),(82,2)]⟩),
  (scl [1,42,6,82,-90], ⟨90, 1, [(1,2),(6,1),(42,-1),(82,2)]⟩),
  (scl [13,1,66,15,6,37,82], ⟨0, 0, [(13,-1),(15,-1),(37,1),(66,1),(82,2)]⟩),
  (scl [13,67,1,15,6,37,82], ⟨0, 0, [(13,-1),(15,-1),(37,1),(67,-1),(82,2)]⟩),
  (scl [19,15,24], ⟨0, 0, [(19,-1),(24,1)]⟩),
  (scl [19,15,28], ⟨0, 0, [(15,1),(19,-1),(28,-1)]⟩),
  (scl [19,15,6,30], ⟨0, 0, [(19,-1),(30,1)]⟩),
  (scl [1,15,38,30], ⟨0, 0, [(1,-1),(15,1),(30,1),(38,-1)]⟩),
  (scl [1,15,40,30], ⟨0, 0, [(1,-1),(30,1),(40,1)]⟩),
  (scl [44,1,30], ⟨0, 0, [(1,-1),(30,1),(44,1)]⟩),
  (scl [1,66,17,15,6,37,30], ⟨0, 0, [(15,-1),(66,1)]⟩),
  (scl [67,1,17,15,6,37,30], ⟨0, 0, [(1,1),(15,-1),(67,-1)]⟩),
  (scl [49,1,15,32], ⟨0, 0, [(32,1),(49,-1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [1,46,32], ⟨0, 0, [(32,1),(46,1)]⟩),
  (scl [45,1,15,32], ⟨0, 0, [(32,1),(45,1)]⟩),
  (scl [1,66,17,15,6,37,31], ⟨0, 0, [(17,-1),(31,-2),(37,2),(66,1)]⟩),
  (scl [67,1,17,15,6,37,31], ⟨0, 0, [(6,1),(15,-1),(67,-1)]⟩),
  (scl [1,17,6,40,31], ⟨0, 0, [(1,-1),(31,1),(40,1)]⟩),
  (scl [44,1,60,17,15,6,31], ⟨0, 0, [(1,-1),(6,1),(44,2),(60,-1)]⟩),
  (scl [50,1,-13], ⟨13, 1, [(1,1),(50,-1)]⟩),
  (scl [36,28], ⟨0, 0, [(28,1),(36,1)]⟩),
  (scl [13,28,-25], ⟨25, 1, [(13,1),(28,-1)]⟩),
  (scl [13,71,15,-31], ⟨31, 1, [(13,1),(15,1),(71,-1)]⟩),
  (scl [41,28], ⟨0, 0, [(28,1),(41,-1)]⟩),
  (scl [53,56,33], ⟨0, 0, [(33,1),(53,1),(56,-1)]⟩),
  (scl [53,71,15,21,30,28,-77], ⟨77, 1, [(15,2),(21,-1),(28,-1),(30,1),(53,1),(71,4)]⟩),
  (scl [53,71,15,28,-43], ⟨43, 1, [(15,1),(28,1),(53,1),(71,-1)]⟩),
  (scl [71,65,15,-21], ⟨21, 1, [(15,-1),(65,-1),(71,1)]⟩),
  (scl [53,63,71], ⟨0, 0, [(53,1),(63,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [64,53], ⟨0, 0, [(53,1),(64,-1)]⟩),
  (scl [53,46,33], ⟨0, 0, [(33,1),(46,1),(53,1)]⟩),
  (scl [53,73,71,15,-6], ⟨6, 1, [(15,-1),(53,-1),(71,-1),(73,1)]⟩),
  (scl [15,33,-31], ⟨31, 1, [(15,1),(33,-1)]⟩),
  (scl [73,71,28,-74], ⟨74, 1, [(28,-1),(71,1),(73,1)]⟩),
  (scl [72,6,-73], ⟨73, 1, [(6,1),(72,1)]⟩),
  (scl [11,71,33], ⟨0, 0, [(11,-1),(33,-1),(71,1)]⟩),
  (scl [13,19,35], ⟨0, 0, [(13,1),(19,-1),(35,-1)]⟩),
  (scl [31,26], ⟨0, 0, [(26,-1),(31,1)]⟩),
  (scl [13,35,26], ⟨0, 0, [(13,1),(26,-1),(35,-1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [50,17,6,-42], ⟨42, 1, [(6,1),(17,-1),(50,1)]⟩),
  (scl [50,13,71,17,6,-43], ⟨43, 1, [(6,1),(13,1),(17,-1),(50,1),(71,-1)]⟩),
  (scl [50,13,15,-53], ⟨53, 1, [(13,1),(15,-1),(50,1)]⟩),
  (scl [17,15,6,38,-50], ⟨50, 1, [(6,-1),(15,1),(17,1),(38,-1)]⟩),
  (scl [17,42,6,-50], ⟨50, 1, [(6,-1),(17,1),(42,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [13,73,71,6,-50], ⟨50, 1, [(6,-1),(13,-1),(71,-1),(73,1)]⟩),
  (scl [57,15,6,-50], ⟨50, 1, [(6,-1),(15,1),(57,1)]⟩),
  (scl [13,65,10,15,81,-78], ⟨78, 1, [(10,1),(13,1),(15,1),(65,1),(81,1)]⟩),
  (scl [10,21,38,-57], ⟨57, 1, [(10,1),(21,-1),(38,-1)]⟩),
  (scl [57,10,21,-38], ⟨38, 1, [(10,1),(21,-1),(57,-1)]⟩),
  (scl [47,10,-38], ⟨38, 1, [(10,1),(47,-1)]⟩),
  (scl [71,66,15], ⟨0, 0, [(15,-1),(66,1)]⟩),
  (scl [11,71,-29], ⟨29, 1, [(11,-1),(71,1)]⟩),
  (scl [47,71,15,-50], ⟨50, 1, [(15,1),(47,1),(71,-1)]⟩),
  (scl [71,10,6,37,-60], ⟨60, 1, [(6,1),(10,1),(37,-1),(71,-1)]⟩),
  (scl [43,71,10,6,30,-78], ⟨78, 1, [(6,1),(10,2),(30,1),(43,1),(71,2)]⟩),
  (scl [43,71,10,6,-74], ⟨74, 1, [(6,1),(10,2),(43,1),(71,1)]⟩),
  (scl [43,71,10,6,-73], ⟨73, 1, [(6,1),(10,1),(43,1),(71,1)]⟩),
  (scl [43,10,15,-53], ⟨53, 1, [(10,1),(15,-1),(43,1)]⟩),
  (scl [72,10,6,-45,90], ⟨45, 1, [(6,-1),(10,-1),(72,-2),(90,1)]⟩),
  (scl [72,55,10,15,6,-90], ⟨90, 1, [(6,2),(10,1),(15,-1),(55,1),(72,2)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [72,59,10,6,-90], ⟨90, 1, [(6,2),(10,1),(59,-1),(72,2)]⟩),
  (scl [54,72,10,15,6,-106], ⟨106, 1, [(6,2),(10,1),(15,1),(54,1),(72,2)]⟩),
  (scl [54,72,10,6,-107], ⟨107, 1, [(6,2),(10,1),(54,1),(72,2)]⟩),
  (scl [72,71,60,6,-30], ⟨30, 1, [(6,1),(60,-1),(71,-2),(72,1)]⟩),
  (scl [58,15,6], ⟨0, 0, [(6,-1),(15,1),(58,1)]⟩),
  (scl [65,6,-15], ⟨15, 1, [(6,1),(65,-1)]⟩),
  (scl [18,10,14,6,35], ⟨0, 0, [(6,1),(10,1),(14,-1),(18,-1),(35,-1)]⟩),
  (scl [1,10,6,22,-81], ⟨81, 1, [(1,1),(6,1),(10,1),(22,1)]⟩),
  (scl [1,10,6,22,-79], ⟨79, 1, [(1,1),(6,2),(10,2),(22,1)]⟩),
  (scl [1,22,25,-60], ⟨60, 1, [(1,1),(22,-1),(25,-1)]⟩),
  (scl [1,10,6,22,35,25,-106], ⟨106, 1, [(1,1),(6,4),(10,3),(22,3),(25,1),(35,-1)]⟩),
  (scl [1,6,22,29,-50], ⟨50, 1, [(1,1),(6,-1),(22,-1),(29,1)]⟩),
  (scl [1,10,6,22,35,29,-89], ⟨89, 1, [(1,1),(6,4),(10,3),(22,3),(29,-1),(35,-1)]⟩),
  (scl [71,10,29], ⟨0, 0, [(10,1),(29,1),(71,-1)]⟩),
  (scl [71,14,35], ⟨0, 0, [(14,-1),(35,-1),(71,1)]⟩),
  (scl [45,33], ⟨0, 0, [(33,1),(45,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [51,35], ⟨0, 0, [(35,1),(51,1)]⟩),
  (scl [49,33], ⟨0, 0, [(33,1),(49,-1)]⟩),
  (scl [30,26], ⟨0, 0, [(26,-1),(30,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,-1)]⟩),
  (scl [8,35,26], ⟨0, 0, [(8,-1),(26,1),(35,1)]⟩),
  (scl [52,35], ⟨0, 0, [(35,1),(52,-1)]⟩),
  (scl [19,8,34], ⟨0, 0, [(19,-1),(34,1)]⟩),
  (scl [8,20,34], ⟨0, 0, [(8,-1),(20,1),(34,1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [9,34], ⟨0, 0, [(9,-1),(34,1)]⟩),
  (scl [51,34], ⟨0, 0, [(34,-1),(51,1)]⟩),
  (scl [8,21,33,28,-100], ⟨100, 1, [(8,1),(21,1),(28,1),(33,1)]⟩),
  (scl [53,19,8,33,-50], ⟨50, 1, [(8,-1),(19,1),(33,1),(53,1)]⟩),
  (scl [73,71,6,34,33,-46], ⟨46, 1, [(6,1),(33,-1),(34,1),(71,2),(73,-1)]⟩),
  (scl [73,71,10,34,33,-77], ⟨77, 1, [(10,1),(33,-1),(34,1),(71,2),(73,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [71,34,90,-106], ⟨106, 1, [(34,1),(71,1),(90,1)]⟩),
  (scl [71,10,34,69,-6], ⟨6, 1, [(10,-1),(34,1),(69,1),(71,1)]⟩),
  (scl [1,66,10,34], ⟨0, 0, [(34,-1),(66,1)]⟩),
  (scl [71,10,22], ⟨0, 0, [(10,1),(22,1),(71,-1)]⟩),
  (scl [19,25], ⟨0, 0, [(19,-1),(25,1)]⟩),
  (scl [16,57,10,38], ⟨0, 0, [(16,1),(38,-1),(57,-1)]⟩),
  (scl [68,16,10,34], ⟨0, 0, [(16,1),(34,-1),(68,-1)]⟩),
  (scl [67,1,10,34], ⟨0, 0, [(10,1),(34,-1),(67,-1)]⟩),
  (scl [71,34,25,80,-89], ⟨89, 1, [(25,1),(34,1),(71,2),(80,1)]⟩),
  (scl [1,58,46,21], ⟨0, 0, [(21,1),(46,1),(58,1)]⟩),
  (scl [16,10,34,69], ⟨0, 0, [(16,1),(34,-1),(69,-1)]⟩),
  (scl [48,1,10,34,25], ⟨0, 0, [(1,-1),(34,1),(48,1)]⟩),
  (scl [13,10,22,33], ⟨0, 0, [(10,1),(13,-1),(22,1),(33,-1)]⟩),
  (scl [70,10,34,82], ⟨0, 0, [(10,-1),(34,1),(70,1),(82,1)]⟩),
  (scl [13,1,10,6,34,82,-106], ⟨106, 1, [(1,1),(6,1),(10,1),(13,1),(34,1),(82,2)]⟩),
  (scl [13,56,34,82,93], ⟨0, 0, [(13,-1),(34,-1),(56,-1),(82,-1),(93,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [13,55,34,82,93], ⟨0, 0, [(13,-1),(34,-1),(55,1),(82,-1),(93,1)]⟩),
  (scl [52,13,10,38], ⟨0, 0, [(13,1),(38,-1),(52,-1)]⟩),
  (scl [52,10,6,34,28,-74], ⟨74, 1, [(6,1),(10,2),(28,1),(34,1),(52,1)]⟩),
  (scl [18,10,30], ⟨0, 0, [(18,-1),(30,1)]⟩),
  (scl [1,10,28,-72], ⟨72, 1, [(1,1),(10,1),(28,1)]⟩),
  (scl [1,10,21,34,30,28,-89], ⟨89, 1, [(1,1),(10,5),(21,-1),(28,4),(30,1),(34,1)]⟩),
  (scl [10,28,-71], ⟨71, 1, [(10,1),(28,1)]⟩),
  (scl [52,1,32], ⟨0, 0, [(32,1),(52,-1)]⟩),
  (scl [51,1,32], ⟨0, 0, [(32,1),(51,1)]⟩),
  (scl [51,1,31], ⟨0, 0, [(31,-1),(51,1)]⟩),
  (scl [53,62,71,6], ⟨0, 0, [(53,1),(62,1)]⟩),
  (scl [52,1,31], ⟨0, 0, [(1,1),(31,-1),(52,-1)]⟩),
  (scl [51,1,71,78,-106], ⟨106, 1, [(1,1),(51,1),(71,1),(78,1)]⟩),
  (scl [51,1,71,75,-89], ⟨89, 1, [(1,1),(51,1),(71,1),(75,1)]⟩),
  (scl [52,63,6], ⟨0, 0, [(52,1),(63,-1)]⟩),
  (scl [71,6,35,-65], ⟨65, 1, [(6,1),(35,1),(71,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [13,71,32], ⟨0, 0, [(13,1),(32,1),(71,-1)]⟩),
  (scl [64,72,71,14,6], ⟨0, 0, [(6,1),(14,-2),(64,-1),(71,-1),(72,1)]⟩),
  (scl [72,63,14,6], ⟨0, 0, [(6,1),(14,-3),(63,-1),(72,1)]⟩),
  (scl [72,62,14,6], ⟨0, 0, [(6,1),(14,-4),(62,1),(72,1)]⟩),
  (scl [53,13,72,71,10,6,-76], ⟨76, 1, [(6,1),(10,1),(13,1),(53,-1),(71,-1),(72,2)]⟩),
  (scl [13,72,63,10,6,-89], ⟨89, 1, [(6,2),(10,1),(13,1),(63,-1),(72,2)]⟩),
  (scl [64,13,72,71,10,6,-77], ⟨77, 1, [(6,2),(10,1),(13,1),(64,-1),(71,-1),(72,2)]⟩),
  (scl [13,72,62,10,6,-106], ⟨106, 1, [(6,2),(10,1),(13,1),(62,1),(72,2)]⟩),
  (scl [45,1,10,19,15,6], ⟨0, 0, [(19,-1),(45,1)]⟩),
  (scl [49,1,10,19,15,6], ⟨0, 0, [(6,1),(19,-1),(49,-1)]⟩),
  (scl [61,6,-13], ⟨13, 1, [(6,1),(61,-1)]⟩),
  (scl [1,18,60,10,6,-93], ⟨93, 1, [(1,2),(6,3),(10,1),(18,-1),(60,-1)]⟩),
  (scl [1,18,60,10,6,-92], ⟨92, 1, [(1,2),(6,2),(10,1),(18,-1),(60,-1)]⟩),
  (scl [1,18,60,10,15,6,-106], ⟨106, 1, [(1,3),(6,4),(10,2),(15,1),(18,-1),(60,-2)]⟩),
  (scl [1,18,60,10,6,-91], ⟨91, 1, [(1,2),(6,3),(10,2),(18,-1),(60,-1)]⟩),
  (scl [1,18,60,10,6,-107], ⟨107, 1, [(1,3),(6,4),(10,2),(18,-1),(60,-2)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [1,18,60,10,6,-94], ⟨94, 1, [(1,1),(6,2),(10,1),(18,-1),(60,-1)]⟩),
  (scl [10,15,20,6,30], ⟨0, 0, [(20,1),(30,1)]⟩),
  (scl [1,10,15,6,30,82,-106], ⟨106, 1, [(1,1),(6,1),(10,1),(15,1),(30,1),(82,2)]⟩),
  (scl [1,10,6,30,82,-107], ⟨107, 1, [(1,1),(6,1),(10,1),(30,1),(82,2)]⟩),
  (scl [1,10,6,82,-79], ⟨79, 1, [(1,1),(6,1),(10,1),(82,1)]⟩),
  (scl [1,82,-81], ⟨81, 1, [(1,1),(82,1)]⟩),
  (scl [1,60,6,33,-82], ⟨82, 1, [(1,1),(6,1),(33,1),(60,-1)]⟩),
  (scl [13,1,63,6,32], ⟨0, 0, [(32,1),(63,-1)]⟩),
  (scl [1,10,6,32,82,-77], ⟨77, 1, [(1,1),(6,1),(10,1),(32,-1),(82,2)]⟩),
  (scl [1,63,70,10,6,82], ⟨0, 0, [(10,-1),(63,-1),(70,1),(82,1)]⟩),
  (scl [63,68,10,82], ⟨0, 0, [(10,-1),(63,-1),(68,1),(82,1)]⟩),
  (scl [63,66,10], ⟨0, 0, [(63,1),(66,1)]⟩),
  (scl [67,63,10], ⟨0, 0, [(63,1),(67,-1)]⟩),
  (scl [1,63,10,69,82], ⟨0, 0, [(10,-1),(63,-1),(69,1),(82,1)]⟩),
  (scl [64,51,6,82], ⟨0, 0, [(6,-1),(51,1),(64,1),(82,1)]⟩),
  (scl [64,52,6,82], ⟨0, 0, [(6,-1),(52,-1),(64,1),(82,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [51,62,6], ⟨0, 0, [(51,-1),(62,1)]⟩),
  (scl [52,62,6], ⟨0, 0, [(52,1),(62,1)]⟩),
  (scl [53,62,6,82], ⟨0, 0, [(53,1),(62,1),(82,1)]⟩),
  (scl [13,1,62,6,31], ⟨0, 0, [(31,-1),(62,1)]⟩),
  (scl [1,10,6,31,82,-89], ⟨89, 1, [(1,1),(6,1),(10,1),(31,1),(82,2)]⟩),
  (scl [1,46,14], ⟨0, 0, [(1,1),(14,-2),(46,1)]⟩),
  (scl [51,1,18,10,14,6], ⟨0, 0, [(1,1),(6,1),(10,1),(14,-3),(18,-1),(51,1)]⟩),
  (scl [51,1,10,19,6], ⟨0, 0, [(19,-1),(51,1)]⟩),
  (scl [52,13,1,10,27], ⟨0, 0, [(27,1),(52,-1)]⟩),
  (scl [53,13,1,6,32,93], ⟨0, 0, [(1,-2),(6,-1),(13,-1),(32,-1),(53,1),(93,1)]⟩),
  (scl [1,6,93,-94], ⟨94, 1, [(1,-1),(6,-1),(93,1)]⟩),
  (scl [1,6,26,93,-106], ⟨106, 1, [(1,-1),(6,-1),(26,1),(93,2)]⟩),
  (scl [6,93,-92], ⟨92, 1, [(6,-1),(93,1)]⟩),
  (scl [13,10,93,-90], ⟨90, 1, [(10,1),(13,1),(93,1)]⟩),
  (scl [51,1,10,14,25], ⟨0, 0, [(1,1),(14,-2),(51,1)]⟩),
  (scl [43,13,10,6,82,-78], ⟨78, 1, [(6,1),(10,2),(13,1),(43,1),(82,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [13,10,6,-18,82], ⟨18, 1, [(6,1),(10,1),(13,1),(82,-1)]⟩),
  (scl [13,63,6,31], ⟨0, 0, [(13,1),(31,-1),(63,-1)]⟩),
  (scl [10,38,32], ⟨0, 0, [(10,-1),(32,1),(38,1)]⟩),
  (scl [51,15], ⟨0, 0, [(15,-1),(51,1)]⟩),
  (scl [20,25], ⟨0, 0, [(20,1),(25,1)]⟩),
  (scl [14,22,25], ⟨0, 0, [(14,-1),(22,1),(25,1)]⟩),
  (scl [52,13,10,26], ⟨0, 0, [(10,1),(26,-1),(52,-1)]⟩),
  (scl [14,23,26], ⟨0, 0, [(14,-1),(23,1),(26,1)]⟩),
  (scl [10,19,32], ⟨0, 0, [(10,1),(19,-1),(32,-1)]⟩),
  (scl [10,19,31], ⟨0, 0, [(19,-1),(31,1)]⟩),
  (scl [1,16,56,32,82], ⟨0, 0, [(16,1),(32,1),(56,-1),(82,1)]⟩),
  (scl [13,1,63,21,32,82], ⟨0, 0, [(21,-1),(32,1),(63,-1),(82,1)]⟩),
  (scl [13,1,62,21,32], ⟨0, 0, [(21,-1),(32,2),(62,1)]⟩),
  (scl [53,1,23,26], ⟨0, 0, [(1,-1),(23,1),(26,1),(53,1)]⟩),
  (scl [53,13,1,10,26,-81], ⟨81, 1, [(1,2),(10,1),(13,1),(26,-1),(53,-1)]⟩),
  (scl [53,13,57,-6], ⟨6, 1, [(13,1),(53,-1),(57,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [53,13,71,55], ⟨0, 0, [(13,-1),(53,1),(55,1)]⟩),
  (scl [53,13,1,10,80,-77], ⟨77, 1, [(1,1),(10,1),(13,1),(53,-1),(80,1)]⟩),
  (scl [1,71,-72], ⟨72, 1, [(1,1),(71,1)]⟩),
  (scl [13,1,63,16,31,82], ⟨0, 0, [(13,1),(16,1),(31,-1),(63,-1),(82,1)]⟩),
  (scl [1,16,56,31,82], ⟨0, 0, [(16,1),(31,-1),(56,-1),(82,1)]⟩),
  (scl [1,16,55,31,82], ⟨0, 0, [(16,1),(31,-1),(55,1),(82,1)]⟩),
  (scl [13,70,10,31,82], ⟨0, 0, [(10,-1),(13,-1),(31,1),(70,1),(82,1)]⟩),
  (scl [13,1,68,10,21,31], ⟨0, 0, [(13,1),(21,-1),(31,-1),(68,-1)]⟩),
  (scl [13,1,66,10,21,31,82], ⟨0, 0, [(13,1),(21,-1),(31,-1),(66,1),(82,1)]⟩),
  (scl [13,67,1,10,21,31,82], ⟨0, 0, [(13,1),(21,-1),(31,-1),(67,-1),(82,1)]⟩),
  (scl [13,10,21,31,69], ⟨0, 0, [(10,1),(21,-1),(31,-1),(69,-1)]⟩),
  (scl [53,1,10,23,31], ⟨0, 0, [(1,-1),(23,1),(31,1),(53,1)]⟩),
  (scl [53,1,18,10,31], ⟨0, 0, [(1,-1),(10,1),(18,-1),(31,1),(53,1)]⟩),
  (scl [53,62,71,16], ⟨0, 0, [(16,1),(53,1),(62,1)]⟩),
  (scl [53,13,71,10,-38], ⟨38, 1, [(10,1),(13,1),(53,-1),(71,-1)]⟩),
  (scl [10,19,35], ⟨0, 0, [(10,1),(19,-1),(35,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [65,10,69], ⟨0, 0, [(65,1),(69,-1)]⟩),
  (scl [16,58,14,83], ⟨0, 0, [(14,-1),(16,1),(58,-1)]⟩),
  (scl [16,57,14,99], ⟨0, 0, [(14,-5),(16,2),(57,-2),(99,1)]⟩),
  (scl [63,10,14,25,83,99], ⟨0, 0, [(14,-2),(63,-2),(83,-1),(99,1)]⟩),
  (scl [64,10,14,21,25,83,99], ⟨0, 0, [(14,-2),(64,-2),(83,-1),(99,1)]⟩),
  (scl [68,14,21,25,83,99], ⟨0, 0, [(14,-2),(25,2),(68,-2),(83,-3),(99,1)]⟩),
  (scl [67,14,21,25,83,99], ⟨0, 0, [(14,-2),(25,2),(67,-2),(83,-3),(99,1)]⟩),
  (scl [70,14,25,83], ⟨0, 0, [(14,-1),(25,1),(70,-1)]⟩),
  (scl [66,14,21,25,83,99], ⟨0, 0, [(14,-2),(25,2),(66,2),(83,-5),(99,1)]⟩),
  (scl [62,10,14,25,83,99], ⟨0, 0, [(14,-2),(62,2),(83,-3),(99,1)]⟩),
  (scl [16,60,10,25], ⟨0, 0, [(16,1),(25,-1),(60,-1)]⟩),
  (scl [71,17,10,-6], ⟨6, 1, [(10,-1),(17,1),(71,1)]⟩),
  (scl [10,14,22,35], ⟨0, 0, [(10,1),(14,-1),(22,1),(35,-1)]⟩),
  (scl [16,65,15], ⟨0, 0, [(15,-1),(16,1),(65,-1)]⟩),
  (scl [65,10,15,21,-28], ⟨28, 1, [(10,-1),(15,1),(21,1),(65,1)]⟩),
  (scl [17,10,-21], ⟨21, 1, [(10,1),(17,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [1,62,16,15], ⟨0, 0, [(15,-1),(16,1),(62,1)]⟩),
  (scl [1,62,15,21], ⟨0, 0, [(15,-1),(62,1)]⟩),
  (scl [1,62,10,15,22], ⟨0, 0, [(15,-1),(22,1),(62,1)]⟩),
  (scl [1,65,10,15,22,-81], ⟨81, 1, [(1,1),(10,1),(15,1),(22,1),(65,1)]⟩),
  (scl [1,65,10,15,22,-80], ⟨80, 1, [(1,1),(10,1),(15,2),(22,1),(65,2)]⟩),
  (scl [1,39,31], ⟨0, 0, [(1,-1),(31,1),(39,1)]⟩),
  (scl [13,71,34,79,-89], ⟨89, 1, [(13,1),(34,1),(71,1),(79,1)]⟩),
  (scl [1,73,71,-6], ⟨6, 1, [(1,-1),(71,-1),(73,1)]⟩),
  (scl [72,1,-71], ⟨71, 1, [(1,-1),(72,1)]⟩),
  (scl [13,20,34], ⟨0, 0, [(20,1),(34,1)]⟩),
  (scl [13,19,34], ⟨0, 0, [(19,-1),(34,1)]⟩),
  (scl [13,1,71,16,24,-90], ⟨90, 1, [(1,1),(13,1),(16,1),(24,1),(71,3)]⟩),
  (scl [1,71,16,-80], ⟨80, 1, [(1,1),(16,1),(71,2)]⟩),
  (scl [1,71,16,24,-91], ⟨91, 1, [(1,1),(16,1),(24,1),(71,3)]⟩),
  (scl [53,1,35,-71], ⟨71, 1, [(1,1),(35,1),(53,-1)]⟩),
  (scl [13,1,62,6,32], ⟨0, 0, [(32,1),(62,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [51,13,1,26], ⟨0, 0, [(26,-1),(51,1)]⟩),
  (scl [52,13,-46], ⟨46, 1, [(13,1),(52,-1)]⟩),
  (scl [52,1,-34], ⟨34, 1, [(1,1),(52,-1)]⟩),
  (scl [64,13,1,6,31,-81], ⟨81, 1, [(1,2),(6,1),(13,1),(31,-1),(64,-1)]⟩),
  (scl [64,13,1,17,6,31,-106], ⟨106, 1, [(1,4),(6,3),(13,3),(17,1),(31,-2),(64,-3)]⟩),
  (scl [64,13,1,22,31,-10], ⟨10, 1, [(1,1),(13,1),(22,-1),(31,-1),(64,-1)]⟩),
  (scl [64,13,1,6,31,-22,78], ⟨22, 1, [(1,3),(6,2),(13,3),(31,-2),(64,-2),(78,-1)]⟩),
  (scl [64,1,6,34,-73], ⟨73, 1, [(1,2),(6,2),(34,-1),(64,-1)]⟩),
  (scl [13,25,-28], ⟨28, 1, [(13,1),(25,-1)]⟩),
  (scl [53,31,25,-43], ⟨43, 1, [(25,-1),(31,1),(53,1)]⟩),
  (scl [46,38], ⟨0, 0, [(38,-1),(46,1)]⟩),
  (scl [13,46,40,33], ⟨0, 0, [(40,1),(46,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [13,46,34,33,69,91], ⟨0, 0, [(13,-3),(33,-2),(34,-2),(46,1),(69,-1),(91,1)]⟩),
  (scl [13,68,34,33,91], ⟨0, 0, [(13,-2),(33,-2),(34,-1),(68,-1),(91,1)]⟩),
  (scl [13,67,34,33,91], ⟨0, 0, [(13,-1),(33,-1),(34,-1),(67,-1),(91,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [13,66,34,33,91], ⟨0, 0, [(34,-1),(66,1)]⟩),
  (scl [13,73,70,34,33,91], ⟨0, 0, [(13,-1),(33,-1),(34,-1),(70,-1),(73,-1),(91,1)]⟩),
  (scl [13,73,33,-24,79], ⟨24, 1, [(13,-1),(33,-1),(73,-1),(79,1)]⟩),
  (scl [1,46,34,-13], ⟨13, 1, [(1,1),(34,-1),(46,1)]⟩),
  (scl [48,72,1,34], ⟨0, 0, [(1,-3),(34,1),(48,2),(72,1)]⟩),
  (scl [1,55,32], ⟨0, 0, [(32,1),(55,1)]⟩),
  (scl [1,14,32,-72], ⟨72, 1, [(1,1),(14,1),(32,1)]⟩),
  (scl [1,11,63,17,14,6], ⟨0, 0, [(1,1),(6,1),(11,-1),(14,-1),(63,-1)]⟩),
  (scl [1,62,11,17,14,6], ⟨0, 0, [(1,1),(6,1),(14,-3),(62,1)]⟩),
  (scl [64,1,11,17,14,6,33], ⟨0, 0, [(1,1),(6,1),(11,-1),(14,-1),(64,-1)]⟩),
  (scl [11,14,20,6,33], ⟨0, 0, [(6,1),(11,-1),(20,1),(33,-1)]⟩),
  (scl [51,1,11,19,6], ⟨0, 0, [(1,1),(6,1),(11,-2),(19,-1),(51,1)]⟩),
  (scl [51,1,11,27], ⟨0, 0, [(1,1),(11,-2),(27,1),(51,1)]⟩),
  (scl [1,11,18,14,26,-7,99], ⟨7, 1, [(1,-2),(11,-1),(14,-1),(18,1),(26,1),(99,1)]⟩),
  (scl [1,14,26,-7,98], ⟨7, 1, [(1,-1),(14,-1),(26,1),(98,1)]⟩),
  (scl [1,11,63,26], ⟨0, 0, [(1,1),(26,-1),(63,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [1,14,21,26,83,-97], ⟨97, 1, [(1,2),(14,-2),(21,-2),(26,2),(83,3)]⟩),
  (scl [54,1,11,16,14,26,83], ⟨0, 0, [(1,1),(11,-1),(16,1),(54,1),(83,-2)]⟩),
  (scl [1,11,16,59,14,26,83], ⟨0, 0, [(1,1),(14,-1),(16,1),(59,-1),(83,-1)]⟩),
  (scl [1,11,16,60,14,26,83], ⟨0, 0, [(1,1),(14,-1),(16,1),(60,-1),(83,-1)]⟩),
  (scl [1,62,11,17,14,26], ⟨0, 0, [(1,1),(11,-1),(14,-2),(17,1),(62,1)]⟩),
  (scl [1,17,83,-115], ⟨115, 1, [(1,1),(17,1),(83,1)]⟩),
  (scl [1,11,17,14,26,83,-113], ⟨113, 1, [(1,2),(11,2),(14,2),(17,2),(26,-2),(83,1)]⟩),
  (scl [1,17,14,26,83,-114], ⟨114, 1, [(1,2),(14,2),(17,2),(26,-2),(83,1)]⟩),
  (scl [1,17,14,83,-112], ⟨112, 1, [(1,1),(14,1),(17,1),(83,1)]⟩),
  (scl [54,1,11,17], ⟨0, 0, [(1,1),(11,-3),(17,1),(54,1)]⟩),
  (scl [64,1,17,26], ⟨0, 0, [(17,1),(26,-1),(64,-1)]⟩),
  (scl [51,1,14,33], ⟨0, 0, [(1,1),(14,-2),(51,1)]⟩),
  (scl [83,100], ⟨0, 0, [(83,1),(100,-1)]⟩),
  (scl [1,14,39,-28], ⟨28, 1, [(1,-1),(14,1),(39,1)]⟩),
  (scl [28,83,97,-98], ⟨98, 2, [(28,2),(83,-1),(97,1)]⟩),
  (scl [1,39,28,-14], ⟨14, 1, [(1,1),(28,1),(39,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [1,68,34,28], ⟨0, 0, [(1,1),(28,-1),(34,-1),(68,-1)]⟩),
  (scl [44,1,8,21,100], ⟨0, 0, [(1,1),(8,-1),(44,-1)]⟩),
  (scl [1,8,21,37,100], ⟨0, 0, [(1,1),(8,-1),(37,1),(100,-1)]⟩),
  (scl [48,38,28], ⟨0, 0, [(28,1),(38,1),(48,1)]⟩),
  (scl [20,28], ⟨0, 0, [(20,1),(28,-1)]⟩),
  (scl [51,46,33], ⟨0, 0, [(46,-1),(51,1)]⟩),
  (scl [51,48,11,28], ⟨0, 0, [(11,-1),(48,1),(51,1)]⟩),
  (scl [1,62,11,33,31,28], ⟨0, 0, [(1,1),(11,-1),(31,-1),(62,1)]⟩),
  (scl [11,18,65,33,31,28], ⟨0, 0, [(18,-1),(31,1),(65,1)]⟩),
  (scl [1,11,65,57,33,28], ⟨0, 0, [(1,1),(11,-1),(57,-1),(65,1)]⟩),
  (scl [11,61,65,33,31,28], ⟨0, 0, [(11,-1),(31,1),(33,1),(61,-1),(65,1)]⟩),
  (scl [11,65,58,33,28], ⟨0, 0, [(58,1),(65,-1)]⟩),
  (scl [1,11,60,65,33,31,28], ⟨0, 0, [(1,1),(11,-2),(31,1),(60,-1),(65,1)]⟩),
  (scl [1,55,65,33], ⟨0, 0, [(33,1),(55,1),(65,1)]⟩),
  (scl [11,65,21,33,31,28], ⟨0, 0, [(11,-1),(21,1),(31,1),(65,1)]⟩),
  (scl [1,59,65,33,31], ⟨0, 0, [(33,1),(59,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [67,1,11,65,33], ⟨0, 0, [(1,1),(11,-1),(65,1),(67,-1)]⟩),
  (scl [1,11,65,66,33], ⟨0, 0, [(1,1),(11,-2),(65,1),(66,1)]⟩),
  (scl [65,8,31], ⟨0, 0, [(8,-1),(31,1),(65,1)]⟩),
  (scl [20,31], ⟨0, 0, [(20,1),(31,1)]⟩),
  (scl [8,30], ⟨0, 0, [(8,-1),(30,1)]⟩),
  (scl [15,30,27], ⟨0, 0, [(27,1),(30,1)]⟩),
  (scl [45,1,18,6], ⟨0, 0, [(18,-1),(45,1)]⟩),
  (scl [49,1,18,6], ⟨0, 0, [(6,1),(18,-1),(49,-1)]⟩),
  (scl [53,1,59,6,31], ⟨0, 0, [(1,1),(31,-1),(59,-1)]⟩),
  (scl [53,1,11,58,17,6,31], ⟨0, 0, [(1,1),(6,-1),(53,-1),(58,1)]⟩),
  (scl [53,1,11,60,17,6,31], ⟨0, 0, [(1,1),(6,1),(11,-2),(60,-1)]⟩),
  (scl [1,55,6,31], ⟨0, 0, [(31,-1),(55,1)]⟩),
  (scl [53,1,11,57,17,6,31], ⟨0, 0, [(6,1),(11,-1),(53,1),(57,-1)]⟩),
  (scl [1,56,6,31], ⟨0, 0, [(1,1),(31,-1),(56,-1)]⟩),
  (scl [49,1,11], ⟨0, 0, [(1,1),(11,-1),(49,-1)]⟩),
  (scl [1,11,46,15], ⟨0, 0, [(1,1),(11,-1),(15,-1),(46,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [45,1,11], ⟨0, 0, [(1,1),(11,-2),(45,1)]⟩),
  (scl [53,48], ⟨0, 0, [(48,1),(53,-1)]⟩),
  (scl [53,47,29], ⟨0, 0, [(29,1),(47,-1),(53,1)]⟩),
  (scl [20,32], ⟨0, 0, [(20,1),(32,-1)]⟩),
  (scl [47,14,-84], ⟨84, 1, [(14,1),(47,1)]⟩),
  (scl [11,65,17,35,33], ⟨0, 0, [(11,-1),(17,1),(35,1),(65,-1)]⟩),
  (scl [11,14,35,-28], ⟨28, 1, [(11,-1),(14,1),(35,1)]⟩),
  (scl [11,18,-21], ⟨21, 1, [(11,1),(18,-1)]⟩),
  (scl [11,-42,84], ⟨42, 1, [(11,-1),(84,1)]⟩),
  (scl [44,47,11,26], ⟨0, 0, [(11,1),(26,-1),(44,1),(47,-1)]⟩),
  (scl [51,44,11,14,22], ⟨0, 0, [(14,-1),(22,1),(44,1),(51,1)]⟩),
  (scl [48,40], ⟨0, 0, [(40,1),(48,-1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-13,-17,-10,-6,75],[228,237]),
  (scl [-72,-10,-6,17],[228,241]),
  (scl [-13,-42,-6,17],[228,242]),
  (scl [-73,-10,-6,17],[228,243]),
  (scl [-13,-15,-6,-38,17],[228,244]),
  (scl [-10,-6,-21,74],[228,248]),
  (scl [-6,-21,72],[228,249]),
  (scl [-43,10],[228,250]),
  (scl [-6,-21,73],[228,252]),
  (scl [-24,41],[228,253]),
  (scl [-13,-15,-6,-21,-24,77],[228,254]),
  (scl [-13,-6,-21,-24,78],[228,255]),
  (scl [-6,-21,-24,79],[228,256]),
  (scl [-6,-21,-28,43],[228,258]),
  (scl [-72,-6,21],[228,259]),
  (scl [-73,-6,21],[228,260]),
  (scl [-10,43],[228,265]),
  (scl [-13,-18,-10,-6,80],[228,266]),
  (scl [-13,-18,-10,-15,-6,77],[228,267]),
  (scl [-13,-10,-6,18,-80],[228,268]),
  (scl [-15,-6,-39,18],[228,269]),
  (scl [-18,-15,-6,39],[228,271]),
  (scl [-13,-18,-10,-6,78],[228,272]),
  (scl [-13,-18,-10,-6,79],[228,273]),
  (scl [-31,47],[228,278]),
  (scl [-47,31],[228,281]),
  (scl [-16,-56,-35,-33],[228,286]),
  (scl [-16,-55,-35,-33],[228,287])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-16,-10,-15,-35,79],[228,288]),
  (scl [-15,-35,-33,50],[228,291]),
  (scl [-15,-35,72],[228,295]),
  (scl [-72,-35,15],[228,297]),
  (scl [-53,-72,-34],[228,298]),
  (scl [-72,-70,-10,-34],[228,299]),
  (scl [-51,-11,-26],[228,312]),
  (scl [-52,-14],[228,314]),
  (scl [-53,-14],[228,327]),
  (scl [-51,-71,-14],[228,328]),
  (scl [-54,-6,-33],[228,331]),
  (scl [-64,-14,-6,-35,-33],[228,332]),
  (scl [-62,-6,-35],[228,333]),
  (scl [-63,-6,-35],[228,334]),
  (scl [-11,44],[228,336]),
  (scl [-14,-35,-33,99],[228,337]),
  (scl [-51,-11,-14,-29],[228,340]),
  (scl [-46,-26],[228,347]),
  (scl [-48,-11,-34,-28],[228,350]),
  (scl [-25,42],[228,352]),
  (scl [-17,-10,-6,-25,75],[228,353]),
  (scl [-42,25],[228,354]),
  (scl [-56,-15,-6,-33],[228,375]),
  (scl [-55,-15,-6,-33],[228,376]),
  (scl [-59,-6,-33],[228,377]),
  (scl [-11,-60,-17,-6,-33],[228,378]),
  (scl [-45,-11,-71],[228,379]),
  (scl [-49,-11,-71],[228,380])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-48,-15],[228,381]),
  (scl [-45,-71,-15,-74,89],[228,382]),
  (scl [-45,-71,-74,90],[228,383]),
  (scl [-49,-71,-74,78],[228,384]),
  (scl [-73,-71,-56,-15,49],[228,385]),
  (scl [-71,-46,-74,77],[228,386]),
  (scl [-71,-46,-15,-74,78],[228,387]),
  (scl [-13,-10,-38,-34],[228,389]),
  (scl [-46,-10,-19,-6],[228,390]),
  (scl [-13,-62,-10,-19,-6],[228,391]),
  (scl [-13,-63,-10,-19,-6],[228,392]),
  (scl [-13,-10,-19,-15,-6,93],[228,393]),
  (scl [-13,-10,-19,-15,-6,91],[228,394]),
  (scl [-13,-10,-19,-15,-6,92],[228,395]),
  (scl [-13,-10,-19,-15,-6,89],[228,396]),
  (scl [-13,-10,-19,-15,-6,90],[228,397]),
  (scl [-13,-10,-15,-6,19,-93],[228,399]),
  (scl [-13,-10,-15,-6,-26,80],[228,402]),
  (scl [-53,-34,-82],[228,404]),
  (scl [-62,-6,-34],[228,405]),
  (scl [-63,-6,-34],[228,406]),
  (scl [-13,-71,-15,-39],[228,408]),
  (scl [-13,-15,-40],[228,409]),
  (scl [-44,-13],[228,410]),
  (scl [-13,-71,-25,43],[228,412]),
  (scl [-13,-71,-25,6,-74],[228,413]),
  (scl [-61,-71,-25,74],[228,414]),
  (scl [-71,-21,73],[228,415])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-54,-13,-16],[228,417]),
  (scl [-15,-29,39],[228,419]),
  (scl [-13,-10,-22,-29,78],[228,420]),
  (scl [-13,-10,-29,81],[228,421]),
  (scl [-15,-39,29],[228,423]),
  (scl [-57,-15,-22,29],[228,424]),
  (scl [6,-80,-82],[228,428]),
  (scl [-13,-10,6,-78,-82],[228,429]),
  (scl [-13,-57,-15,6],[228,430]),
  (scl [-62,-15,-82],[228,432]),
  (scl [-10,-21,-82,91],[228,433]),
  (scl [-13,-10,-15,-21,-82,89],[228,434]),
  (scl [-13,-10,-21,-82,90],[228,435]),
  (scl [-21,-82,93],[228,436]),
  (scl [-64,-15],[228,437]),
  (scl [-13,-60],[228,442]),
  (scl [-13,-62,-18,-10,-15,-27],[228,443]),
  (scl [-63,-15],[228,445]),
  (scl [-13,-10,-15,-27,92],[228,447]),
  (scl [-13,-23,-27,57],[228,448]),
  (scl [-26,39],[228,449]),
  (scl [-13,-19,-15,-27,57],[228,450]),
  (scl [-13,-33,72],[228,451]),
  (scl [-13,-10,-21,-33,74],[228,452]),
  (scl [-15,-33,47],[228,453]),
  (scl [-10,-33,42],[228,454]),
  (scl [-10,-15,-25,47],[228,455]),
  (scl [-54,-10,-25],[228,457])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-59,-10,-25],[228,458]),
  (scl [-13,-16,-10,-25,78],[228,459]),
  (scl [-13,-16,-10,-25,80],[228,460]),
  (scl [-13,-16,-10,-25,79],[228,461]),
  (scl [-13,-16,-10,-15,-25,77],[228,462]),
  (scl [-13,-65,57],[228,464]),
  (scl [-67,-71,-16,-15,-24],[228,465]),
  (scl [-71,-68,-16,-15,-24],[228,466]),
  (scl [-54,-18,-15,-32,-29],[228,470]),
  (scl [-18,-56,-32,-29],[228,471]),
  (scl [-18,-59,-15,-32,-29],[228,472]),
  (scl [-13,-15,-32,81],[228,473]),
  (scl [-15,-32,-29,43],[228,474]),
  (scl [-62,-15,-6],[228,475]),
  (scl [-13,-18,-66,-15],[228,476]),
  (scl [-13,-67,-18,-15],[228,477]),
  (scl [-68,-15,-6],[228,478]),
  (scl [-81,82],[228,480]),
  (scl [-18,-81,78],[228,481]),
  (scl [-13,-15,32,-81],[228,482]),
  (scl [-13,-66,-15,-6,-25],[228,484]),
  (scl [-13,-67,-15,-6,-25],[228,486]),
  (scl [-13,-15,-36,-27],[228,487]),
  (scl [-15,-37,-27],[228,488]),
  (scl [-13,-10,-15,-20,-6,111],[228,489]),
  (scl [-13,-10,-15,-20,-6,110],[228,490]),
  (scl [-13,-10,-15,-20,-6,106],[228,491]),
  (scl [-13,-10,-15,-20,-6,107],[228,492])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-13,-10,-15,-20,-6,109],[228,493]),
  (scl [-13,-10,-6,-23,91],[228,495]),
  (scl [-13,-10,-6,-23,93],[228,496]),
  (scl [-67,-71,-15,-6],[228,497]),
  (scl [-13,-71,-15,-6,-36,89],[228,498]),
  (scl [-71,-6,-36,91],[228,499]),
  (scl [-13,-71,-6,-36,90],[228,500]),
  (scl [-13,-71,-6,-37,79],[228,501]),
  (scl [-71,-6,37,-78],[228,502]),
  (scl [-13,-42,-6,-82,91],[228,504]),
  (scl [-6,-82,80],[228,505]),
  (scl [-15,-42,-6,-82,89],[228,506]),
  (scl [-42,-6,-82,90],[228,507]),
  (scl [-13,-66,-15,-6,-37,-82],[228,508]),
  (scl [-13,-67,-15,-6,-37,-82],[228,509]),
  (scl [-15,-38,-30],[228,513]),
  (scl [-15,-40,-30],[228,514]),
  (scl [-44,-30],[228,515]),
  (scl [-66,-17,-15,-6,-37,-30],[228,516]),
  (scl [-67,-17,-15,-6,-37,-30],[228,517]),
  (scl [-49,-15,-32],[228,518]),
  (scl [-46,-32],[228,519]),
  (scl [-45,-15,-32],[228,520]),
  (scl [-66,-17,-15,-6,-37,-31],[228,521]),
  (scl [-67,-17,-15,-6,-37,-31],[228,522]),
  (scl [-17,-6,-40,-31],[228,523]),
  (scl [-44,-60,-17,-15,-6,-31],[228,524]),
  (scl [-50,13],[228,525])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-10,-6,-22,81],[228,574]),
  (scl [-10,-6,-22,79],[228,575]),
  (scl [-22,-25,60],[228,576]),
  (scl [-10,-6,-22,-35,-25,106],[228,577]),
  (scl [-6,-22,-29,50],[228,578]),
  (scl [-10,-6,-22,-35,-29,89],[228,579]),
  (scl [-66,-10,-34],[228,601]),
  (scl [-67,-10,-34],[228,606]),
  (scl [-58,-46,-21],[228,608]),
  (scl [-48,-10,-34,-25],[228,610]),
  (scl [-13,-10,-6,-34,-82,106],[228,613]),
  (scl [-10,-28,72],[228,619]),
  (scl [-10,-21,-34,-30,-28,89],[228,620]),
  (scl [-52,-32],[228,622]),
  (scl [-51,-32],[228,623]),
  (scl [-51,-31],[228,624]),
  (scl [-52,-31],[228,626]),
  (scl [-51,-71,-78,106],[228,627]),
  (scl [-51,-71,-75,89],[228,628]),
  (scl [-45,-10,-19,-15,-6],[228,639]),
  (scl [-49,-10,-19,-15,-6],[228,640]),
  (scl [-18,-60,-10,-6,93],[228,642]),
  (scl [-18,-60,-10,-6,92],[228,643]),
  (scl [-18,-60,-10,-15,-6,106],[228,644]),
  (scl [-18,-60,-10,-6,91],[228,645]),
  (scl [-18,-60,-10,-6,107],[228,646]),
  (scl [-18,-60,-10,-6,94],[228,647]),
  (scl [-10,-15,-6,-30,-82,106],[228,649])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-10,-6,-30,-82,107],[228,650]),
  (scl [-10,-6,-82,79],[228,651]),
  (scl [-82,81],[228,652]),
  (scl [-60,-6,-33,82],[228,653]),
  (scl [-13,-63,-6,-32],[228,654]),
  (scl [-10,-6,-32,-82,77],[228,655]),
  (scl [-63,-70,-10,-6,-82],[228,656]),
  (scl [-63,-10,-69,-82],[228,660]),
  (scl [-13,-62,-6,-31],[228,666]),
  (scl [-10,-6,-31,-82,89],[228,667]),
  (scl [-46,-14],[228,668]),
  (scl [-51,-18,-10,-14,-6],[228,669]),
  (scl [-51,-10,-19,-6],[228,670]),
  (scl [-52,-13,-10,-27],[228,671]),
  (scl [-53,-13,-6,-32,-93],[228,672]),
  (scl [-6,-93,94],[228,673]),
  (scl [-6,-26,-93,106],[228,674]),
  (scl [-51,-10,-14,-25],[228,677]),
  (scl [-16,-56,-32,-82],[228,689]),
  (scl [-13,-63,-21,-32,-82],[228,690]),
  (scl [-13,-62,-21,-32],[228,691]),
  (scl [-53,-23,-26],[228,692]),
  (scl [-53,-13,-10,-26,81],[228,693]),
  (scl [-53,-13,-10,-80,77],[228,696]),
  (scl [-71,72],[228,697]),
  (scl [-13,-63,-16,-31,-82],[228,698]),
  (scl [-16,-56,-31,-82],[228,699]),
  (scl [-16,-55,-31,-82],[228,700])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-13,-68,-10,-21,-31],[228,702]),
  (scl [-13,-66,-10,-21,-31,-82],[228,703]),
  (scl [-13,-67,-10,-21,-31,-82],[228,704]),
  (scl [-53,-10,-23,-31],[228,706]),
  (scl [-53,-18,-10,-31],[228,707]),
  (scl [-62,-16,-15],[228,727]),
  (scl [-62,-15,-21],[228,728]),
  (scl [-62,-10,-15,-22],[228,729]),
  (scl [-65,-10,-15,-22,81],[228,730]),
  (scl [-65,-10,-15,-22,80],[228,731]),
  (scl [-39,-31],[228,732]),
  (scl [-73,-71,6],[228,734]),
  (scl [-72,71],[228,735]),
  (scl [-13,-71,-16,-24,90],[228,738]),
  (scl [-71,-16,80],[228,739]),
  (scl [-71,-16,-24,91],[228,740]),
  (scl [-53,-35,71],[228,741]),
  (scl [-13,-62,-6,-32],[228,742]),
  (scl [-51,-13,-26],[228,743]),
  (scl [-52,34],[228,745]),
  (scl [-64,-13,-6,-31,81],[228,746]),
  (scl [-64,-13,-17,-6,-31,106],[228,747]),
  (scl [-64,-13,-22,-31,10],[228,748]),
  (scl [-64,-13,-6,-31,22,-78],[228,749]),
  (scl [-64,-6,-34,73],[228,750]),
  (scl [-46,-34,13],[228,762]),
  (scl [-48,-72,-34],[228,763]),
  (scl [-55,-32],[228,764])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-14,-32,72],[228,765]),
  (scl [-11,-63,-17,-14,-6],[228,766]),
  (scl [-62,-11,-17,-14,-6],[228,767]),
  (scl [-64,-11,-17,-14,-6,-33],[228,768]),
  (scl [-51,-11,-19,-6],[228,770]),
  (scl [-51,-11,-27],[228,771]),
  (scl [-11,-18,-14,-26,-99],[228,229,772]),
  (scl [-14,-26,-98],[228,229,773]),
  (scl [-11,-63,-26],[228,774]),
  (scl [-14,-21,-26,-83,97],[228,775]),
  (scl [-54,-11,-16,-14,-26,-83],[228,776]),
  (scl [-11,-16,-59,-14,-26,-83],[228,777]),
  (scl [-11,-16,-60,-14,-26,-83],[228,778]),
  (scl [-62,-11,-17,-14,-26],[228,779]),
  (scl [-17,-83,115],[228,780]),
  (scl [-11,-17,-14,-26,-83,113],[228,781]),
  (scl [-17,-14,-26,-83,114],[228,782]),
  (scl [-17,-14,-83,112],[228,783]),
  (scl [-54,-11,-17],[228,784]),
  (scl [-64,-17,-26],[228,785]),
  (scl [-51,-14,-33],[228,786]),
  (scl [-14,-39,28],[228,788]),
  (scl [-39,-28,14],[228,790]),
  (scl [-68,-34,-28],[228,791]),
  (scl [-44,-8,-21,-100],[228,792]),
  (scl [-8,-21,-37,-100],[228,793]),
  (scl [-62,-11,-33,-31,-28],[228,798]),
  (scl [-11,-65,-57,-33,-28],[228,800])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-11,-60,-65,-33,-31,-28],[228,803]),
  (scl [-55,-65,-33],[228,804]),
  (scl [-59,-65,-33,-31],[228,806]),
  (scl [-67,-11,-65,-33],[228,807]),
  (scl [-11,-65,-66,-33],[228,808]),
  (scl [-45,-18,-6],[228,813]),
  (scl [-49,-18,-6],[228,814]),
  (scl [-53,-59,-6,-31],[228,815]),
  (scl [-53,-11,-58,-17,-6,-31],[228,816]),
  (scl [-53,-11,-60,-17,-6,-31],[228,817]),
  (scl [-55,-6,-31],[228,818]),
  (scl [-53,-11,-57,-17,-6,-31],[228,819]),
  (scl [-56,-6,-31],[228,820]),
  (scl [-49,-11],[228,821]),
  (scl [-11,-46,-15],[228,822]),
  (scl [-45,-11],[228,823]),
  (scl [-32,-6,-10,-13,-15],[426,958,270,422,852,853,857,858,6]),
  (scl [33,135,32,30,-15],[279,42]),
  (scl [-33,-53,-6,-10,-13],[941,262,942,1071,836,635,540,835,1]),
  (scl [-139,-141,-142],[229,230,111,161,202,224,39,232,233,247,38,234,264,388,37,36,851,564,1131,1133,239,1132,246,227,43]),
  (scl [-10,-135,-141,-142],[229,220,39,195,233,38,227,247,43,294,528,279,364,542,357,865,682,1134,1078,46,388,232,285,292,1063,1133,527,1070,36,722,918,105,40,863,948,949,951,5]),
  (scl [-135,-141,-142],[230,229,1134,195,220,227,39,232,233,247,682,38,1078,43,234,388,46,294,865,586,544,912,920,1135,842,37,532,915,64,156,36,41,261,540,847,846,845,4]),
  (scl [10,-13,-15,-141,-142],[230,229,388,264,234,682,1134,247,1078,46,232,1136,842,37,64,156,160,36,43,277,294,865,586,544,1132,532,915,261,540,283,41,847,846,845,4]),
  (scl [-6,-10,-13,-53,-15,135],[264,1131,1133,1132]),
  (scl [-13,-15,-141,-142],[229,682,1134,247,1078,46,232,1136,388,1137,1138,36,927,105,110,43,294,865,357,542,285,292,709,722,361,427,527,554,40,863,948,949,951,5]),
  (scl [-15,-141,-142],[230,229,1136,1134,232,233,247,682,1078,46,1139,1002,38,82,133,201,43,277,294,865,864,1132,326,811,37,36,851,292,261,562,563,561,531,3]),
  (scl [-14,136,139],[870,325,871,43,46,583]),
  (scl [-35,53,139],[583,588,46])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-34,-6,-10,-13,135],[264,349,351,42,941,262,1071,540,836,840,598,835,2]),
  (scl [-141,-142],[229,230,1134,1136,1140,39,101,182,149,223,1141,38,234,388,545,37,36,572,1143,43,630,1142,1075]),
  (scl [71,-6,-10,135,-13,-35,141],[875,876,851,264,277,1071,294,941,572,42,48,1079,964,985,678,1032,1040,15]),
  (scl [-6,-10,135,-13,-35,141],[851,1145,1055,866,564,1138]),
  (scl [-71,6,-35,141],[1055,1070,866,411,918,933,936,533,48]),
  (scl [6,-13,-35,-142],[229,545,388,1144,36,1147,294,1075,39,1142,100]),
  (scl [71,-130,-35,-142],[294,1075,39,1142,148]),
  (scl [-24,-15,-71,-6,-13],[1055,540,261,847,846,845,4]),
  (scl [135,-13,-35,-142],[230,1148,544,914,264,234,586,277,1144,1146,842,37,1149,1055,261,915,866,540,251,848,884,1132,913,912,238,839,1150,41,761,155,982,503,44,980,979,981,12]),
  (scl [-71,-13,-35,-142],[230,1148,544,914,234,586,1055,261,866,540,251,913,912,528,1150,551,279,761,548,982,1133,503,842,37,915,848,547,884,41,839,155,44,980,979,981,12]),
  (scl [-13,-35,-142],[1151,1152,294,1075,39,1142,219]),
  (scl [-6,-33,-14,-35,141],[874,335,876,875,48]),
  (scl [71,-35,-142],[229,230,1153,280,277,1144,294,1075,1149,39,1142,100,181,219,38,309,329,42,1154,36,296,310,37]),
  (scl [-10,-30,-6,-71,-35],[1055,540,849,866,851,840,561,282,3]),
  (scl [-30,-35,-142],[230,1144,1155,1147,1055,540,849,1153,581,38,586,326,363,369,585,1156,842,37,848,123,41,847,370,371,11]),
  (scl [-11,138,-15,-71,47,50],[891,889,890,1129,45]),
  (scl [-35,-142],[230,1144,277,1153,1002,280,860,1155,581,1055,1147,38,866,849,540,891,864,1157,42,570,126,194,1158,37,840,560,983,894,897,45,892,893,9]),
  (scl [-135,-10,-15,-142],[229,851,564,330,296,1159,247,43,233,232,192,108,226,38,36,1133,1131,279,239,966,528,245,922,1053,621,41,401,937,902,903,905,906,398,19]),
  (scl [-13,72,135,-10,-15,141],[851,564,936,933,264,1138,941,927,1132,952,426,48,422,928]),
  (scl [-32,47,138,50,-15],[891,996,995,997,45]),
  (scl [33,134,138,50,28,135,-10,-15],[330,279,860,945,1162,42,363,585,812,41]),
  (scl [71,-10,-15,-142],[229,1160,851,564,296,1159,247,43,233,232,1144,1071,621,1161,1002,38,197,200,81,190,36,641,571,552,1163,538,530,886,873,887,944,47,1034,985,1033,1032,1040,987,16]),
  (scl [-10,-15,-142],[936,933,1144,851,564,1160,1164,372,1055,411,48,533,918,725,537,539,1138,1002,559,859,943,42,561,531,3]),
  (scl [-11,-15,-142],[229,1159,247,43,1078,682,936,933,891,233,232,1144,234,310,323,877,1128,1129,1130,1002,38,197,198,200,81,190,45,46,36,860,825,832,960,571,641,552,279,345,1125,1127,1122,48,873,311,47,41,1115]),
  (scl [-31,-6,-53,-13,134,43,-15],[859,345,543,263,752,825,257,848,1150,41]),
  (scl [-15,-142],[230,229,1159,1144,232,233,247,933,936,682,1078,43,1165,842,1166,37,158,132,159,63,152,154,38,46,264,388,36,235,960,48,952,552,1167,538,528,42,257,959,826,958,317,373,923,924,964,856,985,40,546,984,987,986,17]),
  (scl [10,31,-13,-142],[230,229,545,388,264,234,1168,39,1159,1144,842,37,146,143,58,139,43,36,351,591,592,910,911,572,42,48,283,941,262,1083,1071,848,915,41,847,846,733,10]),
  (scl [-34,65,-6,-10,-13,141],[910,911,48,1083,850,838,841,257,840,835,637,2])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-71,135,139,52,-6,-10,31,-13],[851,264,631,1055,562,563,42,836,1133,835,46,7,1021]),
  (scl [-6,31,-13,-142],[1169,264,1168,39,1159,1144,572,1170,1078,43,222,217,1171,1071,941,42,1017,1076,1035,46,48,535]),
  (scl [31,-13,-142],[229,545,388,264,1168,39,1159,1169,1172,36,97,93,86,43,351,736,737,42,364,941,944,290,611,1071,884,1070,722,918,40,948,949,950,13,607]),
  (scl [-13,-142],[229,1168,39,1159,1144,388,545,1173,349,1018,1019,43,222,97,46,36,535,572,1039,680,48]),
  (scl [-31,-142],[1174,1168,39,1159,305,349,38,43,177]),
  (scl [-136,-142],[1175,1174,1168,39,177,222,217,38,870,871,329,46,1017,1107,42]),
  (scl [-30,-52,-142],[230,229,1168,39,1174,1159,1176,43,325,38,167,71,120,593,592,591,1144,326,363,369,811,37,36,851,330,572,910,911,41,48,1014,621,617,1083,849,561,1015,8]),
  (scl [-6,72,-142],[1159,1176,43,1168,1144,572,910,911,841,48,850,1083]),
  (scl [-8,130],[230,296,310,37]),
  (scl [-142],[229,1159,1168,39,1174,1175,1176,43,325,351,593,594,1084,38,172,120,71,181,1179,36,1178,867,1071,540,46,597,1177,42]),
  (scl [-21,-34,-131,-132,-11,-6],[349,860,234,1084,351,1002,1130,1128,326,841,257,1085,541,45,42,169]),
  (scl [-34,-131,-132,-11,-6],[234,1002,1130,1128,326,323,247,349,351,591,592,1084,910,911,572,860,1181,850,1083,48,171,166,179,42,45,283,311,881,41]),
  (scl [-141,53,34,-131,-132],[176,180,43,1142]),
  (scl [139,-33,-48,34,-131,-132,-11],[311,368,283,824,1078,323,1142,46,43,869,797,164,41]),
  (scl [-33,-48,21,-131,-132,-11,-6],[1182,824,1183,891,572,830,235,364,343,307,1184,174,163,43,357,876,875,338,40,48,1106]),
  (scl [-139,31,33,34,-131,-132,30],[170,174,42,43,277]),
  (scl [31,33,53,34,-131,-132,30],[1078,1186,1142,46,43,1017,168,42]),
  (scl [-48,21,-131,-132,-11,-6],[1182,1078,326,234,824,1185,1187,280,1018,43,46,174]),
  (scl [-139,48,34,-131,-132,-11],[234,1002,1130,1128,174,178,43,276,338,860,880,45]),
  (scl [-35,139,71],[1075,1142]),
  (scl [53,138,48,34,-131,-132,-11],[1189,1078,234,1002,1130,1128,326,46,1018,860,1187,45,796]),
  (scl [31,-53,138,135,48,-11],[234,1002,1130,1128,326,860,45,996,536,42]),
  (scl [-17,-31,-53,140,-11,-6],[1122,1127,1125,234,641,1105,1123,1124,1126,47]),
  (scl [-22,29,26,27,134,25],[316,318,41]),
  (scl [73,-131,-132,-11,-6],[1182,323,235,540,843,1055,830,1188,1189,1190,43,168,173,175,162,164,1191,1192,859,345,543,810,342,825,1193,1194,40,301,361,41]),
  (scl [-53,138,135,-29,-11],[824,1192,825,859]),
  (scl [-136,-29,33,34,-131,-132,-11],[1078,326,168,173,174,1196,46,1187,1018]),
  (scl [-131,-132,-11,-6],[234,1002,326,1182,1195,850,841,257,541,558,1197,43,277,276,866,860,42,1158,169])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-135,18,21,22,23,-26,19,62,63,20,-139,65,-132,16],[205,218,40,48,1106]),
  (scl [136,-132,-11,-6],[234,1198,38,233,572,325,305,326,235,43,1141,277,357,876,875,355,338,866,829,302,319,841,308,1199,42,1154,339,878,207,40,1101,1104,1102,1103,35]),
  (scl [-33,-132,-11,-6],[1200,234,1198,38,233,572,871,870,235,364,346,343,541,307,1107,769,257,46,221,206,40,1089,1090,1088,48]),
  (scl [-32,-136,-14,-132,-6],[233,572,871,870,1017,1087,46,1071,633,634,221,632,48]),
  (scl [-132,-11,-6],[323,884,831,234,1002,1130,1128,877,326,235,1198,38,305,870,871,1041,827,1200,1201,1202,42,204,208,214,215,45,46,872,869,1091,1092,797,879,833,257,238,41,830,301,341,40]),
  (scl [33,-136,-11,43,-6],[234,1203,39,233,38,1129,891,1002,1130,1128,326,323,235,279,860,45,191,185,189,1132,344,959,826,372,317,373,275,374,923,257,40,939,1194]),
  (scl [-133,59,54,55,56,-31,26,-33,-136,-131,57,58,62,63,64,61,-11],[311,368,283,323,183,186,187,41,47,48,1115]),
  (scl [-136,70,-11,43,-6],[1180,234,1203,39,233,38,1002,552,571,963,960,479,936,933,641,235,1204,284,364,538,885,886,873,346,887,343,541,307,810,257,1205,40,888,47,199,48,1119,1118,49]),
  (scl [-11,10,-6],[1180,842,1203,39,247,479,963,485,1206,43,294,557,978,49]),
  (scl [-15,136,10,-6],[1180,247,479,963,485,43,294,557,978,49]),
  (scl [-131,33,-34,28,-71,-132,-130,-6],[592,591,351,349,1055,540,261,114,113,42,363,369,41,847,370,25,599]),
  (scl [33,-34,-71,-132,10,-6],[230,592,591,351,349,325,842,261,848,1055,540,1207,37,1209,38,264,915,251,42,135,41,847,846,733,10]),
  (scl [-24,-13,-34,-71,-6],[1055,540,261,847,846,733,10]),
  (scl [-71,136,10,-6],[230,1180,1208,572,39,1207,37,842,1055,261,630,540,848,43,238,591,592,1210,283,597,753,755,1084,914,915,837,754,1211,41,761,137,982,503,44,980,758,759,757,756,49,760]),
  (scl [-34,21,65,-132,-130,-6],[850,325,349,351,910,911,1083,48,142,119,38,264,262,42]),
  (scl [25,29,18,22,26,-13,134,133,19,27,20,21,-6],[235,527,41,238,301,40]),
  (scl [-25,-31,-13,-64,-6],[1079,964,985,882,245,984,987,1080,31]),
  (scl [-13,136,10,-6],[230,1208,572,1207,37,39,1212,257,1213,43,876,875,1190,147,48,141,138,134,355,586,357,277,235,264,544,262,42,1079,1081,1082,965,1215,527,1214,238,324,40]),
  (scl [136,10,-6],[230,1207,37,1208,39,572,1212,257,1213,43,277,1190,147,141,118,1216,38,280,329,1154,42]),
  (scl [-32,47,13,72,-136,-130],[1002,1087,38,115,128,39,1162]),
  (scl [-20,27,134,26,25,29,-6],[341,795,41]),
  (scl [-30,13,21,10,-6],[230,1180,1217,1207,37,842,235,329,362,363,369,992,585,356,38,884,115,127,121,122,39,479,963,485,812,990,991,512,923,1194,1219,40,238,526,529,44,993,994,49]),
  (scl [-135,13,-136,-130],[140,124,39,38,233]),
  (scl [31,13,21,10,-6],[230,1207,37,1217,1221,1220,849,860,1218,42,943,39,572,144,115,1213,38,1078,871,1107,46]),
  (scl [13,21,10,-6],[230,1180,1217,1207,37,842,235,1002,641,1220,1221,1222,231,305,345,543,1018,1019,1069,810,342,1125,1127,38,115,127,121,122,130,129,39,46,479,963,571,485,552,1132,920,856,752,1122,364,873,884,1194,47,40,238,1001,549,1000,526,529,44,998,999,49]),
  (scl [-25,70,-15,-13,-6],[1180,963,479,967,968,49]),
  (scl [27,134,29,26,-15,21,10,-6],[230,1180,923,856,1223,403,485,1224,527,238,963,479,262,264,1217,1207,37,235,41,1219,844,510,301,503,40,151,1132,958,964,988,989,49]),
  (scl [-27,39,38,42,-15,33,-13,-136,-130,43],[913,279,914,264,344,970,969,42,503,44,157])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [29,26,-15,21,10,-6],[230,1223,403,485,1224,527,238,839,884,262,264,1217,1207,37,842,235,923,856,1226,1225,153,150,1132,826,317,373,40]),
  (scl [-18,70,68,69,-15,-13],[1180,961,962,49]),
  (scl [-15,21,10,-6],[1223,479,963,485,1228,855,939,920,1227]),
  (scl [-31,52,139,141,65,-13,-6],[1018,1039,680,46,48,535]),
  (scl [21,10,-6],[230,1217,1207,37,1223,264,262,1229,39,572,145,144,140,1213,1078,1230,42,1017,1076,1035,46,48,535]),
  (scl [33,-13,15,10,-6],[230,1231,257,631,264,1217,1207,37,39,140,144,145,572,1210,42,1078,1230]),
  (scl [-31,-13,139,141,65,-6],[1019,1230]),
  (scl [-53,141,65,-71,-6],[535,534,625,48]),
  (scl [-51,27,-13,134,10,-6],[1231,251,842,257,915,848,918,841,1077,41,847,846,24,1020]),
  (scl [-13,15,10,-6],[230,1231,257,572,1207,37,1217,39,145,1234,144,136,842,848,915,251,1232,368,1235,46,744,1078,880,1211,41]),
  (scl [15,10,-6],[230,1231,257,1217,1207,37,39,572,145,144,115,1234,1236,38,870,872,46]),
  (scl [10,-6],[1180,1231,257,1237,479,963,485,557,978,49]),
  (scl [-30,-15,-71,-6],[1238,851,564,1055,836,238,562,261,563,561,531,3]),
  (scl [-45,-15,-74,-73,-71],[1055,892,893,9]),
  (scl [-54,-15,-71,-6],[1238,851,562,563,1055,568,569,23]),
  (scl [75,-15,-71,-6],[1241,1238,1055,851,563,562,1240,565,567,566,1239,570,560,983,894,895,897,372,571,891,233,836,835,883,1002,641,38,884,559,552,45,47,944,193,1132]),
  (scl [-15,-71,-6],[1238,851,562,563,1055,233,891,571,372,564,1239,570,560,983,894,897,895,1240,565,566,567,1241,1242,1,635,1002,641,38,559,552,45,47,943,193,1132]),
  (scl [-32,-138,13,-71,-6],[1055,1243,866,39,351,43,173,1202,38]),
  (scl [-138,13,30,31,-71,-6],[1238,1055,836,1002,550,944,1243,866,39,1244,42,169,214,38,43,325]),
  (scl [-14,-135,35,-132,-71],[870,325,871,872,43,46,215]),
  (scl [-34,46,138,50,49,47,-74,-73,-71],[1055,1085,45,893,599,22]),
  (scl [-13,38,-71,-6],[1055,1243,866,572,39,1238,836,851,562,563,239,835,709,2,7,20,896,598,637,636,1021,638,744,43,48,46,221]),
  (scl [-30,-6,-34,-71],[1055,1238,836,238,261,840,851,540,561,1015,8]),
  (scl [-6,-34,13,-71],[349,860,1084,1002,1055,1238,261,540,840,1249,570,1245,560,1247,983,894]),
  (scl [-10,6,-131,-34,-71],[229,1180,1070,918,247,39,593,592,591,1055,296,330,580,602,1009,1010,868,600,722,36,49,65,66,605,1110,41,360,444,603,683,40]),
  (scl [-25,10,6,-131,-132,9],[230,229,323,366,37,36,50]),
  (scl [-129,10,-131,-132,32,31,-71],[230,50,67,37,326,541,42]),
  (scl [-34,13,-71],[229,247,325,349,351,591,592,593,39,38,1250,1070,918,1251,1252,1253,36,358,365,589,590,811,1179,114,112,113,42,283,364,1194,40,359])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [130,10,-141,-131,6,33,-15,32],[230,229,232,1179,37,36,326,76,1132]),
  (scl [-130,-141,-131,6,33,-15,32],[229,232,52,125,36,1132,811]),
  (scl [-35,13,-71],[229,1002,1055,277,357,866,581,864,232,1243,38,1147,1070,918,1256,1179,1255,36,602,722,710,292,73,76,361,1132,618,40,863,1073,370,371,14]),
  (scl [-131,-129,21,-136,-71],[1055,68,80,39,933,936,411,533,48]),
  (scl [-129,21,13,-71],[1254,1257,43,1078,1258,38,233,871,872,39,46,94]),
  (scl [-14,6,13,-71],[229,1070,918,1259,1254,1257,43,1078,233,309,871,872,39,36,46,1179,144]),
  (scl [130,129,6],[229,230,1179,36,300,348,37]),
  (scl [6,13,-71],[1254,1257,43,1055,1070,918,1259,1260,38,1261,115,131,39,933,936,411,533,48]),
  (scl [-131,13,-71],[1262,1238,1002,1055,836,550,944,1243,39,261,840,851,572,540,1254,1257,43,1078,168,176,174,1234,46,1017,1018,42,561,21,1020]),
  (scl [13,-71],[1055,1002,1254,1257,43,1262,1238,1243,836,39,550,944,1263,38,305,329,1202,1246,42]),
  (scl [-6,-71],[1264,1055,1238,261,1243,540,572,1248,836,840,39,866,898,616,239,835,43,1133,2,7,20,637,636,1021,638,48,46,221]),
  (scl [-33,-10,139,133,-71],[1265,722,602,1070,918,1264,1055,364,944,290,884,603,683,40,948,949,950,5,13,26,1054,733,1020,1078,46]),
  (scl [-132,-136,-71],[229,230,1265,1070,918,1264,388,545,36,631,264,234,96,90,84,94,56,37,602,722,1266,42,1018,1019,810,688,46,535,694,534,1063,1062,952,48,40,708]),
  (scl [-136,-71],[229,230,1265,1070,918,1264,388,545,36,234,1055,1267,39,933,936,411,533,528,48,810,279,62,103,364,37,602,722,688,944,290,40,884,948,949,950,951,5]),
  (scl [-16,-10,-15,-71],[1264,528,279,944,884,1055,948,949,950,951,5]),
  (scl [-10,-15,-71],[229,1264,528,279,859,559,548,530,695,364,1268,247,43,542,810,936,1265,1070,918,533,933,1055,411,48,927,388,545,36,934,602,722,944,290,884,916,946,947,917,1269,40,463,104,47]),
  (scl [-15,-71],[229,230,1180,1268,1265,1070,918,1264,388,545,36,234,1055,247,933,936,411,557,533,528,912,43,48,859,345,543,810,279,920,542,559,364,548,1270,842,485,37,915,532,59,60,1194,41,468,407,40,467,954,953,49]),
  (scl [10,-71],[229,230,1264,1268,1055,1271,866,43,737,736,592,591,349,39,1265,1070,918,388,545,36,631,264,234,842,37,915,55,53,54,527,42,283,364,1194,41,468,407,40,1073,1074,1072,27,599]),
  (scl [-71],[229,1180,1055,1264,264,388,545,631,1265,36,1268,1271,39,866,43,349,591,592,1272,330,580,1009,1010,868,600,49,1110,751,41,884,87,944,42]),
  (scl [-72],[1273,1071]),
  (scl [-34,31,-16,-10,-13,-132],[1274,1273,229,1180,388,545,235,36,621,456,330,941,264,351,591,592,1009,1010,605,609,42,49,87,612,41,422]),
  (scl [-135,34,-129,-132],[1273,91,90,1190,43]),
  (scl [-29,57,140,-32,-16,22,-10,-13],[469,1086,919,934,922,422,439,440,1049,47]),
  (scl [31,-16,22,-10,-13,-132],[1274,1273,229,388,545,235,36,621,456,330,941,264,1275,1078,1276,42,277,1017,43,94,95,46,694,344,88,1277,425,41,964,1053]),
  (scl [-136,52,51,26,27,-47,-129,28,25,24,-132],[88,94,41,46,825]),
  (scl [-16,22,-10,-13,-132],[229,1273,621,456,330,545,934,388,235,919,36,1278,859,345,349,543,1018,1019,556,604,416,952,1279,43,1190,99,98,89,41,922,422,439,440,1057,1058,1056,47,48,441]),
  (scl [-31,-129,-23,25,-10,-132],[1273,324,621,330,345,543,1018,1019,1062,41,46,89]),
  (scl [-134,31,-129,-13,-132],[1274,1273,941,264,87,88,89,42,1190,351,43])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-27,31,-129,-13,-132],[1274,941,264,344,592,42,1276]),
  (scl [-129,-23,-10,-13,-132],[1273,324,621,456,330,1281,1282,1283,41,591,1052,544,1077,685,43,46,94]),
  (scl [-139,34,-134,-6,-10,-13,-132],[211,213,209,43,1146]),
  (scl [34,31,-134,-93,-6,-10,-13,-132],[1274,1273,941,264,1078,1285,1190,43,208,42,1017,1045,46]),
  (scl [-34,-134,65,-6,-10,-13,-132],[1143,1170,210]),
  (scl [-23,19,-10,-13,-132],[1273,229,621,456,330,545,388,324,1284,36,401,976,977,1046,675,907,676,32,572,1047,41,1287,1078,1285,1286,1018,1062,46]),
  (scl [-20,-10,-13,-132],[1274,1273,621,456,330,941,264,313,322,357,736,810,826,43,42,140,90,208,1261,41,304]),
  (scl [-6,133,23,19,18,21,17,20,-10,-13],[235,679,40,964,1003]),
  (scl [-27,-129,-13,-132],[345,1283]),
  (scl [-29,-22,6,-10,-13],[422,921,926]),
  (scl [-26,81,-129,-10,-13,-132],[591,544,1053,1077,685,43,46,94]),
  (scl [-134,-129,-13,-132],[1273,88,89,1282,1190,349,43]),
  (scl [-132,-130,-129,-13],[1274,1273,941,264,55,56,57,1190,43,349,351,42]),
  (scl [-130,6,-13],[1274,229,1273,388,545,36,941,264,1295,39,247,933,936,294,927,43,952,62,61,48,1132,928,958,964]),
  (scl [-27,6,-13],[1274,229,230,234,1296,37,388,545,36,941,264,313,344,345,586,592,1291,42,43,39,102,107,933,936,927,952,938,940,48,935,1064,1065,1066,726,40]),
  (scl [-21,-15,-29,-10,-13],[422,922,929,932,930,931,18]),
  (scl [-15,-29,6,-13],[229,230,1273,234,1296,37,422,431,926,1292,922,324,388,545,36,247,933,936,294,927,418,483,966,928,553,43,48,103,109,1277,1298,726,40]),
  (scl [-133,-132,-129,-13],[1274,1273,941,264,83,84,85,1190,43,349,351,42]),
  (scl [-19,-132,6,-13],[1274,229,230,234,1296,37,388,545,36,941,264,687,688,737,42,1276]),
  (scl [-31,-21,-82,-10,-13],[1180,1059,705,701,1060,1061,49]),
  (scl [34,-21,-29,6,-13],[1274,229,230,234,1296,37,422,1302,1299,39,388,545,36,941,264,1078,1276,42,277,1017,681,1051,1050,43,555,96,94,952,46,48,535]),
  (scl [-21,-29,6,-13],[1274,229,230,1299,39,234,1296,37,1292,422,440,922,439,438,388,545,36,941,934,264,932,1302,1303,351,594,898,909,614,615,42,555,92,91,47,46,1011,744]),
  (scl [-29,6,-13],[229,230,234,1296,37,388,545,36,324,422,1292,431,1299,39,1289,1280,1300,1301,1304,726,40]),
  (scl [-26,6,-13],[229,230,234,1296,37,1305,425,964,388,545,36,939,1293,923,39]),
  (scl [-134,6,-13],[1274,229,230,1273,1305,234,1296,37,388,545,36,941,264,1294,39,247,294,426,43,1132,106]),
  (scl [6,-13],[230,1273,234,1296,37,330,1297,1305,1306,1307,456,621,41]),
  (scl [-15,-27,-13],[1308,401,1238,937,902,903,905,906,398,19]),
  (scl [-27,-13],[1274,1308,1238,941,264,344,345,401,586,592,1044,42,900,1043,901,43,1309,39,572,215,216,46,48,535])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-26,82,-13],[1273,1308,1238,274,854,964,240,257,321,322,591,544,1053,1077,685,908,43,46,39,206,1288,1290]),
  (scl [65,-132,29,-13],[1274,1273,1308,1238,1289,621,330,456,1310,425,1311,41,274,240,257,941,264,1287,1285,1190,43,212,203,208,1233,42,1286,687,977,1290]),
  (scl [-132,29,-13],[1274,1273,1308,1238,621,330,456,1310,425,1311,41,941,264,1312,572,247,294,426,1132,43,208]),
  (scl [-20,-15,-10,-13,-6],[971,972,973,974,975,494,34]),
  (scl [19,29,-13],[1274,1273,1308,1238,1313,39,1314,247,294,43,621,330,456,1310,425,1311,41,941,426,264,1132,225,274,240,257,907,1290,977]),
  (scl [-19,-15,-13,-10,-6],[902,903,904,905,906,398,19]),
  (scl [29,-13],[1308,1238,1313,39,1315,1316]),
  (scl [-63,-82,-10,-6],[1180,1037,657,658,659,1038,49]),
  (scl [-13],[1274,264,941,1308,1238,400,851,1317,922,422,985,440,678,679,1032,6,15,28,853,1036,1054,1040,1008,1013,39,572,42,43,1078,215,216,46,663,661,48,1318]),
  (scl [-50],[1319,1002]),
  (scl [-136,-135,-18,-132,52,-6,-10],[1319,168,215,38,871,1042,46]),
  (scl [-31,-136,29,27,-132,-82,-6,-10],[1273,1319,1032,1033,985,621,330,305,543,1040,38,16,164,987,41,882]),
  (scl [-53,141,65,63,-82,-6],[535,665,48]),
  (scl [-131,-136,15,52,63,-82,-6],[572,39,176,174,1323,46,663,661,48]),
  (scl [-139,-14,-136,-132,-6,-10],[1274,1273,621,1108,939,1087,329,305,240,257,235,330,206,211,215,42,283,364,368,346,343,306,41,40,683]),
  (scl [-14,-136,15,-82,-6,-10],[1274,572,39,1318,305,870,871,329,1087,1325,46,663,1107,661,48,42,216]),
  (scl [-136,15,-82,-6,-10],[1319,572,39,1318,1326,38,176,1324,662,664,48]),
  (scl [-30,134,27,26,-10],[1273,621,330,363,369,41]),
  (scl [-52,-131,15,-6,-10],[1273,1319,1320,572,39,240,838,621,330,1016,1019,1078,629,664,860,591,592,1084,1083,48,171,166,179,1328,42,283,582,584,41,45,1012]),
  (scl [-34,-33,47,141,-131,-132,-10],[1319,1320,229,1273,944,884,943,584,582,300,296,1084,1012,45,69,36,240,838,572,910,911,1083,48]),
  (scl [-138,34,-131,-132],[1273,173,178,43,1190]),
  (scl [-35,-33,-131,-132,-10],[229,1273,944,884,683,603,290,364,300,296,1190,163,70,36,235,257,240,40,1005,1003,1004,1006,1034,293,29,987]),
  (scl [-33,47,141,-131,-132,-10],[229,1273,300,296,364,943,944,290,884,603,683,1330,1332,43,68,162,36,235,257,240,1327,40,1034,1005]),
  (scl [-25,22,17,21,16,133],[360,444,603,683,40]),
  (scl [-23,27,-136,34,33,-131,-132,-10],[1320,1273,229,162,296,300,68,36,235,257,240,164,621,1331,168,1163,1327,964,1003,1334,330,324,362,41,543,1052,1187]),
  (scl [-20,27,25,-6,134],[322,304,1219]),
  (scl [31,34,-18,33,-136,-131,-132],[1320,68,115,1261,1121,1120,356,168,173,860,1187,42,824,996,45]),
  (scl [-31,-18,52,-10,139],[1018,1063,46])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-18,33,-136,-131,-132],[1273,1320,68,115,1261,1238,164,621,168,173,1163,1329,174,356,1338,42,1337,351]),
  (scl [19,25,-136,-131,-132],[1273,1320,68,115,1261,1238,884,944,1339,164,621,168,173,1163,1327,964,1003,330,240,257,235,162,401,1336,40,324,1335,41,591]),
  (scl [25,-136,-131,-132],[68,115,1261,1238,168,884,944,1340,236,303,317,42]),
  (scl [-136,-131,-132],[1320,1273,68,115,168,162,1261,235,1238,257,240,1341,369,603,1334,401,1003,1007,964,1322,1327,426,538,1132]),
  (scl [-32,136],[277,351,43]),
  (scl [-135,-10,-131,-132],[229,1273,300,296,1342,170,67,171,1190,36,43,240,838,247,910,911,1083,572,48]),
  (scl [-135,-131,-132],[1342,67,114,1344,1261,1217]),
  (scl [10,-30,-131,-132],[230,1273,229,811,326,1342,1217,37,118,50,1190,36,43,593]),
  (scl [-129,-30,-131,-132],[1273,1346,585,1342,70,66,1190,1328,43,592]),
  (scl [-30,-131,-132],[229,1273,1342,585,811,1346,300,1347,36,240,838,303,401,1328,165,166,1190,43,247,910,911,1083,572,48]),
  (scl [-31,136],[1319,280,349,43]),
  (scl [-35,-131,-132],[1273,1342,1343,1348,1345,1349,42,1190,1332,70,118,1217,1261]),
  (scl [129,10,-131,-132],[1319,229,1320,1342,1350,43,593,1217,1252,884,842,1084,591,325,1343,1348,1345,1349,42,584,582,368,364,283,860,1261,36,113,112,116,117,358,359,365,589,590,1194,45,40,834,367,41,526,529,595,794,1109,1111,1112,44]),
  (scl [10,-131,-132],[1319,230,1320,1342,1350,43,1084,593,591,1343,1348,1345,1349,42,584,582,368,283,860,1217,1252,1351,66,50,69,37,45,311,881,41]),
  (scl [-131,-132],[1320,1319,1342,1343,1345,1348,1349,860,42,582,584,1350,43,1084,1352,944,1333,884,179,1012,45]),
  (scl [-141,-10,-33,-132],[1319,229,1273,1353,38,944,884,684,683,603,290,296,870,871,1107,46,364,309,99,207,36,235,257,240,40]),
  (scl [-16,140,-35,-10,-33,-14],[878,339,944,884,947,946,446,721,861,862,712,713,47]),
  (scl [-21,-99,-83,141,-25,-10,-14],[1180,718,714,720,715,716,717,719,48,49,711]),
  (scl [-35,-10,-33,-132],[1319,229,1354,1353,38,944,884,684,683,603,290,296,870,871,1107,46,364,309,339,878,1154,36,98,85,1355,1356,726,40]),
  (scl [-10,-33,-132],[1319,229,1353,38,870,871,1107,46,325,309,296,1357,43,1325,94,36]),
  (scl [-136,-33,-132],[1319,1358,1238,1353,38,870,871,1107,46,144,94,1261]),
  (scl [-21,134,26,-8,100,-33],[366,368,283,367,595,41]),
  (scl [129,-33,-132],[1319,229,1353,38,325,1359,43,339,787,357,1358,1238,870,871,1107,46,368,364,283,309,36,1261,358,359,365,366,587,138,134,1194,1360,40,315,320,41]),
  (scl [-16,-11,140,-35,-33,-14],[338,878,339,446,1098,1099,1097,861,862,712,713,47]),
  (scl [-33,-132],[1319,230,1353,38,871,325,870,364,1107,46,1358,1359,43,357,339,878,1361,98,57,85,99,37,338,829,321,1095,319,1094,1093,789,1096,1362,40,828,1106,1100,48]),
  (scl [-35,-132],[1274,1319,1273,1353,38,325,1087,329,305,1363,42,1276,357,586,1190,205,209,141,1261,235,1238,257,240,355,330,621,723,573,1334,40,324,686,41]),
  (scl [-132],[1274,1319,1273,1353,38,233,305,870,325,871,329,1087,1363,42,1276,1364,43,215,204,1221,208,46,1261,235,1238,257,240,1327,1321,330,621,1048,1043,964,1108,401,1003,939,1336,41,40,324]),
  (scl [15],[1365,39])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-9],[1366,232]),
  (scl [-14],[1366,233]),
  (scl [-34],[1366,247]),
  (scl [-48],[1366,891]),
  (scl [-64],[1366,933]),
  (scl [-63],[1366,936]),
  (scl [-51],[1366,682]),
  (scl [-35],[1366,1273,294]),
  (scl [131],[1368,1319,38]),
  (scl [-52],[1369,1078]),
  (scl [136],[1374,1369,43]),
  (scl [18,22,133,19,-6],[1273,1375,1377,1366,1238,257,235,240,1334,884,944,279,401,621,330,270,855,939,920,41,188,42,362,648,40]),
  (scl [-60,-18,-10,-6],[1366,1024,1025,1026,1027,1028,1029,33]),
  (scl [22,133,19,-6],[1319,1273,1320,1370,1375,1377,1366,552,571,1238,240,257,641,235,1334,884,944,279,860,1378,356,1120,1121,856,923,755,45,196,191,42,1086,956,955,957,47,1379]),
  (scl [-30,-22,-6],[1366,1238,1004,293,1003,964,1031,1030,30]),
  (scl [-33,-22,-6],[1366,1238,1004,293,1003,964,538,944,1040,987,16]),
  (scl [-22,27,-6],[1273,1320,1375,1377,1366,1238,621,330,1007,426,923,939,1381,1382,279,1132,860,188,945,41]),
  (scl [-133,-6],[1319,1273,1377,1375,1371,1372,1320,1366,1238,621,552,571,960,641,187,183,184,185,186,48,1163,1116,885,538,873,887,944,47,1034,985,1033,1032,1040,987,16]),
  (scl [19,-6],[1384,401,1380,1383]),
  (scl [-19,-10,-6],[1377,1375,1370,1320,1366,236,289,303,317,899,1022,1023,860,42,45,191]),
  (scl [-6],[1238,1385,1386]),
  (scl [33,129],[229,1367,1387,1375,1366,1377,1319,1274,1261,124,36,811,279,1132,860,1218]),
  (scl [129],[1367,229,1387,1371,1372,1366,1377,1375,1376,1373,1320,36,1261,358,359,365,366,122,121,131,1388,283,364,368,538,284,1194,810,809,48,1065,129,40,46,596]),
  (scl [-135],[1389,1377,1375,75]),
  (scl [-138],[1389,1377,1375,77]),
  (scl [-140],[1389,1377,1375,79]),
  (scl [-139],[1389,1375,1377,78]),
  (scl [-130],[1389,1375,1377,51])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-133],[1389,1377,1375,72]),
  (scl [-134],[1389,1377,1375,74]),
  (scl [-141],[1389,1375,1377,80]),
  (scl [53],[1393,1373,1376,46]),
  (scl [-19,-33],[1366,1396,284,368,283,510,511,603,41]),
  (scl [25,28,-33],[1366,1396,230,1394,284,368,283,884,41,944,311,37]),
  (scl [21,16,22,-25,-33],[1366,1394,230,1395,323,37,444,1399,538,810,364,726,40]),
  (scl [-21,-10,28],[1366,1371,1397,1372,1065,725,48]),
  (scl [-16],[1366,1371,1397,1372,724,1064,48]),
  (scl [-65,-10,-22],[1387,1366,1067,1068,964,925]),
  (scl [-22,-10],[1372,1397,1371,1366,1066,48,1404]),
  (scl [28,-33],[1403,1394,230,1400,323,37,1402,1401,1405]),
  (scl [-33],[1366,1398,1274,230,1394,1371,1397,1372,1395,1403,1392,364,538,530,810,1399,1406,316,1014,37,1113,48,1114,801,802,805,1116,1117,1115,799,40,47,1105]),
  (scl [-31],[1407,1366,279]),
  (scl [-11],[1408,1398,1390,1391,1370,1192]),
  (scl [10],[1409,1394,230,37]),
  (scl [-28],[1410,1273,621]),
  ([],[1411,1410,1407,1396,1391,1390,1366,1320,1163])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC2 : conflictTableC2.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC3 : conflictTableC3.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC4 : conflictTableC4.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC5 : conflictTableC5.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC6 : conflictTableC6.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC7 : conflictTableC7.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC8 : conflictTableC8.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC9 : conflictTableC9.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC10 : conflictTableC10.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC11 : conflictTableC11.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC12 : conflictTableC12.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC13 : conflictTableC13.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC14 : conflictTableC14.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC15 : conflictTableC15.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC16 : conflictTableC16.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC17 : conflictTableC17.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC18 : conflictTableC18.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC19 : conflictTableC19.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC20 : conflictTableC20.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC21 : conflictTableC21.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC22 : conflictTableC22.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC23 : conflictTableC23.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC24 : conflictTableC24.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC25 : conflictTableC25.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC26 : conflictTableC26.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC27 : conflictTableC27.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC28 : conflictTableC28.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC29 : conflictTableC29.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC30 : conflictTableC30.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC31 : conflictTableC31.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC32 : conflictTableC32.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC33 : conflictTableC33.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC34 : conflictTableC34.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC35 : conflictTableC35.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC36 : conflictTableC36.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC37 : conflictTableC37.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 127 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC2 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC3 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC4 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC5 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC6 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC7 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC8 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC9 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC10 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC11 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC12 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC13 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC14 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC15 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC16 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC17 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC18 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC19 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC20 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC21 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC22 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC23 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC24 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC25 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC26 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC27 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC28 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC29 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC30 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC31 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC32 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC33 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC34 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC35 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC36 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC37 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
theorem noModel (x : Row 7) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 127 x b) c) : False :=
  no_model rows 127 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K8L100
namespace FLTrial.K8L100
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 8) rows 127 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,3,4,5,6,7] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨74,-1⟩,⟨75,-1⟩,⟨76,-1⟩],
  .ray [0,1,2,3,4,5,6,8] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨74,-1⟩,⟨75,-1⟩,⟨77,-1⟩],
  .ray [0,1,2,3,4,5,7,8] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨74,-1⟩,⟨78,-1⟩,⟨77,-1⟩],
  .ray [0,1,2,3,4,6,7,8] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨79,-1⟩,⟨78,-1⟩,⟨77,-1⟩],
  .ray [0,1,2,3,5,6,7,8] [⟨71,-1⟩,⟨72,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨78,-1⟩,⟨77,-1⟩],
  .ray [0,1,3,4,5,6,7,8] [⟨82,-1⟩,⟨81,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨78,-1⟩,⟨77,-1⟩],
  .ray [0,1,2,3,4,5,6,9] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨74,-1⟩,⟨75,-1⟩,⟨89,-1⟩],
  .ray [0,1,2,3,4,5,7,9] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨74,-1⟩,⟨78,-1⟩,⟨89,-1⟩],
  .ray [0,1,2,3,4,5,8,9] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨74,-1⟩,⟨90,-1⟩,⟨89,-1⟩],
  .ray [0,1,2,3,4,6,7,9] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨79,-1⟩,⟨78,-1⟩,⟨89,-1⟩],
  .ray [0,1,2,3,4,6,8,9] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨79,-1⟩,⟨90,-1⟩,⟨89,-1⟩],
  .ray [0,1,2,3,4,7,8,9] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨91,-1⟩,⟨90,-1⟩,⟨89,-1⟩],
  .ray [0,1,2,3,5,6,7,9] [⟨71,-1⟩,⟨72,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨78,-1⟩,⟨89,-1⟩],
  .ray [0,1,2,3,5,6,8,9] [⟨71,-1⟩,⟨72,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨90,-1⟩,⟨89,-1⟩],
  .ray [0,1,3,4,5,6,7,9] [⟨82,-1⟩,⟨81,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨78,-1⟩,⟨89,-1⟩],
  .ray [0,1,3,4,5,6,8,9] [⟨82,-1⟩,⟨81,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨90,-1⟩,⟨89,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .ray [0,1,3,4,5,7,8,9] [⟨82,-1⟩,⟨81,-1⟩,⟨80,-1⟩,⟨91,-1⟩,⟨90,-1⟩,⟨89,-1⟩],
  .ray [0,1,3,4,6,7,8,9] [⟨82,-1⟩,⟨81,-1⟩,⟨93,-1⟩,⟨91,-1⟩,⟨90,-1⟩,⟨89,-1⟩],
  .ray [0,1,4,5,6,7,8,9] [⟨94,-1⟩,⟨92,-1⟩,⟨93,-1⟩,⟨91,-1⟩,⟨90,-1⟩,⟨89,-1⟩],
  .ray [0,1,2,3,4,5,6,10] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨74,-1⟩,⟨75,-1⟩,⟨106,-1⟩],
  .ray [0,1,2,3,4,5,7,10] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨74,-1⟩,⟨78,-1⟩,⟨106,-1⟩],
  .ray [0,1,2,3,4,5,8,10] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨74,-1⟩,⟨90,-1⟩,⟨106,-1⟩],
  .ray [0,1,2,3,4,5,9,10] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨74,-1⟩,⟨107,-1⟩,⟨106,-1⟩],
  .ray [0,1,2,3,4,6,7,10] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨79,-1⟩,⟨78,-1⟩,⟨106,-1⟩],
  .ray [0,1,2,3,4,6,8,10] [⟨71,-1⟩,⟨72,-1⟩,⟨73,-1⟩,⟨79,-1⟩,⟨90,-1⟩,⟨106,-1⟩],
  .ray [0,1,2,3,5,6,7,10] [⟨71,-1⟩,⟨72,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨78,-1⟩,⟨106,-1⟩],
  .ray [0,1,2,3,5,7,8,10] [⟨71,-1⟩,⟨72,-1⟩,⟨80,-1⟩,⟨91,-1⟩,⟨90,-1⟩,⟨106,-1⟩],
  .ray [0,1,3,4,5,6,7,10] [⟨82,-1⟩,⟨81,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨78,-1⟩,⟨106,-1⟩],
  .ray [0,1,3,4,5,6,8,10] [⟨82,-1⟩,⟨81,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨90,-1⟩,⟨106,-1⟩],
  .ray [0,1,3,4,5,6,9,10] [⟨82,-1⟩,⟨81,-1⟩,⟨80,-1⟩,⟨79,-1⟩,⟨107,-1⟩,⟨106,-1⟩],
  .ray [0,1,3,4,5,7,8,10] [⟨82,-1⟩,⟨81,-1⟩,⟨80,-1⟩,⟨91,-1⟩,⟨90,-1⟩,⟨106,-1⟩],
  .ray [0,1,4,5,6,7,8,10] [⟨94,-1⟩,⟨92,-1⟩,⟨93,-1⟩,⟨91,-1⟩,⟨90,-1⟩,⟨106,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .ray [0,1,4,5,6,7,9,10] [⟨94,-1⟩,⟨92,-1⟩,⟨93,-1⟩,⟨91,-1⟩,⟨107,-1⟩,⟨106,-1⟩],
  .ray [0,1,5,6,7,8,9,10] [⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨107,-1⟩,⟨106,-1⟩],
  .ray [0,2,3,5,7,8,9,10] [⟨83,-1⟩,⟨99,-1⟩,⟨114,-1⟩,⟨115,-2⟩,⟨113,-1⟩,⟨112,-2⟩],
  .fresh 1 [⟨6,1⟩,⟨7,1⟩,⟨8,1⟩,⟨9,1⟩],
  .fresh 2 [⟨10,1⟩,⟨11,1⟩,⟨12,1⟩],
  .fresh 3 [⟨13,1⟩,⟨14,1⟩],
  .fresh 4 [⟨15,1⟩],
  .fresh 5 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩,⟨19,1⟩,⟨20,-1⟩,⟨21,-1⟩,⟨22,-1⟩,⟨23,-1⟩],
  .fresh 6 [⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩],
  .fresh 7 [⟨30,1⟩,⟨31,1⟩,⟨32,-1⟩,⟨33,-1⟩],
  .fresh 8 [⟨34,1⟩,⟨35,-1⟩],
  .fresh 9 [⟨36,1⟩,⟨37,1⟩,⟨38,1⟩,⟨39,-1⟩,⟨40,-1⟩,⟨41,-1⟩,⟨42,-1⟩,⟨43,-1⟩,⟨44,-1⟩],
  .fresh 10 [⟨45,1⟩,⟨46,1⟩,⟨47,-1⟩,⟨48,-1⟩,⟨49,-1⟩,⟨50,-1⟩],
  .fresh 11 [⟨51,1⟩,⟨52,-1⟩,⟨53,-1⟩],
  .fresh 12 [⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩],
  .fresh 13 [⟨62,1⟩,⟨63,-1⟩,⟨64,-1⟩,⟨65,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .fresh 14 [⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩],
  .capacity [1,2,3,4],
  .capacity [1,2,3,8],
  .capacity [1,2,3,13],
  .capacity [1,2,4,5],
  .capacity [1,2,4,6],
  .capacity [1,2,4,7],
  .capacity [1,2,4,8],
  .capacity [1,2,4,11],
  .capacity [1,2,4,14],
  .capacity [1,2,5,13],
  .capacity [1,2,6,13],
  .capacity [1,2,7,8],
  .capacity [1,2,8,13],
  .capacity [1,2,8,14],
  .capacity [1,2,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [1,3,4,5],
  .capacity [1,3,4,6],
  .capacity [1,3,4,7],
  .capacity [1,3,4,8],
  .capacity [1,3,4,10],
  .capacity [1,3,4,11],
  .capacity [1,3,4,14],
  .capacity [1,3,5,8],
  .capacity [1,3,5,13],
  .capacity [1,3,6,8],
  .capacity [1,3,7,8],
  .capacity [1,3,7,13],
  .capacity [1,3,8,10],
  .capacity [1,3,8,11],
  .capacity [1,3,8,12],
  .capacity [1,3,8,13]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [1,3,8,14],
  .capacity [1,3,13,14],
  .capacity [1,4,5,7],
  .capacity [1,4,5,8],
  .capacity [1,4,5,11],
  .capacity [1,4,5,14],
  .capacity [1,4,6,7],
  .capacity [1,4,6,8],
  .capacity [1,4,6,11],
  .capacity [1,4,7,8],
  .capacity [1,4,7,11],
  .capacity [1,4,7,12],
  .capacity [1,4,7,14],
  .capacity [1,4,8,11],
  .capacity [1,4,8,12],
  .capacity [1,4,8,13]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,4,8,14],
  .capacity [1,4,11,12],
  .capacity [1,4,11,13],
  .capacity [1,4,11,14],
  .capacity [1,4,13,14],
  .capacity [1,5,7,8],
  .capacity [1,5,8,13],
  .capacity [1,5,12,13],
  .capacity [1,5,13,14],
  .capacity [1,6,7,8],
  .capacity [1,7,8,13],
  .capacity [1,7,8,14],
  .capacity [1,8,12,13],
  .capacity [1,8,13,14],
  .capacity [1,11,13,14],
  .capacity [2,3,4,5]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [2,3,4,6],
  .capacity [2,3,4,7],
  .capacity [2,3,4,8],
  .capacity [2,3,4,9],
  .capacity [2,3,4,10],
  .capacity [2,3,4,11],
  .capacity [2,3,4,13],
  .capacity [2,3,4,14],
  .capacity [2,3,5,8],
  .capacity [2,3,6,8],
  .capacity [2,3,6,14],
  .capacity [2,3,7,8],
  .capacity [2,3,7,13],
  .capacity [2,3,7,14],
  .capacity [2,3,8,9],
  .capacity [2,3,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [2,3,8,11],
  .capacity [2,3,8,12],
  .capacity [2,3,8,13],
  .capacity [2,3,8,14],
  .capacity [2,3,13,14],
  .capacity [2,4,5,11],
  .capacity [2,4,6,7],
  .capacity [2,4,6,8],
  .capacity [2,4,6,9],
  .capacity [2,4,6,11],
  .capacity [2,4,6,14],
  .capacity [2,4,7,8],
  .capacity [2,4,7,11],
  .capacity [2,4,7,13],
  .capacity [2,4,7,14],
  .capacity [2,4,8,11]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [2,4,8,13],
  .capacity [2,4,8,14],
  .capacity [2,4,11,13],
  .capacity [2,4,11,14],
  .capacity [2,4,13,14],
  .capacity [2,5,6,8],
  .capacity [2,5,7,8],
  .capacity [2,5,8,14],
  .capacity [2,6,7,8],
  .capacity [2,6,8,14],
  .capacity [2,6,9,14],
  .capacity [2,6,13,14],
  .capacity [2,7,8,9],
  .capacity [2,7,8,14],
  .capacity [2,8,11,14],
  .capacity [2,8,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [2,11,13,14],
  .capacity [3,4,5,8],
  .capacity [3,4,5,11],
  .capacity [3,4,6,8],
  .capacity [3,4,6,11],
  .capacity [3,4,6,13],
  .capacity [3,4,6,14],
  .capacity [3,4,7,8],
  .capacity [3,4,7,10],
  .capacity [3,4,7,11],
  .capacity [3,4,7,13],
  .capacity [3,4,7,14],
  .capacity [3,4,8,10],
  .capacity [3,4,8,11],
  .capacity [3,4,8,12],
  .capacity [3,4,8,13]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [3,4,8,14],
  .capacity [3,4,10,11],
  .capacity [3,4,10,13],
  .capacity [3,4,11,13],
  .capacity [3,4,11,14],
  .capacity [3,4,13,14],
  .capacity [3,5,6,8],
  .capacity [3,5,7,8],
  .capacity [3,5,8,10],
  .capacity [3,5,8,12],
  .capacity [3,5,8,13],
  .capacity [3,6,7,8],
  .capacity [3,6,8,10],
  .capacity [3,6,8,14],
  .capacity [3,7,8,10],
  .capacity [3,7,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [3,7,10,12],
  .capacity [3,7,10,14],
  .capacity [3,7,13,14],
  .capacity [3,8,10,12],
  .capacity [3,8,10,14],
  .capacity [3,8,11,14],
  .capacity [3,8,12,13],
  .capacity [3,8,12,14],
  .capacity [3,8,13,14],
  .capacity [3,11,13,14],
  .capacity [4,5,6,8],
  .capacity [4,5,7,8],
  .capacity [4,5,7,11],
  .capacity [4,5,8,11],
  .capacity [4,5,11,13],
  .capacity [4,6,7,8]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [4,6,7,11],
  .capacity [4,6,7,13],
  .capacity [4,6,8,11],
  .capacity [4,6,8,13],
  .capacity [4,6,11,13],
  .capacity [4,7,8,10],
  .capacity [4,7,8,11],
  .capacity [4,7,8,13],
  .capacity [4,7,8,14],
  .capacity [4,7,11,13],
  .capacity [4,7,11,14],
  .capacity [4,7,13,14],
  .capacity [4,8,11,13],
  .capacity [4,8,11,14],
  .capacity [4,8,13,14],
  .capacity [4,11,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [5,6,7,8],
  .capacity [6,7,8,14],
  .capacity [7,8,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 8) rows 127 s := by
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
noncomputable def units : List Lit := scl [1,-7,-12]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 127) ++ units.map (fun l => [l]) := by decide +kernel

theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 8))
    (h0 : a 0 = 0) (hg : (range 8).gcd a = 1) (hl : 14 ≤ a 7)
    (hseven : 8 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 127 (fun j => gap a j) (flagAssign a 8 127)) l) :
    17 ≤ (restrictedSumset ((range 8).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 8 127) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 127 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K8L100

namespace FLTrial.K8L110
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0],
  [1,0,-1,-1,0,0,0],
  [1,0,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0],
  [1,0,0,-1,-1,0,0],
  [1,0,0,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0],
  [1,0,0,0,-1,-1,0],
  [1,0,0,0,-1,-1,-1],
  [1,0,0,0,0,-1,0],
  [1,0,0,0,0,-1,-1],
  [1,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0],
  [1,1,0,-1,-1,0,0],
  [1,1,0,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [0,-1,0,1,0,0,0],
  [0,-1,0,1,1,0,0],
  [0,-1,0,1,1,1,0],
  [1,1,0,0,-1,0,0],
  [1,1,0,0,-1,-1,0],
  [1,1,0,0,-1,-1,-1],
  [0,-1,0,0,1,1,1],
  [0,-1,0,0,1,0,0],
  [0,-1,0,0,1,1,0],
  [1,1,0,0,0,-1,0],
  [1,1,0,0,0,-1,-1],
  [0,-1,0,0,0,1,1],
  [0,-1,0,0,0,1,0],
  [1,1,0,0,0,0,-1],
  [0,-1,0,0,0,0,1],
  [1,1,1,0,-1,0,0],
  [1,1,1,0,-1,-1,0],
  [1,1,1,0,-1,-1,-1],
  [0,-1,-1,0,1,1,1],
  [0,0,-1,0,1,1,1]
]
noncomputable def rowTableC2 : List (List Int) := [
  [0,-1,-1,0,1,0,0],
  [0,-1,-1,0,1,1,0],
  [0,0,-1,0,1,0,0],
  [0,0,-1,0,1,1,0],
  [1,1,1,0,0,-1,0],
  [1,1,1,0,0,-1,-1],
  [0,-1,-1,0,0,1,1],
  [0,0,-1,0,0,1,1],
  [0,-1,-1,0,0,1,0],
  [0,0,-1,0,0,1,0],
  [1,1,1,0,0,0,-1],
  [0,-1,-1,0,0,0,1],
  [0,0,-1,0,0,0,1],
  [1,1,1,1,0,-1,0],
  [1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,0,1,1],
  [0,0,-1,-1,0,1,1],
  [0,0,0,-1,0,1,1],
  [0,-1,-1,-1,0,1,0],
  [0,0,-1,-1,0,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,0,-1,0,1,0],
  [1,1,1,1,0,0,-1],
  [0,-1,-1,-1,0,0,1],
  [0,0,-1,-1,0,0,1],
  [0,0,0,-1,0,0,1],
  [1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,0,1],
  [0,0,0,-1,-1,0,1],
  [0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0],
  [2,-1,-1,0,0,0,0],
  [3,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1],
  [6,-1,-1,-1,-1,-1,0],
  [5,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,0,0,0]
]
noncomputable def rowTableC4 : List (List Int) := [
  [3,-1,-1,0,0,0,0],
  [2,-1,0,0,0,0,0],
  [1,-2,0,0,0,0,0],
  [1,-1,-1,0,0,0,0],
  [3,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,0,0],
  [4,-1,-1,0,0,0,0],
  [5,-1,-1,-1,0,0,0],
  [3,-1,0,0,0,0,0],
  [7,-2,-2,-2,-2,-2,-2],
  [3,-1,-1,-1,-1,-1,0],
  [5,-2,-2,-2,-2,0,0],
  [2,-1,-1,-1,0,0,0],
  [3,-2,-2,0,0,0,0],
  [1,-3,0,0,0,0,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [2,-3,-3,0,0,0,0],
  [1,-1,-1,-1,0,0,0],
  [4,-3,-3,-3,-3,0,0],
  [5,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,0],
  [4,-1,0,0,0,0,0],
  [5,-1,-1,0,0,0,0],
  [6,-1,-1,-1,0,0,0],
  [7,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,0],
  [5,-2,-2,-2,0,0,0],
  [3,-1,-1,-1,-1,0,0],
  [3,-2,0,0,0,0,0],
  [7,-3,-3,-3,-3,-3,-3],
  [2,-1,-1,-1,-1,-1,0],
  [4,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,0,0]
]
noncomputable def rowTableC6 : List (List Int) := [
  [2,-3,0,0,0,0,0],
  [1,-4,0,0,0,0,0],
  [1,-2,-2,0,0,0,0],
  [3,-4,-4,-4,0,0,0],
  [1,-1,-1,-1,-1,0,0],
  [5,-4,-4,-4,-4,-4,0],
  [3,-2,-2,-2,-2,-2,-2]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6].flatten
noncomputable def rows (i : ℕ) : Row 7 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [-83,-99,-98,-97,-96,-95],
  scl [-83,-99,-98,-97,-96,-112],
  scl [-83,-99,-98,-97,-113,-112],
  scl [-71,-72,-114,-115,-113,-112],
  scl [130,10,11,12],
  scl [131,13,14],
  scl [132,15],
  scl [133,16,17,18,19,20,21,22,23],
  scl [134,24,25,26,27,28,29],
  scl [135,30,31,32,33],
  scl [136,34,35],
  scl [137,36,37,38,39,40,41,42,43,44],
  scl [138,45,46,47,48,49,50],
  scl [139,51,52,53],
  scl [141,62,63,64,65],
  scl [142,66,67,68,69,70],
  scl [-130,-131,-132,-133],
  scl [-130,-131,-132,-134],
  scl [-130,-131,-132,-135],
  scl [-130,-131,-132,-136]
]
noncomputable def baseTableC1 : List Clause := [
  scl [-130,-131,-132,-138],
  scl [-130,-131,-132,-139],
  scl [-130,-131,-132,-142],
  scl [-130,-131,-134,-136],
  scl [-130,-131,-134,-141],
  scl [-130,-131,-135,-136],
  scl [-130,-131,-135,-141],
  scl [-130,-131,-136,-141],
  scl [-130,-131,-136,-142],
  scl [-130,-131,-141,-142],
  scl [-130,-132,-133,-135],
  scl [-130,-132,-133,-136],
  scl [-130,-132,-133,-139],
  scl [-130,-132,-134,-135],
  scl [-130,-132,-134,-136],
  scl [-130,-132,-134,-137],
  scl [-130,-132,-134,-139],
  scl [-130,-132,-134,-142],
  scl [-130,-132,-135,-136],
  scl [-130,-132,-135,-139]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-130,-132,-135,-142],
  scl [-130,-132,-136,-139],
  scl [-130,-132,-136,-142],
  scl [-130,-132,-137,-139],
  scl [-130,-132,-138,-139],
  scl [-130,-132,-139,-142],
  scl [-130,-132,-141,-142],
  scl [-130,-133,-135,-136],
  scl [-130,-134,-135,-136],
  scl [-130,-134,-136,-139],
  scl [-130,-134,-136,-141],
  scl [-130,-134,-137,-141],
  scl [-130,-134,-141,-142],
  scl [-130,-135,-136,-141],
  scl [-130,-135,-136,-142],
  scl [-130,-136,-141,-142],
  scl [-130,-139,-141,-142],
  scl [-131,-132,-133,-135],
  scl [-131,-132,-133,-136],
  scl [-131,-132,-134,-135]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-131,-132,-134,-136],
  scl [-131,-132,-134,-138],
  scl [-131,-132,-134,-139],
  scl [-131,-132,-135,-136],
  scl [-131,-132,-135,-138],
  scl [-131,-132,-135,-139],
  scl [-131,-132,-135,-142],
  scl [-131,-132,-136,-138],
  scl [-131,-132,-136,-139],
  scl [-131,-132,-136,-141],
  scl [-131,-132,-136,-142],
  scl [-131,-132,-138,-139],
  scl [-131,-132,-138,-142],
  scl [-131,-132,-139,-142],
  scl [-131,-132,-141,-142],
  scl [-131,-133,-136,-141],
  scl [-131,-134,-136,-138],
  scl [-131,-134,-136,-141],
  scl [-131,-135,-136,-138],
  scl [-131,-135,-138,-139]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-131,-135,-138,-141],
  scl [-131,-135,-141,-142],
  scl [-131,-136,-138,-142],
  scl [-131,-136,-141,-142],
  scl [-131,-139,-141,-142],
  scl [-132,-133,-135,-139],
  scl [-132,-134,-135,-136],
  scl [-132,-134,-136,-139],
  scl [-132,-134,-136,-142],
  scl [-132,-135,-136,-139],
  scl [-132,-135,-139,-142],
  scl [-132,-136,-139,-141],
  scl [-132,-136,-139,-142],
  scl [-132,-136,-141,-142],
  scl [-132,-139,-141,-142],
  scl [1],
  scl [7],
  scl [-12]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [15,14], ⟨0, 0, [(14,-1),(15,1)]⟩),
  (scl [13,11], ⟨0, 0, [(11,-1),(13,1)]⟩),
  (scl [7,10], ⟨0, 0, [(7,-1),(10,1)]⟩),
  (scl [15,34], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [43,1,-10], ⟨10, 1, [(1,1),(43,-1)]⟩),
  (scl [13,30], ⟨0, 0, [(13,-1),(30,1)]⟩),
  (scl [11,35,31], ⟨0, 0, [(11,-1),(31,1),(35,1)]⟩),
  (scl [35,32], ⟨0, 0, [(32,1),(35,-1)]⟩),
  (scl [1,31,-47], ⟨47, 1, [(1,1),(31,-1)]⟩),
  (scl [15,31,-33], ⟨33, 1, [(15,1),(31,-1)]⟩),
  (scl [35,31,-13], ⟨13, 1, [(31,1),(35,1)]⟩),
  (scl [50,1,35,-31], ⟨31, 1, [(1,1),(35,-1),(50,-1)]⟩),
  (scl [47,1,-31], ⟨31, 1, [(1,1),(47,-1)]⟩),
  (scl [7,15,35,28], ⟨0, 0, [(7,-1),(15,1),(28,-1),(35,1)]⟩),
  (scl [7,33,25], ⟨0, 0, [(7,-1),(25,1),(33,1)]⟩),
  (scl [33,29], ⟨0, 0, [(29,1),(33,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [15,33,26], ⟨0, 0, [(15,1),(26,-1),(33,-1)]⟩),
  (scl [1,15,35,33,-50], ⟨50, 1, [(1,1),(15,-1),(33,1),(35,-1)]⟩),
  (scl [15,35,-71], ⟨71, 1, [(15,1),(35,1)]⟩),
  (scl [1,15,35,-72], ⟨72, 1, [(1,1),(15,1),(35,1)]⟩),
  (scl [72,1,35,-15], ⟨15, 1, [(1,-1),(35,-1),(72,1)]⟩),
  (scl [53,72,1,34], ⟨0, 0, [(1,-1),(34,1),(53,1)]⟩),
  (scl [14,31], ⟨0, 0, [(14,-1),(31,1)]⟩),
  (scl [7,17], ⟨0, 0, [(7,-1),(17,1)]⟩),
  (scl [51,1,11,14,28], ⟨0, 0, [(1,1),(14,-2),(51,1)]⟩),
  (scl [51,1,11,26], ⟨0, 0, [(1,1),(11,-1),(26,-1),(51,1)]⟩),
  (scl [20,27], ⟨0, 0, [(20,1),(27,-1)]⟩),
  (scl [52,1,14], ⟨0, 0, [(1,1),(14,-1),(52,-1)]⟩),
  (scl [7,16], ⟨0, 0, [(7,-1),(16,1)]⟩),
  (scl [22,28], ⟨0, 0, [(22,1),(28,-1)]⟩),
  (scl [7,18,30], ⟨0, 0, [(18,-1),(30,1)]⟩),
  (scl [11,25], ⟨0, 0, [(11,-1),(25,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [23,29], ⟨0, 0, [(23,1),(29,-1)]⟩),
  (scl [7,18,29], ⟨0, 0, [(7,-1),(18,1),(29,1)]⟩),
  (scl [7,19,34], ⟨0, 0, [(19,-1),(34,1)]⟩),
  (scl [14,34], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [11,30], ⟨0, 0, [(11,-1),(30,1)]⟩),
  (scl [53,1,14], ⟨0, 0, [(1,1),(14,-1),(53,-1)]⟩),
  (scl [14,30], ⟨0, 0, [(14,-1),(30,1)]⟩),
  (scl [1,7,14,35,33,-95], ⟨95, 1, [(1,2),(7,2),(14,3),(33,1),(35,1)]⟩),
  (scl [1,11,7,14,35,-98], ⟨98, 1, [(1,1),(7,1),(11,-1),(14,1),(35,1)]⟩),
  (scl [1,11,-44], ⟨44, 1, [(1,1),(11,-1)]⟩),
  (scl [1,14,35,33,-99], ⟨99, 1, [(1,2),(14,1),(33,1),(35,1)]⟩),
  (scl [1,7,14,35,-96], ⟨96, 1, [(1,1),(7,1),(14,1),(35,1)]⟩),
  (scl [1,7,14,35,33,-97], ⟨97, 1, [(1,2),(7,2),(14,1),(33,1),(35,1)]⟩),
  (scl [11,7,33,-21], ⟨21, 1, [(7,-1),(11,1),(33,1)]⟩),
  (scl [11,35,-26], ⟨26, 1, [(11,1),(35,-1)]⟩),
  (scl [14,35,33,-83], ⟨83, 1, [(14,1),(33,1),(35,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [11,7,21,29], ⟨0, 0, [(7,-1),(11,1),(21,-1),(29,1)]⟩),
  (scl [51,1,11,14,29], ⟨0, 0, [(1,1),(14,-2),(29,1),(51,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,-1)]⟩),
  (scl [31,27], ⟨0, 0, [(27,1),(31,1)]⟩),
  (scl [1,46,26], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [7,18,32], ⟨0, 0, [(7,-1),(18,1),(32,1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,-1),(34,1)]⟩),
  (scl [34,32], ⟨0, 0, [(32,1),(34,1)]⟩),
  (scl [1,42,-25], ⟨25, 1, [(1,1),(42,-1)]⟩),
  (scl [20,35], ⟨0, 0, [(20,1),(35,-1)]⟩),
  (scl [23,28], ⟨0, 0, [(23,1),(28,-1)]⟩),
  (scl [30,29], ⟨0, 0, [(29,1),(30,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,-1)]⟩),
  (scl [30,25], ⟨0, 0, [(25,-1),(30,1)]⟩),
  (scl [7,32,26], ⟨0, 0, [(7,-1),(26,1),(32,1)]⟩),
  (scl [7,15,32,29], ⟨0, 0, [(7,-1),(15,1),(29,-1),(32,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [7,15,32,28], ⟨0, 0, [(7,-1),(15,1),(28,-1),(32,1)]⟩),
  (scl [1,62,7,15,28], ⟨0, 0, [(1,1),(7,-1),(15,-1),(62,1)]⟩),
  (scl [48,1,15], ⟨0, 0, [(1,-1),(15,1),(48,1)]⟩),
  (scl [13,1,7,71,37], ⟨0, 0, [(1,1),(7,-2),(13,-1),(37,1),(71,1)]⟩),
  (scl [13,1,71,15,39], ⟨0, 0, [(1,-1),(13,1),(15,1),(39,1),(71,-1)]⟩),
  (scl [13,1,15,40], ⟨0, 0, [(1,-1),(13,1),(40,1)]⟩),
  (scl [44,13,1], ⟨0, 0, [(1,-1),(13,1),(44,1)]⟩),
  (scl [72,62,15], ⟨0, 0, [(15,-1),(62,1)]⟩),
  (scl [15,20,29], ⟨0, 0, [(20,1),(29,-1)]⟩),
  (scl [1,15,29,-39], ⟨39, 1, [(1,1),(15,-1),(29,1)]⟩),
  (scl [1,15,22,29,-57], ⟨57, 1, [(1,1),(15,-1),(22,-1),(29,1)]⟩),
  (scl [1,15,39,-29], ⟨29, 1, [(1,-1),(15,1),(39,1)]⟩),
  (scl [13,18,28], ⟨0, 0, [(13,1),(18,-1),(28,-1)]⟩),
  (scl [13,1,57,15,-6], ⟨6, 1, [(1,-1),(13,1),(15,1),(57,1)]⟩),
  (scl [1,62,15,82], ⟨0, 0, [(15,-1),(62,1),(82,1)]⟩),
  (scl [64,1,15], ⟨0, 0, [(1,1),(15,-1),(64,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [1,63,15], ⟨0, 0, [(1,1),(15,-1),(63,-1)]⟩),
  (scl [13,1,23,27,-57], ⟨57, 1, [(1,1),(13,-1),(23,-1),(27,1)]⟩),
  (scl [1,26,-39], ⟨39, 1, [(1,1),(26,-1)]⟩),
  (scl [13,1,19,15,27,-57], ⟨57, 1, [(1,1),(13,-1),(15,-1),(19,1),(27,1)]⟩),
  (scl [13,1,33,-72], ⟨72, 1, [(1,1),(13,1),(33,1)]⟩),
  (scl [1,15,33,-47], ⟨47, 1, [(1,1),(15,-1),(33,1)]⟩),
  (scl [13,1,65,-57], ⟨57, 1, [(1,1),(13,-1),(65,1)]⟩),
  (scl [13,1,41,29], ⟨0, 0, [(29,1),(41,-1)]⟩),
  (scl [13,1,15,32,-81], ⟨81, 1, [(1,1),(13,1),(15,1),(32,1)]⟩),
  (scl [1,81,-82], ⟨82, 1, [(1,-1),(81,1)]⟩),
  (scl [13,7,21,29], ⟨0, 0, [(7,-1),(13,1),(21,-1),(29,1)]⟩),
  (scl [19,15,29], ⟨0, 0, [(15,1),(19,-1),(29,-1)]⟩),
  (scl [13,7,15,21,27], ⟨0, 0, [(7,-2),(13,1),(15,1),(21,-1),(27,1)]⟩),
  (scl [13,7,15,22,27], ⟨0, 0, [(7,-2),(13,1),(15,1),(22,-1),(27,1)]⟩),
  (scl [7,21,28,-83], ⟨83, 1, [(7,1),(21,1),(28,1)]⟩),
  (scl [13,7,33,28], ⟨0, 0, [(7,-1),(13,1),(28,-1),(33,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [7,46,15,23], ⟨0, 0, [(15,-1),(23,1),(46,1)]⟩),
  (scl [7,6], ⟨0, 0, [(6,1),(7,-1)]⟩),
  (scl [19,15,28], ⟨0, 0, [(15,1),(19,-1),(28,-1)]⟩),
  (scl [1,46,32], ⟨0, 0, [(32,1),(46,1)]⟩),
  (scl [50,1,-13], ⟨13, 1, [(1,1),(50,-1)]⟩),
  (scl [13,28,-25], ⟨25, 1, [(13,1),(28,-1)]⟩),
  (scl [13,71,15,-31], ⟨31, 1, [(13,1),(15,1),(71,-1)]⟩),
  (scl [53,63,71], ⟨0, 0, [(53,1),(63,-1)]⟩),
  (scl [64,53], ⟨0, 0, [(53,1),(64,-1)]⟩),
  (scl [53,46,33], ⟨0, 0, [(33,1),(46,1),(53,1)]⟩),
  (scl [15,33,-31], ⟨31, 1, [(15,1),(33,-1)]⟩),
  (scl [71,83], ⟨0, 0, [(71,1),(83,-1)]⟩),
  (scl [72,7,41], ⟨0, 0, [(7,-2),(41,-2),(72,1)]⟩),
  (scl [11,71,33], ⟨0, 0, [(11,-1),(33,-1),(71,1)]⟩),
  (scl [31,26], ⟨0, 0, [(26,-1),(31,1)]⟩),
  (scl [13,35,26], ⟨0, 0, [(13,1),(26,-1),(35,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [13,7,22,29], ⟨0, 0, [(7,-1),(13,1),(22,-1),(29,1)]⟩),
  (scl [11,71,-29], ⟨29, 1, [(11,-1),(71,1)]⟩),
  (scl [45,33], ⟨0, 0, [(33,1),(45,1)]⟩),
  (scl [51,35], ⟨0, 0, [(35,1),(51,1)]⟩),
  (scl [49,33], ⟨0, 0, [(33,1),(49,-1)]⟩),
  (scl [30,26], ⟨0, 0, [(26,-1),(30,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,-1)]⟩),
  (scl [52,35], ⟨0, 0, [(35,1),(52,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [51,34], ⟨0, 0, [(34,-1),(51,1)]⟩),
  (scl [7,24], ⟨0, 0, [(7,-1),(24,1)]⟩),
  (scl [7,33,-18], ⟨18, 1, [(7,1),(33,-1)]⟩),
  (scl [53,7,57,35,-26], ⟨26, 1, [(7,1),(35,-1),(53,1),(57,-1)]⟩),
  (scl [35,83,96,-95], ⟨95, 1, [(35,-2),(83,1),(96,2)]⟩),
  (scl [19,25], ⟨0, 0, [(19,-1),(25,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [1,28,25,-50], ⟨50, 1, [(1,1),(25,-1),(28,-1)]⟩),
  (scl [70,34,28], ⟨0, 0, [(28,1),(34,1),(70,1)]⟩),
  (scl [51,1,32], ⟨0, 0, [(32,1),(51,1)]⟩),
  (scl [51,1,31], ⟨0, 0, [(31,-1),(51,1)]⟩),
  (scl [52,1,31], ⟨0, 0, [(1,1),(31,-1),(52,-1)]⟩),
  (scl [1,46,14], ⟨0, 0, [(1,1),(14,-2),(46,1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,1)]⟩),
  (scl [51,15], ⟨0, 0, [(15,-1),(51,1)]⟩),
  (scl [1,71,-72], ⟨72, 1, [(1,1),(71,1)]⟩),
  (scl [53,71,35,98], ⟨0, 0, [(35,-1),(53,1),(71,2),(98,-1)]⟩),
  (scl [1,62,15,21], ⟨0, 0, [(15,-1),(62,1)]⟩),
  (scl [7,15,32,25], ⟨0, 0, [(7,-2),(15,1),(25,1),(32,1)]⟩),
  (scl [13,1,36,29], ⟨0, 0, [(29,1),(36,1)]⟩),
  (scl [13,1,40,31,29], ⟨0, 0, [(1,-1),(29,1),(31,1),(40,1)]⟩),
  (scl [1,39,31], ⟨0, 0, [(1,-1),(31,1),(39,1)]⟩),
  (scl [1,7,38,31], ⟨0, 0, [(1,1),(7,-1),(31,-1),(38,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [53,1,7,31,25], ⟨0, 0, [(1,1),(7,-1),(25,1),(31,-1),(53,-1)]⟩),
  (scl [72,1,-71], ⟨71, 1, [(1,-1),(72,1)]⟩),
  (scl [53,1,35,-71], ⟨71, 1, [(1,1),(35,1),(53,-1)]⟩),
  (scl [51,13,1,26], ⟨0, 0, [(26,-1),(51,1)]⟩),
  (scl [52,13,-46], ⟨46, 1, [(13,1),(52,-1)]⟩),
  (scl [52,1,-34], ⟨34, 1, [(1,1),(52,-1)]⟩),
  (scl [13,1,7,21,25,-97], ⟨97, 1, [(1,2),(7,3),(13,1),(21,1),(25,-1)]⟩),
  (scl [13,1,7,21,25,-113], ⟨113, 1, [(1,2),(7,3),(13,3),(21,1),(25,-1)]⟩),
  (scl [13,1,7,25,-98], ⟨98, 1, [(1,1),(7,1),(13,1),(25,-1)]⟩),
  (scl [13,1,7,21,25,-99], ⟨99, 1, [(1,2),(7,1),(13,1),(21,1),(25,-1)]⟩),
  (scl [13,1,7,21,35,25,-112], ⟨112, 1, [(1,1),(7,2),(13,2),(21,1),(25,-1),(35,-1)]⟩),
  (scl [53,13,1,71,26], ⟨0, 0, [(1,1),(13,1),(26,-1),(53,-1),(71,-1)]⟩),
  (scl [53,1,19,29], ⟨0, 0, [(1,1),(19,-1),(29,-1),(53,-1)]⟩),
  (scl [53,13,1,32,83], ⟨0, 0, [(1,1),(13,1),(32,1),(53,-1),(83,-2)]⟩),
  (scl [7,21,-28,83], ⟨28, 1, [(7,-1),(21,-1),(83,1)]⟩),
  (scl [13,7,18,-71], ⟨71, 1, [(7,1),(13,1),(18,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [7,46,20], ⟨0, 0, [(7,-1),(20,1),(46,1)]⟩),
  (scl [7,46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [47,7,19], ⟨0, 0, [(7,1),(19,-1),(47,-1)]⟩),
  (scl [13,25,-28], ⟨28, 1, [(13,1),(25,-1)]⟩),
  (scl [46,38], ⟨0, 0, [(38,-1),(46,1)]⟩),
  (scl [13,46,40,33], ⟨0, 0, [(40,1),(46,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [1,46,34,-13], ⟨13, 1, [(1,1),(34,-1),(46,1)]⟩),
  (scl [48,72,1,34], ⟨0, 0, [(1,-3),(34,1),(48,2),(72,1)]⟩),
  (scl [72,62,11,7,14], ⟨0, 0, [(7,-2),(14,-1),(62,1),(72,1)]⟩),
  (scl [72,11,7,63,14], ⟨0, 0, [(7,-1),(14,-1),(63,-1),(72,1)]⟩),
  (scl [64,1,11,7,14], ⟨0, 0, [(1,1),(14,-1),(64,-1)]⟩),
  (scl [72,7,-115], ⟨115, 1, [(7,1),(72,1)]⟩),
  (scl [72,7,14,-112], ⟨112, 1, [(7,1),(14,1),(72,1)]⟩),
  (scl [72,11,7,65,14,-114], ⟨114, 1, [(7,1),(11,-1),(14,1),(65,1),(72,2)]⟩),
  (scl [72,11,7,65,14,-113], ⟨113, 1, [(7,1),(11,1),(14,1),(65,1),(72,2)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [1,14,32,-72], ⟨72, 1, [(1,1),(14,1),(32,1)]⟩),
  (scl [51,1,11,27], ⟨0, 0, [(1,1),(11,-2),(27,1),(51,1)]⟩),
  (scl [11,7,18,14,26,-83], ⟨83, 1, [(7,1),(11,1),(14,1),(18,-1),(26,-1)]⟩),
  (scl [1,11,63,26], ⟨0, 0, [(1,1),(26,-1),(63,-1)]⟩),
  (scl [51,1,14,33], ⟨0, 0, [(1,1),(14,-2),(51,1)]⟩),
  (scl [1,14,39,-28], ⟨28, 1, [(1,-1),(14,1),(39,1)]⟩),
  (scl [28,83,97,-98], ⟨98, 2, [(28,2),(83,-1),(97,1)]⟩),
  (scl [1,39,28,-14], ⟨14, 1, [(1,1),(28,1),(39,-1)]⟩),
  (scl [68,34,83,97], ⟨0, 0, [(34,-2),(68,-2),(83,-3),(97,1)]⟩),
  (scl [1,68,34,28], ⟨0, 0, [(1,1),(28,-1),(34,-1),(68,-1)]⟩),
  (scl [67,1,7,34], ⟨0, 0, [(1,1),(34,-1),(67,-1)]⟩),
  (scl [1,7,66,34], ⟨0, 0, [(1,1),(7,-1),(34,-1),(66,1)]⟩),
  (scl [7,34,69,83], ⟨0, 0, [(7,-1),(34,1),(69,1)]⟩),
  (scl [48,1,7,18,34], ⟨0, 0, [(1,-1),(34,1),(48,1)]⟩),
  (scl [20,28], ⟨0, 0, [(20,1),(28,-1)]⟩),
  (scl [51,46,33,83], ⟨0, 0, [(46,-1),(51,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [51,48,11,28], ⟨0, 0, [(11,-1),(48,1),(51,1)]⟩),
  (scl [1,11,7,33,31,28,-112], ⟨112, 1, [(1,1),(7,1),(11,1),(28,1),(31,1),(33,1)]⟩),
  (scl [1,11,7,28,-96], ⟨96, 1, [(1,1),(7,1),(11,1),(28,1)]⟩),
  (scl [20,31], ⟨0, 0, [(20,1),(31,1)]⟩),
  (scl [15,30,27], ⟨0, 0, [(27,1),(30,1)]⟩),
  (scl [53,1,62,11,96], ⟨0, 0, [(11,-1),(53,1),(62,1)]⟩),
  (scl [53,1,11,63,96], ⟨0, 0, [(53,1),(63,-1)]⟩),
  (scl [53,1,11,7,65,31,96], ⟨0, 0, [(1,1),(7,-1),(53,-1),(65,1)]⟩),
  (scl [48,1,7,26,-98], ⟨98, 1, [(1,2),(7,1),(26,-1),(48,-1)]⟩),
  (scl [48,1,26,-28], ⟨28, 1, [(1,1),(26,-1),(48,-1)]⟩),
  (scl [7,65,15], ⟨0, 0, [(7,-1),(15,1),(65,1)]⟩),
  (scl [49,1,11], ⟨0, 0, [(1,1),(11,-1),(49,-1)]⟩),
  (scl [1,11,46,15], ⟨0, 0, [(1,1),(11,-1),(15,-1),(46,1)]⟩),
  (scl [45,1,11], ⟨0, 0, [(1,1),(11,-2),(45,1)]⟩),
  (scl [48,1,11,22,34], ⟨0, 0, [(1,-1),(22,1),(34,1),(48,1)]⟩),
  (scl [7,20,34], ⟨0, 0, [(7,-1),(20,1),(34,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [7,19,35], ⟨0, 0, [(7,1),(19,-1),(35,-1)]⟩),
  (scl [53,48], ⟨0, 0, [(48,1),(53,-1)]⟩),
  (scl [53,47,29], ⟨0, 0, [(29,1),(47,-1),(53,1)]⟩),
  (scl [20,32], ⟨0, 0, [(20,1),(32,-1)]⟩),
  (scl [52,67,7], ⟨0, 0, [(52,1),(67,-1)]⟩),
  (scl [52,7,66], ⟨0, 0, [(7,-1),(52,1),(66,1)]⟩),
  (scl [11,14,35,-28], ⟨28, 1, [(11,-1),(14,1),(35,1)]⟩),
  (scl [11,18,-21], ⟨21, 1, [(11,1),(18,-1)]⟩),
  (scl [11,70,-14], ⟨14, 1, [(11,1),(70,-1)]⟩),
  (scl [44,47,11,26], ⟨0, 0, [(11,1),(26,-1),(44,1),(47,-1)]⟩),
  (scl [7,14,32,28], ⟨0, 0, [(7,-1),(14,1),(28,-1),(32,1)]⟩),
  (scl [7,71,36], ⟨0, 0, [(7,-2),(36,1),(71,1)]⟩),
  (scl [11,71,28], ⟨0, 0, [(11,-1),(28,-1),(71,1)]⟩),
  (scl [44,11,7,83,-97], ⟨97, 1, [(7,2),(11,2),(44,2),(83,1)]⟩),
  (scl [44,11,7,14,83,-95], ⟨95, 1, [(7,2),(11,2),(14,2),(44,2),(83,1)]⟩),
  (scl [44,11,21,83,-96], ⟨96, 1, [(11,2),(21,-1),(44,1),(83,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [44,11,83,-99], ⟨99, 1, [(11,2),(44,2),(83,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-10],[97,101]),
  (scl [-43],[96,324,103]),
  (scl [-31,47],[96,107]),
  (scl [-50,-35,31],[96,110]),
  (scl [-47,31],[96,111]),
  (scl [-15,-35,-28],[97,112]),
  (scl [-33,-25],[97,113]),
  (scl [-15,-35,-33,50],[96,116]),
  (scl [-15,-35,72],[96,118]),
  (scl [-72,-35,15],[96,119]),
  (scl [-53,-72,-34],[96,120]),
  (scl [-17],[97,122]),
  (scl [-51,-11,-14,-28],[96,123]),
  (scl [-51,-11,-26],[96,124]),
  (scl [-52,-14],[96,126]),
  (scl [-16],[97,127]),
  (scl [-18,-30],[97,129]),
  (scl [-18,-29],[97,132]),
  (scl [-19,-34],[97,133]),
  (scl [-53,-14],[96,136]),
  (scl [-14,-35,-33,95],[96,97,138]),
  (scl [-11,-14,-35,98],[96,97,139]),
  (scl [-11,44],[96,140]),
  (scl [-14,-35,-33,99],[96,141]),
  (scl [-14,-35,96],[96,97,142]),
  (scl [-14,-35,-33,97],[96,97,143]),
  (scl [-11,-33,21],[97,144]),
  (scl [-11,-21,-29],[97,147])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-51,-11,-14,-29],[96,148]),
  (scl [-46,-26],[96,151]),
  (scl [-18,-32],[97,152]),
  (scl [-42,25],[96,155]),
  (scl [-32,-26],[97,161]),
  (scl [-15,-32,-29],[97,162]),
  (scl [-15,-32,-28],[97,163]),
  (scl [-62,-15,-28],[96,97,164]),
  (scl [-48,-15],[96,165]),
  (scl [-13,-71,-37],[96,97,166]),
  (scl [-13,-71,-15,-39],[96,167]),
  (scl [-13,-15,-40],[96,168]),
  (scl [-44,-13],[96,169]),
  (scl [-15,-29,39],[96,172]),
  (scl [-15,-22,-29,57],[96,173]),
  (scl [-15,-39,29],[96,174]),
  (scl [-13,-57,-15,6],[96,176]),
  (scl [-62,-15,-82],[96,177]),
  (scl [-64,-15],[96,178]),
  (scl [-63,-15],[96,179]),
  (scl [-13,-23,-27,57],[96,180]),
  (scl [-26,39],[96,181]),
  (scl [-13,-19,-15,-27,57],[96,182]),
  (scl [-13,-33,72],[96,183]),
  (scl [-15,-33,47],[96,184]),
  (scl [-13,-65,57],[96,185]),
  (scl [-13,-41,-29],[96,186]),
  (scl [-13,-15,-32,81],[96,187])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-81,82],[96,188]),
  (scl [-13,-21,-29],[97,189]),
  (scl [-13,-15,-21,-27],[97,191]),
  (scl [-13,-15,-22,-27],[97,192]),
  (scl [-21,-28,83],[97,193]),
  (scl [-13,-33,-28],[97,194]),
  (scl [-46,-15,-23],[97,195]),
  (scl [-6],[97,196]),
  (scl [-46,-32],[96,198]),
  (scl [-50,13],[96,199]),
  (scl [-72,-41],[97,207]),
  (scl [-13,-22,-29],[97,211]),
  (scl [-24],[97,222]),
  (scl [-33,18],[97,223]),
  (scl [-53,-57,-35,26],[97,224]),
  (scl [-28,-25,50],[96,227]),
  (scl [-51,-32],[96,229]),
  (scl [-51,-31],[96,230]),
  (scl [-52,-31],[96,231]),
  (scl [-46,-14],[96,232]),
  (scl [-71,72],[96,235]),
  (scl [-62,-15,-21],[96,237]),
  (scl [-15,-32,-25],[97,238]),
  (scl [-13,-36,-29],[96,239]),
  (scl [-13,-40,-31,-29],[96,240]),
  (scl [-39,-31],[96,241]),
  (scl [-38,-31],[96,97,242]),
  (scl [-53,-31,-25],[96,97,243])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-72,71],[96,244]),
  (scl [-53,-35,71],[96,245]),
  (scl [-51,-13,-26],[96,246]),
  (scl [-52,34],[96,248]),
  (scl [-13,-21,-25,97],[96,97,249]),
  (scl [-13,-21,-25,113],[96,97,250]),
  (scl [-13,-25,98],[96,97,251]),
  (scl [-13,-21,-25,99],[96,97,252]),
  (scl [-13,-21,-35,-25,112],[96,97,253]),
  (scl [-53,-13,-71,-26],[96,254]),
  (scl [-53,-19,-29],[96,255]),
  (scl [-53,-13,-32,-83],[96,256]),
  (scl [-21,28,-83],[97,257]),
  (scl [-13,-18,71],[97,258]),
  (scl [-46,-20],[97,259]),
  (scl [-46,-19],[97,260]),
  (scl [-47,-19],[97,261]),
  (scl [-46,-34,13],[96,266]),
  (scl [-48,-72,-34],[96,267]),
  (scl [-72,-62,-11,-14],[97,268]),
  (scl [-72,-11,-63,-14],[97,269]),
  (scl [-64,-11,-14],[96,97,270]),
  (scl [-72,115],[97,271]),
  (scl [-72,-14,112],[97,272]),
  (scl [-72,-11,-65,-14,114],[97,273]),
  (scl [-72,-11,-65,-14,113],[97,274]),
  (scl [-14,-32,72],[96,275]),
  (scl [-51,-11,-27],[96,276])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-11,-18,-14,-26,83],[97,277]),
  (scl [-11,-63,-26],[96,278]),
  (scl [-51,-14,-33],[96,279]),
  (scl [-14,-39,28],[96,280]),
  (scl [-39,-28,14],[96,282]),
  (scl [-68,-34,-28],[96,284]),
  (scl [-67,-34],[96,97,285]),
  (scl [-66,-34],[96,97,286]),
  (scl [-34,-69,-83],[97,287]),
  (scl [-48,-18,-34],[96,97,288]),
  (scl [-11,-33,-31,-28,112],[96,97,292]),
  (scl [-11,-28,96],[96,97,293]),
  (scl [-53,-62,-11,-96],[96,296]),
  (scl [-53,-11,-63,-96],[96,297]),
  (scl [-53,-11,-65,-31,-96],[96,97,298]),
  (scl [-48,-26,98],[96,97,299]),
  (scl [-48,-26,28],[96,300]),
  (scl [-65,-15],[97,301]),
  (scl [-49,-11],[96,302]),
  (scl [-11,-46,-15],[96,303]),
  (scl [-45,-11],[96,304]),
  (scl [-48,-11,-22,-34],[96,305]),
  (scl [-20,-34],[97,306]),
  (scl [-19,-35],[97,307]),
  (scl [-52,-67],[97,311]),
  (scl [-52,-66],[97,312]),
  (scl [-14,-32,-28],[97,317]),
  (scl [-71,-36],[97,318])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-44,-11,-83,97],[97,320]),
  (scl [-44,-11,-14,-83,95],[97,321]),
  (scl [-139,-141,-142],[324,98,57,85,95,5,7,100,99,6]),
  (scl [-13,-15,-141,-142],[98,324,392,102,100,5,53,56,11,329,117,217,210,262,362,9,365]),
  (scl [-15,-141,-142],[98,324,99,102,467,389,6,30,82,84,5,11,135,106,105,331,10]),
  (scl [-141,-142],[324,98,466,468,7,75,47,94,5,100,6,338,134,343,11,14,214]),
  (scl [-35,-14,-11,-132,-142],[343,338,121,135,106,348,214,345,14,91,10,344,347,349,146,1]),
  (scl [-11,131,-132,-142],[392,100,130,6,338,134,343,470,11,93,89,14,336,337,352,435,9]),
  (scl [-14,139,136],[338,134,343,11,14,214]),
  (scl [-35,-13,139,141],[214,218,210,14,394,203,409,377,400,202,333,170,15]),
  (scl [131,-132,-142],[98,324,392,469,471,5,38,41,43,46,472,6,104,473,11,153,154,219,220,10,330,114,385,9]),
  (scl [-34,45,49,30,13,138,135],[389,153,154,425,328,10,13,393,445]),
  (scl [-131,-132,-142],[324,98,23,67,71,73,74,5,100,135,454,456,389,475,411,11,214,105,145,14,328,353,308,13]),
  (scl [-132,-142],[474,476]),
  (scl [-131,-142],[98,324,477,7,102,453,370,469,371,15,170,332,11,401,360,83,29,5,100,454,456,455,350,389,13,108,328]),
  (scl [-142],[98,324,469,477,7,99,102,370,371,453,15,170,369,332,380,11,478,6,100,104,375,379,5,108,55,10]),
  (scl [-135,-46,31,-136,-13],[324,98,339,335,392,265,423,422,353,100,5,54,39,48,49,7,370,371,453,201,386,365,15,421,359,401,8,262,383,9]),
  (scl [-46,31,-136,-13],[324,98,392,328,100,5,104,353,388,480,10,330,114,159,376,385,9,7,35]),
  (scl [28,29,26,27,134,-13],[392,262,9]),
  (scl [-28,50,-13],[200,395]),
  (scl [-29,21,133,57,-15,18,19,23],[339,335,171,366,8]),
  (scl [-27,-15,31,-136,-13],[324,98,387,339,335,201,421,205,368,100,5,104,125,149,372,374,382,383,10,8,48]),
  (scl [29,27,-15,134,28,-13],[367,482,373]),
  (scl [-15,-29,31,-136,-13],[324,98,387,381,341,131,114,100,5,104,368,357,190,484,10,48]),
  (scl [-29,31,-136,-13],[324,98,339,335,481,247,100,5,104,114,131,341,381,391,487,7,42,32,39,10,396,310,14,8,418]),
  (scl [18,21,135,134,133,29,31,-13],[339,335,104,393,10,149,356,310,482,128,157,200,8,226]),
  (scl [-18,135,134,139,29,52,31,-13],[104,354,175,421,10,159,482,417,410,14]),
  (scl [-132,31,-136,-13],[324,98,488,481,247,100,5,104,42,32,35,39,490,393,489,10,149,356,396,482,14,384,419])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-32,31,-136,-13],[324,98,488,491,7,367,373,485,453,371,370,100,5,358,379,482,380,51,369,15]),
  (scl [31,-136,-13],[324,98,100,5,104,488,491,7,370,371,453,205,485,492,10,54,49,15,486,359]),
  (scl [-28,-136,-13],[324,98,493,398,397,100,5,200,385,407,108,14,7,42]),
  (scl [-134,-136,-13],[324,98,493,398,397,100,5,50,51,35,14,7,203,371,453,108,15,375,170]),
  (scl [-136,-13],[324,98,392,325,100,5,364,493,326,150,209,397,398,405,406,494,262,355,495,9,233,309,378,403,404,365,12,14,7,44]),
  (scl [-31,22,21,-29,-130],[339,335,341,131,114,326,397,398,294,108,424,309,7,8,14,33]),
  (scl [-32,136],[106,154,11]),
  (scl [-34,-135,22,21,18,23,-130],[339,335,102,342,458,7,8,31]),
  (scl [-29,-13],[324,98,339,335,496,498,100,5,104,114,131,341,381,391,497,10,499,11,156,459,8,31,7,201,117]),
  (scl [-35,-135,31,-13],[324,98,500,100,5,217,210,327,483,482,34,7,201,117]),
  (scl [-135,31,-13],[324,98,479,500,496,100,5,501,11,102,219,220,442,443,7,34,482,128,157,175,228,441,499,16,384,444]),
  (scl [31,-13],[324,98,325,500,496,498,100,5,364,104,328,502,10,330,159,375,376,385,355,390,408,7,333,361,463,11,219,221,334,482,36,37,14,247,263,265,264,12]),
  (scl [-33,-13],[324,98,325,496,503,153,11,406,405,209,150,500,100,5,364,330,375,385,355,390,408,333,482,361,463,370,371,453,363,170,12,15,52]),
  (scl [-13],[98,324,339,335,100,5,496,500,503,326,150,153,209,397,398,294,424,11,504,108,7,333,400,421,409,14,33,37,482,128,157,200,8,414,416,384,412,413,415,3]),
  (scl [-50],[505,389]),
  (scl [-83,-98,-11,-96,-35],[346,225,464,323,1]),
  (scl [-35,33,-14],[98,324,339,335,99,7,137,343,338,121,106,156,214,459,348,10,14,40,86,5,313,145,345,128,157,507,436,384,8]),
  (scl [-28,-11,33,-14],[134,508,11,99,7,137,343,338,121,462,336,10,14,90]),
  (scl [-135,28,-11,-136,-14],[392,439,373,130,99,7,343,338,87,90,14,352,435,9]),
  (scl [-11,33,-14],[134,508,11,99,7,137,343,338,121,429,509,510,10,396,434,14,408,427,428,430,431,92,15,432,433,4]),
  (scl [33,-14],[98,324,99,7,137,343,134,338,121,508,11,511,5,39,42,10,14,396]),
  (scl [-130,-14],[506,392,343,338,512,438,14,215,213,159,114,330,121,328,99,7,399,134,42,45,37,11,13,146,348,344,347,349,1,451,281,9]),
  (scl [-35,-14],[324,98,513,5,512,146,348,345,507]),
  (scl [-83,-14],[324,98,512,513,5,350,346,464,323,322,465,420,1,281]),
  (scl [-14],[98,324,392,99,338,134,343,7,512,330,114,159,393,438,14,513,5,350,514,11,88,515,436,384,9]),
  (scl [131],[516,505,6]),
  (scl [-132,-136,27,29,28,-11,98],[517,392,506,456,454,346,130,68,61,9,353,316,451,13]),
  (scl [-136,-33,-21,28,-11,98],[392,517,159,351,130,518,7,370,371,453,115,401,15,9,78])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-15,136,71],[102,117,11]),
  (scl [-34,-132,-18,27,29,28,-11],[505,392,506,517,456,454,130,153,219,425,445,328,9,13,62]),
  (scl [-33,-21,28,-11,98],[506,517,351,212,456,454,159,393,519,520,7,521,411,11,214,105,145,409,328,353,451,14,13,72]),
  (scl [-35,136,33,71,-11],[517,520,7,498,135,214,218,105,409,10,14,66]),
  (scl [136,33,29,28,-11],[392,517,212,135,130,498,520,7,523,11,153,219,220,10,9,60]),
  (scl [-132,-21,28,-11,98],[517,351,522,524,135,64,518,149,150,10]),
  (scl [-21,28,-11,98],[506,517,392,456,454,135,130,351,522,524,525,7,360,370,371,453,367,108,455,401,15,373,328,13,78,81,9,10,149]),
  (scl [-15,-136,33,28,-11],[506,517,392,456,454,135,130,360,108,455,328,13,77,79,10,149,356,357,9]),
  (scl [-27,135,33,30],[149,150,10]),
  (scl [31,135,139,138,33,-11],[505,506,454,135,456,475,411,328,10,388,396,13,14,308]),
  (scl [-136,28,-11,98],[517,505,526,350,456,454,135,527,7,68,69,64,475,411,528,518,529,326,397,309,14]),
  (scl [-31,136],[505,109,153,11]),
  (scl [-35,28,-11,98],[506,517,526,350,530,498,135,531,10,328,456,454,145,523,353,437,451,400,13,333,170,81,370,453,15]),
  (scl [28,-11,98],[505,517,506,339,335,456,454,135,526,314,350,530,498,524,131,531,328,10,532,11,102,342,425,458,7,65,58,13,8,457]),
  (scl [136,35,33,18,21,71,20,23,22,30],[517,339,335,498,531,520,11,10,7,342,58,8]),
  (scl [-132,-136,21,20,23,22,-11],[517,339,335,350,314,59,68,69,64,8,529,424,326]),
  (scl [-11,98,83],[516,506,517,135,454,456,533,128,157,289,319,440,384,373,314,350,145,534,535,7,360,108,455,358,328,10,13,79]),
  (scl [30,33,28,-15,135,134],[392,108,528,10,356,357,402,9]),
  (scl [-30,28,-15,134],[392,158,160,216,295,9]),
  (scl [30,134,28,-15,135],[392,537,330,114,159,115,9]),
  (scl [-136,-130],[517,28,20,24,26,7,370,371,453,15,359,538,539]),
  (scl [134,135,28,-15],[539,538]),
  (scl [-15,28,-130],[517,540,370,371,453,520,400,170,15,25,27,541]),
  (scl [-30,-34,134,28],[392,220,219,158,160,9]),
  (scl [-34,134,135,28,136],[392,531,498,219,220,543,10,330,114,9]),
  (scl [28,-130],[517,540,542,7,19,18,22,544,411,11,214,333,14,400,409]),
  (scl [-35,139,-28],[214,218,329,333,14,400,409]),
  (scl [-132,21,-130],[517,339,335,505,545,289,157,128,540,531,498,19,21,17,22,546,11,342,8,340,10,213,215,475])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-130,83],[540,545,384,547,7,102,329,11]),
  (scl [-28,83],[324,98,516,339,335,517,548,5,135,128,157,289,319,440,384,373,314,350,145,534,535,7,370,371,453,359,197,15,8,76]),
  (scl [-136,-15,83],[324,98,392,517,453,371,370,549,548,5,130,527,114,159,350,115,9,401,78,15]),
  (scl [-15,83],[324,98,506,517,548,5,536,456,454,135,102,360,234,455,411,550,498,531,520,11,328,205,236,13,10,14,80]),
  (scl [-35,83],[324,98,506,517,551,7,549,548,5,456,454,214,218,105,145,333,328,353,452,400,13,409,72,14]),
  (scl [-138,83],[517,552,551,7,549,65,68,62,544,11]),
  (scl [136,47,71,83],[324,98,505,506,517,392,553,552,551,7,549,548,5,456,454,135,130,11,219,220,425,458,475,13,60,445,457,9,393,131,351,534]),
  (scl [31,139,71,83],[324,98,517,392,506,553,551,7,549,548,5,456,454,130,328,554,61,64,529,114,159,9,353,452,13]),
  (scl [139,71,83],[324,98,517,392,551,7,549,548,5,130,555,326,150,209,397,398,531,14,61,309,9]),
  (scl [-139,83],[517,552,551,7,549,63,66,69,544,11]),
  (scl [136,83],[324,98,505,506,557,556,400,553,552,548,5,456,454,531,11,328,425,426,13]),
  (scl [83],[98,324,517,505,548,5,135,454,456,551,7,553,557,556,208,212,558,64,475,529,411,326,397,14,309]),
  (scl [-71],[559,206]),
  (scl [-132,-31,52,-136],[324,98,517,392,397,209,150,326,540,5,130,70,69,61,14,203,309,9,447,449,448,450,15]),
  (scl [-31,52,-136],[324,98,559,540,5,346,323,464,561,7,108,350,322,420,281,446,2]),
  (scl [-15,31,-136],[324,98,506,517,328,540,5,456,454,135,360,455,205,13,527,79,358,10]),
  (scl [-48,-28,139,52,-11],[308,291,14]),
  (scl [52,-136],[324,98,517,506,559,540,5,456,454,562,328,563,7,68,69,64,529,350,420,564,13,204,290,14]),
  (scl [-136],[98,324,516,559,479,540,5,346,315,464,565,411,460,461,283,444,16]),
  (scl [-15],[566,560,520]),
  (scl [132],[567,7]),
  (scl [-34,-28],[559,479,442,443,228,444,441,16]),
  (scl [-28],[516,566,98,324,568,517,440,373,569,11,145,546,5,22]),
  (scl [-21],[570,559,420]),
  (scl [-130],[570,545]),
  (scl [11],[572,324,98,5]),
  (scl [44],[573,346]),
  (scl [-70],[573,516,315])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-33],[573,571,350]),
  (scl [97],[574,573,559,464]),
  (scl [-35],[576,566,560,573,523]),
  (scl [34],[578,566,11]),
  (scl [-67],[579,442]),
  (scl [-66],[579,443]),
  (scl [-69],[579,559,444]),
  (scl [-68],[579,559,577,283]),
  ([],[583,582,479,580,581,575,16])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC2 : conflictTableC2.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC3 : conflictTableC3.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC4 : conflictTableC4.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC5 : conflictTableC5.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC6 : conflictTableC6.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC7 : conflictTableC7.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC8 : conflictTableC8.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC9 : conflictTableC9.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC10 : conflictTableC10.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC11 : conflictTableC11.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC12 : conflictTableC12.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC13 : conflictTableC13.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC14 : conflictTableC14.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 127 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC2 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC3 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC4 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC5 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC6 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC7 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC8 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC9 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC10 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC11 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC12 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC13 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC14 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
theorem noModel (x : Row 7) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 127 x b) c) : False :=
  no_model rows 127 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K8L110
namespace FLTrial.K8L110
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 8) rows 127 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,5,6,7,8,9] [⟨83,-1⟩,⟨99,-1⟩,⟨98,-2⟩,⟨97,-1⟩,⟨96,-2⟩,⟨95,-1⟩],
  .ray [0,2,3,5,6,7,8,10] [⟨83,-1⟩,⟨99,-1⟩,⟨98,-2⟩,⟨97,-1⟩,⟨96,-2⟩,⟨112,-2⟩],
  .ray [0,2,3,5,6,7,9,10] [⟨83,-1⟩,⟨99,-1⟩,⟨98,-2⟩,⟨97,-1⟩,⟨113,-1⟩,⟨112,-2⟩],
  .ray [0,2,4,6,7,8,9,10] [⟨71,-2⟩,⟨72,-2⟩,⟨114,-1⟩,⟨115,-2⟩,⟨113,-1⟩,⟨112,-2⟩],
  .fresh 2 [⟨10,1⟩,⟨11,1⟩,⟨12,1⟩],
  .fresh 3 [⟨13,1⟩,⟨14,1⟩],
  .fresh 4 [⟨15,1⟩],
  .fresh 5 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩,⟨19,1⟩,⟨20,-1⟩,⟨21,-1⟩,⟨22,-1⟩,⟨23,-1⟩],
  .fresh 6 [⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩],
  .fresh 7 [⟨30,1⟩,⟨31,1⟩,⟨32,-1⟩,⟨33,-1⟩],
  .fresh 8 [⟨34,1⟩,⟨35,-1⟩],
  .fresh 9 [⟨36,1⟩,⟨37,1⟩,⟨38,1⟩,⟨39,-1⟩,⟨40,-1⟩,⟨41,-1⟩,⟨42,-1⟩,⟨43,-1⟩,⟨44,-1⟩],
  .fresh 10 [⟨45,1⟩,⟨46,1⟩,⟨47,-1⟩,⟨48,-1⟩,⟨49,-1⟩,⟨50,-1⟩],
  .fresh 11 [⟨51,1⟩,⟨52,-1⟩,⟨53,-1⟩],
  .fresh 13 [⟨62,1⟩,⟨63,-1⟩,⟨64,-1⟩,⟨65,-1⟩],
  .fresh 14 [⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .capacity [2,3,4,5],
  .capacity [2,3,4,6],
  .capacity [2,3,4,7],
  .capacity [2,3,4,8],
  .capacity [2,3,4,10],
  .capacity [2,3,4,11],
  .capacity [2,3,4,14],
  .capacity [2,3,6,8],
  .capacity [2,3,6,13],
  .capacity [2,3,7,8],
  .capacity [2,3,7,13],
  .capacity [2,3,8,13],
  .capacity [2,3,8,14],
  .capacity [2,3,13,14],
  .capacity [2,4,5,7],
  .capacity [2,4,5,8]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [2,4,5,11],
  .capacity [2,4,6,7],
  .capacity [2,4,6,8],
  .capacity [2,4,6,9],
  .capacity [2,4,6,11],
  .capacity [2,4,6,14],
  .capacity [2,4,7,8],
  .capacity [2,4,7,11],
  .capacity [2,4,7,14],
  .capacity [2,4,8,11],
  .capacity [2,4,8,14],
  .capacity [2,4,9,11],
  .capacity [2,4,10,11],
  .capacity [2,4,11,14],
  .capacity [2,4,13,14],
  .capacity [2,5,7,8]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [2,6,7,8],
  .capacity [2,6,8,11],
  .capacity [2,6,8,13],
  .capacity [2,6,9,13],
  .capacity [2,6,13,14],
  .capacity [2,7,8,13],
  .capacity [2,7,8,14],
  .capacity [2,8,13,14],
  .capacity [2,11,13,14],
  .capacity [3,4,5,7],
  .capacity [3,4,5,8],
  .capacity [3,4,6,7],
  .capacity [3,4,6,8],
  .capacity [3,4,6,10],
  .capacity [3,4,6,11],
  .capacity [3,4,7,8]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [3,4,7,10],
  .capacity [3,4,7,11],
  .capacity [3,4,7,14],
  .capacity [3,4,8,10],
  .capacity [3,4,8,11],
  .capacity [3,4,8,13],
  .capacity [3,4,8,14],
  .capacity [3,4,10,11],
  .capacity [3,4,10,14],
  .capacity [3,4,11,14],
  .capacity [3,4,13,14],
  .capacity [3,5,8,13],
  .capacity [3,6,8,10],
  .capacity [3,6,8,13],
  .capacity [3,7,8,10],
  .capacity [3,7,10,11]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [3,7,10,13],
  .capacity [3,7,13,14],
  .capacity [3,8,10,14],
  .capacity [3,8,13,14],
  .capacity [3,11,13,14],
  .capacity [4,5,7,11],
  .capacity [4,6,7,8],
  .capacity [4,6,8,11],
  .capacity [4,6,8,14],
  .capacity [4,7,8,11],
  .capacity [4,7,11,14],
  .capacity [4,8,11,13],
  .capacity [4,8,11,14],
  .capacity [4,8,13,14],
  .capacity [4,11,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 8) rows 127 s := by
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
noncomputable def units : List Lit := scl [1,7,-12]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 127) ++ units.map (fun l => [l]) := by decide +kernel

theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 8))
    (h0 : a 0 = 0) (hg : (range 8).gcd a = 1) (hl : 14 ≤ a 7)
    (hseven : 8 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 127 (fun j => gap a j) (flagAssign a 8 127)) l) :
    17 ≤ (restrictedSumset ((range 8).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 8 127) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 127 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K8L110

namespace FLTrial.K8L011
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0],
  [1,0,-1,-1,0,0,0],
  [1,0,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0],
  [1,0,0,-1,-1,0,0],
  [1,0,0,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0],
  [1,0,0,0,-1,-1,0],
  [1,0,0,0,-1,-1,-1],
  [1,0,0,0,0,-1,0],
  [1,0,0,0,0,-1,-1],
  [1,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0],
  [1,1,0,-1,-1,0,0],
  [1,1,0,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [0,-1,0,1,0,0,0],
  [0,-1,0,1,1,0,0],
  [0,-1,0,1,1,1,0],
  [1,1,0,0,-1,0,0],
  [1,1,0,0,-1,-1,0],
  [1,1,0,0,-1,-1,-1],
  [0,-1,0,0,1,1,1],
  [0,-1,0,0,1,0,0],
  [0,-1,0,0,1,1,0],
  [1,1,0,0,0,-1,0],
  [1,1,0,0,0,-1,-1],
  [0,-1,0,0,0,1,1],
  [0,-1,0,0,0,1,0],
  [1,1,0,0,0,0,-1],
  [0,-1,0,0,0,0,1],
  [1,1,1,0,-1,0,0],
  [1,1,1,0,-1,-1,0],
  [1,1,1,0,-1,-1,-1],
  [0,-1,-1,0,1,1,1],
  [0,0,-1,0,1,1,1]
]
noncomputable def rowTableC2 : List (List Int) := [
  [0,-1,-1,0,1,0,0],
  [0,-1,-1,0,1,1,0],
  [0,0,-1,0,1,0,0],
  [0,0,-1,0,1,1,0],
  [1,1,1,0,0,-1,0],
  [1,1,1,0,0,-1,-1],
  [0,-1,-1,0,0,1,1],
  [0,0,-1,0,0,1,1],
  [0,-1,-1,0,0,1,0],
  [0,0,-1,0,0,1,0],
  [1,1,1,0,0,0,-1],
  [0,-1,-1,0,0,0,1],
  [0,0,-1,0,0,0,1],
  [1,1,1,1,0,-1,0],
  [1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,0,1,1],
  [0,0,-1,-1,0,1,1],
  [0,0,0,-1,0,1,1],
  [0,-1,-1,-1,0,1,0],
  [0,0,-1,-1,0,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,0,-1,0,1,0],
  [1,1,1,1,0,0,-1],
  [0,-1,-1,-1,0,0,1],
  [0,0,-1,-1,0,0,1],
  [0,0,0,-1,0,0,1],
  [1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,0,1],
  [0,0,0,-1,-1,0,1],
  [0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0],
  [2,-1,-1,0,0,0,0],
  [3,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1],
  [6,-1,-1,-1,-1,-1,0],
  [5,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,0,0,0]
]
noncomputable def rowTableC4 : List (List Int) := [
  [3,-1,-1,0,0,0,0],
  [2,-1,0,0,0,0,0],
  [1,-2,0,0,0,0,0],
  [1,-1,-1,0,0,0,0],
  [3,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,0,0],
  [4,-1,-1,0,0,0,0],
  [5,-1,-1,-1,0,0,0],
  [3,-1,0,0,0,0,0],
  [7,-2,-2,-2,-2,-2,-2],
  [3,-1,-1,-1,-1,-1,0],
  [5,-2,-2,-2,-2,0,0],
  [2,-1,-1,-1,0,0,0],
  [3,-2,-2,0,0,0,0],
  [1,-3,0,0,0,0,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [2,-3,-3,0,0,0,0],
  [1,-1,-1,-1,0,0,0],
  [4,-3,-3,-3,-3,0,0],
  [5,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,0],
  [4,-1,0,0,0,0,0],
  [5,-1,-1,0,0,0,0],
  [6,-1,-1,-1,0,0,0],
  [7,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,0],
  [5,-2,-2,-2,0,0,0],
  [3,-1,-1,-1,-1,0,0],
  [3,-2,0,0,0,0,0],
  [7,-3,-3,-3,-3,-3,-3],
  [2,-1,-1,-1,-1,-1,0],
  [4,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,0,0]
]
noncomputable def rowTableC6 : List (List Int) := [
  [2,-3,0,0,0,0,0],
  [1,-4,0,0,0,0,0],
  [1,-2,-2,0,0,0,0],
  [3,-4,-4,-4,0,0,0],
  [1,-1,-1,-1,-1,0,0],
  [5,-4,-4,-4,-4,-4,0],
  [3,-2,-2,-2,-2,-2,-2]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6].flatten
noncomputable def rows (i : ℕ) : Row 7 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [-100,-101,-119,-120,-118,-117],
  scl [128,1,2,3,4,5],
  scl [131,13,14],
  scl [132,15],
  scl [133,16,17,18,19,20,21,22,23],
  scl [134,24,25,26,27,28,29],
  scl [135,30,31,32,33],
  scl [136,34,35],
  scl [137,36,37,38,39,40,41,42,43,44],
  scl [138,45,46,47,48,49,50],
  scl [139,51,52,53],
  scl [140,54,55,56,57,58,59,60,61],
  scl [141,62,63,64,65],
  scl [-128,-131,-132,-134],
  scl [-128,-131,-132,-135],
  scl [-128,-131,-132,-136],
  scl [-128,-131,-132,-137],
  scl [-128,-131,-132,-138],
  scl [-128,-131,-132,-139],
  scl [-128,-131,-132,-140]
]
noncomputable def baseTableC1 : List Clause := [
  scl [-128,-131,-132,-141],
  scl [-131,-132,-133,-135],
  scl [-131,-132,-133,-136],
  scl [-131,-132,-134,-136],
  scl [-131,-132,-134,-139],
  scl [-131,-132,-135,-136],
  scl [-131,-132,-135,-139],
  scl [-131,-132,-135,-141],
  scl [-131,-132,-136,-138],
  scl [-131,-132,-136,-139],
  scl [-131,-132,-136,-140],
  scl [-131,-132,-136,-141],
  scl [-131,-132,-139,-140],
  scl [-131,-132,-139,-141],
  scl [-1],
  scl [7],
  scl [12]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [15,12], ⟨0, 0, [(12,-1),(15,1)]⟩),
  (scl [35,32], ⟨0, 0, [(32,1),(35,-1)]⟩),
  (scl [33,29], ⟨0, 0, [(29,1),(33,-1)]⟩),
  (scl [13,12], ⟨0, 0, [(12,-1),(13,1)]⟩),
  (scl [14,12], ⟨0, 0, [(12,-1),(14,1)]⟩),
  (scl [7,17], ⟨0, 0, [(7,-1),(17,1)]⟩),
  (scl [7,16], ⟨0, 0, [(7,-1),(16,1)]⟩),
  (scl [22,28], ⟨0, 0, [(22,1),(28,-1)]⟩),
  (scl [23,29], ⟨0, 0, [(23,1),(29,-1)]⟩),
  (scl [7,18,29], ⟨0, 0, [(7,-1),(18,1),(29,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,-1)]⟩),
  (scl [7,18,32], ⟨0, 0, [(7,-1),(18,1),(32,1)]⟩),
  (scl [12,34], ⟨0, 0, [(12,-1),(34,1)]⟩),
  (scl [20,35], ⟨0, 0, [(20,1),(35,-1)]⟩),
  (scl [23,28], ⟨0, 0, [(23,1),(28,-1)]⟩),
  (scl [12,26], ⟨0, 0, [(12,-1),(26,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [12,25], ⟨0, 0, [(12,-1),(25,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,-1)]⟩),
  (scl [12,30], ⟨0, 0, [(12,-1),(30,1)]⟩),
  (scl [7,3], ⟨0, 0, [(3,-1),(7,1)]⟩),
  (scl [21,2,-84], ⟨84, 1, [(2,1),(21,1)]⟩),
  (scl [7,21,2,-86], ⟨86, 1, [(2,1),(7,1),(21,1)]⟩),
  (scl [7,21,28,-83], ⟨83, 1, [(7,1),(21,1),(28,1)]⟩),
  (scl [36,28], ⟨0, 0, [(28,1),(36,1)]⟩),
  (scl [41,28], ⟨0, 0, [(28,1),(41,-1)]⟩),
  (scl [53,56,33], ⟨0, 0, [(33,1),(53,1),(56,-1)]⟩),
  (scl [64,53], ⟨0, 0, [(53,1),(64,-1)]⟩),
  (scl [53,46,33], ⟨0, 0, [(33,1),(46,1),(53,1)]⟩),
  (scl [45,33], ⟨0, 0, [(33,1),(45,1)]⟩),
  (scl [51,35], ⟨0, 0, [(35,1),(51,1)]⟩),
  (scl [49,33], ⟨0, 0, [(33,1),(49,-1)]⟩),
  (scl [54,33,2], ⟨0, 0, [(2,-1),(33,1),(54,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [59,33,2], ⟨0, 0, [(33,1),(59,-1)]⟩),
  (scl [63,35,2], ⟨0, 0, [(35,1),(63,-1)]⟩),
  (scl [62,35,2], ⟨0, 0, [(2,-1),(35,1),(62,1)]⟩),
  (scl [7,4], ⟨0, 0, [(4,-1),(7,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,-1)]⟩),
  (scl [52,35], ⟨0, 0, [(35,1),(52,-1)]⟩),
  (scl [7,-43,2], ⟨43, 1, [(2,1),(7,-1)]⟩),
  (scl [7,24], ⟨0, 0, [(7,-1),(24,1)]⟩),
  (scl [53,7,35,-28,2], ⟨28, 1, [(2,1),(7,-1),(35,1),(53,-1)]⟩),
  (scl [7,33,-18], ⟨18, 1, [(7,1),(33,-1)]⟩),
  (scl [53,7,57,35,-26], ⟨26, 1, [(7,1),(35,-1),(53,1),(57,-1)]⟩),
  (scl [53,7,18,55], ⟨0, 0, [(18,-1),(53,1),(55,1)]⟩),
  (scl [18,60,28,2], ⟨0, 0, [(2,1),(18,-1),(28,-1),(60,-1)]⟩),
  (scl [7,18,65,58,35,28], ⟨0, 0, [(58,1),(65,-1)]⟩),
  (scl [61,7,35,-26], ⟨26, 1, [(7,1),(35,-1),(61,-1)]⟩),
  (scl [7,5], ⟨0, 0, [(5,-1),(7,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [51,39,29], ⟨0, 0, [(39,1),(51,1)]⟩),
  (scl [46,32], ⟨0, 0, [(32,1),(46,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [20,28], ⟨0, 0, [(20,1),(28,-1)]⟩),
  (scl [12,31], ⟨0, 0, [(12,-1),(31,1)]⟩),
  (scl [7,18,56,12,35,28,2], ⟨0, 0, [(2,1),(18,-1),(28,-1),(35,1),(56,-1)]⟩),
  (scl [7,19,35], ⟨0, 0, [(7,1),(19,-1),(35,-1)]⟩),
  (scl [53,48], ⟨0, 0, [(48,1),(53,-1)]⟩),
  (scl [53,18,65,12,35,2], ⟨0, 0, [(2,1),(12,-2),(18,1),(35,1),(53,-1),(65,-2)]⟩),
  (scl [12,35,2,-118], ⟨118, 1, [(2,1),(12,1),(35,1)]⟩),
  (scl [53,43,18,12,35,2,-120], ⟨120, 1, [(2,5),(12,2),(18,-2),(35,1),(43,-3),(53,1)]⟩),
  (scl [53,18,12,35,2,-119], ⟨119, 1, [(2,4),(12,1),(18,-1),(35,2),(53,-1)]⟩),
  (scl [53,18,12,35,2,-117], ⟨117, 1, [(2,4),(12,4),(18,-1),(35,2),(53,-1)]⟩),
  (scl [53,18,12,35,2,-101], ⟨101, 1, [(2,2),(12,2),(18,-2),(35,1),(53,1)]⟩),
  (scl [53,43,18,-47,2], ⟨47, 1, [(2,1),(18,-1),(43,-1),(53,1)]⟩),
  (scl [53,18,12,35,2,-100], ⟨100, 1, [(2,1),(12,1),(18,-1),(35,2),(53,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [43,18,55,35,2,118], ⟨0, 0, [(2,1),(18,-1),(35,2),(55,2),(118,-1)]⟩),
  (scl [43,18,57,35,28,2,118], ⟨0, 0, [(2,2),(35,1),(57,-1),(118,-1)]⟩),
  (scl [64,43,18,35,28,2,118], ⟨0, 0, [(28,-1),(35,1),(43,1),(64,-1)]⟩),
  (scl [8,35,-39,2], ⟨39, 1, [(2,1),(8,-1),(35,1)]⟩),
  (scl [12,21,35,-8], ⟨8, 1, [(12,1),(21,-1),(35,1)]⟩),
  (scl [44,47,12,35,33,28], ⟨0, 0, [(35,1),(44,1),(47,-1)]⟩),
  (scl [12,38,35,33,28], ⟨0, 0, [(12,-1),(38,1)]⟩),
  (scl [47,12,40,35,33,28], ⟨0, 0, [(40,1),(47,-1)]⟩),
  (scl [12,37,35,33,28], ⟨0, 0, [(12,-1),(37,1)]⟩),
  (scl [54,7,42], ⟨0, 0, [(7,-1),(42,1),(54,1)]⟩),
  (scl [7,59,12,35,33,28], ⟨0, 0, [(7,1),(12,-1),(59,-1)]⟩),
  (scl [7,60,12,35,33,28], ⟨0, 0, [(7,1),(12,-1),(33,1),(35,-1),(60,-2)]⟩),
  (scl [7,63,12,35,33,28], ⟨0, 0, [(7,1),(12,-1),(63,-1)]⟩),
  (scl [62,7,42,35,33], ⟨0, 0, [(7,-1),(35,1),(62,1)]⟩),
  (scl [50,12,40,35,33,28], ⟨0, 0, [(40,1),(50,-1)]⟩),
  (scl [50,12,39,35,33,28], ⟨0, 0, [(35,-1),(39,1),(50,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [20,32], ⟨0, 0, [(20,1),(32,-1)]⟩),
  (scl [48,12,29,84], ⟨0, 0, [(12,1),(29,1),(48,1),(84,-1)]⟩),
  (scl [47,12,2,86], ⟨0, 0, [(2,-1),(12,-1),(47,-1),(86,1)]⟩),
  (scl [52,12,2,86], ⟨0, 0, [(2,-1),(12,-1),(52,-1),(86,1)]⟩),
  (scl [51,7,12,28,2], ⟨0, 0, [(12,-1),(51,1)]⟩),
  (scl [52,7,19], ⟨0, 0, [(7,1),(19,-1),(52,-1)]⟩),
  (scl [45,7,29,2], ⟨0, 0, [(7,-1),(29,1),(45,1)]⟩),
  (scl [45,7,19,12,28,2], ⟨0, 0, [(2,1),(7,2),(12,-1),(19,-3),(28,-2),(45,1)]⟩),
  (scl [45,7,12,28,2,83], ⟨0, 0, [(12,-1),(45,1)]⟩),
  (scl [49,7,29,2], ⟨0, 0, [(29,1),(49,-1)]⟩),
  (scl [49,12,2,86], ⟨0, 0, [(2,-1),(12,-1),(49,-1),(86,1)]⟩),
  (scl [49,7,19], ⟨0, 0, [(7,1),(19,-1),(49,-1)]⟩),
  (scl [50,19,28,2], ⟨0, 0, [(2,1),(19,-1),(28,-1),(50,-1)]⟩),
  (scl [50,7,65,19,12,29,2], ⟨0, 0, [(7,1),(12,-1),(65,-1)]⟩),
  (scl [50,7,63,19,12,29,2], ⟨0, 0, [(7,1),(12,-1),(29,1),(63,-1)]⟩),
  (scl [62,12,29,2], ⟨0, 0, [(12,-1),(62,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [51,50,7,12,29,2,84], ⟨0, 0, [(12,-1),(51,1)]⟩),
  (scl [50,7,12,2,83,84], ⟨0, 0, [(2,-1),(7,1),(12,-1),(50,-1),(83,-1),(84,2)]⟩),
  (scl [7,12,22,29], ⟨0, 0, [(7,1),(12,-1),(22,1),(29,-1)]⟩),
  (scl [52,50,62,7,18,12,2], ⟨0, 0, [(2,-1),(52,1),(62,1)]⟩),
  (scl [52,50,7,63,18,12,2], ⟨0, 0, [(7,1),(12,-1),(63,-1)]⟩),
  (scl [64,52,18,12,2], ⟨0, 0, [(2,1),(12,-1),(64,-1)]⟩),
  (scl [52,50,7,18,65,12,2], ⟨0, 0, [(7,1),(12,-1),(65,-1)]⟩),
  (scl [52,48,7,18], ⟨0, 0, [(48,1),(52,-1)]⟩),
  (scl [52,47,7,18,12,28,2], ⟨0, 0, [(47,1),(52,-1)]⟩),
  (scl [47,62,18,28], ⟨0, 0, [(47,1),(62,1)]⟩),
  (scl [47,63,18,28], ⟨0, 0, [(47,1),(63,-1)]⟩),
  (scl [47,7,18,65,12,28,2], ⟨0, 0, [(7,1),(12,-1),(65,-1)]⟩),
  (scl [7,46,12,28,2], ⟨0, 0, [(12,-1),(46,1)]⟩),
  (scl [19,-39,2], ⟨39, 1, [(2,1),(19,-1)]⟩),
  (scl [39,-19,2], ⟨19, 1, [(2,1),(39,-1)]⟩),
  (scl [53,29,-19,2], ⟨19, 1, [(2,1),(29,-1),(53,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [47,39], ⟨0, 0, [(39,1),(47,-1)]⟩),
  (scl [50,44], ⟨0, 0, [(44,1),(50,-1)]⟩),
  (scl [43,7,-2], ⟨2, 1, [(7,1),(43,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-15],[37,38]),
  (scl [132],[153,4]),
  (scl [-13],[37,41]),
  (scl [-14],[37,42]),
  (scl [131],[156,155,3]),
  (scl [-17],[36,43]),
  (scl [-16],[36,44]),
  (scl [-18,-29],[36,47]),
  (scl [-18,-32],[36,49]),
  (scl [-34],[37,50]),
  (scl [-26],[37,53]),
  (scl [-25],[37,54]),
  (scl [-30],[37,56]),
  (scl [-3],[36,57]),
  (scl [-21,-2,86],[36,59]),
  (scl [-21,-28,83],[36,60]),
  (scl [-4],[36,73]),
  (scl [43,-2],[36,76]),
  (scl [-24],[36,77]),
  (scl [-53,-35,28,-2],[36,78]),
  (scl [-33,18],[36,79]),
  (scl [-53,-57,-35],[36,163,80]),
  (scl [-53,-18,-55],[36,81]),
  (scl [-18,-65,-58,-35,-28],[36,83]),
  (scl [-61,-35],[36,163,84]),
  (scl [-5],[36,85]),
  (scl [-31],[37,90]),
  (scl [-18,-56,-35,-28,-2],[36,37,91])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-19,-35],[36,92]),
  (scl [-53,-18,-65,-35,-2],[37,94]),
  (scl [-35,-2,118],[37,95]),
  (scl [-53,-43,-18,-35,-2,120],[37,96]),
  (scl [-53,-18,-35,-2,119],[37,97]),
  (scl [-53,-18,-35,-2,117],[37,98]),
  (scl [-53,-18,-35,-2,101],[37,99]),
  (scl [-53,-18,-35,-2,100],[37,101]),
  (scl [-21,-35,8],[37,106]),
  (scl [-44,-47,-35,-33,-28],[37,107]),
  (scl [-38,-35,-33,-28],[37,108]),
  (scl [-47,-40,-35,-33,-28],[37,109]),
  (scl [-37,-35,-33,-28],[37,110]),
  (scl [-54,-42],[36,111]),
  (scl [-59,-35,-33,-28],[36,37,112]),
  (scl [-60,-35,-33,-28],[36,37,113]),
  (scl [-63,-35,-33,-28],[36,37,114]),
  (scl [-62,-42,-35,-33],[36,115]),
  (scl [-50,-40,-35,-33,-28],[37,116]),
  (scl [-50,-39,-35,-33,-28],[37,117]),
  (scl [-48,-29,-84],[37,119]),
  (scl [-47,-2,-86],[37,120]),
  (scl [-52,-2,-86],[37,121]),
  (scl [-51,-28,-2],[36,37,122]),
  (scl [-52,-19],[36,123]),
  (scl [-45,-29,-2],[36,124]),
  (scl [-45,-19,-28,-2],[36,37,125]),
  (scl [-45,-28,-2,-83],[36,37,126])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-49,-29,-2],[36,127]),
  (scl [-49,-2,-86],[37,128]),
  (scl [-49,-19],[36,129]),
  (scl [-50,-65,-19,-29,-2],[36,37,131]),
  (scl [-50,-63,-19,-29,-2],[36,37,132]),
  (scl [-62,-29,-2],[37,133]),
  (scl [-51,-50,-29,-2,-84],[36,37,134]),
  (scl [-50,-2,-83,-84],[36,37,135]),
  (scl [-22,-29],[36,37,136]),
  (scl [-52,-50,-62,-18,-2],[36,37,137]),
  (scl [-52,-50,-63,-18,-2],[36,37,138]),
  (scl [-64,-52,-18,-2],[37,139]),
  (scl [-52,-50,-18,-65,-2],[36,37,140]),
  (scl [-52,-48,-18],[36,141]),
  (scl [-52,-47,-18,-28,-2],[36,37,142]),
  (scl [-47,-18,-65,-28,-2],[36,37,145]),
  (scl [-46,-28,-2],[36,37,146]),
  (scl [-43,2],[36,152]),
  (scl [-140,141],[178,169,166,35,162,159,158,179,165,157,154,20,31,33,2,8,71,72,39,51,67,75,181,11,148,64,172,105,13,45,52,189,182,173,5,7,22]),
  (scl [-135,-53,-35,141],[157,154,178,169,166,35,159,158,64,181,51,15,22,2,71,72,148,172,13,105,45,52,182,189,5]),
  (scl [-2,-53,-35,141],[165,179,39,228,7,173,64,71,72,182,13]),
  (scl [-62,-28,138,137,43,46,-33,48,-35],[193,191,62,61,173,68,66,198,143,10,199,200,151,9]),
  (scl [-50,39,42,-28,137,43,-33,-35],[193,191,62,61,199,151,9]),
  (scl [39,42,-28,138,137,43,46,-33,48,-35],[193,191,62,61,68,66,231,10,190,192,9]),
  (scl [-35,139,141],[179,165,178,169,166,35,157,154,171,163,164,227,39,67,74,75,177,11,64,174,93,228,7,40,66,68,173,63,65,175,229,2,226,14,17,18,6,197,195,196,230,13,176,12,194,232,200,150,10]),
  (scl [-28,-39,-2,138,139],[148,211,205,150,88,204,207,130,11,10,93]),
  (scl [-53,50,28,49,47,46,-136],[154,157,35,166,169,178,179,165,171,163,164,16,2,170,26,24,29,93,100,10,173,206,7,6,48]),
  (scl [-27,135],[179,165,48,55,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-39,139,141],[35,166,169,178,162,154,157,171,163,164,233,8,26,236,16,2,24,29,88,148,150,205,211,234,6,214,86,11,64,235,212,213,13]),
  (scl [-29,19,-2,135,133,138,139],[179,165,159,158,40,46,160,206,209,217,149,7,87,118,5,58,167,201,202,203,10,11,215]),
  (scl [-52,-50,139,141],[35,166,169,178,164,163,171,162,154,157,159,158,233,8,26,236,24,29,23,16,2,237,147,238,6,89,52,45,203,167,5,221,218,219,220,13]),
  (scl [-18,-53,139,141],[35,166,169,178,164,163,171,162,154,157,64,233,8,26,236,24,29,23,16,2,237,147,238,6,170,100,143,144,224,13]),
  (scl [-50,139,141],[164,163,171,162,154,157,35,166,169,178,159,158,233,8,16,2,26,236,24,29,23,237,147,238,6,204,89,52,45,239,11,240,5,58,168,216]),
  (scl [-53,139,141],[164,163,171,162,154,157,35,166,169,178,159,158,241,233,8,16,2,26,236,24,29,23,237,147,238,6,225,89,52,45,93,240,5,167,168,202,210,208,10]),
  (scl [139,141],[165,179,158,159,164,163,171,35,166,169,178,154,157,162,233,8,29,16,23,24,26,2,236,237,147,238,6,45,52,89,204,225,241,242,11,203,167,5,161,222,223,7,66,68,10]),
  (scl [141],[157,154,178,169,166,35,162,179,165,171,163,164,227,243,19,25,27,30,2,236,8,170,71,72,183,39,177,7,40,173,69,70,6,180,102,103,104,82,12,13,176]),
  (scl [-128],[244,154,157,21]),
  (scl [-135],[244,154,157,28]),
  (scl [-136],[244,154,157,32]),
  (scl [-139],[244,154,157,34]),
  (scl [2],[245,35,166,169,178,2]),
  (scl [35],[247,162,8]),
  (scl [43],[249,170]),
  (scl [118],[249,250,183]),
  (scl [-32],[250,39]),
  (scl [-51],[250,67]),
  (scl [-52],[250,75]),
  (scl [33],[253,165,179,246,7]),
  (scl [53],[255,248,254,11]),
  (scl [18],[256,173]),
  (scl [119],[258,250,257,249,185]),
  (scl [117],[258,250,257,249,186]),
  (scl [101],[258,250,257,249,187]),
  (scl [100],[258,250,257,249,188]),
  (scl [120],[258,251,250,257,249,184]),
  ([],[262,261,259,263,252,260,1])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC2 : conflictTableC2.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC3 : conflictTableC3.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC4 : conflictTableC4.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC5 : conflictTableC5.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC6 : conflictTableC6.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC7 : conflictTableC7.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 127 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC2 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC3 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC4 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC5 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC6 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC7 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
theorem noModel (x : Row 7) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 127 x b) c) : False :=
  no_model rows 127 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K8L011
namespace FLTrial.K8L011
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 8) rows 127 s)
noncomputable def source0 : List Source := [
  .ray [0,3,4,5,7,8,9,10] [⟨100,-1⟩,⟨101,-1⟩,⟨119,-1⟩,⟨120,-1⟩,⟨118,-3⟩,⟨117,-1⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩],
  .fresh 3 [⟨13,1⟩,⟨14,1⟩],
  .fresh 4 [⟨15,1⟩],
  .fresh 5 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩,⟨19,1⟩,⟨20,-1⟩,⟨21,-1⟩,⟨22,-1⟩,⟨23,-1⟩],
  .fresh 6 [⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩],
  .fresh 7 [⟨30,1⟩,⟨31,1⟩,⟨32,-1⟩,⟨33,-1⟩],
  .fresh 8 [⟨34,1⟩,⟨35,-1⟩],
  .fresh 9 [⟨36,1⟩,⟨37,1⟩,⟨38,1⟩,⟨39,-1⟩,⟨40,-1⟩,⟨41,-1⟩,⟨42,-1⟩,⟨43,-1⟩,⟨44,-1⟩],
  .fresh 10 [⟨45,1⟩,⟨46,1⟩,⟨47,-1⟩,⟨48,-1⟩,⟨49,-1⟩,⟨50,-1⟩],
  .fresh 11 [⟨51,1⟩,⟨52,-1⟩,⟨53,-1⟩],
  .fresh 12 [⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩],
  .fresh 13 [⟨62,1⟩,⟨63,-1⟩,⟨64,-1⟩,⟨65,-1⟩],
  .capacity [0,3,4,6],
  .capacity [0,3,4,7],
  .capacity [0,3,4,8]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .capacity [0,3,4,9],
  .capacity [0,3,4,10],
  .capacity [0,3,4,11],
  .capacity [0,3,4,12],
  .capacity [0,3,4,13],
  .capacity [3,4,5,7],
  .capacity [3,4,5,8],
  .capacity [3,4,6,8],
  .capacity [3,4,6,11],
  .capacity [3,4,7,8],
  .capacity [3,4,7,11],
  .capacity [3,4,7,13],
  .capacity [3,4,8,10],
  .capacity [3,4,8,11],
  .capacity [3,4,8,12],
  .capacity [3,4,8,13]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [3,4,11,12],
  .capacity [3,4,11,13]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 8) rows 127 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
noncomputable def units : List Lit := scl [-1,7,12]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 127) ++ units.map (fun l => [l]) := by decide +kernel

theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 8))
    (h0 : a 0 = 0) (hg : (range 8).gcd a = 1) (hl : 14 ≤ a 7)
    (hseven : 8 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 127 (fun j => gap a j) (flagAssign a 8 127)) l) :
    17 ≤ (restrictedSumset ((range 8).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 8 127) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 127 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K8L011

namespace FLTrial.K8L111
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0],
  [1,0,-1,-1,0,0,0],
  [1,0,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0],
  [1,0,0,-1,-1,0,0],
  [1,0,0,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0],
  [1,0,0,0,-1,-1,0],
  [1,0,0,0,-1,-1,-1],
  [1,0,0,0,0,-1,0],
  [1,0,0,0,0,-1,-1],
  [1,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0],
  [1,1,0,-1,-1,0,0],
  [1,1,0,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [0,-1,0,1,0,0,0],
  [0,-1,0,1,1,0,0],
  [0,-1,0,1,1,1,0],
  [1,1,0,0,-1,0,0],
  [1,1,0,0,-1,-1,0],
  [1,1,0,0,-1,-1,-1],
  [0,-1,0,0,1,1,1],
  [0,-1,0,0,1,0,0],
  [0,-1,0,0,1,1,0],
  [1,1,0,0,0,-1,0],
  [1,1,0,0,0,-1,-1],
  [0,-1,0,0,0,1,1],
  [0,-1,0,0,0,1,0],
  [1,1,0,0,0,0,-1],
  [0,-1,0,0,0,0,1],
  [1,1,1,0,-1,0,0],
  [1,1,1,0,-1,-1,0],
  [1,1,1,0,-1,-1,-1],
  [0,-1,-1,0,1,1,1],
  [0,0,-1,0,1,1,1]
]
noncomputable def rowTableC2 : List (List Int) := [
  [0,-1,-1,0,1,0,0],
  [0,-1,-1,0,1,1,0],
  [0,0,-1,0,1,0,0],
  [0,0,-1,0,1,1,0],
  [1,1,1,0,0,-1,0],
  [1,1,1,0,0,-1,-1],
  [0,-1,-1,0,0,1,1],
  [0,0,-1,0,0,1,1],
  [0,-1,-1,0,0,1,0],
  [0,0,-1,0,0,1,0],
  [1,1,1,0,0,0,-1],
  [0,-1,-1,0,0,0,1],
  [0,0,-1,0,0,0,1],
  [1,1,1,1,0,-1,0],
  [1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,0,1,1],
  [0,0,-1,-1,0,1,1],
  [0,0,0,-1,0,1,1],
  [0,-1,-1,-1,0,1,0],
  [0,0,-1,-1,0,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,0,-1,0,1,0],
  [1,1,1,1,0,0,-1],
  [0,-1,-1,-1,0,0,1],
  [0,0,-1,-1,0,0,1],
  [0,0,0,-1,0,0,1],
  [1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,0,1],
  [0,0,0,-1,-1,0,1],
  [0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0],
  [2,-1,-1,0,0,0,0],
  [3,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1],
  [6,-1,-1,-1,-1,-1,0],
  [5,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,0,0,0]
]
noncomputable def rowTableC4 : List (List Int) := [
  [3,-1,-1,0,0,0,0],
  [2,-1,0,0,0,0,0],
  [1,-2,0,0,0,0,0],
  [1,-1,-1,0,0,0,0],
  [3,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,0,0],
  [4,-1,-1,0,0,0,0],
  [5,-1,-1,-1,0,0,0],
  [3,-1,0,0,0,0,0],
  [7,-2,-2,-2,-2,-2,-2],
  [3,-1,-1,-1,-1,-1,0],
  [5,-2,-2,-2,-2,0,0],
  [2,-1,-1,-1,0,0,0],
  [3,-2,-2,0,0,0,0],
  [1,-3,0,0,0,0,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [2,-3,-3,0,0,0,0],
  [1,-1,-1,-1,0,0,0],
  [4,-3,-3,-3,-3,0,0],
  [5,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,0],
  [4,-1,0,0,0,0,0],
  [5,-1,-1,0,0,0,0],
  [6,-1,-1,-1,0,0,0],
  [7,-1,-1,-1,-1,0,0],
  [4,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,0],
  [5,-2,-2,-2,0,0,0],
  [3,-1,-1,-1,-1,0,0],
  [3,-2,0,0,0,0,0],
  [7,-3,-3,-3,-3,-3,-3],
  [2,-1,-1,-1,-1,-1,0],
  [4,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,0,0]
]
noncomputable def rowTableC6 : List (List Int) := [
  [2,-3,0,0,0,0,0],
  [1,-4,0,0,0,0,0],
  [1,-2,-2,0,0,0,0],
  [3,-4,-4,-4,0,0,0],
  [1,-1,-1,-1,-1,0,0],
  [5,-4,-4,-4,-4,-4,0],
  [3,-2,-2,-2,-2,-2,-2]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6].flatten
noncomputable def rows (i : ℕ) : Row 7 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [131,13,14],
  scl [132,15],
  scl [134,24,25,26,27,28,29],
  scl [135,30,31,32,33],
  scl [136,34,35],
  scl [138,45,46,47,48,49,50],
  scl [139,51,52,53],
  scl [-131,-132,-134,-136],
  scl [-131,-132,-134,-139],
  scl [-131,-132,-135,-136],
  scl [-131,-132,-135,-139],
  scl [-131,-132,-136,-139],
  scl [-131,-132,-138,-139],
  scl [1],
  scl [7],
  scl [12]
]
noncomputable def baseTable : List Clause := [baseTableC0].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [15,12], ⟨0, 0, [(12,-1),(15,1)]⟩),
  (scl [35,32], ⟨0, 0, [(32,1),(35,-1)]⟩),
  (scl [47,1,-31], ⟨31, 1, [(1,1),(47,-1)]⟩),
  (scl [33,29], ⟨0, 0, [(29,1),(33,-1)]⟩),
  (scl [13,12], ⟨0, 0, [(12,-1),(13,1)]⟩),
  (scl [14,12], ⟨0, 0, [(12,-1),(14,1)]⟩),
  (scl [12,34], ⟨0, 0, [(12,-1),(34,1)]⟩),
  (scl [12,26], ⟨0, 0, [(12,-1),(26,1)]⟩),
  (scl [12,25], ⟨0, 0, [(12,-1),(25,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,-1)]⟩),
  (scl [12,30], ⟨0, 0, [(12,-1),(30,1)]⟩),
  (scl [48,1,12,35,33,28], ⟨0, 0, [(1,1),(12,-1),(48,-1)]⟩),
  (scl [50,1,-13], ⟨13, 1, [(1,1),(50,-1)]⟩),
  (scl [45,33], ⟨0, 0, [(33,1),(45,1)]⟩),
  (scl [51,35], ⟨0, 0, [(35,1),(51,1)]⟩),
  (scl [49,33], ⟨0, 0, [(33,1),(49,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [35,27], ⟨0, 0, [(27,1),(35,-1)]⟩),
  (scl [7,24], ⟨0, 0, [(7,-1),(24,1)]⟩),
  (scl [51,1,32], ⟨0, 0, [(32,1),(51,1)]⟩),
  (scl [52,1,-34], ⟨34, 1, [(1,1),(52,-1)]⟩),
  (scl [12,31], ⟨0, 0, [(12,-1),(31,1)]⟩),
  (scl [1,46,12,28], ⟨0, 0, [(1,1),(12,-2),(46,1)]⟩),
  (scl [51,1,12,33,28], ⟨0, 0, [(12,-1),(51,1)]⟩),
  (scl [53,1,12], ⟨0, 0, [(1,1),(12,-1),(53,-1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-15],[16,17]),
  (scl [132],[41,2]),
  (scl [-47,31],[14,19]),
  (scl [-13],[16,21]),
  (scl [-14],[16,22]),
  (scl [131],[45,44,1]),
  (scl [-34],[16,23]),
  (scl [-26],[16,24]),
  (scl [-25],[16,25]),
  (scl [-30],[16,27]),
  (scl [-48,-35,-33,-28],[14,16,28]),
  (scl [-50],[14,44,29]),
  (scl [-24],[15,34]),
  (scl [-51,-32],[14,35]),
  (scl [-52],[14,47,36]),
  (scl [-31],[16,37]),
  (scl [-47],[56,43]),
  (scl [-46,-28],[14,16,38]),
  (scl [-51,-33,-28],[14,16,39]),
  (scl [-53],[14,16,40]),
  (scl [-51],[47,46,42,56,50,53,48,49,31,54,5,8,10,4,20,26,59,3]),
  (scl [139],[61,55,60,7]),
  (scl [-134],[62,42,46,9]),
  (scl [-135],[62,42,46,11]),
  (scl [-136],[62,42,46,12]),
  (scl [-138],[62,42,46,13]),
  (scl [35],[65,47,5]),
  (scl [-32],[67,18])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-27],[67,33]),
  (scl [33],[68,50,56,64,4]),
  (scl [-29],[70,20]),
  (scl [-45],[70,30]),
  (scl [-49],[70,32]),
  (scl [28],[71,49,48,53,63,69,3]),
  (scl [-46],[74,58]),
  (scl [-48],[74,67,70,51]),
  ([],[75,76,66,57,72,73,52,6])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 127) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 127 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 127 row (List.all_eq_true.mp okconflictTableC1 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
theorem noModel (x : Row 7) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 127 x b) c) : False :=
  no_model rows 127 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K8L111
namespace FLTrial.K8L111
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 8) rows 127 s)
noncomputable def source0 : List Source := [
  .fresh 3 [⟨13,1⟩,⟨14,1⟩],
  .fresh 4 [⟨15,1⟩],
  .fresh 6 [⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩],
  .fresh 7 [⟨30,1⟩,⟨31,1⟩,⟨32,-1⟩,⟨33,-1⟩],
  .fresh 8 [⟨34,1⟩,⟨35,-1⟩],
  .fresh 10 [⟨45,1⟩,⟨46,1⟩,⟨47,-1⟩,⟨48,-1⟩,⟨49,-1⟩,⟨50,-1⟩],
  .fresh 11 [⟨51,1⟩,⟨52,-1⟩,⟨53,-1⟩],
  .capacity [3,4,6,8],
  .capacity [3,4,6,11],
  .capacity [3,4,7,8],
  .capacity [3,4,7,11],
  .capacity [3,4,8,11],
  .capacity [3,4,10,11]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 8) rows 127 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
noncomputable def units : List Lit := scl [1,7,12]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 127) ++ units.map (fun l => [l]) := by decide +kernel

theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 8))
    (h0 : a 0 = 0) (hg : (range 8).gcd a = 1) (hl : 14 ≤ a 7)
    (hseven : 8 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 127 (fun j => gap a j) (flagAssign a 8 127)) l) :
    17 ≤ (restrictedSumset ((range 8).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 8 127) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 127 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K8L111

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K8L100_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L100.rows 127 (fun j => gap a j) (flagAssign a 8 127) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L100.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L100_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L100.rows 127 (fun j => gap a j) (flagAssign a 8 127) 7 = true ↔ a 1 + a 3 = a 5 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L100.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(3,1),(5,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L100_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L100.rows 127 (fun j => gap a j) (flagAssign a 8 127) 12 = true ↔ a 1 + a 4 = a 7 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L100.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(4,1),(7,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L110_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L110.rows 127 (fun j => gap a j) (flagAssign a 8 127) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L110.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L110_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L110.rows 127 (fun j => gap a j) (flagAssign a 8 127) 7 = true ↔ a 1 + a 3 = a 5 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L110.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(3,1),(5,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L110_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L110.rows 127 (fun j => gap a j) (flagAssign a 8 127) 12 = true ↔ a 1 + a 4 = a 7 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L110.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(4,1),(7,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L011_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L011.rows 127 (fun j => gap a j) (flagAssign a 8 127) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L011.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L011_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L011.rows 127 (fun j => gap a j) (flagAssign a 8 127) 7 = true ↔ a 1 + a 3 = a 5 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L011.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(3,1),(5,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L011_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L011.rows 127 (fun j => gap a j) (flagAssign a 8 127) 12 = true ↔ a 1 + a 4 = a 7 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L011.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(4,1),(7,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L111_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L111.rows 127 (fun j => gap a j) (flagAssign a 8 127) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L111.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L111_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L111.rows 127 (fun j => gap a j) (flagAssign a 8 127) 7 = true ↔ a 1 + a 3 = a 5 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L111.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(3,1),(5,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K8L111_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K8L111.rows 127 (fun j => gap a j) (flagAssign a 8 127) 12 = true ↔ a 1 + a 4 = a 7 := by
  have hv := atom_iff (k := 8) (by decide) FLTrial.K8L111.rows 127 a h0
    (flagAssign a 8 127) [(1,1),(4,1),(7,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S8_b : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 8) → a 0 = 0 → (Finset.range 8).gcd a = 1 → 14 ≤ a 7 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 5) ∧ ¬ (a 1 + a 4 = a 7)) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 5 ∧ ¬ (a 1 + a 4 = a 7)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 5 ∧ a 1 + a 4 = a 7) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 5 ∧ a 1 + a 4 = a 7)) →
    17 ≤ (restrictedSumset ((Finset.range 8).image a)).card := by
  intro a ha h0 hg hl hb
  rcases hb with h0 | h1 | h2 | h3
  · obtain ⟨c0, c1, c2⟩ := h0
    apply FLTrial.K8L100.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,true), (7,false), (12,false)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact (br_K8L100_1 a h0).2 c0
    · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K8L100_7 a h0).1 h))
    · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K8L100_12 a h0).1 h))
  · obtain ⟨c0, c1, c2⟩ := h1
    apply FLTrial.K8L110.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,true), (7,true), (12,false)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact (br_K8L110_1 a h0).2 c0
    · exact (br_K8L110_7 a h0).2 c1
    · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K8L110_12 a h0).1 h))
  · obtain ⟨c0, c1, c2⟩ := h2
    apply FLTrial.K8L011.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,false), (7,true), (12,true)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K8L011_1 a h0).1 h))
    · exact (br_K8L011_7 a h0).2 c1
    · exact (br_K8L011_12 a h0).2 c2
  · obtain ⟨c0, c1, c2⟩ := h3
    apply FLTrial.K8L111.orderedBase a ha h0 hg hl (by omega)
    intro lit hmem
    change lit ∈ [(1,true), (7,true), (12,true)] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact (br_K8L111_1 a h0).2 c0
    · exact (br_K8L111_7 a h0).2 c1
    · exact (br_K8L111_12 a h0).2 c2

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H3_R1.H2 := FLTrial.Step.S8_b
