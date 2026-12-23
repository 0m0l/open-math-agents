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
namespace FLTrial.K9L0111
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
  scl [-127,-139,-138,-137,-136,-135,-134],
  scl [-127,-139,-138,-137,-136,-135,-148],
  scl [-127,-139,-138,-137,-150,-149,-148],
  scl [-127,-153,-152,-151,-150,-149,-148],
  scl [-140,-153,-152,-151,-150,-149,-148],
  scl [-127,-139,-138,-137,-136,-135,-168],
  scl [-127,-139,-138,-137,-150,-149,-168],
  scl [-127,-153,-152,-151,-150,-149,-168],
  scl [-127,-171,-172,-173,-170,-169,-168],
  scl [-140,-153,-152,-151,-150,-149,-168],
  scl [-140,-171,-172,-173,-170,-169,-168],
  scl [-154,-171,-172,-173,-170,-169,-168],
  scl [223,1,2,3,4,5,6],
  scl [226,16,17,18],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51]
]
noncomputable def baseTableC1 : List Clause := [
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [240,102,103,104,105],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-223,-226,-228,-229,-230],
  scl [-223,-226,-228,-229,-231],
  scl [-223,-226,-228,-229,-232],
  scl [-223,-226,-228,-229,-233],
  scl [-223,-226,-228,-229,-234],
  scl [-223,-226,-228,-229,-235],
  scl [-223,-226,-228,-229,-236],
  scl [-223,-226,-228,-229,-237],
  scl [-223,-226,-228,-229,-240],
  scl [-223,-226,-228,-229,-242],
  scl [-223,-226,-228,-229,-243],
  scl [-223,-226,-228,-230,-231]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-226,-228,-230,-232],
  scl [-223,-226,-228,-230,-233],
  scl [-223,-226,-228,-230,-236],
  scl [-223,-226,-228,-230,-237],
  scl [-223,-226,-228,-230,-240],
  scl [-223,-226,-228,-231,-232],
  scl [-223,-226,-228,-231,-233],
  scl [-223,-226,-228,-231,-234],
  scl [-223,-226,-228,-231,-235],
  scl [-223,-226,-228,-231,-236],
  scl [-223,-226,-228,-231,-237],
  scl [-223,-226,-228,-231,-240],
  scl [-223,-226,-228,-231,-242],
  scl [-223,-226,-228,-232,-233],
  scl [-223,-226,-228,-232,-235],
  scl [-223,-226,-228,-232,-236],
  scl [-223,-226,-228,-232,-237],
  scl [-223,-226,-228,-232,-240],
  scl [-223,-226,-228,-232,-242],
  scl [-223,-226,-228,-232,-243]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-226,-228,-233,-234],
  scl [-223,-226,-228,-233,-235],
  scl [-223,-226,-228,-233,-236],
  scl [-223,-226,-228,-233,-237],
  scl [-223,-226,-228,-233,-238],
  scl [-223,-226,-228,-233,-240],
  scl [-223,-226,-228,-233,-242],
  scl [-223,-226,-228,-233,-243],
  scl [-223,-226,-228,-234,-237],
  scl [-223,-226,-228,-234,-240],
  scl [-223,-226,-228,-235,-237],
  scl [-223,-226,-228,-236,-237],
  scl [-223,-226,-228,-236,-240],
  scl [-223,-226,-228,-237,-240],
  scl [-223,-226,-229,-232,-233],
  scl [-223,-226,-230,-232,-233],
  scl [-223,-226,-230,-233,-237],
  scl [-223,-226,-231,-232,-233],
  scl [-223,-226,-231,-233,-237],
  scl [-223,-226,-231,-234,-237]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-226,-231,-235,-237],
  scl [-223,-226,-231,-236,-237],
  scl [-223,-226,-231,-237,-243],
  scl [-223,-226,-231,-242,-243],
  scl [-223,-226,-232,-233,-234],
  scl [-223,-226,-232,-233,-235],
  scl [-223,-226,-232,-233,-236],
  scl [-223,-226,-232,-233,-237],
  scl [-223,-226,-232,-233,-242],
  scl [-223,-226,-233,-234,-237],
  scl [-223,-226,-233,-235,-237],
  scl [-223,-226,-233,-236,-237],
  scl [-223,-226,-233,-236,-243],
  scl [-223,-226,-233,-237,-243],
  scl [-223,-226,-234,-236,-237],
  scl [-223,-226,-234,-237,-243],
  scl [-223,-226,-235,-236,-237],
  scl [-223,-226,-236,-237,-238],
  scl [-223,-226,-236,-237,-243],
  scl [-223,-226,-237,-240,-243]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-226,-237,-242,-243],
  scl [-223,-228,-229,-230,-231],
  scl [-223,-228,-229,-231,-236],
  scl [-223,-228,-229,-232,-233],
  scl [-223,-228,-229,-233,-236],
  scl [-223,-228,-229,-233,-237],
  scl [-223,-228,-229,-233,-240],
  scl [-223,-228,-229,-240,-242],
  scl [-223,-228,-230,-231,-232],
  scl [-223,-228,-230,-231,-233],
  scl [-223,-228,-230,-231,-234],
  scl [-223,-228,-230,-231,-235],
  scl [-223,-228,-230,-231,-236],
  scl [-223,-228,-230,-231,-237],
  scl [-223,-228,-230,-231,-240],
  scl [-223,-228,-230,-231,-242],
  scl [-223,-228,-230,-232,-233],
  scl [-223,-228,-230,-232,-242],
  scl [-223,-228,-230,-233,-236],
  scl [-223,-228,-230,-233,-237]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-223,-228,-231,-232,-233],
  scl [-223,-228,-231,-232,-235],
  scl [-223,-228,-231,-232,-237],
  scl [-223,-228,-231,-232,-240],
  scl [-223,-228,-231,-233,-234],
  scl [-223,-228,-231,-233,-235],
  scl [-223,-228,-231,-233,-236],
  scl [-223,-228,-231,-233,-237],
  scl [-223,-228,-231,-234,-236],
  scl [-223,-228,-231,-234,-237],
  scl [-223,-228,-231,-234,-240],
  scl [-223,-228,-231,-235,-236],
  scl [-223,-228,-231,-235,-237],
  scl [-223,-228,-231,-236,-237],
  scl [-223,-228,-231,-236,-240],
  scl [-223,-228,-232,-233,-234],
  scl [-223,-228,-232,-233,-235],
  scl [-223,-228,-232,-233,-236],
  scl [-223,-228,-232,-233,-237],
  scl [-223,-228,-232,-233,-240]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-223,-228,-232,-234,-237],
  scl [-223,-228,-232,-235,-237],
  scl [-223,-228,-232,-236,-237],
  scl [-223,-228,-232,-236,-240],
  scl [-223,-228,-232,-237,-240],
  scl [-223,-228,-232,-237,-242],
  scl [-223,-228,-233,-234,-235],
  scl [-223,-228,-233,-234,-237],
  scl [-223,-228,-233,-234,-240],
  scl [-223,-228,-233,-235,-236],
  scl [-223,-228,-233,-235,-237],
  scl [-223,-228,-233,-235,-242],
  scl [-223,-228,-233,-236,-237],
  scl [-223,-228,-233,-236,-240],
  scl [-223,-228,-233,-236,-243],
  scl [-223,-228,-233,-237,-240],
  scl [-223,-228,-233,-240,-242],
  scl [-223,-228,-234,-237,-240],
  scl [-223,-228,-235,-236,-237],
  scl [-223,-228,-235,-236,-240]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-223,-228,-235,-237,-240],
  scl [-223,-228,-236,-237,-240],
  scl [-223,-228,-236,-240,-242],
  scl [-223,-228,-240,-242,-243],
  scl [-223,-229,-230,-232,-233],
  scl [-223,-229,-232,-233,-237],
  scl [-223,-230,-231,-232,-233],
  scl [-223,-230,-232,-233,-237],
  scl [-223,-231,-232,-233,-234],
  scl [-223,-231,-232,-233,-235],
  scl [-223,-231,-232,-233,-237],
  scl [-223,-232,-233,-234,-237],
  scl [-223,-232,-233,-235,-236],
  scl [-223,-232,-233,-235,-237],
  scl [-223,-232,-233,-236,-237],
  scl [-223,-232,-233,-237,-240],
  scl [-223,-232,-233,-237,-243],
  scl [-223,-233,-235,-236,-237],
  scl [-223,-234,-235,-236,-237],
  scl [-223,-236,-237,-242,-243]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-226,-228,-230,-237,-243],
  scl [-226,-230,-232,-233,-243],
  scl [-228,-231,-232,-233,-242],
  scl [-228,-233,-236,-237,-243],
  scl [-228,-233,-237,-242,-243],
  scl [-1],
  scl [7],
  scl [12],
  scl [19]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [75,74], ⟨0, 0, [(74,1),(75,1)]⟩),
  (scl [19,17], ⟨0, 0, [(17,-1),(19,1)]⟩),
  (scl [22,7], ⟨0, 0, [(7,-1),(22,1)]⟩),
  (scl [43,26,12,7], ⟨0, 0, [(7,1),(26,-1),(43,-1)]⟩),
  (scl [43,31,21,12,7], ⟨0, 0, [(12,1),(21,-1),(31,1),(43,-1)]⟩),
  (scl [28,7,-127], ⟨127, 1, [(7,1),(28,1)]⟩),
  (scl [51,21,7,-28], ⟨28, 1, [(7,-1),(21,1),(51,1)]⟩),
  (scl [49,19,7,-28], ⟨28, 1, [(7,-1),(19,1),(49,1)]⟩),
  (scl [41,24,19,12,7], ⟨0, 0, [(7,1),(19,-1),(24,-1),(41,1)]⟩),
  (scl [24,16,12,7,-140], ⟨140, 1, [(7,1),(12,1),(16,1),(24,-1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [41,36,21,12], ⟨0, 0, [(36,1),(41,1)]⟩),
  (scl [32,12], ⟨0, 0, [(12,-1),(32,1)]⟩),
  (scl [46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [48,37,21,19,12], ⟨0, 0, [(12,-1),(19,1),(37,-1),(48,1)]⟩),
  (scl [33,16,12,-127], ⟨127, 1, [(12,1),(16,1),(33,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,29,16], ⟨0, 0, [(16,-1),(29,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [19,7,-101], ⟨101, 1, [(7,1),(19,-1)]⟩),
  (scl [16,7,-92], ⟨92, 1, [(7,1),(16,-1)]⟩),
  (scl [34,19,7,-24], ⟨24, 1, [(7,1),(19,-1),(34,1)]⟩),
  (scl [23,12,-28], ⟨28, 1, [(12,1),(23,-1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [38,7,-24], ⟨24, 1, [(7,1),(38,-1)]⟩),
  (scl [43,27,12,7], ⟨0, 0, [(27,1),(43,-1)]⟩),
  (scl [48,30,21,19,12,7], ⟨0, 0, [(7,1),(12,1),(19,-1),(21,-1),(30,1),(48,-1)]⟩),
  (scl [50,48,19], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [41,38,19], ⟨0, 0, [(19,-1),(38,1),(41,1)]⟩),
  (scl [43,24,21,12,7], ⟨0, 0, [(7,-1),(12,-1),(21,1),(24,1),(43,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [37,30,7], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [37,24,7], ⟨0, 0, [(7,1),(24,-1),(37,-1)]⟩),
  (scl [19,18], ⟨0, 0, [(18,-1),(19,1)]⟩),
  (scl [2,7], ⟨0, 0, [(2,-1),(7,1)]⟩),
  (scl [44,25,12,7], ⟨0, 0, [(7,1),(25,-1),(44,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [75,55,16,12], ⟨0, 0, [(12,1),(55,-1),(75,-1)]⟩),
  (scl [75,57,140,16,12], ⟨0, 0, [(57,1),(75,-1),(140,1)]⟩),
  (scl [75,63,50,16,12], ⟨0, 0, [(12,1),(50,-1),(63,1),(75,-1)]⟩),
  (scl [57,68,12], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [60,70,12], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [77,54,16,12], ⟨0, 0, [(12,1),(54,-1),(77,-1)]⟩),
  (scl [63,51,66,12], ⟨0, 0, [(51,1),(63,1),(66,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [74,81,45,16], ⟨0, 0, [(45,1),(74,1),(81,1)]⟩),
  (scl [81,102,140,7], ⟨0, 0, [(81,1),(102,1),(140,1)]⟩),
  (scl [104,81,7], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [140,12,7,-29], ⟨29, 1, [(7,-1),(12,-1),(140,1)]⟩),
  (scl [45,12,-34], ⟨34, 1, [(12,1),(45,-1)]⟩),
  (scl [81,-61,48,45,16,12], ⟨61, 1, [(12,-1),(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [80,140,21], ⟨0, 0, [(21,-2),(80,-2),(140,1)]⟩),
  (scl [137,12,7,-139], ⟨139, 1, [(7,-1),(12,-1),(137,1)]⟩),
  (scl [81,140,21,12,7,-137], ⟨137, 1, [(7,1),(12,1),(21,1),(81,1),(140,1)]⟩),
  (scl [21,16,-126], ⟨126, 1, [(16,1),(21,-1)]⟩),
  (scl [-1,140,137,12,7], ⟨1, 1, [(7,-1),(12,-1),(137,1),(140,-1)]⟩),
  (scl [140,49,12,7,-114], ⟨114, 1, [(7,1),(12,1),(49,1),(140,-1)]⟩),
  (scl [139,12,7,-137], ⟨137, 1, [(7,1),(12,1),(139,1)]⟩),
  (scl [136,16,12,7,-139], ⟨139, 1, [(7,-1),(12,-1),(16,-1),(136,1)]⟩),
  (scl [75,95,7], ⟨0, 0, [(75,1),(95,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [55,140,41,21,12,7,-168], ⟨168, 1, [(7,1),(12,2),(21,2),(41,2),(55,-1),(140,2)]⟩),
  (scl [60,140,41,12,7,-151], ⟨151, 1, [(7,1),(12,2),(41,1),(60,1),(140,1)]⟩),
  (scl [-60,168,140,41,21,12,7], ⟨60, 1, [(7,-1),(12,-2),(21,-1),(41,-2),(140,-2),(168,1)]⟩),
  (scl [97,-60,140,21,16,12,7], ⟨60, 1, [(7,-1),(12,-1),(16,-1),(21,1),(97,1),(140,1)]⟩),
  (scl [76,63,21,16,12], ⟨0, 0, [(16,1),(21,-1),(63,1),(76,-1)]⟩),
  (scl [-86,56,140,12,7], ⟨86, 1, [(7,1),(12,1),(56,1),(140,-1)]⟩),
  (scl [42,21,12,-34], ⟨34, 1, [(12,1),(21,-1),(42,1)]⟩),
  (scl [55,140,16,12,7,-97], ⟨97, 1, [(7,1),(12,1),(16,1),(55,-1),(140,-1)]⟩),
  (scl [62,140,16,12,-153], ⟨153, 1, [(12,1),(16,1),(62,1),(140,1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [74,55,16,12], ⟨0, 0, [(55,-1),(74,1)]⟩),
  (scl [77,55,16,12], ⟨0, 0, [(16,1),(55,-1),(77,-1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [72,57,12], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [76,68,16], ⟨0, 0, [(68,1),(76,-1)]⟩),
  (scl [75,42,16], ⟨0, 0, [(16,1),(42,-1),(75,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [80,42,19,16], ⟨0, 0, [(16,1),(42,-1),(80,-1)]⟩),
  (scl [153,19,16,12,7,-149], ⟨149, 1, [(7,1),(12,1),(16,1),(19,1),(153,1)]⟩),
  (scl [63,140,19,16,12,7,-169], ⟨169, 1, [(7,1),(12,2),(16,2),(19,2),(63,1),(140,1)]⟩),
  (scl [63,140,42,19,16,12,7,-168], ⟨168, 1, [(7,1),(12,2),(16,1),(19,1),(42,1),(63,1),(140,2)]⟩),
  (scl [63,140,19,16,12,7,-172], ⟨172, 1, [(7,1),(12,1),(16,1),(19,1),(63,1),(140,1)]⟩),
  (scl [63,140,19,16,12,7,-170], ⟨170, 1, [(7,1),(12,2),(16,2),(19,1),(63,1),(140,1)]⟩),
  (scl [63,140,19,16,12,7,-173], ⟨173, 1, [(7,1),(12,2),(16,1),(19,1),(63,1),(140,1)]⟩),
  (scl [63,140,19,16,12,-171], ⟨171, 1, [(12,1),(16,1),(19,1),(63,1),(140,1)]⟩),
  (scl [65,140,19,16], ⟨0, 0, [(16,-1),(19,-1),(65,1),(140,1)]⟩),
  (scl [70,140,19,16], ⟨0, 0, [(16,-1),(19,-1),(70,-1),(140,1)]⟩),
  (scl [76,67,140,16], ⟨0, 0, [(16,-1),(67,-1),(76,1),(140,1)]⟩),
  (scl [72,140,19,16,12,7,-149], ⟨149, 1, [(7,1),(12,1),(16,2),(19,2),(72,1),(140,1)]⟩),
  (scl [72,140,42,19,16,12,7,-148], ⟨148, 1, [(7,1),(12,1),(16,1),(19,1),(42,1),(72,1),(140,2)]⟩),
  (scl [72,140,19,16,7,-152], ⟨152, 1, [(7,1),(16,1),(19,1),(72,1),(140,1)]⟩),
  (scl [72,140,19,16,12,7,-150], ⟨150, 1, [(7,1),(12,1),(16,2),(19,1),(72,1),(140,1)]⟩),
  (scl [72,140,19,16,12,7,-151], ⟨151, 1, [(7,1),(12,1),(16,1),(19,1),(72,1),(140,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [72,-62,19,12], ⟨62, 1, [(12,-1),(19,1),(72,1)]⟩),
  (scl [77,140,19], ⟨0, 0, [(19,-2),(77,-2),(140,1)]⟩),
  (scl [76,57,16,12], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [71,57,21,19,12], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [-60,138,19,16,12,7], ⟨60, 1, [(7,-1),(12,-1),(16,-1),(19,-1),(138,1)]⟩),
  (scl [60,19,16,12,7,-138], ⟨138, 1, [(7,1),(12,1),(16,1),(19,1),(60,1)]⟩),
  (scl [138,7,-139], ⟨139, 1, [(7,-1),(138,1)]⟩),
  (scl [102,152,21], ⟨0, 0, [(21,-1),(102,1),(152,1)]⟩),
  (scl [21,19,12,7,-110], ⟨110, 1, [(7,1),(12,1),(19,-1),(21,-1)]⟩),
  (scl [152,21,19,16,12,-148], ⟨148, 1, [(12,1),(16,1),(19,1),(21,1),(152,1)]⟩),
  (scl [80,103,7], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [80,102,7], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,68,140,19,16], ⟨0, 0, [(68,1),(80,-1),(140,1)]⟩),
  (scl [79,67,19,16], ⟨0, 0, [(67,1),(79,1)]⟩),
  (scl [80,67,19,16], ⟨0, 0, [(67,1),(80,-1)]⟩),
  (scl [80,105,153,7], ⟨0, 0, [(7,-4),(80,-4),(105,4),(153,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [51,105,140,7], ⟨0, 0, [(7,-1),(51,-1),(105,1),(140,1)]⟩),
  (scl [119,140,50,12,7], ⟨0, 0, [(7,-1),(12,-1),(50,1),(119,1),(140,1)]⟩),
  (scl [116,153,140,50,12,7], ⟨0, 0, [(50,-1),(116,1),(140,-1),(153,1)]⟩),
  (scl [120,140,50,12], ⟨0, 0, [(12,-1),(50,1),(120,1),(140,1)]⟩),
  (scl [79,66,19,16], ⟨0, 0, [(66,-1),(79,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [81,118,12,7], ⟨0, 0, [(81,1),(118,-1)]⟩),
  (scl [80,120,139,12], ⟨0, 0, [(12,-3),(80,-3),(120,3),(139,1)]⟩),
  (scl [80,117,12,7], ⟨0, 0, [(80,1),(117,-1)]⟩),
  (scl [80,19,7,-96], ⟨96, 1, [(7,1),(19,-1),(80,1)]⟩),
  (scl [80,139,136,19,-168], ⟨168, 1, [(19,1),(80,-1),(136,1),(139,1)]⟩),
  (scl [79,121,139,136], ⟨0, 0, [(79,-1),(121,1)]⟩),
  (scl [79,122,139,136], ⟨0, 0, [(79,-3),(122,-3),(136,1),(139,-1)]⟩),
  (scl [79,19,7,-95], ⟨95, 1, [(7,-1),(19,1),(79,1)]⟩),
  (scl [51,149,140,-168], ⟨168, 1, [(51,-1),(140,1),(149,1)]⟩),
  (scl [104,117,140,12], ⟨0, 0, [(104,1),(117,-1),(140,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [104,118,12], ⟨0, 0, [(104,1),(118,-1)]⟩),
  (scl [56,81,41,12], ⟨0, 0, [(41,1),(56,1),(81,-1)]⟩),
  (scl [75,97,140,7], ⟨0, 0, [(7,-1),(75,-1),(97,1),(140,1)]⟩),
  (scl [150,16,12,7,-153], ⟨153, 1, [(7,-1),(12,-1),(16,-1),(150,1)]⟩),
  (scl [67,119,140,45,16,12,7,-150], ⟨150, 1, [(7,2),(12,2),(16,1),(45,-1),(67,1),(119,-1),(140,1)]⟩),
  (scl [150,-72,140,45,16,12,7], ⟨72, 1, [(7,-1),(12,-1),(16,-1),(45,1),(140,-2),(150,1)]⟩),
  (scl [66,-85,7], ⟨85, 1, [(7,1),(66,-1)]⟩),
  (scl [56,104,45,12,7], ⟨0, 0, [(45,-1),(56,1),(104,-1)]⟩),
  (scl [104,171,140,47,45,16,7], ⟨0, 0, [(16,-1),(45,-1),(47,-1),(104,-1),(140,-1),(171,1)]⟩),
  (scl [102,140,47,45,16,7], ⟨0, 0, [(16,-1),(45,-1),(47,-1),(102,1),(140,1)]⟩),
  (scl [103,140,47,45,16,7], ⟨0, 0, [(16,-1),(45,-1),(47,-1),(103,-1),(140,1)]⟩),
  (scl [54,45,12], ⟨0, 0, [(12,-1),(45,1),(54,1)]⟩),
  (scl [52,12], ⟨0, 0, [(12,-1),(52,1)]⟩),
  (scl [127,58,12], ⟨0, 0, [(12,-1),(58,-1),(127,1)]⟩),
  (scl [71,56,47,12], ⟨0, 0, [(47,1),(56,1),(71,-1)]⟩),
  (scl [70,34,12], ⟨0, 0, [(12,1),(34,-1),(70,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [59,30,7], ⟨0, 0, [(30,1),(59,-1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [74,63,50,16,12], ⟨0, 0, [(50,-1),(63,1),(74,1)]⟩),
  (scl [74,55,12], ⟨0, 0, [(55,-1),(74,1)]⟩),
  (scl [75,55,12], ⟨0, 0, [(12,1),(55,-1),(75,-1)]⟩),
  (scl [53,24,7], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [59,24,7], ⟨0, 0, [(7,1),(24,-1),(59,-1)]⟩),
  (scl [58,24,7], ⟨0, 0, [(7,1),(24,-1),(58,-1)]⟩),
  (scl [76,56,127,12], ⟨0, 0, [(12,1),(56,1),(76,-1),(127,-1)]⟩),
  (scl [74,56,12], ⟨0, 0, [(56,1),(74,1)]⟩),
  (scl [69,24,12,7], ⟨0, 0, [(7,1),(24,-1),(69,-1)]⟩),
  (scl [60,77,12], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [57,51,127,64,12], ⟨0, 0, [(57,1),(64,1)]⟩),
  (scl [75,63,50,12], ⟨0, 0, [(12,1),(50,-1),(63,1),(75,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [76,63,51,127,12], ⟨0, 0, [(12,1),(51,1),(63,1),(76,-1),(127,-1)]⟩),
  (scl [75,63,51,12], ⟨0, 0, [(51,1),(63,1),(75,-1)]⟩),
  (scl [37,25,7], ⟨0, 0, [(7,1),(25,-1),(37,-1)]⟩),
  (scl [62,102,50,16,12,7], ⟨0, 0, [(50,-1),(102,1)]⟩),
  (scl [53,127,16,12], ⟨0, 0, [(12,-1),(16,-1),(53,1),(127,1)]⟩),
  (scl [127,12,7,-23], ⟨23, 1, [(7,1),(12,1),(127,-1)]⟩),
  (scl [127,12,-37], ⟨37, 1, [(12,-1),(127,1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [77,16,7,-89], ⟨89, 1, [(7,1),(16,-1),(77,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [59,16,12,7,-130], ⟨130, 1, [(7,1),(12,2),(16,1),(59,1)]⟩),
  (scl [127,-1,130,12,7], ⟨1, 1, [(7,-1),(12,-1),(127,-1),(130,1)]⟩),
  (scl [72,75,51,16], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [51,127,81,-71,16], ⟨71, 1, [(16,-1),(51,-1),(81,1),(127,1)]⟩),
  (scl [51,127,81,12,7,-130], ⟨130, 1, [(7,1),(12,1),(51,-1),(81,1),(127,2)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [51,127,85,-70,7], ⟨70, 1, [(7,-1),(51,-1),(85,1),(127,1)]⟩),
  (scl [74,127,115,81,12], ⟨0, 0, [(12,-1),(74,1),(81,1),(115,1)]⟩),
  (scl [74,-84,16,7], ⟨84, 1, [(7,-1),(16,1),(74,1)]⟩),
  (scl [-74,96,7], ⟨74, 1, [(7,1),(96,-1)]⟩),
  (scl [44,24,7], ⟨0, 0, [(7,1),(24,-1),(44,-1)]⟩),
  (scl [64,24,7], ⟨0, 0, [(24,-1),(64,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [60,39], ⟨0, 0, [(39,1),(60,-1)]⟩),
  (scl [54,39], ⟨0, 0, [(39,1),(54,1)]⟩),
  (scl [81,55,39], ⟨0, 0, [(39,1),(55,1),(81,1)]⟩),
  (scl [81,103,7], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [55,36], ⟨0, 0, [(36,1),(55,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [3,7], ⟨0, 0, [(3,-1),(7,1)]⟩),
  (scl [4,7], ⟨0, 0, [(4,-1),(7,1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [44,35,12], ⟨0, 0, [(12,1),(35,-1),(44,-1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [5,12], ⟨0, 0, [(5,-1),(12,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [41,30,19], ⟨0, 0, [(19,-1),(30,1),(41,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [44,19,-41], ⟨41, 1, [(19,1),(44,-1)]⟩),
  (scl [110,-47,37,28,21,19], ⟨47, 2, [(19,1),(21,1),(28,-1),(37,-1),(110,-1)]⟩),
  (scl [49,44,19,-16], ⟨16, 1, [(19,1),(44,-1),(49,1)]⟩),
  (scl [-44,41,19], ⟨44, 1, [(19,1),(41,-1)]⟩),
  (scl [92,40,28], ⟨0, 0, [(28,1),(40,1),(92,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [40,25,19], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [47,21,19,-127], ⟨127, 1, [(19,1),(21,1),(47,-1)]⟩),
  (scl [65,44,19], ⟨0, 0, [(19,-1),(44,1),(65,1)]⟩),
  (scl [-1,129,47,37,23,21,19], ⟨1, 1, [(19,-1),(21,-1),(23,-1),(37,-1),(47,1),(129,1)]⟩),
  (scl [66,-1,44,21,19], ⟨1, 1, [(19,1),(21,1),(44,-1),(66,-1)]⟩),
  (scl [64,40], ⟨0, 0, [(40,-1),(64,1)]⟩),
  (scl [63,69,49,37,19], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [57,65,49,37,21,19], ⟨0, 0, [(57,1),(65,1)]⟩),
  (scl [57,69,49,37,21,19], ⟨0, 0, [(57,1),(69,-1)]⟩),
  (scl [53,33], ⟨0, 0, [(33,-1),(53,1)]⟩),
  (scl [65,49,16], ⟨0, 0, [(16,-1),(49,1),(65,1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [51,69,21,16], ⟨0, 0, [(16,-1),(21,1),(51,1),(69,-1)]⟩),
  (scl [77,44,19,16], ⟨0, 0, [(16,1),(19,-1),(44,1),(77,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [41,19,16,-127], ⟨127, 1, [(16,1),(19,1),(41,-1)]⟩),
  (scl [68,81,19,16], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [105,50,28], ⟨0, 0, [(28,1),(50,1),(105,1)]⟩),
  (scl [81,102,41,28,19,16], ⟨0, 0, [(81,1),(102,1)]⟩),
  (scl [57,81,19,16], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,21,19,16,-140], ⟨140, 1, [(16,1),(19,1),(21,1),(42,-1)]⟩),
  (scl [80,127,21], ⟨0, 0, [(21,-1),(80,-1),(127,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [60,75,51,37], ⟨0, 0, [(37,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [60,-72,23,7], ⟨72, 1, [(7,-1),(23,1),(60,1)]⟩),
  (scl [51,103,7], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [51,42,19], ⟨0, 0, [(19,1),(42,-1),(51,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [75,142,47], ⟨0, 0, [(47,1),(75,1),(142,-1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,36,21], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [74,97,28], ⟨0, 0, [(28,1),(74,1),(97,1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [127,45,19], ⟨0, 0, [(19,1),(45,1),(127,-1)]⟩),
  (scl [70,30,19,7], ⟨0, 0, [(7,1),(19,-1),(30,1),(70,-1)]⟩),
  (scl [70,25,7], ⟨0, 0, [(7,1),(25,-1),(70,-1)]⟩),
  (scl [65,25,7], ⟨0, 0, [(25,-1),(65,1)]⟩),
  (scl [60,69,19], ⟨0, 0, [(60,1),(69,-1)]⟩),
  (scl [58,30,7], ⟨0, 0, [(30,1),(58,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [81,142,50], ⟨0, 0, [(50,1),(81,1),(142,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [69,34,19], ⟨0, 0, [(19,1),(34,-1),(69,-1)]⟩),
  (scl [62,91,49,23], ⟨0, 0, [(23,1),(49,1),(62,1),(91,-1)]⟩),
  (scl [77,56,16,12], ⟨0, 0, [(56,1),(77,-1)]⟩),
  (scl [75,57,23,16,7], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [44,36,12], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [62,65,49,12], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  (scl [51,102,7], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [116,51,12,7], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [51,117,12,7], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [28,12,-23], ⟨23, 1, [(12,1),(28,-1)]⟩),
  (scl [54,-70,12], ⟨70, 1, [(12,1),(54,-1)]⟩),
  (scl [58,-2,28,12], ⟨2, 1, [(12,1),(28,-1),(58,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [58,12,-142], ⟨142, 1, [(12,1),(58,1)]⟩),
  (scl [48,35,12], ⟨0, 0, [(12,1),(35,-1),(48,-1)]⟩),
  (scl [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩),
  (scl [53,30], ⟨0, 0, [(30,1),(53,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [48,26,7], ⟨0, 0, [(7,1),(26,-1),(48,-1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [65,41], ⟨0, 0, [(41,-1),(65,1)]⟩),
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [58,34,19], ⟨0, 0, [(19,1),(34,-1),(58,-1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [93,19,7], ⟨0, 0, [(7,-1),(19,1),(93,1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [79,66,19], ⟨0, 0, [(66,-1),(79,1)]⟩),
  (scl [80,66,19], ⟨0, 0, [(19,1),(66,-1),(80,-1)]⟩),
  (scl [104,97,19], ⟨0, 0, [(97,1),(104,-1)]⟩),
  (scl [77,127,19], ⟨0, 0, [(19,-1),(77,-1),(127,1)]⟩),
  (scl [73,19], ⟨0, 0, [(19,-1),(73,1)]⟩),
  (scl [65,42,21], ⟨0, 0, [(42,-1),(65,1)]⟩),
  (scl [70,42,21], ⟨0, 0, [(21,1),(42,-1),(70,-1)]⟩),
  (scl [87,21,19,7], ⟨0, 0, [(7,-1),(21,1),(87,1)]⟩),
  (scl [56,69,21,19], ⟨0, 0, [(56,1),(69,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [105,42,30,19], ⟨0, 0, [(19,-1),(30,1),(42,1),(105,1)]⟩),
  (scl [81,19,7,-97], ⟨97, 1, [(7,1),(19,-1),(81,1)]⟩),
  (scl [149,19,-150], ⟨150, 1, [(19,-1),(149,1)]⟩),
  (scl [70,84,21,7], ⟨0, 0, [(21,-1),(70,1),(84,1)]⟩),
  (scl [33,19,12,-41], ⟨41, 1, [(12,-1),(19,1),(33,1)]⟩),
  (scl [150,19,-149], ⟨149, 1, [(19,1),(150,1)]⟩),
  (scl [115,140,37,19], ⟨0, 0, [(19,-1),(37,-1),(115,-1),(140,1)]⟩),
  (scl [153,7,-152], ⟨152, 1, [(7,1),(153,1)]⟩),
  (scl [60,138,139,-135], ⟨135, 1, [(60,-1),(138,1),(139,1)]⟩),
  (scl [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (scl [121,151,48,44,19], ⟨0, 0, [(44,-1),(48,1),(121,1),(151,1)]⟩),
  (scl [122,151,48,44,19], ⟨0, 0, [(44,-1),(48,1),(122,-1),(151,1)]⟩),
  (scl [127,104,-80,7], ⟨80, 1, [(7,-1),(104,1),(127,1)]⟩),
  (scl [50,27,19,12,7], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [40,36,19,12], ⟨0, 0, [(36,1),(40,1)]⟩),
  (scl [69,128,12,7,-136], ⟨136, 1, [(7,1),(12,1),(69,-1),(128,2)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [101,29,19,12,-140], ⟨140, 1, [(12,1),(19,1),(29,1),(101,1)]⟩),
  (scl [51,85,140,19,16,12,-137], ⟨137, 1, [(12,1),(16,1),(19,1),(51,-1),(85,1),(140,1)]⟩),
  (scl [51,104,140,12,-137], ⟨137, 1, [(12,1),(51,-1),(104,1),(140,2)]⟩),
  (scl [105,47,24,19,12], ⟨0, 0, [(12,1),(19,-1),(24,-1),(47,1),(105,1)]⟩),
  (scl [102,139,21], ⟨0, 0, [(21,-1),(102,1),(139,1)]⟩),
  (scl [101,34,28,12], ⟨0, 0, [(12,1),(28,-1),(34,-1),(101,-1)]⟩),
  (scl [127,-49,19], ⟨49, 1, [(19,-1),(127,1)]⟩),
  (scl [121,127,90,40,21,12], ⟨0, 0, [(21,-1),(90,-1),(121,1)]⟩),
  (scl [30,19,7,-39], ⟨39, 1, [(7,1),(19,-1),(30,1)]⟩),
  (scl [31,19,16,12,7,-174], ⟨174, 1, [(7,1),(12,1),(16,1),(19,1),(31,1)]⟩),
  (scl [154,19,16,12,7,-25], ⟨25, 1, [(7,1),(12,1),(16,1),(19,1),(154,-1)]⟩),
  (scl [35,21,7,-25], ⟨25, 1, [(7,1),(21,-1),(35,1)]⟩),
  (scl [29,16,7,-38], ⟨38, 1, [(7,1),(16,-1),(29,1)]⟩),
  (scl [114,19,7], ⟨0, 0, [(7,1),(19,-1),(114,-1)]⟩),
  (scl [29,19,16,7,-34], ⟨34, 1, [(7,-1),(16,1),(19,1),(29,-1)]⟩),
  (scl [152,7,-153], ⟨153, 1, [(7,-1),(152,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [136,129,-58,16,7], ⟨58, 1, [(7,-1),(16,1),(129,2),(136,-1)]⟩),
  (scl [34,12,-45], ⟨45, 1, [(12,1),(34,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [36,21,19,16,12,-174], ⟨174, 1, [(12,1),(16,1),(19,1),(21,1),(36,1)]⟩),
  (scl [129,12,-130], ⟨130, 1, [(12,1),(129,1)]⟩),
  (scl [148,21,19,16,12,-152], ⟨152, 1, [(12,-1),(16,-1),(19,-1),(21,-1),(148,1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [49,19,16,12,-33], ⟨33, 1, [(12,1),(16,1),(19,-1),(49,-1)]⟩),
  (scl [53,39,19], ⟨0, 0, [(39,1),(53,1)]⟩),
  (scl [59,174,16,12], ⟨0, 0, [(12,-1),(16,-1),(59,-1),(174,1)]⟩),
  (scl [53,174,16,12], ⟨0, 0, [(12,-1),(16,-1),(53,1),(174,1)]⟩),
  (scl [77,62,174,19,16,12], ⟨0, 0, [(19,-1),(77,-1),(174,1)]⟩),
  (scl [63,69,174,19,12], ⟨0, 0, [(63,1),(69,-1),(174,1)]⟩),
  (scl [63,66,174,21,12], ⟨0, 0, [(21,-1),(63,1),(66,1),(174,1)]⟩),
  (scl [54,174,19,16,12], ⟨0, 0, [(12,-1),(16,-1),(19,-1),(54,1),(174,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [56,174,21,19,16,12], ⟨0, 0, [(12,-1),(16,-1),(19,-1),(21,-1),(56,-1),(174,1)]⟩),
  (scl [30,21,19,12,7,-43], ⟨43, 1, [(7,1),(12,1),(19,-1),(21,-1),(30,1)]⟩),
  (scl [56,-1,30,21,19,7], ⟨1, 1, [(7,-1),(19,1),(21,1),(30,-1),(56,1)]⟩),
  (scl [63,64,19,12], ⟨0, 0, [(63,1),(64,1)]⟩),
  (scl [75,62,21,19,16,12], ⟨0, 0, [(12,1),(16,1),(19,-1),(21,-1),(62,1),(75,-1)]⟩),
  (scl [55,21,19,16,12,-139], ⟨139, 1, [(12,1),(16,1),(19,1),(21,1),(55,-1)]⟩),
  (scl [55,21,19,16,12,7,-138], ⟨138, 1, [(7,1),(12,1),(16,1),(19,1),(21,1),(55,-1)]⟩),
  (scl [137,-55,21,19,16,12,7], ⟨55, 1, [(7,1),(12,2),(16,1),(19,1),(21,1),(137,-1)]⟩),
  (scl [76,127,-55,16,12], ⟨55, 1, [(12,1),(16,1),(76,-1),(127,-1)]⟩),
  (scl [55,21,19,16,12,7,-136], ⟨136, 1, [(7,1),(12,2),(16,2),(19,1),(21,1),(55,-1)]⟩),
  (scl [127,86,-55,12,7], ⟨55, 1, [(7,1),(12,1),(86,-1),(127,-1)]⟩),
  (scl [72,127,-55,21,12], ⟨55, 1, [(12,1),(21,1),(72,-1),(127,-1)]⟩),
  (scl [67,-55,12], ⟨55, 1, [(12,1),(67,-1)]⟩),
  (scl [63,127,19,16,12,7,-150], ⟨150, 1, [(7,1),(12,2),(16,2),(19,1),(63,1),(127,1)]⟩),
  (scl [68,-63,21,12], ⟨63, 1, [(12,-1),(21,1),(68,1)]⟩),
  (scl [75,21,19,7,-129], ⟨129, 1, [(7,1),(19,1),(21,1),(75,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [57,127,21,19,16,12,7,-172], ⟨172, 1, [(7,1),(12,1),(16,1),(19,1),(21,1),(57,1),(127,1)]⟩),
  (scl [57,127,21,19,16,12,7,-169], ⟨169, 1, [(7,1),(12,2),(16,2),(19,2),(21,1),(57,1),(127,1)]⟩),
  (scl [57,127,21,19,16,12,7,-173], ⟨173, 1, [(7,1),(12,2),(16,1),(19,1),(21,1),(57,1),(127,1)]⟩),
  (scl [57,127,21,19,16,12,7,-168], ⟨168, 1, [(7,1),(12,2),(16,2),(19,2),(21,2),(57,1),(127,1)]⟩),
  (scl [57,127,21,19,16,12,7,-170], ⟨170, 1, [(7,1),(12,2),(16,2),(19,1),(21,1),(57,1),(127,1)]⟩),
  (scl [57,127,21,19,16,12,-171], ⟨171, 1, [(12,1),(16,1),(19,1),(21,1),(57,1),(127,1)]⟩),
  (scl [62,127,16,12,7,-136], ⟨136, 1, [(7,1),(12,2),(16,2),(62,1),(127,1)]⟩),
  (scl [66,30,21,19,12,7], ⟨0, 0, [(12,1),(19,-1),(21,-1),(30,1),(66,1)]⟩),
  (scl [62,81,21,16,12], ⟨0, 0, [(12,1),(21,-1),(62,1),(81,-1)]⟩),
  (scl [62,30,16,12,7,-171], ⟨171, 1, [(7,1),(12,2),(16,2),(30,1),(62,1)]⟩),
  (scl [62,30,16,12,7,-172], ⟨172, 1, [(7,2),(12,2),(16,2),(30,1),(62,1)]⟩),
  (scl [62,30,19,16,12,7,-169], ⟨169, 1, [(7,2),(12,3),(16,3),(19,1),(30,1),(62,1)]⟩),
  (scl [30,21,19,7,-35], ⟨35, 1, [(7,-1),(19,1),(21,1),(30,-1)]⟩),
  (scl [62,30,16,12,7,-173], ⟨173, 1, [(7,2),(12,3),(16,2),(30,1),(62,1)]⟩),
  (scl [62,30,21,19,16,12,7,-168], ⟨168, 1, [(7,2),(12,3),(16,3),(19,1),(21,1),(30,1),(62,1)]⟩),
  (scl [62,30,16,12,7,-170], ⟨170, 1, [(7,2),(12,3),(16,3),(30,1),(62,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [64,39,19,12], ⟨0, 0, [(39,1),(64,1)]⟩),
  (scl [142,39,19,16,12], ⟨0, 0, [(12,1),(16,1),(19,1),(39,1),(142,-3)]⟩),
  (scl [39,19,7,-30], ⟨30, 1, [(7,-1),(19,1),(39,1)]⟩),
  (scl [25,7,-39], ⟨39, 1, [(7,1),(25,-1)]⟩),
  (scl [39,19,16,12,-154], ⟨154, 1, [(12,1),(16,1),(19,1),(39,1)]⟩),
  (scl [103,153,21], ⟨0, 0, [(21,-4),(103,-4),(153,1)]⟩),
  (scl [142,43,21,19,16], ⟨0, 0, [(16,1),(19,1),(21,1),(43,1),(142,-3)]⟩),
  (scl [59,34,19], ⟨0, 0, [(19,1),(34,-1),(59,-1)]⟩),
  (scl [80,34,21,19,16,12], ⟨0, 0, [(12,1),(16,1),(19,1),(21,-2),(34,-1),(80,-2)]⟩),
  (scl [61,-1,12], ⟨1, 1, [(12,1),(61,1)]⟩),
  (scl [78,-61,19,12], ⟨61, 1, [(12,-1),(19,1),(78,1)]⟩),
  (scl [104,86,19,16], ⟨0, 0, [(86,1),(104,-1)]⟩),
  (scl [127,103,86,19,16], ⟨0, 0, [(86,1),(103,-1)]⟩),
  (scl [-60,139,19,16,12], ⟨60, 1, [(12,-1),(16,-1),(19,-1),(139,1)]⟩),
  (scl [138,12,-137], ⟨137, 1, [(12,1),(138,1)]⟩),
  (scl [138,16,12,-136], ⟨136, 1, [(12,1),(16,1),(138,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [89,21,16,-96], ⟨96, 1, [(16,1),(21,-1),(89,1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [101,41,16,-28], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  (scl [128,102,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [72,127,19,16,-139], ⟨139, 1, [(16,1),(19,1),(72,1),(127,1)]⟩),
  (scl [72,127,28,19,16,-138], ⟨138, 1, [(16,1),(19,1),(28,-1),(72,1),(127,2)]⟩),
  (scl [72,127,115,-60,19], ⟨60, 1, [(19,-1),(72,1),(115,-1),(127,1)]⟩),
  (scl [62,127,-55,21,19], ⟨55, 1, [(19,1),(21,1),(62,-1),(127,-1)]⟩),
  (scl [127,-71,129,28,16], ⟨71, 1, [(16,-1),(28,1),(127,-2),(129,1)]⟩),
  (scl [74,43,16], ⟨0, 0, [(43,1),(74,1)]⟩),
  (scl [74,45,21,16], ⟨0, 0, [(21,-1),(45,1),(74,1)]⟩),
  (scl [127,66,-54,23,21,7], ⟨54, 1, [(7,-1),(21,-1),(23,1),(66,1),(127,1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [74,57,127,37,16], ⟨0, 0, [(57,1),(74,1)]⟩),
  (scl [-86,55,37,7], ⟨86, 1, [(7,1),(37,-1),(55,-1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [53,44,12], ⟨0, 0, [(12,-1),(44,1),(53,1)]⟩),
  (scl [44,16,12,-37], ⟨37, 1, [(12,-1),(16,1),(44,1)]⟩),
  (scl [51,21,12,-37], ⟨37, 1, [(12,-1),(21,1),(51,1)]⟩),
  (scl [80,154,21], ⟨0, 0, [(21,-3),(80,-3),(154,1)]⟩),
  (scl [80,29,21,7], ⟨0, 0, [(7,1),(21,-1),(29,1),(80,-1)]⟩),
  (scl [69,42,21], ⟨0, 0, [(21,1),(42,-1),(69,-1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩),
  (scl [58,38,16], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [75,63,38,21,16,12], ⟨0, 0, [(12,1),(21,-1),(63,1),(75,-1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [70,139,12,7,-149], ⟨149, 1, [(7,1),(12,1),(70,-1),(139,2)]⟩),
  (scl [139,7,-138], ⟨138, 1, [(7,1),(139,1)]⟩),
  (scl [70,149,12,7,-139], ⟨139, 2, [(7,-1),(12,-1),(70,1),(149,1)]⟩),
  (scl [127,115,-47,21,12], ⟨47, 1, [(12,1),(21,1),(115,-1),(127,-1)]⟩),
  (scl [69,154,16], ⟨0, 0, [(16,-3),(69,-3),(154,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [69,25,12,7], ⟨0, 0, [(7,1),(25,-1),(69,-1)]⟩),
  (scl [44,16,7,-28], ⟨28, 1, [(7,-1),(16,1),(44,1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [51,26,12], ⟨0, 0, [(12,1),(26,-1),(51,-1)]⟩),
  (scl [127,59,122,40,21,12,7], ⟨0, 0, [(21,-1),(40,2),(59,1),(122,-1)]⟩),
  (scl [127,59,40,21,12,7,123], ⟨0, 0, [(21,-1),(40,2),(59,1),(123,-1)]⟩),
  (scl [121,127,59,40,21,12,7], ⟨0, 0, [(21,-1),(40,2),(59,1),(121,1)]⟩),
  (scl [76,55,40,12], ⟨0, 0, [(40,1),(55,-1),(76,-1)]⟩),
  (scl [40,31,19], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [24,7,-38], ⟨38, 1, [(7,1),(24,-1)]⟩),
  (scl [92,48,21,7,-45], ⟨45, 1, [(7,-1),(21,1),(48,1),(92,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [129,7,-128], ⟨128, 1, [(7,-1),(129,1)]⟩),
  (scl [137,49,40,21,19,-148], ⟨148, 1, [(19,2),(21,1),(40,1),(49,1),(137,1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [54,38,19], ⟨0, 0, [(19,-1),(38,1),(54,1)]⟩),
  (scl [76,63,140,33,21], ⟨0, 0, [(21,-1),(33,1),(63,1),(76,-1),(140,1)]⟩),
  (scl [76,62,140,33,21,19], ⟨0, 0, [(19,-1),(21,-1),(33,1),(62,1),(76,-1),(140,1)]⟩),
  (scl [76,66,38,12], ⟨0, 0, [(38,1),(66,1),(76,1)]⟩),
  (scl [76,104,140,29,19,12], ⟨0, 0, [(76,1),(104,-1)]⟩),
  (scl [76,140,38,29,21,19,12,-150], ⟨150, 1, [(12,-1),(19,1),(21,1),(29,-1),(38,-1),(76,1),(140,3)]⟩),
  (scl [76,140,38,29,21,19,12,-148], ⟨148, 1, [(12,-1),(19,2),(21,2),(29,-1),(38,-1),(76,1),(140,3)]⟩),
  (scl [140,38,12,-16], ⟨16, 1, [(12,-1),(38,-1),(140,1)]⟩),
  (scl [48,21,19,12,7,-29], ⟨29, 1, [(7,-1),(12,-1),(19,1),(21,1),(48,1)]⟩),
  (scl [77,24,19,12,7], ⟨0, 0, [(7,1),(12,1),(19,-1),(24,-1),(77,-1)]⟩),
  (scl [74,62,24,21,19,12,7], ⟨0, 0, [(12,2),(19,-1),(21,-1),(24,-1),(62,1),(74,1)]⟩),
  (scl [74,63,24,21,12,7], ⟨0, 0, [(7,1),(21,-1),(24,-1),(63,1),(74,1)]⟩),
  (scl [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (scl [124,21,12,7], ⟨0, 0, [(12,1),(21,-1),(124,-1)]⟩),
  (scl [84,-53,21,19,12,7], ⟨53, 1, [(7,1),(12,1),(19,-1),(21,-1),(84,1)]⟩),
  (scl [88,-83,19], ⟨83, 1, [(19,1),(88,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [74,63,30,21,12,7], ⟨0, 0, [(21,-1),(30,1),(63,1),(74,1)]⟩),
  (scl [74,62,30,21,19,12,7], ⟨0, 0, [(7,1),(19,-1),(21,-1),(30,1),(62,1),(74,1)]⟩),
  (scl [84,96,40,37,12], ⟨0, 0, [(40,1),(84,-1),(96,-1)]⟩),
  (scl [102,97,37,19,12], ⟨0, 0, [(97,1),(102,1)]⟩),
  (scl [97,40,37,19,12,123], ⟨0, 0, [(40,1),(97,1),(123,-1)]⟩),
  (scl [53,124,97,37,19,12], ⟨0, 0, [(53,1),(97,1),(124,-1)]⟩),
  (scl [122,97,40,37,19,12], ⟨0, 0, [(40,1),(97,1),(122,-1)]⟩),
  (scl [121,97,40,37,19,12], ⟨0, 0, [(40,1),(97,1),(121,1)]⟩),
  (scl [76,57,40,37,12], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [59,40,37,12,7,-138], ⟨138, 1, [(7,1),(12,2),(37,1),(40,1),(59,1)]⟩),
  (scl [76,59,122,37,21,19,12,7], ⟨0, 0, [(7,1),(19,-1),(59,-1),(76,2),(122,-1)]⟩),
  (scl [76,121,59,37,21,19,12,7], ⟨0, 0, [(59,-1),(76,2),(121,1)]⟩),
  (scl [76,126,59,37,19], ⟨0, 0, [(37,1),(59,-1),(76,1),(126,-1)]⟩),
  (scl [76,53,122,37,21,19,12,7], ⟨0, 0, [(53,1),(76,2),(122,-1)]⟩),
  (scl [76,121,53,37,21,19,12,7], ⟨0, 0, [(53,1),(76,2),(121,1)]⟩),
  (scl [76,53,126,37,19], ⟨0, 0, [(37,1),(53,1),(76,1),(126,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [76,40,37,21,19,12,7,-149], ⟨149, 1, [(7,1),(12,3),(19,2),(21,1),(37,2),(40,1),(76,1)]⟩),
  (scl [76,19,12,7,123], ⟨0, 0, [(76,1),(123,-1)]⟩),
  (scl [63,82,37,19,12,7], ⟨0, 0, [(63,1),(82,1)]⟩),
  (scl [63,83,37,12,7], ⟨0, 0, [(63,1),(83,1)]⟩),
  (scl [63,90,19,12,7], ⟨0, 0, [(63,1),(90,-1)]⟩),
  (scl [63,89,37,12,7], ⟨0, 0, [(63,1),(89,-1)]⟩),
  (scl [121,150,21], ⟨0, 0, [(21,-1),(121,1),(150,1)]⟩),
  (scl [122,150,21], ⟨0, 0, [(21,-7),(122,-7),(150,1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [55,40,37,19,12,7,123], ⟨0, 0, [(40,2),(55,-1),(123,-1)]⟩),
  (scl [122,55,40,37,19,12,7], ⟨0, 0, [(40,2),(55,-1),(122,-1)]⟩),
  (scl [121,55,40,37,19,12,7], ⟨0, 0, [(40,2),(55,-1),(121,1)]⟩),
  (scl [62,66,47,12], ⟨0, 0, [(47,-1),(62,1),(66,1)]⟩),
  (scl [66,34,21,12], ⟨0, 0, [(12,1),(21,-1),(34,-1),(66,1)]⟩),
  (scl [44,37,12,-16], ⟨16, 1, [(12,1),(37,1),(44,-1)]⟩),
  (scl [37,26,21], ⟨0, 0, [(21,1),(26,-1),(37,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [74,51,19], ⟨0, 0, [(19,-1),(51,1),(74,1)]⟩),
  (scl [76,62,51,40,19,12], ⟨0, 0, [(19,-1),(40,1),(51,1),(62,1),(76,-1)]⟩),
  (scl [51,125,40,12], ⟨0, 0, [(40,1),(51,1),(125,-1)]⟩),
  (scl [51,126,40], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  (scl [51,127,55,28,19,16,12,-135], ⟨135, 1, [(12,2),(16,2),(19,2),(28,-1),(51,-1),(55,-1),(127,2)]⟩),
  (scl [51,127,55,28,19,16,12,-134], ⟨134, 1, [(12,2),(16,2),(19,2),(28,-1),(51,-2),(55,-1),(127,3)]⟩),
  (scl [51,56,127,28,19,16,12,-149], ⟨149, 1, [(12,2),(16,2),(19,2),(28,-1),(51,-1),(56,1),(127,2)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [80,116,127,28,12], ⟨0, 0, [(80,1),(116,1)]⟩),
  (scl [80,127,119,139,28,12], ⟨0, 0, [(12,-1),(28,1),(80,-1),(119,1),(127,-1),(139,1)]⟩),
  (scl [127,105,81,139,28], ⟨0, 0, [(28,1),(81,-1),(105,1),(127,-2),(139,1)]⟩),
  (scl [116,127,81,28,12], ⟨0, 0, [(81,1),(116,1)]⟩),
  (scl [127,81,117,28,12], ⟨0, 0, [(81,1),(117,-1)]⟩),
  (scl [127,81,149,139,-168], ⟨168, 1, [(81,-1),(127,-1),(139,1),(149,1)]⟩),
  (scl [75,54,47,12,-41], ⟨41, 1, [(12,-1),(47,1),(54,1),(75,1)]⟩),
  (scl [54,126,-75,12], ⟨75, 1, [(12,1),(54,-1),(126,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [127,102,50,28], ⟨0, 0, [(50,-1),(102,1)]⟩),
  (scl [127,55,50,19,16,12,7,-152], ⟨152, 1, [(7,1),(12,1),(16,1),(19,1),(50,1),(55,-1),(127,1)]⟩),
  (scl [127,102,55,49,16,12,7], ⟨0, 0, [(55,-1),(102,1)]⟩),
  (scl [127,105,55,49,16,12,7,-138], ⟨138, 1, [(7,2),(12,1),(16,1),(49,-1),(55,-1),(105,-1),(127,1)]⟩),
  (scl [56,95,16,12,7], ⟨0, 0, [(56,1),(95,1)]⟩),
  (scl [127,66,103,49,16,7], ⟨0, 0, [(49,-1),(66,-1),(103,-1),(127,1)]⟩),
  (scl [74,127,68,16], ⟨0, 0, [(68,1),(74,1)]⟩),
  (scl [127,66,50,49,16,7,-138], ⟨138, 1, [(7,1),(16,1),(49,-1),(50,1),(66,-1),(127,2)]⟩),
  (scl [70,127,49,16,7,-129], ⟨129, 1, [(7,1),(16,1),(49,-1),(70,1),(127,1)]⟩),
  (scl [75,105,-70,16,7], ⟨70, 1, [(7,1),(16,-1),(75,1),(105,-1)]⟩),
  (scl [75,127,120,153,49,12], ⟨0, 0, [(12,-1),(49,1),(75,-1),(120,1),(127,-1),(153,1)]⟩),
  (scl [75,127,119,153,49,12,7], ⟨0, 0, [(7,-1),(12,-1),(49,1),(75,-1),(119,1),(127,-1),(153,1)]⟩),
  (scl [75,127,102,49,7], ⟨0, 0, [(75,1),(102,1)]⟩),
  (scl [79,127,68,49,16], ⟨0, 0, [(68,1),(79,1)]⟩),
  (scl [74,63,127,119,16,7], ⟨0, 0, [(7,-1),(63,1),(74,1),(119,1)]⟩),
  (scl [74,63,127,120,16], ⟨0, 0, [(63,1),(74,1),(120,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [103,50,7], ⟨0, 0, [(7,1),(50,-1),(103,-1)]⟩),
  (scl [75,62,50,49,40,12], ⟨0, 0, [(40,1),(49,1),(50,-1),(62,1),(75,-1)]⟩),
  (scl [75,62,42,12], ⟨0, 0, [(12,1),(42,-1),(62,1),(75,-1)]⟩),
  (scl [75,53,127,42,12], ⟨0, 0, [(12,-1),(42,-1),(53,1),(75,-1),(127,1)]⟩),
  (scl [75,57,127,12], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [75,127,105,59,42,19,12,7], ⟨0, 0, [(7,1),(19,1),(42,-1),(105,-1),(127,-1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [62,90,12,7], ⟨0, 0, [(62,1),(90,-1)]⟩),
  (scl [74,62,127,87,40,12,7], ⟨0, 0, [(7,-2),(40,1),(87,2),(127,1)]⟩),
  (scl [74,127,85,40,7], ⟨0, 0, [(7,-1),(40,1),(74,1),(85,1)]⟩),
  (scl [74,57,127,40,12], ⟨0, 0, [(40,1),(57,1),(74,1)]⟩),
  (scl [75,62,127,105,40,19,12,7], ⟨0, 0, [(7,-1),(12,1),(19,-1),(40,1),(62,1),(75,-1),(105,1)]⟩),
  (scl [53,127,40,12,7,-129], ⟨129, 1, [(7,1),(12,1),(40,1),(53,-1),(127,1)]⟩),
  (scl [74,127,68,40], ⟨0, 0, [(40,1),(68,1),(74,1)]⟩),
  (scl [60,74,105,16,12,7], ⟨0, 0, [(7,-1),(60,1),(74,1),(105,1)]⟩),
  (scl [60,126,127,49,16,12,7,194], ⟨0, 0, [(7,-1),(12,-2),(16,-3),(49,2),(60,-1),(126,1),(127,-2),(194,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [60,124,127,49,16,12,7,194], ⟨0, 0, [(7,-2),(12,-4),(16,-3),(49,2),(60,-1),(124,1),(127,-2),(194,1)]⟩),
  (scl [60,75,127,49,16,12,7,-148], ⟨148, 1, [(7,1),(12,3),(16,3),(49,-2),(60,2),(75,-1),(127,2)]⟩),
  (scl [60,127,-51,55], ⟨51, 1, [(55,-1),(60,-1),(127,1)]⟩),
  (scl [75,62,47,16,12], ⟨0, 0, [(12,1),(47,-1),(62,1),(75,-1)]⟩),
  (scl [70,38,19,12], ⟨0, 0, [(12,1),(19,-1),(38,1),(70,-1)]⟩),
  (scl [142,35,19,16,12], ⟨0, 0, [(12,1),(16,1),(19,1),(35,-1),(142,-2)]⟩),
  (scl [142,48,19], ⟨0, 0, [(19,1),(48,1),(142,-1)]⟩),
  (scl [120,142,47,19,12], ⟨0, 0, [(12,1),(19,1),(47,-1),(120,-1),(142,-1)]⟩),
  (scl [19,12,-115], ⟨115, 1, [(12,1),(19,-1)]⟩),
  (scl [81,-66,33,19,12], ⟨66, 1, [(12,-1),(19,1),(33,1),(81,-1)]⟩),
  (scl [51,120,34,19,16], ⟨0, 0, [(16,1),(34,-1),(51,-1),(120,1)]⟩),
  (scl [76,62,51,34,19], ⟨0, 0, [(19,1),(34,-1),(51,-1),(62,-1),(76,1)]⟩),
  (scl [63,51,68,34,19], ⟨0, 0, [(19,1),(34,-1),(51,-1),(63,-1),(68,1)]⟩),
  (scl [77,34,12], ⟨0, 0, [(12,1),(34,-1),(77,-1)]⟩),
  (scl [60,75,51,33], ⟨0, 0, [(33,1),(51,1),(60,1),(75,-1)]⟩),
  (scl [59,-70,19,12], ⟨70, 1, [(12,1),(19,-1),(59,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [57,66,12], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [59,-78,33,19], ⟨78, 1, [(19,-1),(33,1),(59,1)]⟩),
  (scl [70,-59,19,12], ⟨59, 1, [(12,-1),(19,1),(70,1)]⟩),
  (scl [62,89,49,12], ⟨0, 0, [(49,1),(62,1),(89,-1)]⟩),
  (scl [62,83,49,12], ⟨0, 0, [(49,1),(62,1),(83,1)]⟩),
  (scl [60,127,82,49,12], ⟨0, 0, [(60,1),(82,1)]⟩),
  (scl [75,79,127,49], ⟨0, 0, [(75,1),(79,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [-1,137,34,29,19,16,12], ⟨1, 1, [(12,-2),(16,-2),(19,-2),(29,1),(34,2),(137,1)]⟩),
  (scl [57,51,65,37,12], ⟨0, 0, [(57,1),(65,1)]⟩),
  (scl [57,51,69,37,19,12], ⟨0, 0, [(57,1),(69,-1)]⟩),
  (scl [71,57,51,37,19,12], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [77,37,19,12], ⟨0, 0, [(12,1),(19,-1),(37,1),(77,-1)]⟩),
  (scl [51,27,12], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [51,105,29,12], ⟨0, 0, [(29,1),(51,-1),(105,1)]⟩),
  (scl [57,51,69,39,30,12,7], ⟨0, 0, [(30,1),(69,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [57,51,65,30,12,7], ⟨0, 0, [(30,2),(51,-1),(57,1),(65,1)]⟩),
  (scl [62,51,81,30,7], ⟨0, 0, [(30,1),(51,-1),(62,-1),(81,1)]⟩),
  (scl [76,62,51,39,30,7], ⟨0, 0, [(39,1),(51,-1),(62,-1),(76,1)]⟩),
  (scl [75,62,51,19,12], ⟨0, 0, [(12,1),(19,-1),(51,1),(62,1),(75,-1)]⟩),
  (scl [75,66,24,12,7,-140], ⟨140, 1, [(7,1),(12,1),(24,-1),(66,1),(75,1)]⟩),
  (scl [51,91,-66,7], ⟨66, 1, [(7,1),(51,-1),(91,-1)]⟩),
  (scl [71,57,51,19,12], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [71,76,47,24,12,7], ⟨0, 0, [(24,-1),(47,1),(71,-1),(76,1)]⟩),
  (scl [37,26,19], ⟨0, 0, [(19,1),(26,-1),(37,-1)]⟩),
  (scl [19,6], ⟨0, 0, [(6,-1),(19,1)]⟩),
  (scl [142,36,19], ⟨0, 0, [(19,1),(36,1),(142,-1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [23,7,-37], ⟨37, 1, [(7,1),(23,-1)]⟩),
  (scl [69,45,19], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [79,23,16,123], ⟨0, 0, [(23,1),(79,-1),(123,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [102,84,19,16], ⟨0, 0, [(84,-1),(102,1)]⟩),
  (scl [103,84,19,16], ⟨0, 0, [(19,1),(84,-1),(103,-1)]⟩),
  (scl [79,55,19,16], ⟨0, 0, [(55,-1),(79,1)]⟩),
  (scl [127,138,50,37,19,16,-148], ⟨148, 1, [(16,1),(19,1),(37,-1),(50,1),(127,2),(138,1)]⟩),
  (scl [70,77,16], ⟨0, 0, [(70,1),(77,-1)]⟩),
  (scl [80,104,45,19,16,7], ⟨0, 0, [(7,-1),(16,1),(45,1),(80,-1),(104,1)]⟩),
  (scl [72,76,51,45,19], ⟨0, 0, [(45,1),(51,-1),(72,-1),(76,1)]⟩),
  (scl [62,69,23,7], ⟨0, 0, [(62,1),(69,-1)]⟩),
  (scl [70,19,16,7,-129], ⟨129, 1, [(7,1),(16,1),(19,1),(70,1)]⟩),
  (scl [51,105,45,19,16,7], ⟨0, 0, [(7,-1),(19,1),(45,1),(51,-1),(105,1)]⟩),
  (scl [63,68,35,31,12,7], ⟨0, 0, [(12,-1),(31,1),(35,1),(63,-1),(68,1)]⟩),
  (scl [57,65,35,31,19,16,12,7], ⟨0, 0, [(31,2),(35,1),(57,1),(65,1)]⟩),
  (scl [57,69,35,31,19,16,12,7], ⟨0, 0, [(7,1),(12,1),(16,-3),(19,1),(31,1),(69,-4)]⟩),
  (scl [76,171,42,25,19,16,12,7], ⟨0, 0, [(7,2),(12,1),(16,1),(19,2),(25,-2),(42,1),(76,1),(171,-1)]⟩),
  (scl [102,171,42,25,12], ⟨0, 0, [(12,-1),(25,1),(42,-1),(102,1),(171,1)]⟩),
  (scl [127,118,-79,12,7], ⟨79, 1, [(7,1),(12,1),(118,-1),(127,-1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [125,95,138,19,16,12], ⟨0, 0, [(12,-1),(16,-1),(19,-1),(95,1),(125,1),(138,1)]⟩),
  (scl [95,138,16,12,-194], ⟨194, 1, [(12,1),(16,1),(95,1),(138,2)]⟩),
  (scl [102,96,19], ⟨0, 0, [(96,1),(102,1)]⟩),
  (scl [103,96,19], ⟨0, 0, [(96,1),(103,-1)]⟩),
  (scl [103,85,19,16], ⟨0, 0, [(85,1),(103,-1)]⟩),
  (scl [102,85,19,16], ⟨0, 0, [(85,1),(102,1)]⟩),
  (scl [104,84,140,19,16], ⟨0, 0, [(16,-1),(19,-1),(84,1),(104,1),(140,1)]⟩),
  (scl [50,26,19,12,7], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [127,150,50,19,-168], ⟨168, 1, [(19,1),(50,1),(127,1),(150,1)]⟩),
  (scl [53,81,50,40,37], ⟨0, 0, [(37,1),(40,-1),(50,1),(53,1),(81,1)]⟩),
  (scl [70,75,51,40], ⟨0, 0, [(40,1),(51,1),(70,1),(75,-1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [51,35,19], ⟨0, 0, [(19,1),(35,-1),(51,-1)]⟩),
  (scl [60,75,50,40,12], ⟨0, 0, [(40,1),(50,-1),(60,1),(75,-1)]⟩),
  (scl [75,66,40,37,12], ⟨0, 0, [(40,1),(66,-1),(75,-1)]⟩),
  (scl [74,57,24,12,7], ⟨0, 0, [(57,1),(74,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [74,62,50,19,12], ⟨0, 0, [(12,1),(19,-1),(50,-1),(62,1),(74,1)]⟩),
  (scl [71,81,50,24,12,7], ⟨0, 0, [(24,-1),(50,1),(71,-1),(81,1)]⟩),
  (scl [74,68,24,12,7], ⟨0, 0, [(68,1),(74,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [75,36], ⟨0, 0, [(36,1),(75,-1)]⟩),
  (scl [71,56,48,12], ⟨0, 0, [(48,-1),(56,1),(71,-1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [60,-61,34,12], ⟨61, 1, [(12,-1),(34,1),(60,1)]⟩),
  (scl [55,34,29,21,12,7,-137], ⟨137, 1, [(7,2),(12,2),(21,1),(29,1),(34,1),(55,-1)]⟩),
  (scl [126,33,29,21,7], ⟨0, 0, [(21,-1),(29,1),(33,1),(126,-1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [105,50,7], ⟨0, 0, [(7,-1),(50,1),(105,1)]⟩),
  (scl [102,97,49], ⟨0, 0, [(97,1),(102,1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-17],[189,191]),
  (scl [-22],[187,192]),
  (scl [-43,-26],[188,187,193]),
  (scl [-43,-31,-21],[188,187,194]),
  (scl [-28,127],[187,195]),
  (scl [-51,-21,28],[187,196]),
  (scl [-49,28],[189,187,197]),
  (scl [-41,-24],[189,188,187,198]),
  (scl [-24,-16,140],[188,187,199]),
  (scl [-41,-36,-21],[188,201]),
  (scl [-32],[188,202]),
  (scl [-46],[189,203]),
  (scl [-48,-37,-21],[189,188,204]),
  (scl [-33,-16,127],[188,205]),
  (scl [101],[189,187,209]),
  (scl [-16,92],[187,210]),
  (scl [-34,24],[189,187,211]),
  (scl [-23,28],[188,212]),
  (scl [-38,24],[187,214]),
  (scl [-43,-27],[188,187,215]),
  (scl [-48,-30,-21],[189,188,187,216]),
  (scl [-50,-48],[189,217]),
  (scl [-41,-38],[189,219]),
  (scl [-43,-24,-21],[188,187,220]),
  (scl [-37,-30],[187,222]),
  (scl [-37,-24],[187,223]),
  (scl [-18],[189,224]),
  (scl [-2],[187,225])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-44,-25],[188,187,226]),
  (scl [-75,-55,-16],[188,229]),
  (scl [-75,-57,-140,-16],[188,230]),
  (scl [-75,-63,-50,-16],[188,231]),
  (scl [-57,-68],[188,232]),
  (scl [-60,-70],[188,233]),
  (scl [-77,-54,-16],[188,234]),
  (scl [-63,-51,-66],[188,235]),
  (scl [-81,-102,-140],[187,239]),
  (scl [-104,-81],[187,240]),
  (scl [-140,29],[188,187,241]),
  (scl [-45,34],[188,242]),
  (scl [-81,61,-48,-45,-16],[188,243]),
  (scl [-137,139],[188,187,246]),
  (scl [-81,-140,-21,137],[188,187,247]),
  (scl [-140,-137],[186,188,187,249]),
  (scl [-140,-49,114],[188,187,250]),
  (scl [-139,137],[188,187,251]),
  (scl [-136,-16,139],[188,187,252]),
  (scl [-75,-95],[187,253]),
  (scl [-55,-140,-41,-21,168],[188,187,254]),
  (scl [-60,-140,-41,151],[188,187,255]),
  (scl [60,-168,-140,-41,-21],[188,187,256]),
  (scl [-97,60,-140,-21,-16],[188,187,257]),
  (scl [-76,-63,-21,-16],[188,258]),
  (scl [86,-56,-140],[188,187,259]),
  (scl [-42,-21,34],[188,260]),
  (scl [-55,-140,-16,97],[188,187,261])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-62,-140,-16,153],[188,262]),
  (scl [-74,-55,-16],[188,264]),
  (scl [-77,-55,-16],[188,265]),
  (scl [-72,-57],[188,267]),
  (scl [-80,-42,-16],[189,270]),
  (scl [-153,-16,149],[189,188,187,271]),
  (scl [-63,-140,-16,169],[189,188,187,272]),
  (scl [-63,-140,-42,-16,168],[189,188,187,273]),
  (scl [-63,-140,-16,172],[189,188,187,274]),
  (scl [-63,-140,-16,170],[189,188,187,275]),
  (scl [-63,-140,-16,173],[189,188,187,276]),
  (scl [-63,-140,-16,171],[189,188,277]),
  (scl [-65,-140,-16],[189,278]),
  (scl [-70,-140,-16],[189,279]),
  (scl [-72,-140,-16,149],[189,188,187,281]),
  (scl [-72,-140,-42,-16,148],[189,188,187,282]),
  (scl [-72,-140,-16,152],[189,187,283]),
  (scl [-72,-140,-16,150],[189,188,187,284]),
  (scl [-72,-140,-16,151],[189,188,187,285]),
  (scl [-72,62],[189,188,286]),
  (scl [-77,-140],[189,287]),
  (scl [-76,-57,-16],[188,288]),
  (scl [-71,-57,-21],[189,188,289]),
  (scl [60,-138,-16],[189,188,187,290]),
  (scl [-60,-16,138],[189,188,187,291]),
  (scl [-138,139],[187,292]),
  (scl [-21,110],[189,188,187,294]),
  (scl [-152,-21,-16,148],[189,188,295])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-80,-103],[187,296]),
  (scl [-80,-102],[187,297]),
  (scl [-80,-68,-140,-16],[189,298]),
  (scl [-79,-67,-16],[189,299]),
  (scl [-80,-67,-16],[189,300]),
  (scl [-80,-105,-153],[187,301]),
  (scl [-51,-105,-140],[187,302]),
  (scl [-119,-140,-50],[188,187,303]),
  (scl [-116,-153,-140,-50],[188,187,304]),
  (scl [-120,-140,-50],[188,305]),
  (scl [-79,-66,-16],[189,306]),
  (scl [-81,-118],[188,187,308]),
  (scl [-80,-120,-139],[188,309]),
  (scl [-80,-117],[188,187,310]),
  (scl [-80,96],[189,187,311]),
  (scl [-80,-139,-136,168],[189,312]),
  (scl [-79,95],[189,187,315]),
  (scl [-104,-117,-140],[188,317]),
  (scl [-104,-118],[188,318]),
  (scl [-56,-81,-41],[188,319]),
  (scl [-75,-97,-140],[187,320]),
  (scl [-150,-16,153],[188,187,321]),
  (scl [-67,-119,-140,-45,-16,150],[188,187,322]),
  (scl [-150,72,-140,-45,-16],[188,187,323]),
  (scl [-66,85],[187,324]),
  (scl [-56,-104,-45],[188,187,325]),
  (scl [-104,-171,-140,-47,-45,-16],[187,326]),
  (scl [-102,-140,-47,-45,-16],[187,327])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-103,-140,-47,-45,-16],[187,328]),
  (scl [-54,-45],[188,329]),
  (scl [-52],[188,330]),
  (scl [-127,-58],[188,331]),
  (scl [-71,-56,-47],[188,332]),
  (scl [-70,-34],[188,333]),
  (scl [-59,-30],[187,334]),
  (scl [-74,-63,-50,-16],[188,336]),
  (scl [-74,-55],[188,337]),
  (scl [-75,-55],[188,338]),
  (scl [-53,-24],[187,339]),
  (scl [-59,-24],[187,340]),
  (scl [-58,-24],[187,341]),
  (scl [-76,-56,-127],[188,342]),
  (scl [-74,-56],[188,343]),
  (scl [-69,-24],[188,187,344]),
  (scl [-60,-77],[188,345]),
  (scl [-57,-51,-127,-64],[188,348]),
  (scl [-75,-63,-50],[188,349]),
  (scl [-76,-63,-51,-127],[188,350]),
  (scl [-75,-63,-51],[188,351]),
  (scl [-37,-25],[187,352]),
  (scl [-62,-102,-50,-16],[188,187,353]),
  (scl [-53,-127,-16],[188,354]),
  (scl [-127,23],[188,187,355]),
  (scl [-127,37],[188,356]),
  (scl [-80,-50],[186,357]),
  (scl [-77,-16,89],[187,358])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-59,-16,130],[188,187,361]),
  (scl [-127,-130],[186,188,187,362]),
  (scl [-51,-127,-81,130],[188,187,365]),
  (scl [-51,-127,-85,70],[187,366]),
  (scl [-74,-127,-115,-81],[188,367]),
  (scl [-74,84,-16],[187,368]),
  (scl [74,-96],[187,369]),
  (scl [-44,-24],[187,370]),
  (scl [-64,-24],[187,371]),
  (scl [-81,-103],[187,378]),
  (scl [-3],[187,390]),
  (scl [-4],[187,391]),
  (scl [-44,-35],[188,396]),
  (scl [-5],[188,398]),
  (scl [-41,-30],[189,401]),
  (scl [-44,41],[189,409]),
  (scl [-110,47,-37,-28,-21],[189,410]),
  (scl [-49,-44,16],[189,411]),
  (scl [44,-41],[189,412]),
  (scl [-40,-25],[189,414]),
  (scl [-47,-21,127],[189,416]),
  (scl [-65,-44],[189,417]),
  (scl [-129,-47,-37,-23,-21],[186,189,418]),
  (scl [-66,-44,-21],[186,189,419]),
  (scl [-63,-69,-49,-37],[189,421]),
  (scl [-57,-65,-49,-37,-21],[189,423]),
  (scl [-57,-69,-49,-37,-21],[189,424]),
  (scl [-77,-44,-16],[189,429])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-41,-16,127],[189,430]),
  (scl [-68,-81,-16],[189,431]),
  (scl [-81,-102,-41,-28,-16],[189,433]),
  (scl [-57,-81,-16],[189,434]),
  (scl [-42,-21,-16,140],[189,439]),
  (scl [-60,72,-23],[187,443]),
  (scl [-51,-103],[187,444]),
  (scl [-51,-42],[189,445]),
  (scl [-127,-45],[189,456]),
  (scl [-70,-30],[189,187,457]),
  (scl [-70,-25],[187,458]),
  (scl [-65,-25],[187,459]),
  (scl [-60,-69],[189,460]),
  (scl [-58,-30],[187,461]),
  (scl [-69,-34],[189,465]),
  (scl [-77,-56,-16],[188,467]),
  (scl [-75,-57,-23,-16],[187,468]),
  (scl [-44,-36],[188,470]),
  (scl [-62,-65,-49],[188,471]),
  (scl [-51,-102],[187,472]),
  (scl [-116,-51],[188,187,473]),
  (scl [-51,-117],[188,187,474]),
  (scl [-28,23],[188,475]),
  (scl [-54,70],[188,476]),
  (scl [-58,-28],[874,188,477]),
  (scl [-58,142],[188,478]),
  (scl [-48,-35],[188,479]),
  (scl [-105,-119],[188,480])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-48,-26],[187,488]),
  (scl [-58,-34],[189,497]),
  (scl [-93],[189,187,499]),
  (scl [-79,-66],[189,501]),
  (scl [-80,-66],[189,502]),
  (scl [-104,-97],[189,503]),
  (scl [-77,-127],[189,504]),
  (scl [-73],[189,505]),
  (scl [-87,-21],[189,187,508]),
  (scl [-56,-69,-21],[189,509]),
  (scl [-105,-42,-30],[189,510]),
  (scl [-81,97],[189,187,511]),
  (scl [-149,150],[189,512]),
  (scl [-70,-84,-21],[187,513]),
  (scl [-33,41],[189,188,514]),
  (scl [-150,149],[189,515]),
  (scl [-115,-140,-37],[189,516]),
  (scl [-153,152],[187,517]),
  (scl [-121,-151,-48,-44],[189,520]),
  (scl [-122,-151,-48,-44],[189,521]),
  (scl [-127,-104,80],[187,522]),
  (scl [-50,-27],[189,188,187,523]),
  (scl [-40,-36],[189,188,524]),
  (scl [-69,-128,136],[188,187,525]),
  (scl [-29,140],[861,189,188,526]),
  (scl [-51,-85,-140,-16,137],[189,188,527]),
  (scl [-51,-104,-140,137],[188,528]),
  (scl [-105,-47,-24],[189,188,529])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-34,-28],[861,188,531]),
  (scl [-127,49],[189,532]),
  (scl [-121,-127,-90,-40,-21],[188,533]),
  (scl [-30,39],[189,187,534]),
  (scl [-31,-16,174],[189,188,187,535]),
  (scl [-154,-16,25],[189,188,187,536]),
  (scl [-35,-21,25],[187,537]),
  (scl [-29,-16,38],[187,538]),
  (scl [-114],[189,187,539]),
  (scl [-29,-16,34],[189,187,540]),
  (scl [-152,153],[187,541]),
  (scl [-136,-129,58,-16],[187,542]),
  (scl [-34,45],[188,543]),
  (scl [-36,-21,-16,174],[189,188,545]),
  (scl [-129,130],[188,546]),
  (scl [-148,-21,-16,152],[189,188,547]),
  (scl [-49,-16,33],[189,188,550]),
  (scl [-53,-39],[189,551]),
  (scl [-59,-174,-16],[188,552]),
  (scl [-53,-174,-16],[188,553]),
  (scl [-77,-62,-174,-16],[189,188,554]),
  (scl [-63,-69,-174],[189,188,555]),
  (scl [-63,-66,-174,-21],[188,556]),
  (scl [-54,-174,-16],[189,188,557]),
  (scl [-56,-174,-21,-16],[189,188,558]),
  (scl [-30,-21,43],[189,188,187,559]),
  (scl [-56,-30,-21],[186,189,187,560]),
  (scl [-63,-64],[189,188,561])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-75,-62,-21,-16],[189,188,562]),
  (scl [-55,-21,-16,139],[189,188,563]),
  (scl [-55,-21,-16,138],[189,188,187,564]),
  (scl [-137,55,-21,-16],[189,188,187,565]),
  (scl [-76,-127,55,-16],[188,566]),
  (scl [-55,-21,-16,136],[189,188,187,567]),
  (scl [-127,-86,55],[188,187,568]),
  (scl [-72,-127,55,-21],[188,569]),
  (scl [-67,55],[188,570]),
  (scl [-63,-127,-16,150],[189,188,187,571]),
  (scl [-68,63,-21],[188,572]),
  (scl [-75,-21,129],[189,187,573]),
  (scl [-57,-127,-21,-16,172],[189,188,187,574]),
  (scl [-57,-127,-21,-16,169],[189,188,187,575]),
  (scl [-57,-127,-21,-16,173],[189,188,187,576]),
  (scl [-57,-127,-21,-16,168],[189,188,187,577]),
  (scl [-57,-127,-21,-16,170],[189,188,187,578]),
  (scl [-57,-127,-21,-16,171],[189,188,579]),
  (scl [-62,-127,-16,136],[188,187,580]),
  (scl [-66,-30,-21],[189,188,187,581]),
  (scl [-62,-81,-21,-16],[188,582]),
  (scl [-62,-30,-16,171],[188,187,583]),
  (scl [-62,-30,-16,172],[188,187,584]),
  (scl [-62,-30,-16,169],[189,188,187,585]),
  (scl [-30,-21,35],[189,187,586]),
  (scl [-62,-30,-16,173],[188,187,587]),
  (scl [-62,-30,-21,-16,168],[189,188,187,588]),
  (scl [-62,-30,-16,170],[188,187,589])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-64,-39],[189,188,590]),
  (scl [-142,-39,-16],[189,188,591]),
  (scl [-39,30],[189,187,592]),
  (scl [-25,39],[187,593]),
  (scl [-39,-16,154],[189,188,594]),
  (scl [-142,-43,-21,-16],[189,596]),
  (scl [-59,-34],[189,597]),
  (scl [-80,-34,-21,-16],[189,188,598]),
  (scl [-61],[186,188,599]),
  (scl [-78],[1135,189,188,600]),
  (scl [-104,-86,-16],[189,601]),
  (scl [-127,-103,-86,-16],[189,602]),
  (scl [60,-139,-16],[189,188,603]),
  (scl [-138,137],[188,604]),
  (scl [-138,-16,136],[188,605]),
  (scl [-41,-16,28],[861,608]),
  (scl [-71,-16],[186,610]),
  (scl [-72,-127,-16,139],[189,611]),
  (scl [-72,-127,-28,-16,138],[189,612]),
  (scl [-72,-127,-115,60],[189,613]),
  (scl [-62,-127,55,-21],[189,614]),
  (scl [-127,-66,54,-23,-21],[187,618]),
  (scl [86,-55,-37],[187,621]),
  (scl [-53,-44],[188,622]),
  (scl [-44,-16,37],[188,623]),
  (scl [-51,-21,37],[188,624]),
  (scl [-80,-29,-21],[187,626]),
  (scl [-75,-63,-38,-21,-16],[188,631])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-70,-139,149],[188,187,633]),
  (scl [-139,138],[187,634]),
  (scl [-70,-149,139],[188,187,635]),
  (scl [-127,-115,47,-21],[188,636]),
  (scl [-69,-25],[188,187,638]),
  (scl [-44,-16,28],[187,639]),
  (scl [-51,-26],[188,641]),
  (scl [-127,-59,-122,-40,-21],[188,187,642]),
  (scl [-127,-59,-40,-21,-123],[188,187,643]),
  (scl [-121,-127,-59,-40,-21],[188,187,644]),
  (scl [-76,-55,-40],[188,645]),
  (scl [-40,-31],[189,646]),
  (scl [-24,38],[187,648]),
  (scl [-92,-48,-21,45],[187,649]),
  (scl [-129,128],[187,651]),
  (scl [-137,-49,-40,-21,148],[189,652]),
  (scl [-54,-38],[189,654]),
  (scl [-76,-62,-140,-33,-21],[189,656]),
  (scl [-76,-66,-38],[188,657]),
  (scl [-76,-104,-140,-29],[189,188,658]),
  (scl [-76,-140,-38,-29,-21,150],[189,188,659]),
  (scl [-76,-140,-38,-29,-21,148],[189,188,660]),
  (scl [-140,-38,16],[188,661]),
  (scl [-48,-21,29],[189,188,187,662]),
  (scl [-77,-24],[189,188,187,663]),
  (scl [-74,-62,-24,-21],[189,188,187,664]),
  (scl [-74,-63,-24,-21],[188,187,665]),
  (scl [-125,-21],[188,666])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-124,-21],[188,187,667]),
  (scl [-84,53,-21],[189,188,187,668]),
  (scl [-88,83],[189,669]),
  (scl [-74,-63,-30,-21],[188,187,670]),
  (scl [-74,-62,-30,-21],[189,188,187,671]),
  (scl [-84,-96,-40,-37],[188,672]),
  (scl [-102,-97,-37],[189,188,673]),
  (scl [-97,-40,-37,-123],[189,188,674]),
  (scl [-53,-124,-97,-37],[189,188,675]),
  (scl [-122,-97,-40,-37],[189,188,676]),
  (scl [-121,-97,-40,-37],[189,188,677]),
  (scl [-76,-57,-40,-37],[188,678]),
  (scl [-59,-40,-37,138],[188,187,679]),
  (scl [-76,-59,-122,-37,-21],[189,188,187,680]),
  (scl [-76,-121,-59,-37,-21],[189,188,187,681]),
  (scl [-76,-126,-59,-37],[189,682]),
  (scl [-76,-53,-122,-37,-21],[189,188,187,683]),
  (scl [-76,-121,-53,-37,-21],[189,188,187,684]),
  (scl [-76,-53,-126,-37],[189,685]),
  (scl [-76,-40,-37,-21,149],[189,188,187,686]),
  (scl [-76,-123],[189,188,187,687]),
  (scl [-63,-82,-37],[189,188,187,688]),
  (scl [-63,-83,-37],[188,187,689]),
  (scl [-63,-90],[189,188,187,690]),
  (scl [-63,-89,-37],[188,187,691]),
  (scl [-55,-40,-37,-123],[189,188,187,695]),
  (scl [-122,-55,-40,-37],[189,188,187,696]),
  (scl [-121,-55,-40,-37],[189,188,187,697])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-62,-66,-47],[188,698]),
  (scl [-66,-34,-21],[188,699]),
  (scl [-44,-37,16],[188,700]),
  (scl [-74,-51],[189,702]),
  (scl [-76,-62,-51,-40],[189,188,703]),
  (scl [-51,-125,-40],[188,704]),
  (scl [-51,-127,-55,-28,-16,135],[189,188,706]),
  (scl [-51,-127,-55,-28,-16,134],[189,188,707]),
  (scl [-51,-56,-127,-28,-16,149],[189,188,708]),
  (scl [-80,-116,-127,-28],[188,710]),
  (scl [-80,-127,-119,-139,-28],[188,711]),
  (scl [-116,-127,-81,-28],[188,713]),
  (scl [-127,-81,-117,-28],[188,714]),
  (scl [-75,-54,-47,41],[188,716]),
  (scl [-54,-126,75],[188,717]),
  (scl [-127,-55,-50,-16,152],[189,188,187,719]),
  (scl [-127,-102,-55,-49,-16],[188,187,720]),
  (scl [-127,-105,-55,-49,-16,138],[188,187,721]),
  (scl [-56,-95,-16],[188,187,722]),
  (scl [-127,-66,-103,-49,-16],[187,723]),
  (scl [-127,-66,-50,-49,-16,138],[187,725]),
  (scl [-70,-127,-49,-16,129],[187,726]),
  (scl [-75,-105,70,-16],[187,727]),
  (scl [-75,-127,-120,-153,-49],[188,728]),
  (scl [-75,-127,-119,-153,-49],[188,187,729]),
  (scl [-75,-127,-102,-49],[187,730]),
  (scl [-74,-63,-127,-119,-16],[187,732]),
  (scl [-103,-50],[187,734])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-75,-62,-50,-49,-40],[188,735]),
  (scl [-75,-62,-42],[188,736]),
  (scl [-75,-53,-127,-42],[188,737]),
  (scl [-75,-57,-127],[188,738]),
  (scl [-75,-127,-105,-59,-42],[189,188,187,739]),
  (scl [-62,-90],[188,187,741]),
  (scl [-74,-62,-127,-87,-40],[188,187,742]),
  (scl [-74,-127,-85,-40],[187,743]),
  (scl [-74,-57,-127,-40],[188,744]),
  (scl [-75,-62,-127,-105,-40],[189,188,187,745]),
  (scl [-53,-127,-40,129],[188,187,746]),
  (scl [-60,-74,-105,-16],[188,187,748]),
  (scl [-60,-126,-127,-49,-16,-194],[188,187,749]),
  (scl [-60,-124,-127,-49,-16,-194],[188,187,750]),
  (scl [-60,-75,-127,-49,-16,148],[188,187,751]),
  (scl [-75,-62,-47,-16],[188,753]),
  (scl [-70,-38],[189,188,754]),
  (scl [-142,-35,-16],[189,188,755]),
  (scl [-142,-48],[189,756]),
  (scl [-120,-142,-47],[189,188,757]),
  (scl [115],[189,188,758]),
  (scl [-81,66,-33],[189,188,759]),
  (scl [-51,-120,-34,-16],[189,760]),
  (scl [-76,-62,-51,-34],[189,761]),
  (scl [-63,-51,-68,-34],[189,762]),
  (scl [-77,-34],[188,763]),
  (scl [-59,70],[189,188,765]),
  (scl [-57,-66],[188,766])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-59,-33],[1136,189,767]),
  (scl [-70,59],[189,188,768]),
  (scl [-62,-89,-49],[188,769]),
  (scl [-62,-83,-49],[188,770]),
  (scl [-60,-127,-82,-49],[188,771]),
  (scl [-137,-34,-29,-16],[186,189,188,774]),
  (scl [-57,-51,-65,-37],[188,775]),
  (scl [-57,-51,-69,-37],[189,188,776]),
  (scl [-71,-57,-51,-37],[189,188,777]),
  (scl [-77,-37],[189,188,778]),
  (scl [-51,-27],[188,779]),
  (scl [-51,-105,-29],[188,780]),
  (scl [-57,-51,-69,-39,-30],[188,187,781]),
  (scl [-57,-51,-65,-30],[188,187,782]),
  (scl [-62,-51,-81,-30],[187,783]),
  (scl [-76,-62,-51,-39,-30],[187,784]),
  (scl [-75,-62,-51],[189,188,785]),
  (scl [-75,-66,-24,140],[188,187,786]),
  (scl [-51,-91,66],[187,787]),
  (scl [-71,-57,-51],[189,188,788]),
  (scl [-71,-76,-47,-24],[188,187,789]),
  (scl [-37,-26],[189,790]),
  (scl [-6],[189,791]),
  (scl [223],[1289,186,874,997,998,1000,13]),
  (scl [-142,-36],[189,792]),
  (scl [-23,37],[187,794]),
  (scl [-69,-45],[189,795]),
  (scl [-102,-84,-16],[189,798])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-103,-84,-16],[189,799]),
  (scl [-79,-55,-16],[189,800]),
  (scl [-127,-138,-50,-37,-16,148],[189,801]),
  (scl [-80,-104,-45,-16],[189,187,803]),
  (scl [-72,-76,-51,-45],[189,804]),
  (scl [-62,-69,-23],[187,805]),
  (scl [-70,-16,129],[189,187,806]),
  (scl [-51,-105,-45,-16],[189,187,807]),
  (scl [-63,-68,-35,-31],[188,187,808]),
  (scl [-57,-65,-35,-31,-16],[189,188,187,809]),
  (scl [-57,-69,-35,-31,-16],[189,188,187,810]),
  (scl [-76,-171,-42,-25,-16],[189,188,187,811]),
  (scl [-102,-171,-42,-25],[188,812]),
  (scl [-127,-118,79],[188,187,813]),
  (scl [-125,-95,-138,-16],[189,188,814]),
  (scl [-95,-138,-16,194],[188,815]),
  (scl [-102,-96],[189,816]),
  (scl [-103,-96],[189,817]),
  (scl [-103,-85,-16],[189,818]),
  (scl [-102,-85,-16],[189,819]),
  (scl [-104,-84,-140,-16],[189,820]),
  (scl [-50,-26],[189,188,187,821]),
  (scl [-127,-150,-50,168],[189,822]),
  (scl [-51,-35],[189,826]),
  (scl [-60,-75,-50,-40],[188,827]),
  (scl [-75,-66,-40,-37],[188,828]),
  (scl [-74,-57,-24],[188,187,829]),
  (scl [-74,-62,-50],[189,188,830])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-71,-81,-50,-24],[188,187,831]),
  (scl [-74,-68,-24],[188,187,832]),
  (scl [-71,-56,-48],[188,835]),
  (scl [-60,-34],[1135,188,838]),
  (scl [-55,-34,-29,-21,137],[188,187,839]),
  (scl [-126,-33,-29,-21],[187,840]),
  (scl [-105,-50],[187,844]),
  (scl [-21,233,237],[221,496,20,852,335,851,24,988,989]),
  (scl [-127,240,21,233],[983,709,864,20,985,432,1238,718,1063,26]),
  (scl [-50,80,129,127,240,-228,237,-242],[858,873,847,857,1290,851,853,868,228,359,494,495,1238,841,842,1329,19,24,59,118,884,1054,14,26,200,1143,628,1301,860,1015,1160,1016,883,981,1189,1314,855,922,955,863,865,886,17,18,1131,377,122,1076,637,1107,22,1026]),
  (scl [-16,231,45,-51,127],[449,1022,851,200,1015,1160,18]),
  (scl [-40,229,24,29,27,26,28],[848,864,381,1006,1166,16]),
  (scl [44,40,231,45,-51],[449,1022,1005,18]),
  (scl [45,231,-105,-51,127,-228,-243],[873,847,1290,858,848,1278,1277,1161,227,851,864,853,1333,14,39,60,19,1070,1334,1335,875,395,632,16]),
  (scl [-45,-105,-51,49,-228,-243],[873,847,1290,858,227,886,1302,863,14,1070,60,19]),
  (scl [-80,233],[335,985,20]),
  (scl [-50,80,127,240,-228,237,-242],[858,873,847,857,1290,851,853,868,228,359,494,495,1238,841,842,1329,1332,19,24,1169,59,118,884,463,1054,14,26,1040,200,1143,628,860,1015,1160,1016,883,981,1189,1314,1082,855,922,955,1066,863,865,886,17,18,1129,1131,377,122,1024,1076,1107,1026,22]),
  (scl [233,237,-242,-243],[873,847,857,1136,1050,1290,1135,961,1330,15,164,1331,851,853,1338,1339,20,307,1021,1034,1214,1318,836,24,884,360,26,937,1337,1083,1336,84,116,14,1143,628,860,1016,1018,855,427,865,17,375,376,484,1088,1128,1129,1131,377,1040,965,1024,1281,1076,637,1107,1233,922,1026,23,129,132,22,498,882,21]),
  (scl [-228,-81,-51,-233,-242,-243],[873,847,1290,857,1136,1050,360,884,836,1318,1214,1034,1021,68,164,155,14,26,1143,1302,937,364,1083,1336,855,860,110,865,427,17,484,1129,23,1024,1233]),
  (scl [-81,-51,-243,-233,-242],[1341,15,852,851,988,989]),
  (scl [-51,237,-242,-243],[1340,307,335,24,1342]),
  (scl [-36,235,234,54,70,59,62,57,68,-16,-21],[1135,961,922,628,1143,388,1084,1291,1102,1107,1090,1095,1040,1140,927,21,485,1092,1093,22]),
  (scl [39,36,38,230,34,37,33,-21],[857,1130,17,1077]),
  (scl [45,54,70,59,33,-16,-231,49,47,-21,-81,-233],[858,1290,427,1119,922,1018,1016,628,1143,862,1083,1168,1080,19,438,169,170,167,865,1344,1345,1129,1131,377,1118,1076,637,1107,22,1026]),
  (scl [-34,-16,-21,-97],[863,1326,855,898]),
  (scl [-39,67,235,72,70,68,-16,-21],[628,1143,1129,1131,1118,1076,637,22,1026]),
  (scl [39,36,27,38,31,26,-232,24,29,34,37,33,28,-21,-233],[848,1290,864,1074,1130,1345,16,165]),
  (scl [-226,49,47,76,-233,-242,-243],[1290,858,1136,1050,93,89,19,469,647,843,23])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-74,54,44,41,33,-16,49,47,-21,-81,-233],[1054,1347,901,886,200,992,616,1056,18,1265,1346]),
  (scl [75,236,44,41,33,-16,49,47,-21,-81,-233],[1136,1050,248,360,1225,1351,993,23,606,986]),
  (scl [-75,38,-232,37,34,44,41,33,40,-21,-233],[1290,901,886,386,834,1096,18,1129,167,1345]),
  (scl [59,-231,54,33,-16,49,47,-21,-81,-233],[1054,1347,886,1268,1346]),
  (scl [-231,54,33,-16,49,47,-21,-81,-233],[858,1290,1054,1347,1080,438,865,862,886,1168,19,427,167,1354,965,1089,1129,1084,1345]),
  (scl [-21,-81,237,-242,-243],[873,847,858,1290,1054,360,1343,1340,607,851,1007,853,1350,14,200,862,1016,1119,248,860,1015,1160,1347,922,427,886,901,1080,1168,438,19,865,1353,1225,1352,173,1355,18,849,850,866,380,1349,1129,377,1024,1107,1348]),
  (scl [-74,45,231,127,-16],[851,1160,1015,200,616,740,18]),
  (scl [-42,39,38,34,230,37,33],[857,403,404,17]),
  (scl [34,230,229,234,54,231,75,127,57,68,-16,236,235,76],[1136,1050,848,857,1135,961,860,427,851,1160,864,1015,628,1143,200,886,1080,438,865,1357,23,905,975,1030,484,802,1107,1074,1130,1265,1358,18,849,866,380,16,17,1075,455,1256,1090,1091,1040,922,21,485,1092,22]),
  (scl [-34,75,-16,236,-81],[1136,1050,360,1083,1264,238,23]),
  (scl [231,34,75,47,127,57,68,-16,236,235,-228,76,-233],[1136,1050,858,1290,886,851,853,1357,23,881,843,19,136,104,117,1359]),
  (scl [75,47,127,-16,236,-228,-81,-233,-242],[1290,858,1136,1050,851,853,1018,1016,152,360,1360,1361,183,19,647,843,23]),
  (scl [47,127,-16,236,-228,-81,-233,-242],[858,851,1160,853,1015,200,1362,269,386,387,469,18,19,183]),
  (scl [-75,230,234,-47,41,33,-16,235,-81],[857,1135,961,825,406,427,1018,1016,628,1143,1054,876,951,346,385,387,446,1224,1254,855,1083,1040,922,865,17,375,1088,1129,1131,965,1024,1076,637,21,1026,22,454]),
  (scl [-231,-47,41,33,-16,236,235,-228,-81,-233],[1290,1136,1050,857,825,408,406,427,360,125,110,1364,1360,23,484,1179,17,865]),
  (scl [-45,-16,236,-81],[886,387,1360]),
  (scl [41,231,-16,236,-228,-81,-233,-242],[1366,200,1002,619,1363,218,405,18]),
  (scl [-41,-16,240,-81],[1143,996,884,1015,1142,1017,436,1072,615,1232,26,1233]),
  (scl [-81,237,-242,-243],[1290,873,847,1340,1356,15,68,164,152,155,14,1368,1002,1057,1367,619,1365,1363]),
  (scl [-42,-16,81,237],[263,907,24]),
  (scl [-47,81,237],[236,408,24,993,945]),
  (scl [-80,69,70,65,-28,235,-16],[1259,851,628,1143,945,1047,935,993,724,22,922,1144,1145,1146,1117,892,518,946,6]),
  (scl [-228,-231,-16,237,-242,-243],[1290,858,1136,1050,1369,1370,244,1143,1371,1340,152,155,183,19,853,422,426,640,851,1005,615,1232,382,1372,24,464,772,846,23]),
  (scl [-231,-16,237,-242,-243],[858,1290,1369,1370,244,1371,1343,1340,1373,15,496,607,437,24,860,640,245,1134,625,837,427,19,855,1131,167,865,1345]),
  (scl [-45,-80,-16,-233,-242,-243],[1290,945,993,935,1047,932,931,628,1143,886,384,617,1293,796,1298,863,15,855,1324,164,152,22,26,919,936,1081]),
  (scl [-80,231,-16,-233,-242,-243],[1290,945,993,1375,1357,983,988,440,1072,619,864,1085,15,426,382,1301,152,1372]),
  (scl [-68,58,62,53,-35,-31,234,59,60,54,56,55],[1135,961,879,1303,21]),
  (scl [-16,237,-242,-243],[1136,1050,858,1290,848,857,1369,1371,1340,200,1143,628,1370,244,1374,1376,24,934,941,947,464,496,1296,846,894,1229,15,152,155,23,881,923,975,422,1014,484,1049,1179,1264,1276,793,802,1067,19,1005,1074,1130,851,860,865,1292,1265,136,104,117,18,849,866,380,16,17,1075,1256,1090,1091,1040,922,1377,1361,1304,1305,22])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [237,-242,-243],[1290,847,873,1340,1343,1369,1371,1378,14,67,15,496,607,24,851,452,853,1350]),
  (scl [-48,-21,-16,236],[1136,1050,244,469,647,843,1178,1019,23,1078,1175,1176,952,1058,519,1086,5]),
  (scl [49,48,-21,232],[858,1072,19,1007]),
  (scl [-233,-242,-243],[847,873,1290,1136,1050,1379,101,14,1143,180,185,177,15,1380,1381,853,422,548,851,615,607,1110,23,1103,1100,1101,1104,1217,1218,892,1]),
  (scl [-21,233,-16,236],[1136,1050,1143,221,20,1214,852,1152,851,615,1276,1110,23,1103,1100,1101,1104,1217,1218,892,1]),
  (scl [-138,-51,44,41,33,-228,-16,-237],[1290,857,836,1318,449,1022,427,200,926,1140,375,1326,890,886,855,18,865,114,17]),
  (scl [38,70,-51,-76,44,41,33,-228,-16,-237],[1290,857,1135,961,1265,1038,1384,927,836,1318,449,1022,694,1107,924,268,427,628,1143,200,1167,863,886,18,130,133,114,17,1088,1128,1129,1131,1282,1040,1076,637,922,1026,22,498,882,21]),
  (scl [-24,137,-47,-51,240,-16],[1034,1021,855,1070,1069,26]),
  (scl [-51,-76,44,49,41,33,232,240,-228,-16,-237],[858,1290,857,427,200,227,1022,449,1318,836,19,1384,1156,888,1386,863,865,886,1385,18,1024,114,1129,17]),
  (scl [-50,49,232],[858,868,228,19]),
  (scl [-237,-242,-243],[961,1135,1050,1136,857,1290,858,847,873,101,180,14,200,1143,628,1382,1383,15,164,146,1331,851,860,1015,853,1160,427,1388,20,227,1022,449,1214,1318,836,1384,1387,19,1156,927,888,1386,863,865,886,18,130,133,114,17,376,484,1088,1128,1129,1131,23,1040,965,1024,1076,637,876,346,979,363,385,1283,833,1026,21,22,1266]),
  (scl [-242,-243],[1379,1389]),
  (scl [38,44,41,33,-16,-51,-228,-237],[1290,857,1136,1050,1135,961,1384,927,427,628,1143,200,836,1318,1214,449,1022,1167,863,886,18,130,133,134,114,17,376,484,1088,1128,1129,1131,1040,965,1024,1076,637,1385,1026,23,876,346,979,363,385,1283,833,21,22,1266]),
  (scl [-75,234,-140,54,59,58,53,60,-16,-51],[1135,961,876,877,979,385,1283,21]),
  (scl [-16,-47,127,-51,-228,-237],[1290,1136,1050,851,1214,1143,628,860,1015,1160,1384,1156,927,888,1391,865,481,486,629,630,1171,1255,855,438,1179,1386,915,1068,1080,158,161,162,955,1083,1392,23,268,280,1299,22]),
  (scl [-76,56,-45,-38,235,234,-47,-51],[1135,961,886,1326,796,865,995,971,208,1255,1171,630,486,481,694,1287,1173,1262,1299,1107,22,879,1263,21]),
  (scl [-38,235,236,234,231,240,16,-47,-51],[1136,1050,1135,961,1214,1034,449,1022,1021,865,869,383,389,481,486,630,1171,1177,1255,971,995,1179,1070,18,26,886,796,956,1326,1394,23,968,346,979,1283,833,1284,21,922,1286,22]),
  (scl [44,38,230,229,231,28,-51],[857,1167,863,886,836,1318,1277,1161,1005,1335,1057,483,1334,17,213]),
  (scl [-47,127,-51,-228,-237,-243],[873,847,1290,848,851,864,1277,1161,1034,1021,1393,14,100,83,96,99,39,181,71,1395,1167,863,886,1336,26,1396,875,395,632,16,1067,890,1069]),
  (scl [49,-51,-228,-237,-243],[858,1290,873,847,1034,1021,227,1072,851,1397,19,145,57,123,14,1333,860,1015,1160,886,1302,1384,863,26,1156,855,888,1069]),
  (scl [137,60,63,62,-149,57,55,56,-40,234,-28],[1135,961,851,988,1085,1249,984,1039,892,1140,1157,1195,1038,21]),
  (scl [44,-49,-51,-237,-243],[873,847,1290,1136,1050,853,851,709,988,1085,1110,984,1037,422,399,1214,619,14,83,96,99,1335,23,972,1165,1194,1202,1215,978,1106,1055,1020,1399,888,1170,1156,3]),
  (scl [-55,-16,-28,-51],[851,709,1100,1101,1104,1217,1218,892,1]),
  (scl [-51,-228,-237,-243],[1136,1050,1290,1214,1398,853,422,851,988,709,1085,1110,1400,374,382,1004,1008,1010,1143,1301,1401,1107,1103,1106,23,159,22,1109,1108,952,1058,519,1060,930,4]),
  (scl [-21,-228,-237,-243],[1290,873,847,858,1402,221,607,20,851,1007,94,177,184,853,14,19,1380]),
  (scl [-69,-42,230,33,-16],[427,1029,486,637,1358,1131]),
  (scl [-65,-48,230,33,-16],[857,650,1041,427,915,1026,462,855,1076,865,1131,17]),
  (scl [-70,-48,230,37,33],[857,650,1041,964,1024,1255,1129,17])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-39,-62,-76,-42,-16],[1129,1131,1120,1076,1306]),
  (scl [34,39,26,-42,230,229,127,-16],[848,1130,1074,441,860,427,851,864,1080,1358,438,16,379]),
  (scl [-48,230,235,229,236,127,-16],[1136,1050,860,427,628,1143,244,469,1043,647,843,266,23,268,694,1107,1404,1405,1406,22,922,1407,1408,863,855,917,918,919,920,921,903,5]),
  (scl [-233,236,127,-16,-228,-237,-243],[1290,858,1136,1050,1135,961,851,1160,853,1015,200,156,177,106,148,151,120,128,1409,19,218,405,408,18,886,960,793,863,491,1044,1133,1326,855,438,1070,958,959,26,956,1048,1174,957,902,23,914,877,1254,21]),
  (scl [-75,62,-140,60,59,58,53,54,234,-50,-16],[1135,961,876,877,385,878,21]),
  (scl [62,76,60,59,58,53,-24,77,54,234,-50,236,-16],[1136,1050,1135,961,855,1411,23,904,966,973,1321,21]),
  (scl [-62,-140,240,-50,-16,242],[940,938,1329,1238,981,903,26,939,948,949,27]),
  (scl [236,127,-16,-228,-237,-243],[1290,851,1160,853,1015,628,1143,200,1402,1390,1410,20,494,495,1388,141,142,145,123,18,886,960,384,793,1293,796,863,491,1044,1133,1326,855,1167,1413,922,1412,268,1173,280,22]),
  (scl [127,-16,-228,-237,-243],[1290,1402,851,853,1414,143,153,1388,20]),
  (scl [-152,-50,-127,-16],[1081,908,1055,519,1317,8]),
  (scl [-68,76,236,-127,-16],[1136,1050,1049,833,724,23]),
  (scl [72,68,235,-50,-127,-16],[1416,1226,1107,988,1085,1301,619,382,1072,426,983,628,1143,1020,22,926,1231]),
  (scl [233,-127,-16,21,51,-228,-237],[1290,1259,983,864,984,20,1331,161,162,1416,1226,1103,1417,1418,922,1144,1145,1146,1117,892,1297,518,2]),
  (scl [-72,76,104,236,240,-127,-16],[1259,1136,1050,983,864,1072,1049,922,1144,1145,1146,1117,892,518,2,1253,23,992,1250,1294,1295,26]),
  (scl [-74,63,60,234,-127,-16],[1135,961,1139,893,1117,1072,549,988,987,982,984,962,904,973,620,21]),
  (scl [63,60,76,234,236,-127,-16],[1136,1050,1135,961,1139,893,1117,1072,549,988,987,982,1049,983,962,1421,23,876,385,1031,21]),
  (scl [-75,72,68,235,240,-127,-16],[988,1085,1301,983,864,1072,426,619,382,1372,1063,628,1143,346,1236,1233,22,26,1230]),
  (scl [76,235,236,240,-127,-16],[1136,1050,988,1085,1301,983,864,1072,426,619,382,1372,1063,1049,628,1143,1417,1420,1423,23,347,500,22]),
  (scl [-16,-228,-237,-243],[1290,1403,1402,1415,983,984,988,1072,619,864,1085,426,382,1301,1419,156,184,151,1372,1063,1424,1103,1149,1227,752,1138,926,26,1228]),
  (scl [-228,-237,-243],[1290,847,873,1402,1403,1425,14,68,100,60,20,1331,1388,851,853]),
  (scl [16,-237,-243],[873,847,1290,1426,15,221,14,94,20,852,1152,851,1213,1072,1400]),
  (scl [-150,-127,-16,-21],[952,1058,519,1060,4,930]),
  (scl [-57,-127,-21,-16],[1111,1112,1113,1114,1115,1116,9]),
  (scl [-127,-16,-21,-237],[1136,1050,1290,1135,961,628,1143,962,983,988,1049,1072,607,619,982,864,1085,987,548,426,549,428,1010,1401,1110,1301,1107,1103,1106,1147,23,1020,1428,1055,1108,1219,1109,22,179,21,1429]),
  (scl [-57,67,235,69,70,65,66,64,71],[879,906,22]),
  (scl [-63,-140,-42,-16],[909,910,911,912,913,914,11]),
  (scl [-237,-243],[1290,1426,15,221,1427,1143,628,1430,851,853,852,20,177,1381,244,1178,1380,266,901,1019,506,507,627,1272,1327,178,1107,1432,1109,22,922,917,918,919,920,921,903,5]),
  (scl [-42,-21,-16,237],[1370,901,1054,1347])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-34,-21,-16,237],[496,1134,1347,24,1054]),
  (scl [81,-21,-16,237],[1259,858,1290,1435,1080,438,865,886,1434,244,1330,496,1371,24,1158,437,945,837,625,860,640,993,1131,427,19,1357,1345,167]),
  (scl [127,68,-81,34,42,-233,-21,-16],[858,1290,1119,922,1080,438,865,886,244,248,200,851,1007,860,1015,853,1160,427,19,1353,1225,1352,1355,173,18,849,850,866,380,1349,1129,377,1024,1107,1348]),
  (scl [-127,-81,-21,-16],[1143,607,364]),
  (scl [-21,-16,237],[1330,1434,1435,1436,1438,1016,1437]),
  (scl [-231,48,127,236,-233,-81,-228,-16],[1290,858,851,853,1015,860,126,121,1365,19]),
  (scl [42,127,236,-233,-81,-228,-16],[858,1290,851,1160,853,1015,1366,1083,1018,1016,360,200,244,1440,18,218,386,19,1361,137]),
  (scl [127,236,-233,-81,-228,-16],[1136,1050,857,858,1290,1366,1083,1080,438,865,360,851,860,853,427,1441,269,403,404,405,740,23,484,843,17,19,117]),
  (scl [-153,116,117,-75,-127,118,242],[1072,1234,1235,27]),
  (scl [-233,-81,-16,-243],[1259,1136,1050,1290,360,942,1433,1439,15,1390,155,1442,983,1049,1072,991,864,23,640,1223,1222,1368,149,1443,952,1108,1422,927,1253,928,1140,1141,2,518]),
  (scl [-127,233,-81,21,-16],[984,1072,709,427,20,1260,1231,926,928,1140,1141,1297,518,2]),
  (scl [34,-232,-50,44,41,33,-81,-228,-16],[1290,857,1329,842,841,495,494,427,1016,996,884,628,1143,200,886,1080,18,438,124,122,109,865,26,17,981,1314,1129,1131,377,922,955,1024,1076,637,1107,22,1026]),
  (scl [-50,44,49,41,33,-81,-228,-16],[1290,996,884,1329,1388,1446,863,1083,855,1366,883,144,26]),
  (scl [-45,-232,-51,-81,-228,-16],[1290,1034,996,884,1302,1366,26,144]),
  (scl [-232,60,-51,44,41,33,-81,-228,-16],[857,1136,1050,1290,1135,961,836,1318,1214,1034,449,1022,427,1018,1016,996,360,884,628,1143,200,1448,1083,18,1080,124,122,109,438,26,865,17,376,484,1088,1128,1129,1131,377,1040,965,1024,1281,1076,637,1107,1233,922,1026,22,23,498,882,129,21]),
  (scl [-236,58,-231,34,60,-51,33,-81,-228,-16],[1290,857,1135,961,1080,438,865,836,1318,427,1018,1016,628,1143,113,129,132,17,376,1088,1129,1131,377,965,1024,1281,1076,637,1107,922,1026,22,498,882,21]),
  (scl [-39,236,-105,74,76,-16],[1136,1050,484,1129,23,1024,1233]),
  (scl [-105,-231,34,-47,60,-51,33,28,-81,-228,-16,242],[857,1290,848,1136,1050,1135,961,1080,438,865,836,1318,1277,1214,1161,1036,1035,427,864,1018,1016,360,942,628,1143,1042,27,1258,1040,1450,1451,1074,1130,17,111,112,102,16,1075,1089,1090,1094,1268,1233,23,905,1030,1091,1107,21,922,882,485,1092,22]),
  (scl [34,60,-51,41,33,28,-81,-228,-16,242],[858,1290,857,1136,1050,1135,961,227,853,1160,1449,19,836,1318,1214,1034,449,1022,427,1018,996,360,884,200,886,1080,18,438,865,1452,26,135,131,115,17,376,484,1088,1128,1129,377,23,1040,965,1281,979,385,21]),
  (scl [-72,-140,-148,-16],[922,917,919,920,921,903,5]),
  (scl [72,-119,235,-45,66,69,-140,68,-16],[916,915,628,1143,954,22,953]),
  (scl [-24,-51,-81,-228,-16,242],[1290,1036,1035,1034,1016,1054,996,942,884,855,974,438,890,937,1068,951,1080,26,955,1360,1083,1261,160,27,1455,922,917,919,920,921,903,316,10]),
  (scl [-81,-16,-243],[857,1290,1136,1050,1433,1439,15,200,1390,884,360,996,1444,1445,851,860,1015,853,1160,427,1447,20,1022,449,1034,1214,1318,836,1456,863,865,886,1453,18,880,975,375,17,113,115,23,26,1233]),
  (scl [-51,81,237],[307,335,24]),
  (scl [-79,236,24,51,42,47,-228,-16],[1136,1050,858,1290,848,857,863,886,544,865,244,628,1143,200,934,941,947,359,464,1296,846,894,1229,20,23,881,975,422,1014,484,1049,1276,802,19,1005,1074,1130,851,860,1292,1265,121,136,104,117,137,18,849,866,380,16,17,1075,1256,1090,1091,1040,1377,1359,1304,1305,1431]),
  (scl [33,-80,45,48,47,-228,-16],[858,1290,945,993,1338,427,1087,984,19,1357,121]),
  (scl [-63,116,118,-127,-74,117,-16,242],[1237,733,27]),
  (scl [-139,-28,118,-127,-80,242],[1220,944,943,1221,27])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [79,45,-16,-243],[1290,1433,1457,1370,244,1371,1439,15,1390,24,944,945,1338,993,1460,860,1057,1267,619,1308,490,1142,1268,382,1220,1461,1462,1372,928,147,927,1421]),
  (scl [24,-16,-243],[1290,1433,1457,1458,1370,1371,1439,15,863,886,1463,359,1459,20,155]),
  (scl [-79,-16,-243],[1136,1050,1290,1464,1179,1433,1457,1458,1439,15,947,359,464,846,894,20,23,155]),
  (scl [-16,-243],[858,1290,1433,1143,628,1439,15,1457,1371,1370,244,1464,854,855,974,438,640,915,916,1080,19,1083,1465,24,931,932,1047,1338,935,1298,933,137,140,26,22,936,919,1081]),
  (scl [-34,-81,-228,-243],[847,873,1136,1050,1290,996,360,884,1466,14,60,68,1071,1083,1264,853,387,1388,20,1034,1214,1337,23,26,73]),
  (scl [-77,230,36,35,27,26,28,34,229],[848,857,864,923,484,1179,1276,1067,1074,1130,865,16,17,392]),
  (scl [24,29,230,231,-51,28,229],[848,1277,1161,864,865,1396,875,395,632,16]),
  (scl [-240,-51,28,34,-97,76,229,-228,-226],[1290,1136,1050,836,1318,1277,1214,1161,886,52,73,45,1468,23,951,1067,1469,994,415,1335]),
  (scl [30,33,230,24,29,36,35,27,26,28,34,229],[857,848,865,864,1129,1130,17,16,397]),
  (scl [41,-75,58,230,235,234,24,29,-47,-51,28,34,229],[1135,961,1283,385,979,346,968,836,1318,1277,1161,1057,1224,1471,965,1024,482,1074,375,1127,21,1266,1279,1280,1286,1431]),
  (scl [49,34,-97,103,76,118,104,-228,-243],[847,873,858,1290,1136,1050,848,886,1466,14,60,39,68,1390,1072,1388,851,20,864,227,1034,1035,1036,1161,1214,1277,1318,836,19,1470,26,1042,1278,1336,1070,27,48,49,50,40,1258,1468,1040,23,1472,1001,402,448,16]),
  (scl [70,63,62,57,56,55,60,53,234,58],[1135,961,1038,1265,21]),
  (scl [-228,79,-243],[847,873,1290,1136,1050,1466,14,1433,68,1330,1338,24,884,942,360,996,1054,1467,886,1473,853,400,422,1004,489,851,1039,451,984,988,709,1331,1085,20,52,73,70,495,18,23,1249,1319,968,385,1242,1239,977,1474,1268,1195,928,1140,1155,1055,7,715]),
  (scl [-127,-21,79,237],[988,440,607,989,24]),
  (scl [-70,229,230,29,36,28,-21],[848,864,964,1024,1025,1255,1268,1129,1167,1267,1345,397,447,701,16]),
  (scl [-37,229,29,28,-21],[848,864,871,872,980,397,447,701,16]),
  (scl [-30,58,70,235,234,-74,66,-21],[347,973,967,482,1074,1123,1187,1186,375,1127,1077,1474,1026,1159,925,1431]),
  (scl [24,34,30,229,230,29,36,28,-21],[848,1129,1130,1478,864,865,1345,392,393,773,16]),
  (scl [34,30,229,230,231,42,29,36,28,-21],[886,1480,854,870,994,415,18]),
  (scl [58,235,234,229,230,231,-74,29,36,66,28,-21],[1135,961,1477,1265,1038,740,973,967,1479,1481,863,491,1326,1321,1180,1181,21]),
  (scl [235,234,-21,229,230,231,-74,29,36,66,28],[1482,971,1028,1044,1480]),
  (scl [-80,79,-243],[847,873,1290,1433,1475,15,1476,851,853,1330,1466,14,945,1047,837,1153,993,1178,1381,78,182,75,85,86,1483]),
  (scl [-74,36,235,234,229,230,231,29,28,-21],[500,1483]),
  (scl [24,33,74,36,229,230,29,76,28,236,-233,-21],[1136,1050,1478,853,1178,1381,863,865,1480,1345,381,395,1001,484,1353,23]),
  (scl [-24,74,231,-81,236,-21],[1136,1050,360,854,870,994,415,1179,23,387,1083,18,901]),
  (scl [36,235,234,229,230,231,29,-81,28,236,-233,-21],[360,1485,1487,863,1486,1480,206]),
  (scl [235,234,-21,229,230,231,29,-81,28,236,-233],[1488,856,380,403,450,493,1065,18]),
  (scl [29,79,-243],[847,873,1290,1433,1484,24,1475,15,1476,851,853,1466,14,1330,93,1178,1381,78,182,75,85,86,1489])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-140,-21,-81],[889,890]),
  (scl [79,-243],[1433,1475,15,1484,24,1490,1067,1491]),
  (scl [-243],[873,847,1290,1466,14,1492,307,359,496,20,15,68]),
  (scl [-233,-16,-140,-81,-228],[1079,1135,1290,858,885,1080,1083,887,1054,951,1360,544,883,891,996,884,138,154,19,26,1070]),
  (scl [-16,-140,-81,-228],[1079,1259,1290,1054,951,883,1059,891,885,996,884,207,1080,544,1151,436,1360,1083,1447,1494,20,1456,1302,163,26]),
  (scl [-236,233,-140,-81,-228],[1079,847,873,1290,1495,14,883,891,996,884,56,73,1388,26,20,937]),
  (scl [233,-140,-81,-228],[1079,847,873,1136,1050,858,1290,1495,14,1054,951,883,923,891,996,360,884,1496,23,408,647,1214,19,20,58,1329,26]),
  (scl [-140,-81,-228],[1079,873,847,1290,1136,1050,858,1054,360,891,923,951,1495,14,1497,63,54,23,408,647,19]),
  (scl [-47,75,28,230,229,236,29,76],[1136,1050,857,848,864,406,408,825,23,484,1179,1264,1276,1074,1130,865,17,392,393,773,16]),
  (scl [75,49,230,229,232,236,29,76],[858,1136,1050,1072,851,1499,19,647,843,23]),
  (scl [-33,24,28,229,29],[848,864,206,392,393,394,773,16]),
  (scl [30,24,35,34,36,28,230,229,29],[857,848,1501,865,864,1129,1130,17,397,447,1288,16]),
  (scl [-30,42,45,43,231],[381,395,1001,18]),
  (scl [49,231,230,229,232,236,29,-81],[858,360,1072,851,1500,386,387,469,834,1083,19,405,406,1503,1502,854,994,415,18]),
  (scl [-40,138,-75,-105,-49,234,235],[833,853,851,1242,385,346,968,988,1085,984,1039,1037,420,1249,1248,1320,1195,922,1268,1020,1474,372,1011,485,22]),
  (scl [-233,-226,-81,-228],[1290,1136,1050,1498,1067,1054,996,360,884,62,63,66,54,32,42,47,61,1504,853,399,400,422,845,851,1037,1039,451,26,984,1424,23,712,1213,489,968,346,385,1242,833,928,1505,18,266,1240,1243,1241,922,1268,1020,1474,372,1011,485,1098,22]),
  (scl [-42,233],[1022,495,20]),
  (scl [231,-50,41,230,-75,229,-226,-81,21],[857,1290,463,1040,977,841,1316,1064,1057,1002,387,1083,834,386,385,968,15,1506,1507,1498,1067,1503,18,1129,389,415,1334,1319,17,851,823,1072,1331,1242,1239,70,1474,1268,1195,928,1140,1155,1055,7,715]),
  (scl [-50,41,230,-75,229,-226,-81,21],[1290,858,469,1054,996,884,15,228,1329,1508,46,52,19,26,845]),
  (scl [-231,28,-51,41,230,-75,229,-226,-81,-228],[1290,858,996,1034,884,360,1054,387,1083,1470,26,1042,853,1036,1035,469,1498,1067,942,53,46,48,49,27,19,1258,1070,1040,1472]),
  (scl [41,230,-75,229,-226,-81,21],[387,386,15,1506,1507,1498,1067,1002,1509,20,709,851,1510,18,1469,415]),
  (scl [230,-75,229,-226,-81,21],[387,1083,834,15,1506,1498,1067,1511,854,1001,1005,492,1502,851,984,1445,1213]),
  (scl [-75,229,-226,-81,21],[1290,858,848,15,1506,1507,1498,1067,996,884,386,387,469,1512,40,41,45,1503,1331,1129,851,1130,853,864,1388,19,20,1034,1161,1277,26,1070,1334,16,1335,632]),
  (scl [-230,229,-226,-81,21],[1290,858,1136,1050,848,1513,15,1506,1498,1067,996,360,884,40,41,43,45,1331,851,853,864,1388,20,227,1034,1161,1214,1277,19,26,23,1070,484,793,1334,1074,1130,1335,16,632]),
  (scl [-44,24,28,230,229,29],[863,395,999,1032,1502]),
  (scl [-35,233],[1318,841,20]),
  (scl [-36,233],[836,842,20]),
  (scl [-50,40,45,44,49,42,-226,-228],[1290,1005,494,1388,18,46])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [24,28,230,75,229,-226,-81,-228],[1136,1050,1290,853,1506,1517,1516,1507,1498,1067,360,863,1515,1502,886,381,1074,484,1518,20,1214,1469,23,50]),
  (scl [45,77,40,44,49,75,233,-226,76,-228],[1136,1050,1290,1507,1518,20,1214,1335,23,50]),
  (scl [-51,-24,49,75,-226,-81,-228],[1136,1050,1290,858,1179,996,360,884,227,1034,1214,23,56,73,19,26,1070]),
  (scl [28,230,75,229,-226,-81,-228],[1290,1136,1050,1506,360,853,1519,970,974,994,995,415,1179,1268,1520,796,237,1521,20,1388,1323,55,56,23,347,1322,1324,22,922]),
  (scl [229,-226,-81,21],[1136,1050,1290,15,1506,1054,360,1513,1514,1522,851,451,1049,1331,23,73]),
  (scl [-77,39,58,38,34,-47,-51,234,230,36,35,-81],[857,1135,961,975,1276,17,425,1057,1267,1260,950,435,1268,1211,1266,882,1038,21]),
  (scl [-44,57,70,-75,39,16,58,38,34,-51,234,230,36,35],[1135,961,857,1265,1038,1283,979,385,968,1150,1213,21,17,764]),
  (scl [-66,70,-75,39,16,58,38,34,-51,234,231,230,36,35],[857,886,1266,1525,1005,1335,1057,1320,17]),
  (scl [70,-75,39,16,58,38,34,-51,235,234,231,230,36,35,-81],[857,1493,1135,961,1283,979,385,346,968,886,1054,1038,1265,1526,1260,17,1213,442,1335,420,705,1216,1190,1192,1193,28,1191,21,1273,1274,1275,1431]),
  (scl [-226,-81,21],[1290,858,1136,1050,857,996,360,942,884,15,1506,1507,1516,1517,1523,29,30,31,33,34,35,37,38,1331,851,853,1388,20,227,449,1034,1035,1036,1214,19,26,1042,1070,27,863,865,1258,886,1040,1333,1503,1129,1524,23,1527,1268,824,1267,1335,17,1213]),
  (scl [233,230,236,-75,-229,-81,21],[847,873,857,1290,834,190,15,1498,1528,14,855,865,863,996,360,884,1516,1445,851,860,1015,853,1160,427,1447,17,20,375,1451,1034,1453,26,108]),
  (scl [-233,236,-229,-16,-81,-228],[1290,1442,107,1072,1368,640]),
  (scl [236,-75,-229,-81,21],[847,873,1290,1528,14,269,386,15,1498,855,863,886,200,1530,1445,1529,851,1015,102,1160,18]),
  (scl [-75,-229,-81,21],[847,873,1290,15,1498,1528,14,855,863,886,200,386,269,1531,105,103,1445,851,1015,1160,18]),
  (scl [-236,50,127,-229,45,-16,-228],[1290,105,103,20,1333]),
  (scl [-229,-81,21],[847,873,1136,1050,1290,857,15,1498,1528,14,855,863,886,865,360,1532,436,1002,1057,640,619,427,1447,1533,1530,1516,1517,20,1214,1333,23,102,484,17]),
  (scl [-77,-231,-51,41,33,28,36,35,229,-16,-81,-228],[1290,1277,1161,1498,855,863,975,1468,1453,116]),
  (scl [-230,-75,-231,-51,41,33,28,-16,-81,-228],[1290,1034,1498,855,863,996,884,116,115,1453,26,880,1233]),
  (scl [233,236,-81,21],[847,873,1136,1050,857,1135,961,1290,1534,15,1498,1528,14,855,863,886,865,1018,1067,996,360,884,1516,1517,1445,851,860,1015,853,1160,427,1447,20,1034,1214,1333,1535,23,968,385,979,1283,1536,17,1502,375,376,1088,1451,965,1028,26,21,131]),
  (scl [236,-81,21],[847,873,1259,1136,1050,1290,1528,14,360,942,15,1537,1442,983,1049,1072,991,864,23,640,1223,1222,1368,157,149,1443,952,1108,1422,927,1253,928,1140,1141,2,518]),
  (scl [42,41,232,231,45,-16],[858,640,1002,200,244,18,19,218]),
  (scl [-233,-236,229,-16,-81,-228],[1290,858,1498,855,863,886,865,1016,628,1143,1067,996,884,150,127,138,154,119,1368,1002,1057,640,619,427,851,1539,266,403,404,405,1404,1358,1502,19,377,1131,1024,1053,1405,1107,1076,26,22,1307,922,1120]),
  (scl [-81,21],[873,847,1290,857,15,1498,1067,1528,14,855,863,865,886,1534,1538,1540,1516,1517,1445,851,860,1015,853,1160,427,1447,20,1333,113,1502,17,1028,375,1450]),
  (scl [237,233,81],[1338,1458,24,20,359]),
  (scl [41,-16,232,-237,233,-228],[858,1507,244,1002,640,619,19,1388,1393,20]),
  (scl [-16,127,232,-237,233,-228],[1543,1015]),
  (scl [233,-236,21],[1290,873,847,1541,15,1542,143,162,72,1331,1544,14]),
  (scl [-236,21],[1290,873,847,858,1259,1493,1541,15,1545,63,153,150,138,14,1371,1143,628,1370,244,19,853,640,426,851,1037,615,1005,1301,382,1372,24,947,1046,731,797,934,22,922,1144,1145,1146,1117,313,314,1310,1309,1252,1251,28])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-127,-16,237,-233,21],[1290,1541,1370,1458,1371,1546,15,983,984,988,1072,619,864,872,1085,426,382,1459,1301,24,1308,944,945,1372,1220,993,152,147,1461,1462,1421,928,927]),
  (scl [-80,240,235,33,48,-16,47,-228],[628,1143,931,932,945,1047,935,1460,993,886,384,1293,796,1298,863,26,855,1324,936,22,903,922]),
  (scl [-16,237,-233,21],[858,1290,1136,1050,1541,1458,1371,1546,15,1370,244,1547,851,860,853,19,137,140,1548,24,947,464,846,1459,894,1179,23]),
  (scl [-48,237,21],[1136,1050,1546,1541,469,647,843,993,23,945,464,24]),
  (scl [62,65,69,59,68,57,53,64,67,56,55,66,58,-23,234,235],[1135,961,1268,1038,922,1020,22,21,372]),
  (scl [65,69,59,84,-40,-74,66,-49,234,238,235],[1259,1045,1268,853,851,747,1247,988,1085,1249,413,1246,420,967,1105,347,973,1039,1037,1551,373,466,1244,1245,1269,1270,22,1185,1146,25,1271]),
  (scl [-65,59,57,53,56,55,-49,234],[1135,961,1268,1038,853,1039,453,1033,485,21]),
  (scl [79,41,44,-49,234,231,238,235,242,237,81],[853,851,988,1085,984,1039,1037,400,399,24,1308,945,1047,1462,993,928,967,973,740,18,1188,1249,1247,1195,1268,1553,1552,1011,1027,1300,1474]),
  (scl [237,-233,21],[873,847,1290,858,1136,1050,1546,1541,15,1371,1549,14,67,62,54,65,47,61,1550,19,853,422,1004,489,851,1554,464,846,772,23]),
  (scl [-127,80,-233,21],[1290,847,873,15,1555,64,14,151,156,1546,984,1072,709,1424,1063,1103,1149,1227,752,1138,926,26,1228]),
  (scl [74,-233,21],[1290,847,873,858,1136,1050,15,1555,64,14,200,128,120,151,148,106,156,139,1546,993,945,1556,851,1015,1409,853,1160,19,218,405,18,886,384,793,863,491,1044,1326,855,438,1070,959,958,26,956,1048,1174,957,902,23,914,1254,877,1474]),
  (scl [-233,21],[1290,873,847,858,1546,15,1555,139,156,64,151,14,1557,904,408,647,19,853,851,1424,1103]),
  (scl [-127,21],[1290,873,847,1541,1558,1542,15,709,1331,1419,74,14]),
  (scl [16,21],[873,847,1290,858,1559,851,853,1541,1558,1542,1546,15,14,51,44,69,71,57,74,36,1388,20,227,1021,1034,19,1395,1167,1469,1067,1278,890,1069,26]),
  (scl [-51,21],[1290,15,1541,1558,1542,1559,1560,1544,145,123,851,1160,1015,860,1021,1034,1333,1384,1391,1302,1156,865,26,888,855,1069]),
  (scl [21],[1290,15,1541,1546,1558,1507,1542,1559,851,1560,200,1143,628,1544,1015,1160,123,141,142,145,146,1561,20,494,18,886,960,384,793,1293,796,863,491,1044,1133,1326,855,1167,1413,922,1412,268,280,1173,22]),
  (scl [-50],[1562,221]),
  (scl [110],[1562,929]),
  (scl [-79],[1562,496]),
  (scl [-87],[1562,1051]),
  (scl [-125],[1562,1182]),
  (scl [-124],[1562,1183]),
  (scl [-24,-76,148,-16],[1562,855,438,1167,1176]),
  (scl [-102,236,-16],[1290,1563,1136,1050,1135,961,1562,1439,1430,851,852,20,853,1380,1381,172,166,168,171,860,427,1160,1015,248,200,293,530,609,1294,1311,1086,928,1100,1169,992,606,927,1110,1301,986,23,1225,1265,899,924,1569,863,865,544,886,901,18,849,850,866,380,1132,1349,1481,1040,1088,1131,1097,21,1125,1120,1121,1122,1124,1126,12]),
  (scl [24,-103,236,-16],[1290,1563,1136,1050,1135,961,1562,1312,606,986,1295,992,1439,1430,851,852,20,853,1380,1381,172,166,168,171,860,427,1160,1015,248,200,863,865,544,886,901,1353,18,23,1225,849,850,866,380,1132,899,924,694,1349,1477,1481,1040,375,1088,1131,1265,1097,21,1125,1120,1121,1122,1124,1126,12]),
  (scl [-103,236,-16],[1290,1563,1562,1136,1050,1439,1430,851,852,20,853,1380,1381,174,628,1143,595,1295,1312,1313,1081,992,606,955,1086,986,1571,855,974,1569,915,916,919,23,346,833,22]),
  (scl [-24,-104,236,-16],[1290,1563,1136,1050,1562,1137,1048,1439,1430,851,852,20,853,1380,1381,174,172,628,1143,855,969,971,974,438,1167,1179,915,916,1174,1315,902,900,1080,992,1107,1212,1326,23,1431,1099,1154,1474]),
  (scl [24,236,-16],[1290,1563,1135,961,1562,1439,1430,851,852,20,853,1380,1381,172,166,168,171,860,427,1160,1015,248,200,863,865,544,886,901,1353,1357,18,1225,849,850,866,380,1132,1349,1486,1477,1481,1040,375,1088,1131,899,924,694,1265,1097,21,1125,1120,1121,1122,1124,1126,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [236,240,-16],[1563,1290,1562,1136,1050,1439,1430,851,852,20,853,628,1143,1380,1381,174,1570,1572,1574,855,969,974,438,1179,1573,890,915,916,1184,1080,26,992,1212,1327,1233,23,1107,268,1569,22,1454]),
  (scl [-72,-140,-42,-16],[918,1454]),
  (scl [-236,-16],[1563,1290,1562,1439,1430,851,852,20,853,628,1143,178,175,1381,244,1178,266,901,1019,506,507,627,1432,1272,1327,1109,1107,22,1576]),
  (scl [-237,-16],[1290,1562,1563,1430,851,853,852,20,1577,1380,1575,1381,176]),
  (scl [-16],[1562,1439,1578]),
  (scl [226],[1579,847,873,14]),
  (scl [-140,237],[1562,1565,245,1491,24]),
  (scl [-232,-233,236],[1580,1290,1565,1562,88,75,85,86,78,76,1476,851,1581,1067,1489,24,945,837,993,1485]),
  (scl [237,232],[1565,858,1562,1476,1581,851,1007,1067,853,19,1178]),
  (scl [-49,231,236],[1579,1259,1136,1050,1562,1567,1568,1493,853,399,400,407,422,548,1004,489,851,1037,18,984,607,1158,705,1009,1110,23,1203,1202,1055,692,693,28]),
  (scl [60,70,62,63,64,-41,53,-48,235,234],[1562,1005,1010,382,922,1109,490,1178,1067,1257,1040,897,895,1107,22,925,1325,1474]),
  (scl [-233,236],[1493,1568,1567,1562,857,1579,1050,1136,1290,1580,1582,1583,90,91,77,79,1584,1381,859,469,1041,647,650,843,867,1178,23,1129,1067,1203,1177,1167,863,17,425,1057,653,1267,1328,655,1172,1005,1268,1585,896,1061,1062,28]),
  (scl [-53,236],[1564,1050,1563,1136,1562,1567,1568,1493,1586,20,1214,1152,1276,852,1037,1003,1009,1110,23,1203,1199,1201,1200,28]),
  (scl [70,236],[1290,1580,1579,1564,1050,1136,1563,1562,1587,1586,20,852,1037,851,1214,1152,1276,1003,1009,1110,23,1213,1005,1057,694,1106,1020,1147,1107,978,972,1330,1072,1584,81,80,1039,1038,1148,1474,925,976,1012,1013,1431]),
  (scl [236],[1563,1564,1136,1050,1562,1567,1568,1493,1586,20,1214,852,1152,1037,1276,1003,1009,1110,23,1203,1588,1268,1198,1196,1197,28]),
  (scl [-127,44,-70],[1565,1589,1580,1290,1562,1567,1568,1493,1268,384,607,1476,82,1335,705,1162,1164,1163,28]),
  (scl [-37,-70],[1579,1562,1563,1580,1290,859,213,1213,1590,851,853,852,1478,1381,20,75]),
  (scl [-233],[1580,1589,1290,92,87,1583]),
  (scl [237],[1592,1562,1330]),
  (scl [51],[1592,1563,20]),
  (scl [-231],[1593,1290,1580,1589,82]),
  (scl [-235],[1593,1290,1580,1589,97]),
  (scl [-238],[1593,1290,1580,1589,98]),
  (scl [28],[1594,1562,852]),
  (scl [37],[1594,1562,1152]),
  (scl [127],[1598,851]),
  (scl [23],[1598,1037]),
  (scl [-58],[1598,1039])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC27 : List Step := [
  (scl [47],[1598,1599,1562,1564,1003]),
  (scl [-44],[1599,1579,1213]),
  (scl [-70],[1599,1591]),
  (scl [-45],[1600,1023]),
  (scl [49],[1600,1072]),
  (scl [-129],[1603,1599,1601,1562,1009]),
  (scl [-54],[1605,1038]),
  (scl [-85],[1605,1594,1600,990]),
  (scl [40],[1606,1594,1595,1604,1335]),
  (scl [-66],[1609,1600,1601,1562,1148]),
  (scl [-64],[1611,420]),
  (scl [-126],[1611,1594,705]),
  (scl [-92],[1611,1598,413]),
  (scl [-53],[1611,1600,1608,1249]),
  (scl [-91],[1612,1594,1285]),
  (scl [-84],[1616,1562,1184]),
  (scl [-56,68,55],[1600,1603,1562,1605,1613,1612,1596,1106,1107,963,487,1052,22]),
  (scl [-57,67],[1562,1599,1607,1613,1612,1605,1596,925,1012,1013,1431]),
  (scl [63,55,234],[1600,1601,1562,1602,1616,1605,1107,1620,1106,1020,1147,1109,1474,1619]),
  (scl [-121,234],[1562,1611,1600,1599,1045,1615,1618,1610,1566,1597,1617,1073,1210,1105,1621,1204,1205,1207,1185,25]),
  (scl [55,234],[1600,1599,1045,1615,1618,1610,1566,1597,1617,1105,1621,1204,1205,1206,1207,1185,25]),
  (scl [234],[1599,1611,1567,1568,1614,1493,1622,1623,1208,1209,28]),
  ([],[1624,1593,1290,1580,1589,95])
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L0111
namespace FLTrial.K9L0111
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,4,5,6,7,8,9] [⟨127,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨134,-1⟩],
  .ray [0,1,2,4,5,6,7,8,10] [⟨127,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,4,5,6,8,9,10] [⟨127,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,5,6,7,8,9,10] [⟨127,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,3,5,6,7,8,9,10] [⟨140,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,4,5,6,7,8,11] [⟨127,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,4,5,6,8,9,11] [⟨127,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,5,6,7,8,9,11] [⟨127,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,6,7,8,9,10,11] [⟨127,-1⟩,⟨171,-1⟩,⟨172,-1⟩,⟨173,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,5,6,7,8,9,11] [⟨140,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,6,7,8,9,10,11] [⟨140,-1⟩,⟨171,-1⟩,⟨172,-1⟩,⟨173,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,4,6,7,8,9,10,11] [⟨154,-1⟩,⟨171,-1⟩,⟨172,-1⟩,⟨173,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,3,5,6,7],
  .capacity [0,3,5,6,8],
  .capacity [0,3,5,6,9],
  .capacity [0,3,5,6,10]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,3,5,6,11],
  .capacity [0,3,5,6,12],
  .capacity [0,3,5,6,13],
  .capacity [0,3,5,6,14],
  .capacity [0,3,5,6,17],
  .capacity [0,3,5,6,19],
  .capacity [0,3,5,6,20],
  .capacity [0,3,5,7,8],
  .capacity [0,3,5,7,9],
  .capacity [0,3,5,7,10],
  .capacity [0,3,5,7,13],
  .capacity [0,3,5,7,14],
  .capacity [0,3,5,7,17],
  .capacity [0,3,5,8,9],
  .capacity [0,3,5,8,10],
  .capacity [0,3,5,8,11]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,3,5,8,12],
  .capacity [0,3,5,8,13],
  .capacity [0,3,5,8,14],
  .capacity [0,3,5,8,17],
  .capacity [0,3,5,8,19],
  .capacity [0,3,5,9,10],
  .capacity [0,3,5,9,12],
  .capacity [0,3,5,9,13],
  .capacity [0,3,5,9,14],
  .capacity [0,3,5,9,17],
  .capacity [0,3,5,9,19],
  .capacity [0,3,5,9,20],
  .capacity [0,3,5,10,11],
  .capacity [0,3,5,10,12],
  .capacity [0,3,5,10,13],
  .capacity [0,3,5,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,3,5,10,15],
  .capacity [0,3,5,10,17],
  .capacity [0,3,5,10,19],
  .capacity [0,3,5,10,20],
  .capacity [0,3,5,11,14],
  .capacity [0,3,5,11,17],
  .capacity [0,3,5,12,14],
  .capacity [0,3,5,13,14],
  .capacity [0,3,5,13,17],
  .capacity [0,3,5,14,17],
  .capacity [0,3,6,9,10],
  .capacity [0,3,7,9,10],
  .capacity [0,3,7,10,14],
  .capacity [0,3,8,9,10],
  .capacity [0,3,8,10,14],
  .capacity [0,3,8,11,14]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,3,8,12,14],
  .capacity [0,3,8,13,14],
  .capacity [0,3,8,14,20],
  .capacity [0,3,8,19,20],
  .capacity [0,3,9,10,11],
  .capacity [0,3,9,10,12],
  .capacity [0,3,9,10,13],
  .capacity [0,3,9,10,14],
  .capacity [0,3,9,10,19],
  .capacity [0,3,10,11,14],
  .capacity [0,3,10,12,14],
  .capacity [0,3,10,13,14],
  .capacity [0,3,10,13,20],
  .capacity [0,3,10,14,20],
  .capacity [0,3,11,13,14],
  .capacity [0,3,11,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,3,12,13,14],
  .capacity [0,3,13,14,15],
  .capacity [0,3,13,14,20],
  .capacity [0,3,14,17,20],
  .capacity [0,3,14,19,20],
  .capacity [0,5,6,7,8],
  .capacity [0,5,6,8,13],
  .capacity [0,5,6,9,10],
  .capacity [0,5,6,10,13],
  .capacity [0,5,6,10,14],
  .capacity [0,5,6,10,17],
  .capacity [0,5,6,17,19],
  .capacity [0,5,7,8,9],
  .capacity [0,5,7,8,10],
  .capacity [0,5,7,8,11],
  .capacity [0,5,7,8,12]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [0,5,7,8,13],
  .capacity [0,5,7,8,14],
  .capacity [0,5,7,8,17],
  .capacity [0,5,7,8,19],
  .capacity [0,5,7,9,10],
  .capacity [0,5,7,9,19],
  .capacity [0,5,7,10,13],
  .capacity [0,5,7,10,14],
  .capacity [0,5,8,9,10],
  .capacity [0,5,8,9,12],
  .capacity [0,5,8,9,14],
  .capacity [0,5,8,9,17],
  .capacity [0,5,8,10,11],
  .capacity [0,5,8,10,12],
  .capacity [0,5,8,10,13],
  .capacity [0,5,8,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [0,5,8,11,13],
  .capacity [0,5,8,11,14],
  .capacity [0,5,8,11,17],
  .capacity [0,5,8,12,13],
  .capacity [0,5,8,12,14],
  .capacity [0,5,8,13,14],
  .capacity [0,5,8,13,17],
  .capacity [0,5,9,10,11],
  .capacity [0,5,9,10,12],
  .capacity [0,5,9,10,13],
  .capacity [0,5,9,10,14],
  .capacity [0,5,9,10,17],
  .capacity [0,5,9,11,14],
  .capacity [0,5,9,12,14],
  .capacity [0,5,9,13,14],
  .capacity [0,5,9,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [0,5,9,14,17],
  .capacity [0,5,9,14,19],
  .capacity [0,5,10,11,12],
  .capacity [0,5,10,11,14],
  .capacity [0,5,10,11,17],
  .capacity [0,5,10,12,13],
  .capacity [0,5,10,12,14],
  .capacity [0,5,10,12,19],
  .capacity [0,5,10,13,14],
  .capacity [0,5,10,13,17],
  .capacity [0,5,10,13,20],
  .capacity [0,5,10,14,17],
  .capacity [0,5,10,17,19],
  .capacity [0,5,11,14,17],
  .capacity [0,5,12,13,14],
  .capacity [0,5,12,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [0,5,12,14,17],
  .capacity [0,5,13,14,17],
  .capacity [0,5,13,17,19],
  .capacity [0,5,17,19,20],
  .capacity [0,6,7,9,10],
  .capacity [0,6,9,10,14],
  .capacity [0,7,8,9,10],
  .capacity [0,7,9,10,14],
  .capacity [0,8,9,10,11],
  .capacity [0,8,9,10,12],
  .capacity [0,8,9,10,14],
  .capacity [0,9,10,11,14],
  .capacity [0,9,10,12,13],
  .capacity [0,9,10,12,14],
  .capacity [0,9,10,13,14],
  .capacity [0,9,10,14,17]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [0,9,10,14,20],
  .capacity [0,10,12,13,14],
  .capacity [0,11,12,13,14],
  .capacity [0,13,14,19,20],
  .capacity [3,5,7,14,20],
  .capacity [3,7,9,10,20],
  .capacity [5,8,9,10,19],
  .capacity [5,10,13,14,20],
  .capacity [5,10,14,19,20]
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
noncomputable def units : List Lit := scl [-1,7,12,19]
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

end FLTrial.K9L0111

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L0111_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0111_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0111_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0111_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0111.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0111.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L0111 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3⟩ := hb
  apply FLTrial.K9L0111.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,true), (12,true), (19,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9L0111_1 a h0).1 h))
  · exact (br_K9L0111_7 a h0).2 c1
  · exact (br_K9L0111_12 a h0).2 c2
  · exact (br_K9L0111_19 a h0).2 c3

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H3_R1.H3 := FLTrial.Step.S9_K9L0111
