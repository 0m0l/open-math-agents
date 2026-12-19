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
namespace FLTrial.K9L1011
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
  scl [-127,-128,-138,-137,-136,-135,-134],
  scl [-127,-128,-138,-137,-136,-135,-148],
  scl [-127,-128,-138,-137,-150,-149,-148],
  scl [-127,-128,-152,-151,-150,-149,-148],
  scl [-140,-139,-152,-151,-150,-149,-148],
  scl [-127,-128,-138,-137,-136,-135,-168],
  scl [-127,-128,-138,-137,-150,-149,-168],
  scl [-140,-139,-152,-151,-150,-149,-168],
  scl [-140,-139,-172,-173,-170,-169,-168],
  scl [-154,-153,-172,-173,-170,-169,-168],
  scl [-174,-171,-172,-173,-170,-169,-168],
  scl [-127,-128,-138,-137,-136,-135,-194],
  scl [-127,-128,-138,-137,-150,-149,-194],
  scl [224,7,8,9,10,11],
  scl [226,16,17,18],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49]
]
noncomputable def baseTableC1 : List Clause := [
  scl [233,50,51],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-224,-226,-228,-229,-231],
  scl [-224,-226,-228,-229,-232],
  scl [-224,-226,-228,-229,-233],
  scl [-224,-226,-228,-229,-237],
  scl [-224,-226,-228,-229,-240],
  scl [-224,-226,-228,-229,-242],
  scl [-224,-226,-228,-230,-232],
  scl [-224,-226,-228,-230,-237],
  scl [-224,-226,-228,-231,-232],
  scl [-224,-226,-228,-231,-233],
  scl [-224,-226,-228,-231,-235],
  scl [-224,-226,-228,-231,-237]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-224,-226,-228,-231,-240],
  scl [-224,-226,-228,-231,-242],
  scl [-224,-226,-228,-231,-243],
  scl [-224,-226,-228,-232,-233],
  scl [-224,-226,-228,-232,-235],
  scl [-224,-226,-228,-232,-237],
  scl [-224,-226,-228,-232,-239],
  scl [-224,-226,-228,-232,-240],
  scl [-224,-226,-228,-232,-242],
  scl [-224,-226,-228,-232,-243],
  scl [-224,-226,-228,-233,-237],
  scl [-224,-226,-228,-233,-240],
  scl [-224,-226,-228,-235,-237],
  scl [-224,-226,-228,-237,-239],
  scl [-224,-226,-228,-237,-240],
  scl [-224,-226,-228,-237,-242],
  scl [-224,-226,-228,-237,-243],
  scl [-224,-226,-228,-242,-243],
  scl [-224,-226,-229,-231,-240],
  scl [-224,-226,-229,-232,-233]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-224,-226,-229,-233,-237],
  scl [-224,-226,-229,-233,-239],
  scl [-224,-226,-229,-233,-240],
  scl [-224,-226,-229,-233,-243],
  scl [-224,-226,-229,-240,-243],
  scl [-224,-226,-229,-242,-243],
  scl [-224,-226,-230,-231,-233],
  scl [-224,-226,-230,-232,-233],
  scl [-224,-226,-230,-233,-237],
  scl [-224,-226,-230,-233,-239],
  scl [-224,-226,-230,-233,-240],
  scl [-224,-226,-230,-233,-243],
  scl [-224,-226,-231,-232,-233],
  scl [-224,-226,-231,-233,-235],
  scl [-224,-226,-231,-233,-240],
  scl [-224,-226,-231,-233,-243],
  scl [-224,-226,-231,-235,-240],
  scl [-224,-226,-231,-240,-243],
  scl [-224,-226,-232,-233,-235],
  scl [-224,-226,-232,-233,-237]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-224,-226,-232,-233,-238],
  scl [-224,-226,-232,-233,-239],
  scl [-224,-226,-232,-233,-240],
  scl [-224,-226,-232,-233,-242],
  scl [-224,-226,-232,-233,-243],
  scl [-224,-226,-233,-239,-240],
  scl [-224,-226,-233,-240,-243],
  scl [-224,-226,-240,-242,-243],
  scl [-224,-228,-229,-231,-232],
  scl [-224,-228,-229,-231,-237],
  scl [-224,-228,-229,-232,-233],
  scl [-224,-228,-229,-232,-237],
  scl [-224,-228,-229,-232,-238],
  scl [-224,-228,-229,-232,-239],
  scl [-224,-228,-229,-232,-240],
  scl [-224,-228,-229,-233,-237],
  scl [-224,-228,-229,-233,-238],
  scl [-224,-228,-229,-233,-239],
  scl [-224,-228,-229,-233,-240],
  scl [-224,-228,-229,-233,-242]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-224,-228,-229,-233,-243],
  scl [-224,-228,-229,-237,-238],
  scl [-224,-228,-229,-237,-239],
  scl [-224,-228,-229,-237,-240],
  scl [-224,-228,-229,-237,-242],
  scl [-224,-228,-229,-238,-240],
  scl [-224,-228,-229,-238,-242],
  scl [-224,-228,-229,-239,-240],
  scl [-224,-228,-229,-240,-242],
  scl [-224,-228,-230,-231,-232],
  scl [-224,-228,-230,-231,-237],
  scl [-224,-228,-230,-232,-237],
  scl [-224,-228,-230,-232,-238],
  scl [-224,-228,-230,-233,-237],
  scl [-224,-228,-231,-232,-233],
  scl [-224,-228,-231,-232,-237],
  scl [-224,-228,-231,-232,-238],
  scl [-224,-228,-231,-232,-239],
  scl [-224,-228,-231,-232,-240],
  scl [-224,-228,-231,-232,-242]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-228,-231,-233,-237],
  scl [-224,-228,-231,-237,-239],
  scl [-224,-228,-231,-237,-240],
  scl [-224,-228,-231,-237,-242],
  scl [-224,-228,-231,-242,-243],
  scl [-224,-228,-232,-233,-237],
  scl [-224,-228,-232,-233,-238],
  scl [-224,-228,-232,-233,-239],
  scl [-224,-228,-232,-233,-240],
  scl [-224,-228,-232,-233,-242],
  scl [-224,-228,-232,-237,-238],
  scl [-224,-228,-232,-237,-239],
  scl [-224,-228,-232,-237,-240],
  scl [-224,-228,-232,-237,-242],
  scl [-224,-228,-232,-238,-240],
  scl [-224,-228,-232,-238,-242],
  scl [-224,-228,-232,-239,-243],
  scl [-224,-228,-233,-237,-239],
  scl [-224,-228,-233,-237,-240],
  scl [-224,-228,-233,-237,-242]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-224,-228,-233,-237,-243],
  scl [-224,-228,-237,-239,-240],
  scl [-224,-228,-237,-240,-242],
  scl [-224,-229,-231,-232,-233],
  scl [-224,-229,-232,-233,-238],
  scl [-224,-229,-232,-233,-239],
  scl [-224,-229,-232,-233,-240],
  scl [-224,-229,-233,-238,-240],
  scl [-224,-229,-238,-239,-240],
  scl [-224,-229,-240,-242,-243],
  scl [-224,-230,-231,-232,-233],
  scl [-224,-231,-232,-233,-240],
  scl [-224,-232,-233,-238,-240],
  scl [-224,-232,-233,-239,-240],
  scl [-224,-233,-238,-239,-240],
  scl [-228,-233,-237,-242,-243],
  scl [1],
  scl [-7],
  scl [12],
  scl [19]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [19,17], ⟨0, 0, [(17,-1),(19,1)]⟩),
  (scl [12,8], ⟨0, 0, [(8,-1),(12,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [32,12], ⟨0, 0, [(12,-1),(32,1)]⟩),
  (scl [46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [-54,1,33,19], ⟨54, 1, [(1,-1),(19,1),(33,1)]⟩),
  (scl [1,33,16,12,-128], ⟨128, 1, [(1,1),(12,1),(16,1),(33,-1)]⟩),
  (scl [33,16,12,-127], ⟨127, 1, [(12,1),(16,1),(33,-1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [-60,1,34], ⟨60, 1, [(1,1),(34,-1)]⟩),
  (scl [-67,1,34,21,12], ⟨67, 1, [(1,1),(12,1),(21,-1),(34,-1)]⟩),
  (scl [-55,1,34,21], ⟨55, 1, [(1,-1),(21,1),(34,1)]⟩),
  (scl [1,34,19,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(19,1),(34,-1)]⟩),
  (scl [105,37,22,21,12], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (scl [-75,1,37,21,19,12], ⟨75, 1, [(1,1),(12,1),(19,-1),(21,-1),(37,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [-91,1,37,23,19,16], ⟨91, 1, [(1,1),(16,-1),(19,-1),(23,1),(37,1)]⟩),
  (scl [-54,1,37,19,16], ⟨54, 1, [(1,-1),(16,1),(19,1),(37,-1)]⟩),
  (scl [1,37,12,-128], ⟨128, 1, [(1,1),(12,1),(37,1)]⟩),
  (scl [23,12,-28], ⟨28, 1, [(12,1),(23,-1)]⟩),
  (scl [37,25,19,16], ⟨0, 0, [(19,1),(25,-1),(37,-1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [-7,37,28,12], ⟨7, 1, [(12,1),(28,-1),(37,1)]⟩),
  (scl [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩),
  (scl [-67,1,38,21,19,12], ⟨67, 1, [(1,1),(12,1),(19,-1),(21,-1),(38,1)]⟩),
  (scl [-60,1,38,19], ⟨60, 1, [(1,1),(19,-1),(38,1)]⟩),
  (scl [1,38,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(38,1)]⟩),
  (scl [64,43,1,21,19], ⟨0, 0, [(43,1),(64,1)]⟩),
  (scl [127,42,21,19], ⟨0, 0, [(19,1),(21,1),(42,-1),(127,-1)]⟩),
  (scl [12,9], ⟨0, 0, [(9,-1),(12,1)]⟩),
  (scl [128,45,1,19], ⟨0, 0, [(1,1),(19,1),(45,1),(128,-1)]⟩),
  (scl [128,-47,1,21,19], ⟨47, 1, [(1,1),(19,1),(21,1),(128,-1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [128,130,1,-23], ⟨23, 1, [(1,1),(128,-2),(130,1)]⟩),
  (scl [-69,40,1], ⟨69, 1, [(1,1),(40,-1)]⟩),
  (scl [128,43,1,21,19], ⟨0, 0, [(1,1),(21,1),(43,1),(128,-1)]⟩),
  (scl [-71,1,16], ⟨71, 1, [(1,1),(16,-1)]⟩),
  (scl [-44,128,1,16], ⟨44, 1, [(1,-1),(16,-1),(128,1)]⟩),
  (scl [50,48,19], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [36,27], ⟨0, 0, [(27,1),(36,-1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [38,25,19], ⟨0, 0, [(19,1),(25,-1),(38,-1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [39,26,21], ⟨0, 0, [(21,1),(26,-1),(39,-1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [34,30,19], ⟨0, 0, [(19,-1),(30,1),(34,1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [35,31,21], ⟨0, 0, [(21,-1),(31,1),(35,1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [72,1,19], ⟨0, 0, [(1,-1),(19,1),(72,1)]⟩),
  (scl [127,67,1,21,19], ⟨0, 0, [(1,-1),(19,1),(21,1),(67,1),(127,-1)]⟩),
  (scl [-65,40,1,19], ⟨65, 1, [(1,-1),(19,1),(40,1)]⟩),
  (scl [-61,1,12], ⟨61, 1, [(1,1),(12,-1)]⟩),
  (scl [75,-47,1], ⟨47, 1, [(1,1),(75,-1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [19,18], ⟨0, 0, [(18,-1),(19,1)]⟩),
  (scl [80,47,1,19], ⟨0, 0, [(1,1),(47,-1),(80,-1)]⟩),
  (scl [-67,48,1,16], ⟨67, 1, [(1,1),(16,-1),(48,1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [-70,41,1], ⟨70, 1, [(1,1),(41,-1)]⟩),
  (scl [-66,47,1,16], ⟨66, 1, [(1,-1),(16,1),(47,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [45,12,-34], ⟨34, 1, [(12,1),(45,-1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [42,21,12,-34], ⟨34, 1, [(12,1),(21,-1),(42,1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [80,42,19,16], ⟨0, 0, [(16,1),(42,-1),(80,-1)]⟩),
  (scl [102,152,21], ⟨0, 0, [(21,-1),(102,1),(152,1)]⟩),
  (scl [152,21,19,16,12,-148], ⟨148, 1, [(12,1),(16,1),(19,1),(21,1),(152,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [125,140,50,16,12], ⟨0, 0, [(12,-1),(16,-1),(50,1),(125,1),(140,1)]⟩),
  (scl [51,149,140,-168], ⟨168, 1, [(51,-1),(140,1),(149,1)]⟩),
  (scl [103,117,12], ⟨0, 0, [(103,1),(117,-1)]⟩),
  (scl [103,118,140,12], ⟨0, 0, [(12,-1),(103,-1),(118,1),(140,1)]⟩),
  (scl [103,119,139,12], ⟨0, 0, [(12,-1),(103,-1),(119,1),(139,1)]⟩),
  (scl [116,103,12], ⟨0, 0, [(103,1),(116,1)]⟩),
  (scl [104,118,12], ⟨0, 0, [(104,1),(118,-1)]⟩),
  (scl [105,50,29,12], ⟨0, 0, [(29,1),(50,1),(105,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [61,104,50,29], ⟨0, 0, [(29,1),(50,1),(61,-1),(104,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [127,12,-37], ⟨37, 1, [(12,-1),(127,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [12,11], ⟨0, 0, [(11,-1),(12,1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [60,1,25], ⟨0, 0, [(1,1),(25,-1),(60,-1)]⟩),
  (scl [12,10], ⟨0, 0, [(10,-1),(12,1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [51,98,28], ⟨0, 0, [(28,1),(51,-1),(98,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [44,24,12], ⟨0, 0, [(12,1),(24,-1),(44,-1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [41,30,19], ⟨0, 0, [(19,-1),(30,1),(41,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [40,34,19], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [40,35,21,19], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [44,19,-41], ⟨41, 1, [(19,1),(44,-1)]⟩),
  (scl [-7,47,28,21,19], ⟨7, 1, [(19,1),(21,1),(28,-1),(47,-1)]⟩),
  (scl [49,44,19,-16], ⟨16, 1, [(19,1),(44,-1),(49,1)]⟩),
  (scl [-44,41,19], ⟨44, 1, [(19,1),(41,-1)]⟩),
  (scl [40,27,21,19], ⟨0, 0, [(27,1),(40,1)]⟩),
  (scl [44,25,19], ⟨0, 0, [(19,1),(25,-1),(44,-1)]⟩),
  (scl [40,25,19], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [119,47,23,19], ⟨0, 0, [(23,1),(47,-1),(119,-1)]⟩),
  (scl [47,21,19,-127], ⟨127, 1, [(19,1),(21,1),(47,-1)]⟩),
  (scl [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [41,19,16,-127], ⟨127, 1, [(16,1),(19,1),(41,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [105,50,28], ⟨0, 0, [(28,1),(50,1),(105,1)]⟩),
  (scl [98,50,22,19], ⟨0, 0, [(22,-1),(50,1),(98,1)]⟩),
  (scl [-7,41,28,19,16], ⟨7, 1, [(16,1),(19,1),(28,-1),(41,-1)]⟩),
  (scl [81,90,21,16], ⟨0, 0, [(16,-1),(21,1),(81,1),(90,-1)]⟩),
  (scl [81,41,21,19,16,-128], ⟨128, 1, [(16,1),(19,1),(21,1),(41,-1),(81,1)]⟩),
  (scl [81,82,42,38,24,21,19], ⟨0, 0, [(38,1),(82,1)]⟩),
  (scl [81,42,21,19,16,-139], ⟨139, 1, [(16,1),(19,1),(21,2),(42,-1),(81,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,21,19,16,-140], ⟨140, 1, [(16,1),(19,1),(21,1),(42,-1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [94,49,1], ⟨0, 0, [(49,1),(94,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (scl [127,-8,29], ⟨8, 1, [(29,-1),(127,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [51,103,1], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [127,1,-128], ⟨128, 1, [(1,1),(127,1)]⟩),
  (scl [51,127,101,1,-97], ⟨97, 1, [(1,1),(51,1),(101,1),(127,-1)]⟩),
  (scl [51,42,19], ⟨0, 0, [(19,1),(42,-1),(51,-1)]⟩),
  (scl [37,25,19], ⟨0, 0, [(19,1),(25,-1),(37,-1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [93,34,29], ⟨0, 0, [(29,1),(34,1),(93,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [80,48,1], ⟨0, 0, [(48,1),(80,-1)]⟩),
  (scl [79,48,1], ⟨0, 0, [(48,1),(79,1)]⟩),
  (scl [88,44,1], ⟨0, 0, [(44,1),(88,-1)]⟩),
  (scl [82,44,1], ⟨0, 0, [(44,1),(82,1)]⟩),
  (scl [96,47,1], ⟨0, 0, [(1,1),(47,-1),(96,-1)]⟩),
  (scl [95,47,1], ⟨0, 0, [(47,-1),(95,1)]⟩),
  (scl [103,1,21], ⟨0, 0, [(1,1),(21,-1),(103,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [96,48,1], ⟨0, 0, [(48,1),(96,-1)]⟩),
  (scl [95,48,1], ⟨0, 0, [(48,1),(95,1)]⟩),
  (scl [-86,42,1,28], ⟨86, 1, [(1,1),(28,-1),(42,-1)]⟩),
  (scl [80,105,1,28], ⟨0, 0, [(28,1),(80,-1),(105,1)]⟩),
  (scl [79,104,28], ⟨0, 0, [(28,1),(79,1),(104,1)]⟩),
  (scl [79,105,1,28], ⟨0, 0, [(28,1),(79,1),(105,1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [28,12,-23], ⟨23, 1, [(12,1),(28,-1)]⟩),
  (scl [116,61,51,12], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [60,71,49,12], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [48,35,12], ⟨0, 0, [(12,1),(35,-1),(48,-1)]⟩),
  (scl [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [71,90], ⟨0, 0, [(71,1),(90,-1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [64,1,39], ⟨0, 0, [(39,1),(64,1)]⟩),
  (scl [69,1,39], ⟨0, 0, [(39,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [67,118,25], ⟨0, 0, [(25,1),(67,1),(118,-1)]⟩),
  (scl [69,45,1], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [49,27,16,12], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,16,12], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [81,50,1], ⟨0, 0, [(1,-1),(50,1),(81,1)]⟩),
  (scl [-67,42,1], ⟨67, 1, [(1,1),(42,-1)]⟩),
  (scl [67,1,-42], ⟨42, 1, [(1,1),(67,-1)]⟩),
  (scl [1,34,24,21,-97], ⟨97, 1, [(1,1),(21,-1),(24,1),(34,-1)]⟩),
  (scl [104,1,21], ⟨0, 0, [(1,1),(21,-1),(104,-1)]⟩),
  (scl [128,99,19], ⟨0, 0, [(19,-2),(99,-2),(128,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [100,1,19], ⟨0, 0, [(1,1),(19,-1),(100,-1)]⟩),
  (scl [51,95,1,19], ⟨0, 0, [(19,-1),(51,1),(95,1)]⟩),
  (scl [51,96,1,19], ⟨0, 0, [(1,1),(19,-1),(51,1),(96,-1)]⟩),
  (scl [80,66,19], ⟨0, 0, [(19,1),(66,-1),(80,-1)]⟩),
  (scl [96,42,1], ⟨0, 0, [(1,1),(42,-1),(96,-1)]⟩),
  (scl [102,118,37], ⟨0, 0, [(37,1),(102,1),(118,1)]⟩),
  (scl [118,47,1,28,19], ⟨0, 0, [(19,1),(28,-1),(47,-1),(118,-1)]⟩),
  (scl [98,50,28,19], ⟨0, 0, [(28,1),(50,1),(98,1)]⟩),
  (scl [97,50,1,28,19], ⟨0, 0, [(1,-1),(28,1),(50,1),(97,1)]⟩),
  (scl [99,1,28,19], ⟨0, 0, [(1,1),(19,-1),(99,-1)]⟩),
  (scl [94,1,28,19], ⟨0, 0, [(19,-1),(94,1)]⟩),
  (scl [95,50,1,28,19], ⟨0, 0, [(1,1),(19,-1),(50,-1),(95,1)]⟩),
  (scl [68,1,19], ⟨0, 0, [(1,-1),(19,1),(68,1)]⟩),
  (scl [66,43,1], ⟨0, 0, [(43,1),(66,1)]⟩),
  (scl [79,42,1,19], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [71,105,48,1,30,19], ⟨0, 0, [(1,1),(19,-1),(30,1),(48,-1),(71,-1),(105,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [105,48,31,16,12], ⟨0, 0, [(31,1),(48,-1),(105,1)]⟩),
  (scl [81,48,1,19,-140], ⟨140, 1, [(1,1),(19,1),(48,1),(81,-1)]⟩),
  (scl [81,149,1,-148], ⟨148, 1, [(1,1),(81,-1),(149,1)]⟩),
  (scl [149,19,-150], ⟨150, 1, [(19,-1),(149,1)]⟩),
  (scl [33,19,12,-41], ⟨41, 1, [(12,-1),(19,1),(33,1)]⟩),
  (scl [-81,1,21], ⟨81, 1, [(1,1),(21,-1)]⟩),
  (scl [48,1,29,12,-97], ⟨97, 1, [(1,1),(12,-1),(29,-1),(48,1)]⟩),
  (scl [119,48,23,19], ⟨0, 0, [(23,1),(48,1),(119,-1)]⟩),
  (scl [105,48,25,16], ⟨0, 0, [(16,1),(25,-1),(48,-1),(105,1)]⟩),
  (scl [150,19,-149], ⟨149, 1, [(19,1),(150,1)]⟩),
  (scl [140,1,23,16,-150], ⟨150, 1, [(1,1),(16,1),(23,1),(140,2)]⟩),
  (scl [153,1,-154], ⟨154, 1, [(1,-1),(153,1)]⟩),
  (scl [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (scl [1,39,19,16,12,-153], ⟨153, 1, [(1,1),(12,1),(16,1),(19,1),(39,1)]⟩),
  (scl [71,1,-16], ⟨16, 1, [(1,1),(71,-1)]⟩),
  (scl [105,118,1,12], ⟨0, 0, [(105,1),(118,-1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [127,105,117,1,12], ⟨0, 0, [(105,1),(117,-1)]⟩),
  (scl [116,127,105,1,12], ⟨0, 0, [(105,1),(116,1)]⟩),
  (scl [79,124,127,136,1], ⟨0, 0, [(1,-2),(79,-1),(124,-1),(127,-2),(136,1)]⟩),
  (scl [79,127,136,1,123], ⟨0, 0, [(1,-1),(79,-1),(123,-1),(127,-2),(136,1)]⟩),
  (scl [79,121,127,136,1], ⟨0, 0, [(1,-1),(79,-1),(121,1),(127,-1),(136,1)]⟩),
  (scl [79,127,136,1,19,-168], ⟨168, 1, [(1,1),(19,1),(79,1),(127,1),(136,1)]⟩),
  (scl [40,36,19,12], ⟨0, 0, [(36,1),(40,1)]⟩),
  (scl [40,35,19,12], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [51,117,101,1,19,12], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [51,66,1,19,-16], ⟨16, 1, [(1,1),(19,-1),(51,1),(66,1)]⟩),
  (scl [83,1,33,19,12], ⟨0, 0, [(1,1),(19,-1),(33,-1),(83,1)]⟩),
  (scl [70,1,19,12,-33], ⟨33, 1, [(1,1),(12,1),(19,-1),(70,-1)]⟩),
  (scl [105,98,19], ⟨0, 0, [(98,1),(105,-1)]⟩),
  (scl [51,127,105,1,12,-130], ⟨130, 1, [(1,1),(12,1),(51,-1),(105,1),(127,2)]⟩),
  (scl [97,1,19,-105], ⟨105, 1, [(1,-1),(19,1),(97,1)]⟩),
  (scl [127,93,1,19,16,-138], ⟨138, 1, [(1,1),(16,1),(19,1),(93,1),(127,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [127,93,1,19,16,12,-136], ⟨136, 1, [(1,1),(12,1),(16,2),(19,1),(93,1),(127,1)]⟩),
  (scl [51,127,93,1,19,16,12,-134], ⟨134, 1, [(1,1),(12,1),(16,2),(19,2),(51,-1),(93,1),(127,2)]⟩),
  (scl [127,93,1,19,16,12,-135], ⟨135, 1, [(1,1),(12,1),(16,2),(19,2),(93,1),(127,1)]⟩),
  (scl [127,93,1,19,16,12,-137], ⟨137, 1, [(1,1),(12,1),(16,1),(19,1),(93,1),(127,1)]⟩),
  (scl [127,138,1,19,16,-93], ⟨93, 1, [(1,-1),(16,-1),(19,-1),(127,-1),(138,1)]⟩),
  (scl [127,137,1,19,16,12,-93], ⟨93, 1, [(1,-1),(12,-1),(16,-1),(19,-1),(127,-1),(137,1)]⟩),
  (scl [127,128,22,-138], ⟨138, 1, [(22,1),(127,1),(128,1)]⟩),
  (scl [87,98,16], ⟨0, 0, [(87,1),(98,-1)]⟩),
  (scl [51,98,29,19,12], ⟨0, 0, [(29,1),(51,-1),(98,1)]⟩),
  (scl [99,1,29,19,12], ⟨0, 0, [(1,1),(19,-1),(29,1),(99,-1)]⟩),
  (scl [94,1,29,19,12], ⟨0, 0, [(19,-1),(29,1),(94,1)]⟩),
  (scl [101,1,29,19,12,-138], ⟨138, 1, [(1,1),(12,1),(19,2),(29,1),(101,2)]⟩),
  (scl [101,1,29,19,12,-139], ⟨139, 1, [(1,1),(12,1),(19,1),(29,1),(101,1)]⟩),
  (scl [101,29,19,12,-140], ⟨140, 1, [(12,1),(19,1),(29,1),(101,1)]⟩),
  (scl [51,29,21,12], ⟨0, 0, [(12,1),(21,-1),(29,1),(51,-1)]⟩),
  (scl [138,140,-7,1], ⟨7, 1, [(1,-1),(138,1),(140,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [51,84,1,19,16], ⟨0, 0, [(1,1),(16,-1),(19,-1),(51,1),(84,1)]⟩),
  (scl [140,16,12,-38], ⟨38, 1, [(12,-1),(16,-1),(140,1)]⟩),
  (scl [51,104,140,12,-137], ⟨137, 1, [(12,1),(51,-1),(104,1),(140,2)]⟩),
  (scl [51,102,139,140], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [117,47,1,19,12], ⟨0, 0, [(19,1),(47,-1),(117,-1)]⟩),
  (scl [120,-81,1,12], ⟨81, 1, [(1,1),(12,-1),(120,1)]⟩),
  (scl [118,47,1,22,19,12], ⟨0, 0, [(22,1),(47,-1),(118,-1)]⟩),
  (scl [65,1,19,-40], ⟨40, 1, [(1,1),(19,-1),(65,1)]⟩),
  (scl [97,48,1,22], ⟨0, 0, [(22,1),(48,1),(97,-1)]⟩),
  (scl [98,48,22], ⟨0, 0, [(22,1),(48,1),(98,-1)]⟩),
  (scl [140,1,-139], ⟨139, 1, [(1,1),(140,1)]⟩),
  (scl [-71,140,1,34,19,12], ⟨71, 1, [(1,1),(12,1),(19,1),(34,-1),(140,-1)]⟩),
  (scl [105,140,28,21], ⟨0, 0, [(21,-1),(28,-1),(105,-1),(140,1)]⟩),
  (scl [140,1,28,-152], ⟨152, 1, [(1,1),(28,-1),(140,2)]⟩),
  (scl [102,139,21], ⟨0, 0, [(21,-1),(102,1),(139,1)]⟩),
  (scl [101,139,1,28,19], ⟨0, 0, [(1,-1),(19,-1),(28,-1),(101,-1),(139,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [102,1,28,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [101,34,28,12], ⟨0, 0, [(12,1),(28,-1),(34,-1),(101,-1)]⟩),
  (scl [93,34,22,12], ⟨0, 0, [(22,1),(34,-1),(93,-1)]⟩),
  (scl [98,34,22,21,12], ⟨0, 0, [(12,1),(21,-1),(22,1),(34,-1),(98,-1)]⟩),
  (scl [85,1,34,21,12], ⟨0, 0, [(1,1),(12,1),(21,-1),(34,-1),(85,-1)]⟩),
  (scl [83,139,140,34,12], ⟨0, 0, [(34,-1),(83,1)]⟩),
  (scl [82,139,140,34,19,12], ⟨0, 0, [(34,-1),(82,1)]⟩),
  (scl [140,39,19,12], ⟨0, 0, [(12,1),(19,1),(39,1),(140,-1)]⟩),
  (scl [139,1,31,19,12], ⟨0, 0, [(1,1),(12,1),(19,1),(31,1),(139,-1)]⟩),
  (scl [127,-71,1,33,12], ⟨71, 1, [(1,1),(12,1),(33,-1),(127,-1)]⟩),
  (scl [127,-49,19], ⟨49, 1, [(19,-1),(127,1)]⟩),
  (scl [127,138,33,21,19,-134], ⟨134, 1, [(19,1),(21,1),(33,1),(127,1),(138,1)]⟩),
  (scl [128,40,21,12,123], ⟨0, 0, [(21,-1),(40,1),(123,-1)]⟩),
  (scl [121,127,128,40,21,12], ⟨0, 0, [(21,-1),(40,1),(121,1)]⟩),
  (scl [127,122,128,40,21,12], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (scl [49,29,19,12], ⟨0, 0, [(12,1),(19,-1),(29,1),(49,-1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [105,140,22,21], ⟨0, 0, [(21,-1),(22,1),(105,-1),(140,1)]⟩),
  (scl [94,140,1,19], ⟨0, 0, [(19,-1),(94,1),(140,1)]⟩),
  (scl [121,140,44,1,21,12], ⟨0, 0, [(21,-1),(44,-1),(121,1),(140,2)]⟩),
  (scl [122,140,44,1,21,12], ⟨0, 0, [(21,-1),(44,-1),(122,-1),(140,2)]⟩),
  (scl [124,140,44,21,12], ⟨0, 0, [(21,-1),(44,-1),(124,-1),(140,1)]⟩),
  (scl [92,1,21,19,16,-97], ⟨97, 1, [(1,1),(16,1),(19,-1),(21,-1),(92,1)]⟩),
  (scl [140,137,1,16,12,-92], ⟨92, 1, [(1,-1),(12,-1),(16,-1),(137,1),(140,-1)]⟩),
  (scl [91,1,19,-92], ⟨92, 1, [(1,-1),(19,1),(91,1)]⟩),
  (scl [92,140,1,16,-138], ⟨138, 1, [(1,1),(16,1),(92,1),(140,1)]⟩),
  (scl [87,97,1,16], ⟨0, 0, [(87,1),(97,-1)]⟩),
  (scl [86,97,16], ⟨0, 0, [(86,1),(97,-1)]⟩),
  (scl [105,87,19,16], ⟨0, 0, [(87,1),(105,-1)]⟩),
  (scl [87,140,1,21,19,16,12,-173], ⟨173, 1, [(1,1),(12,1),(16,1),(19,1),(21,1),(87,1),(140,1)]⟩),
  (scl [87,140,1,21,19,16,12,-170], ⟨170, 1, [(1,1),(12,1),(16,2),(19,1),(21,1),(87,1),(140,1)]⟩),
  (scl [87,140,1,21,19,16,12,-168], ⟨168, 1, [(1,1),(12,1),(16,2),(19,2),(21,2),(87,1),(140,1)]⟩),
  (scl [87,140,1,21,19,16,12,-169], ⟨169, 1, [(1,1),(12,1),(16,2),(19,2),(21,1),(87,1),(140,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [87,140,1,21,19,16,-172], ⟨172, 1, [(1,1),(16,1),(19,1),(21,1),(87,1),(140,1)]⟩),
  (scl [105,86,1,19,16], ⟨0, 0, [(1,-1),(16,1),(86,1),(105,-1)]⟩),
  (scl [86,1,21,-93], ⟨93, 1, [(1,-1),(21,1),(86,1)]⟩),
  (scl [86,140,1,21,19,16,-28], ⟨28, 1, [(1,1),(16,-1),(19,-1),(21,-1),(86,-1),(140,1)]⟩),
  (scl [-86,93,1,21], ⟨86, 1, [(1,1),(21,-1),(93,1)]⟩),
  (scl [152,33,21,123], ⟨0, 0, [(21,-1),(33,1),(123,-1),(152,1)]⟩),
  (scl [99,140,1,19], ⟨0, 0, [(19,-1),(99,-1),(140,1)]⟩),
  (scl [101,140,19,12,-29], ⟨29, 1, [(12,-1),(19,-1),(101,-1),(140,1)]⟩),
  (scl [97,1,21,-101], ⟨101, 1, [(1,-1),(21,1),(97,1)]⟩),
  (scl [121,101,42,1,21], ⟨0, 0, [(42,-1),(121,1)]⟩),
  (scl [1,24,21,123], ⟨0, 0, [(1,1),(21,-1),(123,-1)]⟩),
  (scl [124,42,24,19], ⟨0, 0, [(24,1),(42,-1),(124,-1)]⟩),
  (scl [-91,92,1,19], ⟨91, 1, [(1,1),(19,-1),(92,1)]⟩),
  (scl [69,43,1,21,19], ⟨0, 0, [(43,1),(69,-1)]⟩),
  (scl [43,1,30,21,19,16,-148], ⟨148, 1, [(1,1),(16,2),(19,3),(21,3),(30,-1),(43,2)]⟩),
  (scl [43,1,25,21,19,16,-150], ⟨150, 1, [(1,1),(16,2),(19,1),(21,2),(25,1),(43,2)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [-67,45,1,21], ⟨67, 1, [(1,1),(21,-1),(45,1)]⟩),
  (scl [59,1,-33], ⟨33, 1, [(1,1),(59,-1)]⟩),
  (scl [44,1,16,-128], ⟨128, 1, [(1,1),(16,1),(44,1)]⟩),
  (scl [87,43,22], ⟨0, 0, [(22,1),(43,1),(87,-1)]⟩),
  (scl [86,43,1,22], ⟨0, 0, [(22,1),(43,1),(86,-1)]⟩),
  (scl [43,31,21,12], ⟨0, 0, [(12,1),(21,-1),(31,1),(43,-1)]⟩),
  (scl [43,1,21,19,16,-153], ⟨153, 1, [(1,1),(16,1),(19,1),(21,1),(43,1)]⟩),
  (scl [-56,43,1,12], ⟨56, 1, [(1,1),(12,-1),(43,1)]⟩),
  (scl [43,26,12], ⟨0, 0, [(12,1),(26,-1),(43,-1)]⟩),
  (scl [43,27,12], ⟨0, 0, [(27,1),(43,-1)]⟩),
  (scl [148,43,1,28,21,19,16,12], ⟨0, 0, [(12,1),(16,3),(19,3),(21,2),(28,-1),(43,2),(148,-1)]⟩),
  (scl [83,43,1,28,21,19,16], ⟨0, 0, [(28,-1),(43,2),(83,1)]⟩),
  (scl [82,43,1,28,21,19,16], ⟨0, 0, [(28,-1),(43,2),(82,1)]⟩),
  (scl [88,43,1,28,21,19,16], ⟨0, 0, [(28,-1),(43,2),(88,-1)]⟩),
  (scl [89,43,1,28,21,19,16], ⟨0, 0, [(28,-1),(43,2),(89,-1)]⟩),
  (scl [84,43,1,28,21,19,16], ⟨0, 0, [(28,-1),(43,2),(84,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [85,43,1,28,21,19,16], ⟨0, 0, [(28,-1),(43,2),(85,-1)]⟩),
  (scl [128,1,12,-37], ⟨37, 1, [(1,-1),(12,-1),(128,1)]⟩),
  (scl [139,1,30,16,12], ⟨0, 0, [(1,1),(12,1),(16,1),(30,1),(139,-1)]⟩),
  (scl [84,1,34,21,12], ⟨0, 0, [(12,1),(21,-1),(34,-1),(84,1)]⟩),
  (scl [89,1,34,12], ⟨0, 0, [(1,1),(34,-1),(89,-1)]⟩),
  (scl [92,1,30,16,12,-153], ⟨153, 1, [(1,1),(12,1),(16,2),(30,1),(92,1)]⟩),
  (scl [92,22,16], ⟨0, 0, [(16,-1),(22,1),(92,-1)]⟩),
  (scl [139,1,29,16,12,-92], ⟨92, 1, [(1,-1),(12,-1),(16,-1),(29,-1),(139,1)]⟩),
  (scl [34,12,-45], ⟨45, 1, [(12,1),(34,-1)]⟩),
  (scl [105,21,16,-92], ⟨92, 1, [(16,-1),(21,1),(105,1)]⟩),
  (scl [102,1,29,21,12], ⟨0, 0, [(21,-1),(29,1),(102,1)]⟩),
  (scl [82,1,34,22,16,12], ⟨0, 0, [(22,1),(34,-2),(82,1)]⟩),
  (scl [88,1,34,22,16,12], ⟨0, 0, [(16,-1),(22,1),(88,-1)]⟩),
  (scl [91,39,19,16,12,-152], ⟨152, 1, [(12,1),(16,2),(19,2),(39,1),(91,1)]⟩),
  (scl [153,1,19,16,12,-39], ⟨39, 1, [(1,-1),(12,-1),(16,-1),(19,-1),(153,1)]⟩),
  (scl [83,1,39,12], ⟨0, 0, [(39,1),(83,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [82,1,39,19,12], ⟨0, 0, [(39,1),(82,1)]⟩),
  (scl [89,1,39,12], ⟨0, 0, [(39,1),(89,-1)]⟩),
  (scl [87,94,1,39,21,19,16,12], ⟨0, 0, [(39,1),(87,1),(94,1)]⟩),
  (scl [87,99,1,39,21,19,16,12], ⟨0, 0, [(39,1),(87,1),(99,-1)]⟩),
  (scl [102,86,39,19,16,12], ⟨0, 0, [(86,1),(102,1)]⟩),
  (scl [102,1,36,19,16,12], ⟨0, 0, [(36,1),(102,1)]⟩),
  (scl [1,36,26,21,19,16,12,-173], ⟨173, 1, [(1,1),(12,2),(16,1),(19,1),(21,1),(26,1),(36,2)]⟩),
  (scl [1,36,21,19,16,12,-171], ⟨171, 1, [(1,1),(12,1),(16,1),(19,1),(21,1),(36,1)]⟩),
  (scl [1,36,26,21,19,16,12,-168], ⟨168, 1, [(1,1),(12,2),(16,2),(19,2),(21,2),(26,1),(36,2)]⟩),
  (scl [1,36,26,21,19,16,12,-172], ⟨172, 1, [(1,1),(12,1),(16,1),(19,1),(21,1),(26,1),(36,2)]⟩),
  (scl [1,36,26,21,19,16,12,-170], ⟨170, 1, [(1,1),(12,2),(16,2),(19,1),(21,1),(26,1),(36,2)]⟩),
  (scl [1,36,26,21,19,16,12,-169], ⟨169, 1, [(1,1),(12,2),(16,2),(19,2),(21,1),(26,1),(36,2)]⟩),
  (scl [36,21,19,16,12,-174], ⟨174, 1, [(12,1),(16,1),(19,1),(21,1),(36,1)]⟩),
  (scl [97,1,36,21,19,-26], ⟨26, 1, [(1,-1),(19,1),(21,1),(36,-1),(97,1)]⟩),
  (scl [94,154,1,22,19], ⟨0, 0, [(19,-1),(22,1),(94,1),(154,2)]⟩),
  (scl [99,154,1,22,19], ⟨0, 0, [(19,-1),(22,1),(99,-1),(154,2)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [154,1,29,-173], ⟨173, 1, [(1,1),(29,-1),(154,2)]⟩),
  (scl [154,1,29,16,-170], ⟨170, 1, [(1,1),(16,1),(29,-1),(154,2)]⟩),
  (scl [154,1,29,19,16,-169], ⟨169, 1, [(1,1),(16,1),(19,1),(29,-1),(154,2)]⟩),
  (scl [154,1,29,21,19,16,-168], ⟨168, 1, [(1,1),(16,1),(19,1),(21,1),(29,-1),(154,2)]⟩),
  (scl [154,1,29,12,-172], ⟨172, 1, [(1,1),(12,-1),(29,-1),(154,2)]⟩),
  (scl [154,152,-7,1], ⟨7, 1, [(1,-1),(152,1),(154,-1)]⟩),
  (scl [101,154,1,19,-152], ⟨152, 1, [(1,1),(19,1),(101,1),(154,1)]⟩),
  (scl [148,21,19,16,12,-152], ⟨152, 1, [(12,-1),(16,-1),(19,-1),(21,-1),(148,1)]⟩),
  (scl [151,12,-152], ⟨152, 1, [(12,-1),(151,1)]⟩),
  (scl [35,21,19,16,12,-154], ⟨154, 1, [(12,1),(16,1),(19,1),(21,1),(35,-1)]⟩),
  (scl [92,49,19,16,-28], ⟨28, 1, [(16,-1),(19,1),(49,1),(92,-1)]⟩),
  (scl [49,1,19,-128], ⟨128, 1, [(1,1),(19,1),(49,1)]⟩),
  (scl [49,19,16,12,-33], ⟨33, 1, [(12,1),(16,1),(19,-1),(49,-1)]⟩),
  (scl [61,96,154,28,21,19,12], ⟨0, 0, [(19,-1),(21,-1),(28,-1),(96,-1),(154,2)]⟩),
  (scl [80,56,19,16,12], ⟨0, 0, [(56,1),(80,-1)]⟩),
  (scl [93,154,28,19,16], ⟨0, 0, [(16,-1),(19,-1),(28,-1),(93,-1),(154,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [67,-55,12], ⟨55, 1, [(12,1),(67,-1)]⟩),
  (scl [93,39,22,12], ⟨0, 0, [(22,1),(39,1),(93,-1)]⟩),
  (scl [39,19,16,12,-154], ⟨154, 1, [(12,1),(16,1),(19,1),(39,1)]⟩),
  (scl [102,93,153,21,19,16], ⟨0, 0, [(21,-1),(102,1),(153,1)]⟩),
  (scl [83,153,19,16], ⟨0, 0, [(16,-1),(19,-1),(83,1),(153,1)]⟩),
  (scl [82,153,16], ⟨0, 0, [(16,-1),(82,1),(153,1)]⟩),
  (scl [88,153,16], ⟨0, 0, [(16,-4),(88,-4),(153,1)]⟩),
  (scl [85,153,21,19,16], ⟨0, 0, [(16,-1),(19,-1),(21,-1),(85,-1),(153,1)]⟩),
  (scl [89,153,19,16], ⟨0, 0, [(16,-1),(19,-1),(89,-1),(153,1)]⟩),
  (scl [84,153,21,19,16], ⟨0, 0, [(16,-1),(19,-1),(21,-1),(84,1),(153,1)]⟩),
  (scl [153,25,21,19,16,12,-97], ⟨97, 1, [(12,-1),(16,-1),(19,-2),(21,-1),(25,1),(153,1)]⟩),
  (scl [154,-7,25,19,16,12], ⟨7, 1, [(12,-1),(16,-1),(19,-1),(25,1),(154,1)]⟩),
  (scl [153,30,21,19,16,12,-97], ⟨97, 1, [(12,-1),(16,-1),(19,-1),(21,-1),(30,-1),(153,1)]⟩),
  (scl [154,-7,30,16,12], ⟨7, 1, [(12,-1),(16,-1),(30,-1),(154,1)]⟩),
  (scl [86,153,28,21,19,16], ⟨0, 0, [(16,-1),(19,-1),(21,-1),(28,-1),(86,-1),(153,1)]⟩),
  (scl [104,86,19,16], ⟨0, 0, [(86,1),(104,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [87,95,139,16], ⟨0, 0, [(87,1),(95,1),(139,1)]⟩),
  (scl [87,96,139,16], ⟨0, 0, [(87,1),(96,-1),(139,1)]⟩),
  (scl [82,139,16], ⟨0, 0, [(16,-1),(82,1),(139,1)]⟩),
  (scl [88,139,16], ⟨0, 0, [(16,-3),(88,-3),(139,1)]⟩),
  (scl [127,103,86,19,16], ⟨0, 0, [(86,1),(103,-1)]⟩),
  (scl [-86,127,128,98,16], ⟨86, 1, [(16,-1),(98,1),(127,-1),(128,1)]⟩),
  (scl [128,87,21,19,16,12,-151], ⟨151, 1, [(12,1),(16,1),(19,1),(21,1),(87,1),(128,1)]⟩),
  (scl [128,87,21,19,16,12,-149], ⟨149, 1, [(12,1),(16,2),(19,2),(21,1),(87,1),(128,1)]⟩),
  (scl [127,139,-62,16,12], ⟨62, 1, [(12,-1),(16,-1),(127,-1),(139,1)]⟩),
  (scl [-60,139,19,16,12], ⟨60, 1, [(12,-1),(16,-1),(19,-1),(139,1)]⟩),
  (scl [51,31,21,19,16,12], ⟨0, 0, [(19,1),(21,-1),(31,1),(51,-1)]⟩),
  (scl [51,25,21,19,16,12], ⟨0, 0, [(12,1),(19,1),(21,-1),(25,-1),(51,-1)]⟩),
  (scl [51,1,21,-128], ⟨128, 1, [(1,1),(21,1),(51,1)]⟩),
  (scl [138,12,-137], ⟨137, 1, [(12,1),(138,1)]⟩),
  (scl [138,16,12,-136], ⟨136, 1, [(12,1),(16,1),(138,1)]⟩),
  (scl [89,21,16,-96], ⟨96, 1, [(16,1),(21,-1),(89,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩),
  (scl [127,131,-7,1,16,12], ⟨7, 1, [(1,-1),(12,-1),(16,-1),(127,-1),(131,1)]⟩),
  (scl [127,92,1,16,12,-131], ⟨131, 1, [(1,1),(12,1),(16,2),(92,1),(127,1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [139,1,-140], ⟨140, 1, [(1,-1),(139,1)]⟩),
  (scl [102,1,22,21], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩),
  (scl [92,-59,1,28,12], ⟨59, 1, [(1,1),(12,-1),(28,1),(92,1)]⟩),
  (scl [91,41,1,-28], ⟨28, 1, [(1,1),(41,-1),(91,-1)]⟩),
  (scl [101,41,16,-28], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  (scl [128,102,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [128,-7,1,28], ⟨7, 1, [(1,-1),(28,-1),(128,1)]⟩),
  (scl [128,1,31,16], ⟨0, 0, [(1,1),(16,1),(31,1),(128,-1)]⟩),
  (scl [49,25,16], ⟨0, 0, [(16,1),(25,-1),(49,-1)]⟩),
  (scl [49,30,19,16], ⟨0, 0, [(16,1),(19,-1),(30,1),(49,-1)]⟩),
  (scl [49,31,16], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [44,16,12,-37], ⟨37, 1, [(12,-1),(16,1),(44,1)]⟩),
  (scl [51,21,12,-37], ⟨37, 1, [(12,-1),(21,1),(51,1)]⟩),
  (scl [51,30,21,16], ⟨0, 0, [(16,1),(21,-1),(30,1),(51,-1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [44,26,21], ⟨0, 0, [(21,1),(26,-1),(44,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [-71,47,41,1,21], ⟨71, 1, [(1,1),(21,-1),(41,-1),(47,1)]⟩),
  (scl [51,26,12], ⟨0, 0, [(12,1),(26,-1),(51,-1)]⟩),
  (scl [40,31,19], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [60,86,24,21], ⟨0, 0, [(21,1),(24,-1),(60,-1),(86,1)]⟩),
  (scl [119,42,24,19], ⟨0, 0, [(24,1),(42,-1),(119,-1)]⟩),
  (scl [60,1,19,-38], ⟨38, 1, [(1,-1),(19,1),(60,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [69,122,137,49,1,21,19], ⟨0, 0, [(1,1),(21,-1),(49,1),(69,-1),(122,-1),(137,1)]⟩),
  (scl [64,122,137,49,1,21,19], ⟨0, 0, [(1,1),(21,-1),(49,1),(64,1),(122,-1),(137,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [124,69,137,21], ⟨0, 0, [(21,-5),(69,-5),(124,-5),(137,1)]⟩),
  (scl [124,64,137,21], ⟨0, 0, [(21,-1),(64,1),(124,-1),(137,1)]⟩),
  (scl [64,137,1,21,123], ⟨0, 0, [(21,-1),(64,1),(123,-1),(137,1)]⟩),
  (scl [69,137,1,21,123], ⟨0, 0, [(21,-1),(69,-1),(123,-1),(137,1)]⟩),
  (scl [121,69,137,49,1,21,19], ⟨0, 0, [(1,1),(21,-1),(49,1),(69,-1),(121,1),(137,1)]⟩),
  (scl [121,64,137,49,1,21,19], ⟨0, 0, [(1,1),(21,-1),(49,1),(64,1),(121,1),(137,1)]⟩),
  (scl [137,49,40,21,19,-148], ⟨148, 1, [(19,2),(21,1),(40,1),(49,1),(137,1)]⟩),
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (scl [140,38,12,-16], ⟨16, 1, [(12,-1),(38,-1),(140,1)]⟩),
  (scl [94,1,33,22,19,12], ⟨0, 0, [(19,-1),(22,1),(94,1)]⟩),
  (scl [99,1,33,22,19,12], ⟨0, 0, [(19,-1),(22,1),(99,-1)]⟩),
  (scl [96,1,33,22,21,19,12], ⟨0, 0, [(1,1),(19,-1),(21,-1),(22,1),(96,-1)]⟩),
  (scl [105,96,1,28,21,19], ⟨0, 0, [(1,1),(19,-1),(96,-1),(105,1)]⟩),
  (scl [101,-71,1,33,28,19,12], ⟨71, 1, [(1,1),(12,1),(19,-1),(28,-1),(33,-1),(101,-1)]⟩),
  (scl [96,1,29,21,19,12], ⟨0, 0, [(1,1),(12,1),(19,-1),(21,-1),(29,1),(96,-1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [94,1,38,22,19,12], ⟨0, 0, [(19,-1),(22,1),(38,2),(94,1)]⟩),
  (scl [99,1,38,22,19,12], ⟨0, 0, [(19,-1),(22,1),(38,2),(99,-1)]⟩),
  (scl [87,38,24,21,19], ⟨0, 0, [(19,1),(24,-1),(38,-1),(87,1)]⟩),
  (scl [126,90,1,38,24,21], ⟨0, 0, [(1,1),(21,-1),(90,-1),(126,-1)]⟩),
  (scl [91,1,38,19,-29], ⟨29, 1, [(1,1),(19,-1),(38,1),(91,-1)]⟩),
  (scl [64,1,24,12], ⟨0, 0, [(24,-1),(64,1)]⟩),
  (scl [69,1,24,12], ⟨0, 0, [(1,1),(24,-1),(69,-1)]⟩),
  (scl [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (scl [88,-83,19], ⟨83, 1, [(19,1),(88,-1)]⟩),
  (scl [124,40,37,21,12], ⟨0, 0, [(21,-1),(40,1),(124,-1)]⟩),
  (scl [128,44,37,22,12,-136], ⟨136, 1, [(12,3),(22,1),(37,2),(44,-1),(128,1)]⟩),
  (scl [44,37,12,-16], ⟨16, 1, [(12,1),(37,1),(44,-1)]⟩),
  (scl [75,-49,1,21], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  (scl [122,1,24,21], ⟨0, 0, [(1,1),(21,-1),(122,-1)]⟩),
  (scl [-44,126,128,1,21], ⟨44, 1, [(1,-1),(21,-1),(126,-1),(128,1)]⟩),
  (scl [81,1,-21], ⟨21, 1, [(1,1),(81,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [54,126,-75,12], ⟨75, 1, [(12,1),(54,-1),(126,1)]⟩),
  (scl [124,105,16,12], ⟨0, 0, [(105,1),(124,-1)]⟩),
  (scl [81,-66,33,19,12], ⟨66, 1, [(12,-1),(19,1),(33,1),(81,-1)]⟩),
  (scl [51,118,28,12], ⟨0, 0, [(28,-1),(51,1),(118,-1)]⟩),
  (scl [60,51,117,28,19,16,12], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [97,55,28,16,12], ⟨0, 0, [(16,1),(28,-1),(55,-1),(97,-1)]⟩),
  (scl [118,50,22,12], ⟨0, 0, [(22,1),(50,-1),(118,-1)]⟩),
  (scl [60,89,12], ⟨0, 0, [(60,1),(89,-1)]⟩),
  (scl [60,83,12], ⟨0, 0, [(60,1),(83,1)]⟩),
  (scl [127,26,16,12], ⟨0, 0, [(12,1),(16,1),(26,-1),(127,-1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [86,55,22,12], ⟨0, 0, [(22,1),(55,-1),(86,-1)]⟩),
  (scl [60,99,38,22,16,12], ⟨0, 0, [(22,1),(38,1),(60,1),(99,-1)]⟩),
  (scl [60,94,38,22,16,12], ⟨0, 0, [(22,1),(60,1),(94,1)]⟩),
  (scl [51,47,45,30,12], ⟨0, 0, [(12,1),(30,1),(45,-1),(47,-1),(51,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [51,27,12], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [49,25,12], ⟨0, 0, [(12,1),(25,-1),(49,-1)]⟩),
  (scl [51,105,29,12], ⟨0, 0, [(29,1),(51,-1),(105,1)]⟩),
  (scl [119,47,22,19,12], ⟨0, 0, [(22,1),(47,-1),(119,-1)]⟩),
  (scl [38,26,19], ⟨0, 0, [(19,1),(26,-1),(38,-1)]⟩),
  (scl [37,26,19], ⟨0, 0, [(19,1),(26,-1),(37,-1)]⟩),
  (scl [116,66,45,23,19,16], ⟨0, 0, [(23,1),(45,1),(66,-1),(116,1)]⟩),
  (scl [79,43,1,19,16], ⟨0, 0, [(43,1),(79,1)]⟩),
  (scl [127,102,86,19,16], ⟨0, 0, [(86,1),(102,1)]⟩),
  (scl [127,87,95,1,16], ⟨0, 0, [(87,1),(95,1)]⟩),
  (scl [84,95,16], ⟨0, 0, [(84,-1),(95,1)]⟩),
  (scl [127,87,96,1,16], ⟨0, 0, [(87,1),(96,-1)]⟩),
  (scl [102,84,19,16], ⟨0, 0, [(84,-1),(102,1)]⟩),
  (scl [103,84,19,16], ⟨0, 0, [(19,1),(84,-1),(103,-1)]⟩),
  (scl [127,84,50,1,19,16,-28], ⟨28, 1, [(1,1),(16,-1),(19,-1),(50,-1),(84,1),(127,1)]⟩),
  (scl [127,83,1,19,16], ⟨0, 0, [(1,1),(16,-1),(19,-1),(83,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [85,96,16], ⟨0, 0, [(85,1),(96,-1)]⟩),
  (scl [50,27,19,16], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [79,126,128,16], ⟨0, 0, [(16,-1),(79,1),(126,1)]⟩),
  (scl [85,95,16], ⟨0, 0, [(85,1),(95,1)]⟩),
  (scl [127,138,50,37,19,16,-148], ⟨148, 1, [(16,1),(19,1),(37,-1),(50,1),(127,2),(138,1)]⟩),
  (scl [101,45,28,16], ⟨0, 0, [(28,-1),(45,1),(101,-1)]⟩),
  (scl [96,50,45,1,28,16], ⟨0, 0, [(16,1),(28,-1),(45,1),(50,-1),(96,-1)]⟩),
  (scl [93,45,22], ⟨0, 0, [(22,1),(45,1),(93,-1)]⟩),
  (scl [87,50,22,19,16], ⟨0, 0, [(22,-1),(50,1),(87,1)]⟩),
  (scl [86,50,1,22,19,16], ⟨0, 0, [(1,-1),(19,1),(22,-1),(50,1),(86,1)]⟩),
  (scl [85,50,45,1,22], ⟨0, 0, [(22,1),(45,1),(50,-1),(85,-1)]⟩),
  (scl [84,50,45,1,22], ⟨0, 0, [(22,1),(45,1),(50,-1),(84,1)]⟩),
  (scl [80,121,45,23,19,16], ⟨0, 0, [(23,1),(45,1),(80,1),(121,1)]⟩),
  (scl [80,124,1,23,16], ⟨0, 0, [(1,-1),(23,1),(80,1),(124,-1)]⟩),
  (scl [117,19,-107], ⟨107, 1, [(19,1),(117,-1)]⟩),
  (scl [127,128,119,16,123], ⟨0, 0, [(119,1),(123,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [124,119,16], ⟨0, 0, [(119,1),(124,-1)]⟩),
  (scl [121,128,119,16], ⟨0, 0, [(119,1),(121,1)]⟩),
  (scl [116,139,47,22,19,12], ⟨0, 0, [(22,1),(47,-1),(116,1),(139,1)]⟩),
  (scl [116,172,154,42,19,16,12], ⟨0, 0, [(42,-1),(116,1),(154,-1),(172,1)]⟩),
  (scl [117,172,154,42,19,16,12], ⟨0, 0, [(42,-1),(117,-1),(154,-1),(172,1)]⟩),
  (scl [107,96,12], ⟨0, 0, [(96,1),(107,1)]⟩),
  (scl [125,96,138,19,16,12], ⟨0, 0, [(12,-1),(16,-1),(19,-1),(96,-1),(125,1),(138,1)]⟩),
  (scl [122,96,19,16,12], ⟨0, 0, [(96,1),(122,-1)]⟩),
  (scl [102,95,19], ⟨0, 0, [(95,-1),(102,1)]⟩),
  (scl [95,138,16,12,-194], ⟨194, 1, [(12,1),(16,1),(95,1),(138,2)]⟩),
  (scl [102,96,19], ⟨0, 0, [(96,1),(102,1)]⟩),
  (scl [103,96,19], ⟨0, 0, [(96,1),(103,-1)]⟩),
  (scl [80,128,96,19,12,-130], ⟨130, 1, [(12,1),(19,1),(80,-1),(96,1),(128,1)]⟩),
  (scl [127,128,86,119,19,16,12], ⟨0, 0, [(19,1),(86,1),(119,-1),(127,1),(128,-1)]⟩),
  (scl [116,127,86,19,16,12], ⟨0, 0, [(86,1),(116,1)]⟩),
  (scl [86,118,19,16,12], ⟨0, 0, [(86,1),(118,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [127,107,86,16,12], ⟨0, 0, [(86,1),(107,1)]⟩),
  (scl [80,95,19], ⟨0, 0, [(19,-1),(80,1),(95,1)]⟩),
  (scl [79,125,128,16,12], ⟨0, 0, [(12,-2),(16,-2),(79,2),(125,2),(128,1)]⟩),
  (scl [102,85,19,16], ⟨0, 0, [(85,1),(102,1)]⟩),
  (scl [80,128,85,19,16,12,-137], ⟨137, 1, [(12,1),(16,1),(19,1),(80,-1),(85,1),(128,1)]⟩),
  (scl [80,126,139,16], ⟨0, 0, [(16,-3),(80,-3),(126,3),(139,1)]⟩),
  (scl [80,152,139,140,16,12,123], ⟨0, 0, [(80,1),(123,-1),(139,-1),(140,-1),(152,1)]⟩),
  (scl [80,122,151,139,16], ⟨0, 0, [(80,1),(122,-1),(139,-1),(151,1)]⟩),
  (scl [80,93,97,140,16], ⟨0, 0, [(16,-1),(80,-1),(93,-1),(97,1),(140,1)]⟩),
  (scl [85,97,140,16], ⟨0, 0, [(16,-1),(85,-1),(97,1),(140,1)]⟩),
  (scl [80,93,96,16], ⟨0, 0, [(80,1),(93,1),(96,-1)]⟩),
  (scl [104,84,140,19,16], ⟨0, 0, [(16,-1),(19,-1),(84,1),(104,1),(140,1)]⟩),
  (scl [85,98,139,16], ⟨0, 0, [(16,-3),(85,-3),(98,3),(139,1)]⟩),
  (scl [102,86,140,19,16], ⟨0, 0, [(86,1),(102,1),(140,1)]⟩),
  (scl [80,93,98,139,16], ⟨0, 0, [(16,-1),(80,-1),(93,-1),(98,1),(139,1)]⟩),
  (scl [79,93,98,139,16], ⟨0, 0, [(16,-1),(79,1),(93,-1),(98,1),(139,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [80,85,154,22,19,16], ⟨0, 0, [(16,-1),(19,-1),(22,1),(80,1),(85,-1),(154,1)]⟩),
  (scl [80,154,153,26,19,16,12], ⟨0, 0, [(12,1),(26,-1),(80,-1)]⟩),
  (scl [127,150,50,19,-168], ⟨168, 1, [(19,1),(50,1),(127,1),(150,1)]⟩),
  (scl [-91,84,50], ⟨91, 1, [(50,1),(84,-1)]⟩),
  (scl [80,42,1,19], ⟨0, 0, [(1,1),(42,-1),(80,-1)]⟩),
  (scl [79,105,1,22], ⟨0, 0, [(22,-1),(79,1),(105,1)]⟩),
  (scl [128,1,22,12,-137], ⟨137, 1, [(1,-1),(12,1),(22,1),(128,2)]⟩),
  (scl [128,1,22,-138], ⟨138, 1, [(1,-1),(22,1),(128,2)]⟩),
  (scl [79,128,40,1,22,19,12,-194], ⟨194, 1, [(1,-2),(12,1),(19,1),(22,1),(40,1),(79,1),(128,4)]⟩),
  (scl [128,1,-127], ⟨127, 1, [(1,-1),(128,1)]⟩),
  (scl [128,40,1,22,12,-150], ⟨150, 1, [(1,-2),(12,1),(22,1),(40,1),(128,3)]⟩),
  (scl [80,102], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [128,89,1,19,-90], ⟨90, 1, [(1,1),(19,1),(89,1),(128,-1)]⟩),
  (scl [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [80,96,22,19], ⟨0, 0, [(19,-1),(22,1),(80,1),(96,-1)]⟩),
  (scl [96,33,19,123], ⟨0, 0, [(33,1),(96,1),(123,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [124,96,1,33,19], ⟨0, 0, [(1,-1),(33,1),(96,1),(124,-1)]⟩),
  (scl [80,96,1,28,19,-128], ⟨128, 1, [(1,1),(19,1),(28,1),(80,-1),(96,1)]⟩),
  (scl [101,22,19], ⟨0, 0, [(19,-1),(22,1),(101,-1)]⟩),
  (scl [80,107,22,19,12], ⟨0, 0, [(19,-1),(22,1),(80,1),(107,1)]⟩),
  (scl [80,116,22,12], ⟨0, 0, [(22,1),(80,1),(116,1)]⟩),
  (scl [80,127,137,40,1,19,-168], ⟨168, 1, [(1,1),(19,1),(40,1),(80,-1),(127,2),(137,1)]⟩),
  (scl [127,137,40,19,-149], ⟨149, 1, [(19,1),(40,1),(127,1),(137,1)]⟩),
  (scl [140,1,23,-151], ⟨151, 1, [(1,1),(23,1),(140,2)]⟩),
  (scl [127,69,137,1,-150], ⟨150, 1, [(1,1),(69,-1),(127,1),(137,1)]⟩),
  (scl [40,27,19,12], ⟨0, 0, [(27,1),(40,1)]⟩),
  (scl [40,26,19,12], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [61,81,47,29,19], ⟨0, 0, [(19,-1),(29,1),(47,1),(61,-1),(81,1)]⟩),
  (scl [51,35,19], ⟨0, 0, [(19,1),(35,-1),(51,-1)]⟩),
  (scl [80,127,-50,128], ⟨50, 1, [(80,-1),(127,-1),(128,1)]⟩),
  (scl [104,139,50,38,22,16,12], ⟨0, 0, [(22,1),(50,-1),(104,-1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [79,122,128,136], ⟨0, 0, [(79,-1),(122,-1),(128,-1),(136,1)]⟩),
  (scl [116,127,104,12], ⟨0, 0, [(104,1),(116,1)]⟩),
  (scl [80,127,104,128,12,-130], ⟨130, 1, [(12,1),(80,-1),(104,1),(127,1),(128,1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [127,119,137,50,1], ⟨0, 0, [(1,-1),(50,-1),(119,-1),(127,-2),(137,1)]⟩),
  (scl [107,95,12], ⟨0, 0, [(95,-1),(107,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-17],[160,161]),
  (scl [-8],[159,162]),
  (scl [-32],[159,164]),
  (scl [-46],[160,165]),
  (scl [54,-33],[157,160,166]),
  (scl [-33,-16,128],[157,159,167]),
  (scl [-33,-16,127],[159,168]),
  (scl [60,-34],[157,171]),
  (scl [67,-34,-21],[157,159,172]),
  (scl [55,-34,-21],[157,173]),
  (scl [-34,-16,139],[157,160,159,174]),
  (scl [-105,-37,-22,-21],[159,175]),
  (scl [75,-37,-21],[157,160,159,176]),
  (scl [91,-37,-23,-16],[157,160,177]),
  (scl [54,-37,-16],[157,160,178]),
  (scl [-37,128],[157,159,179]),
  (scl [-23,28],[159,180]),
  (scl [-37,-25,-16],[160,181]),
  (scl [-37,-28],[158,159,183]),
  (scl [67,-38,-21],[157,160,159,185]),
  (scl [60,-38],[157,160,186]),
  (scl [-38,-16,139],[157,159,187]),
  (scl [-64,-43,-21],[157,160,188]),
  (scl [-127,-42,-21],[160,189]),
  (scl [-9],[159,190]),
  (scl [-128,-45],[157,160,191]),
  (scl [-128,47,-21],[157,160,192]),
  (scl [-128,-130,23],[157,193])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [69,-40],[157,194]),
  (scl [-128,-43,-21],[157,160,195]),
  (scl [71,-16],[157,196]),
  (scl [44,-128,-16],[157,197]),
  (scl [-50,-48],[160,198]),
  (scl [-38,-25],[160,202]),
  (scl [-34,-30],[160,207]),
  (scl [-72],[157,160,211]),
  (scl [-127,-67,-21],[157,160,212]),
  (scl [65,-40],[157,160,213]),
  (scl [61],[157,159,214]),
  (scl [-75,47],[157,215]),
  (scl [-18],[160,217]),
  (scl [-80,-47],[157,160,218]),
  (scl [67,-48,-16],[157,219]),
  (scl [70,-41],[157,222]),
  (scl [66,-47,-16],[157,223]),
  (scl [-45,34],[159,225]),
  (scl [-42,-21,34],[159,227]),
  (scl [-80,-42,-16],[160,229]),
  (scl [-152,-21,-16,148],[160,159,231]),
  (scl [-125,-140,-50,-16],[159,233]),
  (scl [-103,-117],[159,235]),
  (scl [-103,-118,-140],[159,236]),
  (scl [-103,-119,-139],[159,237]),
  (scl [-116,-103],[159,238]),
  (scl [-104,-118],[159,239]),
  (scl [-105,-50,-29],[159,240])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-104,-50,-29],[799,241]),
  (scl [-127,37],[159,243]),
  (scl [-11],[159,245]),
  (scl [-60,-25],[157,252]),
  (scl [-10],[159,253]),
  (scl [224],[821,158,762,785,819,14]),
  (scl [-44,-24],[159,265]),
  (scl [-41,-30],[160,269]),
  (scl [-40,-34],[160,273]),
  (scl [-40,-35,-21],[160,274]),
  (scl [-44,41],[160,276]),
  (scl [-47,-28,-21],[158,160,277]),
  (scl [-49,-44,16],[160,278]),
  (scl [44,-41],[160,279]),
  (scl [-40,-27,-21],[160,280]),
  (scl [-44,-25],[160,281]),
  (scl [-40,-25],[160,282]),
  (scl [-119,-47,-23],[160,284]),
  (scl [-47,-21,127],[160,285]),
  (scl [-41,-16,127],[160,288]),
  (scl [-98,-50,-22],[160,291]),
  (scl [-41,-28,-16],[158,160,292]),
  (scl [-81,-41,-21,-16,128],[160,294]),
  (scl [-81,-82,-42,-38,-24,-21],[160,295]),
  (scl [-81,-42,-21,-16,139],[160,296]),
  (scl [-42,-21,-16,140],[160,298]),
  (scl [-94,-49],[157,300]),
  (scl [-127,-29],[762,304])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-51,-103],[157,305]),
  (scl [-127,128],[157,306]),
  (scl [-51,-127,-101,97],[157,307]),
  (scl [-51,-42],[160,308]),
  (scl [-37,-25],[160,309]),
  (scl [-80,-48],[157,314]),
  (scl [-79,-48],[157,315]),
  (scl [-88,-44],[157,316]),
  (scl [-82,-44],[157,317]),
  (scl [-96,-47],[157,318]),
  (scl [-95,-47],[157,319]),
  (scl [-103,-21],[157,320]),
  (scl [-96,-48],[157,321]),
  (scl [-95,-48],[157,322]),
  (scl [86,-42,-28],[157,323]),
  (scl [-80,-105,-28],[157,324]),
  (scl [-79,-105,-28],[157,326]),
  (scl [-28,23],[159,329]),
  (scl [-116,-51],[799,159,330]),
  (scl [-60,-71,-49],[159,331]),
  (scl [-48,-35],[159,332]),
  (scl [-105,-119],[159,333]),
  (scl [-64,-39],[157,337]),
  (scl [-69,-39],[157,338]),
  (scl [-69,-45],[157,342]),
  (scl [-49,-27,-16],[159,343]),
  (scl [-49,-26,-16],[159,344]),
  (scl [-81,-50],[157,347])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [67,-42],[157,348]),
  (scl [-67,42],[157,349]),
  (scl [-34,-24,-21,97],[157,350]),
  (scl [-104,-21],[157,351]),
  (scl [-128,-99],[160,352]),
  (scl [-100],[157,160,353]),
  (scl [-51,-95],[157,160,354]),
  (scl [-51,-96],[157,160,355]),
  (scl [-80,-66],[160,356]),
  (scl [-96,-42],[157,357]),
  (scl [-118,-47,-28],[157,160,359]),
  (scl [-98,-50,-28],[160,360]),
  (scl [-97,-50,-28],[157,160,361]),
  (scl [-99,-28],[157,160,362]),
  (scl [-94,-28],[157,160,363]),
  (scl [-95,-50,-28],[157,160,364]),
  (scl [-68],[157,160,365]),
  (scl [-66,-43],[157,366]),
  (scl [-79,-42],[157,160,367]),
  (scl [-71,-105,-48,-30],[157,160,368]),
  (scl [-105,-48,-31,-16],[159,369]),
  (scl [-81,-48,140],[157,160,370]),
  (scl [-81,-149,148],[157,371]),
  (scl [-149,150],[160,372]),
  (scl [-33,41],[160,159,373]),
  (scl [81,-21],[157,374]),
  (scl [-48,-29,97],[157,159,375]),
  (scl [-119,-48,-23],[160,376])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-150,149],[160,378]),
  (scl [-140,-23,-16,150],[157,379]),
  (scl [-153,154],[157,380]),
  (scl [-39,-16,153],[157,160,159,382]),
  (scl [-71,16],[157,383]),
  (scl [-105,-118],[157,159,384]),
  (scl [-127,-105,-117],[157,159,385]),
  (scl [-116,-127,-105],[157,159,386]),
  (scl [-79,-124,-127,-136],[157,387]),
  (scl [-79,-127,-136,-123],[157,388]),
  (scl [-79,-121,-127,-136],[157,389]),
  (scl [-79,-127,-136,168],[157,160,390]),
  (scl [-40,-36],[160,159,391]),
  (scl [-40,-35],[160,159,392]),
  (scl [-51,-117,-101],[157,160,159,393]),
  (scl [-51,-66,16],[157,160,394]),
  (scl [-83,-33],[157,160,159,395]),
  (scl [-70,33],[157,160,159,396]),
  (scl [-105,-98],[160,397]),
  (scl [-51,-127,-105,130],[157,159,398]),
  (scl [-97,105],[157,160,399]),
  (scl [-127,-93,-16,138],[157,160,400]),
  (scl [-127,-93,-16,136],[157,160,159,401]),
  (scl [-51,-127,-93,-16,134],[157,160,159,402]),
  (scl [-127,-93,-16,135],[157,160,159,403]),
  (scl [-127,-93,-16,137],[157,160,159,404]),
  (scl [-127,-138,-16,93],[157,160,405]),
  (scl [-127,-137,-16,93],[157,160,159,406])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-51,-98,-29],[160,159,409]),
  (scl [-99,-29],[157,160,159,410]),
  (scl [-94,-29],[157,160,159,411]),
  (scl [-101,-29,138],[157,160,159,412]),
  (scl [-101,-29,139],[157,160,159,413]),
  (scl [-101,-29,140],[160,159,414]),
  (scl [-51,-29,-21],[159,415]),
  (scl [-138,-140],[158,157,416]),
  (scl [-51,-84,-16],[157,160,417]),
  (scl [-140,-16,38],[159,418]),
  (scl [-51,-104,-140,137],[159,419]),
  (scl [-117,-47],[157,160,159,421]),
  (scl [-120,81],[157,159,422]),
  (scl [-118,-47,-22],[157,160,159,423]),
  (scl [-65,40],[157,160,424]),
  (scl [-97,-48,-22],[157,425]),
  (scl [-140,139],[157,427]),
  (scl [71,-140,-34],[157,160,159,428]),
  (scl [-140,-28,152],[157,430]),
  (scl [-101,-139,-28],[157,160,432]),
  (scl [-102,-28,-21],[157,433]),
  (scl [-101,-34,-28],[159,434]),
  (scl [-93,-34,-22],[159,435]),
  (scl [-98,-34,-22,-21],[159,436]),
  (scl [-85,-34,-21],[157,159,437]),
  (scl [-83,-139,-140,-34],[159,438]),
  (scl [-82,-139,-140,-34],[160,159,439]),
  (scl [-140,-39],[160,159,440])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-139,-31],[157,160,159,441]),
  (scl [-127,71,-33],[157,159,442]),
  (scl [-127,49],[160,443]),
  (scl [-127,-138,-33,-21,134],[160,444]),
  (scl [-128,-40,-21,-123],[159,445]),
  (scl [-121,-127,-128,-40,-21],[159,446]),
  (scl [-127,-122,-128,-40,-21],[159,447]),
  (scl [-49,-29],[160,159,448]),
  (scl [-94,-140],[157,160,450]),
  (scl [-121,-140,-44,-21],[157,159,451]),
  (scl [-122,-140,-44,-21],[157,159,452]),
  (scl [-124,-140,-44,-21],[159,453]),
  (scl [-92,-21,-16,97],[157,160,454]),
  (scl [-140,-137,-16,92],[157,159,455]),
  (scl [-91,92],[157,160,456]),
  (scl [-92,-140,-16,138],[157,457]),
  (scl [-87,-97,-16],[157,458]),
  (scl [-105,-87,-16],[160,460]),
  (scl [-87,-140,-21,-16,173],[157,160,159,461]),
  (scl [-87,-140,-21,-16,170],[157,160,159,462]),
  (scl [-87,-140,-21,-16,168],[157,160,159,463]),
  (scl [-87,-140,-21,-16,169],[157,160,159,464]),
  (scl [-87,-140,-21,-16,172],[157,160,465]),
  (scl [-105,-86,-16],[157,160,466]),
  (scl [-86,-21,93],[157,467]),
  (scl [-86,-140,-21,-16,28],[157,160,468]),
  (scl [86,-93,-21],[157,469]),
  (scl [-99,-140],[157,160,471])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-101,-140,29],[160,159,472]),
  (scl [-97,-21,101],[157,473]),
  (scl [-121,-101,-42,-21],[157,474]),
  (scl [-24,-21,-123],[157,475]),
  (scl [-124,-42,-24],[160,476]),
  (scl [91,-92],[157,160,477]),
  (scl [-69,-43,-21],[157,160,478]),
  (scl [-43,-30,-21,-16,148],[157,160,479]),
  (scl [-43,-25,-21,-16,150],[157,160,480]),
  (scl [67,-45,-21],[157,481]),
  (scl [-59,33],[157,482]),
  (scl [-44,-16,128],[157,483]),
  (scl [-86,-43,-22],[157,485]),
  (scl [-43,-31,-21],[159,486]),
  (scl [-43,-21,-16,153],[157,160,487]),
  (scl [56,-43],[157,159,488]),
  (scl [-43,-26],[159,489]),
  (scl [-43,-27],[159,490]),
  (scl [-148,-43,-28,-21,-16],[157,160,159,491]),
  (scl [-83,-43,-28,-21,-16],[157,160,492]),
  (scl [-82,-43,-28,-21,-16],[157,160,493]),
  (scl [-88,-43,-28,-21,-16],[157,160,494]),
  (scl [-89,-43,-28,-21,-16],[157,160,495]),
  (scl [-84,-43,-28,-21,-16],[157,160,496]),
  (scl [-85,-43,-28,-21,-16],[157,160,497]),
  (scl [-128,37],[157,159,498]),
  (scl [-139,-30,-16],[157,159,499]),
  (scl [-84,-34,-21],[157,159,500])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-89,-34],[157,159,501]),
  (scl [-92,-30,-16,153],[157,159,502]),
  (scl [-139,-29,-16,92],[157,159,504]),
  (scl [-34,45],[159,505]),
  (scl [-102,-29,-21],[157,159,507]),
  (scl [-82,-34,-22,-16],[157,159,508]),
  (scl [-88,-34,-22,-16],[157,159,509]),
  (scl [-91,-39,-16,152],[160,159,510]),
  (scl [-153,-16,39],[157,160,159,511]),
  (scl [-83,-39],[157,159,512]),
  (scl [-82,-39],[157,160,159,513]),
  (scl [-89,-39],[157,159,514]),
  (scl [-87,-94,-39,-21,-16],[157,160,159,515]),
  (scl [-87,-99,-39,-21,-16],[157,160,159,516]),
  (scl [-102,-86,-39,-16],[160,159,517]),
  (scl [-102,-36,-16],[157,160,159,518]),
  (scl [-36,-26,-21,-16,173],[157,160,159,519]),
  (scl [-36,-21,-16,171],[157,160,159,520]),
  (scl [-36,-26,-21,-16,168],[157,160,159,521]),
  (scl [-36,-26,-21,-16,172],[157,160,159,522]),
  (scl [-36,-26,-21,-16,170],[157,160,159,523]),
  (scl [-36,-26,-21,-16,169],[157,160,159,524]),
  (scl [-36,-21,-16,174],[160,159,525]),
  (scl [-97,-36,-21,26],[157,160,526]),
  (scl [-94,-154,-22],[157,160,527]),
  (scl [-99,-154,-22],[157,160,528]),
  (scl [-154,-29,173],[157,529]),
  (scl [-154,-29,-16,170],[157,530])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-154,-29,-16,169],[157,160,531]),
  (scl [-154,-29,-21,-16,168],[157,160,532]),
  (scl [-154,-29,172],[157,159,533]),
  (scl [-154,-152],[158,157,534]),
  (scl [-101,-154,152],[157,160,535]),
  (scl [-148,-21,-16,152],[160,159,536]),
  (scl [-151,152],[159,537]),
  (scl [-35,-21,-16,154],[160,159,538]),
  (scl [-92,-49,-16,28],[160,539]),
  (scl [-49,128],[157,160,540]),
  (scl [-49,-16,33],[160,159,541]),
  (scl [-96,-154,-28,-21],[799,160,159,542]),
  (scl [-80,-56,-16],[160,159,543]),
  (scl [-93,-154,-28,-16],[160,544]),
  (scl [-67,55],[159,545]),
  (scl [-93,-39,-22],[159,546]),
  (scl [-39,-16,154],[160,159,547]),
  (scl [-102,-93,-153,-21,-16],[160,548]),
  (scl [-83,-153,-16],[160,549]),
  (scl [-85,-153,-21,-16],[160,552]),
  (scl [-89,-153,-16],[160,553]),
  (scl [-84,-153,-21,-16],[160,554]),
  (scl [-153,-25,-21,-16,97],[160,159,555]),
  (scl [-154,-25,-16],[158,160,159,556]),
  (scl [-153,-30,-21,-16,97],[160,159,557]),
  (scl [-154,-30,-16],[158,159,558]),
  (scl [-86,-153,-28,-21,-16],[160,559]),
  (scl [-104,-86,-16],[160,560])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-127,-103,-86,-16],[160,565]),
  (scl [-128,-87,-21,-16,151],[160,159,567]),
  (scl [-128,-87,-21,-16,149],[160,159,568]),
  (scl [-127,-139,62,-16],[159,569]),
  (scl [60,-139,-16],[160,159,570]),
  (scl [-51,-31,-21,-16],[160,159,571]),
  (scl [-51,-25,-21,-16],[160,159,572]),
  (scl [-51,-21,128],[157,573]),
  (scl [-138,137],[159,574]),
  (scl [-138,-16,136],[159,575]),
  (scl [-127,-131,-16],[158,157,159,578]),
  (scl [-127,-92,-16,131],[157,159,579]),
  (scl [-139,140],[157,581]),
  (scl [-102,-22,-21],[157,582]),
  (scl [-92,59,-28],[157,159,583]),
  (scl [-91,-41,28],[157,584]),
  (scl [-128,-28],[158,157,587]),
  (scl [-128,-31,-16],[157,588]),
  (scl [-49,-30,-16],[160,590]),
  (scl [-44,-16,37],[159,593]),
  (scl [-51,-21,37],[159,594]),
  (scl [71,-47,-41,-21],[157,600]),
  (scl [-51,-26],[159,601]),
  (scl [-40,-31],[160,602]),
  (scl [-119,-42,-24],[160,604]),
  (scl [-60,38],[157,160,605]),
  (scl [-69,-122,-137,-49,-21],[157,160,607]),
  (scl [-64,-122,-137,-49,-21],[157,160,608])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-64,-137,-21,-123],[157,611]),
  (scl [-69,-137,-21,-123],[157,612]),
  (scl [-121,-69,-137,-49,-21],[157,160,613]),
  (scl [-121,-64,-137,-49,-21],[157,160,614]),
  (scl [-137,-49,-40,-21,148],[160,615]),
  (scl [-140,-38,16],[159,618]),
  (scl [-94,-33,-22],[157,160,159,619]),
  (scl [-99,-33,-22],[157,160,159,620]),
  (scl [-96,-33,-22,-21],[157,160,159,621]),
  (scl [-105,-96,-28,-21],[157,160,622]),
  (scl [-101,71,-33,-28],[157,160,159,623]),
  (scl [-96,-29,-21],[157,160,159,624]),
  (scl [-94,-38,-22],[157,160,159,625]),
  (scl [-99,-38,-22],[157,160,159,626]),
  (scl [-87,-38,-24,-21],[160,627]),
  (scl [-126,-90,-38,-24,-21],[157,628]),
  (scl [-91,-38,29],[157,160,629]),
  (scl [-64,-24],[157,159,630]),
  (scl [-69,-24],[157,159,631]),
  (scl [-125,-21],[159,632]),
  (scl [-88,83],[160,633]),
  (scl [-124,-40,-37,-21],[159,634]),
  (scl [-128,-44,-37,-22,136],[159,635]),
  (scl [-44,-37,16],[159,636]),
  (scl [-75,49,-21],[157,637]),
  (scl [-122,-24,-21],[157,638]),
  (scl [44,-126,-128,-21],[157,639]),
  (scl [-81,21],[157,640])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-54,-126,75],[159,642]),
  (scl [-124,-105,-16],[159,643]),
  (scl [-81,66,-33],[160,159,644]),
  (scl [-51,-118,-28],[159,645]),
  (scl [-60,-51,-117,-28,-16],[160,159,646]),
  (scl [-97,-55,-28,-16],[159,647]),
  (scl [-118,-50,-22],[159,648]),
  (scl [-60,-89],[159,649]),
  (scl [-60,-83],[159,650]),
  (scl [-127,-26,-16],[159,651]),
  (scl [-86,-55,-22],[159,653]),
  (scl [-60,-99,-38,-22,-16],[159,654]),
  (scl [-60,-94,-38,-22,-16],[159,655]),
  (scl [-51,-47,-45,-30],[159,656]),
  (scl [-51,-27],[159,657]),
  (scl [-49,-25],[159,658]),
  (scl [-51,-105,-29],[159,659]),
  (scl [-119,-47,-22],[160,159,660]),
  (scl [-38,-26],[160,661]),
  (scl [-37,-26],[160,662]),
  (scl [-116,-66,-45,-23,-16],[160,663]),
  (scl [-79,-43,-16],[157,160,664]),
  (scl [-127,-102,-86,-16],[160,665]),
  (scl [-127,-87,-95,-16],[157,666]),
  (scl [-127,-87,-96,-16],[157,668]),
  (scl [-102,-84,-16],[160,669]),
  (scl [-103,-84,-16],[160,670]),
  (scl [-127,-84,-50,-16,28],[157,160,671])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-127,-83,-16],[157,160,672]),
  (scl [-50,-27,-16],[160,674]),
  (scl [-127,-138,-50,-37,-16,148],[160,677]),
  (scl [-96,-50,-45,-28,-16],[157,679]),
  (scl [-87,-50,-22,-16],[160,681]),
  (scl [-86,-50,-22,-16],[157,160,682]),
  (scl [-85,-50,-45,-22],[157,683]),
  (scl [-84,-50,-45,-22],[157,684]),
  (scl [-80,-121,-45,-23,-16],[160,685]),
  (scl [-80,-124,-23,-16],[157,686]),
  (scl [-117,107],[160,687]),
  (scl [-116,-139,-47,-22],[160,159,691]),
  (scl [-116,-172,-154,-42,-16],[160,159,692]),
  (scl [-117,-172,-154,-42,-16],[160,159,693]),
  (scl [-107,-96],[159,694]),
  (scl [-125,-96,-138,-16],[160,159,695]),
  (scl [-122,-96,-16],[160,159,696]),
  (scl [-102,-95],[160,697]),
  (scl [-95,-138,-16,194],[159,698]),
  (scl [-102,-96],[160,699]),
  (scl [-103,-96],[160,700]),
  (scl [-80,-128,-96,130],[160,159,701]),
  (scl [-127,-128,-86,-119,-16],[160,159,702]),
  (scl [-116,-127,-86,-16],[160,159,703]),
  (scl [-86,-118,-16],[160,159,704]),
  (scl [-127,-107,-86,-16],[159,705]),
  (scl [-80,-95],[160,706]),
  (scl [-79,-125,-128,-16],[159,707])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-102,-85,-16],[160,708]),
  (scl [-80,-128,-85,-16,137],[160,159,709]),
  (scl [-80,-152,-139,-140,-16,-123],[159,711]),
  (scl [-104,-84,-140,-16],[160,716]),
  (scl [-102,-86,-140,-16],[160,718]),
  (scl [-80,-85,-154,-22,-16],[160,721]),
  (scl [-80,-154,-153,-26,-16],[160,159,722]),
  (scl [-127,-150,-50,168],[160,723]),
  (scl [-80,-42],[157,160,725]),
  (scl [-79,-105,-22],[157,726]),
  (scl [-128,-22,137],[157,159,727]),
  (scl [-128,-22,138],[157,728]),
  (scl [-79,-128,-40,-22,194],[157,160,159,729]),
  (scl [-128,127],[157,730]),
  (scl [-128,-40,-22,150],[157,159,731]),
  (scl [-128,-89,90],[157,160,733]),
  (scl [-80,-96,-22],[160,735]),
  (scl [-96,-33,-123],[160,736]),
  (scl [-124,-96,-33],[157,160,737]),
  (scl [-80,-96,-28,128],[157,160,738]),
  (scl [-101,-22],[160,739]),
  (scl [-80,-107,-22],[160,159,740]),
  (scl [-80,-116,-22],[159,741]),
  (scl [-80,-127,-137,-40,168],[157,160,742]),
  (scl [-127,-137,-40,149],[160,743]),
  (scl [-140,-23,151],[157,744]),
  (scl [-127,-69,-137,150],[157,745]),
  (scl [-40,-27],[160,159,746])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-40,-26],[160,159,747]),
  (scl [-81,-47,-29],[799,160,748]),
  (scl [-51,-35],[160,749]),
  (scl [-104,-139,-50,-38,-22,-16],[159,751]),
  (scl [-116,-127,-104],[159,756]),
  (scl [-80,-127,-104,-128,130],[159,757]),
  (scl [-127,-119,-137,-50],[157,759]),
  (scl [-107,-95],[159,760]),
  (scl [-21,233,240],[216,856,876,21,1076,586,1085,1194,26,777,920,788]),
  (scl [-22,-50,-128,-16],[792,1194,1010,407,1119,1191,927,1155,2,925]),
  (scl [-138,-148,-128,-16],[1194,927,1077,1078,925,2]),
  (scl [93,-105,-80,238,84,-128,-16],[980,974,1194,1079,1080,971,792,853,852,1153,791,335,1196,928,24,1182]),
  (scl [-138,-50,-128,-16],[1194,1010,1155,1219]),
  (scl [-128,-16,233,240,-242],[822,1217,1124,16,1010,1085,1194,1086,182,259,849,310,1144,184,777,641,788,21,244,1152,1218,17,105,107,23,1221,732,734,1214,922,26,1220]),
  (scl [-105,101,84,92,-140,88,82,83,95,89,238,239,93,-16],[878,971,984,965,791,335,919,974,980,24,673,714,25]),
  (scl [-85,97,101,95,-139,239,-16],[878,1081,984,965,673,717,25]),
  (scl [-50,93,138,233,240,-242,-243],[761,801,764,822,878,1217,16,58,15,1222,846,836,996,1050,791,335,163,125,1124,793,221,244,345,346,20,19,137,134,136,806,23,768,771,1013,1179,732,734,1133,563,564,1081,965,972,984,971,1015,724,985,1223,921,26,1068,1224,24,408,562,25]),
  (scl [28,22,24,29,30,25,31,229,27,26],[777,17]),
  (scl [-51,138,41,44,-16,231,81,-228,240,-242],[822,163,232,242,845,848,313,1091,1139,23,19,105,806,302,771,203,795,1081,420,972,1015,970,297,939,26,286,1226,862,947,902,1206,901,234,8]),
  (scl [138,233,240,-242,-243],[761,801,764,822,878,1217,16,58,15,1222,846,836,996,1050,163,125,1124,1227,21,793,221,244,345,346,1225,20,19,137,134,806,23,771,312,1179,715,719,1081,985,965,984,713,25]),
  (scl [-50,45,41,44,40,231],[345,346,19]),
  (scl [233,240,-242,-243],[822,801,761,1217,16,58,125,15,163,1222,846,996,836,1228,936,1081,771,806,1229,21,848,313,19]),
  (scl [-51,229,237,-16,240],[232,242,845,1091,1139,23,1124,876,935,1076,1089,1074,1075,595,297,586,1085,26,1226,772]),
  (scl [-128,51,229,237,-16],[1010,1085,1194,792,1086,182,259,849,310,1144,184,1226,580,407,1119,1191,1218,1124,927,750,925,23,6,912]),
  (scl [-79,49,232],[764,224,851,20]),
  (scl [-21,34,49,127,232,-16],[764,807,835,226,20]),
  (scl [-80,49,232],[764,802,850,20]),
  (scl [-228,-16,240,-242,-243],[822,764,1230,156,100,130,1231,1232,846,1050,1233,1235,23,1124,856,876,835,1234,20,771,894,431,936,972,26,506])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [232,128,-21,-16,240],[764,846,835,1050,898,876,856,1234,20,771,894,431,936,972,26,506]),
  (scl [-25,150,42,38,34,36,97,-232,41,44,33,37,-21,-16,-233],[822,763,806,163,993,1063,1064,19,904,1048,151,18]),
  (scl [-26,42,38,34,36,-232,41,44,33,37,-21,40,-233],[763,822,806,204,205,1001,18,19,151]),
  (scl [-27,42,38,34,36,-232,41,44,33,37,40,-233],[763,822,806,201,247,1002,18,19,151]),
  (scl [-30,42,38,34,148,36,97,-232,41,44,33,37,-21,-16,-233],[822,763,806,163,992,1065,1066,19,904,1048,151,18]),
  (scl [-31,42,38,34,36,-232,41,44,33,37,-21,40,-233],[763,822,806,208,209,998,18,19,151]),
  (scl [105,128,-21,-16,-233,240],[822,878,1237,898,839,996,766,776,876,856,791,335,163,921,26,969,230,431,949,1017,1028,1082,1150,1170,1172,1181,971,1047,1046,771,782,841,297,576,381,806,1238,1239,1240,1241,1242,1226,145,146,144,19,999,903,1021,1059,550,551,1058,1045,1027,24,408,1025,1026,25]),
  (scl [36,30,39,-231,38,34,29,42,28,22,-232,41,44,33,37,-21,-16,-233],[822,763,151,144,297,777,163,1239,1240,1242,18,17,1048,1064]),
  (scl [-36,-97,-21,-16],[1030,1035,1036,1029,1031,1032,1033,1034,11]),
  (scl [39,-231,138,-92,-232,41,44,33,37,-21,-16,-233],[972,1081,782,771,969,986,932,842,1245,995,1083,503,1021,1244,1014]),
  (scl [-39,-91,-16],[1020,1057,1044]),
  (scl [138,-92,-232,41,44,33,37,-21,-16,-233],[990,1247,1021,999,163,972,1081,842,771,806,1246,19]),
  (scl [128,-21,-16,-233,240],[898,163,776,766,996,839,995,1237,1243,506,969,990,503,1083,986,1245,1247,1021,999,1014,1248,936,1081,842,934,771,782,806,1244,19]),
  (scl [-16,240,-242,-243],[1230,1236,16,856,876,1249,1194,586,1079,1080,26,506]),
  (scl [-128,-21,240],[876,856,1085,1194,586,777,580,26,788,920]),
  (scl [-29,-48,-21],[898,894,936,899,932,986]),
  (scl [240,-242,-243],[763,764,822,761,801,1230,1250,15,905,58,66,84,72,16,856,876,898,1251,776,846,1050,835,20,865,894,606,945,946,956,1102,431,957,18,26,169,170,261,262,652,449,1252,429,1226]),
  (scl [-25,232,-21,-16],[778,203,589,818,1234]),
  (scl [-27,232,-21,-16],[248,310,870,818,1234]),
  (scl [-31,232,-21,-16],[210,264,591,818,1234]),
  (scl [-26,232,-21,-16],[249,871,1134,1234]),
  (scl [49,-22,232,-21,-16,-240],[764,878,822,1201,986,503,971,898,216,791,335,959,1194,835,1234,1076,20,768,770,771,953,1012,1013,952,1018,1019,951,21,857,858,894,1094,1133,1136,1137,1135,25,155,24,975,976,977,978,979,9]),
  (scl [-22,232,-240,-21,-16],[1258,1050,1051,1010,1194,792,1191,1192,1119,928,960,925,1]),
  (scl [-30,232,-21,-16],[795,259,1087,1234,818]),
  (scl [29,30,22,26,31,27,25,28,-16,229],[297,1226]),
  (scl [232,28,-21,-16,229,-240],[764,898,1254,1255,1256,1257,1259,1260,1261,964,1210,1252,20]),
  (scl [-139,-29,-16],[1081,1015,936,972]),
  (scl [-29,-232,-21,-16,-240],[822,898,216,163,182,844,935,1088,836,21,152,1263,771,841,806,19,999,903,1039,1040,1041,1042,1043,10])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-43,22,29,28,-21,-16,229],[297,998,999,1001,1002,903,1064,1066,1226]),
  (scl [44,34,43,-232,-21,-16,-240],[822,807,806,216,163,792,830,1076,19,21,152]),
  (scl [-44,22,29,28,-21,-16,229],[263,832,596,597,598,1261]),
  (scl [22,28,-21,-16,229,-240],[1262,1264,297,1265,1267,1266,203,795,210,248,249,1226]),
  (scl [-34,239,-22,-21,-16],[878,1201,986,768,769,952,1094,1136,1137,874,577,882,25]),
  (scl [44,-22,-232,-21,-16,-240],[822,503,971,216,791,335,792,1076,21,153,154,1269,1266,484,997,999,983,1059,550,551,1060,1061,1062,24]),
  (scl [-22,-232,-240,-21,-16],[1270,827,996,1088,1119,836,1191,1192,287,928,960,925,1]),
  (scl [28,-21,-240,-16,229],[1262,1268,1271]),
  (scl [-139,-28,-21,-16],[862,1081,947,902,1206,809,901,5]),
  (scl [-21,-16,229,-240],[822,878,791,335,216,1272,779,838,886,887,818,289,1088,1089,599,577,995,21,1083,971,506,921,1273,771,1234,1266,153,154,999,1003,1004,1005,1006,1007,1008,1009,903,1067,809,1052,1054,1045,25,24,408]),
  (scl [-51,237,81],[232,242,23]),
  (scl [232,49,237,81],[1235,1233,23]),
  (scl [-28,-242,-243],[761,801,822,878,1253,150,88,15,1274,1124,16,143,1275,125,163,779,838,886,887,1088,599,1276,137,130,21,1229,884,885,888,678,1156,25]),
  (scl [-240,-242,-243],[822,761,801,88,150,15,163,791,335,1274,16,1124,125,143,1275,1277,1232,846,1050,996,836,1276,130,136,21,1154,1229,806,302,768,771,203,795,249,1013,1094,1133,563,564,1081,1263,1261,1113,936,972,1157,1158,1159,1160,680,24]),
  (scl [-242,-243],[1253,1278]),
  (scl [-22,-45,238,-16,-50],[806,771,1263,768,1094,1113,724,1081,936,972,564,563,1133,1013,791,335,1157,1158,1159,680,24]),
  (scl [-232,-16,-80,-50,51,237,-228,-240,-243],[822,878,1154,163,1179,346,345,95,137,135,119,1232,846,996,836,19,806,302,771,203,795,249,1081,1263,965,984,985,297,1280,1226,884,885,1200,25]),
  (scl [-16,-50,237,81,-240,-243],[822,878,244,23,1179,1275,898,16,941,1279,1281,1235,843,1050,599,877,1010,1085,1194,1232,1221,1084,585,774,1152,106,108,922,788,1220,1174,921,25,566,1177,1175,1178,1176,27,1163]),
  (scl [237,81,233,-240,-243],[801,761,822,898,16,1275,21,244,345,346,23,1282,15,43,48,65,1235,266,829,340,964,1050,1140,19,1085,1194,254,283,1092,1208,1209,1226,407,1195,1191,901,1188,7]),
  (scl [-50,49,232],[764,793,221,20]),
  (scl [-22,-47,116,120,242],[940,942,1142,27]),
  (scl [41,-16,232,231,229,120,233,242],[764,163,827,599,1284,21,220,848,313,863,1091,1139,20,19,940,806,302,1138,771,203,1263,297,1285,1226,328,1128,27]),
  (scl [81,233,-240,-243],[822,801,761,1279,898,941,16,1283,104,123,133,55,15,1286,804,824,270,830,836,838,311,918,823,996,844,641,1134,777,261,21,17,1218]),
  (scl [-86,120,-16,117,-128,116,242],[1194,1177,1175,27]),
  (scl [-87,-16,-128,-81],[1194,1124,1070,1071,1047,895,896,4]),
  (scl [86,87,85,84,90,-16,101,97,-128,96,95,-21,-240],[878,822,1194,959,1085,1049,971,792,853,852,1153,576,1274,843,877,983,566,24,25,149]),
  (scl [-16,-51,-81,-240],[1124,1076,1194,1085,777,788,920,921,847,959,880,879,293,937,1049,971,299,1289,1290,981,922,923,925,926,924,1]),
  (scl [233,-240,-243],[822,761,801,1287,872,1124,21,848,313,1091,1139,935,1076,1089,786,1085,1194,259,264,849,959,1291,15,1120,340,65,78,19,283,1226,1195,1191,1192,901,1101,3])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-51,-16,-233,-240],[822,232,242,1291,23,898,139,16]),
  (scl [21,-240,-243],[761,801,822,1292,87,15,1293,16,1124,101,129,139,1276,1232,1050]),
  (scl [-233,-240,-243],[764,822,761,801,87,15,791,335,1293,1294,898,1274,580,148,147,1194,835,1050,20,1234,894,1252,768,771,953,1012,1013,936,938,972,955,1133,564,1273,1113,982,983,24,975,976,977,978,979,9]),
  (scl [-240,-243],[1292,1295]),
  (scl [-21,-16,-233,240],[1251,1249]),
  (scl [-139,-87,29,239,-16],[878,973,408,1081,561,562,965,984,985,25]),
  (scl [-79,45,231,41,44,-16],[163,228,1146,19]),
  (scl [45,231,41,44,237,81,-16],[163,1299,23,808,1053,19,1000]),
  (scl [-85,101,-139,239,-16],[1081,676,714,1224]),
  (scl [-105,-22,237,81,242],[941,866,906,1190,23,1202,1203,1163,27]),
  (scl [-84,105,-140,-16,240],[1150,1151,1184,26]),
  (scl [29,92,28,-45,238,239,237,229,81,-16,-243],[806,771,1081,564,563,768,1133,1094,1013,249,795,203,758,302,941,791,335,1296,1279,1298,1261,985,1301,1302,1113,1303,680,24,1068,1177,1185,26,811,813,814,27]),
  (scl [-103,-139,120,242],[1081,811,812,813,814,27]),
  (scl [-104,84,97,-28,91,83,89,-139,238,239,128,237,81,-16],[878,1263,1081,985,1301,936,972,1298,984,965,564,563,791,335,325,1068,23,24,1179,1200,719,25]),
  (scl [105,103,-28,91,83,89,-139,238,239,128,237,81,-16,240],[878,1263,1081,985,1301,936,972,1298,984,965,564,563,791,335,921,1303,1306,26,1170,1172,732,1185,25,23,24,720]),
  (scl [103,-28,240,91,83,89,-139,238,239,128,237,81,-16],[1307,861,860,23]),
  (scl [128,-16,-233,-243],[822,1296,1297,1124,941,16,141,101,1279,846,1050,996,836,1276,137,127,115,1300,806,768,771,1013,1094,1133,1081,1263,1113,936,972,1304,1305,1308]),
  (scl [-16,-233,-243],[822,1296,1297,16,101,141,1309,1231,1232]),
  (scl [40,81,44,-128,237,231],[1194,959,268,830,786,1229,19,750,891,23]),
  (scl [-128,237,231,229,16,240],[1010,1085,1194,1251,182,259,264,849,310,1144,1120,1124,1311,283,1226,1195,1191,1192,901,7,13,1204,1193,23]),
  (scl [237,231,230,229,232,16,240],[764,763,905,1312,776,846,1050,1276,1124,856,876,835,20,865,894,606,1252,945,946,956,1102,431,957,18,26,169,170,261,262,652,429,449,1226]),
  (scl [-233,-243],[801,761,822,764,763,1296,1310,15,905,85,64,72,76,1313,141,16,856,876,898,1251,1076,580,835,776,1050,20,865,894,606,1252,945,946,956,1102,431,957,18,26,169,170,261,262,652,429,449,1226]),
  (scl [-226,-243],[822,1296,1314,1217,1124,941,16,1279,50,57,1275,1276,21,1050,244,1085,1194,23,777,732,734,788,1214,26,866,906,907,908,27]),
  (scl [-128,-80,-243],[734,732,1296,1314,1217,1124,941,1279,1085,1194,777,788,1214,26,866,906,907,908,27]),
  (scl [-45,-105,28,237,-243],[761,801,822,878,1279,1296,1314,1217,1124,1302,919,1275,21,816,16,244,23,1316,1050,1276,137,1179,1315,15,1154,806,302,768,771,203,795,249,1013,1094,1133,563,564,1081,1261,1113,936,965,972,984,985,93,724,1223,713,715,25]),
  (scl [-25,230,34,33,37,36,35,-16],[763,794,1064,18,1057]),
  (scl [-31,230,34,33,37,36,35],[763,208,250,18]),
  (scl [-26,230,34,33,37,-80,36,35,-16],[763,1143,18,904,1057,1187])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-105,28,237,-243],[761,801,822,763,1296,1314,1217,1124,1275,21,244,23,1316,1050,1276,1315,15,846,836,996,766,776,1154,754,753,16,1279,816,1302,1317,1016,1300,89,110,1318,1319,1320,1261,206,1066,18,1057]),
  (scl [-30,230,33,37,36,35,-16],[763,206,795,1066,18,1057]),
  (scl [34,22,230,229,29,28,33,37,-80,27,36,35,-16],[1322,1318,1319,1320,1261]),
  (scl [22,230,229,29,28,33,37,-80,27,36,35,-16],[1322,1323,203,210,249,1261]),
  (scl [-38,-22,-104,-50,-16],[782,1212]),
  (scl [-231,28,237,-243],[761,801,822,763,1315,15,1296,1314,1217,1124,1275,21,244,23,734,732,1321,26,1068,817,1316,1050,1276,766,776,1154,754,753,791,335,16,117,89,110,1324,503,1280,1157,971,1016,724,1325,18,904,1022,1023,1024,1056,1057,551,24,1186]),
  (scl [28,237,-243],[761,801,822,878,1296,1314,1217,16,1124,1275,21,244,23,1316,1050,1276,137,1315,15,846,836,996,734,732,1179,1154,791,335,163,1321,921,26,817,1068,1326,1229,806,302,768,771,203,795,249,1013,1094,1133,563,564,1081,1298,1113,1212,936,965,972,984,985,1303,1261,1301,93,24,719,715,25]),
  (scl [237,-243],[761,801,878,822,763,1315,15,1296,1314,1217,1124,16,1275,21,244,753,754,23,1179,1316,776,846,1050,766,996,836,1276,137,1327,886,887,884,885,1200,25,948,950,678,782,1300,110,18,1057,1044,1045]),
  (scl [-28,-50,-243],[761,801,822,878,1328,1315,15,163,1296,1314,1217,16,779,838,886,887,884,885,888,1088,599,1284,137,116,1229,678,1156,25]),
  (scl [-45,238,229,28,-50,-16],[1154,806,302,1280,771,203,795,249,1263,1261]),
  (scl [127,45,231,-50,-16],[163,1194,836,996,1229]),
  (scl [-232,-50,-243],[761,801,822,1329,1315,15,1154,1328,1296,1314,1217,16,92,116,131,1330,1331,818,844,846,1134,259,264,849,1218,1261]),
  (scl [-98,-128,-243],[761,801,1194,1315,15,1296,919,566,1068,1069,1147,26]),
  (scl [-96,-50,-243],[761,801,822,1328,1296,1314,1217,16,1315,15,1154,1332,1284,589,1050,1218,871,964,591,1087,1329,297,1226,102,1194,1221,922,792,853,852,1152,599,1084,1051,917,791,335,1196,1049,1124,941,1279,673,1167,1149,1163,24,1176,1288]),
  (scl [-95,-50,-243],[761,801,822,1328,1296,1314,1217,16,1315,15,1154,1332,1284,589,1050,1218,871,964,591,1087,1329,297,1226,102,1194,1221,922,792,853,852,1152,599,1084,1051,917,791,335,1196,1049,1124,941,1279,676,1216,1148,1163,24,1176,1288]),
  (scl [-50,-243],[761,801,822,878,1328,1315,15,1296,1314,1217,1124,941,16,1279,1154,1329,1332,1284,843,871,964,1050,589,1087,591,599,297,877,1194,1218,585,1226,103,1333,1334,1335,25,921,866,906,907,908,27]),
  (scl [-105,-243],[761,801,764,822,1315,15,1296,1314,1217,1336,21,641,1194,996,1050,776,836,767,752,1211,1139,1091,863,313,848,220,1328,163,1124,941,16,1279,286,866,906,1141,27,940,20,92,112,116,1322,19,806,302,768,203,1129,1261]),
  (scl [-139,-243],[761,801,1337,1314,1336,21,845,1315,15,1296,1081,420,936,972,970,26,939]),
  (scl [-29,101,239,-243],[878,1337,921,1314,1336,21,880,879,930,931,929,25]),
  (scl [101,239,-243],[761,801,822,764,878,1279,1296,1314,1217,1124,941,1336,21,863,641,1194,1050,220,1328,16,1315,15,996,836,848,163,313,1338,771,806,19,116,20,1285,1211,752,776,767,111,1319,1318,1322,90,1337,921,1139,1091,880,879,1339,1261,886,887,257,25]),
  (scl [-243],[801,761,763,822,1296,1314,1217,16,1315,15,163,1328,1336,21,848,313,1211,752,641,1194,767,836,776,996,1338,771,782,806,19,111,18,1057,1044,1045,122,1340]),
  (scl [-101,-28,-51,-16],[822,779,1089,1124,1275,941,16,1088,1128,328,838,863,313,848,163,678,915,19,27,124]),
  (scl [-28,97,-51,-16],[878,822,880,879,313,848,163,779,838,886,887,257,1088,1089,16,1124,941,1275,1342,25,142,132,122,138,19,806,771,1081,103,1286,936,1227]),
  (scl [-237,-228,-239,-51,-16],[822,313,848,163,142,132,103,122,138,1217,1124,641,941,1194,836,996,1286,19,1227,806,936,771,1081]),
  (scl [-81,-51,-16],[1124,1291,1251,1076]),
  (scl [-139,240,97,-51,-16],[878,1345,1275,898,16,1344,880,879,845,1081,420,1263,936,965,972,984,970,985,939,25,26,919]),
  (scl [139,97,-51,-16],[822,764,878,1343,1345,898,641,1194,996,1050,776,836,767,1275,16,1344,941,752,1211,1139,1091,880,879,863,313,848,220,163,771,806,19,116,124,90,111,20,1322,1318,1319,1285,1261,930,931,929,933,25]),
  (scl [-240,-51,-16],[822,1345,898,641,836,16,1275,941,1293,143,104,123,133,1286])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-117,-139,-51,-16],[764,822,1348,1346,921,286,1073,820,1263,1011,957,1345,898,641,1194,1050,16,1275,1139,1091,220,940,1129,20,1261,92]),
  (scl [-139,-51,-16],[822,1348,1345,898,641,1194,996,836,16,1275,941,863,1081,1346,936,921,866,906,1349,27,124,1227]),
  (scl [-51,-16],[822,764,163,220,848,313,863,1345,898,941,1275,16,641,1194,836,1050,996,1350,771,1347,806,921,19,866,906,116,124,20,27,940]),
  (scl [-231,49,-228,-237,51],[822,116,121,1284,21]),
  (scl [-97,-117,-228,-237,139,-16],[822,764,763,940,771,806,782,1351,791,921,459,907,1194,767,776,1050,1352,1331,21,126,96,114,20,226,865,606,944,892,893,377,301,334,859,18,1261,1057,1043,1166]),
  (scl [-105,-154,31,25,30,239,229,29,-42,97,95,96,-16],[878,1044,1045,334,301,919,980,859,1261,1037,1038,25]),
  (scl [-22,-154,239,-48,97,95,96],[878,1044,1045,426,1037,1038,25]),
  (scl [49,232,-117,-228,-237,139,-16],[764,822,763,1353,1163,1216,1167,940,811,782,771,1351,959,1284,20,1194,767,21,226,865,606,899,776,139,96,114,138,301,334,18,1322,1318,1319,1057,1354,1355,1261,859,1027,1068,26]),
  (scl [-49,97,-107,-228,-237,-16],[878,822,1216,1167,1351,843,870,871,964,1050,589,1087,591,599,877,1085,1194,585,1178,566,25,103,138,1261,21,1218]),
  (scl [-117,-228,-237,139,-16],[822,771,806,1351,1163,1353,1357,959,1356,126,21,1352,1331]),
  (scl [-232,-50,-228,-237,45,-16],[822,1154,92,116,1331,818,844,846,1134,779,259,264,849,1218,1261]),
  (scl [-96,238,93,82,88,84,92,91,83,86,89,-127,-16],[791,335,673,1149,24]),
  (scl [-95,238,93,82,88,84,92,91,83,86,89,-127,-16],[791,335,676,1148,24]),
  (scl [-105,116,120,242,117],[866,906,27]),
  (scl [-50,-118,97,-228,-237,45,-16],[822,878,1177,791,335,1154,1359,1131,1284,843,871,964,1050,589,1087,591,1051,599,877,1085,1194,792,1196,1221,917,1084,585,1049,1152,1261,566,852,853,922,102,103,1360,1361,25]),
  (scl [-127,239,229,240,-118,105,-16],[878,1177,815,921,818,844,846,959,1134,592,566,779,259,264,849,310,358,877,843,599,1261,26,585,1191,1192,1119,1173,928,25,925,1171,12]),
  (scl [-95,49,232],[764,855,858,20]),
  (scl [-47,44,41,231,45,40],[199,271,19]),
  (scl [-118,105,-228,-237,139,-16],[822,764,763,921,771,806,782,1351,163,1177,1363,21,139,126,96,114,121,138,1364,1194,767,836,776,1050,996,1365,1366,20,803,226,857,865,606,899,341,301,334,18,1322,1319,1057,1355,859,1261]),
  (scl [128,-119,97,-228,-237,139,-16],[822,764,763,771,806,782,1351,163,776,846,1050,766,996,836,1352,1366,1229,21,126,96,114,138,1365,20,226,857,865,606,899,900,301,334,1093,18,1322,1318,1319,862,17,1057,1355]),
  (scl [-233,123,98,121,-128,124,97,116,120,242,-228,-237,-16],[822,878,1341,1085,792,827,585,1194,959,843,1010,775,1144,310,849,259,182,1086,877,96,138,1261,1191,1192,1119,1285,928,800,925,1125,12,1171,25,1168,1169,28]),
  (scl [116,120,242,-228,-237,139,-16],[822,878,1358,1351,791,335,1362,921,1367,27,689,1368,877,1010,1085,1194,792,1086,1196,1288,690,182,259,849,310,1144,959,1079,1080,1153,566,688,827,852,853,843,971,585,1369,21,1215,1218,1152,926,1261,102,103,1360,1361,25]),
  (scl [-50,97,86,-128,-228,-237,-16],[822,878,1085,792,827,585,1194,566,1079,1080,971,959,843,853,852,1153,1010,1144,310,849,259,182,791,335,1196,1086,877,1218,1221,1152,1261,922,102,103,1360,1361,25]),
  (scl [-128,-116,-228,-237,-16],[822,878,814,1351,877,1085,1194,792,959,908,1176,1213,827,843,921,566,585,1371,21,139,138,26,1170,1172,25]),
  (scl [-94,28,230,229,232,231,41,44,33,49,37,-16],[764,763,777,163,931,965,297,1081,771,782,806,1366,20,226,865,606,301,334,18,1322,1318,1319,17,1057,1037]),
  (scl [-99,28,230,229,232,231,41,44,33,49,37,-16],[764,763,777,163,930,984,297,1081,771,782,806,1366,20,226,865,606,301,334,18,1322,1318,1319,17,1057,1038]),
  (scl [34,-98,28,97,230,229,232,231,41,44,33,49,37,-16],[764,163,806,1366,20,226,865,606,899,426,301,334,1322,1318,1319,1261]),
  (scl [-98,28,-116,97,230,229,232,231,41,44,33,49,37,-16],[764,1375,771,203,795,210,248,249,1263,1261,426,1164,20])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-139,-101,-16],[1081,1263,985]),
  (scl [-101,28,230,229,232,231,41,44,33,49,37,-16],[764,777,163,1201,1377,771,933,806,297,1366,20,226,865,606,301,334,1322,1318,1319,17]),
  (scl [-98,28,97,120,230,229,232,242,231,41,44,33,49,37,-16],[764,1375,1376,771,203,795,210,248,249,1263,1261,426,1285,20]),
  (scl [-96,232,49],[764,854,857,20]),
  (scl [-94,-16,231,230,229,232,128],[846,836,996,766,1050,776,887,1373]),
  (scl [-99,-16,231,230,229,232,128],[846,836,996,766,1050,776,886,1374]),
  (scl [-139,-86,105,120,-16,242,240],[1068,1081,1305,1185,26]),
  (scl [97,-48,-233,128,-228,-237,101],[822,761,801,878,763,606,865,51,15,226,126,96,114,121,1382,1381,139,1297,1124,941,846,836,996,766,1050,1380,1365,138,140,776,25,919,1379,859,1068,1383,771,782,1370,18,814,1027,26]),
  (scl [-48,-233,128,-228,-237,101],[822,761,801,763,51,15,139,1297,1124,941,766,114,96,140,776,803,226,865,606,1055,301,334,1322,1384,921,944,1130,893,377,1261,1263,771,782,1370,18,1057,1165,1043]),
  (scl [-139,28,-233,-228,-237],[822,761,801,764,51,15,139,1297,1124,941,791,246,96,126,140,957,1011,1072,1073,1263,1377,1194,820,864,1094,297,1385,251,1143,1226,20,1285,1164]),
  (scl [28,-233,-228,-237],[822,761,801,764,51,15,139,1297,1124,941,163,121,114,96,126,140,1386,771,1370,806,1372,776,846,1050,766,996,836,1366,1378,20,1385]),
  (scl [139,-233,-228,-237],[822,761,801,764,763,51,15,1387,838,599,779,1088,289,139,1297,1124,941,163,121,114,126,140,771,782,1370,806,814,1366,20,226,865,606,859,18,980,1068,1027,26]),
  (scl [-233,-228,-237],[764,761,801,822,51,139,140,126,121,15,1297,163,1124,941,1387,779,838,862,1085,1088,599,1388,1377,1385,20,940,805,1366,883,834,1145,27]),
  (scl [-28,-16,-228,-237],[822,878,1389,1351,21,838,886,887,884,885,888,599,1284,132,1359,678,1156,25]),
  (scl [-232,-16,-228,-237],[822,1390,1389,1351,21,92,131,1359,1330]),
  (scl [-16,-228,-237],[822,1389,791,1351,21,872,1154,941,1390,1391,1284,871,964,1050,589,1087,591,864,1372,1218,1261,1073,105,1370]),
  (scl [-49,28,21,231,229,16,233],[266,964,1050,1140,829,340,1010,1194,259,264,310,1144,641,21,1229,283,1226,1195,1191,1192,901,1188,7]),
  (scl [-24,67,66,235,71],[796,889,170,283,1114,1115,918,943,22]),
  (scl [-25,-47,231],[203,832,833,311,806,1366]),
  (scl [-31,36,35,37,230],[210,260,1319]),
  (scl [-30,-47,-51,231],[254,263,824,1138,1366]),
  (scl [-101,-29],[934,932,936]),
  (scl [28,21,235,231,230,229,232,239,242,16,233],[764,878,1124,941,905,1393,959,1284,1365,1380,1194,21,776,220,848,863,1091,1139,1211,752,916,20,874,1285,940,1362,921,1394,1395,1396,1397,1226,930,931,929,25,1398]),
  (scl [-228,-237],[764,822,761,801,1389,1392,15,56,55,54,46,32,36,40,53,1217,1124,941,1399,1085,1050,1284,21,220,863,328,1128,20,27,940]),
  (scl [-226,-28,-237],[822,764,763,1341,1400,16,216,779,1089,21,828,800,1085,1050,1116,898,80,69,20,865,894,606,945,956,947,1273,905,1102,946,18,765,897,470,1125,830,966,967,968,28]),
  (scl [-28,-237],[801,761,822,1400,16,216,779,1085,818,1089,1050,21,1401,15,1273,1297,1274,771,147,1234]),
  (scl [-16,-237],[822,764,1402,1400,16,898,216,1351,293,21,580,1297,1194,835,1274,1050,147,148,20,1380,1234,894,1252,576,771,953,1012,955,954,936,938,972,982,564,1113,983,24,975,976,977,978,979,9]),
  (scl [49,-237],[761,801,764,763,878,822,1403,905,15,1402,1400,16,898,876,856,216,959,1121,1194,835,773,1076,21,61,80,69,20,1380,1365,865,894,606,1252,945,956,965,984,985,1102,946,1396,431,986,18,169,170,261,262,652,1226,426,449,25,26,86])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-40,-237],[1341,1400,16,1404,1050,1403,829,1123,1194,1010,1116,961,1118,962,963,28]),
  (scl [-122,-237],[822,761,801,796,889,1404,1050,964,1400,16,616,1251,1403,15,266,829,787,340,1405,1366,59,617,1140,1402,1010,259,264,905,1194,580,916,275,874,77,1394,1226,1191,943,897,918,1095,1096,22]),
  (scl [-121,-237],[822,761,801,796,889,1404,1050,964,1400,16,616,1251,1403,15,266,829,787,340,1405,1366,59,617,1140,1402,1010,259,264,905,1194,580,916,275,874,77,1394,1226,1191,943,897,918,1099,1100,22]),
  (scl [-123,-237],[822,761,801,796,889,1404,1050,964,1400,16,616,1251,1403,15,266,829,787,340,1405,1366,59,617,1140,1402,1010,259,264,905,1194,580,916,275,874,77,1394,1226,1191,943,897,918,1098,1097,22]),
  (scl [-237],[801,761,822,1341,796,889,1400,16,1116,1402,1403,15,905,1404,266,964,1050,616,617,1140,829,340,275,1010,1194,1251,787,1123,897,874,259,264,580,918,916,1405,943,1366,59,77,1394,1226,1191,1406,1407,1408,28,609,610,22]),
  (scl [-49,-231,137,24,-226,-21],[822,964,1050,616,617,1140,1010,1085,1251,1191,259,264,59,1226]),
  (scl [69,67,66,235,16,-124,-21],[761,801,796,889,822,764,763,905,1394,994,780,769,873,898,1127,918,804,827,15,216,789,943,22,783,867,610,19,1410,959,1121,1194,835,773,1076,21,67,73,20,865,606,18]),
  (scl [-231,137,39,24,38,34,33,-226,-21],[822,764,763,216,1410,959,1121,1194,835,773,1076,21,67,73,20,865,606,18]),
  (scl [67,66,235,16,-124,-21],[761,801,763,822,764,878,898,1127,918,804,827,905,15,876,856,216,873,769,780,994,1394,1411,868,991,609,1412,19,826,913,1118,18,818,1010,1089,835,1050,21,71,68,70,20,1380,1365,894,1252,945,965,984,985,431,986,26,25,919]),
  (scl [-98,29,229,240,24,26,31,27,-34,-21],[795,203,876,856,919,952,26,1226,949]),
  (scl [-102,29,229,30,25,24,26,31,27,-21],[949,1082,1226]),
  (scl [-22,101,98,239,-38,96,-21],[878,986,1109,1110,577,25]),
  (scl [101,98,29,229,239,-38,30,25,24,96,26,31,27,-21],[878,986,1416,1226,886,887,577,25]),
  (scl [29,229,239,240,24,96,26,31,27,-34,-21],[768,1094,795,203,1414,1417,950,1201,1226]),
  (scl [-67,16,-124,-21],[761,801,764,822,878,905,15,898,876,856,216,797,874,835,807,275,301,303,848,334,882,989,946,21,894,20,83,82,60,1418,930,931,1017,1398,577,26,986,919,25]),
  (scl [-29,239,240,-21],[878,876,856,930,931,1017,1108,1398,577,26,986,919,25]),
  (scl [-25,231,43,45,42],[832,833,311,19]),
  (scl [-30,231,43,45,42],[254,263,824,19]),
  (scl [33,230,231,37,43,35,45,38,34,42],[763,918,804,827,19,336,913,18]),
  (scl [-94,-33,30,25,29,229,24],[261,652,260,887,1103,1226]),
  (scl [-99,-33,30,25,29,229,24],[261,652,260,886,1104,1226]),
  (scl [-101,-33,30,25,29,229,24,71],[261,652,260,1107,1201,1226]),
  (scl [-232,24,-66,16,-124,-21],[761,801,822,878,916,580,1194,776,216,21,890,327,1419,994,780,769,873,905,15,876,856,73,83,82,60,68,1420,1421,1422,1423,260,652,261,1424,1415,26,1425,577,1426,1199,986,25,919]),
  (scl [232,-66,16,-124,-21],[761,801,764,763,822,878,916,580,1194,1050,776,835,216,21,327,1419,780,769,15,898,876,856,20,1380,1365,894,606,1252,945,956,965,984,985,968,431,986,830,897,18,71,70,26,25,919]),
  (scl [-66,16,-124,-21],[761,801,822,1419,994,780,769,873,15,216,327,890,916,21,580,1194,776,1428,73,68,1427,1423,170]),
  (scl [233,16,-124,-21],[761,801,822,898,1429,1127,918,804,827,1419,1413,994,873,15,216,1217,21,77,313,1089,19,1118]),
  (scl [-37,16,-124,-21],[822,761,801,15,1419,1429,1413,1430,74,898,1127,918,804,827,994,873,776,1118,790,19]),
  (scl [16,-124,-21],[801,761,764,822,878,898,876,856,15,1419,873,769,780,994,1429,1127,1413,1430,79,74,1431,818,1010,835,1050,20,1380,1365,267,865,894,1252,1423,945,965,984,985,71,70,431,986,25,26,919])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-124,-21],[822,764,898,216,1432,1351,293,1126,21,580,921,1297,1194,835,969,1274,1050,971,147,148,1380,1234,20,576,768,771,953,1012,894,1133,1273,563,564,982,983,24,975,976,977,978,979,9]),
  (scl [-16,-21],[822,764,898,216,1351,293,21,580,1297,1194,835,1274,1050,147,148,1380,1234,20,576,768,771,953,1012,894,1252,1094,1133,1273,563,564,936,972,982,1113,983,24,975,976,977,978,979,9]),
  (scl [-240,232,128,-21],[761,801,764,822,878,1341,1434,905,898,846,835,1050,20,894,946,807,806,1252,985,986,945,957,1102,984,965,865,267,1365,1380,216,1076,21,1121,776,15,1433,1116,75,71,86,63,1421,1422,1423,25,765,170,261,897,652,426,1125,830,1226,966,967,947,28,470]),
  (scl [232,128,-21],[761,801,764,878,822,763,216,1076,21,846,835,1050,776,1434,905,15,898,876,856,20,1380,1365,865,894,606,1252,945,956,965,984,985,1102,946,431,957,986,1435,26,919,429,449,25,777,62,70,18,169,170,261,262,652,17]),
  (scl [-33,-102,128,-21],[822,761,801,1434,15,216,1076,21,1436,83,82,1420,60,169,170,260,261,262,652,1415]),
  (scl [-31,33,34,128,-21],[822,761,801,807,874,780,806,216,1076,21,1434,15,1436,73,68,776,209,998,1423]),
  (scl [-26,33,38,42,34,231,230,37],[806,205,1001,1423]),
  (scl [-27,33,34,128,-21],[918,804,827,807,874,780,1436,216,1076,21,776,200,831,1240]),
  (scl [-25,70,34,128,-21],[822,761,801,796,889,807,874,806,216,1076,21,1434,15,1436,73,79,905,833,1421,943,783,890,991,22]),
  (scl [-30,70,34,128,-21],[822,761,801,796,889,807,874,806,216,1076,21,1434,15,1436,73,79,905,254,1422,943,783,890,991,22]),
  (scl [-102,34,128,-21],[822,761,801,807,874,780,806,1434,15,216,1076,21,1436,83,82,1420,73,68,60,79,776,905,949,1082,1437,918,804,827,1438,1439,1440,1441,1442,1226,283,1394,19,890]),
  (scl [40,70,34,128,-21],[822,761,801,796,889,804,827,807,874,806,216,1076,21,1434,15,1436,73,79,905,943,19,783,890,991,22]),
  (scl [33,34,128,-21],[822,761,801,807,874,780,806,216,1076,21,1434,15,1436,73,68,776,918,1444,789,826,991,1423]),
  (scl [34,128,-21],[822,761,801,878,1434,15,216,1076,21,1436,83,82,1420,60,905,876,856,1443,26,919,1445,169,170,260,261,262,652,1425,1426,577,1424,986,25,1105,1106,1226]),
  (scl [128,-21],[761,801,822,1341,1434,15,1433,1116,898,216,1076,21,1436,81,60,83,82,1420,1446,768,769,210,248,249,953,1012,1013,1094,1133,874,1113,1117,882,990,1418,988,1122,875,603,840,1111,986,983,24,987,1112,28]),
  (scl [-24,-21],[761,801,822,1434,1447,1194,580,916,905,787,1090,797,784,1010,1120,790,1251,786,15,283,1394,19,77]),
  (scl [-121,40,-21],[822,761,801,796,889,1434,15,1448,1447,1194,959,790,784,786,905,787,1090,1010,1120,19,1410,1251,77,943,958,918,580,916,797,1099,1100,22]),
  (scl [-122,40,-21],[822,761,801,796,889,1434,15,1448,1447,1194,959,790,784,786,905,787,1090,1010,1120,19,1410,1251,77,943,958,918,580,916,797,1095,1096,22]),
  (scl [40,-21],[761,801,822,1341,796,889,1448,1434,905,1447,1194,958,918,580,916,1010,1120,1123,787,1090,797,784,959,790,1251,786,15,1433,1116,943,19,77,1410,1449,1450,28,1098,1097,22]),
  (scl [-21],[1341,1116,1433,1434,1447,1010,1194,1120,1123,1451,961,962,963,28]),
  (scl [228],[1452,16]),
  (scl [-81],[1452,1124]),
  (scl [-120],[1454,941]),
  (scl [-51],[1454,1409,1275]),
  (scl [-80,-137,-49,-40,-226],[1453,822,1455,789,1050,1194,1207,1205,1085,777,788,964,1209,1208,1092,283,833,254,732,734,750,1214,1204,1215,7,1192,1226,33,34,26,906,907,908,27]),
  (scl [-233,-128,16],[761,801,1453,822,1409,15,52,38,31,1312]),
  (scl [-49,-40,16],[761,801,1456,1409,1454,1453,822,1455,1209,1208,1092,283,833,254,15,964,1050,1085,1194,777,788,1458,21,244,23,732,734,1214,1457,1191,1226,33,34,26,866,906,907,908,27]),
  (scl [-40,16,42],[761,801,1454,1409,1453,822,15,789,798,258,272,825,914,869,339,1000,1459,959,1276,1194,37,35,776,1423])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-69,43,231,40,42],[255,869,830,19]),
  (scl [41,45,-50,231,40],[827,1229]),
  (scl [-22,101,99,94,-50,239,242],[1454,1409,878,244,23,1179,1302,837,1197,921,25]),
  (scl [29,-33,30,25,24,31,-50,229,239,242,128,71],[1454,1409,878,652,261,244,23,1179,1424,1425,1426,1463,1226,884,885,1200,25]),
  (scl [-29,-50,240],[1454,1409,244,23,734,732,816,817,26]),
  (scl [-33,29,24,31,-50,229,239,242,128,71],[169,262,1464]),
  (scl [49,71,67],[761,801,1453,822,1456,1409,1454,796,889,873,791,1460,943,15,959,1276,1194,45,44,48,37,35,49,47,30,776,21,244,345,753,754,23,1396,881,1394,1461,1465,1466,918,804,22,1462,256]),
  (scl [71,67],[801,761,1456,1453,822,1454,1409,873,791,15,1460,1467,964,1050,1140,829,1010,1085,1194,1458,1311,259,264,310,1144,777,21,39,41,42,29,788,244,23,881,732,734,1214,1394,26,1226,1302]),
  (scl [229,-233,-71],[1456,1453,822,1454,1409,1455,905,335,1232,846,1050,996,836,1276,129,115,130,127,128,1300,806,302,758,768,771,203,795,249,1013,1094,1133,1081,1263,1305,1377,563,564,1301,1298,1113,936,972,297,1308,1226,1302,951,1383,1303,24]),
  (scl [-136,125,126,-79,-128],[1341,1194,909,910,911,755,28]),
  (scl [86,96,97,93,92,91,101,83,89,-128,94,239,238,-16],[878,792,853,852,1194,877,566,25,667,1361]),
  (scl [-86,105,103,-127,240,-16],[1068,1147,26]),
  (scl [105,103,93,125,126,92,91,101,89,-33,-128,94,240,239,238,242,-16],[1341,1455,917,1194,921,1472,1471,1167,1169,1172,1198,1163,1199,26,28,815,1213,690,27]),
  (scl [-105,-127,242],[1455,866,906,907,908,27]),
  (scl [50,-71],[1456,1453,822,1409,1454,905,335,21,1469,100,97,98,91,99,1276,843,1050,1051,599,1085,1194,1196,917,585,1084,1049,750,23,675,1180,1470,923,1474,921,1473,1069,1173,1471]),
  (scl [105,-128,-71],[1456,1454,1409,1453,822,1455,1475,244,23,1085,777,788,1174,1194,1214,905,792,827,585,1079,1080,971,959,843,1221,922,1153,335,1196,1232,734,732,921,26,106,108,109,1471,1178,1176,1163,1288]),
  (scl [-128,-71],[1454,1456,1409,1453,822,1475,244,23,905,1085,1194,1232,1221,1152,922,1476,1220,1474,107]),
  (scl [-105,-229,-71],[822,1453,1409,1454,878,1475,1477,1050,1276,95,1465,846,905,89,1331,806,768,1094,1113,724,771,1081,936,972,984,965,564,563,1377,1133,1013,94,93,244,23,1179,919,1223,713,715,25]),
  (scl [-229,-71],[1409,1454,1453,822,878,1477,1050,1276,846,1475,244,23,734,732,1179,905,335,95,93,89,94,1465,1331,806,768,771,1013,1094,1133,1081,1377,563,564,1301,1298,1113,936,965,984,972,724,1478,921,26,1068,24,719,715,25]),
  (scl [-98,238,-71],[1409,1454,1453,822,1479,1477,1050,1276,905,766,846,776,1475,244,23,1154,754,753,837,884,1330,1331,119,110,1465,1324]),
  (scl [-45,238,-71],[1454,1409,1341,1479,1475,244,23,905,806,1330,771,862,1081,710,1162,1161,1206,810,947,712,1183,28]),
  (scl [-101,45,-71],[822,1453,1409,1454,763,1477,1050,1276,846,1475,905,1331,110,1016,766,776,754,753,1377,782,18,1057,1044,1045]),
  (scl [-99,-154,-231,-71],[822,1453,1409,1454,1475,1477,1050,1276,119,1465,110,1479,905,766,776,244,23,1154,754,753,886,1038,1324]),
  (scl [94,99,238,97,-71],[822,1453,1409,1454,878,1481,1482,1475,1477,1050,1276,846,905,1331,119,1465,110,118,120,1480,1479,766,776,244,23,1179,1154,754,753,25,1463,1200,1324]),
  (scl [-154,238,97,-71],[822,1453,1409,1454,1475,1477,1050,1276,846,905,1481,1331,119,1465,110,1479,766,776,244,23,1154,754,753,1483,1484,887,1037,1324]),
  (scl [238,105,-71],[1453,822,763,1454,1409,921,1479,1477,1050,1276,905,766,846,776,1475,244,23,734,732,1154,754,753,1481,1016,1331,119,118,110,1465,26,1485,1057,18,781,782,1212,1113,1132,1133,1324,724,1306]),
  (scl [105,-71],[1409,1454,1453,822,1341,1479,1477,1050,1276,905,766,846,776,1475,244,23,734,732,1154,754,753,1486,135,113,117,1465,26,1331,806,768,771,1094,1081,710,1212,810,1324,862,947,1162,1161,1206,1183,712,28]),
  (scl [-242,-71],[1409,1454,1453,822,1477,1050,1276,846,1475,905,120,136,1331,1481])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [-71],[1454,1409,1453,822,905,1475,244,753,754,1154,23,1477,776,846,1050,766,1276,1479,1487,816,290,1488,1302,1324,110,113,1331,1481]),
  (scl [67],[1489,1468]),
  (scl [42],[1490,874]),
  (scl [-79],[1491,891]),
  (scl [-80],[1491,1189]),
  ([],[1493,1492,1454,1409,23])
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
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L1011
namespace FLTrial.K9L1011
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,3,5,6,7,8,9] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨134,-1⟩],
  .ray [0,1,2,3,5,6,7,8,10] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,5,6,8,9,10] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,6,7,8,9,10] [⟨127,-1⟩,⟨128,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,3,4,6,7,8,9,10] [⟨140,-1⟩,⟨139,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,5,6,7,8,11] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,5,6,8,9,11] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,4,6,7,8,9,11] [⟨140,-1⟩,⟨139,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,4,7,8,9,10,11] [⟨140,-1⟩,⟨139,-1⟩,⟨172,-1⟩,⟨173,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,4,5,7,8,9,10,11] [⟨154,-1⟩,⟨153,-1⟩,⟨172,-1⟩,⟨173,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,5,6,7,8,9,10,11] [⟨174,-1⟩,⟨171,-1⟩,⟨172,-1⟩,⟨173,-1⟩,⟨170,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,5,6,7,8,12] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨135,-1⟩,⟨194,-1⟩],
  .ray [0,1,2,3,5,6,8,9,12] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨149,-1⟩,⟨194,-1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 5 [⟨21,1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [1,3,5,6,8],
  .capacity [1,3,5,6,9],
  .capacity [1,3,5,6,10],
  .capacity [1,3,5,6,14]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [1,3,5,6,17],
  .capacity [1,3,5,6,19],
  .capacity [1,3,5,7,9],
  .capacity [1,3,5,7,14],
  .capacity [1,3,5,8,9],
  .capacity [1,3,5,8,10],
  .capacity [1,3,5,8,12],
  .capacity [1,3,5,8,14],
  .capacity [1,3,5,8,17],
  .capacity [1,3,5,8,19],
  .capacity [1,3,5,8,20],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,9,12],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,9,16],
  .capacity [1,3,5,9,17]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [1,3,5,9,19],
  .capacity [1,3,5,9,20],
  .capacity [1,3,5,10,14],
  .capacity [1,3,5,10,17],
  .capacity [1,3,5,12,14],
  .capacity [1,3,5,14,16],
  .capacity [1,3,5,14,17],
  .capacity [1,3,5,14,19],
  .capacity [1,3,5,14,20],
  .capacity [1,3,5,19,20],
  .capacity [1,3,6,8,17],
  .capacity [1,3,6,9,10],
  .capacity [1,3,6,10,14],
  .capacity [1,3,6,10,16],
  .capacity [1,3,6,10,17],
  .capacity [1,3,6,10,20]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [1,3,6,17,20],
  .capacity [1,3,6,19,20],
  .capacity [1,3,7,8,10],
  .capacity [1,3,7,9,10],
  .capacity [1,3,7,10,14],
  .capacity [1,3,7,10,16],
  .capacity [1,3,7,10,17],
  .capacity [1,3,7,10,20],
  .capacity [1,3,8,9,10],
  .capacity [1,3,8,10,12],
  .capacity [1,3,8,10,17],
  .capacity [1,3,8,10,20],
  .capacity [1,3,8,12,17],
  .capacity [1,3,8,17,20],
  .capacity [1,3,9,10,12],
  .capacity [1,3,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [1,3,9,10,15],
  .capacity [1,3,9,10,16],
  .capacity [1,3,9,10,17],
  .capacity [1,3,9,10,19],
  .capacity [1,3,9,10,20],
  .capacity [1,3,10,16,17],
  .capacity [1,3,10,17,20],
  .capacity [1,3,17,19,20],
  .capacity [1,5,6,8,9],
  .capacity [1,5,6,8,14],
  .capacity [1,5,6,9,10],
  .capacity [1,5,6,9,14],
  .capacity [1,5,6,9,15],
  .capacity [1,5,6,9,16],
  .capacity [1,5,6,9,17],
  .capacity [1,5,6,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,5,6,10,15],
  .capacity [1,5,6,10,16],
  .capacity [1,5,6,10,17],
  .capacity [1,5,6,10,19],
  .capacity [1,5,6,10,20],
  .capacity [1,5,6,14,15],
  .capacity [1,5,6,14,16],
  .capacity [1,5,6,14,17],
  .capacity [1,5,6,14,19],
  .capacity [1,5,6,15,17],
  .capacity [1,5,6,15,19],
  .capacity [1,5,6,16,17],
  .capacity [1,5,6,17,19],
  .capacity [1,5,7,8,9],
  .capacity [1,5,7,8,14],
  .capacity [1,5,7,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,5,7,9,15],
  .capacity [1,5,7,10,14],
  .capacity [1,5,8,9,10],
  .capacity [1,5,8,9,14],
  .capacity [1,5,8,9,15],
  .capacity [1,5,8,9,16],
  .capacity [1,5,8,9,17],
  .capacity [1,5,8,9,19],
  .capacity [1,5,8,10,14],
  .capacity [1,5,8,14,16],
  .capacity [1,5,8,14,17],
  .capacity [1,5,8,14,19],
  .capacity [1,5,8,19,20],
  .capacity [1,5,9,10,14],
  .capacity [1,5,9,10,15],
  .capacity [1,5,9,10,16]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,5,9,10,17],
  .capacity [1,5,9,10,19],
  .capacity [1,5,9,14,15],
  .capacity [1,5,9,14,16],
  .capacity [1,5,9,14,17],
  .capacity [1,5,9,14,19],
  .capacity [1,5,9,15,17],
  .capacity [1,5,9,15,19],
  .capacity [1,5,9,16,20],
  .capacity [1,5,10,14,16],
  .capacity [1,5,10,14,17],
  .capacity [1,5,10,14,19],
  .capacity [1,5,10,14,20],
  .capacity [1,5,14,16,17],
  .capacity [1,5,14,17,19],
  .capacity [1,6,8,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,6,9,10,15],
  .capacity [1,6,9,10,16],
  .capacity [1,6,9,10,17],
  .capacity [1,6,10,15,17],
  .capacity [1,6,15,16,17],
  .capacity [1,6,17,19,20],
  .capacity [1,7,8,9,10],
  .capacity [1,8,9,10,17],
  .capacity [1,9,10,15,17],
  .capacity [1,9,10,16,17],
  .capacity [1,10,15,16,17],
  .capacity [5,10,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [1,-7,12,19]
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

end FLTrial.K9L1011

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L1011_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1011_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1011_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1011_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L1011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L1011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L1011 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3⟩ := hb
  apply FLTrial.K9L1011.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,true), (7,false), (12,true), (19,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact (br_K9L1011_1 a h0).2 c0
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9L1011_7 a h0).1 h))
  · exact (br_K9L1011_12 a h0).2 c2
  · exact (br_K9L1011_19 a h0).2 c3

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H3_R1.H4 := FLTrial.Step.S9_K9L1011
