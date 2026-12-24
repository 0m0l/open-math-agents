import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1_H4_R1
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
namespace FLTrial.K9RefinedL01100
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
  scl [-140,-153,-152,-151,-150,-169,-168],
  scl [223,1,2,3,4,5,6],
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
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126]
]
noncomputable def baseTableC1 : List Clause := [
  scl [-223,-226,-227,-228,-229],
  scl [-223,-226,-227,-228,-230],
  scl [-223,-226,-227,-228,-231],
  scl [-223,-226,-227,-228,-232],
  scl [-223,-226,-227,-228,-233],
  scl [-223,-226,-227,-228,-234],
  scl [-223,-226,-227,-228,-235],
  scl [-223,-226,-227,-228,-236],
  scl [-223,-226,-227,-228,-237],
  scl [-223,-226,-227,-228,-238],
  scl [-223,-226,-227,-228,-240],
  scl [-223,-226,-227,-229,-233],
  scl [-223,-226,-227,-230,-233],
  scl [-223,-226,-227,-231,-233],
  scl [-223,-226,-227,-232,-233],
  scl [-223,-226,-227,-233,-234],
  scl [-223,-226,-227,-233,-235],
  scl [-223,-226,-227,-233,-236],
  scl [-223,-226,-227,-233,-237],
  scl [-223,-226,-227,-233,-243]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-226,-227,-242,-243],
  scl [-223,-226,-228,-229,-230],
  scl [-223,-226,-228,-229,-233],
  scl [-223,-226,-228,-229,-240],
  scl [-223,-226,-228,-229,-243],
  scl [-223,-226,-228,-230,-232],
  scl [-223,-226,-228,-230,-233],
  scl [-223,-226,-228,-230,-240],
  scl [-223,-226,-228,-231,-232],
  scl [-223,-226,-228,-231,-233],
  scl [-223,-226,-228,-231,-235],
  scl [-223,-226,-228,-231,-240],
  scl [-223,-226,-228,-232,-233],
  scl [-223,-226,-228,-232,-235],
  scl [-223,-226,-228,-232,-240],
  scl [-223,-226,-228,-232,-243],
  scl [-223,-226,-228,-233,-236],
  scl [-223,-226,-228,-233,-237],
  scl [-223,-226,-228,-233,-242],
  scl [-223,-226,-228,-233,-243]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-227,-228,-229,-230],
  scl [-223,-227,-228,-229,-231],
  scl [-223,-227,-228,-229,-232],
  scl [-223,-227,-228,-229,-233],
  scl [-223,-227,-228,-229,-234],
  scl [-223,-227,-228,-229,-235],
  scl [-223,-227,-228,-229,-236],
  scl [-223,-227,-228,-229,-237],
  scl [-223,-227,-228,-229,-239],
  scl [-223,-227,-228,-229,-240],
  scl [-223,-227,-228,-229,-242],
  scl [-223,-227,-228,-230,-231],
  scl [-223,-227,-228,-230,-232],
  scl [-223,-227,-228,-230,-233],
  scl [-223,-227,-228,-230,-234],
  scl [-223,-227,-228,-230,-235],
  scl [-223,-227,-228,-230,-236],
  scl [-223,-227,-228,-230,-237],
  scl [-223,-227,-228,-230,-240],
  scl [-223,-227,-228,-230,-242]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-227,-228,-231,-232],
  scl [-223,-227,-228,-231,-233],
  scl [-223,-227,-228,-231,-234],
  scl [-223,-227,-228,-231,-235],
  scl [-223,-227,-228,-231,-236],
  scl [-223,-227,-228,-231,-237],
  scl [-223,-227,-228,-231,-240],
  scl [-223,-227,-228,-231,-242],
  scl [-223,-227,-228,-231,-243],
  scl [-223,-227,-228,-232,-233],
  scl [-223,-227,-228,-232,-234],
  scl [-223,-227,-228,-232,-235],
  scl [-223,-227,-228,-232,-236],
  scl [-223,-227,-228,-232,-237],
  scl [-223,-227,-228,-232,-240],
  scl [-223,-227,-228,-233,-234],
  scl [-223,-227,-228,-233,-235],
  scl [-223,-227,-228,-233,-236],
  scl [-223,-227,-228,-233,-237],
  scl [-223,-227,-228,-233,-239]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-227,-228,-233,-240],
  scl [-223,-227,-228,-233,-243],
  scl [-223,-227,-228,-234,-237],
  scl [-223,-227,-228,-234,-240],
  scl [-223,-227,-228,-235,-237],
  scl [-223,-227,-228,-235,-240],
  scl [-223,-227,-228,-236,-237],
  scl [-223,-227,-228,-236,-240],
  scl [-223,-227,-228,-236,-242],
  scl [-223,-227,-228,-237,-240],
  scl [-223,-227,-228,-237,-243],
  scl [-223,-227,-228,-239,-240],
  scl [-223,-227,-229,-230,-233],
  scl [-223,-227,-229,-231,-233],
  scl [-223,-227,-229,-232,-233],
  scl [-223,-227,-229,-233,-234],
  scl [-223,-227,-229,-233,-235],
  scl [-223,-227,-229,-233,-236],
  scl [-223,-227,-229,-233,-237],
  scl [-223,-227,-229,-233,-239]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-223,-227,-229,-233,-241],
  scl [-223,-227,-229,-233,-242],
  scl [-223,-227,-229,-233,-243],
  scl [-223,-227,-230,-231,-233],
  scl [-223,-227,-230,-232,-233],
  scl [-223,-227,-230,-233,-234],
  scl [-223,-227,-230,-233,-235],
  scl [-223,-227,-230,-233,-237],
  scl [-223,-227,-230,-233,-242],
  scl [-223,-227,-231,-232,-233],
  scl [-223,-227,-231,-233,-236],
  scl [-223,-227,-231,-233,-237],
  scl [-223,-227,-231,-233,-242],
  scl [-223,-227,-232,-233,-234],
  scl [-223,-227,-232,-233,-235],
  scl [-223,-227,-232,-233,-236],
  scl [-223,-227,-232,-233,-237],
  scl [-223,-227,-232,-242,-243],
  scl [-223,-227,-233,-234,-237],
  scl [-223,-227,-233,-235,-237]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-223,-227,-233,-236,-237],
  scl [-223,-227,-233,-237,-239],
  scl [-223,-227,-237,-242,-243],
  scl [-223,-228,-229,-231,-233],
  scl [-223,-228,-229,-232,-233],
  scl [-223,-228,-229,-232,-240],
  scl [-223,-228,-229,-233,-237],
  scl [-223,-228,-229,-233,-240],
  scl [-223,-228,-229,-237,-240],
  scl [-223,-228,-229,-240,-242],
  scl [-223,-228,-230,-232,-233],
  scl [-223,-228,-230,-232,-240],
  scl [-223,-228,-231,-232,-233],
  scl [-223,-228,-231,-232,-240],
  scl [-223,-228,-231,-233,-235],
  scl [-223,-228,-231,-233,-237],
  scl [-223,-228,-231,-233,-240],
  scl [-223,-228,-232,-233,-234],
  scl [-223,-228,-232,-233,-237],
  scl [-223,-228,-232,-233,-240]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-223,-228,-232,-237,-240],
  scl [-223,-228,-233,-234,-237],
  scl [-223,-228,-233,-237,-240],
  scl [-223,-228,-234,-237,-240],
  scl [-223,-228,-240,-242,-243],
  scl [-223,-232,-233,-237,-243],
  scl [-226,-227,-228,-240,-243],
  scl [-227,-228,-229,-240,-243],
  scl [-227,-228,-232,-236,-243],
  scl [-227,-231,-233,-236,-243],
  scl [-228,-233,-237,-242,-243],
  scl [-1],
  scl [7],
  scl [12],
  scl [-19],
  scl [-37]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [30,24], ⟨0, 0, [(24,1),(30,1)]⟩),
  (scl [43,42], ⟨0, 0, [(42,1),(43,1)]⟩),
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [22,7], ⟨0, 0, [(7,-1),(22,1)]⟩),
  (scl [43,26,12,7], ⟨0, 0, [(7,1),(26,-1),(43,-1)]⟩),
  (scl [34,31,7], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [43,31,21,12,7], ⟨0, 0, [(12,1),(21,-1),(31,1),(43,-1)]⟩),
  (scl [45,31,12,7], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [28,7,-127], ⟨127, 1, [(7,1),(28,1)]⟩),
  (scl [51,21,7,-28], ⟨28, 1, [(7,-1),(21,1),(51,1)]⟩),
  (scl [24,16,12,7,-140], ⟨140, 1, [(7,1),(12,1),(16,1),(24,-1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [41,36,21,12], ⟨0, 0, [(36,1),(41,1)]⟩),
  (scl [32,12], ⟨0, 0, [(12,-1),(32,1)]⟩),
  (scl [33,16,12,-127], ⟨127, 1, [(12,1),(16,1),(33,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [16,7,-92], ⟨92, 1, [(7,1),(16,-1)]⟩),
  (scl [23,12,-28], ⟨28, 1, [(12,1),(23,-1)]⟩),
  (scl [38,7,-24], ⟨24, 1, [(7,1),(38,-1)]⟩),
  (scl [43,27,12,7], ⟨0, 0, [(27,1),(43,-1)]⟩),
  (scl [48,25,21,12,7], ⟨0, 0, [(7,1),(12,1),(21,-1),(25,-1),(48,-1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [39,26,21], ⟨0, 0, [(21,1),(26,-1),(39,-1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [39,24,7], ⟨0, 0, [(7,-1),(24,1),(39,1)]⟩),
  (scl [43,24,21,12,7], ⟨0, 0, [(7,-1),(12,-1),(21,1),(24,1),(43,1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [39,30,17,7], ⟨0, 0, [(7,1),(17,-1),(30,1),(39,-1)]⟩),
  (scl [46,25,12,7], ⟨0, 0, [(25,-1),(46,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [51,25,20,17,7], ⟨0, 0, [(7,1),(17,1),(20,-1),(25,-1),(51,-1)]⟩),
  (scl [51,27,17,7], ⟨0, 0, [(7,1),(17,-1),(27,1),(51,-1)]⟩),
  (scl [35,30,20,7], ⟨0, 0, [(7,1),(20,-2),(30,1),(35,1)]⟩),
  (scl [45,26,7], ⟨0, 0, [(7,1),(26,-1),(45,-1)]⟩),
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [51,25,20,16,12,7], ⟨0, 0, [(7,1),(12,1),(16,1),(20,-2),(25,-1),(51,-1)]⟩),
  (scl [51,140,20], ⟨0, 0, [(20,-2),(51,-1),(140,1)]⟩),
  (scl [2,7], ⟨0, 0, [(2,-1),(7,1)]⟩),
  (scl [47,26,16,12,7], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [39,26,7], ⟨0, 0, [(7,1),(26,-1),(39,-1)]⟩),
  (scl [41,26,12,7], ⟨0, 0, [(26,-1),(41,1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [44,25,12,7], ⟨0, 0, [(7,1),(25,-1),(44,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [41,36,12], ⟨0, 0, [(36,1),(41,1)]⟩),
  (scl [49,36,16,12], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [46,36,16,12], ⟨0, 0, [(36,1),(46,1)]⟩),
  (scl [49,35,16,12], ⟨0, 0, [(16,1),(35,-1),(49,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [74,81,41,16], ⟨0, 0, [(41,-1),(74,1),(81,1)]⟩),
  (scl [75,55,16,12], ⟨0, 0, [(12,1),(55,-1),(75,-1)]⟩),
  (scl [75,57,140,16,12], ⟨0, 0, [(57,1),(75,-1),(140,1)]⟩),
  (scl [60,75,140,50,16,12], ⟨0, 0, [(12,-1),(16,-1),(50,1),(60,-1),(75,1),(140,1)]⟩),
  (scl [75,62,140,50,41,16,12], ⟨0, 0, [(12,-1),(16,-2),(41,1),(50,1),(62,-1),(75,1),(140,1)]⟩),
  (scl [75,63,50,16,12], ⟨0, 0, [(12,1),(50,-1),(63,1),(75,-1)]⟩),
  (scl [72,55,50,12], ⟨0, 0, [(50,1),(55,-1),(72,-1)]⟩),
  (scl [72,56,50,12], ⟨0, 0, [(50,1),(56,1),(72,-1)]⟩),
  (scl [57,68,12], ⟨0, 0, [(57,1),(68,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [78,55,50,16,12], ⟨0, 0, [(50,1),(55,-1),(78,-1)]⟩),
  (scl [60,70,12], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [63,66,50,12], ⟨0, 0, [(50,-1),(63,1),(66,1)]⟩),
  (scl [72,63,12], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [73,63,140,16,12], ⟨0, 0, [(63,1),(73,1),(140,1)]⟩),
  (scl [76,63,140,50,16,12], ⟨0, 0, [(12,-1),(16,-1),(50,1),(63,-1),(76,1),(140,1)]⟩),
  (scl [77,63,140,16,12], ⟨0, 0, [(63,1),(77,-1),(140,1)]⟩),
  (scl [63,78,16,12], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [73,54,16,12], ⟨0, 0, [(54,-1),(73,1)]⟩),
  (scl [51,98,140,41,16,7], ⟨0, 0, [(7,-1),(16,-1),(41,1),(51,-1),(98,1),(140,2)]⟩),
  (scl [72,51,56,12], ⟨0, 0, [(51,-1),(56,1),(72,-1)]⟩),
  (scl [78,-91,16,7], ⟨91, 1, [(7,1),(16,-1),(78,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [74,81,45,16], ⟨0, 0, [(45,1),(74,1),(81,1)]⟩),
  (scl [62,81,48,45,12], ⟨0, 0, [(45,-1),(48,1),(62,1),(81,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [81,102,140,7], ⟨0, 0, [(81,1),(102,1),(140,1)]⟩),
  (scl [104,81,7], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [81,140,48,16,12,7,-135], ⟨135, 1, [(7,1),(12,1),(16,1),(48,-1),(81,1),(140,2)]⟩),
  (scl [140,12,7,-29], ⟨29, 1, [(7,-1),(12,-1),(140,1)]⟩),
  (scl [45,12,-34], ⟨34, 1, [(12,1),(45,-1)]⟩),
  (scl [81,-61,48,45,16,12], ⟨61, 1, [(12,-1),(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [81,-1,48,45,16], ⟨1, 1, [(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [80,140,21], ⟨0, 0, [(21,-2),(80,-2),(140,1)]⟩),
  (scl [81,140,21,12,7,-137], ⟨137, 1, [(7,1),(12,1),(21,1),(81,1),(140,1)]⟩),
  (scl [149,137,-66,21,12,7], ⟨66, 1, [(7,1),(12,1),(21,1),(137,-2),(149,1)]⟩),
  (scl [-60,137,135,12,7], ⟨60, 1, [(7,-1),(12,-2),(135,-1),(137,2)]⟩),
  (scl [21,16,-126], ⟨126, 1, [(16,1),(21,-1)]⟩),
  (scl [-1,140,137,12,7], ⟨1, 1, [(7,-1),(12,-1),(137,1),(140,-1)]⟩),
  (scl [140,49,12,7,-114], ⟨114, 1, [(7,1),(12,1),(49,1),(140,-1)]⟩),
  (scl [73,7,-99], ⟨99, 1, [(7,1),(73,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [73,-83,16,7], ⟨83, 1, [(7,-1),(16,1),(73,1)]⟩),
  (scl [139,12,7,-137], ⟨137, 1, [(7,1),(12,1),(139,1)]⟩),
  (scl [136,16,12,7,-139], ⟨139, 1, [(7,-1),(12,-1),(16,-1),(136,1)]⟩),
  (scl [100,140,41,16,7,-139], ⟨139, 1, [(7,-1),(16,-1),(41,1),(100,1),(140,2)]⟩),
  (scl [94,41,16,7], ⟨0, 0, [(41,-1),(94,1)]⟩),
  (scl [60,66,21,12], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [75,95,7], ⟨0, 0, [(75,1),(95,1)]⟩),
  (scl [74,41,21,16], ⟨0, 0, [(16,1),(21,-1),(41,-1),(74,1)]⟩),
  (scl [95,55,16,12,7], ⟨0, 0, [(55,-1),(95,1)]⟩),
  (scl [60,140,41,21,12,7,-168], ⟨168, 1, [(7,1),(12,2),(21,1),(41,2),(60,1),(140,2)]⟩),
  (scl [60,140,41,12,7,-151], ⟨151, 1, [(7,1),(12,2),(41,1),(60,1),(140,1)]⟩),
  (scl [60,140,41,16,12,7,-150], ⟨150, 1, [(7,1),(12,2),(16,1),(41,1),(60,1),(140,1)]⟩),
  (scl [60,140,41,12,7,-152], ⟨152, 1, [(7,1),(12,1),(41,1),(60,1),(140,1)]⟩),
  (scl [60,140,41,12,7,-169], ⟨169, 1, [(7,1),(12,2),(41,2),(60,1),(140,2)]⟩),
  (scl [60,140,41,12,-153], ⟨153, 1, [(12,1),(41,1),(60,1),(140,1)]⟩),
  (scl [-60,152,140,41,12,7], ⟨60, 1, [(7,-1),(12,-1),(41,-1),(140,-1),(152,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [97,-60,140,21,16,12,7], ⟨60, 1, [(7,-1),(12,-1),(16,-1),(21,1),(97,1),(140,1)]⟩),
  (scl [95,41,21,16,7], ⟨0, 0, [(7,1),(21,-1),(41,-1),(95,1)]⟩),
  (scl [96,41,21,16,7], ⟨0, 0, [(7,1),(16,1),(21,-1),(41,-1),(96,-1)]⟩),
  (scl [76,63,21,16,12], ⟨0, 0, [(16,1),(21,-1),(63,1),(76,-1)]⟩),
  (scl [99,41,16,7], ⟨0, 0, [(16,1),(41,-1),(99,-1)]⟩),
  (scl [56,140,42,16,12,7,-150], ⟨150, 1, [(7,1),(12,2),(16,1),(42,1),(56,1),(140,1)]⟩),
  (scl [42,21,12,-34], ⟨34, 1, [(12,1),(21,-1),(42,1)]⟩),
  (scl [56,140,42,12,-153], ⟨153, 1, [(12,1),(42,1),(56,1),(140,1)]⟩),
  (scl [62,140,16,12,7,-152], ⟨152, 1, [(7,1),(12,1),(16,1),(62,1),(140,1)]⟩),
  (scl [62,140,16,12,7,-150], ⟨150, 1, [(7,1),(12,2),(16,2),(62,1),(140,1)]⟩),
  (scl [62,140,16,12,-153], ⟨153, 1, [(12,1),(16,1),(62,1),(140,1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [70,56,12], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [72,80,56,42,12], ⟨0, 0, [(12,1),(42,-1),(56,1),(72,1),(80,-2)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [69,140,16], ⟨0, 0, [(16,-2),(69,-2),(140,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [72,57,12], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [76,68,16], ⟨0, 0, [(68,1),(76,-1)]⟩),
  (scl [75,42,16], ⟨0, 0, [(16,1),(42,-1),(75,-1)]⟩),
  (scl [150,135], ⟨0, 0, [(135,-1),(150,1)]⟩),
  (scl [60,140,135,7,-34], ⟨34, 2, [(7,-1),(60,-1),(135,1),(140,-2)]⟩),
  (scl [55,140,135,42,12,7,-45], ⟨45, 1, [(7,1),(12,2),(42,1),(55,-1),(135,-1),(140,2)]⟩),
  (scl [80,55,16,12], ⟨0, 0, [(12,1),(55,-1),(80,-1)]⟩),
  (scl [76,67,140,16], ⟨0, 0, [(16,-1),(67,-1),(76,1),(140,1)]⟩),
  (scl [76,57,16,12], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [105,78,140,-55,16,12,7], ⟨55, 1, [(7,1),(12,1),(16,1),(78,-1),(105,-1),(140,-1)]⟩),
  (scl [80,103,7], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [80,102,7], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,104,140,7], ⟨0, 0, [(7,-1),(80,-1),(104,1),(140,1)]⟩),
  (scl [80,105,153,7], ⟨0, 0, [(7,-4),(80,-4),(105,4),(153,1)]⟩),
  (scl [51,105,140,7], ⟨0, 0, [(7,-1),(51,-1),(105,1),(140,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [81,118,12,7], ⟨0, 0, [(81,1),(118,-1)]⟩),
  (scl [81,139,140,-21], ⟨21, 1, [(81,-1),(139,1),(140,-1)]⟩),
  (scl [105,20,7], ⟨0, 0, [(7,1),(20,-1),(105,-1)]⟩),
  (scl [63,68,20,12], ⟨0, 0, [(12,1),(20,-1),(63,1),(68,-1)]⟩),
  (scl [79,56,140,41,12], ⟨0, 0, [(41,1),(56,1),(79,1),(140,1)]⟩),
  (scl [80,56,140,41,12], ⟨0, 0, [(41,1),(56,1),(80,-1),(140,1)]⟩),
  (scl [56,81,41,12], ⟨0, 0, [(41,1),(56,1),(81,-1)]⟩),
  (scl [75,97,140,7], ⟨0, 0, [(7,-1),(75,-1),(97,1),(140,1)]⟩),
  (scl [70,55,12], ⟨0, 0, [(12,1),(55,-1),(70,-1)]⟩),
  (scl [65,55,12], ⟨0, 0, [(55,-1),(65,1)]⟩),
  (scl [79,55,140,41,12], ⟨0, 0, [(41,1),(55,-1),(79,1),(140,1)]⟩),
  (scl [79,66,140,41], ⟨0, 0, [(41,1),(66,-1),(79,1),(140,1)]⟩),
  (scl [79,67,140,41], ⟨0, 0, [(41,1),(67,1),(79,1),(140,1)]⟩),
  (scl [54,140,41,16,12,7,-136], ⟨136, 1, [(7,1),(12,2),(16,1),(41,1),(54,-1),(140,1)]⟩),
  (scl [54,45,12], ⟨0, 0, [(12,-1),(45,1),(54,1)]⟩),
  (scl [52,12], ⟨0, 0, [(12,-1),(52,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [58,29,7], ⟨0, 0, [(29,1),(58,-1)]⟩),
  (scl [71,57,47,29,12,7], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [71,56,47,12], ⟨0, 0, [(47,1),(56,1),(71,-1)]⟩),
  (scl [53,29,16,7], ⟨0, 0, [(16,-1),(29,1),(53,1)]⟩),
  (scl [59,29,16,7], ⟨0, 0, [(7,1),(16,-1),(29,1),(59,-1)]⟩),
  (scl [70,34,12], ⟨0, 0, [(12,1),(34,-1),(70,-1)]⟩),
  (scl [58,30,16,7], ⟨0, 0, [(30,1),(58,-1)]⟩),
  (scl [56,68,30,16,7], ⟨0, 0, [(30,1),(56,-1),(68,1)]⟩),
  (scl [59,30,7], ⟨0, 0, [(30,1),(59,-1)]⟩),
  (scl [72,62,34,30,12,7], ⟨0, 0, [(12,-1),(30,1),(34,1),(62,-1),(72,1)]⟩),
  (scl [105,50,29,12], ⟨0, 0, [(29,1),(50,1),(105,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [44,29,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-2),(29,1),(44,-1)]⟩),
  (scl [62,67,42,12], ⟨0, 0, [(12,1),(42,-1),(62,1),(67,-1)]⟩),
  (scl [72,62,17,12], ⟨0, 0, [(12,1),(17,-1),(62,1),(72,-1)]⟩),
  (scl [54,29,17,7], ⟨0, 0, [(7,1),(17,-2),(29,1),(54,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [60,29,17,7], ⟨0, 0, [(7,1),(17,-1),(29,1),(60,-1)]⟩),
  (scl [64,29,17,12,7], ⟨0, 0, [(17,-1),(64,1)]⟩),
  (scl [74,55,12], ⟨0, 0, [(55,-1),(74,1)]⟩),
  (scl [75,55,12], ⟨0, 0, [(12,1),(55,-1),(75,-1)]⟩),
  (scl [53,25,7], ⟨0, 0, [(25,-1),(53,1)]⟩),
  (scl [53,24,7], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [59,25,7], ⟨0, 0, [(7,1),(25,-1),(59,-1)]⟩),
  (scl [58,25,17,7], ⟨0, 0, [(7,1),(25,-1),(58,-1)]⟩),
  (scl [59,24,7], ⟨0, 0, [(7,1),(24,-1),(59,-1)]⟩),
  (scl [58,24,7], ⟨0, 0, [(7,1),(24,-1),(58,-1)]⟩),
  (scl [74,56,12], ⟨0, 0, [(56,1),(74,1)]⟩),
  (scl [54,24,17,7], ⟨0, 0, [(7,1),(17,-1),(24,-1),(54,1)]⟩),
  (scl [63,68,42,25,7], ⟨0, 0, [(25,-1),(42,1),(63,-1),(68,1)]⟩),
  (scl [69,24,12,7], ⟨0, 0, [(7,1),(24,-1),(69,-1)]⟩),
  (scl [60,72,24,7], ⟨0, 0, [(7,1),(24,-1),(60,-1),(72,1)]⟩),
  (scl [60,25,7], ⟨0, 0, [(7,1),(25,-1),(60,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [60,73,12], ⟨0, 0, [(60,1),(73,1)]⟩),
  (scl [60,77,12], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [63,78,12], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩),
  (scl [70,62,24,17,12,7], ⟨0, 0, [(7,1),(12,2),(17,-2),(24,-1),(62,1),(70,-1)]⟩),
  (scl [62,68,42,25,7], ⟨0, 0, [(25,-1),(42,1),(62,-1),(68,1)]⟩),
  (scl [62,66,50,17,12], ⟨0, 0, [(12,1),(17,-1),(50,-1),(62,1),(66,1)]⟩),
  (scl [50,27,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-3),(27,1),(50,1)]⟩),
  (scl [67,78,50], ⟨0, 0, [(50,1),(67,1),(78,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [51,56,78,12], ⟨0, 0, [(51,-1),(56,1),(78,-1)]⟩),
  (scl [51,78,55,12], ⟨0, 0, [(12,1),(51,-1),(55,-1),(78,-1)]⟩),
  (scl [75,63,50,12], ⟨0, 0, [(12,1),(50,-1),(63,1),(75,-1)]⟩),
  (scl [75,63,51,12], ⟨0, 0, [(51,1),(63,1),(75,-1)]⟩),
  (scl [73,63,30,16,12,7], ⟨0, 0, [(63,1),(73,1)]⟩),
  (scl [60,75,50,30,7], ⟨0, 0, [(30,1),(50,1),(60,-1),(75,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (scl [50,27,16,12,7], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [62,102,50,16,12,7], ⟨0, 0, [(50,-1),(102,1)]⟩),
  (scl [63,81,50,41,12], ⟨0, 0, [(41,1),(50,-1),(63,1),(81,-1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [127,12,-37], ⟨37, 1, [(12,-1),(127,1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [77,16,7,-89], ⟨89, 1, [(7,1),(16,-1),(77,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [51,78,95,7], ⟨0, 0, [(51,1),(78,1),(95,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [74,-84,16,7], ⟨84, 1, [(7,-1),(16,1),(74,1)]⟩),
  (scl [-74,96,7], ⟨74, 1, [(7,1),(96,-1)]⟩),
  (scl [51,-74,100,7], ⟨74, 1, [(7,1),(51,-1),(100,-1)]⟩),
  (scl [45,25,7], ⟨0, 0, [(7,1),(25,-1),(45,-1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [44,24,7], ⟨0, 0, [(7,1),(24,-1),(44,-1)]⟩),
  (scl [64,24,7], ⟨0, 0, [(24,-1),(64,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [54,34], ⟨0, 0, [(34,-1),(54,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [63,68,50,29], ⟨0, 0, [(29,1),(50,1),(63,-1),(68,1)]⟩),
  (scl [56,68,29], ⟨0, 0, [(29,1),(56,-1),(68,1)]⟩),
  (scl [60,72,29], ⟨0, 0, [(29,1),(60,-1),(72,1)]⟩),
  (scl [68,55,29], ⟨0, 0, [(29,1),(55,1),(68,1)]⟩),
  (scl [51,55,-61,17], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩),
  (scl [60,39], ⟨0, 0, [(39,1),(60,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [54,39], ⟨0, 0, [(39,1),(54,1)]⟩),
  (scl [81,55,39], ⟨0, 0, [(39,1),(55,1),(81,1)]⟩),
  (scl [54,25], ⟨0, 0, [(25,-1),(54,1)]⟩),
  (scl [68,81,17], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [57,81,17], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [81,103,7], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [51,26,17,7], ⟨0, 0, [(7,1),(26,-1),(51,-1)]⟩),
  (scl [51,66,17], ⟨0, 0, [(17,-1),(51,1),(66,1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [41,18], ⟨0, 0, [(18,-1),(41,1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [3,7], ⟨0, 0, [(3,-1),(7,1)]⟩),
  (scl [4,7], ⟨0, 0, [(4,-1),(7,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [34,30,18], ⟨0, 0, [(18,-1),(30,1),(34,1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [34,29,18], ⟨0, 0, [(18,-1),(29,1),(34,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [44,35,12], ⟨0, 0, [(12,1),(35,-1),(44,-1)]⟩),
  (scl [66,18], ⟨0, 0, [(18,-1),(66,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [5,12], ⟨0, 0, [(5,-1),(12,1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [49,25,7], ⟨0, 0, [(7,1),(25,-1),(49,-1)]⟩),
  (scl [40,26,12,7], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [44,26,7], ⟨0, 0, [(7,1),(26,-1),(44,-1)]⟩),
  (scl [44,29,18,7], ⟨0, 0, [(7,1),(18,-1),(29,1),(44,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [47,45,21], ⟨0, 0, [(21,-1),(45,1),(47,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [47,41,33,29,21], ⟨0, 0, [(21,-1),(29,1),(33,1),(41,-1),(47,1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [56,78,33,21], ⟨0, 0, [(33,1),(56,1),(78,-1)]⟩),
  (scl [73,47,21], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [71,55,47,44,33], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  (scl [77,47,21], ⟨0, 0, [(21,1),(47,-1),(77,-1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [53,33], ⟨0, 0, [(33,-1),(53,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [70,59,49,44,33,17], ⟨0, 0, [(17,-1),(33,1),(59,1),(70,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [62,78,49,33], ⟨0, 0, [(33,1),(49,1),(62,1),(78,-1)]⟩),
  (scl [65,49,16], ⟨0, 0, [(16,-1),(49,1),(65,1)]⟩),
  (scl [54,-61,47,21,16], ⟨61, 1, [(16,1),(21,-1),(47,1),(54,-1)]⟩),
  (scl [47,34,21,16], ⟨0, 0, [(16,1),(21,-1),(34,-1),(47,1)]⟩),
  (scl [75,81,46], ⟨0, 0, [(46,1),(75,1),(81,-1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [60,81,41,21], ⟨0, 0, [(21,-1),(41,1),(60,1),(81,-1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (scl [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [102,42,17,7], ⟨0, 0, [(7,1),(17,-1),(42,-1),(102,1)]⟩),
  (scl [70,17,7,-159], ⟨159, 1, [(7,1),(17,1),(70,1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [51,103,7], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [44,27,20], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [42,30,20], ⟨0, 0, [(20,-1),(30,1),(42,1)]⟩),
  (scl [142,7,-159], ⟨159, 1, [(7,1),(142,1)]⟩),
  (scl [104,20,7], ⟨0, 0, [(7,1),(20,-1),(104,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [98,47,7], ⟨0, 0, [(7,-1),(47,1),(98,1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [98,21,7], ⟨0, 0, [(7,-1),(21,1),(98,1)]⟩),
  (scl [50,26,17], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [54,35], ⟨0, 0, [(35,-1),(54,1)]⟩),
  (scl [70,25,7], ⟨0, 0, [(7,1),(25,-1),(70,-1)]⟩),
  (scl [65,25,7], ⟨0, 0, [(25,-1),(65,1)]⟩),
  (scl [58,30,7], ⟨0, 0, [(30,1),(58,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [45,44], ⟨0, 0, [(44,-1),(45,1)]⟩),
  (scl [78,100,7], ⟨0, 0, [(78,1),(100,-1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [81,142,50], ⟨0, 0, [(50,1),(81,1),(142,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [34,30,20], ⟨0, 0, [(20,-1),(30,1),(34,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [48,29,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-2),(29,1),(48,-1)]⟩),
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [81,102,42,20,16,7], ⟨0, 0, [(7,1),(16,1),(20,-2),(42,-1),(102,1)]⟩),
  (scl [41,30,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-3),(30,1),(41,1)]⟩),
  (scl [41,27,12,7], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [35,31,20,7], ⟨0, 0, [(7,1),(20,-2),(31,1),(35,1)]⟩),
  (scl [39,30,20,7], ⟨0, 0, [(7,1),(20,-1),(30,1),(39,-1)]⟩),
  (scl [43,25,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-1),(25,-1),(43,-1)]⟩),
  (scl [49,30,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-2),(30,1),(49,-1)]⟩),
  (scl [57,65,29,12,7], ⟨0, 0, [(29,1),(57,1),(65,1)]⟩),
  (scl [73,56,16,12], ⟨0, 0, [(56,1),(73,1)]⟩),
  (scl [60,68,29,7], ⟨0, 0, [(29,1),(60,-1),(68,1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [71,102,48,17,7], ⟨0, 0, [(7,1),(17,-2),(48,1),(102,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [57,81,16,12], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [44,36,12], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [62,65,49,12], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  (scl [102,33,20,17,12,7], ⟨0, 0, [(7,1),(17,-1),(20,-1),(102,1)]⟩),
  (scl [49,24,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-1),(24,-1),(49,-1)]⟩),
  (scl [48,24,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-1),(24,-1),(48,-1)]⟩),
  (scl [60,71,102,24,20,17,12,7], ⟨0, 0, [(7,2),(12,1),(17,-2),(20,-1),(24,-1),(102,1)]⟩),
  (scl [71,56,24,20,17,7], ⟨0, 0, [(7,-1),(17,-1),(20,1),(24,1),(56,1),(71,-1)]⟩),
  (scl [55,24,20,7], ⟨0, 0, [(7,1),(20,-1),(24,-1),(55,1)]⟩),
  (scl [42,24,20,7], ⟨0, 0, [(7,1),(20,-1),(24,-1),(42,1)]⟩),
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [72,62,49,24,7], ⟨0, 0, [(7,1),(24,-1),(49,-1),(62,-1),(72,1)]⟩),
  (scl [49,24,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-1),(24,-1),(49,-1)]⟩),
  (scl [49,31,7], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [49,29,20,7], ⟨0, 0, [(7,1),(20,-1),(29,1),(49,-1)]⟩),
  (scl [49,30,20,7], ⟨0, 0, [(7,1),(20,-1),(30,1),(49,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [51,102,7], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [116,51,12,7], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [51,117,12,7], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [51,119,49,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-2),(119,-1)]⟩),
  (scl [54,-70,12], ⟨70, 1, [(12,1),(54,-1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [51,24,20,17,12], ⟨0, 0, [(12,1),(17,1),(20,-1),(24,-1),(51,-1)]⟩),
  (scl [58,12,-142], ⟨142, 1, [(12,1),(58,1)]⟩),
  (scl [51,118,49,20,12], ⟨0, 0, [(12,1),(20,-1),(49,-1),(51,1),(118,-2)]⟩),
  (scl [60,71,49,12], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [48,35,12], ⟨0, 0, [(12,1),(35,-1),(48,-1)]⟩),
  (scl [48,30,20,12], ⟨0, 0, [(12,1),(20,-1),(30,1),(48,-1)]⟩),
  (scl [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (scl [142,-54,17,12], ⟨54, 1, [(12,1),(17,1),(142,-1)]⟩),
  (scl [81,-71,20,17], ⟨71, 1, [(17,-1),(20,1),(81,1)]⟩),
  (scl [62,78,17,12], ⟨0, 0, [(12,1),(17,-1),(62,1),(78,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [59,78,49,33,17,12], ⟨0, 0, [(17,-1),(33,1),(59,1),(78,-1)]⟩),
  (scl [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (scl [120,20,12], ⟨0, 0, [(12,1),(20,-1),(120,-1)]⟩),
  (scl [142,-70,17], ⟨70, 1, [(17,-1),(142,1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩),
  (scl [102,159,20], ⟨0, 0, [(20,-1),(102,1)]⟩),
  (scl [92,17,7], ⟨0, 0, [(7,1),(17,-1),(92,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [53,30], ⟨0, 0, [(30,1),(53,1)]⟩),
  (scl [113,159,33,17], ⟨0, 0, [(17,-3),(33,1),(113,-1),(159,1)]⟩),
  (scl [65,17], ⟨0, 0, [(17,-1),(65,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [72,62,49,35,20], ⟨0, 0, [(20,1),(35,-1),(49,-1),(62,-1),(72,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [72,62,49,38], ⟨0, 0, [(38,1),(49,-1),(62,-1),(72,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [25,24], ⟨0, 0, [(24,1),(25,-1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [81,49,20,-142], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [65,41], ⟨0, 0, [(41,-1),(65,1)]⟩),
  (scl [40,27,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-3),(27,1),(40,1)]⟩),
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [73,34,16,12], ⟨0, 0, [(34,-1),(73,1)]⟩),
  (scl [51,34,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-1),(34,-1),(51,-1)]⟩),
  (scl [49,27,16,12], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,16,12], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [142,-69,16], ⟨69, 1, [(16,-1),(142,1)]⟩),
  (scl [51,45,20,16], ⟨0, 0, [(16,1),(20,-1),(45,1),(51,-1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [71,81,50,44], ⟨0, 0, [(44,1),(50,1),(71,-1),(81,1)]⟩),
  (scl [70,81,50,49,44], ⟨0, 0, [(44,1),(49,1),(50,1),(70,-1),(81,1)]⟩),
  (scl [72,91,7], ⟨0, 0, [(72,1),(91,-1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [68,78,21], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [60,71,47,21], ⟨0, 0, [(21,-1),(47,1),(60,1),(71,-1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [70,83,7], ⟨0, 0, [(70,1),(83,1)]⟩),
  (scl [70,89,7], ⟨0, 0, [(70,1),(89,-1)]⟩),
  (scl [42,25,21,7], ⟨0, 0, [(7,1),(21,-1),(25,-1),(42,1)]⟩),
  (scl [92,33,29], ⟨0, 0, [(29,1),(33,1),(92,1)]⟩),
  (scl [70,91,29,12], ⟨0, 0, [(29,1),(70,-1),(91,1)]⟩),
  (scl [65,83,7], ⟨0, 0, [(65,-1),(83,1)]⟩),
  (scl [105,48,39,16,12,7], ⟨0, 0, [(7,-1),(16,1),(39,1),(48,-1),(105,1)]⟩),
  (scl [140,16,12,-38], ⟨38, 1, [(12,-1),(16,-1),(140,1)]⟩),
  (scl [51,104,140,12,-137], ⟨137, 1, [(12,1),(51,-1),(104,1),(140,2)]⟩),
  (scl [49,36,21,12], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [36,21,7,-31], ⟨31, 1, [(7,-1),(21,1),(36,1)]⟩),
  (scl [35,21,7,-25], ⟨25, 1, [(7,1),(21,-1),(35,1)]⟩),
  (scl [29,16,7,-38], ⟨38, 1, [(7,1),(16,-1),(29,1)]⟩),
  (scl [34,12,-45], ⟨45, 1, [(12,1),(34,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [74,63,21,16,12], ⟨0, 0, [(21,-1),(63,1),(74,1)]⟩),
  (scl [67,-55,12], ⟨55, 1, [(12,1),(67,-1)]⟩),
  (scl [68,-63,21,12], ⟨63, 1, [(12,-1),(21,1),(68,1)]⟩),
  (scl [62,81,21,16,12], ⟨0, 0, [(12,1),(21,-1),(62,1),(81,-1)]⟩),
  (scl [62,30,16,12,7,-171], ⟨171, 1, [(7,1),(12,2),(16,2),(30,1),(62,1)]⟩),
  (scl [30,16,12,7,-154], ⟨154, 1, [(7,1),(12,1),(16,1),(30,1)]⟩),
  (scl [25,7,-39], ⟨39, 1, [(7,1),(25,-1)]⟩),
  (scl [61,-1,12], ⟨1, 1, [(12,1),(61,1)]⟩),
  (scl [107,21,12,-94], ⟨94, 1, [(12,1),(21,-1),(107,1)]⟩),
  (scl [111,21,12], ⟨0, 0, [(12,-1),(21,1),(111,1)]⟩),
  (scl [89,21,16,-96], ⟨96, 1, [(16,1),(21,-1),(89,1)]⟩),
  (scl [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩),
  (scl [101,7,-19], ⟨19, 1, [(7,1),(101,-1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [74,43,16], ⟨0, 0, [(43,1),(74,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [74,45,21,16], ⟨0, 0, [(21,-1),(45,1),(74,1)]⟩),
  (scl [94,47,21,7], ⟨0, 0, [(47,-1),(94,1)]⟩),
  (scl [99,47,21,7], ⟨0, 0, [(21,1),(47,-1),(99,-1)]⟩),
  (scl [53,44,12], ⟨0, 0, [(12,-1),(44,1),(53,1)]⟩),
  (scl [44,16,12,-37], ⟨37, 1, [(12,-1),(16,1),(44,1)]⟩),
  (scl [69,34,12], ⟨0, 0, [(12,1),(34,-1),(69,-1)]⟩),
  (scl [80,154,21], ⟨0, 0, [(21,-3),(80,-3),(154,1)]⟩),
  (scl [72,56,154,21,12], ⟨0, 0, [(12,-1),(21,-1),(56,-1),(72,1),(154,1)]⟩),
  (scl [80,45,21,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(80,-1)]⟩),
  (scl [80,30,21,16,7], ⟨0, 0, [(7,1),(16,1),(21,-2),(30,1),(80,-2)]⟩),
  (scl [80,29,21,7], ⟨0, 0, [(7,1),(21,-1),(29,1),(80,-1)]⟩),
  (scl [34,29,16,7,-19], ⟨19, 1, [(7,1),(16,-1),(29,1),(34,1)]⟩),
  (scl [78,55,30,21,7], ⟨0, 0, [(21,-1),(30,1),(55,1),(78,1)]⟩),
  (scl [78,-60,24,7], ⟨60, 1, [(7,1),(24,-1),(78,1)]⟩),
  (scl [69,42,21], ⟨0, 0, [(21,1),(42,-1),(69,-1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [58,38,16], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [47,25,21,16], ⟨0, 0, [(16,1),(21,-1),(25,-1),(47,1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [75,63,154,21,16,12], ⟨0, 0, [(21,-1),(63,1),(75,-1),(154,1)]⟩),
  (scl [70,149,12,7,-139], ⟨139, 2, [(7,-1),(12,-1),(70,1),(149,1)]⟩),
  (scl [70,114,16,12,7,-139], ⟨139, 1, [(7,1),(12,1),(16,1),(70,1),(114,-1)]⟩),
  (scl [110,21,7,-115], ⟨115, 1, [(7,-1),(21,1),(110,1)]⟩),
  (scl [69,154,16], ⟨0, 0, [(16,-3),(69,-3),(154,1)]⟩),
  (scl [69,25,12,7], ⟨0, 0, [(7,1),(25,-1),(69,-1)]⟩),
  (scl [159,25,16,12,7], ⟨0, 0, [(7,3),(12,1),(16,1),(25,-1),(159,-2)]⟩),
  (scl [73,63,25,16,12,7], ⟨0, 0, [(63,1),(73,1)]⟩),
  (scl [73,62,25,16,12,7], ⟨0, 0, [(25,-1),(62,1),(73,1)]⟩),
  (scl [68,55,30,16], ⟨0, 0, [(30,1),(55,1),(68,1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [126,47,17], ⟨0, 0, [(17,-1),(47,1),(126,1)]⟩),
  (scl [51,26,12], ⟨0, 0, [(12,1),(26,-1),(51,-1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [24,7,-38], ⟨38, 1, [(7,1),(24,-1)]⟩),
  (scl [92,48,21,7,-45], ⟨45, 1, [(7,-1),(21,1),(48,1),(92,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩),
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (scl [140,38,12,-16], ⟨16, 1, [(12,-1),(38,-1),(140,1)]⟩),
  (scl [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (scl [124,21,12,7], ⟨0, 0, [(12,1),(21,-1),(124,-1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [62,66,47,12], ⟨0, 0, [(47,-1),(62,1),(66,1)]⟩),
  (scl [59,66,47,33,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(59,1),(66,1)]⟩),
  (scl [81,142,47,33,21,17,12], ⟨0, 0, [(21,1),(81,1),(142,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [71,59,47,33,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(47,1),(59,1),(71,-1)]⟩),
  (scl [54,81,47,33,21,17,12], ⟨0, 0, [(12,-1),(17,-1),(21,1),(54,1),(81,1)]⟩),
  (scl [60,72,47,33,21,17,12], ⟨0, 0, [(17,-1),(33,1),(60,1),(72,-1)]⟩),
  (scl [48,33,21,17,12], ⟨0, 0, [(12,-1),(17,-1),(21,1),(33,1),(48,1)]⟩),
  (scl [47,38,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(38,1),(47,1)]⟩),
  (scl [66,34,21,12], ⟨0, 0, [(12,1),(21,-1),(34,-1),(66,1)]⟩),
  (scl [159,33,21,123], ⟨0, 0, [(21,-1),(33,1),(123,-1)]⟩),
  (scl [122,159,47,33,21,17,12], ⟨0, 0, [(12,1),(21,-1),(122,-1)]⟩),
  (scl [121,159,47,33,21,17,12], ⟨0, 0, [(12,2),(21,-2),(121,2),(159,-1)]⟩),
  (scl [75,66,33,29], ⟨0, 0, [(29,1),(33,1),(66,-1),(75,-1)]⟩),
  (scl [72,74,33,21,12], ⟨0, 0, [(21,-1),(72,1),(74,1)]⟩),
  (scl [40,25], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,31], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [75,54,47,12,-41], ⟨41, 1, [(12,-1),(47,1),(54,1),(75,1)]⟩),
  (scl [54,126,-75,12], ⟨75, 1, [(12,1),(54,-1),(126,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [75,105,-70,16,7], ⟨70, 1, [(7,1),(16,-1),(75,1),(105,-1)]⟩),
  (scl [103,50,7], ⟨0, 0, [(7,1),(50,-1),(103,-1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [62,90,12,7], ⟨0, 0, [(62,1),(90,-1)]⟩),
  (scl [66,48,17], ⟨0, 0, [(17,-1),(48,1),(66,1)]⟩),
  (scl [51,120,142,12], ⟨0, 0, [(12,1),(51,1),(120,-1),(142,-1)]⟩),
  (scl [77,34,12], ⟨0, 0, [(12,1),(34,-1),(77,-1)]⟩),
  (scl [60,66,50,38,16], ⟨0, 0, [(38,1),(50,1),(60,-1),(66,-1)]⟩),
  (scl [71,57,51,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(57,1),(71,-1)]⟩),
  (scl [57,51,65,49,33,18,12], ⟨0, 0, [(12,1),(18,-2),(57,1),(65,1)]⟩),
  (scl [75,51,59,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(59,1),(75,-1)]⟩),
  (scl [51,59,78,49,33,18,12], ⟨0, 0, [(12,1),(18,-1),(51,-1),(59,1),(78,-1)]⟩),
  (scl [60,72,49,33,17,12], ⟨0, 0, [(12,1),(17,-1),(49,-1),(60,1),(72,-1)]⟩),
  (scl [60,66,50,49,33,17,12], ⟨0, 0, [(12,1),(17,-1),(49,-1),(50,-1),(60,1),(66,1)]⟩),
  (scl [75,59,50,49,33,17,12], ⟨0, 0, [(33,-1),(50,1),(59,-1),(75,1)]⟩),
  (scl [74,59,50,49,33,17,12], ⟨0, 0, [(17,-1),(33,1),(50,-1),(59,1),(74,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [60,75,51,33], ⟨0, 0, [(33,1),(51,1),(60,1),(75,-1)]⟩),
  (scl [57,66,12], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [62,105,97,49,33], ⟨0, 0, [(33,1),(49,1),(62,1),(97,-1),(105,1)]⟩),
  (scl [62,65,46,12], ⟨0, 0, [(46,-1),(62,1),(65,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [51,47,41,38,12], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [51,29,18,12], ⟨0, 0, [(12,1),(18,-1),(29,1),(51,-1)]⟩),
  (scl [71,51,81,38,12], ⟨0, 0, [(38,1),(51,-1),(71,-1),(81,1)]⟩),
  (scl [51,47,45,30,12], ⟨0, 0, [(12,1),(30,1),(45,-1),(47,-1),(51,-1)]⟩),
  (scl [51,27,12], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [51,49,42,38,12], ⟨0, 0, [(12,1),(38,1),(42,-1),(49,-1),(51,-1)]⟩),
  (scl [51,30,18,12], ⟨0, 0, [(12,1),(18,-1),(30,1),(51,-1)]⟩),
  (scl [51,31,18,12], ⟨0, 0, [(12,1),(18,-1),(31,1),(51,-1)]⟩),
  (scl [72,62,49,29,7], ⟨0, 0, [(29,1),(49,-1),(62,-1),(72,1)]⟩),
  (scl [70,59,46,29,7], ⟨0, 0, [(29,1),(46,1),(59,-1),(70,1)]⟩),
  (scl [65,59,46,29,7], ⟨0, 0, [(29,1),(46,1),(59,-1),(65,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [72,59,46,29,12,7], ⟨0, 0, [(12,-1),(46,1),(59,-1),(72,1)]⟩),
  (scl [59,78,49,44,29,7], ⟨0, 0, [(29,1),(44,1),(49,-1),(59,-1),(78,1)]⟩),
  (scl [72,62,46,29,7], ⟨0, 0, [(29,1),(46,1),(62,-1),(72,1)]⟩),
  (scl [72,59,49,29,12,7], ⟨0, 0, [(7,1),(12,-1),(29,1),(59,-2),(72,2)]⟩),
  (scl [51,49,24,18,12,7], ⟨0, 0, [(7,1),(12,1),(18,-1),(24,-1),(51,-1)]⟩),
  (scl [51,154,47,41,16], ⟨0, 0, [(16,-1),(41,1),(47,-1),(51,-1),(154,1)]⟩),
  (scl [51,105,49,33,17,12,7], ⟨0, 0, [(7,1),(17,-1),(49,-1),(51,1),(105,-1)]⟩),
  (scl [51,98,49,33,18,12,7], ⟨0, 0, [(7,1),(18,-1),(98,-1)]⟩),
  (scl [51,54,97,49,33,18,12,7], ⟨0, 0, [(7,1),(18,-1),(97,-1)]⟩),
  (scl [62,68,47,12], ⟨0, 0, [(12,-1),(47,1),(62,-1),(68,1)]⟩),
  (scl [51,105,29,12], ⟨0, 0, [(29,1),(51,-1),(105,1)]⟩),
  (scl [62,51,81,30,7], ⟨0, 0, [(30,1),(51,-1),(62,-1),(81,1)]⟩),
  (scl [75,66,24,12,7,-140], ⟨140, 1, [(7,1),(12,1),(24,-1),(66,1),(75,1)]⟩),
  (scl [51,91,-66,7], ⟨66, 1, [(7,1),(51,-1),(91,-1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [80,104,154,7], ⟨0, 0, [(7,-1),(80,-1),(104,1),(154,1)]⟩),
  (scl [70,77,16], ⟨0, 0, [(70,1),(77,-1)]⟩),
  (scl [-91,84,50], ⟨91, 1, [(50,1),(84,-1)]⟩),
  (scl [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [74,68,24,12,7], ⟨0, 0, [(68,1),(74,1)]⟩),
  (scl [46,31,12,7], ⟨0, 0, [(31,1),(46,1)]⟩),
  (scl [50,46,26,12,7], ⟨0, 0, [(26,-1),(46,1),(50,1)]⟩),
  (scl [50,49,26,12,7], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [75,36], ⟨0, 0, [(36,1),(75,-1)]⟩),
  (scl [71,56,48,12], ⟨0, 0, [(48,-1),(56,1),(71,-1)]⟩),
  (scl [60,81,48,24,21,17,12,7], ⟨0, 0, [(12,-1),(17,-1),(21,2),(48,1),(60,-1),(81,1)]⟩),
  (scl [59,97,47,44,21,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-1),(21,-1),(44,-1),(59,1),(97,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [59,100,47,44,21,17,12,7], ⟨0, 0, [(12,2),(17,-1),(44,-3),(47,-1),(59,2),(100,-2)]⟩),
  (scl [54,81,49,44,21,17,12], ⟨0, 0, [(12,-1),(17,-1),(21,1),(54,1),(81,1)]⟩),
  (scl [71,55,49,21,12], ⟨0, 0, [(21,1),(49,-1),(55,-1),(71,-1)]⟩),
  (scl [62,66,49,21,12], ⟨0, 0, [(21,-1),(49,1),(62,1),(66,1)]⟩),
  (scl [71,59,49,44,17,12], ⟨0, 0, [(12,1),(17,-1),(49,-1),(59,1),(71,-1)]⟩),
  (scl [59,66,49,44,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(59,1),(66,1)]⟩),
  (scl [63,66,49,44,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(63,1),(66,1)]⟩),
  (scl [59,97,49,44,21,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-1),(21,-1),(44,-1),(59,1),(97,-1)]⟩),
  (scl [59,100,49,44,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-2),(49,-1),(59,1),(100,-1)]⟩),
  (scl [112,159,49,44,17,12], ⟨0, 0, [(12,1),(17,-1),(112,-1)]⟩),
  (scl [115,49,44,17,12], ⟨0, 0, [(12,1),(17,-1),(115,-1)]⟩),
  (scl [114,49,44,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-2),(114,-1)]⟩),
  (scl [108,159,49,44,21,17,12], ⟨0, 0, [(12,1),(21,-1),(49,1),(108,-1)]⟩),
  (scl [109,159,44,21,17,12], ⟨0, 0, [(12,2),(17,-2),(21,-2),(44,-1),(109,-2),(159,1)]⟩),
  (scl [106,159,49,44,17,12], ⟨0, 0, [(12,1),(49,1),(106,1),(159,-1)]⟩),
  (scl [126,49,44,21,17], ⟨0, 0, [(17,-1),(21,1),(126,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [48,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [72,62,41,38], ⟨0, 0, [(38,1),(41,1),(62,-1),(72,1)]⟩),
  (scl [70,62,47,21,12], ⟨0, 0, [(21,1),(47,-1),(62,1),(70,-1)]⟩),
  (scl [54,47,41,38,21,12,7,-149], ⟨149, 1, [(7,1),(12,4),(21,2),(38,2),(41,4),(47,-2),(54,-1)]⟩),
  (scl [71,57,41,38,21,12], ⟨0, 0, [(38,1),(41,1),(57,1),(71,-1)]⟩),
  (scl [60,80,47,41,38,12], ⟨0, 0, [(38,1),(41,2),(47,-1),(60,1),(80,-1)]⟩),
  (scl [54,81,47,33,29,21,12,7], ⟨0, 0, [(12,1),(21,-2),(29,1),(33,1),(47,1),(54,-1),(81,-1)]⟩),
  (scl [59,122,33,29,21,12,7], ⟨0, 0, [(21,-1),(29,2),(33,1),(122,-1)]⟩),
  (scl [121,59,33,29,21,12,7], ⟨0, 0, [(21,-1),(29,2),(33,1),(121,1)]⟩),
  (scl [59,33,29,21,12,7,123], ⟨0, 0, [(21,-1),(29,1),(33,1),(123,-1)]⟩),
  (scl [60,71,46,12], ⟨0, 0, [(46,1),(60,1),(71,-1)]⟩),
  (scl [71,57,46,29,21,12,7], ⟨0, 0, [(29,1),(46,1),(57,1),(71,-1)]⟩),
  (scl [54,81,46,33,29,21,12,7], ⟨0, 0, [(21,-1),(29,1),(33,1),(46,1),(54,-1),(81,-1)]⟩),
  (scl [62,81,33,29,21,12,7], ⟨0, 0, [(12,1),(21,-1),(62,1),(81,-1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [63,81,46,33,29,21,12,7], ⟨0, 0, [(21,-1),(29,2),(33,1),(46,1),(63,1),(81,-1)]⟩),
  (scl [66,81,46,33,29,7], ⟨0, 0, [(46,1),(66,-1),(81,-1)]⟩),
  (scl [81,55,46,33,29,12,7], ⟨0, 0, [(29,1),(33,1),(46,1),(55,-1),(81,-1)]⟩),
  (scl [56,81,46,33,29,12,7], ⟨0, 0, [(29,1),(33,1),(46,1),(56,1),(81,-1)]⟩),
  (scl [54,81,49,33,29,21,12,7], ⟨0, 0, [(7,1),(21,-1),(29,1),(33,1),(49,-1),(54,-1),(81,-1)]⟩),
  (scl [57,81,49,33,29,12,7], ⟨0, 0, [(29,2),(33,1),(49,-1),(57,1),(81,-1)]⟩),
  (scl [34,24,7,-19], ⟨19, 1, [(7,1),(24,-1),(34,1)]⟩),
  (scl [71,57,34,30,21,12,7], ⟨0, 0, [(30,1),(34,1),(57,1),(71,-1)]⟩),
  (scl [60,-61,34,12], ⟨61, 1, [(12,-1),(34,1),(60,1)]⟩),
  (scl [59,48,34,29,21,12,7], ⟨0, 0, [(7,1),(12,1),(21,-1),(29,1),(34,-1),(48,-1),(59,-1)]⟩),
  (scl [55,34,29,21,12,7,-137], ⟨137, 1, [(7,2),(12,2),(21,1),(29,1),(34,1),(55,-1)]⟩),
  (scl [55,34,29,21,12,7,-135], ⟨135, 1, [(7,3),(12,2),(21,1),(29,2),(34,2),(55,-1)]⟩),
  (scl [71,57,48,29,12,7], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [57,69,48,29,12,7], ⟨0, 0, [(48,1),(57,1),(69,-1)]⟩),
  (scl [54,122,48,33,29,21,12,7], ⟨0, 0, [(21,-1),(29,2),(33,1),(122,-1)]⟩),
  (scl [121,54,48,33,29,21,12,7], ⟨0, 0, [(21,-1),(29,2),(33,1),(121,1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [54,48,33,29,21,12,7,123], ⟨0, 0, [(33,1),(48,1),(123,-1)]⟩),
  (scl [126,33,29,21,7], ⟨0, 0, [(21,-1),(29,1),(33,1),(126,-1)]⟩),
  (scl [78,55,33,21], ⟨0, 0, [(33,1),(55,-1),(78,-1)]⟩),
  (scl [73,55,33,29,21,12,7], ⟨0, 0, [(29,1),(33,1),(55,-1),(73,1)]⟩),
  (scl [60,80,48,41,38,12], ⟨0, 0, [(38,1),(41,2),(48,1),(60,1),(80,-1)]⟩),
  (scl [73,48,21], ⟨0, 0, [(48,1),(73,1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [73,51,47], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [74,65,50,33,12], ⟨0, 0, [(33,-1),(50,1),(65,1),(74,-1)]⟩),
  (scl [49,26,16], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [56,68,25,16,7], ⟨0, 0, [(16,1),(25,-1),(56,-1),(68,1)]⟩),
  (scl [68,171,154,42], ⟨0, 0, [(42,1),(68,1),(154,2),(171,-1)]⟩),
  (scl [70,171,154,42], ⟨0, 0, [(42,-2),(70,-2),(154,-1),(171,1)]⟩),
  (scl [65,171,154,39,12], ⟨0, 0, [(39,1),(65,1),(154,-1),(171,1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [73,171,154,39,16,12], ⟨0, 0, [(39,1),(73,1),(154,-1),(171,1)]⟩),
  (scl [99,34,16,12,7], ⟨0, 0, [(12,1),(34,-1),(99,-1)]⟩),
  (scl [97,55,154,16,12,7], ⟨0, 0, [(7,-1),(12,-1),(16,-1),(55,1),(97,1),(154,1)]⟩),
  (scl [94,55,47,34,16,12,7], ⟨0, 0, [(47,-1),(94,1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [98,50,41,16,7], ⟨0, 0, [(7,-1),(50,1),(98,1)]⟩),
  (scl [105,50,7], ⟨0, 0, [(7,-1),(50,1),(105,1)]⟩),
  (scl [7,6], ⟨0, 0, [(6,-1),(7,1)]⟩),
  (scl [51,53,35], ⟨0, 0, [(35,-1),(53,1)]⟩),
  (scl [62,68,50,49,29,12,7], ⟨0, 0, [(29,1),(49,-1),(62,-1),(68,1)]⟩),
  (scl [75,59,50,49,44,29,7], ⟨0, 0, [(29,1),(44,1),(49,-1),(50,1),(59,-1),(75,1)]⟩),
  (scl [59,68,50,49,29,12,7], ⟨0, 0, [(29,3),(49,-1),(50,1),(59,-1),(68,1)]⟩),
  (scl [59,68,50,46,29,12,7], ⟨0, 0, [(12,-1),(46,1),(50,1),(59,-1),(68,1)]⟩),
  (scl [62,68,50,46,29,12,7], ⟨0, 0, [(29,2),(46,1),(50,1),(62,-1),(68,1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [62,86,50,46,29,12,7], ⟨0, 0, [(29,2),(46,1),(50,1),(62,-1),(86,1)]⟩),
  (scl [62,85,50,46,29], ⟨0, 0, [(29,1),(46,1),(50,1),(62,-1),(85,1)]⟩),
  (scl [62,82,29,12,7], ⟨0, 0, [(29,1),(62,1),(82,1)]⟩),
  (scl [93,46,44,29,12,7], ⟨0, 0, [(29,2),(44,-1),(46,1),(93,1)]⟩),
  (scl [87,50,46,44,29,12,7], ⟨0, 0, [(29,3),(44,-1),(46,1),(50,1),(87,1)]⟩),
  (scl [62,88,29,12,7], ⟨0, 0, [(29,1),(62,1),(88,-1)]⟩),
  (scl [54,85,50,29], ⟨0, 0, [(29,1),(50,1),(54,1),(85,1)]⟩),
  (scl [54,86,50,29,12,7], ⟨0, 0, [(29,2),(50,1),(54,1),(86,1)]⟩),
  (scl [54,82,46,29,12,7], ⟨0, 0, [(29,1),(46,1),(54,-1),(82,1)]⟩),
  (scl [54,88,46,29,12,7], ⟨0, 0, [(29,1),(46,1),(54,-1),(88,-1)]⟩),
  (scl [54,90,46,12,7], ⟨0, 0, [(46,1),(54,-1),(90,-1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [99,49,7], ⟨0, 0, [(49,1),(99,-1)]⟩),
  (scl [94,49,7], ⟨0, 0, [(49,1),(94,1)]⟩),
  (scl [73,142,17], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [62,66,29,21,17,12,7], ⟨0, 0, [(12,1),(17,-1),(21,-1),(62,1),(66,1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [63,66,29,21,12,7], ⟨0, 0, [(21,-1),(63,1),(66,1)]⟩),
  (scl [73,56,21,12], ⟨0, 0, [(56,1),(73,1)]⟩),
  (scl [71,56,29,21,7], ⟨0, 0, [(7,-1),(21,1),(29,-1),(56,1),(71,-1)]⟩),
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩),
  (scl [74,80,41,24,12,7], ⟨0, 0, [(7,1),(24,-1),(41,1),(74,-1),(80,-1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-22],[173,181]),
  (scl [-43,-26],[174,173,182]),
  (scl [-34,-31],[173,183]),
  (scl [-43,-31,-21],[174,173,184]),
  (scl [-45,-31],[174,173,185]),
  (scl [-28,127],[173,186]),
  (scl [-51,-21,28],[173,187]),
  (scl [-24,-16,140],[174,173,188]),
  (scl [-41,-36,-21],[174,190]),
  (scl [-32],[174,191]),
  (scl [-33,-16,127],[174,192]),
  (scl [-16,92],[173,194]),
  (scl [-23,28],[174,195]),
  (scl [-38,24],[173,196]),
  (scl [-43,-27],[174,173,197]),
  (scl [-48,-25,-21],[174,173,198]),
  (scl [-39,-24],[173,204]),
  (scl [-43,-24,-21],[174,173,205]),
  (scl [-39,-30,-17],[173,207]),
  (scl [-46,-25],[174,173,208]),
  (scl [-51,-25,-20,-17],[173,211]),
  (scl [-51,-27,-17],[173,212]),
  (scl [-35,-30,-20],[173,213]),
  (scl [-45,-26],[173,214]),
  (scl [-51,-25,-20,-16],[174,173,217]),
  (scl [-2],[173,219]),
  (scl [-47,-26,-16],[174,173,220]),
  (scl [-39,-26],[173,221])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-41,-26],[174,173,222]),
  (scl [-44,-25],[174,173,224]),
  (scl [-41,-36],[174,225]),
  (scl [-49,-36,-16],[174,226]),
  (scl [-46,-36,-16],[174,227]),
  (scl [-49,-35,-16],[174,228]),
  (scl [-75,-55,-16],[174,233]),
  (scl [-75,-57,-140,-16],[174,234]),
  (scl [-60,-75,-140,-50,-16],[174,235]),
  (scl [-75,-62,-140,-50,-41,-16],[174,236]),
  (scl [-75,-63,-50,-16],[174,237]),
  (scl [-72,-55,-50],[174,238]),
  (scl [-72,-56,-50],[174,239]),
  (scl [-57,-68],[174,240]),
  (scl [-78,-55,-50,-16],[174,241]),
  (scl [-60,-70],[174,242]),
  (scl [-63,-66,-50],[174,243]),
  (scl [-72,-63],[174,244]),
  (scl [-73,-63,-140,-16],[174,245]),
  (scl [-76,-63,-140,-50,-16],[174,246]),
  (scl [-77,-63,-140,-16],[174,247]),
  (scl [-63,-78,-16],[174,248]),
  (scl [-73,-54,-16],[174,249]),
  (scl [-51,-98,-140,-41,-16],[173,250]),
  (scl [-72,-51,-56],[174,251]),
  (scl [-78,91,-16],[173,252]),
  (scl [-62,-81,-48,-45],[174,256]),
  (scl [-81,-102,-140],[173,257])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-104,-81],[173,258]),
  (scl [-81,-140,-48,-16,135],[174,173,259]),
  (scl [-140,29],[174,173,260]),
  (scl [-45,34],[174,261]),
  (scl [-81,61,-48,-45,-16],[174,262]),
  (scl [-81,-48,-45,-16],[172,264]),
  (scl [-81,-140,-21,137],[174,173,266]),
  (scl [-149,-137,66,-21],[174,173,267]),
  (scl [60,-137,-135],[174,173,268]),
  (scl [-140,-137],[172,174,173,270]),
  (scl [-140,-49,114],[174,173,271]),
  (scl [-73,99],[173,272]),
  (scl [-73,83,-16],[173,273]),
  (scl [-139,137],[174,173,274]),
  (scl [-136,-16,139],[174,173,275]),
  (scl [-100,-140,-41,-16,139],[173,276]),
  (scl [-94,-41,-16],[173,277]),
  (scl [-60,-66,-21],[174,278]),
  (scl [-75,-95],[173,279]),
  (scl [-95,-55,-16],[174,173,281]),
  (scl [-60,-140,-41,-21,168],[174,173,282]),
  (scl [-60,-140,-41,151],[174,173,283]),
  (scl [-60,-140,-41,-16,150],[174,173,284]),
  (scl [-60,-140,-41,152],[174,173,285]),
  (scl [-60,-140,-41,169],[174,173,286]),
  (scl [-60,-140,-41,153],[174,287]),
  (scl [60,-152,-140,-41],[174,173,288]),
  (scl [-97,60,-140,-21,-16],[174,173,289])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-95,-41,-21,-16],[173,290]),
  (scl [-96,-41,-21,-16],[173,291]),
  (scl [-76,-63,-21,-16],[174,292]),
  (scl [-99,-41,-16],[173,293]),
  (scl [-56,-140,-42,-16,150],[174,173,294]),
  (scl [-42,-21,34],[174,295]),
  (scl [-56,-140,-42,153],[174,296]),
  (scl [-62,-140,-16,152],[174,173,297]),
  (scl [-62,-140,-16,150],[174,173,298]),
  (scl [-62,-140,-16,153],[174,299]),
  (scl [-70,-56],[174,301]),
  (scl [-72,-80,-56,-42],[174,302]),
  (scl [-72,-57],[174,305]),
  (scl [-60,-140,-135,34],[173,309]),
  (scl [-55,-140,-135,-42,45],[174,173,310]),
  (scl [-80,-55,-16],[174,311]),
  (scl [-76,-57,-16],[174,313]),
  (scl [-105,-78,-140,55,-16],[174,173,314]),
  (scl [-80,-103],[173,315]),
  (scl [-80,-102],[173,316]),
  (scl [-80,-104,-140],[173,317]),
  (scl [-80,-105,-153],[173,318]),
  (scl [-51,-105,-140],[173,319]),
  (scl [-81,-118],[174,173,321]),
  (scl [-105,-20],[173,323]),
  (scl [-63,-68,-20],[174,324]),
  (scl [-79,-56,-140,-41],[174,325]),
  (scl [-80,-56,-140,-41],[174,326])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-56,-81,-41],[174,327]),
  (scl [-75,-97,-140],[173,328]),
  (scl [-70,-55],[174,329]),
  (scl [-65,-55],[174,330]),
  (scl [-79,-55,-140,-41],[174,331]),
  (scl [-54,-140,-41,-16,136],[174,173,334]),
  (scl [-54,-45],[174,335]),
  (scl [-52],[174,336]),
  (scl [-58,-29],[173,337]),
  (scl [-71,-57,-47,-29],[174,173,338]),
  (scl [-71,-56,-47],[174,339]),
  (scl [-53,-29,-16],[173,340]),
  (scl [-59,-29,-16],[173,341]),
  (scl [-70,-34],[174,342]),
  (scl [-58,-30,-16],[173,343]),
  (scl [-56,-68,-30,-16],[173,344]),
  (scl [-59,-30],[173,345]),
  (scl [-72,-62,-34,-30],[174,173,346]),
  (scl [-105,-50,-29],[174,347]),
  (scl [-44,-29,-17],[174,173,349]),
  (scl [-62,-67,-42],[174,350]),
  (scl [-72,-62,-17],[174,351]),
  (scl [-54,-29,-17],[173,352]),
  (scl [-60,-29,-17],[173,353]),
  (scl [-64,-29,-17],[174,173,354]),
  (scl [-74,-55],[174,355]),
  (scl [-75,-55],[174,356]),
  (scl [-53,-25],[173,357])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-53,-24],[173,358]),
  (scl [-59,-25],[173,359]),
  (scl [-58,-25,-17],[173,360]),
  (scl [-59,-24],[173,361]),
  (scl [-58,-24],[173,362]),
  (scl [-74,-56],[174,363]),
  (scl [-54,-24,-17],[173,364]),
  (scl [-63,-68,-42,-25],[173,365]),
  (scl [-69,-24],[174,173,366]),
  (scl [-60,-72,-24],[173,367]),
  (scl [-60,-25],[173,368]),
  (scl [-60,-73],[174,369]),
  (scl [-60,-77],[174,370]),
  (scl [-63,-78],[174,371]),
  (scl [-70,-62,-24,-17],[174,173,373]),
  (scl [-62,-68,-42,-25],[173,374]),
  (scl [-62,-66,-50,-17],[174,375]),
  (scl [-50,-27,-17],[174,173,376]),
  (scl [-51,-56,-78],[174,379]),
  (scl [-51,-78,-55],[174,380]),
  (scl [-75,-63,-50],[174,381]),
  (scl [-75,-63,-51],[174,382]),
  (scl [-73,-63,-30,-16],[174,173,383]),
  (scl [-60,-75,-50,-30],[173,384]),
  (scl [-50,-27,-16],[174,173,387]),
  (scl [-62,-102,-50,-16],[174,173,388]),
  (scl [-63,-81,-50,-41],[174,389]),
  (scl [-127],[174,176,391])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-28],[1053,891]),
  (scl [-23],[1054,898]),
  (scl [-80,-50],[172,392]),
  (scl [-77,-16,89],[173,393]),
  (scl [-51,-78,-95],[173,395]),
  (scl [-74,84,-16],[173,397]),
  (scl [74,-96],[173,398]),
  (scl [-51,74,-100],[173,399]),
  (scl [-45,-25],[173,400]),
  (scl [-44,-24],[173,401]),
  (scl [-64,-24],[173,402]),
  (scl [-81,-103],[173,422]),
  (scl [-51,-26,-17],[173,423]),
  (scl [-3],[173,438]),
  (scl [-4],[173,439]),
  (scl [-44,-35],[174,447]),
  (scl [-5],[174,449]),
  (scl [-49,-25],[173,452]),
  (scl [-40,-26],[174,173,453]),
  (scl [-44,-26],[173,455]),
  (scl [-44,-29,-18],[173,456]),
  (scl [-34,-17],[176,477]),
  (scl [-102,-42,-17],[173,497]),
  (scl [-70,-17,159],[173,498]),
  (scl [-51,-103],[173,500]),
  (scl [-142,159],[173,503]),
  (scl [-104,-20],[173,504]),
  (scl [-98,-47],[173,509])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-98,-21],[173,513]),
  (scl [-70,-25],[173,517]),
  (scl [-65,-25],[173,518]),
  (scl [-58,-30],[173,519]),
  (scl [-78,-100],[173,524]),
  (scl [-48,-29,-20],[174,173,531]),
  (scl [-81,-102,-42,-20,-16],[173,533]),
  (scl [-41,-30,-20],[174,173,534]),
  (scl [-41,-27],[174,173,535]),
  (scl [-35,-31,-20],[173,536]),
  (scl [-39,-30,-20],[173,537]),
  (scl [-43,-25,-20],[174,173,538]),
  (scl [-49,-30,-17],[174,173,539]),
  (scl [-57,-65,-29],[174,173,540]),
  (scl [-73,-56,-16],[174,541]),
  (scl [-60,-68,-29],[173,542]),
  (scl [-71,-102,-48,-17],[173,544]),
  (scl [-57,-81,-16],[174,545]),
  (scl [-44,-36],[174,546]),
  (scl [-62,-65,-49],[174,547]),
  (scl [-102,-33,-20,-17],[174,173,548]),
  (scl [-49,-24,-17],[174,173,549]),
  (scl [-48,-24,-20],[174,173,550]),
  (scl [-60,-71,-102,-24,-20,-17],[174,173,551]),
  (scl [-71,-56,-24,-20,-17],[173,552]),
  (scl [-55,-24,-20],[173,553]),
  (scl [-42,-24,-20],[173,554]),
  (scl [-72,-62,-49,-24],[173,556])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-49,-24,-20],[174,173,557]),
  (scl [-49,-31],[173,558]),
  (scl [-49,-29,-20],[173,559]),
  (scl [-49,-30,-20],[173,560]),
  (scl [-51,-102],[173,561]),
  (scl [-116,-51],[174,173,562]),
  (scl [-51,-117],[174,173,563]),
  (scl [-51,-119,-49,-20],[174,173,564]),
  (scl [-54,70],[174,565]),
  (scl [-51,-24,-20,-17],[174,567]),
  (scl [-58,142],[174,568]),
  (scl [-51,-118,-49,-20],[174,569]),
  (scl [-60,-71,-49],[174,570]),
  (scl [-48,-35],[174,571]),
  (scl [-48,-30,-20],[174,572]),
  (scl [-105,-119],[174,573]),
  (scl [-142,54,-17],[174,574]),
  (scl [-62,-78,-17],[174,576]),
  (scl [-59,-78,-49,-33,-17],[174,577]),
  (scl [-120,-20],[174,579]),
  (scl [-92,-17],[173,583]),
  (scl [-40,-27,-20],[174,173,602]),
  (scl [-73,-34,-16],[174,604]),
  (scl [-51,-34,-20,-16],[174,605]),
  (scl [-49,-27,-16],[174,606]),
  (scl [-49,-26,-16],[174,607]),
  (scl [-72,-91],[173,618]),
  (scl [-70,-83],[173,625])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-70,-89],[173,626]),
  (scl [-42,-25,-21],[173,627]),
  (scl [-70,-91,-29],[174,629]),
  (scl [-65,-83],[173,630]),
  (scl [-105,-48,-39,-16],[174,173,631]),
  (scl [-140,-16,38],[174,632]),
  (scl [-51,-104,-140,137],[174,633]),
  (scl [-49,-36,-21],[174,634]),
  (scl [-36,-21,31],[173,635]),
  (scl [-35,-21,25],[173,636]),
  (scl [-29,-16,38],[173,637]),
  (scl [-34,45],[174,638]),
  (scl [-74,-63,-21,-16],[174,642]),
  (scl [-67,55],[174,643]),
  (scl [-68,63,-21],[174,644]),
  (scl [-62,-81,-21,-16],[174,645]),
  (scl [-62,-30,-16,171],[174,173,646]),
  (scl [-30,-16,154],[174,173,647]),
  (scl [-25,39],[173,648]),
  (scl [-61],[172,174,649]),
  (scl [-107,-21,94],[174,650]),
  (scl [-111,-21],[174,651]),
  (scl [-101],[173,175,654]),
  (scl [-71,-16],[172,655]),
  (scl [-94,-47,-21],[173,658]),
  (scl [-99,-47,-21],[173,659]),
  (scl [-53,-44],[174,660]),
  (scl [-44,-16],[174,176,661])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-69,-34],[174,662]),
  (scl [-72,-56,-154,-21],[174,664]),
  (scl [-80,-30,-21,-16],[173,666]),
  (scl [-80,-29,-21],[173,667]),
  (scl [-34,-29,-16],[173,175,668]),
  (scl [-78,-55,-30,-21],[173,669]),
  (scl [-78,60,-24],[173,670]),
  (scl [-75,-63,-154,-21,-16],[174,678]),
  (scl [-70,-149,139],[174,173,679]),
  (scl [-70,-114,-16,139],[174,173,680]),
  (scl [-110,-21,115],[173,681]),
  (scl [-69,-25],[174,173,683]),
  (scl [-159,-25,-16],[174,173,684]),
  (scl [-73,-63,-25,-16],[174,173,685]),
  (scl [-73,-62,-25,-16],[174,173,686]),
  (scl [-51,-26],[174,690]),
  (scl [-24,38],[173,692]),
  (scl [-92,-48,-21,45],[173,693]),
  (scl [-140,-38,16],[174,698]),
  (scl [-125,-21],[174,699]),
  (scl [-124,-21],[174,173,700]),
  (scl [-62,-66,-47],[174,702]),
  (scl [-59,-66,-47,-33,-21,-17],[174,703]),
  (scl [-81,-142,-47,-33,-21,-17],[174,704]),
  (scl [-71,-59,-47,-33,-21,-17],[174,705]),
  (scl [-54,-81,-47,-33,-21,-17],[174,706]),
  (scl [-60,-72,-47,-33,-21,-17],[174,707]),
  (scl [-48,-33,-21,-17],[174,708])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-47,-38,-21,-17],[174,709]),
  (scl [-66,-34,-21],[174,710]),
  (scl [-122,-159,-47,-33,-21,-17],[174,712]),
  (scl [-121,-159,-47,-33,-21,-17],[174,713]),
  (scl [-72,-74,-33,-21],[174,715]),
  (scl [-75,-54,-47,41],[174,719]),
  (scl [-54,-126,75],[174,720]),
  (scl [-75,-105,70,-16],[173,721]),
  (scl [-103,-50],[173,722]),
  (scl [-62,-90],[174,173,724]),
  (scl [-51,-120,-142],[174,726]),
  (scl [-77,-34],[174,727]),
  (scl [-71,-57,-51,-49,-33,-18],[174,729]),
  (scl [-57,-51,-65,-49,-33,-18],[174,730]),
  (scl [-75,-51,-59,-49,-33,-18],[174,731]),
  (scl [-51,-59,-78,-49,-33,-18],[174,732]),
  (scl [-60,-72,-49,-33,-17],[174,733]),
  (scl [-60,-66,-50,-49,-33,-17],[174,734]),
  (scl [-75,-59,-50,-49,-33,-17],[174,735]),
  (scl [-74,-59,-50,-49,-33,-17],[174,736]),
  (scl [-57,-66],[174,738]),
  (scl [-62,-65,-46],[174,740]),
  (scl [-51,-47,-41,-38],[174,742]),
  (scl [-51,-29,-18],[174,743]),
  (scl [-71,-51,-81,-38],[174,744]),
  (scl [-51,-47,-45,-30],[174,745]),
  (scl [-51,-27],[174,746]),
  (scl [-51,-49,-42,-38],[174,747])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-51,-30,-18],[174,748]),
  (scl [-51,-31,-18],[174,749]),
  (scl [-72,-62,-49,-29],[173,750]),
  (scl [-70,-59,-46,-29],[173,751]),
  (scl [-65,-59,-46,-29],[173,752]),
  (scl [-72,-59,-46,-29],[174,173,753]),
  (scl [-59,-78,-49,-44,-29],[173,754]),
  (scl [-72,-62,-46,-29],[173,755]),
  (scl [-72,-59,-49,-29],[174,173,756]),
  (scl [-51,-49,-24,-18],[174,173,757]),
  (scl [-51,-105,-49,-33,-17],[174,173,759]),
  (scl [-51,-98,-49,-33,-18],[174,173,760]),
  (scl [-51,-54,-97,-49,-33,-18],[174,173,761]),
  (scl [-62,-68,-47],[174,762]),
  (scl [-51,-105,-29],[174,763]),
  (scl [-62,-51,-81,-30],[173,764]),
  (scl [-75,-66,-24,140],[174,173,765]),
  (scl [-51,-91,66],[173,766]),
  (scl [-80,-104,-154],[173,769]),
  (scl [-74,-68,-24],[174,173,775]),
  (scl [-46,-31],[174,173,776]),
  (scl [-50,-46,-26],[174,173,777]),
  (scl [-50,-49,-26],[174,173,778]),
  (scl [-71,-56,-48],[174,782]),
  (scl [-60,-81,-48,-24,-21,-17],[174,173,783]),
  (scl [-59,-97,-47,-44,-21,-17],[174,173,784]),
  (scl [-59,-100,-47,-44,-21,-17],[174,173,785]),
  (scl [-54,-81,-49,-44,-21,-17],[174,786])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-71,-55,-49,-21],[174,787]),
  (scl [-62,-66,-49,-21],[174,788]),
  (scl [-71,-59,-49,-44,-17],[174,789]),
  (scl [-59,-66,-49,-44,-21,-17],[174,790]),
  (scl [-63,-66,-49,-44,-21,-17],[174,791]),
  (scl [-59,-97,-49,-44,-21,-17],[174,173,792]),
  (scl [-59,-100,-49,-44,-17],[174,173,793]),
  (scl [-112,-159,-49,-44,-17],[174,794]),
  (scl [-115,-49,-44,-17],[174,795]),
  (scl [-114,-49,-44,-17],[174,173,796]),
  (scl [-108,-159,-49,-44,-21,-17],[174,797]),
  (scl [-109,-159,-44,-21,-17],[174,798]),
  (scl [-106,-159,-49,-44,-17],[174,799]),
  (scl [-70,-62,-47,-21],[174,805]),
  (scl [-54,-47,-41,-38,-21,149],[174,173,806]),
  (scl [-71,-57,-41,-38,-21],[174,807]),
  (scl [-60,-80,-47,-41,-38],[174,808]),
  (scl [-54,-81,-47,-33,-29,-21],[174,173,809]),
  (scl [-59,-122,-33,-29,-21],[174,173,810]),
  (scl [-121,-59,-33,-29,-21],[174,173,811]),
  (scl [-59,-33,-29,-21,-123],[174,173,812]),
  (scl [-60,-71,-46],[174,813]),
  (scl [-71,-57,-46,-29,-21],[174,173,814]),
  (scl [-54,-81,-46,-33,-29,-21],[174,173,815]),
  (scl [-62,-81,-33,-29,-21],[174,173,816]),
  (scl [-63,-81,-46,-33,-29,-21],[174,173,817]),
  (scl [-66,-81,-46,-33,-29],[173,818]),
  (scl [-81,-55,-46,-33,-29],[174,173,819])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-56,-81,-46,-33,-29],[174,173,820]),
  (scl [-54,-81,-49,-33,-29,-21],[174,173,821]),
  (scl [-57,-81,-49,-33,-29],[174,173,822]),
  (scl [-34,-24],[173,175,823]),
  (scl [-71,-57,-34,-30,-21],[174,173,824]),
  (scl [-60,-34],[1157,174,825]),
  (scl [-59,-48,-34,-29,-21],[174,173,826]),
  (scl [-55,-34,-29,-21,137],[174,173,827]),
  (scl [-55,-34,-29,-21,135],[174,173,828]),
  (scl [-71,-57,-48,-29],[174,173,829]),
  (scl [-57,-69,-48,-29],[174,173,830]),
  (scl [-54,-122,-48,-33,-29,-21],[174,173,831]),
  (scl [-121,-54,-48,-33,-29,-21],[174,173,832]),
  (scl [-54,-48,-33,-29,-21,-123],[174,173,833]),
  (scl [-126,-33,-29,-21],[173,834]),
  (scl [-73,-55,-33,-29,-21],[174,173,836]),
  (scl [-60,-80,-48,-41,-38],[174,837]),
  (scl [-74,-65,-50,-33],[174,843]),
  (scl [-56,-68,-25,-16],[173,845]),
  (scl [-65,-171,-154,-39],[174,848]),
  (scl [-73,-171,-154,-39,-16],[174,849]),
  (scl [-99,-34,-16],[174,173,850]),
  (scl [-97,-55,-154,-16],[174,173,851]),
  (scl [-94,-55,-47,-34,-16],[174,173,852]),
  (scl [-98,-50,-41,-16],[173,856]),
  (scl [-105,-50],[173,857]),
  (scl [-6],[173,858]),
  (scl [223],[1304,172,911,1067,1068,1070,2])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-62,-68,-50,-49,-29],[174,173,860]),
  (scl [-75,-59,-50,-49,-44,-29],[173,861]),
  (scl [-59,-68,-50,-49,-29],[174,173,862]),
  (scl [-59,-68,-50,-46,-29],[174,173,863]),
  (scl [-62,-68,-50,-46,-29],[174,173,864]),
  (scl [-62,-86,-50,-46,-29],[174,173,865]),
  (scl [-62,-82,-29],[174,173,867]),
  (scl [-93,-46,-44,-29],[174,173,868]),
  (scl [-87,-50,-46,-44,-29],[174,173,869]),
  (scl [-62,-88,-29],[174,173,870]),
  (scl [-54,-86,-50,-29],[174,173,872]),
  (scl [-54,-82,-46,-29],[174,173,873]),
  (scl [-54,-88,-46,-29],[174,173,874]),
  (scl [-54,-90,-46],[174,173,875]),
  (scl [-99,-49],[173,877]),
  (scl [-94,-49],[173,878]),
  (scl [-62,-66,-29,-21,-17],[174,173,880]),
  (scl [-63,-66,-29,-21],[174,173,881]),
  (scl [-73,-56,-21],[174,882]),
  (scl [-71,-56,-29,-21],[173,883]),
  (scl [-74,-80,-41,-24],[174,173,885]),
  (scl [-126,48,-17,231,232,-21],[1075,975,945,216,209,206,689,9,458,800,8]),
  (scl [-49,-17,29,24,229,-21],[1054,1055,886,496,1094,1111,696,697,6]),
  (scl [-25,48,-16,232,-21],[905,1071,676,9]),
  (scl [-16,-80,24,230,229,232,-21],[1053,176,895,1054,1055,886,803,1169,663,899,896,897,1155,665,1183,1149,1329,1147,7,201,406,6,203]),
  (scl [-80,24,231,230,229,232,226,-21],[1054,1055,886,179,1169,1330,3,206,209,216,1075,496,623,1328,945,975,725,9,199,8,446,1073,675,677,6]),
  (scl [-26,42,45,40,41,231],[887,1073,8]),
  (scl [-27,-17,231,-21],[1075,975,945,209,206,900,677,8])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [31,29,27,26,-17,24,230,229,-21],[1054,1055,886,176,895,496,1147,1075,899,1146,6,193,904,7]),
  (scl [-31,-17,231,-21],[1075,975,945,209,206,889,675,8]),
  (scl [-17,24,231,230,229,232,-21],[206,209,216,1075,945,975,1332,1333,1335,1334,1017,495,8,901,1071,199,9]),
  (scl [-39,48,232,-21],[465,590,780,9]),
  (scl [45,-16,38,231,230,232,-21],[1053,176,895,1165,897,896,189,1149,1183,975,1329,1147,1337,7,894,425,8]),
  (scl [24,231,230,229,237,232,226,-21],[1157,619,179,899,1331,14,1336,3,1338,451,463,507,946,9]),
  (scl [-21,-242,-243],[1054,175,1305,179,180,892,210,619,4,10,41,138,143,122,129,133,1339,903,1063,471,1281,945,975,8,206,3,893,265,951,14,948]),
  (scl [-105,-29,-140,233],[992,1016,10]),
  (scl [-50,80,105,-140,237,240],[394,1202,14,942,941,17]),
  (scl [-51,105,-140,240],[951,1078,1114,1144,17]),
  (scl [-16,-24,237,233,240],[893,491,1341,1343,10,1056,1342]),
  (scl [-24,17,45,226,237,233,231,240],[1063,471,1344,3,372,386,427,10,8,508]),
  (scl [-18,24,45,232,229,233,231],[1054,1055,886,372,386,427,450,454,525,10,1332,229,1217,1220,1222,1223,9,6,1071]),
  (scl [-51,-16,38,45,230,231],[1053,176,895,1165,896,189,1149,223,508,802,8,426,608,7]),
  (scl [17,45,232,230,229,226,237,233,231,240],[1053,176,895,1149,1345,899,1346,3,189,896,1165,1347,10,612,613,839,840,8,7,426]),
  (scl [-50,24,-17,45,232,229,231],[1054,1055,886,216,209,206,230,231,1043,514,612,613,9,8,1071,1094,1111,1017,6]),
  (scl [24,-17,45,232,229,233,231],[1054,1055,886,216,1349,10,907,229,1066,493,9,1071,1094,1111,495,6]),
  (scl [-51,49,-17,232],[216,229,493,9]),
  (scl [45,232,240,230,229,226,237,233,231],[1348,216,1350,1103,1351,10,230,231,9]),
  (scl [-50,46,49,232],[230,231,9]),
  (scl [-227,-242,-243],[1305,1340,5,165,89,102,111,41,71,80,109,138,1352,451,507,767,1353,10,229,320,348,9,14,469,841,396,773,437,13]),
  (scl [-51,104,105,240],[1078,1114,17]),
  (scl [-45,49,226,-233,-20,-228],[1054,1055,886,1305,532,479,459,890,909,945,1062,523,855,1075,1281,528,600,3,899,263,1148,9,6,145]),
  (scl [-30,42,44,33,40,38,231,230,45,-20],[176,895,1149,908,1089,1092,8,7,425]),
  (scl [-26,42,40,231,45],[914,1332]),
  (scl [-27,42,44,40,231,45],[900,1090,8]),
  (scl [-31,42,44,33,40,38,231,230,45,-20],[176,895,1149,203,460,1091,7,8,425]),
  (scl [-16,24,231,230,229,45,-81,-102,-20],[1053,1054,1055,886,899,189,896,1148,1165,1088,1357,1358,1359,1360,6,505,1093,8])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [24,231,230,229,45,-81,-102,226,-20],[1054,1055,886,459,899,1361,3,206,209,1076,1102,1332,598,1357,1359,1360,8,1093,495,6]),
  (scl [-232,-81,-102,226,-233,-20,-228],[1305,1157,1005,582,1079,599,1356,1120,941,459,158,145,151,153,1362,1026,1029,1107,893,3,421,575,1032,403,405,1105,1106,11]),
  (scl [-17,-48,-81,-102,-20],[575,1098]),
  (scl [-102,226,237,-233,-20,-228],[532,529,479,459,989,582,14,1079,599,1363,9,1364,3,1088,263]),
  (scl [-228,-242,-243],[1305,175,165,1354,4,215,994,1080,529,1355,10,171,59,1365,17,988,1065,14]),
  (scl [-242,-243],[1340,5,1366]),
  (scl [-16,229,232,-20],[1054,1055,886,532,479,1165,600,263,9,1071,1110,1111,1113,1134,1135,1112,6]),
  (scl [-27,45,40,231,-20],[494,501,1359]),
  (scl [-43,232,-20],[532,479,457,458,9]),
  (scl [42,43,45,40,41,231,-20],[598,8]),
  (scl [240,102,81,226,-20,-228,-243],[1305,1054,1055,886,529,1080,459,994,215,1355,17,10,988,14,166,147,156,1368,3,206,209,1075,945,1369,1370,1371,1108,584,600,502,915,1017,675,6]),
  (scl [-237,-240,226,-20,-228],[1305,1054,1055,886,459,215,149,161,163,1368,10,3,1181,1220,566,1119,1351,906,502,1111,1112,6]),
  (scl [-240,81,226,-20,-228],[1305,529,459,215,1373,14,348,10,148,157,160,1368,1370,3,206,209,1075,623,945,303,1371]),
  (scl [81,226,-20,-228,-243],[1305,1080,459,994,215,1374,1355,1372,10,1365,166,147,156,1370,1368,3,206,209,1075,1076,945,598,8]),
  (scl [-237,-81,226,-20,-228],[1305,1065,532,1080,479,459,994,215,1373,1355,17,10,582,1363,147,1079,1368,599,3,9,1364]),
  (scl [-233,237,103,226,-20,-228],[1305,1054,1055,886,1080,459,994,1365,17,148,157,160,1368,1370,3,206,209,1075,945,1369,1371,1108,584,600,502,915,1017,675,6]),
  (scl [-17,229,-51,-20],[1054,1055,886,1220,1181,566,1119,906,600,502,495,6,675]),
  (scl [226,-20,-228,-243],[1305,1129,532,1080,479,459,994,215,1367,1375,993,1065,1376,1377,10,229,1115,1116,218,1355,19,1117,9,146,152,154,1378,3,610,893,1347,899]),
  (scl [-20,-228,-243],[1305,1054,1055,886,215,479,532,1379,45,56,60,10,229,1181,1220,9,1071,1110,1111,1113,1112,6]),
  (scl [-49,29,230,-51,24,229,231],[1054,1055,886,176,895,802,1220,1181,508,899,451,1071,1111,590,1149,1347,6,597,193,428,446,8,7,462]),
  (scl [-42,49,48,232],[464,615,9]),
  (scl [45,-30,42,230,-51,38,231],[176,895,446,428,193,802,508,1149,8,426,608,7]),
  (scl [-30,49,230,-51,38,232,231],[229,1382,1383,507,1219,9]),
  (scl [-31,42,43,231],[890,460,675,717,8]),
  (scl [-226,-51,24,229,232,-228,-243],[175,1305,1054,1055,886,1380,4,111,320,348,14,942,1220,1181,508,229,899,89,167,22,1355,1236,1381,1382,1384,1385,6,915,1062,505,716,8]),
  (scl [-25,42,43,231],[915,1062,505,716,8]),
  (scl [-41,-154,-16,49,-51,232],[229,506,758,9]),
  (scl [-30,49,226,-51,232,231],[229,1382,1351,508,428,446,1222,3,1155,1388,8,507,1219,9])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [49,226,-51,24,229,232,231],[1054,1055,886,1220,1181,508,229,899,1351,1382,1385,1387,1389,6,1148,1217,3]),
  (scl [-51,24,229,232,-228,-243],[175,1054,1055,886,1305,1157,1005,899,1380,4,111,102,89,320,348,1181,1220,14,942,1386,1390,451,1071,1111,1350,1346,3,1099,639,1347,641,688,6,75,79,998,487,489,1014,1085,585,1237,1355,1047,1201,11,929]),
  (scl [-30,-49,-81,-50,38,231,-227,-228],[176,895,1305,1157,1005,451,1149,590,526,1120,942,1303,840,839,1202,613,612,193,1014,428,446,585,7,8,75,79,998,487,597,1052,17,1099,641,489,1051,1049,11]),
  (scl [-16,30,26,25,31,-50,24,229],[1054,1055,886,639,1050,6]),
  (scl [-55,71,70,67,69,-29,64,235,-50],[925,1001,414,520,12]),
  (scl [-56,71,70,67,69,-29,64,235,-50],[926,412,595,620,12]),
  (scl [-59,71,70,67,-44,-29,-33,236,235,-49,76,-50],[429,695,476,470,1228,1230,1307,1308,13,622,1295,12]),
  (scl [-60,71,70,67,-44,-29,-33,236,235,77,73,76],[429,695,413,430,511,1097,12,622,714,13]),
  (scl [-62,71,70,67,69,-29,-33,236,235,-49,76,-50],[695,476,470,481,1101,1224,1306,12,622,714,13]),
  (scl [-49,-81,-50,24,229,232,233,231,-227,-228],[1305,176,895,1054,1055,886,1157,1005,526,1120,396,612,613,1387,1385,840,839,386,899,451,470,476,590,1244,1149,1350,1392,1393,3,597,22,26,27,28,7,443,467,478,695,6,8,1280,429,432,617,616,1118,1394,1395,1396,1397,1398,11,930,931,411,591,12]),
  (scl [-63,71,67,69,66,-29,64,235,-50],[931,411,591,876,12]),
  (scl [-65,54,63,56,55,-29,53,234,-46,58],[1157,1005,511,1095,1215,1226,11]),
  (scl [-68,54,63,56,55,-29,53,234,-46,58,-50],[1157,1005,927,1097,1309,1310,11]),
  (scl [70,71,67,69,56,55,66,-29,64,53,235,234,-46,58,-50],[1157,1005,1400,1118,1401,1402,12,982,413,1227,1229,11]),
  (scl [-54,91,89,83,87,93,92,-29,238,-46,-50],[771,871,1316,1317,1318,1319,15]),
  (scl [30,-46,-81,-50,24,229,231,-227,-228],[1305,176,895,1054,1055,886,1157,1005,780,1243,718,507,506,216,526,1120,612,613,1387,1385,840,839,386,899,1393,3,22,26,27,30,7,443,467,478,695,6,8,628,1276,1277,1278,429,432,616,1313,1314,1400,1403,929,521,1137,1138,1140,1225,771,1404,11,1203,1311,866,1312,1315,15]),
  (scl [24,229,232,-228,-243],[175,1305,1380,4,111,102,89,1391,10,1056,394,612,613,14,1399,1353,506,507,1405,428,446,8]),
  (scl [-50,-24,232,21,237,233,231,-227,-228],[1305,1160,1281,945,471,1063,1056,394,612,613,14,8,506,1353,1320,1321,597,1344,893,232,489,1302,112,322,1060,960,999,16,957]),
  (scl [-49,-51,-24,237,233,231,-227,-228],[1305,1160,320,348,14,508,1281,945,1182,471,1063,1320,1321,1221,8,597,1344,893,232,489,112,937,1060,1061,960,999,16]),
  (scl [-24,232,21,237,233,231,-227,-228],[1063,471,1182,1281,945,1407,10,229,508,1408,1382,8,1216,506,9]),
  (scl [45,44,42,17,-51,230,226,38,231],[508,1347,3,427,454,8]),
  (scl [-45,49,-81,-51,236,232],[396,229,507,767,773,437,9,469,841,13]),
  (scl [49,-81,-51,236,230,226,38,232,231],[229,1351,1411,1347,3,450,525,9]),
  (scl [-78,-33,67,-44,-18,-49,58,-51,239,235,234],[1160,1157,1005,1233,1164,429,410,385,1061,1060,448,1321,1320,1039,1045,1058,430,431,481,1044,1209,16,1234,11,927,521,1206,1207,12]),
  (scl [17,-49,58,-105,-81,-51,239,236,235,234,230,226,38,231],[176,895,1160,1157,1005,451,1347,1149,1321,1320,590,476,470,396,802,3,372,385,448,1410,1060,1061,410,429,1069,1164,432,7,1233,1413,13,960,1024,1047,435,1208,737,779,16,739,1234,11,982,521,1206,1207,12]),
  (scl [-51,239,236,235,234,230,226,240,38,232,237,231,242],[176,895,320,348,1115,1116,802,14,942,993,1355,1125,19,1204,1120,1412,451,590,1149,1414,566,1232,462,7]),
  (scl [-60,71,70,67,69,68,-17,-33,-49,-50,235],[587,695,1210,1211,12]),
  (scl [-62,71,70,67,69,68,-17,64,-50,235],[587,1019,1042,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-55,71,70,67,69,68,65,64,-50,235],[925,520,12]),
  (scl [-56,71,70,67,69,68,65,64,-50,235],[926,620,12]),
  (scl [-59,-17,-33,-49,76,-50,236],[476,470,1128,1212,1213,13]),
  (scl [-49,-81,-50,236,235,234,230,226,38,231],[176,895,1053,1157,1005,526,1120,396,840,839,613,612,386,451,590,1149,7,896,467,478,695,597,3,8,587,420,421,429,432,617,616,1118,1416,1417,1418,1419,1420,11,930,931,12]),
  (scl [232,21,-228,-243],[175,1305,176,895,1053,1380,4,111,102,89,1367,1409,899,1406,168,45,61,65,66,67,69,1415,10,386,1056,394,839,840,14,1421,1353,216,718,780,3,7,896]),
  (scl [34,38,44,33,40,-50,230,231],[176,895,840,839,613,612,945,7,8,426]),
  (scl [-16,-50,234,230,229,240,236,237,233,231],[1053,1157,1005,394,1056,14,526,1120,1303,1202,942,17,396,612,613,1387,1385,189,896,1165,1344,1099,1051,899,1423,408,409,603,1149,1205,1283,611,1132,1393,437,255,1014,13,928,935,11]),
  (scl [-50,234,230,229,240,226,236,237,233,231],[1054,1055,886,386,612,613,1385,1387,1424,3,206,209,1075,1043,514,495,945,8,1063,446,6]),
  (scl [-44,24,29,27,26,229],[1054,1055,886,915,446,675,6]),
  (scl [-31,38,34,36,43,230,231],[176,895,203,442,1385,7,462]),
  (scl [-25,16,29,43,226,231],[496,1387,3,372]),
  (scl [24,34,16,29,-51,230,229,226,231],[1054,1055,886,176,895,945,508,1428,802,1220,1181,899,1427,6,193,1222,1383,3,462,904,7]),
  (scl [-56,67,66,68,65,71,64,69,-51,235],[980,938,12]),
  (scl [-60,67,66,68,65,71,-24,235],[1064,1034,929,1035,12]),
  (scl [-62,67,66,68,71,-17,-24,235],[587,1064,1034,1019,1040,12]),
  (scl [34,16,58,-51,235,234,230,229,240,226,237,233,231],[1157,1005,320,348,14,942,1355,1236,945,1429,1026,1029,1034,1064,1182,1345,1032,1218,587,420,421,415,424,1151,1430,1431,1432,11,931,876,12]),
  (scl [16,58,-51,235,234,230,229,240,226,237,233,231],[1054,1055,886,320,348,14,942,1355,1236,1220,1181,508,1428,1433,888,1075,1281,3,6,441]),
  (scl [-232,-228,-243],[175,1305,1380,4,111,102,89,1367,169,56,95,63,73,91,92,1425,10,320,348,1115,1116,14,942,993,396,1355,1125,19,1204,1120,1434,897,1165,1344,223,1130,899,1410,945,767,773,437,255,1132,13]),
  (scl [-227,-228,-243],[1054,1305,102,1435,1422,892,210,10]),
  (scl [-228,-243],[175,1380,4,1436]),
  (scl [-78,66,69,-30,65,70,235,-16,-21],[672,1161,431,621,1171,12,1151]),
  (scl [230,231,235,58,234,-16,24,232,-243],[175,1053,1305,1054,1055,886,1157,1005,639,672,1161,896,899,1437,5,180,4,892,210,10,123,40,1339,1338,141,890,909,945,1004,1062,433,451,463,507,657,767,768,855,6,603,1166,1195,1283,1132,9,1014,1155,543,1438,13,972,306,986,701,1151,12,1015,1167,11]),
  (scl [-34,237,-16,232,-21],[619,484,486,1149,718,665,9,14,947]),
  (scl [-47,25,42,45,237,231,58,234,-16,24,-243],[1305,175,1054,1055,886,1157,1005,189,1165,1359,1358,639,1437,5,180,4,892,210,10,123,619,199,483,8,1385,6,1014,585,1168,1155,14,1153,1099,998,487,488,489,11,1173]),
  (scl [231,235,58,234,-16,24,232,-243],[175,1054,1305,1165,897,189,1437,5,892,210,10,180,4,1439,128,1440,945,975,1183,1329,1441,490,8,614,688,9]),
  (scl [-231,-16,38,232,-21],[175,1054,1053,1305,176,895,897,896,892,210,10,180,4,132,124,1440,945,1183,1329,1337,1147,7,917,918,774,9]),
  (scl [-235,231,24,232,-243],[1054,175,1305,1437,5,180,4,892,210,10,123,40,140,127,1339]),
  (scl [-58,231,-16,24,-243],[1305,175,1054,1055,886,639,1165,189,1437,5,180,4,892,210,10,123,1012,1120,1079,609,1178,1166,671,945,1358,1359,6,889,1385])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-16,24,232,-243],[1054,175,1305,899,1437,5,180,4,892,210,10,123,40,1443,1444,1445,1442,139,126,1339]),
  (scl [29,231,24,232,-243],[1054,1305,175,1437,5,179,180,4,892,210,10,40,1446,3,206,1075,975,209,945,1332,1333,216,123,1328,1426,8,199,457,9]),
  (scl [-25,232,-21],[901,1156,1337]),
  (scl [-33,29,24,25,229],[1054,1055,886,193,442,443,741,6]),
  (scl [-36,49,46,232],[694,774,9]),
  (scl [24,232,-243],[175,1305,176,895,1054,1055,886,1437,5,1448,1147,180,4,892,210,10,123,40,179,899,1446,3,216,1075,495,1328,1447,124,1449,1450,7,201,203,904,406,6]),
  (scl [-17,232,-243],[175,1054,1305,1437,5,1451,1281,975,945,1182,471,1063,903,892,210,10,180,4,619,206,216,1103,1194,8,9,170,132,543,691,838,854,725,623,14,396,1246,13,1172]),
  (scl [232,-243],[1054,175,1305,1160,1437,5,180,4,892,210,10,40,619,1082,179,1451,903,1063,471,1281,945,975,1452,3,893,265,951,955,948,14,142,132,8,970,971,958,973,957,16,969,962,963,964,965,966,967,1]),
  (scl [-140,-243],[1305,1054,1437,5,892,210,10,1453,166,619,265,951,14,948]),
  (scl [43,45,-16,-243],[1305,175,1054,1437,5,1149,975,892,210,10,180,4,1453,130,1454,893,1445,1165,189,134,166,1387,8,1441,490]),
  (scl [-78,69,55,60,53,59,54,-81,-16,-243],[1305,175,1054,1157,1005,1151,1099,1437,5,1153,892,210,10,180,4,1453,130,1454,893,1445,672,1161,135,134,935,431,621,11,980,595,620,12]),
  (scl [25,45,-81,-16,-243],[1053,1305,175,1054,1055,886,176,895,1157,1005,1437,5,1455,656,1060,652,1057,269,436,1200,425,889,892,210,10,180,4,1453,130,189,1165,1149,975,1359,1358,1099,1153,396,1454,893,1445,639,899,896,125,136,134,123,1147,6,7,1014,585,1155,416,418,682,1456,13,1048,1096,11]),
  (scl [45,-81,-16,-243],[1305,175,1054,1157,1005,1099,1437,5,1153,396,892,210,10,180,4,1453,130,1454,893,1445,269,136,134,1455,436,656,1200,1060,652,1057,1457,1025,1027,1036,1156,1177,418,1456,13,1096,1179,11]),
  (scl [-81,-16,-243],[1305,175,1054,1055,886,1454,893,639,1437,5,892,210,10,180,4,1453,136,135,123,396,1458,890,909,945,1062,433,657,767,768,855,254,437,1166,1132,6,1438,13]),
  (scl [-78,-16,-243],[886,1055,175,1305,1054,1454,893,639,1437,5,892,210,10,1453,166,619,1459,14,665,1455,887,1168,900,180,4,123,889,6,1177,1084,1083,985,1151,390,672,1161,135,431,621,12]),
  (scl [-16,-243],[1305,175,1054,1055,886,1157,1005,1454,1437,5,892,210,10,180,4,1453,130,136,135,134,166,123,619,269,1161,672,893,639,1445,1459,14,510,665,985,390,1168,1455,1151,887,889,900,436,656,6,1200,1025,1027,1036,1083,1084,1156,1177,589,1460,13,1096,1179,1180,1152,11,12,982]),
  (scl [-25,62,63,54,57,-81,58,56,60,234],[1157,1005,1025,1027,1156,11,418]),
  (scl [-24,-243],[1054,1305,175,1437,5,179,180,4,892,210,10,40,1461,3,1075,975,945,209,206,1453,130,903,1063,8]),
  (scl [-72,54,-81,-73,-243],[1054,1305,175,1437,5,179,180,4,892,210,10,40,1461,3,421,879,1120,1324,1037,123,1453,130,1335,1075,975,209,206,945,1332,1333,125,1463,1334,495,134,931,1019,1462]),
  (scl [70,66,69,-73,-243],[1054,1305,175,1437,5,179,180,4,892,210,10,40,1461,3,123,1453,130,1335,1075,975,209,206,945,1332,1333,125,1463,1334,495,1156,166,619,623,14,418,1151,421,420,879,1120,1324,1037,1022,587,135,134,1118,1464,12,403,405,1462]),
  (scl [-66,-73,-243],[1054,1305,175,1437,5,179,180,4,892,210,10,40,1461,3,879,1120,1324,1037,1453,166,619,123,130,1335,1075,975,209,206,945,1332,1333,125,1463,1334,1169,14,1020,495,134,1214,1322,1323,1462]),
  (scl [-73,-243],[1054,1305,175,1437,5,179,180,4,892,210,10,40,1461,3,123,1453,130,1335,1075,975,209,206,945,1332,1333,125,1463,1334,495,1177,1083,1466,1465]),
  (scl [-78,-243],[1054,1305,175,1437,5,179,180,4,892,210,10,40,1461,3,123,1453,130,1335,1075,975,209,206,945,1332,1333,125,1463,1334,495,1156,166,619,1169,14,418,1151,421,1021,1006,1177,420,1083,1020,1022,587,135,134,1039,431,1127,1462,620,1325,12]),
  (scl [-62,66,-243],[1054,1305,175,1437,5,179,180,4,892,210,10,40,1461,3,123,1453,130,1335,1075,975,209,206,945,1332,1333,125,1463,1334,495,1156,166,619,1169,14,418,1151,1177,420,1083,1022,587,135,1019,405,12]),
  (scl [-74,-243],[1054,1305,175,1437,5,179,180,4,892,210,10,40,1461,3,123,1453,130,1335,1075,975,209,206,945,1332,1333,125,1463,1334,495,1156,166,619,1169,14,418,1151,421,1021,1006,1177,420,1083,1020,1022,587,135,134,1031,622,1469,1462,931,403,12]),
  (scl [-243],[1054,175,1305,1437,5,179,180,892,210,619,4,10,40,123,1453,166,136,125,130,1461,3,206,209,1075,1333,1335,945,975,1332,1463,1334,1017,495,8,1156,1169,14,1467,1468,589,1470,396,13,436]),
  (scl [-21,-236,-227,-25],[1054,1305,892,210,1448,10,136]),
  (scl [-236,-227,-25],[1305,1062,1472,5,107,108,28,67,77,85,93,98,1352])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-228,-226,-227,42,-25],[1305,596,899,716,445,915,200,22,23,25,1423,1387,10,508]),
  (scl [-226,-227,-25,42],[1305,1054,1474,5,892,210,1448,10,35]),
  (scl [-21,226,236,75,17,-63,-25,76],[1039,1156,589,179,3,1179,1150,13]),
  (scl [-16,-228,-227,75,42,-63,-25,76],[1305,1473,1039,1156,589,1071,905,1179,263,13,469,656,9,1387,81]),
  (scl [-68,-63,-25,-81],[175,1039,1156,589,396,995,1033,420,779,4,1473,1475,1476,5,1477,3,385,853,13]),
  (scl [-75,42,-227,-228,-63,-25],[1305,1046,1047,436,10,1387,82]),
  (scl [-17,-64,-25],[496,1022]),
  (scl [42,-227,-228,-64,-63,-25,76],[1473,1480,672,1039,1156,589,1475,1479,3,385,853,13]),
  (scl [-227,-228,-64,-63,-25,76],[1305,1480,672,1071,905,1481,372,464,613,3,24,25,9,10,229]),
  (scl [-228,-64,-63,-25,-81],[175,1305,1480,672,915,396,942,1482,4,215,994,459,1093,600,3,1387,50,52,10,1355]),
  (scl [-64,-63,-25,-81],[175,672,1480,1483,5,179,180,1139,3,4,1475]),
  (scl [-21,-226,-25],[175,180,1139,4,1475]),
  (scl [-226,-235,-25],[1305,175,915,1485,5,27,54,51,4,1370,600,1387]),
  (scl [-20,16,226,71,-81],[459,575,3]),
  (scl [-228,-227,226,-235,45],[1305,97,106,66,84,92,105,76,1352]),
  (scl [-227,-235,-25],[1054,1305,1486,1062,1488,5,892,210,1448,10,135]),
  (scl [-63,-25,-81,66,69,70],[175,1305,1156,418,1151,1084,915,931,403,1478,1484,12,1486,1489,4,180,215,1093,600,1487,5,1387,910,155,10]),
  (scl [-20,226,-25,-81],[1305,1071,915,905,1065,942,180,215,994,479,1093,600,5,1387,1376,1377,10,229,1355,9,154]),
  (scl [-231,91,-51,-228,226,-25,-81,70],[175,1305,229,1491,4,1473,1156,589,1071,905,396,942,81,87,9,1351,1355,450,469,841,3,1201,939,13]),
  (scl [-51,-228,226,-25,-81,66,70],[175,1305,1491,4,1071,942,229,508,1239,1492,1387,223,1382,1428,95,1236,1355]),
  (scl [-50,-228,-227,-25],[1305,1071,905,612,613,1353,1387,81]),
  (scl [-43,232,-25],[1071,905,199,457,9]),
  (scl [-73,-16,58,234,63,-25,-81,54],[1099,1036,1096,1180,1462]),
  (scl [-228,226,58,234,-25,-81,66,69,70],[175,1305,1491,4,1489,1473,1490,1156,418,1151,589,1084,1071,1036,396,1118,1493,1494,10,82,90,1495,1387,372,723,1382,543,578,3,1161,672,1099,1496,13,431,12,1041,1296,1462]),
  (scl [-21,-227,-234,-25],[1054,1305,892,210,1448,10,134]),
  (scl [-227,-234,-25],[1305,1062,1498,5,83,103,104,65,75,91,96,26,1352]),
  (scl [-233,-20,-25],[1305,1093,915,600,1387,180,5,529,50,156,1491,1377,14,772]),
  (scl [-20,-25],[1305,915,180,215,994,459,1080,1093,600,5,1387,1500,10,906,910,1355,3,52])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-231,-51,-228,234,-25],[175,1305,348,320,229,1501,4,1177,1083,1071,419,1036,905,23,81,86,9,1351,14,450,3,1099,1493,609,620,512,1187,1120,1462]),
  (scl [-51,-228,234,-25],[175,1305,1501,4,1083,1071,229,320,348,508,1502,1387,303,1382,94,24,14,1493]),
  (scl [-56,-80,-16,-42,-25],[175,985,1151,672,1161,303,1501,4,1489,1177,1084,1083,1296,981,12]),
  (scl [-57,67,64,71,66,-25],[175,1501,4,1489,1177,1084,1083,927,982,12]),
  (scl [-62,67,76,-16,75,-42,-25],[175,672,1161,723,303,1501,4,1489,1473,1156,589,1177,1084,1083,1041,1180,12,13,431]),
  (scl [-228,234,-25],[175,1305,1157,1005,1501,4,1489,1177,1084,1083,1071,419,1036,1027,1025,1494,1503,10,25,82,90,99,1495,1387,303,372,1382,543,578,3,1161,672,609,300,1120,1497,14,510,985,1151,1504,1505,1506,11,931,1033,12]),
  (scl [-63,-16,-21,-25],[1054,1305,175,897,1130,1139,1448,1501,4,210,892,10,130,1387,436,1485,1473,972,1476]),
  (scl [56,57,62,-16,234,-25],[1305,175,1054,1157,1005,1507,5,1508,1177,609,1120,210,892,10,1501,4,1448,137,619,419,1036,1027,1025,1462,11,14,985]),
  (scl [-56,76,68,74,-16,66,75,-25],[175,672,1161,1501,4,1489,1473,1156,589,1177,1084,1083,404,1096,12,13,431]),
  (scl [-57,-16,66,-25],[672,1161,499,1505]),
  (scl [76,-16,66,234,-25],[1054,1305,175,1511,1507,5,1508,1152,1139,1448,1501,4,210,892,10,130,1387,656,672,1161,436,137,619,1489,1473,1156,589,1177,1084,1083,1510,1509,1153,1180,14,13,985,431,1151,12]),
  (scl [-76,237,79],[396,510,14]),
  (scl [-62,67,68,-17,66,-25],[175,1480,1501,4,1489,1177,1084,1083,1019,405,12]),
  (scl [66,234,-25],[1305,175,1054,1507,5,619,210,892,10,1501,4,1448,137,1513,1139,130,1387,436,1485,179,1489,1473,1156,589,1177,1084,1083,419,1036,1512,3,623,1028,496,1480,14,418,1490,420,421,1151,1514,1462,1031,1324,1325,13,12,431]),
  (scl [-17,234,-25],[1157,1005,1515,1214,620,520,1507,5,419,1036,1027,1025,1028,496,1322,1323,11]),
  (scl [234,-25],[175,1054,1305,1501,4,1507,5,179,892,210,619,1448,1485,10,137,1515,620,1214,1516,3,390,1509,14,1153]),
  (scl [-25],[175,1501,4,1517,1499]),
  (scl [-237,-228,-234],[175,1305,103,162,164,4,215,994,1080,10,1355]),
  (scl [230,231,38,34,45,233,-16],[1053,1165,896,189,1347,1423,10]),
  (scl [231,30,43,24,34,45,233,-227,-228,42,-16],[1305,1518,1054,1055,886,639,899,1165,189,1358,1359,1520,61,1385,6]),
  (scl [41,45,232,231,47,42,-16],[263,1165,189,688,8,9,614]),
  (scl [45,232,230,231,-79,47,-66,-16],[1053,176,895,515,303,896,1149,1522,916,426,332,7,893,899]),
  (scl [-79,-228,47,-66,-16,-233],[175,1305,303,263,529,4,82,74,90,1523,451,507,9]),
  (scl [-228,47,-66,-16,81,-233],[1305,175,390,1524,14,159,147,99,1368,4]),
  (scl [45,231,47,232,-21,-16],[490,1149,1522,975]),
  (scl [-237,47,232,-21,-227,66,-62,-16,-233],[1305,1518,1054,1055,886,490,688,672,1161,132,119,140,1526,890,909,945,433,507,768,855,1166,1281,1170,9,6,263,1155,1154,1015,1018,846,12]),
  (scl [47,232,-21,79,-227,66,-62,-16,-233],[1153,1527,14,265,665,893,1526,899,1443]),
  (scl [-140,237,-21],[619,265,951,14,948])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [237,-47,232,-21,-227,-16,-233],[1053,176,895,1305,1518,1054,1055,886,1157,1005,483,774,484,465,464,463,912,199,1147,619,1165,896,189,1529,893,899,639,7,1443,126,113,8,1385,1359,6,1014,1085,585,1168,1155,14,1099,1153,998,487,488,489,11,1173]),
  (scl [-47,232,-21,-227,-16,-233],[1053,1518,1305,176,895,1160,1147,1082,1165,896,189,199,463,464,465,469,484,1162,1163,774,1060,653,1530,128,132,142,7,8,899,893,951,955,957,16,969,962,963,964,965,966,967,1]),
  (scl [-237,-21,-16],[1053,175,1305,1518,1054,1055,886,1157,1005,892,210,10,180,4,619,672,1161,896,139,132,119,140,137,141,1531,490,1526,688,890,909,945,1004,433,507,657,767,768,855,603,1166,1195,1281,1283,1170,1132,9,609,1528,6,543,1120,1014,1155,1438,13,972,306,986,701,11,1151,1167,12]),
  (scl [232,-21,-16],[175,1054,1532,1529,893,899,892,210,10,180,4,1531,1440,1443,1526,945]),
  (scl [-45,-21,-16],[1305,175,1518,1054,1055,886,892,210,10,180,4,1533,115,136,135,1532,1529,893,639,619,1513,890,909,945,433,657,767,768,855,665,6,1166,1195,1132,14,1438,437,13]),
  (scl [-73,62,57,55,54,60,-30,234,-16],[1157,1005,585,1085,1014,1096,1048,11]),
  (scl [31,74,-21,-16],[1053,1305,175,1518,1054,1055,886,176,895,1157,1005,1060,652,1057,1534,892,210,10,180,4,1533,130,189,1165,1149,975,1359,1358,125,115,136,135,134,1532,1529,893,639,899,619,1513,1147,896,1146,6,7,1014,1085,585,1168,1155,416,417,426,14,682,8,418,1099,1153,436,1535,13,935,11,595,980,620,1438]),
  (scl [-31,42,231,-21],[889,1385]),
  (scl [-21,-16],[1054,175,1305,1165,189,180,892,210,4,10,1533,130,1534,1149,975,1537,1536,280,656,8]),
  (scl [-233,-41,34,-74,-16],[1053,175,1305,176,895,232,608,426,916,530,4,884,1538,5,896,99,74,14,7,1326,899]),
  (scl [-80,233],[348,1056,10]),
  (scl [-41,34,-74,-16],[1053,175,1305,176,895,530,4,884,691,622,469,1059,378,1538,5,672,1161,896,916,426,506,601,608,232,1539,1540,14,110,78,94,105,7,9,899,594,893,491,1241,951,1341,952,955,1343,1175,10,12,771,1136]),
  (scl [34,-74,-16],[1053,175,1305,176,895,530,4,723,691,656,469,1538,5,1165,896,189,945,1541,688,8,81,82,86,87,72,9,1344,918,780,842,899,7]),
  (scl [-74,-16],[175,1305,1538,5,469,530,691,884,4,1542,486,1149,718,255,9,94,90,14,1540]),
  (scl [-232,-227,237,233,-34,-16],[1305,1540,1132,1205,1149,1543,1538,5,93,24,91,95,63,73,81,1425,10,320,1513,14,437,773,13]),
  (scl [-227,237,233,-34,-16],[1518,1054,1055,886,1305,1540,1170,1281,718,1149,486,408,407,888,1538,5,1544,1353,10,229,320,9,14,1219,1411,6,67]),
  (scl [-20,233,-34,-16],[215,1133,10]),
  (scl [233,-34,-16],[175,1305,1281,718,486,1538,5,1546,4,1545,68,86,94,29,1390,1353,10]),
  (scl [-68,-81,-227,-34,-16],[886,1055,1054,1518,1305,1157,1005,1543,396,1538,5,1547,98,1132,1205,1149,437,13,935,486,90,718,946,9,611,1099,407,1281,1170,408,888,64,6,1014,96,1166,609,1120,1283,603,409,687,1235,11]),
  (scl [-81,-227,-34,-16],[1305,886,1055,1054,1518,1157,1160,407,1281,1170,408,888,1538,5,1547,64,6,1155,97,100,90,98,1299,1132,1205,718,1166,1149,522,486,1011,1543,1060,672,1161,396,254,437,946,13,9,431,1086,1081,1548,12,1151,961,1300,1301,16]),
  (scl [-47,-227,-34,-16],[1305,886,1055,1054,1518,1157,1005,1549,407,1281,1170,408,888,1538,5,1547,64,6,1155,1014,97,101,98,99,96,1166,609,1120,1132,1283,1205,603,522,409,1011,1543,672,1161,253,1513,14,988,989,985,390,1240,17,1151,1201,13,935,431,12,927,1235,1013,11]),
  (scl [-227,-34,-16],[1305,1518,1054,1055,886,1157,1005,1547,1166,609,1120,1132,1170,1283,1281,1205,718,603,522,486,409,408,407,1011,888,1543,1538,5,672,1161,96,99,98,64,90,97,6,1014,1155,1549,1550,1525,9,543,263,300,1513,14,13,985,935,431,1151,12,927,1013,846,11,1154]),
  (scl [-34,-16],[175,1518,1054,1055,886,1305,1538,5,888,407,408,486,1149,1281,1170,1547,1551,4,528,1356,6,43]),
  (scl [-233,-232,-20,-228],[1305,529,53,159,1377,988,1065,14]),
  (scl [-232,-20,-16],[1305,1080,994,215,1552,945,1538,5,1553,10,218,1355,893,152,154,899,1520]),
  (scl [-51,-49,-229,-20,-228],[1305,1129,1080,994,1115,1116,1355,1117,1121,150,19]),
  (scl [-20,-16],[1053,176,895,1305,1552,1538,5,1165,896,215,479,529,532,600,263,1554,1368,9,917,1110,590,919,899,7,42,1555,10,147,1377,988,1065,14]),
  (scl [79,81,-233,-49,-16],[1305,175,895,176,1053,919,896,590,917,1552,1538,5,1556,4,74,7,899,893,951,955,952,1175,101,98,99,476,470,1543,1513,14,988,989,985,990,17,987,1201,13])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-78,67,66,70,69,-24,235,65,-16],[491,672,1161,431,1172,12,1097]),
  (scl [81,47,-233,-49,-16],[1305,175,895,176,1053,1157,1005,919,896,590,917,1552,1538,5,1556,4,74,7,899,893,951,955,952,1175,674,673,594,581,97,98,96,688,641,482,476,470,1543,672,1161,1525,1557,996,1002,333,527,1558,13,921,779,1431,12,931,1109,11]),
  (scl [-81,70,-140,240,-41,-16],[942,1065,941,489,17,1201]),
  (scl [81,-233,-16,-49],[1557,1559,253]),
  (scl [-233,-49,-16],[1053,175,1305,176,895,688,919,590,917,1556,4,1552,1538,5,896,74,101,7,899,893,951,952,955,1175,1560,1561]),
  (scl [-75,240,-140,-49,-16],[1157,1005,1562,944,1341,1343,10,1538,5,639,1344,1519,1010,1009,1006,688,641,920,921,922,923,924,435,11]),
  (scl [60,240,-140,-49,-16],[1053,1305,175,1157,1005,1563,1562,944,1341,1343,10,1556,4,1538,5,639,1344,107,105,1519,951,955,952,1175,1010,1009,1006,304,688,641,476,470,1543,672,1161,896,1172,968,13,977,933,312,986,701,11,1395]),
  (scl [240,-140,-49,-16],[175,1305,944,639,1562,1341,1143,482,476,470,1556,4,1543,1538,5,1161,1344,1343,105,107,10,1563,1564,1097,728,1431,312,377,13]),
  (scl [-140,-49,-16],[175,1305,1562,1556,4,1538,5,944,639,1565,110,95,87,1409]),
  (scl [-79,233],[320,394,10]),
  (scl [-49,-16],[1053,175,176,895,1305,1518,1054,1055,886,1157,1005,1556,4,1552,1538,5,896,917,1111,590,844,919,641,688,1134,1562,1540,1566,893,899,639,7,72,75,78,79,61,6,1014,1085,585,1567,14,942,1099,489,998,487,1392,10,1355,1237,1047,1201,11,929]),
  (scl [231,24,-51,233,-16],[175,1305,899,223,508,1568,1556,4,1552,945,1538,5,1347,1521,73,22,1389]),
  (scl [-75,-30,-105,-231,-51,-81,-16],[1305,175,1157,1005,1556,4,1538,5,81,1568,1155,1388,1237,585,1014,993,1115,1116,1125,88,19,1204,1120,83,229,1099,920,435,485,1047,1201,9,929,1199,11]),
  (scl [-54,230,38,36,-16],[1053,176,895,1552,896,417,516,7]),
  (scl [-53,230,229,24,-51,-16],[1053,1518,1054,1055,886,176,895,639,899,802,1220,1181,1552,896,585,859,6,7,203]),
  (scl [-31,230,232,38,-51,-16],[1053,176,895,802,229,1568,1552,896,203,1242,7,9,466]),
  (scl [-35,232,48,49],[466,842,9]),
  (scl [-105,55,77,60,-30,53,54,-231,-51,-81,76,-16],[1305,175,1157,1005,1538,5,1556,4,83,1237,1099,1535,1014,88,85,1116,1115,993,1543,1125,19,1204,1120,1570,13,935,1044,11]),
  (scl [24,-51,237,233,-16],[1053,175,1518,1054,1055,886,176,895,1305,802,1220,1181,229,1540,1567,14,942,1513,1568,1556,4,1552,1538,5,896,899,639,1569,81,62,72,1571,1572,1573,6,1574,7,416,589,418,1575,87,1355]),
  (scl [-24,237,233,-16],[175,1305,1556,4,1538,5,1344,95,87,1409]),
  (scl [231,237,233,-16],[175,1305,1577,1576,10,613,612,231,230,899,1568,1556,4,1552,945,1538,5,1165,189,8,1520,506,73,9]),
  (scl [237,233,-16],[1053,175,1305,176,895,1568,1556,4,1552,1538,5,896,1577,899,1576,10,839,840,1578,81,72,1353,7,780]),
  (scl [233,-16],[175,1305,1568,1556,4,1552,945,1538,5,1165,189,1579,110,78,86,94,1520,899,893,491,1341,1343,10,612,613,1353,8,506]),
  (scl [-46,-16],[1305,175,1538,5,1556,4,1580,82,1552,945,1165,189,506,614,615,8]),
  (scl [42,41,-16],[1305,175,1538,5,1556,4,1580,90,82,1552,945,1165,189,1522,8,199]),
  (scl [-81,105,-140,240],[942,1065,941,17]),
  (scl [105,79,-140,-16],[1305,175,1556,4,1538,5,1580,101,99,1583,14,988,989,990,17]),
  (scl [-80,-42,-38,-16],[1305,175,1157,1005,899,893,300,1584,1538,5,1556,4,1580,99,1513,90,1568,1382,854,307,303,674,673,594,581,97,98,96,1543,672,1161,985,991,1151,987,979,976,13,936,1037,954,932,1137,1141,11,927,982,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-42,-38,-16],[1305,175,1157,1005,899,893,674,673,581,1538,5,1556,4,1580,90,98,99,96,1568,1552,945,1543,1382,300,307,854,1513,1585,14,1099,943,308,983,984,978,974,1172,13,936,932,11]),
  (scl [-75,-38,-16],[1305,175,1160,1568,1538,5,1556,4,1580,90,1581,1586,263,9,1081,899,893,951,955,1582,957,973,958,100,1543,1060,960,999,16]),
  (scl [-38,-16],[1305,175,1157,1005,1581,1538,5,1556,4,1580,97,90,98,99,96,1568,1543,672,1161,899,581,594,673,674,893,951,955,956,1586,263,1582,9,601,973,1003,253,953,1513,1584,1587,489,14,985,390,1266,997,991,1151,987,979,13,934,770,11,927,982,12]),
  (scl [-41,-16],[1053,1305,175,176,895,1588,1568,1538,5,1556,4,1580,90,1581,1450,74,1552,896,426,608,7]),
  (scl [-80,-16],[895,176,1053,886,1055,1054,1518,1305,175,1538,5,1556,4,1580,64,1588,1148,1182,1589,1582,584,494,82,1552,1568,90,1581,1450,74,178,1427,6,1155,896,462,7,1382,1142,101,988,989,17,1240]),
  (scl [-56,72,-16],[886,1055,1054,1518,895,176,1053,1305,175,1538,5,1556,4,1580,74,896,1588,1568,90,1581,1450,1552,1589,1582,462,7,300,99,1590,14,418,1151,64,1148,1182,584,494,82,178,1427,6,1155,682,303,97,672,1161,980,1013,595,12]),
  (scl [-78,-16],[886,1055,1054,1518,895,176,1053,1305,175,1157,1005,1538,5,1556,4,1580,74,896,1588,1568,90,1581,1450,1552,1589,1582,462,7,300,99,1590,14,418,1151,1099,64,1148,1182,584,494,82,178,1427,6,1155,682,585,1085,1014,416,303,1571,97,96,672,1161,935,431,1591,11,1154,846,847,1297,12]),
  (scl [-16],[1053,175,1305,176,895,1518,1054,1055,886,896,1538,5,1543,1552,1556,4,1568,1580,96,99,82,98,64,74,90,1581,1450,1588,1182,1148,1571,1589,1582,178,462,494,584,1382,300,307,1427,7,854,1513,6,416,1155,1590,14,1099,418,1592,13,1535,1298,1154]),
  (scl [-42,-39,34,-30,17],[175,1593,1305,1092,4,590,202,975,372,613,5,3,22,24,23,25,1384,10]),
  (scl [233,232,230,-39,-30,-62],[175,1054,1305,780,590,1353,1092,4,202,1540,1567,10,892,1384,1237,5,86,14]),
  (scl [-228,-233,232,42,-227,46,49,41,45,44,40,17],[1305,1593,25,82,3,8,450,457,9]),
  (scl [232,230,42,-39,45,-30,17,-62],[175,1593,1305,1092,4,780,590,426,446,428,1595,1596,5,179,1337,3,457,34,8]),
  (scl [-233,-232,-227,17],[1305,1593,90,35,5,3,179]),
  (scl [-21,233],[1054,892,210,10]),
  (scl [230,-39,34,-30,17,235,58,-62,234],[175,1305,1593,1594,1092,4,945,446,428,202,193,1597,1598,1599,5,94,24,95,63,81,1434,1423,10]),
  (scl [-232,-227,-230],[1305,73,125,5,1599]),
  (scl [226,18,17],[1593,3]),
  (scl [227,20],[175,4]),
  (scl [30,31,27,26,24,29,229],[886,1055,1054,1518,6]),
  (scl [35,39,34,36,38,33,230],[895,176,7]),
  (scl [62,56,234,53,59,63,58,54,60,57,55],[1005,1157,11]),
  (scl [97,95,239,96,94,100,99,98],[1160,16]),
  (scl [121,122,123,124,125,126],[1471,20]),
  (scl [-229,-226,-228,-227],[1305,21]),
  (scl [-226,-228,-230,-227],[1305,22]),
  (scl [-231,-226,-227,-228],[1305,23]),
  (scl [-226,-228,-232,-227],[1305,24]),
  (scl [-226,-228,-227,-233],[1305,25])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [-226,-237,-227,-228],[1305,29]),
  (scl [-240,-226,-228,-227],[1305,31]),
  (scl [-226,-229,-233,-227],[1305,32]),
  (scl [-226,-233,-230,-227],[1305,33]),
  (scl [-226,-231,-233,-227],[1305,34]),
  (scl [-226,-233,-232,-227],[1305,35]),
  (scl [-226,-234,-233,-227],[1305,36]),
  (scl [-226,-235,-227,-233],[1305,37]),
  (scl [-236,-226,-233,-227],[1305,38]),
  (scl [-237,-226,-233,-227],[1305,39]),
  (scl [-226,-229,-228,-233],[1305,43]),
  (scl [-226,-240,-228,-229],[1305,44]),
  (scl [-226,-232,-228,-230],[1305,46]),
  (scl [-226,-233,-228,-230],[1305,47]),
  (scl [-226,-240,-228,-230],[1305,48]),
  (scl [-231,-226,-228,-232],[1305,49]),
  (scl [-226,-231,-228,-233],[1305,50]),
  (scl [-231,-240,-228,-226],[1305,52]),
  (scl [-240,-226,-228,-232],[1305,55]),
  (scl [-236,-226,-228,-233],[1305,57]),
  (scl [-237,-226,-228,-233],[1305,58]),
  (scl [-229,-228,-230,-227],[1305,61]),
  (scl [-229,-231,-228,-227],[1305,62]),
  (scl [-229,-228,-232,-227],[1305,63]),
  (scl [-229,-228,-227,-233],[1305,64]),
  (scl [-229,-234,-227,-228],[1305,65]),
  (scl [-229,-235,-227,-228],[1305,66]),
  (scl [-229,-236,-228,-227],[1305,67])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC27 : List Step := [
  (scl [-229,-237,-228,-227],[1305,68]),
  (scl [-229,-239,-228,-227],[1305,69]),
  (scl [-229,-240,-228,-227],[1305,70]),
  (scl [-229,-242,-228,-227],[1305,71]),
  (scl [-231,-228,-230,-227],[1305,72]),
  (scl [-233,-228,-227,-230],[1305,74]),
  (scl [-231,-228,-232,-227],[1305,81]),
  (scl [-231,-228,-227,-233],[1305,82]),
  (scl [-233,-228,-227,-232],[1305,90]),
  (scl [-232,-234,-227,-228],[1305,91]),
  (scl [-232,-235,-227,-228],[1305,92]),
  (scl [-236,-228,-232,-227],[1305,93]),
  (scl [-237,-228,-232,-227],[1305,94]),
  (scl [-240,-228,-232,-227],[1305,95]),
  (scl [-229,-233,-227,-230],[1305,113]),
  (scl [-231,-229,-227,-233],[1305,114]),
  (scl [-229,-233,-227,-232],[1305,115]),
  (scl [-234,-229,-227,-233],[1305,116]),
  (scl [-235,-229,-227,-233],[1305,117]),
  (scl [-236,-229,-227,-233],[1305,118]),
  (scl [-237,-229,-227,-233],[1305,119]),
  (scl [-239,-229,-227,-233],[1305,120]),
  (scl [-241,-229,-227,-233],[1305,121]),
  (scl [-231,-233,-227,-230],[1305,124]),
  (scl [-231,-233,-227,-232],[1305,130]),
  (scl [-236,-231,-227,-233],[1305,131]),
  (scl [-237,-231,-227,-233],[1305,132]),
  (scl [-231,-229,-228,-233],[1305,144])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC28 : List Step := [
  (scl [-229,-240,-228,-232],[1305,146]),
  (scl [-237,-229,-228,-233],[1305,147]),
  (scl [-237,-231,-228,-233],[1305,156]),
  (scl [-29,-17],[1518,495]),
  (scl [-41,-49],[1593,597]),
  (scl [-35,-21],[1518,1147]),
  (scl [-140,-38],[1593,1184]),
  (scl [29,-51,24,230,34,229,226,231],[1593,1429]),
  (scl [240,-51,230,235,234,231,229,226,237,233,58],[1593,1434]),
  (scl [-33,24,29,229],[1518,1449]),
  (scl [233,50,-230,42,-227,41,45,44,40],[1599,10,5,508,1646,8]),
  (scl [-39,34,-30,17,235,58,-62,234],[945,446,428,426,590,780,1092,1603,1594,1600,1601,1353,1680,1647,1617,5,1602,179]),
  (scl [-21,-233,39,34,38,33,17],[179,180,1675,975,1602,1603,1618,1617,1537,1605,1146]),
  (scl [-227,-228,-233,232,45,44,40,17],[1613,1649,1602,372,427,525,8,1596,458]),
  (scl [-20,232,-30],[479,532,1113,1124,9]),
  (scl [-226,-230,-227],[1610,1617,5,1599]),
  (scl [48,46,49,-227,232,39,34,38,33,17],[1450,1574,9,1605,450,1602,1685]),
  (scl [-233,-227,232,39,34,44,40,38,33,17],[945,1682,1683,5]),
  (scl [-50,-227,39,34,38,33,17],[386,839,840,1602,1605,1685]),
  (scl [232,39,34,-30,17,-62],[446,428,202,193,1684,1603,1687,1540,1567,1599,5,1688,10,1237,1222,14,1602,1614]),
  (scl [-227,39,34,-30,17,-62],[1689,202,193,1688,1598,10,1540,1567,1599,1237,5,14,1654]),
  (scl [-30,-72,235,58,-62,234],[1019,193,202,428,446,1015,945,1681,1689,1690,1603,180,459,600,5,1602,1626,1629,1357]),
  (scl [-232,-226,-20],[180,5,1080,994,215,1553,1632,10,1355]),
  (scl [-51,24,-226,-20],[1692,180,5,532,1080,479,994,229,1355,9,1625,1631,1628,1112,1381]),
  (scl [-49,33,38,39,34,-20,-72,78,-62],[529,1019,459,1602,180,5,215,1182,1693,10,1634,1513,1633,1627,530,470,476,592,13,1605,781]),
  (scl [33,38,39,34,-20,-72,78,-62],[180,5,1019,459,1602,215,1182,1693,10,1627,1692,532,479,1694,9,1450,1123,1605]),
  (scl [-29,232,-20],[532,479,1112,1087,9]),
  (scl [-48,39,34,-20,-72,78,-62],[1019,459,1602,1692,1696,180,5,215,229,1104,10,899,1624,1695,1679])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC29 : List Step := [
  (scl [39,34,-20,-72,78,-62],[1019,459,1602,1692,1696,180,5,532,479,215,1697,9,1110,593,1693,1695,10,1679,1624]),
  (scl [34,-20,30,-72,78,-62],[1019,459,1602,1692,1696,1370,180,5,215,945,1698,203,902,913,406,426,588,492,1693,1604,1371,10,1669]),
  (scl [-20,30,-72,78,-62],[1019,180,215,459,5,1602,1692,1696,1699,888,407,408,1281,1604,1693,1624,10]),
  (scl [-229,-226,-227],[1609,1616,5,1599]),
  (scl [-34,29,24,229,30],[888,407,408,1604]),
  (scl [29,24,231,-21,229,30,17],[899,1599,1679,1702,975,1682,1537,913,406,1604]),
  (scl [34,33,38,231,232,-21,17],[1599,945,975,1682,426,440,588,1337,8,457]),
  (scl [24,237,231,232,-21,229,30,-72,-62],[619,1019,899,1703,1169,1224,1229,14,1274,1704,1149,463,940,9]),
  (scl [237,231,-62,232,-21,229,30,-72],[1705,1063,471,1182,1281,903,804,945,975,8]),
  (scl [-21,-226,-227,30,-72,-62],[1701,1599,1619,1618,1623,1706]),
  (scl [-29,104,233,240,232,-72,-62],[1224,1229,1353,10,1355,1236]),
  (scl [-51,26,42,29,24,231,229,30],[508,1220,1385,1604]),
  (scl [-50,-81,24,233,231,232,-228,229,-227,30],[1399,1353,1405]),
  (scl [-226,-227,30,-72,-62],[1685,1701,1707,5,1612,1615,1611,1613,1614,1540,1567,1409,14,942,1708,1710,10,229,1181,1381,1709,1382]),
  (scl [-51,229,232,-18,30,-72,-62],[525,450,229,1181,1220,1223,1217,9,1604,1109]),
  (scl [-24,-233,232,-228,40,-227,17],[1063,1281,1683,945]),
  (scl [-34,24,229,-18,30],[444,1702]),
  (scl [229,232,-227,30,-72,-62],[1019,1711,1602,179,5,454,386,1712,10,1647,1713,899,1714,945,1683,440,1069,1100,1074,1605,1679]),
  (scl [232,-227,30,-72,235,-62,234],[1019,1711,1602,179,5,386,1715,1635,1636,1638,1641,1642,1643,1644,1645,1409,10,1415,899]),
  (scl [-72,235,78,58,-62,234],[1019,1691,1700,1603,1711,1602,179,386,5,1716,1601,1598,1637,1654,1655,1648,10,1678]),
  (scl [-20,-233,-232],[180,1553,5]),
  (scl [-233,-232],[1718,1603,1601,1598,1658,1666,1650,206,209,1075,1673,5,945,975,1333,1335,1332,1334,1063,903,8]),
  (scl [-227,-232],[1719,1599,5,1567,1540,1601,1651,1652,1612,1637,1653,1654,1655,1648,14,1425,942,10,1355,1678,1236,1030,1085,1702,1677]),
  (scl [-232],[1719,1599,5,1720,1603,215,994,459,1080,1692,10,1602,1355,1378,1670]),
  (scl [-20,233],[1721,1599,5,215,479,532,1684,1696,10,229,1181,1220,9,1111,1110,1555,1604]),
  (scl [30,-51,29,24,229,-227],[1721,1220,1181,229,1679,899,1604,1702,203,1111,1242,1351,1686]),
  (scl [49,-30,-51,38,233],[1721,1222,1722,1603,1599,5,1351,1602,1685,1611,1384]),
  (scl [-51,29,24,229,233],[899,1722,1603,1599,5,1723,1222,1724,1094,1602,1685,1611,1381])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC30 : List Step := [
  (scl [-49,29,24,229,233],[1721,1725,10,840,839,1679,899,1722,1603,1599,5,451,590,1149,1688,1605,1350,1646]),
  (scl [29,24,229,233],[1721,899,1722,1603,1679,1725,10,1726,1353,216,718,780,1688]),
  (scl [-50,24,229,233],[1721,1727,1673,899,1722,1603,1599,5,1567,1540,386,1602,1685,1611,1614,14,1710,1399,193,428,446,1353,1423,718]),
  (scl [24,229,233],[1722,1603,1599,5,1567,1540,1727,1673,1728,10,1217,1236,1602,1615,1614,1355,14,942]),
  (scl [-226,-24,233],[1721,1722,1603,1599,5,1611,1614,1409]),
  (scl [-18,-51,-24],[1721,229,450,525,1231,9]),
  (scl [-51,226,-24],[1721,1731,1602,1351,1103]),
  (scl [-24,233],[1721,1730,1732,10,386,1602,216,1103,1353]),
  (scl [233],[1721,1540,1567,1599,5,1722,1603,1733,899,1729,1635,1639,1640,1701,1636,1641,1642,1643,1644,1645,14,1415,10,386,1421,1602,1353,216]),
  (scl [-44,39,230,33,34,38],[1069,1100,1605]),
  (scl [-49,231,230,33,-17,38],[1075,945,209,206,458,590,1735,8,461,462,1605]),
  (scl [-35,49],[1721,1123,1574]),
  (scl [-39,229,-17,24],[1673,203,913,406,904,1604]),
  (scl [-35,230,-227,33,-17,38],[1734,1675,1737,5,1736,1649]),
  (scl [230,-227,39,33,-17,38],[1721,1734,1075,945,216,209,206,1735,1739,1605,425,461,1450,8,1145,1649,5]),
  (scl [-227,229,-17,24],[1734,1721,1738,1673,1679,1075,945,216,209,206,899,1740,1647,1665,5,975,1333,1328,1358,1426,8,199,457,9]),
  (scl [231,229,-17,24],[1721,1741,1603,1370,1075,945,1673,209,206,1371,1369,584,600,1426]),
  (scl [229,-17,226,24],[1734,1741,1603,180,529,5,1742,1672,1377,988,1065,14]),
  (scl [-231,-229],[1734,1669,1657,5,1603,180]),
  (scl [-43,48,46],[1721,199,458,9]),
  (scl [-159,-47,-33,126,-21,-17],[1186,1185,711,1197,1196,1608]),
  (scl [-47,-33,126,-66,234,-21,-17],[478,959,1214,620,520,1187,512,1188,1746,1079,1077,1120,1118,1606]),
  (scl [70,59,63,62,53,60,57,56,55,234,-17],[1118,580,1606,1120]),
  (scl [-66,241,234,230,-21,231,-17,38],[1721,180,1603,1075,975,1159,945,216,209,206,520,620,1214,725,959,1337,1327,1740,478,1745,8,1747,9,1321,1251,1254,1253,1258,1259,1158,1176,1748,1077,1261,586,1257,1262,1260,18]),
  (scl [-70,54,-44,-33,-49,57,234,-17],[1126,1120,478,929,980,1000,876,480,555,1606]),
  (scl [-49,-81,66,76,236,235,234,230,-21,231,-17,38,72],[421,420,1075,975,945,587,209,206,458,470,476,640,1736,8,478,695,429,432,1249,1126,1120,1750,12,403,405,1122,1250,1252,1606,435,472,13]),
  (scl [-33,49,-81,66,235,234,-21,231,-17,72],[1721,421,420,1075,975,945,587,216,209,206,478,695,1193,1327,1745,9,8,1191,1189,1746,429,432,1120,1077,12,403,405,1008,474,624,1190,1606]),
  (scl [-21,-229,-17,38,72],[1734,1721,1744,1075,945,209,206,180,619,975,1603,1656,1659,1660,1662,1661,1664,1513,1749,623,14,1751,1752,1740,440,1337,8,457])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC31 : List Step := [
  (scl [237,-20,-228,226],[1734,1377,529,988,1065,14]),
  (scl [-17,226,24,72],[1734,899,1743,1753,5,1638,1671,1603,1754]),
  (scl [-34,-18,24],[1734,179,5,459,1603,1638,444,441,1702]),
  (scl [226,24,72],[1721,1734,899,1755,1602,179,454,459,5,1603,1647,1638,1756,945,1683,440,1074,1679,1069,1100,1605]),
  (scl [-44,-20,29,229,24],[1073,501,1426]),
  (scl [-27,44,-20,231,45],[600,1131,1359]),
  (scl [-228,29,45,229,-226,24],[1734,1721,1613,1630,1603,1684,1370,1758,600,1385,1759,1604,914,1072,1332]),
  (scl [29,45,229,17,-226,24],[1721,1734,1149,899,1679,1760,5,180,1704,1603,1618]),
  (scl [-59,-33,-21,-29],[1292,1186,1185,1268,1269,1270,1608]),
  (scl [-54,-48,-33,-21,-29],[1292,1186,1185,1289,1290,1291,1608]),
  (scl [-41,-81,76,-33,-21,236,235,234,-29,72],[1721,1762,1274,695,478,1006,506,601,1674,468,998,487,488,9,1151,543,691,854,838,13,1039,621,1763,1606,521,1214,1287,1288,12]),
  (scl [-43],[457,614,1745]),
  (scl [-57,67,69,-33,-81,-21,235,-29,72],[1721,695,927,521,1214,1095,1280,12,1007,1272,1287,9]),
  (scl [-71,54,55,60,57,62,59,53,-21,234,-29],[1006,403,1325,1606]),
  (scl [-63,70,66,71,77,73,74,67,69,64,76,236,235,72],[1039,591,13,12,779]),
  (scl [70,66,71,77,73,54,74,55,60,57,67,69,62,59,64,53,76,-21,236,235,234,58,72],[1768,1152,1606,12,595]),
  (scl [-70,54,55,60,57,62,59,53,234,58],[980,876,1606]),
  (scl [-47,55,60,67,69,-33,-81,76,-21,236,235,234,-29,72],[1766,1274,1762,695,478,1006,469,1267,473,475,1767,1770,1769,620,1323,1606]),
  (scl [-46,55,60,57,-33,-81,-21,234,-29],[1274,1762,478,1006,1273,1275,1278,1606]),
  (scl [-48,55,60,57,62,-33,76,-21,236,234,-29],[1762,478,1006,543,691,854,838,1763,13,1039,472,1606]),
  (scl [55,60,67,69,-33,-81,76,-21,236,235,234,-29,72],[1721,1766,1274,1762,695,478,1006,1771,1772,1773,9,470,476,640,1279,1767,1770,1769,620,1323,1606]),
  (scl [-55,-44,-33,-81,76,-21,236,235,-29,72],[1721,432,429,695,1000,1001,1023,1024,520,414,1277,835,1293,12,13,1250,474,854,9]),
  (scl [45,-81,76,-21,236,231,235,234,-29,38,72],[1765,1721,1673,1149,1704,975,467,1764,8,429,432,1775,1774,929,1037,1038,430,1397,1271,1122,624,9,543,691,13]),
  (scl [-55,-34,-21,-29],[1283,1285,1286,950]),
  (scl [-29,24,72],[1734,1721,1757,899,1006,1696,1603,1620,1621,1618,1622,1623,1613,5,619,1169,1513,14,1776,945,1004,433,434,451,507,767,768,463,254,437,603,1166,1283,611,9,691,940,838,1284,13,1039,621,1777,1151,1606,12,1287]),
  (scl [-21,229,24,72],[1734,1721,1778,1679,1757,899,180,619,1603,1741,1620,1621,1618,1622,1623,1761,1703,1704,1513,1004,433,434,451,507,767,768,463,1014,1085,585,1166,1283,1195,9,543,691,838,13,1039,621,1171,1151,12,405,1245,1282,1606]),
  (scl [229,24,72],[1734,1721,1778,1757,1779,5,1613,1760,1603,890,909,855,1684,1604]),
  (scl [-229,-226],[1734,1701,1624,1603,5,180])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC32 : List Step := [
  (scl [24,72],[1757,1780,1781]),
  (scl [-48,78,76,236,-21],[543,691,854,838,13]),
  (scl [-54,66,-47,-41,-21,-38],[1118,1264,1174,955,949]),
  (scl [62,57,55,54,77,73,74,60,76,236,235,234,72],[1151,1782,1172,13,435,1182,1676,1238,1064,1034,1030,1029,1026,1606,1770,403,1768]),
  (scl [-62,67,68,66,-47,65,235,-21,72],[1782,1064,1034,405,1263,12]),
  (scl [55,60,76,-41,236,235,234,-21,72],[1721,1782,1172,506,1674,1783,9,469,473,475,13,779,1182,1676,1238,1784,601,1064,1034,1151,1786,1785,521,1265,12]),
  (scl [60,76,-41,236,235,234,-21,72],[1721,1674,506,1782,1172,1783,9,469,473,475,13,1787,1024]),
  (scl [-21,-226,72],[1734,1765,1721,1782,1281,945,1182,471,1063,180,619,975,1603,1620,1621,1618,1622,1623,8,1513,506,1674,1788,488,14,1294,1266,9]),
  (scl [-20,-24],[1721,479,532,1104,1110,9]),
  (scl [48,49,47,-24],[1721,1765,1734,1790,1603,1281,945,471,1063,1382,9,216,506,525,8,1602,1618]),
  (scl [-226,72],[1734,1782,1790,1603,1789,1613,5]),
  (scl [-228,41,-48,-24],[1721,1734,1765,1790,1603,1281,945,471,1063,1713,1649,578,8]),
  (scl [41,-48,72],[1765,1734,1792,1782,1790,1603,1281,945,471,1063,1793,5,179,619,975,1602,8,725,1667,1668,623,1513,14,1783,1246,1172]),
  (scl [-41,226],[206,427,1602]),
  (scl [17,72],[1721,1734,1792,1782,1790,1603,1281,945,471,1063,1683,1602,5,179]),
  (scl [72],[1721,1765,1734,1782,1063,471,1182,1281,945,1790,1603,1792,1795,1794,1796,1103,1791,1382,1194,8,5,1649]),
  (scl [-63],[1797,931]),
  (scl [-57],[1797,982]),
  (scl [-78],[1797,431]),
  (scl [-228,-227,-17],[1734,1765,1721,1075,945,209,206,1649,1638,1742,1063,1103,1793,8,1382]),
  (scl [-24,-227,-17],[1765,1734,1721,1800,1075,1801,5,975,619,945,216,209,206,1063,1182,1103,8,1194,1667,1668,9,1513,1783]),
  (scl [-47,126,-33,76,-44,239,236,234,-21,-17],[1797,1800,1799,1798,1198,1060,1164,1082,1019,473,475,1162,1163,1746,1192,13,653,1077,1024,435,1748,1248,1247,1607]),
  (scl [-227,226,-17],[1734,1765,1721,1797,1800,1799,1798,1075,945,1019,216,209,206,1801,5,1082,619,975,1802,899,1743,1744,1656,1659,1662,1661,1663,1664,8,1513,1749,440,1164,801,623,1740,1327,14,1198,1060,1803,9,470,476,1320,1321,1249,1210,13,653,1750,1024,435,1748,1255,1256,1607]),
  (scl [226,-17],[1734,1804,1603,180,1790,5,1743,1671,1754]),
  (scl [-20,-17],[1805,1781,1075,945,1673,180,1790,5,1760]),
  (scl [-17],[1805,1781,1806,1603,1802,1741]),
  (scl [-228,-227],[1765,1721,1734,1807,1613,1647,1649,1638,1795,1602,372,454,1713,899,1756,945,8,440,1069,1100,1074,1605,1679]),
  (scl [-49,-33,-29,-227],[1797,1807,1734,1800,1798,1799,1808,5,619,179,1602,1623,1169,14,1620,1621,1006,1717,1762,1198,478,413,1513,1622,470,476,1279,13,1024,435,1606])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC33 : List Step := [
  (scl [55,-33,-29,-227],[1797,1807,1734,1721,1798,1799,1800,1809,1808,5,619,179,1602,1623,1169,14,1620,1621,1006,1717,1762,1198,478,413,1622,1513,1783,1772,9,1267,473,475,1606,13,435]),
  (scl [45,24,-227],[1807,1734,1797,1800,1721,899,1808,5,179,1602,1622,619,1623,1513,1783,1337,1781,1149,1761,1682,1169,1198,14,1809,1810,1024,1277,1293,13,9,475]),
  (scl [-45,-227],[1800,1807,1734,1721,1808,5,179,1602,1622,619,1623,1513,1783,451,507,463,9]),
  (scl [-227],[1807,1734,1797,1765,1800,1798,1799,1808,5,179,619,1602,1620,1618,1622,1623,1529,1513,1783,1812,1149,1811,975,177,1026,1029,1030,1063,471,1182,1035,1711,8,1674,1791,469,473,475,13,1024,435,1238,1606,1784]),
  (scl [20],[1813,1603]),
  (scl [-21],[1814,180]),
  (scl [-18],[1814,459]),
  (scl [-30],[1814,1721,1684]),
  (scl [-29],[1814,1721,1696]),
  (scl [-24],[1814,1790]),
  (scl [228],[1815,5]),
  (scl [226],[1816,1807,1602]),
  (scl [-229],[1820,1821,1734,1624]),
  (scl [45],[1820,1819,1822,1821,1818,1760]),
  (scl [-34],[1822,1819,1818,1817,1702]),
  ([],[1823,1824,945])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24,traceTableC25,traceTableC26,traceTableC27,traceTableC28,traceTableC29,traceTableC30,traceTableC31,traceTableC32,traceTableC33].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL01100
namespace FLTrial.K9RefinedL01100
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,3,5,6,7,8,10,11] [⟨140,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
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
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,3,4,5,6],
  .capacity [0,3,4,5,7],
  .capacity [0,3,4,5,8],
  .capacity [0,3,4,5,9],
  .capacity [0,3,4,5,10],
  .capacity [0,3,4,5,11],
  .capacity [0,3,4,5,12],
  .capacity [0,3,4,5,13],
  .capacity [0,3,4,5,14],
  .capacity [0,3,4,5,15],
  .capacity [0,3,4,5,17],
  .capacity [0,3,4,6,10]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,3,4,7,10],
  .capacity [0,3,4,8,10],
  .capacity [0,3,4,9,10],
  .capacity [0,3,4,10,11],
  .capacity [0,3,4,10,12],
  .capacity [0,3,4,10,13],
  .capacity [0,3,4,10,14],
  .capacity [0,3,4,10,20],
  .capacity [0,3,4,19,20],
  .capacity [0,3,5,6,7],
  .capacity [0,3,5,6,10],
  .capacity [0,3,5,6,17],
  .capacity [0,3,5,6,20],
  .capacity [0,3,5,7,9],
  .capacity [0,3,5,7,10],
  .capacity [0,3,5,7,17]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,3,5,8,9],
  .capacity [0,3,5,8,10],
  .capacity [0,3,5,8,12],
  .capacity [0,3,5,8,17],
  .capacity [0,3,5,9,10],
  .capacity [0,3,5,9,12],
  .capacity [0,3,5,9,17],
  .capacity [0,3,5,9,20],
  .capacity [0,3,5,10,13],
  .capacity [0,3,5,10,14],
  .capacity [0,3,5,10,19],
  .capacity [0,3,5,10,20],
  .capacity [0,4,5,6,7],
  .capacity [0,4,5,6,8],
  .capacity [0,4,5,6,9],
  .capacity [0,4,5,6,10]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,4,5,6,11],
  .capacity [0,4,5,6,12],
  .capacity [0,4,5,6,13],
  .capacity [0,4,5,6,14],
  .capacity [0,4,5,6,16],
  .capacity [0,4,5,6,17],
  .capacity [0,4,5,6,19],
  .capacity [0,4,5,7,8],
  .capacity [0,4,5,7,9],
  .capacity [0,4,5,7,10],
  .capacity [0,4,5,7,11],
  .capacity [0,4,5,7,12],
  .capacity [0,4,5,7,13],
  .capacity [0,4,5,7,14],
  .capacity [0,4,5,7,17],
  .capacity [0,4,5,7,19]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,4,5,8,9],
  .capacity [0,4,5,8,10],
  .capacity [0,4,5,8,11],
  .capacity [0,4,5,8,12],
  .capacity [0,4,5,8,13],
  .capacity [0,4,5,8,14],
  .capacity [0,4,5,8,17],
  .capacity [0,4,5,8,19],
  .capacity [0,4,5,8,20],
  .capacity [0,4,5,9,10],
  .capacity [0,4,5,9,11],
  .capacity [0,4,5,9,12],
  .capacity [0,4,5,9,13],
  .capacity [0,4,5,9,14],
  .capacity [0,4,5,9,17],
  .capacity [0,4,5,10,11]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,4,5,10,12],
  .capacity [0,4,5,10,13],
  .capacity [0,4,5,10,14],
  .capacity [0,4,5,10,16],
  .capacity [0,4,5,10,17],
  .capacity [0,4,5,10,20],
  .capacity [0,4,5,11,14],
  .capacity [0,4,5,11,17],
  .capacity [0,4,5,12,14],
  .capacity [0,4,5,12,17],
  .capacity [0,4,5,13,14],
  .capacity [0,4,5,13,17],
  .capacity [0,4,5,13,19],
  .capacity [0,4,5,14,17],
  .capacity [0,4,5,14,20],
  .capacity [0,4,5,16,17]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [0,4,6,7,10],
  .capacity [0,4,6,8,10],
  .capacity [0,4,6,9,10],
  .capacity [0,4,6,10,11],
  .capacity [0,4,6,10,12],
  .capacity [0,4,6,10,13],
  .capacity [0,4,6,10,14],
  .capacity [0,4,6,10,16],
  .capacity [0,4,6,10,18],
  .capacity [0,4,6,10,19],
  .capacity [0,4,6,10,20],
  .capacity [0,4,7,8,10],
  .capacity [0,4,7,9,10],
  .capacity [0,4,7,10,11],
  .capacity [0,4,7,10,12],
  .capacity [0,4,7,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [0,4,7,10,19],
  .capacity [0,4,8,9,10],
  .capacity [0,4,8,10,13],
  .capacity [0,4,8,10,14],
  .capacity [0,4,8,10,19],
  .capacity [0,4,9,10,11],
  .capacity [0,4,9,10,12],
  .capacity [0,4,9,10,13],
  .capacity [0,4,9,10,14],
  .capacity [0,4,9,19,20],
  .capacity [0,4,10,11,14],
  .capacity [0,4,10,12,14],
  .capacity [0,4,10,13,14],
  .capacity [0,4,10,14,16],
  .capacity [0,4,14,19,20],
  .capacity [0,5,6,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [0,5,6,9,10],
  .capacity [0,5,6,9,17],
  .capacity [0,5,6,10,14],
  .capacity [0,5,6,10,17],
  .capacity [0,5,6,14,17],
  .capacity [0,5,6,17,19],
  .capacity [0,5,7,9,10],
  .capacity [0,5,7,9,17],
  .capacity [0,5,8,9,10],
  .capacity [0,5,8,9,17],
  .capacity [0,5,8,10,12],
  .capacity [0,5,8,10,14],
  .capacity [0,5,8,10,17],
  .capacity [0,5,9,10,11],
  .capacity [0,5,9,10,14],
  .capacity [0,5,9,10,17]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [0,5,9,14,17],
  .capacity [0,5,10,11,14],
  .capacity [0,5,10,14,17],
  .capacity [0,5,11,14,17],
  .capacity [0,5,17,19,20],
  .capacity [0,9,10,14,20],
  .capacity [3,4,5,17,20],
  .capacity [4,5,6,17,20],
  .capacity [4,5,9,13,20],
  .capacity [4,8,10,13,20],
  .capacity [5,10,14,19,20]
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
noncomputable def units : List Lit := scl [-1,7,12,-19,-37]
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

end FLTrial.K9RefinedL01100

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL01100_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL01100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL01100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL01100_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL01100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL01100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL01100_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL01100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL01100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL01100_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL01100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL01100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL01100_37 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL01100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 37 = true ↔ a 1 + a 5 = a 2 + a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL01100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(4,-1),(5,1)] (by decide) ⟨37,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL01100 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 2 + a 4))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hb
  apply FLTrial.K9RefinedL01100.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,true), (12,true), (19,false), (37,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL01100_1 a h0).1 h))
  · exact (br_K9RefinedL01100_7 a h0).2 c1
  · exact (br_K9RefinedL01100_12 a h0).2 c2
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL01100_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL01100_37 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1_H4_R1.H1 := FLTrial.Step.S9_K9RefinedL01100
