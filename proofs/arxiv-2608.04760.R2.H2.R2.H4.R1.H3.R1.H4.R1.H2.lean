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
namespace FLTrial.K9RefinedL10001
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
  [(141,false),(160,false),(159,false),(158,false),(157,false),(156,false),(155,false)],
  [(141,false),(160,false),(159,false),(158,false),(157,false),(156,false),(175,false)],
  [(141,false),(160,false),(159,false),(158,false),(177,false),(176,false),(175,false)],
  [(141,false),(160,false),(179,false),(178,false),(177,false),(176,false),(175,false)],
  [(127,false),(128,false),(179,false),(178,false),(177,false),(176,false),(175,false)],
  [(141,false),(160,false),(159,false),(158,false),(157,false),(156,false),(201,false)],
  [(141,false),(160,false),(159,false),(158,false),(157,false),(202,false),(201,false)],
  [(141,false),(160,false),(159,false),(158,false),(177,false),(176,false),(201,false)],
  [(141,false),(160,false),(179,false),(178,false),(177,false),(176,false),(201,false)],
  [(180,false),(205,false),(129,false),(203,false),(204,false),(202,false),(201,false)],
  [(161,false),(209,false),(210,false),(144,false),(208,false),(207,false),(206,false)],
  [(224,true),(7,true),(8,true),(9,true),(10,true),(11,true)],
  [(225,true),(12,true),(13,true),(14,true),(15,true)],
  [(226,true),(16,true),(17,true),(18,true)],
  [(227,true),(19,true),(20,true)],
  [(228,true),(21,true)],
  [(229,true),(22,true),(23,true),(24,true),(25,true),(26,true),(27,true),(28,true),(29,true),(30,true),(31,true)],
  [(230,true),(32,true),(33,true),(34,true),(35,true),(36,true),(37,true),(38,true),(39,true)],
  [(231,true),(40,true),(41,true),(42,true),(43,true),(44,true),(45,true)],
  [(232,true),(46,true),(47,true),(48,true),(49,true)]
]
noncomputable def baseTableC1 : List Clause := [
  [(233,true),(50,true),(51,true)],
  [(234,true),(52,true),(53,true),(54,true),(55,true),(56,true),(57,true),(58,true),(59,true),(60,true),(61,true),(62,true),(63,true)],
  [(235,true),(64,true),(65,true),(66,true),(67,true),(68,true),(69,true),(70,true),(71,true),(72,true)],
  [(236,true),(73,true),(74,true),(75,true),(76,true),(77,true),(78,true)],
  [(237,true),(79,true),(80,true),(81,true)],
  [(238,true),(82,true),(83,true),(84,true),(85,true),(86,true),(87,true),(88,true),(89,true),(90,true),(91,true),(92,true),(93,true)],
  [(239,true),(94,true),(95,true),(96,true),(97,true),(98,true),(99,true),(100,true),(101,true)],
  [(240,true),(102,true),(103,true),(104,true),(105,true)],
  [(241,true),(106,true),(107,true),(108,true),(109,true),(110,true),(111,true),(112,true),(113,true),(114,true),(115,true)],
  [(242,true),(116,true),(117,true),(118,true),(119,true),(120,true)],
  [(243,true),(121,true),(122,true),(123,true),(124,true),(125,true),(126,true)],
  [(224,false),(225,false),(226,false),(227,false),(228,false)],
  [(224,false),(225,false),(226,false),(227,false),(232,false)],
  [(224,false),(225,false),(226,false),(227,false),(233,false)],
  [(224,false),(225,false),(226,false),(227,false),(243,false)],
  [(224,false),(225,false),(226,false),(228,false),(237,false)],
  [(224,false),(225,false),(227,false),(228,false),(231,false)],
  [(224,false),(225,false),(227,false),(228,false),(232,false)],
  [(224,false),(225,false),(227,false),(228,false),(233,false)],
  [(224,false),(225,false),(227,false),(228,false),(236,false)]
]
noncomputable def baseTableC2 : List Clause := [
  [(224,false),(225,false),(227,false),(228,false),(237,false)],
  [(224,false),(225,false),(227,false),(228,false),(243,false)],
  [(224,false),(225,false),(227,false),(229,false),(233,false)],
  [(224,false),(225,false),(227,false),(230,false),(233,false)],
  [(224,false),(225,false),(227,false),(231,false),(232,false)],
  [(224,false),(225,false),(227,false),(231,false),(233,false)],
  [(224,false),(225,false),(227,false),(232,false),(233,false)],
  [(224,false),(225,false),(227,false),(232,false),(236,false)],
  [(224,false),(225,false),(227,false),(232,false),(237,false)],
  [(224,false),(225,false),(227,false),(233,false),(234,false)],
  [(224,false),(225,false),(227,false),(233,false),(236,false)],
  [(224,false),(225,false),(227,false),(233,false),(237,false)],
  [(224,false),(225,false),(227,false),(233,false),(238,false)],
  [(224,false),(225,false),(227,false),(233,false),(239,false)],
  [(224,false),(225,false),(227,false),(233,false),(240,false)],
  [(224,false),(225,false),(227,false),(233,false),(242,false)],
  [(224,false),(225,false),(227,false),(233,false),(243,false)],
  [(224,false),(225,false),(227,false),(242,false),(243,false)],
  [(224,false),(225,false),(228,false),(229,false),(237,false)],
  [(224,false),(225,false),(228,false),(230,false),(237,false)]
]
noncomputable def baseTableC3 : List Clause := [
  [(224,false),(225,false),(228,false),(231,false),(237,false)],
  [(224,false),(225,false),(228,false),(232,false),(237,false)],
  [(224,false),(225,false),(228,false),(233,false),(236,false)],
  [(224,false),(225,false),(228,false),(233,false),(237,false)],
  [(224,false),(225,false),(228,false),(237,false),(240,false)],
  [(224,false),(225,false),(228,false),(237,false),(241,false)],
  [(224,false),(225,false),(228,false),(237,false),(243,false)],
  [(224,false),(225,false),(237,false),(242,false),(243,false)],
  [(224,false),(226,false),(227,false),(228,false),(230,false)],
  [(224,false),(226,false),(227,false),(228,false),(231,false)],
  [(224,false),(226,false),(227,false),(228,false),(232,false)],
  [(224,false),(226,false),(227,false),(228,false),(233,false)],
  [(224,false),(226,false),(227,false),(228,false),(235,false)],
  [(224,false),(226,false),(227,false),(228,false),(236,false)],
  [(224,false),(226,false),(227,false),(228,false),(237,false)],
  [(224,false),(226,false),(227,false),(228,false),(243,false)],
  [(224,false),(226,false),(227,false),(229,false),(233,false)],
  [(224,false),(226,false),(227,false),(230,false),(233,false)],
  [(224,false),(226,false),(227,false),(231,false),(232,false)],
  [(224,false),(226,false),(227,false),(231,false),(233,false)]
]
noncomputable def baseTableC4 : List Clause := [
  [(224,false),(226,false),(227,false),(232,false),(233,false)],
  [(224,false),(226,false),(227,false),(232,false),(236,false)],
  [(224,false),(226,false),(227,false),(232,false),(243,false)],
  [(224,false),(226,false),(227,false),(233,false),(235,false)],
  [(224,false),(226,false),(227,false),(233,false),(236,false)],
  [(224,false),(226,false),(227,false),(233,false),(239,false)],
  [(224,false),(226,false),(227,false),(233,false),(240,false)],
  [(224,false),(226,false),(227,false),(233,false),(243,false)],
  [(224,false),(226,false),(228,false),(231,false),(237,false)],
  [(224,false),(226,false),(228,false),(232,false),(233,false)],
  [(224,false),(226,false),(228,false),(232,false),(237,false)],
  [(224,false),(226,false),(228,false),(233,false),(236,false)],
  [(224,false),(226,false),(228,false),(233,false),(237,false)],
  [(224,false),(226,false),(228,false),(237,false),(243,false)],
  [(224,false),(226,false),(228,false),(242,false),(243,false)],
  [(224,false),(227,false),(228,false),(229,false),(236,false)],
  [(224,false),(227,false),(228,false),(229,false),(237,false)],
  [(224,false),(227,false),(228,false),(230,false),(237,false)],
  [(224,false),(227,false),(228,false),(231,false),(237,false)],
  [(224,false),(227,false),(228,false),(232,false),(233,false)]
]
noncomputable def baseTableC5 : List Clause := [
  [(224,false),(227,false),(228,false),(232,false),(236,false)],
  [(224,false),(227,false),(228,false),(232,false),(237,false)],
  [(224,false),(227,false),(228,false),(233,false),(236,false)],
  [(224,false),(227,false),(228,false),(233,false),(237,false)],
  [(224,false),(227,false),(228,false),(233,false),(242,false)],
  [(224,false),(227,false),(228,false),(233,false),(243,false)],
  [(224,false),(227,false),(228,false),(234,false),(237,false)],
  [(224,false),(227,false),(228,false),(235,false),(237,false)],
  [(224,false),(227,false),(228,false),(236,false),(237,false)],
  [(224,false),(227,false),(228,false),(236,false),(238,false)],
  [(224,false),(227,false),(228,false),(236,false),(239,false)],
  [(224,false),(227,false),(228,false),(236,false),(240,false)],
  [(224,false),(227,false),(228,false),(236,false),(242,false)],
  [(224,false),(227,false),(228,false),(236,false),(243,false)],
  [(224,false),(227,false),(228,false),(237,false),(240,false)],
  [(224,false),(227,false),(228,false),(237,false),(243,false)],
  [(224,false),(227,false),(229,false),(232,false),(236,false)],
  [(224,false),(227,false),(229,false),(233,false),(238,false)],
  [(224,false),(227,false),(229,false),(233,false),(239,false)],
  [(224,false),(227,false),(229,false),(233,false),(240,false)]
]
noncomputable def baseTableC6 : List Clause := [
  [(224,false),(227,false),(229,false),(233,false),(243,false)],
  [(224,false),(227,false),(231,false),(232,false),(233,false)],
  [(224,false),(227,false),(231,false),(232,false),(237,false)],
  [(224,false),(227,false),(231,false),(233,false),(237,false)],
  [(224,false),(227,false),(232,false),(233,false),(236,false)],
  [(224,false),(227,false),(232,false),(233,false),(237,false)],
  [(224,false),(227,false),(232,false),(233,false),(243,false)],
  [(224,false),(227,false),(232,false),(236,false),(240,false)],
  [(224,false),(227,false),(233,false),(238,false),(240,false)],
  [(224,false),(227,false),(233,false),(239,false),(242,false)],
  [(224,false),(227,false),(233,false),(240,false),(243,false)],
  [(224,false),(227,false),(233,false),(242,false),(243,false)],
  [(224,false),(228,false),(229,false),(232,false),(237,false)],
  [(224,false),(228,false),(229,false),(233,false),(237,false)],
  [(224,false),(228,false),(229,false),(237,false),(238,false)],
  [(224,false),(228,false),(229,false),(237,false),(240,false)],
  [(224,false),(228,false),(229,false),(237,false),(242,false)],
  [(224,false),(228,false),(230,false),(232,false),(237,false)],
  [(224,false),(228,false),(230,false),(233,false),(237,false)],
  [(224,false),(228,false),(230,false),(237,false),(242,false)]
]
noncomputable def baseTableC7 : List Clause := [
  [(224,false),(228,false),(231,false),(233,false),(236,false)],
  [(224,false),(228,false),(231,false),(233,false),(237,false)],
  [(224,false),(228,false),(232,false),(233,false),(236,false)],
  [(224,false),(228,false),(232,false),(233,false),(237,false)],
  [(224,false),(228,false),(232,false),(237,false),(239,false)],
  [(224,false),(228,false),(233,false),(237,false),(239,false)],
  [(224,false),(228,false),(233,false),(237,false),(240,false)],
  [(224,false),(228,false),(233,false),(237,false),(243,false)],
  [(224,false),(228,false),(237,false),(239,false),(240,false)],
  [(224,false),(228,false),(237,false),(240,false),(242,false)],
  [(225,false),(226,false),(227,false),(228,false),(229,false)],
  [(225,false),(226,false),(227,false),(228,false),(230,false)],
  [(225,false),(226,false),(227,false),(228,false),(231,false)],
  [(225,false),(226,false),(227,false),(228,false),(232,false)],
  [(225,false),(226,false),(227,false),(228,false),(233,false)],
  [(225,false),(226,false),(227,false),(228,false),(234,false)],
  [(225,false),(226,false),(227,false),(228,false),(236,false)],
  [(225,false),(226,false),(227,false),(228,false),(237,false)],
  [(225,false),(226,false),(227,false),(228,false),(240,false)],
  [(225,false),(226,false),(227,false),(228,false),(242,false)]
]
noncomputable def baseTableC8 : List Clause := [
  [(225,false),(226,false),(227,false),(228,false),(243,false)],
  [(225,false),(226,false),(227,false),(229,false),(233,false)],
  [(225,false),(226,false),(227,false),(230,false),(232,false)],
  [(225,false),(226,false),(227,false),(230,false),(233,false)],
  [(225,false),(226,false),(227,false),(231,false),(232,false)],
  [(225,false),(226,false),(227,false),(231,false),(233,false)],
  [(225,false),(226,false),(227,false),(232,false),(233,false)],
  [(225,false),(226,false),(227,false),(232,false),(236,false)],
  [(225,false),(226,false),(227,false),(232,false),(240,false)],
  [(225,false),(226,false),(227,false),(232,false),(242,false)],
  [(225,false),(226,false),(227,false),(233,false),(234,false)],
  [(225,false),(226,false),(227,false),(233,false),(235,false)],
  [(225,false),(226,false),(227,false),(233,false),(236,false)],
  [(225,false),(226,false),(227,false),(233,false),(240,false)],
  [(225,false),(226,false),(227,false),(233,false),(243,false)],
  [(225,false),(226,false),(227,false),(242,false),(243,false)],
  [(225,false),(226,false),(228,false),(229,false),(237,false)],
  [(225,false),(226,false),(228,false),(230,false),(237,false)],
  [(225,false),(226,false),(228,false),(231,false),(237,false)],
  [(225,false),(226,false),(228,false),(232,false),(237,false)]
]
noncomputable def baseTableC9 : List Clause := [
  [(225,false),(226,false),(228,false),(233,false),(236,false)],
  [(225,false),(226,false),(228,false),(233,false),(237,false)],
  [(225,false),(226,false),(228,false),(237,false),(243,false)],
  [(225,false),(227,false),(228,false),(229,false),(231,false)],
  [(225,false),(227,false),(228,false),(229,false),(236,false)],
  [(225,false),(227,false),(228,false),(229,false),(237,false)],
  [(225,false),(227,false),(228,false),(230,false),(231,false)],
  [(225,false),(227,false),(228,false),(230,false),(232,false)],
  [(225,false),(227,false),(228,false),(230,false),(233,false)],
  [(225,false),(227,false),(228,false),(230,false),(236,false)],
  [(225,false),(227,false),(228,false),(230,false),(237,false)],
  [(225,false),(227,false),(228,false),(230,false),(243,false)],
  [(225,false),(227,false),(228,false),(231,false),(232,false)],
  [(225,false),(227,false),(228,false),(231,false),(233,false)],
  [(225,false),(227,false),(228,false),(231,false),(236,false)],
  [(225,false),(227,false),(228,false),(231,false),(237,false)],
  [(225,false),(227,false),(228,false),(231,false),(242,false)],
  [(225,false),(227,false),(228,false),(231,false),(243,false)],
  [(225,false),(227,false),(228,false),(232,false),(233,false)],
  [(225,false),(227,false),(228,false),(232,false),(236,false)]
]
noncomputable def baseTableC10 : List Clause := [
  [(225,false),(227,false),(228,false),(232,false),(237,false)],
  [(225,false),(227,false),(228,false),(232,false),(240,false)],
  [(225,false),(227,false),(228,false),(232,false),(242,false)],
  [(225,false),(227,false),(228,false),(232,false),(243,false)],
  [(225,false),(227,false),(228,false),(233,false),(236,false)],
  [(225,false),(227,false),(228,false),(233,false),(237,false)],
  [(225,false),(227,false),(228,false),(233,false),(243,false)],
  [(225,false),(227,false),(228,false),(234,false),(237,false)],
  [(225,false),(227,false),(228,false),(236,false),(237,false)],
  [(225,false),(227,false),(228,false),(236,false),(242,false)],
  [(225,false),(227,false),(228,false),(237,false),(243,false)],
  [(225,false),(227,false),(229,false),(230,false),(233,false)],
  [(225,false),(227,false),(229,false),(231,false),(233,false)],
  [(225,false),(227,false),(229,false),(232,false),(233,false)],
  [(225,false),(227,false),(229,false),(233,false),(234,false)],
  [(225,false),(227,false),(229,false),(233,false),(242,false)],
  [(225,false),(227,false),(230,false),(231,false),(233,false)],
  [(225,false),(227,false),(230,false),(232,false),(233,false)],
  [(225,false),(227,false),(230,false),(232,false),(236,false)],
  [(225,false),(227,false),(230,false),(233,false),(234,false)]
]
noncomputable def baseTableC11 : List Clause := [
  [(225,false),(227,false),(230,false),(233,false),(236,false)],
  [(225,false),(227,false),(230,false),(233,false),(237,false)],
  [(225,false),(227,false),(230,false),(233,false),(238,false)],
  [(225,false),(227,false),(230,false),(233,false),(240,false)],
  [(225,false),(227,false),(230,false),(242,false),(243,false)],
  [(225,false),(227,false),(231,false),(232,false),(233,false)],
  [(225,false),(227,false),(231,false),(233,false),(234,false)],
  [(225,false),(227,false),(231,false),(233,false),(236,false)],
  [(225,false),(227,false),(231,false),(233,false),(237,false)],
  [(225,false),(227,false),(231,false),(233,false),(240,false)],
  [(225,false),(227,false),(231,false),(233,false),(242,false)],
  [(225,false),(227,false),(232,false),(233,false),(236,false)],
  [(225,false),(227,false),(232,false),(233,false),(237,false)],
  [(225,false),(227,false),(232,false),(233,false),(240,false)],
  [(225,false),(227,false),(232,false),(236,false),(239,false)],
  [(225,false),(227,false),(232,false),(236,false),(240,false)],
  [(225,false),(227,false),(232,false),(242,false),(243,false)],
  [(225,false),(227,false),(233,false),(236,false),(242,false)],
  [(225,false),(227,false),(240,false),(242,false),(243,false)],
  [(225,false),(228,false),(229,false),(230,false),(237,false)]
]
noncomputable def baseTableC12 : List Clause := [
  [(225,false),(228,false),(229,false),(232,false),(237,false)],
  [(225,false),(228,false),(229,false),(233,false),(236,false)],
  [(225,false),(228,false),(229,false),(233,false),(237,false)],
  [(225,false),(228,false),(229,false),(237,false),(242,false)],
  [(225,false),(228,false),(229,false),(237,false),(243,false)],
  [(225,false),(228,false),(230,false),(233,false),(237,false)],
  [(225,false),(228,false),(230,false),(234,false),(237,false)],
  [(225,false),(228,false),(230,false),(237,false),(243,false)],
  [(225,false),(228,false),(230,false),(242,false),(243,false)],
  [(225,false),(228,false),(231,false),(232,false),(237,false)],
  [(225,false),(228,false),(231,false),(233,false),(236,false)],
  [(225,false),(228,false),(231,false),(233,false),(237,false)],
  [(225,false),(228,false),(232,false),(233,false),(236,false)],
  [(225,false),(228,false),(232,false),(233,false),(237,false)],
  [(225,false),(228,false),(232,false),(237,false),(240,false)],
  [(225,false),(228,false),(232,false),(237,false),(243,false)],
  [(225,false),(228,false),(233,false),(234,false),(237,false)],
  [(225,false),(228,false),(233,false),(236,false),(237,false)],
  [(225,false),(228,false),(233,false),(236,false),(240,false)],
  [(225,false),(228,false),(233,false),(236,false),(243,false)]
]
noncomputable def baseTableC13 : List Clause := [
  [(225,false),(228,false),(233,false),(237,false),(239,false)],
  [(225,false),(228,false),(233,false),(237,false),(240,false)],
  [(225,false),(228,false),(233,false),(237,false),(243,false)],
  [(225,false),(228,false),(237,false),(240,false),(243,false)],
  [(225,false),(232,false),(237,false),(242,false),(243,false)],
  [(226,false),(227,false),(228,false),(229,false),(232,false)],
  [(226,false),(227,false),(228,false),(229,false),(233,false)],
  [(226,false),(227,false),(228,false),(230,false),(231,false)],
  [(226,false),(227,false),(228,false),(230,false),(232,false)],
  [(226,false),(227,false),(228,false),(230,false),(233,false)],
  [(226,false),(227,false),(228,false),(230,false),(237,false)],
  [(226,false),(227,false),(228,false),(230,false),(242,false)],
  [(226,false),(227,false),(228,false),(231,false),(232,false)],
  [(226,false),(227,false),(228,false),(231,false),(233,false)],
  [(226,false),(227,false),(228,false),(231,false),(236,false)],
  [(226,false),(227,false),(228,false),(231,false),(237,false)],
  [(226,false),(227,false),(228,false),(231,false),(242,false)],
  [(226,false),(227,false),(228,false),(231,false),(243,false)],
  [(226,false),(227,false),(228,false),(232,false),(233,false)],
  [(226,false),(227,false),(228,false),(232,false),(235,false)]
]
noncomputable def baseTableC14 : List Clause := [
  [(226,false),(227,false),(228,false),(232,false),(236,false)],
  [(226,false),(227,false),(228,false),(232,false),(237,false)],
  [(226,false),(227,false),(228,false),(232,false),(240,false)],
  [(226,false),(227,false),(228,false),(232,false),(242,false)],
  [(226,false),(227,false),(228,false),(232,false),(243,false)],
  [(226,false),(227,false),(228,false),(233,false),(235,false)],
  [(226,false),(227,false),(228,false),(233,false),(236,false)],
  [(226,false),(227,false),(228,false),(233,false),(237,false)],
  [(226,false),(227,false),(228,false),(233,false),(240,false)],
  [(226,false),(227,false),(228,false),(233,false),(242,false)],
  [(226,false),(227,false),(228,false),(233,false),(243,false)],
  [(226,false),(227,false),(228,false),(234,false),(237,false)],
  [(226,false),(227,false),(228,false),(235,false),(236,false)],
  [(226,false),(227,false),(228,false),(235,false),(237,false)],
  [(226,false),(227,false),(228,false),(235,false),(242,false)],
  [(226,false),(227,false),(228,false),(236,false),(237,false)],
  [(226,false),(227,false),(228,false),(236,false),(242,false)],
  [(226,false),(227,false),(228,false),(236,false),(243,false)],
  [(226,false),(227,false),(228,false),(237,false),(242,false)],
  [(226,false),(227,false),(229,false),(231,false),(233,false)]
]
noncomputable def baseTableC15 : List Clause := [
  [(226,false),(227,false),(229,false),(232,false),(233,false)],
  [(226,false),(227,false),(229,false),(233,false),(235,false)],
  [(226,false),(227,false),(230,false),(231,false),(233,false)],
  [(226,false),(227,false),(230,false),(232,false),(233,false)],
  [(226,false),(227,false),(230,false),(233,false),(235,false)],
  [(226,false),(227,false),(230,false),(233,false),(236,false)],
  [(226,false),(227,false),(230,false),(233,false),(240,false)],
  [(226,false),(227,false),(230,false),(233,false),(242,false)],
  [(226,false),(227,false),(230,false),(233,false),(243,false)],
  [(226,false),(227,false),(231,false),(232,false),(233,false)],
  [(226,false),(227,false),(231,false),(232,false),(236,false)],
  [(226,false),(227,false),(231,false),(232,false),(240,false)],
  [(226,false),(227,false),(231,false),(232,false),(243,false)],
  [(226,false),(227,false),(231,false),(233,false),(235,false)],
  [(226,false),(227,false),(231,false),(233,false),(236,false)],
  [(226,false),(227,false),(231,false),(233,false),(240,false)],
  [(226,false),(227,false),(231,false),(233,false),(243,false)],
  [(226,false),(227,false),(231,false),(242,false),(243,false)],
  [(226,false),(227,false),(232,false),(233,false),(235,false)],
  [(226,false),(227,false),(232,false),(233,false),(236,false)]
]
noncomputable def baseTableC16 : List Clause := [
  [(226,false),(227,false),(232,false),(233,false),(240,false)],
  [(226,false),(227,false),(232,false),(233,false),(243,false)],
  [(226,false),(227,false),(232,false),(236,false),(240,false)],
  [(226,false),(227,false),(232,false),(236,false),(243,false)],
  [(226,false),(227,false),(232,false),(242,false),(243,false)],
  [(226,false),(227,false),(233,false),(235,false),(240,false)],
  [(226,false),(227,false),(233,false),(235,false),(242,false)],
  [(226,false),(227,false),(233,false),(235,false),(243,false)],
  [(226,false),(227,false),(233,false),(236,false),(242,false)],
  [(226,false),(227,false),(233,false),(236,false),(243,false)],
  [(226,false),(228,false),(229,false),(231,false),(237,false)],
  [(226,false),(228,false),(230,false),(232,false),(237,false)],
  [(226,false),(228,false),(230,false),(237,false),(243,false)],
  [(226,false),(228,false),(231,false),(232,false),(237,false)],
  [(226,false),(228,false),(231,false),(233,false),(236,false)],
  [(226,false),(228,false),(231,false),(233,false),(237,false)],
  [(226,false),(228,false),(231,false),(235,false),(237,false)],
  [(226,false),(228,false),(231,false),(237,false),(243,false)],
  [(226,false),(228,false),(232,false),(233,false),(236,false)],
  [(226,false),(228,false),(232,false),(233,false),(237,false)]
]
noncomputable def baseTableC17 : List Clause := [
  [(226,false),(228,false),(232,false),(235,false),(237,false)],
  [(226,false),(228,false),(233,false),(236,false),(242,false)],
  [(226,false),(228,false),(233,false),(237,false),(239,false)],
  [(226,false),(232,false),(237,false),(242,false),(243,false)],
  [(227,false),(228,false),(229,false),(232,false),(237,false)],
  [(227,false),(228,false),(230,false),(232,false),(237,false)],
  [(227,false),(228,false),(230,false),(233,false),(237,false)],
  [(227,false),(228,false),(230,false),(236,false),(237,false)],
  [(227,false),(228,false),(231,false),(232,false),(236,false)],
  [(227,false),(228,false),(231,false),(232,false),(237,false)],
  [(227,false),(228,false),(231,false),(233,false),(237,false)],
  [(227,false),(228,false),(231,false),(236,false),(237,false)],
  [(227,false),(228,false),(231,false),(237,false),(243,false)],
  [(227,false),(228,false),(232,false),(233,false),(236,false)],
  [(227,false),(228,false),(232,false),(233,false),(237,false)],
  [(227,false),(228,false),(232,false),(236,false),(237,false)],
  [(227,false),(228,false),(232,false),(236,false),(240,false)],
  [(227,false),(228,false),(232,false),(236,false),(243,false)],
  [(227,false),(228,false),(232,false),(237,false),(243,false)],
  [(227,false),(228,false),(233,false),(236,false),(237,false)]
]
noncomputable def baseTableC18 : List Clause := [
  [(227,false),(228,false),(233,false),(236,false),(240,false)],
  [(227,false),(228,false),(233,false),(236,false),(242,false)],
  [(227,false),(228,false),(233,false),(237,false),(239,false)],
  [(227,false),(228,false),(233,false),(237,false),(242,false)],
  [(227,false),(228,false),(233,false),(237,false),(243,false)],
  [(227,false),(228,false),(233,false),(240,false),(243,false)],
  [(227,false),(228,false),(236,false),(237,false),(242,false)],
  [(227,false),(229,false),(231,false),(233,false),(243,false)],
  [(227,false),(229,false),(232,false),(233,false),(236,false)],
  [(227,false),(230,false),(232,false),(233,false),(236,false)],
  [(227,false),(231,false),(233,false),(236,false),(243,false)],
  [(227,false),(232,false),(233,false),(236,false),(240,false)],
  [(227,false),(232,false),(236,false),(239,false),(240,false)],
  [(227,false),(232,false),(236,false),(239,false),(243,false)],
  [(227,false),(232,false),(236,false),(242,false),(243,false)],
  [(227,false),(232,false),(237,false),(242,false),(243,false)],
  [(228,false),(230,false),(232,false),(233,false),(236,false)],
  [(228,false),(230,false),(232,false),(233,false),(237,false)],
  [(228,false),(230,false),(232,false),(237,false),(242,false)],
  [(228,false),(231,false),(232,false),(233,false),(236,false)]
]
noncomputable def baseTableC19 : List Clause := [
  [(228,false),(231,false),(232,false),(233,false),(237,false)],
  [(228,false),(231,false),(233,false),(237,false),(243,false)],
  [(228,false),(232,false),(233,false),(237,false),(239,false)],
  [(228,false),(232,false),(233,false),(237,false),(243,false)],
  [(228,false),(233,false),(237,false),(239,false),(242,false)],
  [(228,false),(233,false),(237,false),(242,false),(243,false)],
  [(1,true)],
  [(7,false)],
  [(12,false)],
  [(19,false)],
  [(141,true)]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12,baseTableC13,baseTableC14,baseTableC15,baseTableC16,baseTableC17,baseTableC18,baseTableC19].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  ([(49,true),(46,true)], ⟨0, 0, [(46,1),(49,1)]⟩),
  ([(2,true),(1,true)], ⟨0, 0, [(1,1),(2,-1)]⟩),
  ([(3,true),(1,true)], ⟨0, 0, [(1,1),(3,-1)]⟩),
  ([(21,true),(11,true)], ⟨0, 0, [(11,-1),(21,1)]⟩),
  ([(21,true),(15,true)], ⟨0, 0, [(15,-1),(21,1)]⟩),
  ([(21,true),(18,true)], ⟨0, 0, [(18,-1),(21,1)]⟩),
  ([(21,true),(20,true)], ⟨0, 0, [(20,-1),(21,1)]⟩),
  ([(16,true),(13,true)], ⟨0, 0, [(13,-1),(16,1)]⟩),
  ([(40,true),(16,true)], ⟨0, 0, [(16,-1),(40,1)]⟩),
  ([(59,false),(1,true),(33,true)], ⟨59, 1, [(1,1),(33,-1)]⟩),
  ([(33,true),(30,true)], ⟨0, 0, [(30,1),(33,1)]⟩),
  ([(33,true),(24,true)], ⟨0, 0, [(24,-1),(33,1)]⟩),
  ([(60,false),(1,true),(34,true)], ⟨60, 1, [(1,1),(34,-1)]⟩),
  ([(55,false),(1,true),(34,true),(21,true)], ⟨55, 1, [(1,-1),(21,1),(34,1)]⟩),
  ([(59,false),(1,true),(37,true),(16,true)], ⟨59, 1, [(1,1),(16,-1),(37,1)]⟩),
  ([(37,true),(29,true)], ⟨0, 0, [(29,1),(37,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  ([(37,true),(24,true),(16,true)], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩),
  ([(75,false),(47,true),(1,true)], ⟨75, 1, [(1,1),(47,-1)]⟩),
  ([(128,true),(120,true),(1,true),(32,true),(21,true)], ⟨0, 0, [(21,-1),(32,1),(120,-1)]⟩),
  ([(58,false),(1,true),(32,true)], ⟨58, 1, [(1,1),(32,-1)]⟩),
  ([(71,false),(1,true),(16,true)], ⟨71, 1, [(1,1),(16,-1)]⟩),
  ([(44,false),(128,true),(1,true),(16,true)], ⟨44, 1, [(1,-1),(16,-1),(128,1)]⟩),
  ([(12,false),(128,true),(1,true),(37,true)], ⟨12, 1, [(1,-1),(37,-1),(128,1)]⟩),
  ([(47,true),(43,true)], ⟨0, 0, [(43,1),(47,1)]⟩),
  ([(13,true),(9,true)], ⟨0, 0, [(9,-1),(13,1)]⟩),
  ([(127,true),(44,true),(13,true)], ⟨0, 0, [(13,-1),(44,-1),(127,1)]⟩),
  ([(23,true),(8,true)], ⟨0, 0, [(8,-1),(23,1)]⟩),
  ([(33,true),(13,true)], ⟨0, 0, [(13,-1),(33,1)]⟩),
  ([(22,true),(8,true)], ⟨0, 0, [(8,-1),(22,1)]⟩),
  ([(36,true),(27,true)], ⟨0, 0, [(27,1),(36,-1)]⟩),
  ([(35,true),(27,true)], ⟨0, 0, [(27,1),(35,1)]⟩),
  ([(39,true),(25,true),(8,true)], ⟨0, 0, [(8,-1),(25,1),(39,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  ([(35,true),(25,true),(21,true),(8,true)], ⟨0, 0, [(8,-1),(21,1),(25,1),(35,-1)]⟩),
  ([(34,true),(25,true)], ⟨0, 0, [(25,-1),(34,1)]⟩),
  ([(36,true),(26,true),(8,true)], ⟨0, 0, [(8,-1),(26,1),(36,1)]⟩),
  ([(39,true),(26,true),(21,true)], ⟨0, 0, [(21,1),(26,-1),(39,-1)]⟩),
  ([(35,true),(26,true)], ⟨0, 0, [(26,-1),(35,1)]⟩),
  ([(38,true),(30,true)], ⟨0, 0, [(30,1),(38,-1)]⟩),
  ([(39,true),(31,true)], ⟨0, 0, [(31,1),(39,-1)]⟩),
  ([(35,true),(31,true),(21,true)], ⟨0, 0, [(21,-1),(31,1),(35,1)]⟩),
  ([(34,true),(31,true)], ⟨0, 0, [(31,1),(34,1)]⟩),
  ([(32,true),(29,true)], ⟨0, 0, [(29,1),(32,1)]⟩),
  ([(38,true),(24,true),(8,true)], ⟨0, 0, [(8,-1),(24,1),(38,1)]⟩),
  ([(16,true),(9,true)], ⟨0, 0, [(9,-1),(16,1)]⟩),
  ([(40,true),(13,true)], ⟨0, 0, [(13,-1),(40,1)]⟩),
  ([(16,true),(14,true)], ⟨0, 0, [(14,-1),(16,1)]⟩),
  ([(75,true),(47,false),(1,true)], ⟨47, 1, [(1,1),(75,-1)]⟩),
  ([(77,false),(46,true),(1,true)], ⟨77, 1, [(1,1),(46,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  ([(78,false),(47,true),(44,true),(1,true),(21,true),(16,true)], ⟨78, 1, [(1,1),(16,-1),(21,1),(44,-1),(47,-1)]⟩),
  ([(70,false),(47,true),(1,true),(21,true),(16,true)], ⟨70, 1, [(1,1),(16,-1),(21,1),(47,-1)]⟩),
  ([(41,true),(17,true)], ⟨0, 0, [(17,-1),(41,1)]⟩),
  ([(40,true),(17,true)], ⟨0, 0, [(17,-1),(40,1)]⟩),
  ([(17,true),(14,true)], ⟨0, 0, [(14,-1),(17,1)]⟩),
  ([(17,true),(10,true)], ⟨0, 0, [(10,-1),(17,1)]⟩),
  ([(47,true),(25,true),(21,true),(13,true)], ⟨0, 0, [(13,1),(21,-1),(25,-1),(47,1)]⟩),
  ([(50,true),(21,true)], ⟨0, 0, [(21,-1),(50,1)]⟩),
  ([(51,true),(44,true),(21,true),(17,true)], ⟨0, 0, [(17,-1),(21,1),(44,-1),(51,1)]⟩),
  ([(17,true),(15,true)], ⟨0, 0, [(15,-1),(17,1)]⟩),
  ([(51,true),(127,true),(20,true)], ⟨0, 0, [(20,-1),(51,-1),(127,1)]⟩),
  ([(50,true),(20,true)], ⟨0, 0, [(20,-1),(50,1)]⟩),
  ([(20,true),(11,true)], ⟨0, 0, [(11,-1),(20,1)]⟩),
  ([(39,true),(24,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(8,-1),(24,1),(39,1)]⟩),
  ([(49,true),(25,true),(13,true)], ⟨0, 0, [(13,1),(25,-1),(49,-1)]⟩),
  ([(46,true),(25,true),(8,true)], ⟨0, 0, [(25,-1),(46,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  ([(35,true),(30,true),(20,true)], ⟨0, 0, [(20,-1),(30,1),(35,1)]⟩),
  ([(49,true),(29,true),(17,true),(13,true)], ⟨0, 0, [(13,1),(17,-1),(29,1),(49,-1)]⟩),
  ([(46,true),(17,true)], ⟨0, 0, [(17,-1),(46,1)]⟩),
  ([(81,true),(1,true),(18,true)], ⟨0, 0, [(1,1),(18,-1),(81,-1)]⟩),
  ([(51,true),(42,true),(16,true)], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  ([(51,true),(48,true)], ⟨0, 0, [(48,1),(51,-1)]⟩),
  ([(50,true),(47,true)], ⟨0, 0, [(47,-1),(50,1)]⟩),
  ([(50,true),(48,true)], ⟨0, 0, [(48,1),(50,1)]⟩),
  ([(70,false),(41,true),(1,true)], ⟨70, 1, [(1,1),(41,-1)]⟩),
  ([(66,false),(47,true),(1,true),(16,true)], ⟨66, 1, [(1,-1),(16,1),(47,1)]⟩),
  ([(79,true),(47,true)], ⟨0, 0, [(47,-1),(79,1)]⟩),
  ([(48,true),(16,true),(42,false)], ⟨42, 1, [(16,1),(48,-1)]⟩),
  ([(21,true),(16,true),(126,false)], ⟨126, 1, [(16,1),(21,-1)]⟩),
  ([(79,true),(51,true)], ⟨0, 0, [(51,1),(79,1)]⟩),
  ([(80,true),(51,true)], ⟨0, 0, [(51,1),(80,-1)]⟩),
  ([(75,true),(67,true)], ⟨0, 0, [(67,1),(75,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  ([(74,true),(51,true),(17,true)], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  ([(74,true),(18,true)], ⟨0, 0, [(18,-1),(74,1)]⟩),
  ([(50,true),(18,true)], ⟨0, 0, [(18,-1),(50,1)]⟩),
  ([(80,true),(66,true),(16,true)], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  ([(79,true),(50,true)], ⟨0, 0, [(50,-1),(79,1)]⟩),
  ([(76,true),(81,true)], ⟨0, 0, [(76,1),(81,-1)]⟩),
  ([(71,true),(63,true)], ⟨0, 0, [(63,1),(71,-1)]⟩),
  ([(72,true),(63,true)], ⟨0, 0, [(63,1),(72,-1)]⟩),
  ([(57,true),(68,true)], ⟨0, 0, [(57,1),(68,-1)]⟩),
  ([(56,true),(67,true)], ⟨0, 0, [(56,1),(67,-1)]⟩),
  ([(71,true),(62,true)], ⟨0, 0, [(62,1),(71,-1)]⟩),
  ([(74,true),(62,true),(50,true),(17,true),(13,true)], ⟨0, 0, [(13,1),(17,-1),(50,-1),(62,1),(74,1)]⟩),
  ([(39,true),(27,true)], ⟨0, 0, [(27,1),(39,-1)]⟩),
  ([(34,true),(27,true)], ⟨0, 0, [(27,1),(34,1)]⟩),
  ([(45,true),(39,true)], ⟨0, 0, [(39,1),(45,-1)]⟩),
  ([(34,true),(26,true)], ⟨0, 0, [(26,-1),(34,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  ([(64,true),(44,true)], ⟨0, 0, [(44,1),(64,1)]⟩),
  ([(34,true),(29,true),(17,true)], ⟨0, 0, [(17,-1),(29,1),(34,1)]⟩),
  ([(52,true),(29,true)], ⟨0, 0, [(29,1),(52,1)]⟩),
  ([(58,true),(29,true)], ⟨0, 0, [(29,1),(58,-1)]⟩),
  ([(54,true),(29,true),(17,true)], ⟨0, 0, [(17,-1),(29,1),(54,1)]⟩),
  ([(60,true),(51,true),(67,true),(29,true)], ⟨0, 0, [(29,1),(51,-1),(60,-1),(67,1)]⟩),
  ([(63,true),(51,true),(67,true)], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩),
  ([(51,true),(35,true),(13,true)], ⟨0, 0, [(13,1),(35,-1),(51,-1)]⟩),
  ([(44,true),(13,true),(8,true),(28,false)], ⟨28, 1, [(8,-1),(13,1),(44,1)]⟩),
  ([(85,false),(55,true),(8,true)], ⟨85, 1, [(8,1),(55,-1)]⟩),
  ([(141,true),(34,true),(17,true),(8,true),(28,false)], ⟨28, 1, [(8,-1),(17,-1),(34,1),(141,1)]⟩),
  ([(55,true),(75,false),(13,true)], ⟨75, 1, [(13,1),(55,-1)]⟩),
  ([(44,false),(141,true),(34,true),(17,true),(13,true)], ⟨44, 1, [(13,-1),(17,-1),(34,1),(141,1)]⟩),
  ([(49,false),(34,true),(13,true)], ⟨49, 1, [(13,1),(34,-1)]⟩),
  ([(51,true),(141,true),(34,true),(13,true),(20,false)], ⟨20, 1, [(13,-1),(34,1),(51,-1),(141,1)]⟩),
  ([(51,true),(55,true),(61,false),(17,true)], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  ([(52,true),(37,true)], ⟨0, 0, [(37,1),(52,1)]⟩),
  ([(54,true),(25,true)], ⟨0, 0, [(25,-1),(54,1)]⟩),
  ([(52,true),(25,true),(17,true)], ⟨0, 0, [(25,-1),(52,1)]⟩),
  ([(57,true),(81,true),(17,true)], ⟨0, 0, [(57,1),(81,-1)]⟩),
  ([(13,true),(10,true)], ⟨0, 0, [(10,-1),(13,1)]⟩),
  ([(32,true),(8,true)], ⟨0, 0, [(8,-1),(32,1)]⟩),
  ([(38,true),(31,true)], ⟨0, 0, [(31,1),(38,-1)]⟩),
  ([(43,true),(36,true)], ⟨0, 0, [(36,1),(43,-1)]⟩),
  ([(41,true),(39,true)], ⟨0, 0, [(39,1),(41,1)]⟩),
  ([(38,true),(27,true)], ⟨0, 0, [(27,1),(38,-1)]⟩),
  ([(63,true),(1,true),(17,true)], ⟨0, 0, [(1,-1),(17,1),(63,1)]⟩),
  ([(51,true),(26,true),(13,true)], ⟨0, 0, [(13,1),(26,-1),(51,-1)]⟩),
  ([(60,true),(75,true),(141,true),(50,true),(13,true)], ⟨0, 0, [(13,-3),(50,2),(60,-2),(75,2),(141,1)]⟩),
  ([(60,true),(1,true),(25,true)], ⟨0, 0, [(1,1),(25,-1),(60,-1)]⟩),
  ([(76,true),(50,true),(44,true),(1,true),(17,true)], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩),
  ([(14,true),(10,true)], ⟨0, 0, [(10,-1),(14,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  ([(18,true),(15,true)], ⟨0, 0, [(15,-1),(18,1)]⟩),
  ([(16,true),(10,true)], ⟨0, 0, [(10,-1),(16,1)]⟩),
  ([(22,true),(9,true)], ⟨0, 0, [(9,-1),(22,1)]⟩),
  ([(40,true),(30,true)], ⟨0, 0, [(30,1),(40,1)]⟩),
  ([(23,true),(9,true)], ⟨0, 0, [(9,-1),(23,1)]⟩),
  ([(32,true),(9,true)], ⟨0, 0, [(9,-1),(32,1)]⟩),
  ([(45,true),(25,true),(9,true)], ⟨0, 0, [(9,-1),(25,1),(45,1)]⟩),
  ([(69,true),(44,true)], ⟨0, 0, [(44,1),(69,-1)]⟩),
  ([(49,false),(25,true),(9,true)], ⟨49, 1, [(9,1),(25,-1)]⟩),
  ([(59,true),(9,true),(163,false)], ⟨163, 1, [(9,1),(59,1)]⟩),
  ([(24,true),(9,true)], ⟨0, 0, [(9,-1),(24,1)]⟩),
  ([(34,true),(14,true)], ⟨0, 0, [(14,-1),(34,1)]⟩),
  ([(44,true),(38,true)], ⟨0, 0, [(38,1),(44,-1)]⟩),
  ([(77,true),(63,true),(28,true),(9,true)], ⟨0, 0, [(63,1),(77,-1)]⟩),
  ([(60,true),(77,true),(44,true),(37,true),(28,true),(9,true)], ⟨0, 0, [(60,1),(77,-1)]⟩),
  ([(14,true),(11,true)], ⟨0, 0, [(11,-1),(14,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  ([(49,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(49,-1)]⟩),
  ([(44,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(44,-1)]⟩),
  ([(33,true),(14,true)], ⟨0, 0, [(14,-1),(33,1)]⟩),
  ([(75,true),(81,true),(25,true),(8,true)], ⟨0, 0, [(8,1),(25,-1),(75,-1),(81,1)]⟩),
  ([(67,true),(81,true),(44,true)], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  ([(44,true),(28,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(28,1),(44,-1)]⟩),
  ([(81,true),(102,true),(37,true),(8,true)], ⟨0, 0, [(8,-1),(81,1),(102,1)]⟩),
  ([(64,true),(45,true)], ⟨0, 0, [(45,1),(64,1)]⟩),
  ([(75,true),(56,true)], ⟨0, 0, [(56,1),(75,-1)]⟩),
  ([(75,true),(43,true)], ⟨0, 0, [(43,1),(75,-1)]⟩),
  ([(75,true),(81,true),(45,true)], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  ([(16,true),(15,true)], ⟨0, 0, [(15,-1),(16,1)]⟩),
  ([(40,true),(38,true)], ⟨0, 0, [(38,1),(40,1)]⟩),
  ([(44,true),(37,true),(28,true),(9,true),(161,false)], ⟨161, 1, [(9,1),(28,1),(37,1),(44,1)]⟩),
  ([(51,true),(18,true),(14,true),(37,false)], ⟨37, 1, [(14,-1),(18,1),(51,1)]⟩),
  ([(76,true),(1,true),(18,true)], ⟨0, 0, [(1,1),(18,-1),(76,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  ([(127,true),(44,true),(14,true)], ⟨0, 0, [(14,-1),(44,-1),(127,1)]⟩),
  ([(73,true),(128,true),(14,true)], ⟨0, 0, [(14,-3),(73,1),(128,1)]⟩),
  ([(40,true),(14,true)], ⟨0, 0, [(14,-1),(40,1)]⟩),
  ([(44,true),(39,true)], ⟨0, 0, [(39,1),(44,-1)]⟩),
  ([(39,true),(24,true),(8,true)], ⟨0, 0, [(8,-1),(24,1),(39,1)]⟩),
  ([(37,true),(30,true)], ⟨0, 0, [(30,1),(37,-1)]⟩),
  ([(33,true),(31,true)], ⟨0, 0, [(31,1),(33,1)]⟩),
  ([(33,true),(27,true)], ⟨0, 0, [(27,1),(33,1)]⟩),
  ([(51,true),(26,true),(8,true)], ⟨0, 0, [(8,1),(26,-1),(51,-1)]⟩),
  ([(33,true),(25,true)], ⟨0, 0, [(25,-1),(33,1)]⟩),
  ([(77,true),(31,true),(8,true)], ⟨0, 0, [(31,1),(77,-1)]⟩),
  ([(25,true),(10,true)], ⟨0, 0, [(10,-1),(25,1)]⟩),
  ([(44,true),(30,true)], ⟨0, 0, [(30,1),(44,-1)]⟩),
  ([(44,true),(23,true),(10,true)], ⟨0, 0, [(10,-1),(23,1)]⟩),
  ([(44,true),(22,true),(10,true)], ⟨0, 0, [(10,-1),(22,1)]⟩),
  ([(51,true),(35,true),(10,true)], ⟨0, 0, [(10,-1),(35,1),(51,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  ([(37,true),(31,true)], ⟨0, 0, [(31,1),(37,-1)]⟩),
  ([(47,true),(18,true)], ⟨0, 0, [(18,-1),(47,1)]⟩),
  ([(49,true),(45,true)], ⟨0, 0, [(45,1),(49,-1)]⟩),
  ([(80,true),(1,true),(18,true)], ⟨0, 0, [(1,1),(18,-1),(80,-1)]⟩),
  ([(63,false),(1,true),(14,true)], ⟨63, 1, [(1,1),(14,-1)]⟩),
  ([(49,true),(44,true),(1,true),(37,true),(14,true),(9,true),(208,false)], ⟨208, 1, [(1,3),(9,3),(14,1),(37,1),(44,1),(49,1)]⟩),
  ([(44,true),(1,true),(9,true),(144,false)], ⟨144, 1, [(1,1),(9,1),(44,1)]⟩),
  ([(49,true),(44,true),(1,true),(37,true),(14,true),(9,true),(207,false)], ⟨207, 1, [(1,3),(9,3),(14,2),(37,2),(44,2),(49,-1)]⟩),
  ([(49,true),(44,true),(1,true),(37,true),(14,true),(9,true),(210,false)], ⟨210, 1, [(1,3),(9,3),(14,-1),(37,2),(44,2),(49,-1)]⟩),
  ([(49,true),(44,true),(1,true),(37,true),(14,true),(209,false)], ⟨209, 1, [(1,3),(14,1),(37,1),(44,1),(49,1)]⟩),
  ([(44,true),(1,true),(18,true),(9,true),(206,false)], ⟨206, 1, [(1,1),(9,1),(18,1),(44,1)]⟩),
  ([(40,true),(18,true)], ⟨0, 0, [(18,-1),(40,1)]⟩),
  ([(26,true),(24,true)], ⟨0, 0, [(24,1),(26,-1)]⟩),
  ([(48,true),(43,true)], ⟨0, 0, [(43,1),(48,-1)]⟩),
  ([(49,true),(43,true)], ⟨0, 0, [(43,1),(49,-1)]⟩),
  ([(79,true),(1,true),(18,true)], ⟨0, 0, [(1,1),(18,-2),(79,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  ([(20,true),(18,true)], ⟨0, 0, [(18,-1),(20,1)]⟩),
  ([(70,true),(1,true),(14,true)], ⟨0, 0, [(1,1),(14,-1),(70,-1)]⟩),
  ([(68,true),(1,true),(20,true)], ⟨0, 0, [(1,-1),(20,1),(68,1)]⟩),
  ([(20,true),(15,true)], ⟨0, 0, [(15,-1),(20,1)]⟩),
  ([(62,true),(1,true),(9,true)], ⟨0, 0, [(1,1),(9,-1),(62,-1)]⟩),
  ([(163,true),(1,true)], ⟨0, 0, [(1,1),(163,-1)]⟩),
  ([(42,true),(39,true),(21,true)], ⟨0, 0, [(21,-1),(39,1),(42,1)]⟩),
  ([(41,true),(31,true)], ⟨0, 0, [(31,1),(41,1)]⟩),
  ([(42,true),(36,true)], ⟨0, 0, [(36,1),(42,1)]⟩),
  ([(42,true),(35,true)], ⟨0, 0, [(35,-1),(42,1)]⟩),
  ([(32,true),(30,true)], ⟨0, 0, [(30,1),(32,1)]⟩),
  ([(45,true),(35,true),(21,true)], ⟨0, 0, [(21,1),(35,-1),(45,-1)]⟩),
  ([(47,true),(42,true)], ⟨0, 0, [(42,-1),(47,1)]⟩),
  ([(47,true),(39,true),(21,true)], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  ([(47,true),(35,true)], ⟨0, 0, [(35,-1),(47,1)]⟩),
  ([(40,true),(33,true)], ⟨0, 0, [(33,-1),(40,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  ([(41,true),(36,true),(21,true)], ⟨0, 0, [(36,1),(41,1)]⟩),
  ([(41,true),(34,true)], ⟨0, 0, [(34,-1),(41,1)]⟩),
  ([(49,true),(42,true),(21,true)], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  ([(49,true),(35,true),(21,true)], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  ([(115,true),(49,true),(32,true)], ⟨0, 0, [(32,1),(49,1),(115,-1)]⟩),
  ([(73,true),(49,true)], ⟨0, 0, [(49,1),(73,1)]⟩),
  ([(40,true),(24,true)], ⟨0, 0, [(24,-1),(40,1)]⟩),
  ([(44,true),(32,true),(24,true)], ⟨0, 0, [(24,-1),(32,1)]⟩),
  ([(32,true),(23,true)], ⟨0, 0, [(23,-1),(32,1)]⟩),
  ([(72,true),(54,true),(37,true)], ⟨0, 0, [(37,1),(54,1),(72,1)]⟩),
  ([(77,true),(49,true)], ⟨0, 0, [(49,1),(77,-1)]⟩),
  ([(101,true),(49,true),(22,true)], ⟨0, 0, [(22,1),(49,1),(101,-1)]⟩),
  ([(127,true),(105,true),(22,true),(21,true)], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  ([(105,true),(49,true),(42,true),(34,true),(23,true),(20,true),(17,true)], ⟨0, 0, [(17,1),(20,-1),(23,1),(34,-1),(105,-1)]⟩),
  ([(34,true),(17,true),(37,false)], ⟨37, 1, [(17,1),(34,-1)]⟩),
  ([(59,true),(61,false),(42,true),(20,true)], ⟨61, 1, [(20,-1),(42,1),(59,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  ([(42,true),(38,true),(20,true)], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  ([(111,true),(49,true),(42,true),(32,true),(20,true),(17,true)], ⟨0, 0, [(32,1),(42,-1),(111,-1)]⟩),
  ([(37,true),(17,true),(34,false)], ⟨34, 1, [(17,1),(37,-1)]⟩),
  ([(8,false),(49,true),(42,true),(37,true),(28,true),(20,true),(17,true)], ⟨8, 1, [(17,1),(20,1),(28,-1),(37,-1),(42,-1),(49,1)]⟩),
  ([(49,true),(37,true),(17,true),(13,false)], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  ([(47,true),(20,true)], ⟨0, 0, [(20,-1),(47,1)]⟩),
  ([(114,true),(49,true),(44,true),(32,true),(28,true),(17,true)], ⟨0, 0, [(28,-1),(49,1),(114,-1)]⟩),
  ([(110,true),(49,true),(44,true),(32,true),(28,true),(20,true),(17,true)], ⟨0, 0, [(20,-1),(32,1),(110,-1)]⟩),
  ([(98,true),(49,true),(44,true),(22,true),(20,true),(17,true)], ⟨0, 0, [(20,-1),(22,1),(98,-1)]⟩),
  ([(44,true),(35,true),(20,true)], ⟨0, 0, [(20,1),(35,-1),(44,-1)]⟩),
  ([(49,true),(44,true),(33,true),(29,true),(17,true)], ⟨0, 0, [(17,-1),(29,2),(33,1),(49,-1)]⟩),
  ([(49,true),(44,true),(20,true),(16,true)], ⟨0, 0, [(16,1),(20,-1),(44,1),(49,-1)]⟩),
  ([(51,true),(49,true),(38,true),(20,true),(16,true)], ⟨0, 0, [(16,1),(20,-1),(38,2),(49,-1),(51,-1)]⟩),
  ([(51,true),(105,true),(49,true),(33,true),(23,true),(20,true),(16,true)], ⟨0, 0, [(16,1),(20,-1),(23,1),(33,-1),(105,-1)]⟩),
  ([(51,true),(124,true),(49,true),(37,true),(28,true),(20,true),(16,true)], ⟨0, 0, [(16,1),(20,-1),(124,-1)]⟩),
  ([(51,true),(125,true),(37,true),(16,true)], ⟨0, 0, [(37,-1),(51,1),(125,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  ([(51,true),(105,true),(22,true)], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩),
  ([(47,true),(34,true),(21,true),(16,true)], ⟨0, 0, [(16,1),(21,-1),(34,-1),(47,1)]⟩),
  ([(37,true),(16,true),(33,false)], ⟨33, 1, [(16,1),(37,-1)]⟩),
  ([(75,true),(81,true),(46,true)], ⟨0, 0, [(46,1),(75,1),(81,-1)]⟩),
  ([(46,true),(36,true),(21,true),(16,true)], ⟨0, 0, [(36,1),(46,1)]⟩),
  ([(49,true),(34,true),(16,true)], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  ([(51,true),(49,true),(35,true),(16,true)], ⟨0, 0, [(16,1),(35,-1),(49,-1)]⟩),
  ([(33,true),(16,true),(37,false)], ⟨37, 1, [(16,1),(33,-1)]⟩),
  ([(81,true),(55,true),(41,true)], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  ([(59,true),(81,true),(24,true),(21,true)], ⟨0, 0, [(21,1),(24,-1),(59,-1),(81,1)]⟩),
  ([(81,true),(75,false),(41,true),(16,true)], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  ([(24,true),(16,true),(29,false)], ⟨29, 1, [(16,1),(24,-1)]⟩),
  ([(49,true),(44,true),(37,true),(14,true),(161,false)], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  ([(32,true),(14,true)], ⟨0, 0, [(14,-1),(32,1)]⟩),
  ([(41,true),(14,true)], ⟨0, 0, [(14,-1),(41,1)]⟩),
  ([(46,true),(14,true)], ⟨0, 0, [(14,-1),(46,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  ([(51,true),(44,true),(21,true),(13,true)], ⟨0, 0, [(13,-1),(21,1),(44,-1),(51,1)]⟩),
  ([(37,true),(28,true),(17,true),(13,true),(101,false)], ⟨101, 1, [(13,1),(17,-1),(28,-1),(37,1)]⟩),
  ([(28,true),(13,true),(24,false)], ⟨24, 1, [(13,1),(28,-1)]⟩),
  ([(8,false),(44,true),(28,true),(13,true)], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩),
  ([(24,true),(13,true),(28,false)], ⟨28, 1, [(13,1),(24,-1)]⟩),
  ([(51,true),(105,true),(93,true),(44,true),(37,true),(17,true),(13,true)], ⟨0, 0, [(44,-1),(51,1),(93,1),(105,-1)]⟩),
  ([(105,true),(87,true),(17,true)], ⟨0, 0, [(87,1),(105,-1)]⟩),
  ([(105,true),(98,true),(44,true),(37,true),(17,true),(13,true)], ⟨0, 0, [(98,1),(105,-1)]⟩),
  ([(51,true),(91,false),(85,true)], ⟨91, 1, [(51,-1),(85,1)]⟩),
  ([(51,true),(86,true),(44,true),(37,true),(17,true),(13,true),(156,false)], ⟨156, 1, [(13,3),(17,4),(37,1),(44,3),(51,-2),(86,2)]⟩),
  ([(49,true),(31,true),(13,true)], ⟨0, 0, [(31,1),(49,-1)]⟩),
  ([(49,true),(1,true),(20,true),(17,true),(8,true),(155,false)], ⟨155, 1, [(1,1),(8,1),(17,1),(20,1),(49,1)]⟩),
  ([(49,true),(1,true),(17,true),(8,true),(157,false)], ⟨157, 1, [(1,1),(8,1),(17,1),(49,1)]⟩),
  ([(51,true),(67,false),(1,true),(17,true)], ⟨67, 1, [(1,1),(17,-1),(51,1)]⟩),
  ([(49,true),(1,true),(17,true),(13,true),(8,true),(159,false)], ⟨159, 1, [(1,1),(8,1),(13,-1),(17,1),(49,1)]⟩),
  ([(51,true),(49,true),(1,true),(20,true),(8,true),(158,false)], ⟨158, 1, [(1,2),(8,2),(20,1),(49,1),(51,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  ([(51,true),(49,true),(1,true),(20,true),(17,true),(8,true),(156,false)], ⟨156, 1, [(1,2),(8,2),(17,2),(20,1),(49,1),(51,1)]⟩),
  ([(62,false),(1,true),(13,true)], ⟨62, 1, [(1,1),(13,-1)]⟩),
  ([(49,true),(13,true),(34,false)], ⟨34, 1, [(13,1),(49,-1)]⟩),
  ([(94,true),(49,true),(1,true)], ⟨0, 0, [(49,1),(94,1)]⟩),
  ([(51,true),(47,true),(17,true)], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  ([(64,true),(13,true)], ⟨0, 0, [(13,-1),(64,1)]⟩),
  ([(51,true),(39,true),(21,true),(17,true)], ⟨0, 0, [(17,1),(21,-1),(39,1),(51,-1)]⟩),
  ([(38,true),(17,true),(13,true),(8,true),(25,false)], ⟨25, 1, [(8,1),(13,-1),(17,1),(38,-1)]⟩),
  ([(38,true),(17,true),(13,true),(45,false)], ⟨45, 1, [(13,1),(17,-1),(38,1)]⟩),
  ([(38,true),(13,true),(127,false)], ⟨127, 1, [(13,1),(38,1)]⟩),
  ([(91,true),(1,true),(17,true)], ⟨0, 0, [(1,1),(17,-1),(91,-1)]⟩),
  ([(94,true),(1,true),(38,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(1,1),(13,-1),(17,-1),(38,1),(94,1)]⟩),
  ([(127,true),(99,true),(1,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(1,1),(17,-2),(99,-1),(127,1)]⟩),
  ([(100,true),(1,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(1,1),(17,-1),(100,-1)]⟩),
  ([(98,true),(21,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(8,-1),(21,1),(98,1)]⟩),
  ([(127,true),(102,true),(1,true),(21,true)], ⟨0, 0, [(21,-1),(102,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  ([(105,true),(21,true),(8,true)], ⟨0, 0, [(8,-1),(21,1),(105,1)]⟩),
  ([(105,true),(97,true),(1,true),(17,true)], ⟨0, 0, [(1,1),(17,-1),(97,-1),(105,1)]⟩),
  ([(51,true),(39,true),(20,true),(13,true)], ⟨0, 0, [(13,1),(20,-1),(39,1),(51,-1)]⟩),
  ([(32,true),(13,true)], ⟨0, 0, [(13,-1),(32,1)]⟩),
  ([(42,true),(27,true)], ⟨0, 0, [(27,1),(42,1)]⟩),
  ([(127,true),(8,false),(29,true)], ⟨8, 1, [(29,-1),(127,1)]⟩),
  ([(25,true),(17,true),(29,false)], ⟨29, 1, [(17,1),(25,-1)]⟩),
  ([(93,true),(17,true),(8,true)], ⟨0, 0, [(8,-1),(17,1),(93,1)]⟩),
  ([(51,true),(103,true),(1,true)], ⟨0, 0, [(51,1),(103,-1)]⟩),
  ([(127,true),(1,true),(128,false)], ⟨128, 1, [(1,1),(127,1)]⟩),
  ([(127,true),(101,true),(1,true),(17,true),(13,true),(8,true),(179,false)], ⟨179, 1, [(1,2),(8,1),(13,-1),(17,1),(101,1),(127,2)]⟩),
  ([(127,true),(1,true),(17,true),(8,true),(176,false)], ⟨176, 1, [(1,1),(8,1),(17,1),(127,1)]⟩),
  ([(127,true),(1,true),(8,true),(178,false)], ⟨178, 1, [(1,1),(8,1),(127,1)]⟩),
  ([(127,true),(101,true),(1,true),(17,true),(13,true),(8,true),(177,false)], ⟨177, 1, [(1,2),(8,1),(13,1),(17,1),(101,1),(127,2)]⟩),
  ([(51,true),(127,true),(119,true),(129,true),(1,true)], ⟨0, 0, [(1,-1),(51,1),(119,-1),(127,-2),(129,1)]⟩),
  ([(116,true),(51,true),(127,true),(129,true)], ⟨0, 0, [(51,1),(116,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  ([(51,true),(127,true),(117,true),(129,true)], ⟨0, 0, [(51,1),(117,-1)]⟩),
  ([(51,true),(127,true),(118,true),(129,true)], ⟨0, 0, [(51,2),(118,-2),(127,-3),(129,1)]⟩),
  ([(101,true),(159,true),(17,true),(13,true),(8,true),(156,false)], ⟨156, 1, [(8,1),(13,1),(17,1),(101,-1),(159,2)]⟩),
  ([(60,true),(17,true),(8,true),(159,false)], ⟨159, 1, [(8,1),(17,1),(60,1)]⟩),
  ([(29,true),(8,true),(127,false)], ⟨127, 1, [(8,1),(29,1)]⟩),
  ([(127,true),(13,true),(38,false)], ⟨38, 1, [(13,-1),(127,1)]⟩),
  ([(51,true),(105,true),(30,true),(13,true)], ⟨0, 0, [(30,1),(51,-1),(105,1)]⟩),
  ([(127,true),(81,true),(95,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(13,-1),(17,-1),(81,1),(95,1),(127,1)]⟩),
  ([(76,true),(51,true),(1,true),(30,true),(17,true),(8,true)], ⟨0, 0, [(1,-1),(8,1),(30,1),(51,-1),(76,1)]⟩),
  ([(51,true),(105,true),(23,true),(13,true)], ⟨0, 0, [(13,-1),(23,1),(51,1),(105,-1)]⟩),
  ([(103,true),(42,true),(37,true),(23,true),(17,true)], ⟨0, 0, [(23,1),(37,1),(42,-1),(103,-1)]⟩),
  ([(62,true),(141,true),(37,true),(28,true),(13,true),(158,false)], ⟨158, 1, [(13,2),(28,-2),(37,-2),(62,2),(141,3)]⟩),
  ([(76,true),(62,true),(141,true),(37,true),(13,true),(42,false)], ⟨42, 1, [(13,2),(37,1),(62,1),(76,-1),(141,-1)]⟩),
  ([(62,true),(141,true),(28,true),(13,true),(157,false)], ⟨157, 1, [(13,2),(28,-1),(62,1),(141,1)]⟩),
  ([(57,true),(67,true)], ⟨0, 0, [(57,1),(67,-1)]⟩),
  ([(51,true),(160,true),(7,false),(1,true),(23,true),(20,true),(17,true),(13,true)], ⟨7, 1, [(1,-2),(13,-1),(17,1),(20,-1),(23,1),(51,-1),(160,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  ([(44,true),(27,true),(20,true)], ⟨0, 0, [(27,1),(44,-1)]⟩),
  ([(72,true),(58,true),(17,true),(8,true)], ⟨0, 0, [(8,-1),(17,1),(58,-1),(72,1)]⟩),
  ([(72,true),(54,true),(8,true)], ⟨0, 0, [(8,-1),(54,1),(72,1)]⟩),
  ([(72,false),(1,true),(17,true)], ⟨72, 1, [(1,1),(17,-1)]⟩),
  ([(72,true),(37,true),(17,true),(13,true),(8,true),(157,false)], ⟨157, 1, [(8,1),(13,1),(17,1),(37,1),(72,1)]⟩),
  ([(141,true),(37,true),(20,true),(13,true),(42,false)], ⟨42, 1, [(13,1),(20,1),(37,1),(141,-1)]⟩),
  ([(100,true),(160,true),(141,true),(37,true),(17,true),(13,true)], ⟨0, 0, [(17,-2),(100,-2),(141,-1),(160,1)]⟩),
  ([(89,true),(160,true),(17,true)], ⟨0, 0, [(17,-3),(89,-3),(160,1)]⟩),
  ([(90,true),(160,true),(37,true),(13,true)], ⟨0, 0, [(13,-3),(37,-2),(90,-3),(160,1)]⟩),
  ([(84,true),(160,true),(141,true),(37,true),(20,true),(13,true)], ⟨0, 0, [(13,-2),(20,-2),(84,2),(141,-1),(160,1)]⟩),
  ([(87,true),(98,true),(141,true),(37,true),(13,true)], ⟨0, 0, [(87,1),(98,-1)]⟩),
  ([(96,true),(160,true),(20,true)], ⟨0, 0, [(20,-3),(96,-3),(160,1)]⟩),
  ([(160,true),(156,true),(141,true),(37,true),(17,true),(13,true),(24,false)], ⟨24, 2, [(13,2),(17,-2),(37,2),(141,-2),(156,1),(160,-1)]⟩),
  ([(92,true),(160,true),(17,true),(13,true),(156,false)], ⟨156, 1, [(13,2),(17,2),(92,2),(160,1)]⟩),
  ([(51,true),(28,true),(20,true),(13,true),(8,true),(17,false)], ⟨17, 1, [(8,-1),(13,1),(20,1),(28,-1),(51,1)]⟩),
  ([(72,true),(77,true),(37,true),(13,true)], ⟨0, 0, [(72,1),(77,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  ([(55,true),(47,true),(37,true),(28,true),(13,true),(8,true),(175,false)], ⟨175, 1, [(8,3),(13,4),(28,1),(37,3),(47,4),(55,-2)]⟩),
  ([(55,false),(47,true),(1,true),(13,true)], ⟨55, 1, [(1,-1),(13,1),(47,1)]⟩),
  ([(37,true),(27,true)], ⟨0, 0, [(27,1),(37,-1)]⟩),
  ([(41,true),(25,true)], ⟨0, 0, [(25,-1),(41,1)]⟩),
  ([(46,true),(41,true)], ⟨0, 0, [(41,-1),(46,1)]⟩),
  ([(46,true),(45,true)], ⟨0, 0, [(45,1),(46,1)]⟩),
  ([(51,true),(27,true),(13,true)], ⟨0, 0, [(27,1),(51,-1)]⟩),
  ([(68,true),(47,true),(1,true)], ⟨0, 0, [(1,-1),(47,1),(68,1)]⟩),
  ([(65,true),(46,true),(1,true),(13,true)], ⟨0, 0, [(1,1),(13,-1),(46,-1),(65,1)]⟩),
  ([(66,true),(46,true),(1,true),(21,true)], ⟨0, 0, [(1,-1),(21,1),(46,1),(66,-1)]⟩),
  ([(70,true),(46,true),(1,true)], ⟨0, 0, [(1,-1),(46,1),(70,1)]⟩),
  ([(51,true),(43,true)], ⟨0, 0, [(43,1),(51,-1)]⟩),
  ([(44,true),(35,true),(21,true)], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  ([(44,true),(36,true),(21,true)], ⟨0, 0, [(36,1),(44,-1)]⟩),
  ([(141,true),(48,true),(21,true)], ⟨0, 0, [(21,1),(48,2),(141,-1)]⟩),
  ([(43,true),(35,true),(13,true)], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  ([(68,true),(1,true),(21,true)], ⟨0, 0, [(1,-1),(21,1),(68,1)]⟩),
  ([(73,true),(45,true),(1,true)], ⟨0, 0, [(45,1),(73,1)]⟩),
  ([(73,true),(42,true),(1,true),(21,true)], ⟨0, 0, [(42,-1),(73,1)]⟩),
  ([(73,true),(41,true),(1,true)], ⟨0, 0, [(41,-1),(73,1)]⟩),
  ([(66,true),(50,true),(46,true),(1,true),(37,true),(13,true)], ⟨0, 0, [(1,-1),(46,1),(50,1),(66,-1)]⟩),
  ([(68,true),(141,true),(50,true),(46,true),(1,true),(37,true),(13,true)], ⟨0, 0, [(1,-1),(46,1),(50,1),(68,1),(141,-1)]⟩),
  ([(46,true),(36,true),(13,true)], ⟨0, 0, [(13,-1),(36,1),(46,1)]⟩),
  ([(68,true),(50,true),(49,true),(44,true),(1,true)], ⟨0, 0, [(1,-1),(50,1),(68,1)]⟩),
  ([(87,true),(50,true),(22,true),(17,true)], ⟨0, 0, [(22,-1),(50,1),(87,1)]⟩),
  ([(96,true),(141,true),(50,true),(49,true),(1,true),(23,true),(17,true),(13,true)], ⟨0, 0, [(1,1),(13,-1),(23,1),(49,1),(50,-1),(96,-1)]⟩),
  ([(104,true),(141,true),(50,true),(49,true),(1,true),(23,true),(17,true),(13,true)], ⟨0, 0, [(1,1),(13,-1),(23,1),(50,-1),(104,-1)]⟩),
  ([(95,true),(141,true),(50,true),(49,true),(1,true),(23,true),(17,true),(13,true)], ⟨0, 0, [(1,1),(13,-1),(23,1),(49,1),(50,-1),(95,1),(141,-1)]⟩),
  ([(101,true),(141,true),(49,true),(23,true),(17,true),(13,true)], ⟨0, 0, [(13,-1),(23,1),(49,1),(101,-1)]⟩),
  ([(76,true),(127,true),(50,true),(1,true),(17,true),(13,true)], ⟨0, 0, [(1,-1),(13,-1),(50,1),(76,1),(127,1)]⟩),
  ([(80,true),(48,true),(1,true)], ⟨0, 0, [(48,1),(80,-1)]⟩),
  ([(79,true),(48,true),(1,true)], ⟨0, 0, [(48,1),(79,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  ([(77,true),(1,true),(17,true)], ⟨0, 0, [(1,1),(17,-1),(77,-1)]⟩),
  ([(80,true),(42,true),(1,true),(17,true)], ⟨0, 0, [(1,1),(42,-1),(80,-1)]⟩),
  ([(43,true),(39,true),(21,true),(13,true)], ⟨0, 0, [(13,-1),(21,1),(39,-1),(43,1)]⟩),
  ([(99,true),(47,true),(1,true),(37,true),(23,true),(21,true)], ⟨0, 0, [(21,1),(47,-1),(99,-1)]⟩),
  ([(72,true),(105,true),(85,true),(47,true),(44,true),(1,true),(21,true)], ⟨0, 0, [(72,1),(85,-1),(105,1)]⟩),
  ([(72,true),(102,true),(85,true),(1,true)], ⟨0, 0, [(1,-1),(72,1),(85,1),(102,1)]⟩),
  ([(72,true),(101,true),(87,true),(47,true),(44,true),(1,true),(21,true)], ⟨0, 0, [(1,-1),(21,1),(72,1),(87,1),(101,-1)]⟩),
  ([(88,true),(44,true),(1,true)], ⟨0, 0, [(44,1),(88,-1)]⟩),
  ([(82,true),(44,true),(1,true)], ⟨0, 0, [(44,1),(82,1)]⟩),
  ([(72,true),(84,true),(47,true),(44,true),(1,true),(21,true)], ⟨0, 0, [(21,-1),(72,1),(84,1)]⟩),
  ([(72,true),(86,true),(100,true),(47,true),(44,true),(1,true),(21,true)], ⟨0, 0, [(21,1),(44,-1),(47,-1),(72,1),(100,-2)]⟩),
  ([(72,true),(86,true),(99,true),(47,true),(1,true),(21,true)], ⟨0, 0, [(1,-1),(21,1),(72,1),(86,1),(99,-1)]⟩),
  ([(72,true),(86,true),(98,true),(47,true),(44,true),(1,true),(21,true)], ⟨0, 0, [(72,1),(86,-1),(98,1)]⟩),
  ([(72,true),(86,true),(101,true),(47,true),(44,true),(1,true),(21,true)], ⟨0, 0, [(1,-1),(21,1),(86,1),(101,-1)]⟩),
  ([(72,true),(90,true),(47,true),(44,true),(1,true),(21,true)], ⟨0, 0, [(21,-1),(44,1),(47,1),(72,1),(90,-2)]⟩),
  ([(72,true),(102,true),(92,true),(47,true),(1,true)], ⟨0, 0, [(47,-1),(72,1),(102,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  ([(72,true),(116,true),(47,true),(44,true),(1,true),(23,true)], ⟨0, 0, [(1,-1),(23,1),(47,-1),(72,2),(116,1)]⟩),
  ([(72,true),(117,true),(47,true),(44,true),(1,true),(23,true)], ⟨0, 0, [(23,1),(47,-1),(72,1),(117,-1)]⟩),
  ([(72,true),(118,true),(47,true),(44,true),(1,true),(23,true),(21,true)], ⟨0, 0, [(21,-1),(23,1),(72,1),(118,-1)]⟩),
  ([(72,true),(85,true),(22,true),(21,true)], ⟨0, 0, [(21,-1),(22,1),(72,1),(85,-1)]⟩),
  ([(72,true),(93,true),(1,true),(22,true)], ⟨0, 0, [(1,-1),(22,1),(72,1),(93,-1)]⟩),
  ([(72,true),(86,true),(22,true),(21,true)], ⟨0, 0, [(21,-1),(22,1),(72,1),(86,-1)]⟩),
  ([(87,true),(47,true),(22,true)], ⟨0, 0, [(22,-1),(47,1),(87,1)]⟩),
  ([(80,true),(47,true),(1,true),(17,true),(13,true)], ⟨0, 0, [(1,1),(47,-1),(80,-1)]⟩),
  ([(17,true),(11,true)], ⟨0, 0, [(11,-1),(17,1)]⟩),
  ([(127,true),(97,true),(47,true),(178,true)], ⟨0, 0, [(47,1),(97,1),(127,2),(178,-1)]⟩),
  ([(96,true),(47,true),(1,true)], ⟨0, 0, [(1,1),(47,-1),(96,-1)]⟩),
  ([(141,true),(1,true),(160,false)], ⟨160, 1, [(1,2),(141,1)]⟩),
  ([(141,true),(47,true),(13,true),(179,true),(201,false)], ⟨201, 2, [(13,2),(47,2),(141,1),(179,1)]⟩),
  ([(95,true),(47,true),(1,true)], ⟨0, 0, [(47,-1),(95,1)]⟩),
  ([(47,true),(44,true),(1,true),(21,true),(17,true),(8,true),(158,false)], ⟨158, 1, [(1,2),(8,2),(17,1),(21,1),(44,1),(47,-1)]⟩),
  ([(47,true),(44,true),(1,true),(21,true),(17,true),(8,true),(175,false)], ⟨175, 1, [(1,2),(8,2),(17,3),(21,3),(44,1),(47,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  ([(60,false),(47,true),(1,true),(21,true),(13,true)], ⟨60, 1, [(1,1),(13,-1),(21,1),(47,-1)]⟩),
  ([(119,true),(23,true),(21,true)], ⟨0, 0, [(21,-1),(23,1),(119,-1)]⟩),
  ([(120,true),(21,true),(13,true)], ⟨0, 0, [(13,-1),(21,1),(120,1)]⟩),
  ([(102,true),(1,true),(30,true),(21,true),(13,true)], ⟨0, 0, [(1,1),(13,-1),(21,-1),(30,1),(102,1)]⟩),
  ([(103,true),(1,true),(21,true)], ⟨0, 0, [(1,1),(21,-1),(103,-1)]⟩),
  ([(80,true),(43,true),(1,true),(17,true)], ⟨0, 0, [(1,1),(17,-1),(43,1),(80,-1)]⟩),
  ([(48,true),(42,true),(13,true)], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  ([(56,false),(48,true),(1,true),(13,true)], ⟨56, 1, [(1,1),(13,-1),(48,1)]⟩),
  ([(96,true),(48,true),(1,true)], ⟨0, 0, [(48,1),(96,-1)]⟩),
  ([(95,true),(48,true),(1,true)], ⟨0, 0, [(48,1),(95,1)]⟩),
  ([(74,true),(126,true),(141,true),(1,true),(17,true)], ⟨0, 0, [(1,1),(17,-1),(74,1),(126,1),(141,-1)]⟩),
  ([(74,true),(121,true),(17,true),(8,true)], ⟨0, 0, [(74,-1),(121,1)]⟩),
  ([(74,true),(122,true),(17,true),(8,true)], ⟨0, 0, [(8,1),(74,-1),(122,-1)]⟩),
  ([(74,true),(141,true),(17,true),(8,true),(123,true)], ⟨0, 0, [(8,2),(17,1),(74,-2),(123,-2),(141,-1)]⟩),
  ([(74,true),(124,true),(141,true),(1,true),(17,true),(8,true)], ⟨0, 0, [(1,1),(8,-1),(17,-1),(74,1),(124,1)]⟩),
  ([(141,true),(42,true),(1,true),(8,true),(155,false)], ⟨155, 1, [(1,1),(8,1),(42,1),(141,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  ([(80,true),(105,true),(1,true),(28,true)], ⟨0, 0, [(28,1),(80,-1),(105,1)]⟩),
  ([(80,true),(120,true),(141,true),(1,true),(28,true),(8,true)], ⟨0, 0, [(1,1),(8,-1),(80,-1),(120,1)]⟩),
  ([(80,true),(116,true),(8,true)], ⟨0, 0, [(8,-1),(80,1),(116,1)]⟩),
  ([(80,true),(117,true),(8,true)], ⟨0, 0, [(80,1),(117,-1)]⟩),
  ([(80,true),(118,true),(141,true),(8,true)], ⟨0, 0, [(8,1),(80,2),(118,-2),(141,-1)]⟩),
  ([(80,true),(119,true),(141,true),(1,true),(8,true)], ⟨0, 0, [(1,1),(8,-1),(80,-1),(119,1)]⟩),
  ([(79,true),(104,true),(28,true)], ⟨0, 0, [(28,1),(79,1),(104,1)]⟩),
  ([(141,true),(50,true),(1,true),(17,true),(8,true),(201,false)], ⟨201, 1, [(1,1),(8,1),(17,1),(50,1),(141,1)]⟩),
  ([(76,true),(80,true)], ⟨0, 0, [(76,1),(80,-1)]⟩),
  ([(74,true),(80,true),(17,true)], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  ([(98,true),(20,true),(8,true)], ⟨0, 0, [(8,-1),(20,1),(98,1)]⟩),
  ([(97,true),(1,true),(20,true)], ⟨0, 0, [(1,1),(20,-1),(97,-1)]⟩),
  ([(101,true),(1,true),(35,true),(20,true),(17,true),(13,true),(8,true),(175,false)], ⟨175, 1, [(1,2),(8,1),(13,3),(17,1),(20,4),(35,-2),(101,1)]⟩),
  ([(35,true),(20,true),(17,true),(13,true),(8,true),(25,false)], ⟨25, 1, [(8,1),(13,-1),(17,1),(20,-1),(35,1)]⟩),
  ([(100,true),(1,true),(35,true),(23,true),(20,true),(17,true)], ⟨0, 0, [(1,1),(20,-1),(100,-1)]⟩),
  ([(94,true),(1,true),(35,true),(23,true),(20,true),(17,true),(13,true)], ⟨0, 0, [(1,1),(13,-1),(23,1),(35,-2),(94,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  ([(128,true),(101,true),(1,true),(29,true),(17,true),(13,true),(177,false)], ⟨177, 1, [(1,-1),(13,1),(17,1),(29,-1),(101,1),(128,3)]⟩),
  ([(159,true),(20,true),(13,true),(155,false)], ⟨155, 1, [(13,1),(20,1),(159,1)]⟩),
  ([(80,true),(127,true),(20,true)], ⟨0, 0, [(20,-1),(80,-1),(127,1)]⟩),
  ([(127,true),(98,true),(23,true),(20,true),(13,true)], ⟨0, 0, [(13,-1),(20,-1),(23,1),(98,-1),(127,1)]⟩),
  ([(127,true),(101,true),(23,true),(17,true),(13,true)], ⟨0, 0, [(13,-1),(17,-1),(23,1),(101,-1),(127,1)]⟩),
  ([(48,true),(26,true),(13,true)], ⟨0, 0, [(13,1),(26,-1),(48,-1)]⟩),
  ([(73,true),(56,true),(13,true)], ⟨0, 0, [(13,-1),(56,1),(73,1)]⟩),
  ([(127,true),(103,true),(20,true)], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  ([(79,true),(105,true),(160,true),(159,true)], ⟨0, 0, [(79,1),(105,1),(159,-5),(160,3)]⟩),
  ([(79,true),(102,true),(160,true),(159,true)], ⟨0, 0, [(79,-1),(102,1)]⟩),
  ([(79,true),(103,true),(160,true),(159,true)], ⟨0, 0, [(79,1),(103,1),(159,-2),(160,1)]⟩),
  ([(116,true),(127,true),(48,true),(17,true),(13,true),(178,true)], ⟨0, 0, [(17,-3),(48,1),(116,1),(127,-1),(178,1)]⟩),
  ([(127,true),(118,true),(48,true),(17,true),(13,true),(178,true)], ⟨0, 0, [(13,-1),(48,1),(118,-1),(127,-2),(178,1)]⟩),
  ([(127,true),(120,true),(48,true),(17,true),(13,true),(178,true),(175,false)], ⟨175, 1, [(13,1),(17,1),(48,-1),(120,-1),(127,1),(178,2)]⟩),
  ([(127,true),(120,true),(48,true),(17,true),(13,true),(178,true),(177,false)], ⟨177, 1, [(13,1),(17,1),(48,1),(120,-1),(127,-1),(178,2)]⟩),
  ([(48,true),(13,true),(35,false)], ⟨35, 1, [(13,1),(48,-1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  ([(127,true),(120,true),(48,true),(17,true),(13,true),(178,true),(179,false)], ⟨179, 1, [(13,-1),(17,1),(48,1),(120,-1),(127,-1),(178,2)]⟩),
  ([(127,true),(119,true),(48,true),(17,true),(13,true),(8,true)], ⟨0, 0, [(8,1),(48,1),(119,-1),(127,-1)]⟩),
  ([(128,true),(95,true),(20,true)], ⟨0, 0, [(20,-3),(95,1),(128,1)]⟩),
  ([(128,true),(56,false),(20,true),(13,true)], ⟨56, 1, [(13,-1),(20,-1),(128,1)]⟩),
  ([(127,true),(20,true),(13,true),(35,false)], ⟨35, 1, [(13,1),(20,1),(127,-1)]⟩),
  ([(56,true),(20,true),(17,true),(13,true),(8,true),(176,false)], ⟨176, 1, [(8,1),(13,1),(17,1),(20,1),(56,1)]⟩),
  ([(56,true),(101,true),(20,true),(17,true),(13,true),(8,true),(179,false)], ⟨179, 1, [(8,1),(13,1),(17,1),(20,2),(56,2),(101,1)]⟩),
  ([(86,false),(56,true),(127,true),(8,true)], ⟨86, 1, [(8,1),(56,1),(127,-1)]⟩),
  ([(176,true),(17,true),(8,true),(128,false)], ⟨128, 1, [(8,-1),(17,-1),(176,1)]⟩),
  ([(116,true),(176,true),(20,true),(13,true)], ⟨0, 0, [(20,-1),(116,1)]⟩),
  ([(72,true),(57,true)], ⟨0, 0, [(57,1),(72,-1)]⟩),
  ([(63,true),(66,true),(47,true)], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  ([(80,true),(55,true),(13,true)], ⟨0, 0, [(13,1),(55,-1),(80,-1)]⟩),
  ([(66,true),(35,true)], ⟨0, 0, [(35,-1),(66,1)]⟩),
  ([(125,true),(13,true),(21,false)], ⟨21, 1, [(13,1),(125,-1)]⟩),
  ([(121,true),(176,true),(20,true)], ⟨0, 0, [(20,-1),(121,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  ([(128,true),(8,true),(178,false)], ⟨178, 1, [(8,1),(128,1)]⟩),
  ([(36,true),(25,true),(8,true)], ⟨0, 0, [(8,-1),(25,1),(36,1)]⟩),
  ([(71,true),(55,true),(47,true)], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  ([(70,true),(57,true)], ⟨0, 0, [(57,1),(70,-1)]⟩),
  ([(46,true),(18,true)], ⟨0, 0, [(18,-1),(46,1)]⟩),
  ([(35,true),(20,true),(13,true),(127,false)], ⟨127, 1, [(13,1),(20,1),(35,-1)]⟩),
  ([(51,true),(78,false),(55,true),(13,true)], ⟨78, 1, [(13,1),(51,-1),(55,-1)]⟩),
  ([(63,true),(66,true),(50,true)], ⟨0, 0, [(50,-1),(63,1),(66,1)]⟩),
  ([(28,true),(20,true),(13,true),(8,true),(42,false)], ⟨42, 1, [(8,-1),(13,1),(20,1),(28,-1)]⟩),
  ([(76,true),(56,true),(28,true),(13,true),(8,true)], ⟨0, 0, [(8,-1),(13,1),(28,-1),(56,1),(76,-1)]⟩),
  ([(76,true),(79,true)], ⟨0, 0, [(76,1),(79,1)]⟩),
  ([(34,true),(30,true),(20,true)], ⟨0, 0, [(20,-1),(30,1),(34,1)]⟩),
  ([(127,true),(160,true),(42,true),(8,true),(175,false)], ⟨175, 1, [(8,2),(42,2),(127,2),(160,1)]⟩),
  ([(45,true),(8,true),(25,false)], ⟨25, 1, [(8,1),(45,-1)]⟩),
  ([(60,true),(2,false),(45,true),(8,true)], ⟨2, 1, [(8,1),(45,-1),(60,1)]⟩),
  ([(51,true),(44,true),(34,true),(29,true),(20,true)], ⟨0, 0, [(20,-1),(29,1),(34,1),(44,1),(51,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  ([(79,true),(20,true)], ⟨0, 0, [(20,-1),(79,1)]⟩),
  ([(74,true),(20,true)], ⟨0, 0, [(20,-1),(74,1)]⟩),
  ([(46,true),(20,true)], ⟨0, 0, [(20,-1),(46,1)]⟩),
  ([(48,true),(45,true),(20,true),(14,true)], ⟨0, 0, [(14,-1),(20,1),(45,-1),(48,1)]⟩),
  ([(48,true),(44,true),(20,true),(17,true)], ⟨0, 0, [(17,-1),(20,1),(44,-1),(48,1)]⟩),
  ([(70,true),(62,true),(49,true)], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  ([(62,true),(65,true),(49,true)], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  ([(121,true),(51,true),(16,true),(8,true)], ⟨0, 0, [(8,-2),(16,1),(51,1),(121,1)]⟩),
  ([(51,true),(17,true),(42,false)], ⟨42, 1, [(17,1),(51,-1)]⟩),
  ([(104,true),(86,true),(17,true)], ⟨0, 0, [(86,1),(104,-1)]⟩),
  ([(38,true),(26,true),(20,true)], ⟨0, 0, [(20,1),(26,-1),(38,-1)]⟩),
  ([(95,true),(1,true),(22,true),(20,true)], ⟨0, 0, [(1,1),(20,-3),(22,1),(95,1)]⟩),
  ([(71,true),(1,true),(17,true)], ⟨0, 0, [(1,1),(17,-1),(71,-1)]⟩),
  ([(156,true),(17,true),(158,false)], ⟨158, 1, [(17,-2),(156,1)]⟩),
  ([(107,true),(141,true),(1,true),(32,true),(28,true),(20,true)], ⟨0, 0, [(1,1),(20,-1),(32,1),(107,1),(141,-2)]⟩),
  ([(108,true),(141,true),(1,true),(32,true),(28,true),(20,true)], ⟨0, 0, [(1,1),(20,-1),(32,1),(108,-1),(141,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  ([(109,true),(141,true),(1,true),(32,true),(28,true),(20,true)], ⟨0, 0, [(1,1),(20,-1),(109,-1)]⟩),
  ([(141,true),(28,true),(8,true),(37,false)], ⟨37, 1, [(8,-1),(28,-1),(141,1)]⟩),
  ([(115,true),(8,false),(42,true),(28,true),(20,true),(17,true)], ⟨8, 1, [(17,1),(20,1),(28,-1),(42,-1),(115,1)]⟩),
  ([(160,true),(17,true),(8,true),(156,false)], ⟨156, 1, [(8,2),(17,2),(160,1)]⟩),
  ([(45,true),(28,true),(20,true),(17,true),(9,true)], ⟨0, 0, [(9,-1),(17,1),(28,-1),(45,1)]⟩),
  ([(44,true),(36,true),(20,true)], ⟨0, 0, [(36,1),(44,-1)]⟩),
  ([(53,true),(38,true)], ⟨0, 0, [(38,1),(53,1)]⟩),
  ([(49,true),(30,true),(17,true),(8,true)], ⟨0, 0, [(8,1),(17,-1),(30,1),(49,-1)]⟩),
  ([(49,true),(31,true),(8,true)], ⟨0, 0, [(31,1),(49,-1)]⟩),
  ([(1,true),(39,true),(20,true),(17,true),(13,true),(8,true),(201,false)], ⟨201, 1, [(1,1),(8,1),(13,1),(17,1),(20,1),(39,1)]⟩),
  ([(1,true),(39,true),(17,true),(13,true),(8,true),(204,false)], ⟨204, 1, [(1,1),(8,1),(13,1),(17,1),(39,1)]⟩),
  ([(1,true),(39,true),(17,true),(8,true),(129,false)], ⟨129, 1, [(1,1),(8,1),(17,1),(39,1)]⟩),
  ([(43,true),(1,true),(39,true),(20,true),(17,true),(13,true),(8,true),(203,false)], ⟨203, 1, [(1,2),(8,2),(13,1),(17,1),(20,1),(39,1),(43,1)]⟩),
  ([(43,true),(1,true),(39,true),(20,true),(17,true),(13,true),(8,true),(202,false)], ⟨202, 1, [(1,2),(8,2),(13,1),(17,3),(20,1),(39,1),(43,1)]⟩),
  ([(43,true),(1,true),(39,true),(20,true),(17,true),(13,true),(205,false)], ⟨205, 1, [(1,2),(13,1),(17,1),(20,1),(39,1),(43,1)]⟩),
  ([(43,true),(8,true),(26,false)], ⟨26, 1, [(8,1),(43,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  ([(43,true),(39,true),(20,true),(17,true),(13,true),(180,false)], ⟨180, 1, [(13,1),(17,1),(20,1),(39,1),(43,1)]⟩),
  ([(127,true),(38,true),(13,false)], ⟨13, 1, [(38,-1),(127,1)]⟩),
  ([(127,true),(86,true),(1,true),(20,true),(8,true),(38,false)], ⟨38, 1, [(1,-1),(8,-1),(20,1),(86,1),(127,1)]⟩),
  ([(62,true),(127,true),(1,true),(38,false)], ⟨38, 1, [(1,-1),(62,1),(127,1)]⟩),
  ([(62,true),(141,true),(42,true),(1,true),(20,true),(17,true),(34,false)], ⟨34, 1, [(1,1),(17,1),(20,1),(42,-1),(62,-1),(141,-1)]⟩),
  ([(44,false),(24,true),(8,true)], ⟨44, 1, [(8,1),(24,-1)]⟩),
  ([(42,true),(26,true)], ⟨0, 0, [(26,-1),(42,1)]⟩),
  ([(53,true),(30,true)], ⟨0, 0, [(30,1),(53,1)]⟩),
  ([(45,true),(35,true),(8,true),(105,false)], ⟨105, 1, [(8,1),(35,-1),(45,-1)]⟩),
  ([(44,true),(26,true),(20,true)], ⟨0, 0, [(20,1),(26,-1),(44,-1)]⟩),
  ([(141,true),(31,true),(17,true)], ⟨0, 0, [(17,1),(31,2),(141,-1)]⟩),
  ([(53,true),(24,true)], ⟨0, 0, [(24,-1),(53,1)]⟩),
  ([(52,true),(141,true),(8,true)], ⟨0, 0, [(8,-1),(52,1)]⟩),
  ([(32,true),(26,true),(20,true)], ⟨0, 0, [(26,-1),(32,1)]⟩),
  ([(33,true),(9,true)], ⟨0, 0, [(9,-1),(33,1)]⟩),
  ([(45,true),(38,true),(17,true),(9,true)], ⟨0, 0, [(9,-1),(17,1),(38,-1),(45,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  ([(141,true),(49,false),(42,true),(20,true),(17,true)], ⟨49, 1, [(17,-1),(20,-1),(42,1),(141,1)]⟩),
  ([(40,true),(39,true)], ⟨0, 0, [(39,1),(40,1)]⟩),
  ([(64,true),(1,true),(39,true)], ⟨0, 0, [(39,1),(64,1)]⟩),
  ([(69,true),(1,true),(39,true)], ⟨0, 0, [(39,1),(69,-1)]⟩),
  ([(49,true),(39,true)], ⟨0, 0, [(39,1),(49,-1)]⟩),
  ([(37,true),(26,true),(20,true)], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  ([(48,true),(29,true),(20,true),(9,true)], ⟨0, 0, [(9,-1),(20,1),(29,-1),(48,1)]⟩),
  ([(69,true),(1,true),(29,true),(9,true)], ⟨0, 0, [(1,1),(9,-1),(29,1),(69,-1)]⟩),
  ([(64,true),(9,true)], ⟨0, 0, [(9,-1),(64,1)]⟩),
  ([(63,true),(51,true),(69,true),(20,true)], ⟨0, 0, [(63,1),(69,-1)]⟩),
  ([(51,true),(66,true),(14,true)], ⟨0, 0, [(14,-1),(51,1),(66,1)]⟩),
  ([(49,true),(34,true),(9,true)], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩),
  ([(49,true),(29,true),(14,true),(9,true)], ⟨0, 0, [(9,1),(14,-1),(29,1),(49,-1)]⟩),
  ([(63,true),(65,true)], ⟨0, 0, [(63,1),(65,1)]⟩),
  ([(69,true),(38,true)], ⟨0, 0, [(38,1),(69,-1)]⟩),
  ([(70,true),(56,true)], ⟨0, 0, [(56,1),(70,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  ([(34,true),(10,true)], ⟨0, 0, [(10,-1),(34,1)]⟩),
  ([(49,true),(28,true),(14,true),(8,true)], ⟨0, 0, [(8,1),(14,-1),(28,1),(49,-1)]⟩),
  ([(49,true),(41,true),(16,false)], ⟨16, 1, [(41,1),(49,1)]⟩),
  ([(44,true),(20,true),(42,false)], ⟨42, 1, [(20,1),(44,-1)]⟩),
  ([(125,true),(141,true),(49,true),(40,true),(37,true),(20,true)], ⟨0, 0, [(20,-1),(40,1),(125,-1)]⟩),
  ([(44,false),(42,true),(20,true)], ⟨44, 1, [(20,1),(42,-1)]⟩),
  ([(141,true),(49,true),(42,true),(20,true),(17,false)], ⟨17, 1, [(20,-1),(42,1),(49,-1),(141,1)]⟩),
  ([(119,true),(20,true),(8,true)], ⟨0, 0, [(8,1),(20,-1),(119,-1)]⟩),
  ([(127,true),(25,true),(8,true),(17,false)], ⟨17, 1, [(8,-1),(25,1),(127,1)]⟩),
  ([(49,true),(23,true),(10,true)], ⟨0, 0, [(10,-1),(23,1)]⟩),
  ([(51,true),(44,true),(20,true),(14,true)], ⟨0, 0, [(14,-1),(20,1),(44,-1),(51,1)]⟩),
  ([(51,true),(30,true),(20,true),(8,true)], ⟨0, 0, [(8,1),(20,-1),(30,1),(51,-1)]⟩),
  ([(69,true),(45,true),(1,true)], ⟨0, 0, [(45,1),(69,-1)]⟩),
  ([(80,true),(1,true),(34,true),(20,true),(13,true)], ⟨0, 0, [(1,1),(20,-1),(80,-1)]⟩),
  ([(51,true),(128,true),(1,true),(20,true)], ⟨0, 0, [(1,-1),(20,-1),(51,-1),(128,1)]⟩),
  ([(77,true),(1,true),(20,true)], ⟨0, 0, [(1,1),(20,-1),(77,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  ([(73,true),(1,true),(20,true)], ⟨0, 0, [(1,1),(20,-2),(73,1)]⟩),
  ([(127,true),(98,true),(22,true),(20,true)], ⟨0, 0, [(20,-2),(22,1),(98,-1),(127,1)]⟩),
  ([(127,true),(128,true),(94,true),(22,true),(20,true)], ⟨0, 0, [(20,-5),(22,1),(94,1),(127,1),(128,1)]⟩),
  ([(128,true),(100,true),(22,true),(20,true)], ⟨0, 0, [(20,-3),(22,1),(100,-1),(128,1)]⟩),
  ([(127,true),(101,true),(22,true),(20,true)], ⟨0, 0, [(20,-2),(22,1),(101,-1),(127,1)]⟩),
  ([(81,true),(1,true),(20,true)], ⟨0, 0, [(1,1),(20,-1),(81,-1)]⟩),
  ([(28,true),(14,true),(25,false)], ⟨25, 1, [(14,1),(28,-1)]⟩),
  ([(41,true),(35,true)], ⟨0, 0, [(35,-1),(41,1)]⟩),
  ([(40,true),(9,true)], ⟨0, 0, [(9,-1),(40,1)]⟩),
  ([(122,true),(158,true),(141,true),(49,true),(40,true),(20,true)], ⟨0, 0, [(20,-2),(40,2),(122,-2),(141,-5),(158,1)]⟩),
  ([(158,true),(141,true),(49,true),(40,true),(20,true),(123,true)], ⟨0, 0, [(20,-2),(40,2),(123,-2),(141,-5),(158,1)]⟩),
  ([(121,true),(158,true),(141,true),(49,true),(40,true),(20,true)], ⟨0, 0, [(20,-2),(40,2),(121,2),(141,-7),(158,1)]⟩),
  ([(51,true),(124,true),(40,true),(8,true)], ⟨0, 0, [(8,-1),(40,1),(51,1),(124,-1)]⟩),
  ([(51,true),(125,true),(49,true),(20,true),(16,true)], ⟨0, 0, [(16,1),(20,-1),(49,-1),(51,1),(125,-2)]⟩),
  ([(51,true),(111,true),(49,true),(32,true),(20,true)], ⟨0, 0, [(20,-1),(32,1),(111,-1)]⟩),
  ([(51,true),(106,true),(49,true),(1,true),(32,true),(28,true),(20,true)], ⟨0, 0, [(1,1),(20,-3),(32,1),(106,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  ([(112,true),(51,true),(49,true),(1,true),(32,true),(28,true),(20,true)], ⟨0, 0, [(1,1),(20,-2),(32,1),(112,-1)]⟩),
  ([(51,true),(113,true),(49,true),(1,true),(32,true),(28,true),(20,true)], ⟨0, 0, [(1,1),(20,-1),(113,-1)]⟩),
  ([(51,true),(114,true),(49,true),(32,true),(28,true),(20,true)], ⟨0, 0, [(28,-1),(49,1),(114,-1)]⟩),
  ([(110,true),(51,true),(49,true),(32,true),(28,true)], ⟨0, 0, [(28,-1),(32,1),(49,1),(51,1),(110,-1)]⟩),
  ([(51,true),(122,true),(49,true),(1,true),(37,true),(28,true),(20,true),(16,true)], ⟨0, 0, [(1,1),(16,1),(20,-2),(122,-1)]⟩),
  ([(51,true),(49,true),(1,true),(37,true),(28,true),(20,true),(16,true),(123,true)], ⟨0, 0, [(1,1),(16,1),(20,-2),(123,-1)]⟩),
  ([(121,true),(51,true),(49,true),(1,true),(37,true),(28,true),(20,true),(16,true)], ⟨0, 0, [(1,1),(16,1),(20,-3),(121,1)]⟩),
  ([(158,true),(16,true),(177,false)], ⟨177, 1, [(16,2),(158,1)]⟩),
  ([(158,true),(20,true),(16,true),(175,false)], ⟨175, 1, [(16,2),(20,2),(158,1)]⟩),
  ([(51,true),(45,true),(20,true),(16,true)], ⟨0, 0, [(16,1),(20,-1),(45,1),(51,-1)]⟩),
  ([(70,true),(176,true),(8,true),(158,false)], ⟨158, 1, [(8,1),(70,1),(176,1)]⟩),
  ([(128,true),(99,true),(20,true)], ⟨0, 0, [(20,-2),(99,-2),(128,1)]⟩),
  ([(126,true),(127,true),(105,true),(128,true),(34,true),(20,true),(16,true),(178,true)], ⟨0, 0, [(16,1),(20,-1),(126,-1)]⟩),
  ([(104,true),(1,true),(20,true)], ⟨0, 0, [(1,1),(20,-1),(104,-1)]⟩),
  ([(121,true),(127,true),(105,true),(1,true),(34,true),(20,true),(16,true),(178,true)], ⟨0, 0, [(1,1),(16,1),(20,-4),(121,1),(127,1)]⟩),
  ([(124,true),(105,true),(1,true),(34,true),(20,true),(16,true),(178,true)], ⟨0, 0, [(16,1),(20,-1),(124,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  ([(105,true),(1,true),(34,true),(20,true),(16,true),(123,true),(178,true)], ⟨0, 0, [(1,1),(16,1),(20,-2),(123,-1)]⟩),
  ([(127,true),(105,true),(122,true),(1,true),(34,true),(20,true),(16,true),(178,true)], ⟨0, 0, [(1,1),(16,1),(20,-3),(122,-1),(127,1)]⟩),
  ([(125,true),(127,true),(34,true),(20,true)], ⟨0, 0, [(20,-2),(34,1),(125,-2),(127,1)]⟩),
  ([(92,true),(141,true),(28,true),(16,true)], ⟨0, 0, [(16,1),(28,1),(92,1),(141,-1)]⟩),
  ([(126,true),(141,true),(41,true),(20,true)], ⟨0, 0, [(20,-1),(41,1),(126,-1)]⟩),
  ([(124,true),(141,true),(41,true),(20,true),(8,true)], ⟨0, 0, [(20,-1),(41,1),(124,-1)]⟩),
  ([(141,true),(41,true),(1,true),(20,true),(8,true),(123,true)], ⟨0, 0, [(1,1),(20,-1),(41,1),(123,-1),(141,-1)]⟩),
  ([(125,true),(41,true),(28,true),(20,true),(8,true)], ⟨0, 0, [(20,-1),(41,1),(125,-1)]⟩),
  ([(41,true),(30,true),(20,true),(8,true)], ⟨0, 0, [(20,-1),(30,1),(41,1)]⟩),
  ([(41,true),(27,true),(8,true)], ⟨0, 0, [(27,1),(41,1)]⟩),
  ([(102,true),(141,true),(1,true),(20,true)], ⟨0, 0, [(1,1),(20,-2),(102,1)]⟩),
  ([(122,true),(141,true),(41,true),(1,true),(20,true),(8,true)], ⟨0, 0, [(1,1),(8,-1),(20,-1),(41,1),(122,-1)]⟩),
  ([(24,true),(10,true)], ⟨0, 0, [(10,-1),(24,1)]⟩),
  ([(117,true),(45,true),(35,true),(178,true)], ⟨0, 0, [(35,-3),(45,-1),(117,-3),(178,1)]⟩),
  ([(98,true),(45,true),(35,true),(8,true)], ⟨0, 0, [(8,-1),(35,1),(45,1),(98,1)]⟩),
  ([(67,true),(1,true),(35,true)], ⟨0, 0, [(1,1),(35,-1),(67,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  ([(50,true),(43,true)], ⟨0, 0, [(43,1),(50,1)]⟩),
  ([(50,true),(42,true)], ⟨0, 0, [(42,-1),(50,1)]⟩),
  ([(46,true),(43,true)], ⟨0, 0, [(43,1),(46,1)]⟩),
  ([(46,true),(42,true)], ⟨0, 0, [(42,-1),(46,1)]⟩),
  ([(13,true),(11,true)], ⟨0, 0, [(11,-1),(13,1)]⟩),
  ([(72,true),(46,true),(1,true),(28,true),(13,true),(8,true)], ⟨0, 0, [(1,-1),(46,1),(72,1)]⟩),
  ([(81,true),(50,true),(1,true)], ⟨0, 0, [(1,-1),(50,1),(81,1)]⟩),
  ([(50,true),(26,true),(13,true)], ⟨0, 0, [(26,-1),(50,1)]⟩),
  ([(67,false),(42,true),(1,true)], ⟨67, 1, [(1,1),(42,-1)]⟩),
  ([(67,true),(1,true),(42,false)], ⟨42, 1, [(1,1),(67,-1)]⟩),
  ([(72,true),(51,true),(1,true),(42,false)], ⟨42, 1, [(1,1),(51,-1),(72,-1)]⟩),
  ([(141,true),(46,true),(1,true),(28,true),(13,true),(202,false)], ⟨202, 1, [(1,2),(13,2),(28,-2),(46,2),(141,3)]⟩),
  ([(51,true),(141,true),(46,true),(1,true),(28,true),(13,true),(201,false)], ⟨201, 1, [(1,1),(13,1),(28,-1),(46,1),(51,-1),(141,2)]⟩),
  ([(51,true),(30,true),(21,true),(13,true)], ⟨0, 0, [(13,1),(21,-1),(30,1),(51,-1)]⟩),
  ([(1,true),(34,true),(24,true),(21,true),(97,false)], ⟨97, 1, [(1,1),(21,-1),(24,1),(34,-1)]⟩),
  ([(72,true),(1,true),(34,true),(24,true),(13,true),(8,true),(156,false)], ⟨156, 1, [(1,5),(8,3),(13,1),(24,-1),(34,-1),(72,-3)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  ([(102,true),(1,true),(24,true),(21,true),(13,true)], ⟨0, 0, [(1,1),(13,-1),(21,-1),(102,1)]⟩),
  ([(104,true),(1,true),(21,true)], ⟨0, 0, [(1,1),(21,-1),(104,-1)]⟩),
  ([(95,true),(55,true),(13,true)], ⟨0, 0, [(55,-1),(95,1)]⟩),
  ([(96,true),(55,true),(13,true)], ⟨0, 0, [(13,1),(55,-1),(96,-1)]⟩),
  ([(60,true),(99,true),(13,true)], ⟨0, 0, [(60,1),(99,-1)]⟩),
  ([(66,true),(81,true),(34,true)], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  ([(74,true),(66,true)], ⟨0, 0, [(66,-1),(74,1)]⟩),
  ([(96,true),(42,true),(1,true)], ⟨0, 0, [(1,1),(42,-1),(96,-1)]⟩),
  ([(80,true),(66,false),(17,true)], ⟨66, 1, [(17,1),(80,-1)]⟩),
  ([(85,true),(81,false),(37,true),(17,true),(8,true)], ⟨81, 1, [(8,-1),(17,1),(37,-1),(85,1)]⟩),
  ([(60,true),(141,true),(44,true),(1,true),(13,true),(17,false)], ⟨17, 1, [(1,1),(13,-1),(44,-1),(60,-1),(141,1)]⟩),
  ([(127,true),(98,true),(47,true),(8,true)], ⟨0, 0, [(8,-2),(47,1),(98,1),(127,1)]⟩),
  ([(60,true),(71,true),(47,true),(21,true)], ⟨0, 0, [(21,-1),(47,1),(60,1),(71,-1)]⟩),
  ([(54,true),(65,true)], ⟨0, 0, [(54,-1),(65,1)]⟩),
  ([(77,true),(127,true),(160,true),(46,true)], ⟨0, 0, [(46,1),(77,1),(127,2),(160,-1)]⟩),
  ([(73,true),(1,true),(17,true)], ⟨0, 0, [(1,1),(17,-2),(73,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  ([(99,true),(1,true),(25,true),(13,true),(8,true)], ⟨0, 0, [(1,1),(25,-1),(99,-1)]⟩),
  ([(66,true),(43,true),(1,true)], ⟨0, 0, [(43,1),(66,1)]⟩),
  ([(61,true),(12,false),(1,true)], ⟨12, 1, [(1,1),(61,-1)]⟩),
  ([(81,false),(1,true),(21,true)], ⟨81, 1, [(1,1),(21,-1)]⟩),
  ([(71,true),(1,true),(16,false)], ⟨16, 1, [(1,1),(71,-1)]⟩),
  ([(51,true),(127,true),(105,true),(1,true),(129,false)], ⟨129, 1, [(1,1),(51,-1),(105,1),(127,2)]⟩),
  ([(102,true),(1,true),(28,true),(21,true)], ⟨0, 0, [(21,-1),(102,1)]⟩),
  ([(86,true),(1,true),(21,true),(93,false)], ⟨93, 1, [(1,-1),(21,1),(86,1)]⟩),
  ([(86,false),(93,true),(1,true),(21,true)], ⟨86, 1, [(1,1),(21,-1),(93,1)]⟩),
  ([(97,true),(1,true),(21,true),(101,false)], ⟨101, 1, [(1,-1),(21,1),(97,1)]⟩),
  ([(67,false),(45,true),(1,true),(21,true)], ⟨67, 1, [(1,1),(21,-1),(45,1)]⟩),
  ([(59,true),(1,true),(33,false)], ⟨33, 1, [(1,1),(59,-1)]⟩),
  ([(58,true),(1,true),(32,false)], ⟨32, 1, [(1,1),(58,-1)]⟩),
  ([(75,true),(1,true),(21,true),(16,true),(41,false)], ⟨41, 1, [(1,1),(16,1),(21,-1),(75,-1)]⟩),
  ([(62,true),(87,true),(157,true),(141,true),(1,true),(21,true),(17,true)], ⟨0, 0, [(1,2),(17,1),(21,2),(87,2),(141,1),(157,-2)]⟩),
  ([(53,true),(141,true),(1,true),(9,true)], ⟨0, 0, [(1,1),(9,-1),(53,1),(141,-1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  ([(44,true),(1,true),(16,true),(128,false)], ⟨128, 1, [(1,1),(16,1),(44,1)]⟩),
  ([(53,true),(1,true),(25,true)], ⟨0, 0, [(25,-1),(53,1)]⟩),
  ([(78,true),(1,true),(19,false)], ⟨19, 1, [(1,1),(78,-1)]⟩),
  ([(92,true),(22,true),(16,true)], ⟨0, 0, [(16,-1),(22,1),(92,-1)]⟩),
  ([(105,true),(21,true),(16,true),(92,false)], ⟨92, 1, [(16,-1),(21,1),(105,1)]⟩),
  ([(54,true),(61,false),(49,true),(16,true)], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  ([(51,true),(1,true),(21,true),(128,false)], ⟨128, 1, [(1,1),(21,1),(51,1)]⟩),
  ([(77,true),(1,true),(46,false)], ⟨46, 1, [(1,1),(77,-1)]⟩),
  ([(70,false),(49,true),(1,true),(16,true)], ⟨70, 1, [(1,1),(16,-1),(49,1)]⟩),
  ([(51,true),(78,false),(49,true),(1,true),(21,true)], ⟨78, 1, [(1,1),(21,-1),(49,1),(51,-1)]⟩),
  ([(127,true),(51,false),(21,true)], ⟨51, 1, [(21,-1),(127,1)]⟩),
  ([(102,true),(1,true),(22,true),(21,true)], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩),
  ([(101,true),(41,true),(16,true),(28,false)], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  ([(100,true),(92,true),(120,true),(41,true),(1,true),(37,true),(21,true),(16,true)], ⟨0, 0, [(16,2),(21,-1),(37,-1),(41,-1),(92,1),(100,-1),(120,-1)]⟩),
  ([(117,true),(100,true),(92,true),(41,true),(1,true),(37,true),(21,true),(16,true)], ⟨0, 0, [(1,3),(21,-1),(37,-1),(41,-2),(100,-2),(117,-1)]⟩),
  ([(100,true),(92,true),(118,true),(41,true),(1,true),(37,true),(21,true),(16,true)], ⟨0, 0, [(16,2),(21,-1),(37,-1),(41,-1),(92,1),(100,-1),(118,-1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  ([(116,true),(100,true),(92,true),(41,true),(1,true),(37,true),(21,true),(16,true)], ⟨0, 0, [(16,2),(21,-1),(37,-1),(41,-2),(100,-2),(116,1)]⟩),
  ([(37,true),(26,true),(21,true),(16,true)], ⟨0, 0, [(16,1),(26,-1),(37,-1)]⟩),
  ([(98,true),(37,true),(23,true),(21,true)], ⟨0, 0, [(21,1),(23,-1),(37,-1),(98,1)]⟩),
  ([(102,true),(100,true),(41,true),(1,true),(37,true),(23,true),(21,true),(16,true)], ⟨0, 0, [(1,1),(21,-1),(41,-1),(100,-1),(102,1)]⟩),
  ([(73,true),(43,true),(1,true),(21,true),(16,true)], ⟨0, 0, [(43,1),(73,1)]⟩),
  ([(141,true),(41,true),(1,true),(21,true),(8,true),(201,false)], ⟨201, 1, [(1,1),(8,1),(21,1),(41,1),(141,1)]⟩),
  ([(141,true),(41,true),(1,true),(8,true),(176,false)], ⟨176, 1, [(1,1),(8,1),(41,1),(141,1)]⟩),
  ([(141,true),(1,true),(28,true),(159,false)], ⟨159, 1, [(1,1),(28,-1),(141,1)]⟩),
  ([(52,true),(1,true),(38,true),(16,true)], ⟨0, 0, [(38,1),(52,1)]⟩),
  ([(128,true),(102,true),(21,true)], ⟨0, 0, [(21,-1),(102,1)]⟩),
  ([(128,true),(7,false),(1,true),(28,true)], ⟨7, 1, [(1,-1),(28,-1),(128,1)]⟩),
  ([(49,true),(25,true),(16,true)], ⟨0, 0, [(16,1),(25,-1),(49,-1)]⟩),
  ([(49,true),(31,true),(16,true)], ⟨0, 0, [(31,1),(49,-1)]⟩),
  ([(44,false),(127,true),(16,true)], ⟨44, 1, [(16,-1),(127,1)]⟩),
  ([(42,true),(34,true),(21,true),(8,true)], ⟨0, 0, [(8,-1),(21,1),(34,1),(42,-1)]⟩),
  ([(44,true),(31,true)], ⟨0, 0, [(31,1),(44,-1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  ([(46,true),(25,true),(16,true)], ⟨0, 0, [(25,-1),(46,1)]⟩),
  ([(44,true),(27,true),(21,true)], ⟨0, 0, [(27,1),(44,-1)]⟩),
  ([(44,true),(26,true),(21,true)], ⟨0, 0, [(21,1),(26,-1),(44,-1)]⟩),
  ([(42,true),(33,true),(21,true),(8,true)], ⟨0, 0, [(8,-1),(21,1),(33,1),(42,-1)]⟩),
  ([(49,true),(16,true),(41,false)], ⟨41, 1, [(16,1),(49,-1)]⟩),
  ([(51,true),(44,true),(21,true),(9,true)], ⟨0, 0, [(9,-1),(21,1),(44,-1),(51,1)]⟩),
  ([(60,true),(75,true),(21,true),(9,true)], ⟨0, 0, [(9,-1),(21,1),(60,-1),(75,1)]⟩),
  ([(51,true),(47,true),(14,true)], ⟨0, 0, [(14,-1),(47,1),(51,1)]⟩),
  ([(51,true),(45,true),(21,true),(14,true)], ⟨0, 0, [(14,-1),(21,1),(45,-1),(51,1)]⟩),
  ([(74,true),(48,true)], ⟨0, 0, [(48,1),(74,1)]⟩),
  ([(48,true),(36,true)], ⟨0, 0, [(36,1),(48,-1)]⟩),
  ([(49,true),(36,true),(21,true)], ⟨0, 0, [(36,1),(49,-1)]⟩),
  ([(49,true),(27,true),(21,true)], ⟨0, 0, [(27,1),(49,-1)]⟩),
  ([(49,true),(26,true),(21,true)], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  ([(76,true),(55,true),(33,false)], ⟨33, 1, [(55,1),(76,1)]⟩),
  ([(38,true),(26,true),(21,true)], ⟨0, 0, [(21,1),(26,-1),(38,-1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  ([(83,true),(160,true),(17,true)], ⟨0, 0, [(17,-5),(83,2),(160,1)]⟩),
  ([(75,true),(66,true),(37,true),(24,true)], ⟨0, 0, [(24,-1),(37,-1),(66,1),(75,1)]⟩),
  ([(75,true),(49,false),(1,true),(21,true)], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  ([(37,true),(26,true),(21,true)], ⟨0, 0, [(21,1),(26,-1),(37,-1)]⟩),
  ([(32,true),(25,true)], ⟨0, 0, [(25,-1),(32,1)]⟩),
  ([(128,true),(44,true),(1,true),(33,true),(37,false)], ⟨37, 1, [(1,-1),(33,-1),(44,-1),(128,1)]⟩),
  ([(40,true),(25,true)], ⟨0, 0, [(25,-1),(40,1)]⟩),
  ([(40,true),(31,true)], ⟨0, 0, [(31,1),(40,1)]⟩),
  ([(46,true),(34,true)], ⟨0, 0, [(34,-1),(46,1)]⟩),
  ([(40,true),(10,true)], ⟨0, 0, [(10,-1),(40,1)]⟩),
  ([(87,true),(141,true),(44,true),(33,true),(23,true),(21,true),(17,true)], ⟨0, 0, [(21,1),(23,-1),(33,1),(87,1),(141,-1)]⟩),
  ([(105,true),(141,true),(44,true),(33,true),(23,true),(21,true)], ⟨0, 0, [(21,1),(23,-1),(33,1),(44,1),(105,1),(141,-1)]⟩),
  ([(33,true),(10,true)], ⟨0, 0, [(10,-1),(33,1)]⟩),
  ([(55,true),(1,true),(29,true),(21,true),(17,true)], ⟨0, 0, [(1,1),(17,-1),(21,-1),(29,1),(55,1)]⟩),
  ([(74,true),(1,true),(21,true),(46,false)], ⟨46, 1, [(1,1),(21,-1),(74,1)]⟩),
  ([(69,true),(49,true),(1,true),(37,true),(14,true)], ⟨0, 0, [(1,1),(14,-1),(69,-1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  ([(66,true),(161,true),(1,true),(37,true),(21,true),(14,true)], ⟨0, 0, [(1,1),(14,-1),(21,-1),(66,1)]⟩),
  ([(105,true),(161,true),(49,true),(21,true),(14,true),(9,true)], ⟨0, 0, [(9,-1),(21,1),(105,1)]⟩),
  ([(57,true),(1,true),(37,true),(21,true)], ⟨0, 0, [(1,-1),(21,1),(57,1)]⟩),
  ([(53,true),(49,true),(44,true),(1,true),(37,true),(28,true),(10,true)], ⟨0, 0, [(10,-1),(28,-1),(37,3),(44,3),(49,-1),(53,4)]⟩),
  ([(62,true),(49,true),(44,true),(1,true),(37,true),(28,true),(10,true)], ⟨0, 0, [(1,1),(10,-1),(62,-1)]⟩),
  ([(60,true),(49,true),(44,true),(1,true),(37,true),(28,true),(10,true)], ⟨0, 0, [(1,1),(10,-1),(49,1),(60,-1)]⟩),
  ([(55,true),(49,true),(44,true),(1,true),(37,true),(28,true),(21,true),(10,true)], ⟨0, 0, [(1,1),(10,-1),(21,-1),(55,1)]⟩),
  ([(55,true),(144,true),(49,true),(44,true),(1,true),(21,true)], ⟨0, 0, [(1,2),(21,-1),(44,1),(49,1),(55,1),(144,-1)]⟩),
  ([(54,true),(49,true),(44,true),(1,true),(37,true),(28,true),(10,true)], ⟨0, 0, [(1,1),(10,-2),(54,1)]⟩),
  ([(63,true),(49,true),(44,true),(1,true),(37,true),(28,true),(10,true)], ⟨0, 0, [(1,1),(10,-1),(63,-1)]⟩),
  ([(56,true),(161,true),(46,true),(44,true),(1,true),(37,true),(21,true)], ⟨0, 0, [(1,-1),(21,1),(46,1),(56,1),(161,-1)]⟩),
  ([(55,true),(161,true),(46,true),(44,true),(1,true),(37,true),(21,true)], ⟨0, 0, [(1,-1),(21,1),(46,1),(55,-1)]⟩),
  ([(81,true),(1,true),(21,false)], ⟨21, 1, [(1,1),(81,-1)]⟩),
  ([(51,true),(126,true),(40,true)], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  ([(51,true),(127,true),(21,false)], ⟨21, 1, [(51,-1),(127,1)]⟩),
  ([(74,true),(42,true)], ⟨0, 0, [(42,-1),(74,1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  ([(156,true),(141,true),(50,true),(201,false)], ⟨201, 2, [(50,2),(141,1),(156,1)]⟩),
  ([(51,true),(124,true),(141,true),(33,true),(28,true)], ⟨0, 0, [(33,1),(51,1),(124,-1),(141,-1)]⟩),
  ([(96,true),(50,true),(49,true),(22,true)], ⟨0, 0, [(22,1),(49,1),(50,-1),(96,-1)]⟩),
  ([(95,true),(50,true),(49,true),(22,true)], ⟨0, 0, [(22,1),(49,1),(50,-1),(95,1)]⟩),
  ([(33,true),(26,true)], ⟨0, 0, [(26,-1),(33,1)]⟩),
  ([(51,true),(47,true),(38,true),(25,true)], ⟨0, 0, [(25,-1),(38,-1),(47,1),(51,1)]⟩),
  ([(47,true),(11,true)], ⟨0, 0, [(11,-1),(47,1)]⟩),
  ([(104,true),(50,true),(1,true),(29,true)], ⟨0, 0, [(1,-1),(29,1),(50,1),(104,1)]⟩),
  ([(105,true),(50,true),(29,true)], ⟨0, 0, [(29,1),(50,1),(105,1)]⟩),
  ([(51,true),(126,true),(141,true),(16,true)], ⟨0, 0, [(16,1),(51,1),(126,-1),(141,-1)]⟩),
  ([(91,false),(84,true),(50,true)], ⟨91, 1, [(50,1),(84,-1)]⟩),
  ([(128,true),(1,true),(127,false)], ⟨127, 1, [(1,-1),(128,1)]⟩),
  ([(80,true),(102,true)], ⟨0, 0, [(80,1),(102,1)]⟩),
  ([(80,true),(103,true)], ⟨0, 0, [(80,1),(103,-1)]⟩),
  ([(51,true),(141,true),(123,true),(177,true)], ⟨0, 0, [(51,2),(123,-2),(141,-7),(177,1)]⟩),
  ([(44,true),(8,true),(24,false)], ⟨24, 1, [(8,1),(44,-1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  ([(44,true),(28,true),(8,true),(13,false)], ⟨13, 1, [(8,1),(28,1),(44,-1)]⟩),
  ([(141,true),(37,true),(8,true),(28,false)], ⟨28, 1, [(8,-1),(37,-1),(141,1)]⟩),
  ([(70,true),(54,true),(12,false)], ⟨12, 1, [(54,1),(70,1)]⟩),
  ([(47,true),(36,true)], ⟨0, 0, [(36,1),(47,1)]⟩),
  ([(63,true),(68,true),(50,true),(37,true)], ⟨0, 0, [(37,1),(50,1),(63,-1),(68,1)]⟩),
  ([(49,true),(22,true),(10,true)], ⟨0, 0, [(10,-1),(22,1)]⟩),
  ([(50,true),(15,true)], ⟨0, 0, [(15,-1),(50,1)]⟩),
  ([(64,true),(49,true),(1,true),(14,true)], ⟨0, 0, [(1,1),(14,-2),(64,1)]⟩),
  ([(46,true),(10,true)], ⟨0, 0, [(10,-1),(46,1)]⟩),
  ([(46,true),(15,true)], ⟨0, 0, [(15,-1),(46,1)]⟩),
  ([(47,true),(15,true)], ⟨0, 0, [(15,-1),(47,1)]⟩),
  ([(66,true),(37,true),(15,true)], ⟨0, 0, [(15,-1),(66,1)]⟩),
  ([(51,true),(49,true),(32,true),(15,true)], ⟨0, 0, [(15,-1),(32,1)]⟩),
  ([(75,true),(68,true)], ⟨0, 0, [(68,1),(75,-1)]⟩),
  ([(74,true),(51,true),(14,true)], ⟨0, 0, [(14,-1),(51,1),(74,1)]⟩),
  ([(46,true),(39,true)], ⟨0, 0, [(39,1),(46,1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  ([(49,true),(28,true),(9,true),(14,false)], ⟨14, 1, [(9,1),(28,1),(49,-1)]⟩),
  ([(75,true),(36,true)], ⟨0, 0, [(36,1),(75,-1)]⟩),
  ([(16,true),(11,true)], ⟨0, 0, [(11,-1),(16,1)]⟩),
  ([(50,true),(26,true),(16,true),(8,true)], ⟨0, 0, [(8,-1),(16,1),(26,-1),(50,1)]⟩),
  ([(80,true),(127,true),(50,false),(128,true)], ⟨50, 1, [(80,-1),(127,-1),(128,1)]⟩),
  ([(62,true),(97,true),(47,true),(44,true),(23,true),(21,true),(17,true)], ⟨0, 0, [(23,1),(47,-1),(62,1),(97,-1)]⟩),
  ([(59,true),(2,false),(44,true),(8,true)], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  ([(105,true),(49,true),(44,true),(22,true),(21,true),(17,true)], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  ([(93,true),(49,true),(44,true),(22,true),(17,true)], ⟨0, 0, [(17,-1),(22,1),(93,-1)]⟩),
  ([(105,true),(49,true),(44,true),(28,true),(21,true),(17,true)], ⟨0, 0, [(17,-1),(21,1),(28,1),(44,-1),(105,1)]⟩),
  ([(51,true),(36,true)], ⟨0, 0, [(36,1),(51,-1)]⟩),
  ([(80,true),(36,true)], ⟨0, 0, [(36,1),(80,-1)]⟩),
  ([(41,true),(10,true)], ⟨0, 0, [(10,-1),(41,1)]⟩),
  ([(40,true),(34,true)], ⟨0, 0, [(34,-1),(40,1)]⟩),
  ([(47,false),(25,true),(21,true),(9,true)], ⟨47, 1, [(9,-1),(21,1),(25,1)]⟩),
  ([(25,true),(14,true),(28,false)], ⟨28, 1, [(14,1),(25,-1)]⟩)
]
noncomputable def conflictTableC49 : List (Clause × Conflict) := [
  ([(48,true),(42,true),(14,true)], ⟨0, 0, [(14,-1),(42,1),(48,1)]⟩),
  ([(35,true),(15,true)], ⟨0, 0, [(15,-1),(35,1)]⟩),
  ([(42,true),(15,true)], ⟨0, 0, [(15,-1),(42,1)]⟩),
  ([(50,true),(35,true)], ⟨0, 0, [(35,-1),(50,1)]⟩),
  ([(50,true),(36,true)], ⟨0, 0, [(36,1),(50,1)]⟩),
  ([(51,true),(10,true),(26,false)], ⟨26, 1, [(10,1),(51,-1)]⟩),
  ([(80,true),(35,true),(14,true)], ⟨0, 0, [(14,1),(35,-1),(80,-1)]⟩),
  ([(41,true),(15,true)], ⟨0, 0, [(15,-1),(41,1)]⟩),
  ([(34,true),(15,true)], ⟨0, 0, [(15,-1),(34,1)]⟩),
  ([(157,true),(159,true),(38,true),(28,true)], ⟨0, 0, [(28,-1),(38,2),(157,2),(159,-3)]⟩),
  ([(51,true),(122,true),(160,true),(141,true),(16,true),(8,true)], ⟨0, 0, [(16,2),(51,2),(122,-2),(141,-5),(160,1)]⟩),
  ([(74,true),(141,true),(50,true),(49,true),(1,true)], ⟨0, 0, [(1,1),(49,1),(50,-1),(74,1),(141,-1)]⟩),
  ([(76,true),(141,true),(50,true),(49,true),(1,true)], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩),
  ([(51,true),(141,true),(47,true),(41,true),(16,true)], ⟨0, 0, [(16,1),(41,-1),(47,1),(51,1),(141,-1)]⟩),
  ([(46,true),(35,true)], ⟨0, 0, [(35,-1),(46,1)]⟩),
  ([(54,true),(161,true),(144,true),(46,true),(44,true),(1,true),(28,true)], ⟨0, 0, [(1,2),(44,1),(46,-1),(54,1),(144,-1)]⟩)
]
noncomputable def conflictTableC50 : List (Clause × Conflict) := [
  ([(55,true),(144,true),(50,true),(46,true),(44,true),(1,true),(28,true)], ⟨0, 0, [(1,-1),(46,1),(50,1),(55,-1)]⟩),
  ([(56,true),(144,true),(50,true),(46,true),(44,true),(1,true),(28,true)], ⟨0, 0, [(46,1),(50,1),(56,1),(144,-1)]⟩),
  ([(57,true),(161,true),(144,true),(50,true),(46,true),(44,true),(1,true),(28,true)], ⟨0, 0, [(1,-1),(46,1),(50,1),(57,1),(161,-1)]⟩),
  ([(76,true),(51,true),(144,true),(1,true),(14,true),(9,true)], ⟨0, 0, [(1,2),(9,1),(14,-1),(51,1),(76,-1),(144,-1)]⟩),
  ([(51,true),(42,true),(14,true)], ⟨0, 0, [(14,-1),(42,1),(51,1)]⟩),
  ([(52,true),(44,true),(28,true),(9,true)], ⟨0, 0, [(9,-1),(52,1)]⟩),
  ([(120,true),(50,true),(33,true),(16,true)], ⟨0, 0, [(33,-1),(50,1),(120,1)]⟩),
  ([(74,true),(50,true),(41,true),(1,true),(16,true),(128,false)], ⟨128, 1, [(1,2),(16,1),(41,-1),(50,-1),(74,1)]⟩),
  ([(66,true),(47,true),(1,true),(17,true)], ⟨0, 0, [(1,1),(17,-1),(47,-1),(66,1)]⟩),
  ([(33,true),(15,true)], ⟨0, 0, [(15,-1),(33,1)]⟩),
  ([(85,true),(50,true),(49,true),(44,true),(1,true),(22,true),(17,true)], ⟨0, 0, [(1,1),(17,-1),(22,1),(50,-1),(85,-1)]⟩),
  ([(32,true),(24,true)], ⟨0, 0, [(24,-1),(32,1)]⟩),
  ([(50,true),(49,true),(27,true),(16,true)], ⟨0, 0, [(27,1),(50,1)]⟩),
  ([(46,true),(27,true),(16,true)], ⟨0, 0, [(27,1),(46,1)]⟩),
  ([(49,true),(26,true),(16,true)], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  ([(46,true),(26,true),(16,true)], ⟨0, 0, [(26,-1),(46,1)]⟩)
]
noncomputable def conflictTableC51 : List (Clause × Conflict) := [
  ([(70,true),(74,true),(80,true),(1,true),(16,true),(127,false)], ⟨127, 1, [(1,-1),(16,1),(70,1),(74,1),(80,1)]⟩),
  ([(74,true),(1,true),(15,true)], ⟨0, 0, [(1,1),(15,-2),(74,1)]⟩),
  ([(74,true),(80,true),(14,true)], ⟨0, 0, [(14,-1),(74,1),(80,1)]⟩),
  ([(73,true),(18,true)], ⟨0, 0, [(18,-1),(73,1)]⟩),
  ([(48,true),(35,true),(9,true)], ⟨0, 0, [(9,-1),(35,1),(48,1)]⟩),
  ([(45,true),(27,true)], ⟨0, 0, [(27,1),(45,-1)]⟩),
  ([(71,true),(3,false),(9,true)], ⟨3, 1, [(9,1),(71,1)]⟩),
  ([(40,true),(26,true),(8,true)], ⟨0, 0, [(26,-1),(40,1)]⟩),
  ([(46,true),(26,true),(9,true)], ⟨0, 0, [(26,-1),(46,1)]⟩),
  ([(33,true),(11,true)], ⟨0, 0, [(11,-1),(33,1)]⟩),
  ([(32,true),(27,true)], ⟨0, 0, [(27,1),(32,1)]⟩),
  ([(24,true),(11,true)], ⟨0, 0, [(11,-1),(24,1)]⟩),
  ([(68,true),(50,true),(46,true),(1,true),(24,true),(8,true)], ⟨0, 0, [(1,-1),(8,-1),(46,1),(50,1),(68,1)]⟩),
  ([(66,true),(50,true),(46,true),(1,true),(24,true),(8,true)], ⟨0, 0, [(1,-1),(46,1),(50,1),(66,-1)]⟩),
  ([(50,true),(46,true),(37,true),(11,true)], ⟨0, 0, [(11,-1),(46,1),(50,1)]⟩),
  ([(50,true),(46,true),(32,true),(11,true)], ⟨0, 0, [(11,-1),(32,1),(46,1),(50,1)]⟩)
]
noncomputable def conflictTableC52 : List (Clause × Conflict) := [
  ([(44,true),(32,true),(10,true)], ⟨0, 0, [(10,-1),(32,1)]⟩),
  ([(51,true),(40,true),(15,true)], ⟨0, 0, [(15,-1),(40,1)]⟩),
  ([(51,true),(53,true),(49,true),(15,true)], ⟨0, 0, [(15,-1),(53,1)]⟩),
  ([(51,true),(56,true),(49,true),(44,true),(1,true),(37,true),(15,true)], ⟨0, 0, [(1,1),(15,-1),(56,-1)]⟩),
  ([(51,true),(65,true),(49,true),(44,true),(1,true),(37,true),(15,true)], ⟨0, 0, [(1,1),(15,-2),(65,1)]⟩),
  ([(63,true),(51,true),(49,true),(44,true),(1,true),(37,true),(15,true)], ⟨0, 0, [(1,1),(15,-1),(63,-1)]⟩),
  ([(51,true),(54,true),(49,true),(44,true),(1,true),(37,true),(15,true)], ⟨0, 0, [(1,1),(15,-2),(54,1)]⟩),
  ([(62,true),(51,true),(49,true),(44,true),(1,true),(37,true),(15,true)], ⟨0, 0, [(1,1),(15,-1),(62,-1)]⟩),
  ([(60,true),(51,true),(49,true),(44,true),(1,true),(37,true),(15,true)], ⟨0, 0, [(1,1),(15,-1),(60,-1)]⟩),
  ([(102,true),(97,true),(49,true)], ⟨0, 0, [(97,1),(102,1)]⟩),
  ([(70,true),(63,true)], ⟨0, 0, [(63,1),(70,-1)]⟩),
  ([(60,true),(71,true),(49,true)], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  ([(76,true),(51,true),(68,true),(49,true),(1,true),(24,true),(8,true)], ⟨0, 0, [(68,1),(76,-1)]⟩),
  ([(65,true),(14,true)], ⟨0, 0, [(14,-1),(65,1)]⟩),
  ([(30,true),(9,true),(127,false)], ⟨127, 1, [(9,1),(30,1)]⟩),
  ([(50,true),(26,true),(14,true)], ⟨0, 0, [(26,-1),(50,1)]⟩)
]
noncomputable def conflictTableC53 : List (Clause × Conflict) := [
  ([(74,true),(79,true)], ⟨0, 0, [(74,-1),(79,1)]⟩),
  ([(74,true),(80,true),(45,true),(38,true),(8,true)], ⟨0, 0, [(8,-1),(38,-1),(45,1),(74,1),(80,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48,conflictTableC49,conflictTableC50,conflictTableC51,conflictTableC52,conflictTableC53].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  ([(2,false)],[387,393]),
  ([(3,false)],[387,394]),
  ([(59,true),(33,false)],[387,401]),
  ([(60,true),(34,false)],[387,404]),
  ([(55,true),(34,false),(21,false)],[387,405]),
  ([(59,true),(37,false),(16,false)],[387,406]),
  ([(75,true),(47,false)],[387,409]),
  ([(128,false),(120,false),(32,false),(21,false)],[387,410]),
  ([(58,true),(32,false)],[387,411]),
  ([(71,true),(16,false)],[387,412]),
  ([(44,true),(128,false),(16,false)],[387,413]),
  ([(128,false),(37,false)],[389,387,414]),
  ([(75,false),(47,true)],[387,438]),
  ([(77,true),(46,false)],[387,439]),
  ([(78,true),(47,false),(44,false),(21,false),(16,false)],[387,440]),
  ([(70,true),(47,false),(21,false),(16,false)],[387,441]),
  ([(81,false),(18,false)],[387,459]),
  ([(70,true),(41,false)],[387,464]),
  ([(66,true),(47,false),(16,false)],[387,465]),
  ([(34,false),(17,false),(8,false),(28,true)],[391,498]),
  ([(44,true),(34,false),(17,false),(13,false)],[391,500]),
  ([(51,false),(34,false),(13,false),(20,true)],[391,502]),
  ([(63,false),(17,false)],[387,514]),
  ([(60,false),(75,false),(50,false),(13,false)],[391,516]),
  ([(60,false),(25,false)],[387,517]),
  ([(76,false),(50,false),(44,false),(17,false)],[387,518]),
  ([(76,false),(18,false)],[387,551]),
  ([(80,false),(18,false)],[387,571])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  ([(63,true),(14,false)],[387,572]),
  ([(49,false),(44,false),(37,false),(14,false),(9,false),(208,true)],[387,573]),
  ([(44,false),(9,false),(144,true)],[387,574]),
  ([(49,false),(44,false),(37,false),(14,false),(9,false),(207,true)],[387,575]),
  ([(49,false),(44,false),(37,false),(14,false),(9,false),(210,true)],[387,576]),
  ([(49,false),(44,false),(37,false),(14,false),(209,true)],[387,577]),
  ([(44,false),(18,false),(9,false),(206,true)],[387,578]),
  ([(79,false),(18,false)],[387,583]),
  ([(70,false),(14,false)],[387,585]),
  ([(68,false),(20,false)],[387,586]),
  ([(62,false),(9,false)],[387,588]),
  ([(163,false)],[387,589]),
  ([(49,false),(20,false),(17,false),(8,false),(155,true)],[387,659]),
  ([(49,false),(17,false),(8,false),(157,true)],[387,660]),
  ([(51,false),(67,true),(17,false)],[387,661]),
  ([(49,false),(17,false),(13,false),(8,false),(159,true)],[387,662]),
  ([(51,false),(49,false),(20,false),(8,false),(158,true)],[387,663]),
  ([(51,false),(49,false),(20,false),(17,false),(8,false),(156,true)],[387,664]),
  ([(62,true),(13,false)],[387,665]),
  ([(94,false),(49,false)],[387,667]),
  ([(91,false),(17,false)],[387,674]),
  ([(94,false),(38,false),(17,false),(13,false),(8,false)],[387,675]),
  ([(127,false),(99,false),(17,false),(13,false),(8,false)],[387,676]),
  ([(100,false),(17,false),(13,false),(8,false)],[387,677]),
  ([(127,false),(102,false),(21,false)],[387,679]),
  ([(105,false),(97,false),(17,false)],[387,681]),
  ([(51,false),(103,false)],[387,688]),
  ([(127,false),(128,true)],[387,689])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  ([(127,false),(101,false),(17,false),(13,false),(8,false),(179,true)],[387,690]),
  ([(127,false),(17,false),(8,false),(176,true)],[387,691]),
  ([(127,false),(8,false),(178,true)],[387,692]),
  ([(127,false),(101,false),(17,false),(13,false),(8,false),(177,true)],[387,693]),
  ([(51,false),(127,false),(119,false),(129,false)],[387,694]),
  ([(76,false),(51,false),(30,false),(17,false),(8,false)],[387,704]),
  ([(62,false),(37,false),(28,false),(13,false),(158,true)],[391,707]),
  ([(76,false),(62,false),(37,false),(13,false),(42,true)],[391,708]),
  ([(62,false),(28,false),(13,false),(157,true)],[391,709]),
  ([(51,false),(160,false),(23,false),(20,false),(17,false),(13,false)],[388,387,711]),
  ([(72,true),(17,false)],[387,715]),
  ([(37,false),(20,false),(13,false),(42,true)],[391,717]),
  ([(100,false),(160,false),(37,false),(17,false),(13,false)],[391,718]),
  ([(84,false),(160,false),(37,false),(20,false),(13,false)],[391,721]),
  ([(87,false),(98,false),(37,false),(13,false)],[391,722]),
  ([(160,false),(156,false),(37,false),(17,false),(13,false),(24,true)],[391,724]),
  ([(55,true),(47,false),(13,false)],[387,729]),
  ([(68,false),(47,false)],[387,735]),
  ([(65,false),(46,false),(13,false)],[387,736]),
  ([(66,false),(46,false),(21,false)],[387,737]),
  ([(70,false),(46,false)],[387,738]),
  ([(48,false),(21,false)],[391,742]),
  ([(68,false),(21,false)],[387,744]),
  ([(73,false),(45,false)],[387,745]),
  ([(73,false),(42,false),(21,false)],[387,746]),
  ([(73,false),(41,false)],[387,747]),
  ([(66,false),(50,false),(46,false),(37,false),(13,false)],[387,748]),
  ([(68,false),(50,false),(46,false),(37,false),(13,false)],[391,387,749])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  ([(68,false),(50,false),(49,false),(44,false)],[387,751]),
  ([(96,false),(50,false),(49,false),(23,false),(17,false),(13,false)],[391,387,753]),
  ([(104,false),(50,false),(49,false),(23,false),(17,false),(13,false)],[391,387,754]),
  ([(95,false),(50,false),(49,false),(23,false),(17,false),(13,false)],[391,387,755]),
  ([(101,false),(49,false),(23,false),(17,false),(13,false)],[391,756]),
  ([(76,false),(127,false),(50,false),(17,false),(13,false)],[387,757]),
  ([(80,false),(48,false)],[387,758]),
  ([(79,false),(48,false)],[387,759]),
  ([(77,false),(17,false)],[387,760]),
  ([(80,false),(42,false),(17,false)],[387,761]),
  ([(99,false),(47,false),(37,false),(23,false),(21,false)],[387,763]),
  ([(72,false),(105,false),(85,false),(47,false),(44,false),(21,false)],[387,764]),
  ([(72,false),(102,false),(85,false)],[387,765]),
  ([(72,false),(101,false),(87,false),(47,false),(44,false),(21,false)],[387,766]),
  ([(88,false),(44,false)],[387,767]),
  ([(82,false),(44,false)],[387,768]),
  ([(72,false),(84,false),(47,false),(44,false),(21,false)],[387,769]),
  ([(72,false),(86,false),(100,false),(47,false),(44,false),(21,false)],[387,770]),
  ([(72,false),(86,false),(99,false),(47,false),(21,false)],[387,771]),
  ([(72,false),(86,false),(98,false),(47,false),(44,false),(21,false)],[387,772]),
  ([(72,false),(86,false),(101,false),(47,false),(44,false),(21,false)],[387,773]),
  ([(72,false),(90,false),(47,false),(44,false),(21,false)],[387,774]),
  ([(72,false),(102,false),(92,false),(47,false)],[387,775]),
  ([(72,false),(116,false),(47,false),(44,false),(23,false)],[387,776]),
  ([(72,false),(117,false),(47,false),(44,false),(23,false)],[387,777]),
  ([(72,false),(118,false),(47,false),(44,false),(23,false),(21,false)],[387,778]),
  ([(72,false),(93,false),(22,false)],[387,780]),
  ([(80,false),(47,false),(17,false),(13,false)],[387,783])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  ([(96,false),(47,false)],[387,786]),
  ([(160,true)],[391,387,787]),
  ([(47,false),(13,false),(179,false),(201,true)],[391,788]),
  ([(95,false),(47,false)],[387,789]),
  ([(47,false),(44,false),(21,false),(17,false),(8,false),(158,true)],[387,790]),
  ([(47,false),(44,false),(21,false),(17,false),(8,false),(175,true)],[387,791]),
  ([(60,true),(47,false),(21,false),(13,false)],[387,792]),
  ([(102,false),(30,false),(21,false),(13,false)],[387,795]),
  ([(103,false),(21,false)],[387,796]),
  ([(80,false),(43,false),(17,false)],[387,797]),
  ([(56,true),(48,false),(13,false)],[387,799]),
  ([(96,false),(48,false)],[387,800]),
  ([(95,false),(48,false)],[387,801]),
  ([(74,false),(126,false),(17,false)],[391,387,802]),
  ([(74,false),(17,false),(8,false),(123,false)],[391,805]),
  ([(74,false),(124,false),(17,false),(8,false)],[391,387,806]),
  ([(42,false),(8,false),(155,true)],[391,387,807]),
  ([(80,false),(105,false),(28,false)],[387,808]),
  ([(80,false),(120,false),(28,false),(8,false)],[391,387,809]),
  ([(80,false),(118,false),(8,false)],[391,812]),
  ([(80,false),(119,false),(8,false)],[391,387,813]),
  ([(50,false),(17,false),(8,false),(201,true)],[391,387,815]),
  ([(97,false),(20,false)],[387,819]),
  ([(101,false),(35,false),(20,false),(17,false),(13,false),(8,false),(175,true)],[387,820]),
  ([(100,false),(35,false),(23,false),(20,false),(17,false)],[387,822]),
  ([(94,false),(35,false),(23,false),(20,false),(17,false),(13,false)],[387,823]),
  ([(128,false),(101,false),(29,false),(17,false),(13,false),(177,true)],[387,824]),
  ([(79,false),(105,false),(159,false)],[1355,832])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  ([(79,false),(102,false),(159,false)],[1355,833]),
  ([(79,false),(103,false),(159,false)],[1355,834]),
  ([(127,false),(42,false),(8,false),(175,true)],[1355,868]),
  ([(60,false),(45,false),(8,false)],[1242,870]),
  ([(95,false),(22,false),(20,false)],[387,883]),
  ([(71,false),(17,false)],[387,884]),
  ([(107,false),(32,false),(28,false),(20,false)],[391,387,886]),
  ([(108,false),(32,false),(28,false),(20,false)],[391,387,887]),
  ([(109,false),(32,false),(28,false),(20,false)],[391,387,888]),
  ([(28,false),(8,false),(37,true)],[391,889]),
  ([(17,false),(8,false),(156,true)],[1355,891]),
  ([(39,false),(20,false),(17,false),(13,false),(8,false),(201,true)],[387,897]),
  ([(39,false),(17,false),(13,false),(8,false),(204,true)],[387,898]),
  ([(39,false),(17,false),(8,false),(129,true)],[387,899]),
  ([(43,false),(39,false),(20,false),(17,false),(13,false),(8,false),(203,true)],[387,900]),
  ([(43,false),(39,false),(20,false),(17,false),(13,false),(8,false),(202,true)],[387,901]),
  ([(43,false),(39,false),(20,false),(17,false),(13,false),(205,true)],[387,902]),
  ([(127,false),(86,false),(20,false),(8,false),(38,true)],[387,906]),
  ([(62,false),(127,false),(38,true)],[387,907]),
  ([(62,false),(42,false),(20,false),(17,false),(34,true)],[391,387,908]),
  ([(31,false),(17,false)],[391,914]),
  ([(52,false),(8,false)],[391,916]),
  ([(49,true),(42,false),(20,false),(17,false)],[391,920]),
  ([(64,false),(39,false)],[387,922]),
  ([(69,false),(39,false)],[387,923]),
  ([(69,false),(29,false),(9,false)],[387,927]),
  ([(125,false),(49,false),(40,false),(37,false),(20,false)],[391,940]),
  ([(49,false),(42,false),(20,false),(17,true)],[391,942])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  ([(69,false),(45,false)],[387,948]),
  ([(80,false),(34,false),(20,false),(13,false)],[387,949]),
  ([(51,false),(128,false),(20,false)],[387,950]),
  ([(77,false),(20,false)],[387,951]),
  ([(73,false),(20,false)],[387,952]),
  ([(81,false),(20,false)],[387,957]),
  ([(122,false),(158,false),(49,false),(40,false),(20,false)],[391,961]),
  ([(158,false),(49,false),(40,false),(20,false),(123,false)],[391,962]),
  ([(121,false),(158,false),(49,false),(40,false),(20,false)],[391,963]),
  ([(51,false),(106,false),(49,false),(32,false),(28,false),(20,false)],[387,967]),
  ([(112,false),(51,false),(49,false),(32,false),(28,false),(20,false)],[387,968]),
  ([(51,false),(113,false),(49,false),(32,false),(28,false),(20,false)],[387,969]),
  ([(51,false),(122,false),(49,false),(37,false),(28,false),(20,false),(16,false)],[387,972]),
  ([(51,false),(49,false),(37,false),(28,false),(20,false),(16,false),(123,false)],[387,973]),
  ([(121,false),(51,false),(49,false),(37,false),(28,false),(20,false),(16,false)],[387,974]),
  ([(104,false),(20,false)],[387,981]),
  ([(121,false),(127,false),(105,false),(34,false),(20,false),(16,false),(178,false)],[387,982]),
  ([(124,false),(105,false),(34,false),(20,false),(16,false),(178,false)],[387,983]),
  ([(105,false),(34,false),(20,false),(16,false),(123,false),(178,false)],[387,984]),
  ([(127,false),(105,false),(122,false),(34,false),(20,false),(16,false),(178,false)],[387,985]),
  ([(92,false),(28,false),(16,false)],[391,987]),
  ([(126,false),(41,false),(20,false)],[391,988]),
  ([(124,false),(41,false),(20,false),(8,false)],[391,989]),
  ([(41,false),(20,false),(8,false),(123,false)],[391,387,990]),
  ([(102,false),(20,false)],[391,387,994]),
  ([(122,false),(41,false),(20,false),(8,false)],[391,387,995]),
  ([(67,false),(35,false)],[387,999]),
  ([(72,false),(46,false),(28,false),(13,false),(8,false)],[387,1005])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  ([(81,false),(50,false)],[387,1006]),
  ([(67,true),(42,false)],[387,1008]),
  ([(67,false),(42,true)],[387,1009]),
  ([(72,false),(51,false),(42,true)],[387,1010]),
  ([(46,false),(28,false),(13,false),(202,true)],[391,387,1011]),
  ([(51,false),(46,false),(28,false),(13,false),(201,true)],[391,387,1012]),
  ([(34,false),(24,false),(21,false),(97,true)],[387,1014]),
  ([(72,false),(34,false),(24,false),(13,false),(8,false),(156,true)],[387,1015]),
  ([(102,false),(24,false),(21,false),(13,false)],[387,1016]),
  ([(104,false),(21,false)],[387,1017]),
  ([(96,false),(42,false)],[387,1023]),
  ([(60,false),(44,false),(13,false),(17,true)],[391,387,1026]),
  ([(77,false),(127,false),(46,false)],[1355,1030]),
  ([(73,false),(17,false)],[387,1031]),
  ([(99,false),(25,false),(13,false),(8,false)],[387,1032]),
  ([(66,false),(43,false)],[387,1033]),
  ([(61,false)],[389,387,1034]),
  ([(81,true),(21,false)],[387,1035]),
  ([(71,false),(16,true)],[387,1036]),
  ([(51,false),(127,false),(105,false),(129,true)],[387,1037]),
  ([(102,false),(28,false),(21,false)],[387,1038]),
  ([(86,false),(21,false),(93,true)],[387,1039]),
  ([(86,true),(93,false),(21,false)],[387,1040]),
  ([(97,false),(21,false),(101,true)],[387,1041]),
  ([(67,true),(45,false),(21,false)],[387,1042]),
  ([(59,false),(33,true)],[387,1043]),
  ([(58,false),(32,true)],[387,1044]),
  ([(75,false),(21,false),(16,false),(41,true)],[387,1045])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  ([(62,false),(87,false),(157,false),(21,false),(17,false)],[391,387,1046]),
  ([(53,false),(9,false)],[391,387,1047]),
  ([(44,false),(16,false),(128,true)],[387,1048]),
  ([(53,false),(25,false)],[387,1049]),
  ([(78,false)],[387,390,1050]),
  ([(54,false),(49,false),(16,false)],[1454,1053]),
  ([(51,false),(21,false),(128,true)],[387,1054]),
  ([(77,false),(46,true)],[387,1055]),
  ([(70,true),(49,false),(16,false)],[387,1056]),
  ([(51,false),(49,false),(21,false)],[1470,387,1057]),
  ([(102,false),(22,false),(21,false)],[387,1059]),
  ([(100,false),(92,false),(120,false),(41,false),(37,false),(21,false),(16,false)],[387,1061]),
  ([(117,false),(100,false),(92,false),(41,false),(37,false),(21,false),(16,false)],[387,1062]),
  ([(100,false),(92,false),(118,false),(41,false),(37,false),(21,false),(16,false)],[387,1063]),
  ([(116,false),(100,false),(92,false),(41,false),(37,false),(21,false),(16,false)],[387,1064]),
  ([(102,false),(100,false),(41,false),(37,false),(23,false),(21,false),(16,false)],[387,1067]),
  ([(73,false),(43,false),(21,false),(16,false)],[387,1068]),
  ([(41,false),(21,false),(8,false),(201,true)],[391,387,1069]),
  ([(41,false),(8,false),(176,true)],[391,387,1070]),
  ([(28,false),(159,true)],[391,387,1071]),
  ([(52,false),(38,false),(16,false)],[387,1072]),
  ([(128,false),(28,false)],[388,387,1074]),
  ([(83,false),(17,false)],[1355,1096]),
  ([(75,false),(49,true),(21,false)],[387,1098]),
  ([(128,false),(44,false),(33,false),(37,true)],[387,1101]),
  ([(87,false),(44,false),(33,false),(23,false),(21,false),(17,false)],[391,1106]),
  ([(105,false),(44,false),(33,false),(23,false),(21,false)],[391,1107]),
  ([(55,false),(29,false),(21,false),(17,false)],[387,1109])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  ([(74,false),(21,false),(46,true)],[387,1110]),
  ([(69,false),(49,false),(37,false),(14,false)],[387,1111]),
  ([(66,false),(161,false),(37,false),(21,false),(14,false)],[387,1112]),
  ([(57,false),(37,false),(21,false)],[387,1114]),
  ([(53,false),(49,false),(44,false),(37,false),(28,false),(10,false)],[387,1115]),
  ([(62,false),(49,false),(44,false),(37,false),(28,false),(10,false)],[387,1116]),
  ([(60,false),(49,false),(44,false),(37,false),(28,false),(10,false)],[387,1117]),
  ([(55,false),(49,false),(44,false),(37,false),(28,false),(21,false),(10,false)],[387,1118]),
  ([(55,false),(144,false),(49,false),(44,false),(21,false)],[387,1119]),
  ([(54,false),(49,false),(44,false),(37,false),(28,false),(10,false)],[387,1120]),
  ([(63,false),(49,false),(44,false),(37,false),(28,false),(10,false)],[387,1121]),
  ([(56,false),(161,false),(46,false),(44,false),(37,false),(21,false)],[387,1122]),
  ([(55,false),(161,false),(46,false),(44,false),(37,false),(21,false)],[387,1123]),
  ([(81,false),(21,true)],[387,1124]),
  ([(156,false),(50,false),(201,true)],[391,1128]),
  ([(51,false),(124,false),(33,false),(28,false)],[391,1129]),
  ([(104,false),(50,false),(29,false)],[387,1135]),
  ([(51,false),(126,false),(16,false)],[391,1137]),
  ([(128,false),(127,true)],[387,1139]),
  ([(51,false),(123,false),(177,false)],[391,1142]),
  ([(37,false),(8,false),(28,true)],[391,1145]),
  ([(70,false),(54,false)],[389,1146]),
  ([(64,false),(49,false),(14,false)],[387,1151]),
  ([(59,false),(44,false),(8,false)],[1242,1166]),
  ([(51,false),(122,false),(16,false),(8,false)],[1355,391,1186]),
  ([(74,false),(50,false),(49,false)],[391,387,1187]),
  ([(76,false),(50,false),(49,false)],[391,387,1188]),
  ([(51,false),(47,false),(41,false),(16,false)],[391,1189])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  ([(54,false),(161,false),(144,false),(46,false),(44,false),(28,false)],[387,1191]),
  ([(55,false),(144,false),(50,false),(46,false),(44,false),(28,false)],[387,1192]),
  ([(56,false),(144,false),(50,false),(46,false),(44,false),(28,false)],[387,1193]),
  ([(57,false),(161,false),(144,false),(50,false),(46,false),(44,false),(28,false)],[387,1194]),
  ([(76,false),(51,false),(144,false),(14,false),(9,false)],[387,1195]),
  ([(74,false),(50,false),(41,false),(16,false),(128,true)],[387,1199]),
  ([(66,false),(47,false),(17,false)],[387,1200]),
  ([(85,false),(50,false),(49,false),(44,false),(22,false),(17,false)],[387,1202]),
  ([(70,false),(74,false),(80,false),(16,false),(127,true)],[387,1208]),
  ([(74,false),(15,false)],[387,1209]),
  ([(71,false),(9,false)],[1243,1214]),
  ([(68,false),(50,false),(46,false),(24,false),(8,false)],[387,1220]),
  ([(66,false),(50,false),(46,false),(24,false),(8,false)],[387,1221]),
  ([(51,false),(56,false),(49,false),(44,false),(37,false),(15,false)],[387,1227]),
  ([(51,false),(65,false),(49,false),(44,false),(37,false),(15,false)],[387,1228]),
  ([(63,false),(51,false),(49,false),(44,false),(37,false),(15,false)],[387,1229]),
  ([(51,false),(54,false),(49,false),(44,false),(37,false),(15,false)],[387,1230]),
  ([(62,false),(51,false),(49,false),(44,false),(37,false),(15,false)],[387,1231]),
  ([(60,false),(51,false),(49,false),(44,false),(37,false),(15,false)],[387,1232]),
  ([(76,false),(51,false),(68,false),(49,false),(24,false),(8,false)],[387,1236]),
  ([(14,false),(226,true),(18,true)],[437,444,14]),
  ([(226,true),(225,true),(224,true),(49,false),(51,false),(20,false)],[389,388,1355,391,587,584,452,1542,13,399,416,508,14,12,1392,1286,1282,1283,1285,1]),
  ([(17,false),(225,true),(224,true),(49,false),(51,false),(20,false)],[389,388,1355,391,587,452,444,445,13,416,12,1286,1282,1283,1287,1285,1]),
  ([(13,false),(231,true),(44,true),(42,true),(49,false),(43,true)],[570,399,436,938,19]),
  ([(231,true),(44,true),(42,true),(225,true),(49,false),(43,true),(15,true)],[389,570,1545,13,554,646,19]),
  ([(28,true),(29,true),(31,true),(25,true),(23,true),(30,true),(27,true),(26,true),(229,true),(13,false),(22,true)],[652,17]),
  ([(226,true),(225,true),(238,false),(105,false),(49,false),(51,false),(20,false),(228,false)],[389,1355,391,632,1415,872,470,25,587,584,1542,1543,13,135,399,1288,666,515,734,702,705,454,658,14,489,614,1262,1547,649,1306,651,1304,1485,698,1282,1]),
  ([(17,true),(229,true),(226,true),(224,true),(22,true),(49,false),(51,false),(20,false)],[388,1355,391,450,584,452,1409,14,939,435,521,1084,1075,1076,1206,12,992,993,1484,418,1286,700,909,975,976,17,3,1485])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  ([(8,false),(17,false),(230,true),(49,false),(51,false),(20,false)],[1454,1355,391,880,615,1244,616,593,924,1170,509,1286,1282,1283,1287,1,1485,1261,1514,18]),
  ([(225,false),(22,true),(49,false),(51,false),(20,false),(228,false),(242,false),(243,false)],[1454,388,924,1415,872,470,25,1170,452,249,68,183,244,1549,445,880,593,616,615,1244,1550,12,416,525,931,620,18]),
  ([(224,true),(225,true),(49,false),(51,false),(20,false),(228,false),(243,false)],[1415,872,470,25,739,587,1543,1544,338,1409,939,1546]),
  ([(105,false),(49,false),(51,false),(20,false),(228,false),(242,false),(243,false)],[389,1415,872,470,25,587,584,632,1551,1552,95,140,1542,13,399,666,515,734,702,705,454,658,14,489,614,880,1550,619,137,1547]),
  ([(49,false),(51,false),(20,false),(228,false),(242,false),(243,false)],[1415,872,470,25,1296,1434,1425,1553,28,264,150,1552]),
  ([(51,false),(20,false),(228,false),(242,false),(243,false)],[389,1415,874,872,621,587,584,450,461,470,1170,25,1554,20,265,344,379,1542,13,399,419,673,683,495,501,682,14,618,18]),
  ([(20,false),(228,false),(242,false),(243,false)],[1470,389,451,584,587,621,872,873,874,1413,1414,1415,1254,1555,21,386,25,1332,816,826,1171,24,260,342,1542,13,399,419,436,1288,673,683,861,1411,14,666,618,1401,442,1363,20,939,377,380,18,19,486]),
  ([(80,false),(17,false),(77,true),(75,true),(236,true)],[1470,1451,816,817,24]),
  ([(79,false),(73,true),(77,true),(75,true),(236,true)],[1470,866,1240,24]),
  ([(17,false),(46,true),(75,true),(237,true),(236,true)],[1470,1473,1451,1557,1558,25,477,1507,24,1494]),
  ([(18,true),(17,true),(226,true),(225,true)],[389,1542,14,399,547,13]),
  ([(18,false),(237,true)],[1258,1269,1277,25]),
  ([(232,false),(49,true),(225,true),(228,false),(242,false),(243,false)],[390,389,1556,15,375,376,284,1561,1542,1560,449,458,1559,13,1254,1489,466,1353,1507,25]),
  ([(79,false),(46,true),(232,true),(49,true)],[466,1333,20]),
  ([(21,false),(46,true),(232,true),(49,true)],[1319,1489,20,1248]),
  ([(17,false),(237,true),(232,true),(49,true),(225,true)],[389,444,449,458,13,1563,1564,1507,25,1332,1353,20]),
  ([(226,false),(232,true),(49,true),(51,true),(225,true),(227,false),(228,false),(242,false)],[389,272,277,290,295,21,462,463,1000,1001,1150,1179,1180,20,1440,1255,647,732,733,1318,1104,1159,1450,13,673,399,419,436,669,683,1316,1456,19,18,527,1324,1325,727,23]),
  ([(18,false),(51,true),(228,false),(242,false),(243,false)],[474,1561,21,386]),
  ([(49,true),(51,true),(225,true),(228,false),(242,false),(243,false)],[390,1567,1556,15,1562,1566,1560,458,1565,386,21,462,463,20]),
  ([(50,false),(13,false),(17,false),(49,false),(227,false),(228,false),(242,false)],[1470,388,1355,391,666,1245,416,784,445,610,605,1519,1520,1265,24,113,12,1283,1392,1285,1375,885,6]),
  ([(17,false),(51,true),(225,true),(228,false),(242,false),(243,false)],[390,389,388,1355,391,1568,392,1556,15,444,445,449,784,13,416,666,614,1569,21,386,362,105,1559,12,1254,1283,1392,1285,1261,1314,885,2,728]),
  ([(51,true),(225,true),(228,false),(242,false),(243,false)],[390,1470,1556,15,1567,1568,605,610,1570,1560,290,297,21,462,1519,1520,1254,24]),
  ([(49,false),(17,true),(51,false),(225,true),(227,false),(228,false),(242,false)],[1470,470,469,605,610,1475,1507,25,299,367,1560,473,1268,569,24,1254]),
  ([(75,false),(49,true),(17,true),(80,true),(79,true),(225,true),(227,false),(228,false),(242,false)],[1254,1489,569,1507,1560,25,299]),
  ([(17,true),(225,true),(228,false),(242,false),(243,false)],[390,1571,470,469,461,1556,15,1572,1562,1573,1248,20,1255,860,1450,1560,1512,299,1472,25,1507]),
  ([(225,true),(228,false),(242,false),(243,false)],[389,1556,1571,461,1574,444,449,458,668,13,1263,666,1562,20]),
  ([(17,false),(236,true),(237,true),(233,true)],[458,1559,1254,462,668,21]),
  ([(46,true),(76,true),(50,false),(236,true),(232,true)],[1470,462,1254,463,1473,20,605,1519,24])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  ([(50,false),(16,false),(236,true),(237,true),(232,true),(231,true)],[400,476,1000,1001,1438,25,816,1577,1255,732,733,1450,19,1512,1468]),
  ([(228,false),(242,false),(243,false)],[390,1556,15,1575,198,204,207,211,210,176,1561,1576,14,1578,21,469,470,1511,25,468,1507]),
  ([(127,false),(46,false)],[1450,1255]),
  ([(51,false),(232,true),(21,false)],[1472,1475,1512,1564,1580]),
  ([(46,false),(128,true),(231,true),(226,true),(18,true)],[458,732,733,1002,1003,14,400,1468,19]),
  ([(16,false),(47,false),(49,false),(229,true),(127,true),(224,true),(240,true),(230,true),(21,false)],[1470,388,1093,1092,1091,603,924,1455,1447,1362,395,435,521,633,1256,1075,1076,12,909,418,420,509,680,700,28,542,1458,639,17,18,429]),
  ([(8,false),(37,true),(34,true),(44,false),(36,true),(35,true),(39,true),(230,true)],[532,509,1517,18,1244]),
  ([(34,true),(44,false),(17,false),(36,true),(35,true),(39,true),(224,true),(230,true),(11,true)],[388,532,445,618,1584,12,525,918,18]),
  ([(225,false),(242,false),(243,false)],[390,1470,388,1579,16,1455,477,398,15,1447,1362,447,397,395,225,237,239,58,176,1581,21,1058,238,216,231,1512,1582,1473,1494,1564,570,582,605,924,602,603,1091,24,1254,1583,14,938,443,445,19,1585,931,614,12,542,680,28]),
  ([(44,false),(17,false),(242,false),(243,false)],[390,389,388,1355,391,1586,1579,16,396,444,13,1288,416,445,398,15,447,395,448,21,132,12,1392,496,885,1306,1391,1485,618,2,1246,1359,499,1254]),
  ([(17,false),(242,false),(243,false)],[390,389,1586,1579,16,398,15,396,444,458,13,1587,1262,666,1564,1489,375,376,1559]),
  ([(13,false),(34,true),(44,true),(232,true),(231,true),(21,false)],[436,666,1564,732,733,1002,1003,19]),
  ([(49,false),(44,true),(231,true),(225,true),(21,false)],[396,582,602,1546]),
  ([(44,true),(232,true),(231,true),(225,true),(21,false)],[389,396,1590,1564,647,1104,13,1589]),
  ([(46,false),(71,true),(67,true),(36,true),(35,true),(39,true),(38,true),(69,true),(64,true),(235,true),(230,true),(225,true),(21,false)],[389,1320,396,1255,647,1318,1104,1317,13,419,683,1316,18,23,727]),
  ([(14,false),(47,false),(71,true),(67,true),(69,true),(64,true),(235,true),(68,true)],[1270,1278,1237,479,851,23]),
  ([(242,false),(243,false)],[389,1470,390,1579,16,396,397,398,447,1320,1455,15,477,1586,1588,1560,318,325,1581,21,1058,308,327,329,1512,1591,488,527,532,555,740,741,1468,540,1456,1592,1473,1494,1564,605,24,1254,1593,13,1449,1360]),
  ([(13,false),(225,true),(226,false),(44,false),(21,false),(227,false),(243,false)],[388,1470,1355,391,1455,540,741,740,555,532,527,488,477,1320,447,395,399,416,508,1288,648,1456,21,88,322,309,328,330,12,1592,496,1143,1473,1494,1564,1306,1391,1485,1304,605,666,877,878,24,1246,1021,23,1254,728,1445,2]),
  ([(14,false),(226,false),(44,false),(21,false),(227,false),(243,false)],[1455,540,741,740,555,532,527,488,1320,447,437,531,538,1270,1278,645,647,1237,552,1456,479,1512,1472,21,322,309,328,1564,18,23,644,1496]),
  ([(225,true),(226,false),(44,false),(21,false),(227,false),(243,false)],[389,1596,396,1595,13]),
  ([(226,false),(44,false),(21,false),(227,false),(243,false)],[388,1082,1447,1362,447,395,1597,175,35,21,1472,1581,1085,1181,1073,169,12,28,680]),
  ([(51,false),(226,true),(42,true),(21,false)],[397,880,14,468,1511]),
  ([(232,false),(224,true),(225,false),(17,false),(233,false),(44,false),(21,false),(227,false)],[1470,388,458,1494,1451,1334,445,741,740,555,1455,477,1447,1362,395,232,234,218,24,1585,1489,931,614,12,680,542,28]),
  ([(8,false),(75,false),(224,true),(225,false),(17,false),(233,false),(44,false),(21,false),(227,false)],[1355,391,1454,1308,1254,1342,1347,544,458,1600,1564,1455,507,1488,719,1290,1264,1341,1340,741,740,555,1447,1362,395,1403,680,713,1517,1143,1283,687,1392,714,1358,1359,915,1459,2,1485,699,1261,1585,220,223,224,28,1338,1348,497,26,22,1466]),
  ([(52,false),(229,true),(28,true),(24,true),(23,true),(22,true),(17,false),(26,true),(27,true),(31,true),(30,true)],[490,506,17]),
  ([(75,false),(224,true),(225,false),(17,false),(233,false),(14,true),(44,false),(21,false),(227,false)],[388,1281,1454,458,1600,1564,1455,507,1264,445,1082,1081,1079,741,740,564,555,395,544,1601,12,522,524,525,529,530,1272,1280,1467,931,1160,1086,1464,1502,1585,220,212,1602,22,492,505,17]),
  ([(225,false),(44,false),(21,false),(227,false),(243,false)],[1470,397,1598,1455,540,1439,1599,1058,1512,1468,14,458,1494,1451,1334,447,21,1542,741,740,555,477,395,57,1600,1564,1603,24,221,1585,614,1246,620,499]),
  ([(8,false),(47,false),(60,false),(49,false),(17,false),(44,false),(21,false)],[1355,391,1283,1392,1358,1359,699,2])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  ([(23,false),(118,true),(47,false),(120,true),(72,false),(44,false),(21,false),(242,true)],[793,1349,1350,30]),
  ([(22,false),(240,true),(49,false),(17,false),(44,false),(21,false)],[1447,1362,1476,1167,28]),
  ([(49,false),(44,false),(21,false),(227,false),(243,false)],[389,388,397,1598,1542,396,1604,13,794,416,1455,540,1439,1599,1058,1512,1468,14,1308,445,447,21,1082,1081,1079,564,395,1594,457,666,454,1245,1246,499,1254,1605,12,651,131,121,652,1607,17,1351,1606]),
  ([(44,false),(21,false),(227,false),(243,false)],[389,1470,1455,477,447,397,396,395,555,740,741,540,1439,1598,1542,1599,21,1058,1512,1468,14,458,1334,1451,1494,1604,13,1608,1564,1489,501,127,24,1585,370]),
  ([(35,false),(25,true),(29,true),(30,true),(229,true),(28,true),(22,true),(23,true),(13,false),(31,true)],[422,428,1547]),
  ([(36,false),(25,true),(29,true),(30,true),(229,true),(28,true),(8,false),(13,false),(31,true)],[420,418,421,426,1547]),
  ([(233,false),(8,false),(34,true),(13,false),(17,false),(21,false),(227,false)],[1470,618,1391,680,420,418,1451,1455,477,458,1494,1334,666,1489,24,1564,683,419,1402,1447,1362,372,370,369,28,1294,1361,673,700,686,1610,1611,18,484,427,1547]),
  ([(101,true),(94,true),(95,true),(99,true),(96,true),(98,true),(100,true),(239,true),(21,false)],[1461,27]),
  ([(8,false),(239,true),(34,true),(13,false),(17,false),(21,false),(227,false)],[1355,391,1455,447,1293,678,1612,21,1472,880,1512,856,1448,1292,703,701,1299,1384,1291,1613,1298,1301,4]),
  ([(13,false),(17,false),(21,false),(227,false),(243,false)],[1470,388,458,1494,1451,1402,1334,445,1609,1455,477,1447,1362,447,395,416,1262,666,1564,1489,24,374,1614,12,127,128,117,21,1472,515,734,1013,1073,1487,1512,28,652,685,612,705,686,17]),
  ([(236,false),(232,false),(13,true),(17,false),(21,false),(227,false)],[389,1454,388,444,396,13,445,1447,1362,447,395,232,48,236,219,21,1170,1472,670,880,503,1253,1073,1512,593,1246,28,905,680,12,525,918,18]),
  ([(232,false),(13,true),(17,false),(44,true),(21,false),(227,false)],[389,1470,444,396,13,458,1494,1451,1334,443,442,1455,477,447,1616,24,1254,545,546,596,668,19,21,226]),
  ([(54,false),(28,true),(30,true),(24,true),(23,true),(22,true),(229,true),(26,true),(27,true),(17,false)],[1402,492,505,17]),
  ([(9,false),(75,false),(229,true),(234,true),(127,true),(49,false),(17,false),(21,false)],[1281,1454,544,1093,1092,1455,507,1402,1264,444,522,524,525,529,530,1280,1467,1238,1160,1086,1464,1602,1618,22,1493,686,17]),
  ([(17,false),(21,false),(227,false),(243,false)],[389,1470,388,1609,1455,477,447,396,395,442,443,444,445,458,1334,1402,1451,1494,1615,13,1617,1581,1564,21,1058,570,582,602,1092,1093,620,57,19,371,227,368,24,1619,12,418,420,895,909,536,1391,700,17]),
  ([(25,false),(8,false),(232,true),(21,false)],[455,536,1564]),
  ([(27,false),(33,true),(37,true),(32,true),(230,true)],[421,422,484,485,513,18]),
  ([(35,false),(232,true),(21,false)],[1319,598,603,1190,20]),
  ([(36,false),(232,true),(16,false),(21,false)],[636,1091,1564]),
  ([(39,false),(232,true),(21,false)],[1319,597,924,1159,20]),
  ([(34,false),(232,true),(16,false),(21,false)],[637,1104,1564]),
  ([(231,false),(233,false),(21,false),(227,false),(243,false)],[388,1620,1609,1455,1447,1362,397,395,317,368,1560,14,57,226,230,217,435,521,1077,12,418,420,509,680,909,700,28,542,1458,639,1621,1622,1623,1624,1625,1626,18,429,510,17,1095]),
  ([(232,true),(38,false),(37,true),(29,true),(24,true),(46,true),(8,false),(16,false),(225,false),(233,false),(21,false),(227,false)],[1454,1095,894,513,510,429,639,1463,1391,509,1464,1403,420,418,1251,482,478,1455,1621,1564,17,1084,1471,1474,1235,215,640,859,935,22]),
  ([(38,false),(37,true),(46,true),(8,false),(16,false),(225,false),(231,true),(233,false),(44,true),(21,false),(227,false)],[1470,1391,1494,1473,1077,700,909,420,418,400,1455,477,429,510,513,1095,903,1628,232,214,17,731,539,24,1321,1322,19]),
  ([(25,false),(230,true),(34,true),(38,true),(33,true),(37,true),(8,false),(21,false)],[509,423,424,857,18]),
  ([(35,false),(43,true),(45,true),(40,true),(231,true),(44,true)],[593,959,19]),
  ([(36,false),(43,true),(45,true),(40,true),(231,true),(44,true),(21,false)],[592,600,19]),
  ([(43,true),(45,true),(230,true),(34,true),(38,true),(33,true),(37,true),(32,true),(40,true),(231,true),(44,true),(21,false)],[1631,1632,18,512,590,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  ([(232,false),(34,true),(38,true),(37,true),(74,true),(77,true),(8,false),(16,false),(225,false),(231,true),(233,false),(44,true),(21,false),(227,false)],[1470,639,509,400,1455,477,232,218,1630,869,1633,545,1482,24]),
  ([(34,true),(37,true),(46,true),(8,false),(16,false),(225,false),(231,true),(233,false),(44,true),(21,false),(227,false)],[1454,1629,639,1463,1391,509,1464,1494,1473,1077,700,909,1403,420,418,1251,482,478,1455,1634,1623,1624,1625,1621,1564,18,1092,1093,1084,1471,1474,1076,1235,220,212,640,859,935,17,22,911]),
  ([(34,false),(8,false),(40,true),(231,true),(44,true),(21,false)],[1245,487,601,1078,1385,903,19]),
  ([(225,false),(233,false),(21,false),(227,false),(243,false)],[388,1355,391,1627,1620,1609,397,395,175,57,14,400,435,521,1252,12,1582,1636,1635,634,1065,1514,561,1083,903,1485,869,19,1259,1484,1483,978,8,975]),
  ([(233,false),(21,false),(227,false),(243,false)],[1620,1609,397,1627,1637,1560,1591,322]),
  ([(21,false),(227,false),(243,false)],[1470,389,388,395,396,397,447,1362,1447,1455,477,1609,1620,1638,21,739,1472,1475,1581,1073,1512,1252,1489,1580,14,1473,1494,324,83,313,24,1321,1323,1322,553,19,436,960,1105,13,12,169,680,28]),
  ([(49,true),(46,true),(16,false),(237,true),(232,true),(81,true)],[1563,25,1332,475,20,1260]),
  ([(50,false),(27,true),(35,true),(26,true),(31,true),(25,true),(34,true),(39,true),(29,true),(24,true),(8,false),(16,false),(237,true),(230,true),(232,true),(225,false),(231,true),(81,true),(228,false),(227,false),(242,true)],[509,420,418,476,1180,1578,25,185,810,811,1373,1374,30,1372,1198,1514,17,18,429]),
  ([(51,false),(237,true),(81,true)],[469,470,25]),
  ([(16,false),(50,false),(224,true),(237,true),(230,true),(226,true),(232,true),(225,false),(44,true),(231,true),(81,true),(228,false),(227,false),(242,true)],[388,1179,1561,435,521,1162,1252,1077,12,1582,909,700,1163,1640,924,637,1075,1076,1204,1641]),
  ([(225,false),(44,true),(231,true),(233,true),(227,false),(243,false)],[1639,1507,16,1594,204,161,192,211,42,1561,1642,21,462,463,1000,1001,1643,14,442,443,458,19,20,570]),
  ([(17,false),(237,true),(49,true),(225,true),(233,true),(227,false),(243,false)],[1639,16,1565,1576,358]),
  ([(46,false),(50,false),(225,true),(44,true),(231,true)],[389,1150,1001,1000,647,732,733,13,19,436]),
  ([(50,false),(44,true),(231,true),(233,true),(227,false),(243,false)],[1644,1639,16,462,463,474,1000,1001,1150,1546,1646,20,285,358,359,1560,1576]),
  ([(47,false),(15,true),(51,false),(225,true)],[389,1470,1087,13,862,1314]),
  ([(15,true),(42,true),(49,true),(232,true),(51,false),(225,true),(44,true),(231,true)],[389,739,461,1648,20,647,732,733,13,19,436]),
  ([(15,false),(49,true),(232,true),(48,true)],[1153,1154,20]),
  ([(49,true),(232,true),(51,false),(225,true),(44,true),(231,true)],[461,1650,1648,1649,20,1003]),
  ([(13,false),(20,true),(49,false),(51,false)],[1263,666]),
  ([(15,true),(13,true),(49,false),(51,false),(225,true),(44,true),(231,true)],[389,739,1546,13,1196]),
  ([(44,true),(231,true),(233,true),(227,false),(243,false)],[1639,1507,16,1644,1647,21,739,1642,116,359,1651,570,1552,1652,1653,1178,1183,1225,19]),
  ([(15,false),(49,false),(44,false),(233,true),(227,false),(243,false)],[1470,1454,610,605,555,532,527,488,1639,1507,16,449,520,547,1150,1154,1177,1178,1184,1201,1531,14,1456,21,1254,1440,1441,1463,298,1170,1642,1156,1226,24,333,292,294,1464,1094,18,504,1155,1539,1538,1537,1536,1535,1540,22,480,859,23]),
  ([(8,false),(68,false),(76,false),(51,false),(49,false),(44,false)],[1143,1541]),
  ([(76,false),(14,false),(71,true),(224,true),(237,false),(51,false),(49,false),(44,false),(228,false),(227,false)],[388,1270,494,479,930,1237,1278,535,519,527,488,1268,1542,294,23,1656,12,1272,1526]),
  ([(9,false),(37,false),(18,false),(14,false),(49,false),(44,false)],[1275,644,1272,1276,1271,1273,1274,11]),
  ([(51,false),(15,true),(49,false),(225,true),(44,false),(227,false),(243,false)],[389,1470,388,610,605,1639,1507,16,1126,1642,1648,1512,116,1254,1468,1552,1456,1652,13,444,519,535,1158,1657,24,298,1560,550,1658,12,937,1514]),
  ([(236,false),(50,false),(15,true),(49,false),(225,true),(227,false),(243,false)],[389,388,1355,391,474,1639,16,298,114,1560,1542,445,784,13,416,1288,666,12,614,1261,1392,1285,1375,1283,1304,6]),
  ([(49,false),(225,true),(44,false),(233,true),(227,false),(243,false)],[1470,605,610,1655,1659,21,462,1519,1520,1254,1660,24])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  ([(232,false),(18,true),(49,true),(225,true),(233,true),(227,false),(243,false)],[1639,16,285,359,1560,1645]),
  ([(46,false),(50,false),(225,true),(44,false),(227,false),(243,false)],[389,388,1001,1440,1150,476,474,527,488,1639,1507,16,1594,458,647,1318,1152,1560,13,76,399,416,1004,1316,1456,12,1143,496,1533,1534,1437,23,294,25,810,811,1373,1374,1372,30]),
  ([(50,false),(225,true),(44,false),(233,true),(227,false),(243,false)],[1661,462,463,474,1662,1663,20]),
  ([(225,true),(231,true),(233,true),(227,false),(243,false)],[389,388,1355,391,1654,555,532,1639,1507,16,1661,1664,21,461,1170,1126,1642,1512,116,359,1650,1648,20,647,860,1104,1152,1190,1582,13,333,416,419,1288,683,1004,18,12,496,1306,1442,1485,1443,1304,7]),
  ([(46,false),(18,true),(226,true),(231,true)],[1580,1582,1512]),
  ([(17,false),(49,false),(50,false),(224,true),(230,true),(44,false)],[388,1355,391,1180,1179,555,445,1308,784,1585,931,614,12,620,716,1392,1285,1375,885,6]),
  ([(231,true),(233,true),(227,false),(243,false)],[388,1639,1507,16,1654,555,1665,204,161,192,211,42,1561,1642,21,462,463,1179,1180,1666,20,1667,14,435,521,1162,1468,637,12,1253,1584]),
  ([(233,true),(227,false),(243,false)],[1639,1507,16,1668,278,198,353,1561,1642,1560,21,449,1576,1645,1660]),
  ([(47,false),(13,false),(17,false),(237,true),(81,true)],[466,1353,25]),
  ([(79,false),(28,false),(159,false),(240,true)],[1381,1382,1383,814,28]),
  ([(227,false),(243,false)],[389,388,1594,1639,16,1507,1669,291,365,366,106,207,1561,1542,1560,445,449,458,784,13,416,12,1670,1254,1559,358,1565,666,1285,1261,1671,25,810,811,1373,1374,1372,30]),
  ([(237,true),(17,false),(233,false),(243,false)],[390,389,444,443,442,1672,15,621,1254,398,16,1415,874,872,587,25,1559,826,1171,1335,1363,1024,260,939,853,13,1262,419,683,673,1309,666,1565,377,380,18,19,486]),
  ([(48,false),(8,false),(13,false),(231,true),(17,false),(243,false)],[390,1355,391,1672,15,943,443,1594,581,1364,839,876,845,861,1631,849,1300,997,836,30,837,838,840,4]),
  ([(17,false),(233,false),(243,false)],[390,389,388,1355,391,1672,15,398,16,874,621,587,452,444,445,1673,263,148,382,384,13,416,12,1392,885,1674,20,1285,1283,1282,1]),
  ([(49,false),(13,false),(231,true),(17,true),(20,false)],[582,1409,939,1545]),
  ([(13,false),(232,true),(231,true),(224,true),(17,true),(20,false)],[388,874,621,452,416,436,508,12,1676,20,581,798,839,939,861,1631,944,869]),
  ([(48,false),(14,false),(231,true),(20,false)],[646,554,581,875,1176,19,939]),
  ([(237,false),(233,false),(243,false)],[390,389,1675,1672,15,398,16,874,621,587,263,148,382,384,1677,13,554,646,1678,20,570,582,1409,19,939]),
  ([(233,false),(243,false)],[390,1470,389,1672,15,621,1254,398,16,1415,1414,1413,874,873,872,587,584,1675,1679,25,1332,816,24,260,1560,339,92,335,1677,20,13,570,582,1409,554,646,19,939]),
  ([(44,false),(49,false),(13,true),(243,false)],[390,389,924,1672,15,1415,451,1680,21,1642,1170,398,16,587,452,625,939,946,1409,13,620,67,248,614,1585]),
  ([(225,false),(17,true),(49,false),(243,false)],[390,1672,15,1415,451,1680,21,1642,1296,398,16,1434,1425,183,67,264,245,1549,28,632]),
  ([(49,false),(13,true),(243,false)],[390,1672,15,1415,451,1680,21,1642,398,16,587,584,1681,941,880,1682,1560,1653,338]),
  ([(13,true),(243,false)],[390,389,1672,15,1415,451,1680,21,1642,739,461,398,16,874,621,587,1279,584,1683,20,256,13,437,554,1270,1278,646,1237,1542,946,1196,930,1456,479,494,929,334,341,19,23,543]),
  ([(42,true),(49,true),(243,false)],[390,1672,15,1415,451,1680,21,1642,398,16,621,874,461,20,256,1684,501,682,1126,673,861,683,419,1170,584,880,1309,1560,18,333]),
  ([(49,true),(243,false)],[390,388,1684,508,416,1672,15,1415,451,1680,21,1642,461,398,16,874,621,584,452,20,256,1685,941,1404,1560,91,12,496,726]),
  ([(105,false),(156,true),(225,true),(44,false),(243,false)],[1355,390,1684,1686,666,1245,1449,614,1672,15,451,1680,21,657,725,398,16,1415,1642,1552,94,1311,720,1290,656,1488,719,1341,1340,1548,654,653,26]),
  ([(28,true),(225,true),(44,false),(243,false)],[390,1355,1672,15,398,16,1686,451,1680,21,1552,1684,666,1245,1449,614,1310,1307,871,1020,867,658,454,1289,734,515,1415,1642,1296,1434,1425,1376,723,652,1313,1687,28,136,149,17,1386,611,624,27]),
  ([(28,false),(44,false),(243,false)],[390,1355,391,1684,1686,666,1245,1449,614,1308,1288,1672,15,650,1306,1485,651,1304,1445,1,825])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  ([(44,false),(243,false)],[390,388,1684,1686,666,1245,508,416,1672,15,1415,451,1680,21,1642,398,16,452,1449,614,1689,1514,1688,12,67]),
  ([(243,false)],[390,1672,15,398,451,584,1415,16,1680,21,739,1642,1684,1686,666,1690,941,1262,1545,1682,1560,338]),
  ([(20,false),(237,false),(228,false),(17,true),(49,false),(224,false),(225,true),(13,false)],[584,1676,1560,89]),
  ([(237,false),(228,false),(34,false),(224,false),(225,true),(44,true),(13,false)],[390,501,582,1262,1184,1692,15,1263,104,99,21,1546,1001]),
  ([(20,true),(228,false),(34,false),(224,false),(225,true),(44,true),(13,false)],[390,1262,1693,1561,1560,501,582,1184,15,1263,72,70,21,1546,1001]),
  ([(228,false),(34,false),(13,false),(224,false),(225,true),(44,true)],[1693,1694,872,1415,1411,25]),
  ([(34,false),(224,false),(225,true),(44,true),(13,false)],[390,501,1262,1695,16,397,398,447,1590,1475,1560,15,21,80]),
  ([(233,false),(231,false),(21,false),(49,true),(224,false),(225,true)],[390,398,15,397,124,122,80,1565,1560]),
  ([(231,false),(21,false),(28,true),(49,true),(8,true),(225,true),(13,false)],[388,390,398,15,1447,1362,447,397,1004,508,416,12,1697,21,1472,1581,515,734,1013,1073,1512,123,79,701,685,1560,510,686,1576,128,117,28,612,705,1547]),
  ([(17,false),(29,true),(51,false),(232,false),(75,true),(21,false),(28,true),(224,false),(13,false)],[390,1470,1472,1512,701,510,1580,1494,1473,1073,1013,734,515,1455,477,398,15,1447,1362,1451,686,24,128,117,28,612,705,1547]),
  ([(51,false),(21,false),(28,true),(8,true),(225,true),(44,true),(13,false)],[390,388,1470,1004,508,416,12,1696,666,1698,1589,1455,477,398,15,1489,397,436,739,1472,1512,1580,685,1473,1494,1699,1560,82,24,1321,1323,1322,19]),
  ([(21,false),(28,true),(8,true),(225,true),(44,true),(13,false)],[388,390,1004,508,416,12,1696,666,397,398,447,1489,15,1698,1589,1700,21,81,126,125,1560,1666,1559]),
  ([(232,false),(17,false),(227,false),(228,false),(224,false)],[101,102,100,1576]),
  ([(17,false),(227,false),(51,true),(228,false),(49,true),(224,false),(225,true)],[458,1702,1565,104,21,462,463,20]),
  ([(18,false),(227,false),(51,true),(228,false),(224,false)],[474,1561,21,104]),
  ([(227,false),(51,true),(231,true),(228,false),(49,true),(224,false),(225,true),(44,true)],[1703,1704,1560,71,72,21,462,463,1646,20]),
  ([(226,false),(233,false),(46,true),(79,true),(47,true),(21,true),(49,true),(224,false)],[1507,16,90,93,20,25,1332]),
  ([(23,false),(35,false),(95,true),(239,true),(17,false),(20,false),(13,false)],[1355,861,1297,979,1376,723,827,828,1378,1379,27]),
  ([(232,true),(17,false),(233,false),(20,false),(228,false),(28,true),(49,true),(8,true),(37,true),(225,true),(13,false)],[388,1355,1402,874,1376,723,621,1004,508,416,12,683,419,1565,20,139,146,134,1366,829,839,1622,456,861,1297,685,979,686,1707,1547,955,953,954,956,27]),
  ([(51,true),(231,true),(28,true),(8,true),(37,true),(225,true),(44,true),(13,false)],[388,390,1701,16,1004,508,416,12,1696,666,1705,15,451,584,621,872,874,21,1254,1706,1560,1708,144,143,1559]),
  ([(231,true),(28,true),(8,true),(37,true),(225,true),(44,true),(13,false)],[388,390,1701,1507,16,1004,508,416,12,1696,666,683,419,1709,1170,1126,1642,495,1651,673,138,102,18,15,682]),
  ([(237,false),(231,false),(228,false),(224,false),(225,true),(44,true)],[390,99,142,89,15,451,584,941,21,1560,880]),
  ([(20,false),(237,true),(231,false),(81,true),(228,false),(224,false)],[1470,1642,451,621,872,873,1413,1414,21,1254,25,141,816,24]),
  ([(28,true),(8,true),(37,true),(225,true),(44,true),(13,false)],[388,390,1004,508,416,12,1696,666,1701,16,1507,1710,1711,1561,1642,1712,15,70,1703,1560]),
  ([(51,true),(227,false),(18,true),(228,false),(49,true),(224,false),(225,true),(44,true)],[1705,1703,70,1560]),
  ([(51,false),(237,true),(128,true)],[1472,1642,1507]),
  ([(237,true),(228,false),(128,true),(224,false),(225,true),(44,true),(13,false)],[390,1470,1297,1696,666,1561,1715,1714,15,451,621,872,873,874,1413,1414,1415,861,21,1254,25,839,816,20,24,143]),
  ([(51,true),(237,false),(228,false),(127,true),(224,false),(225,true),(44,true),(13,false)],[390,1711,1696,666,1705,15,451,621,874,861,21,839,144,20])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  ([(228,false),(8,true),(37,true),(225,true),(44,true),(13,false)],[388,390,1713,1487,1297,1288,1306,1485,1185,1004,508,416,12,1696,666,683,419,1716,1711,1717,1170,495,1651,102,138,15,18,682]),
  ([(8,true),(37,true),(225,true),(44,true),(13,false)],[388,390,1004,508,416,12,1696,666,1713,1487,1718,16,397,398,447,1489,1472,15,21,1697,1589,81,126,125,1666,1560,1559]),
  ([(226,true),(8,false),(13,false),(51,false),(225,true),(21,false)],[390,1470,1472,1073,1447,1362,680,28,398,1263,1512,1580,1494,1473,1475,1489,1581,1455,477,15,397,1599,1560,1322,1614,24,373]),
  ([(13,false),(44,true),(51,false),(225,true),(21,false)],[390,1470,1472,1512,1580,1494,1473,1475,1489,1073,1253,1581,739,1455,477,398,15,1447,1362,436,1719,680,28,1720,312,323,24,1321,1323,1322,19]),
  ([(44,true),(51,false),(225,true),(21,false)],[390,389,1470,1472,1512,1580,1494,1473,1475,1489,1581,739,1455,477,398,15,397,396,1721,1617,13,1560,554,646,553,1088,1196,24,19,311]),
  ([(51,false),(225,true),(21,false)],[389,396,1472,1512,1722,417,552,13]),
  ([(8,false),(37,false),(14,false),(44,false)],[541,1514]),
  ([(232,false),(14,false),(71,true),(44,false),(233,false),(224,true),(21,false)],[390,388,1270,479,397,1542,1237,645,1278,538,531,519,1455,540,1082,1081,1079,741,740,564,555,532,527,488,398,15,1320,395,301,304,319,18,23,407,1496,644,1724,12,522,524,530,528,549,17]),
  ([(37,false),(9,false),(49,false),(14,false),(71,true),(44,false),(233,false),(21,false)],[390,932,530,524,522,1270,479,397,1542,1237,1278,1455,540,1082,1081,1079,564,527,488,398,15,1447,1362,1320,644,1496,1113,23,326,302,28,1458,1175,17]),
  ([(230,false),(73,true),(14,false),(71,true),(67,true),(69,true),(64,true),(233,false),(21,false)],[390,1470,647,1494,1473,397,1542,1455,477,398,15,1320,305,306,1593,24,1254]),
  ([(14,false),(71,true),(44,false),(233,false),(224,true),(21,false)],[388,1455,540,741,740,555,532,527,488,395,519,531,538,645,647,1725,1564,605,1727,18,1724,1726,12]),
  ([(49,false),(8,false),(13,false),(44,false),(21,false)],[666,1245,1246,1449,499,1605,1254]),
  ([(44,false),(225,true),(224,true),(21,false)],[390,389,388,1723,1058,1512,447,21,398,15,1455,1447,1362,397,396,395,488,527,532,555,740,741,540,1468,1456,1728,13,416,508,12,1143,680,1446,28,1729,501,1612,1560,321,307,326,1564,1592]),
  ([(36,false),(45,true),(226,false),(49,true),(13,false),(44,true),(233,false),(21,false)],[390,436,398,15,511,750,1632,1564,310]),
  ([(39,false),(67,true),(226,false),(13,false),(44,true),(233,false),(21,false)],[390,1462,1439,436,398,15,512,762,1625,19,310]),
  ([(230,false),(226,false),(34,true),(13,false),(44,true),(233,false),(21,false)],[390,398,15,303,304,1589]),
  ([(67,true),(226,false),(49,true),(37,true),(38,true),(13,false),(44,true),(233,false),(21,false)],[390,501,1733,683,436,419,398,15,1462,1731,1732,18,743,1623,1631,310]),
  ([(49,true),(8,false),(13,false),(44,true),(225,true),(21,false)],[390,909,650,1514,1723,1058,673,683,419,447,21,398,15,397,501,1612,1560,1733,1630,1734,869,1436,1440,1731,18,590]),
  ([(13,false),(225,true),(224,true),(21,false)],[390,388,1730,447,1723,21,1058,398,15,1447,1362,397,395,416,508,12,418,420,909,680,700,650,1735,1092,1093,666,454,658,1590,1262,1560,316,300,28,17,1361]),
  ([(49,false),(14,false),(44,true),(225,true),(21,false)],[390,1470,647,1494,1473,437,1456,397,1542,645,538,531,447,1723,21,1455,477,398,15,1320,605,924,1590,602,603,1091,1516,315,314,303,1440,24,1254,1593,934,1495,18]),
  ([(37,false),(225,true),(224,true),(21,false)],[390,1470,389,388,396,1736,13,554,647,1473,1455,477,1730,1737,1489,1494,447,1723,21,397,1542,398,15,1564,320,24,1321,310,646,1322,19,301,519,395,407,557,568,730,1099,903,12,522,524,530,528,17,958]),
  ([(39,false),(66,true),(67,true),(235,true),(72,true),(71,true),(65,true),(70,true),(68,true)],[1405,1406,23]),
  ([(38,false),(225,true),(224,true),(21,false)],[390,1470,389,388,396,1736,13,554,647,1473,1455,477,1730,1737,1489,1494,447,1723,21,397,1542,398,15,1564,320,24,1321,310,646,1322,19,1453,1440,319,1270,479,437,1456,1237,1278,519,1320,395,934,1095,23,903,928,12]),
  ([(225,true),(224,true),(21,false)],[390,389,1470,388,1455,477,398,15,1320,447,397,396,395,1723,1058,21,1730,1736,13,437,519,531,538,554,1270,1278,645,646,647,1237,1542,1456,479,1473,1494,1737,1489,1564,310,301,304,319,320,24,1321,1322,1440,19,511,1453,1738,1622,1739,1740,18,428,431,903,12,522,524,530,928,528,1238,23,958,1407,17]),
  ([(43,false),(35,false),(225,false),(21,false)],[390,1470,1190,1494,1473,598,1254,1623,740,1455,477,398,15,447,397,739,743,21,1617,167,232,14,24,1482]),
  ([(233,false),(35,false),(225,false),(21,false)],[390,1742,598,1254,1623,1190,959,740,595,593,398,15,397,233,167,226,232,19,1559,400,14]),
  ([(35,false),(224,true),(21,false)],[390,388,1741,398,15,1447,1362,447,395,593,595,740,959,1623,1742,1743,21,1472,567,1599,1073,169,165,28,19,680,960,12]),
  ([(40,false),(38,true),(32,true),(230,true),(37,true),(36,true),(34,true),(35,true)],[599,921,18])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  ([(226,false),(51,false),(43,true),(34,true),(224,true),(21,false)],[390,1470,1472,1512,1580,1494,1473,1475,1489,1073,1253,1581,1170,1744,1741,1455,477,398,15,1447,1362,169,163,165,170,168,28,24,1457,1321,1323,1322,1302,696,697,695,30,1249,794,905,1745,19,555,1490,18]),
  ([(51,false),(43,true),(34,true),(224,true),(21,false)],[390,1470,388,1741,1455,477,398,15,397,395,1472,1475,1581,1512,1489,1580,1473,1494,1746,1599,460,1322,910,1439,14,24,1181,540,1617,235,416,1614,12]),
  ([(42,false),(74,true),(77,true),(236,true),(21,false)],[1470,1455,477,596,1322,1254,24]),
  ([(75,true),(44,true),(236,true),(231,true),(237,true),(226,true),(43,true),(21,false)],[1470,397,1666,1473,1494,1748,1440,1462,1455,477,1559,24,14,1323,400,19]),
  ([(44,true),(232,false),(226,true),(43,true),(34,true),(224,true),(21,false)],[390,1741,447,1747,21,398,15,232,226,218,214,234,233,1058,397,1749,1254,1489,1583,666,14,1617]),
  ([(232,false),(226,true),(43,true),(34,true),(224,true),(21,false)],[390,1747,1058,1512,447,21,1741,398,15,397,1750,1468,1600,14]),
  ([(44,false),(39,true),(226,true),(51,true),(34,true),(224,true),(21,false)],[390,397,1542,1058,1512,447,21,1744,1741,398,15,395,741,1468,14,458,1585,1603,221,222,1559]),
  ([(17,false),(226,true),(43,true),(34,true),(224,true),(21,false)],[390,388,1747,1751,1625,1752,447,21,1058,1741,398,15,395,442,443,445,458,1402,618,1564,570,1092,1093,602,19,229,227,213,228,1559,1619,12,418,420,909,700,536,1391,895,17]),
  ([(75,false),(29,true),(16,false),(44,true),(232,true),(233,false),(34,true),(224,true),(21,false)],[390,388,1355,391,395,521,435,12,909,509,1624,1625,1744,1741,398,15,1455,1254,635,1465,1257,1484,1483,978,975,8,1485,1514,639,1635,1628,217,18]),
  ([(226,true),(43,true),(34,true),(224,true),(21,false)],[390,388,1747,1058,1512,447,21,1744,1741,398,15,1455,1447,1362,397,395,1751,1625,1752,1753,14,435,521,1624,12,418,420,509,909,680,700,1621,1754,642,1084,1564,1255,1582,1205,1207,562,230,217,213,28,542,1458,639,17,18,429]),
  ([(16,false),(44,true),(43,true),(34,true),(224,true),(21,false)],[390,388,1741,398,15,447,1747,21,1755,174,166,167,1058,1455,1447,1362,395,400,435,521,12,680,700,1621,28,1754,869,542,642,19,1635,1003]),
  ([(46,false),(44,true),(240,true),(231,true),(229,true),(230,true),(127,true),(43,true),(224,true),(21,false)],[388,1455,1447,1362,395,732,733,1003,1152,19,523,599,606,960,1102,1103,12,418,420,509,1215,680,700,28,542,1458,1622,17]),
  ([(44,true),(43,true),(34,true),(224,true),(21,false)],[390,388,1741,398,15,447,1747,21,1755,174,166,162,164,173,167,1058,1744,1455,1447,1362,395,1756,1757,1473,1494,1564,1748,570,938,1091,19,548,960,1105,12,509,680,1745,28,542]),
  ([(8,false),(13,true),(36,true),(44,false),(39,true),(230,true),(34,true),(35,true)],[1144,1584,1514]),
  ([(10,false),(28,true),(29,true),(49,false),(26,true),(27,true),(31,true),(30,true),(229,true)],[563,996,945,1149,17]),
  ([(63,false),(47,false),(71,true),(67,true),(69,true),(64,true),(235,true),(68,true)],[479,933,1234,851,23]),
  ([(53,false),(37,false),(8,true),(49,false),(26,true),(27,true),(44,false),(229,true),(224,true),(11,true)],[388,407,1079,564,1467,12,1760,1498]),
  ([(28,false),(54,false),(37,false),(8,true),(49,false),(14,true),(44,false),(224,true),(11,true)],[388,1160,1503,12]),
  ([(54,false),(72,true),(70,true),(37,false),(8,true),(75,false),(49,false),(14,true),(71,true),(44,false),(229,true),(235,true),(224,true),(21,false)],[388,407,1455,540,1082,1081,1079,564,527,488,1320,395,505,1029,23,1097,1763,1760,12,522,524,17]),
  ([(230,false),(225,false),(34,true),(233,false),(44,false),(21,false)],[390,555,398,15,218,164,44,1581,1752]),
  ([(53,false),(229,true),(224,true),(232,true),(37,false),(8,true),(44,false),(21,false)],[388,1082,1081,395,1467,12,1762,1152,1564]),
  ([(54,false),(229,true),(235,true),(224,true),(236,true),(232,true),(71,true),(37,false),(8,true),(14,true),(44,false),(21,false)],[1470,1455,540,527,488,477,1320,609,1029,1515,23,1317,1022,1473,1564,605,1764,24]),
  ([(58,true),(59,true),(56,true),(62,true),(55,true),(60,true),(63,true),(234,true),(233,false),(44,false),(21,false)],[390,389,1454,1244,740,1245,1288,555,741,396,1270,13,1765,1759,532,398,15,397,1250,18,1247,504,618,1456,14,167,173,34,172,162,1766,1767,1497,22]),
  ([(58,false),(8,true),(225,false),(233,false),(44,false),(21,false)],[390,388,1082,1081,1079,564,398,15,1447,1362,397,395,491,1464,525,607,608,1100,1224,12,43,46,47,34,55,1666,1581,1564,1058,1512,1468,14,1607,17,1458,1169,28]),
  ([(28,false),(17,false),(49,false),(240,true),(44,false),(21,false)],[1447,1362,1458,1169,28]),
  ([(86,true),(85,true),(92,true),(87,true),(84,true),(90,true),(83,true),(89,true),(91,true),(238,true),(44,false),(21,false)],[1341,1340,1460,26]),
  ([(59,false),(8,true),(225,false),(233,false),(44,false),(21,false)],[390,1281,388,1470,1355,1082,1081,1079,564,1455,477,398,15,1447,1362,397,395,529,641,1463,561,1108,12,51,54,43,46,47,53,34,55,1666,1581,1473,1494,1564,1058,605,1289,1512,24,1468,1254,14,1354,1357,1290,1308,719,1488,1607,626,1347,1342,1770,17,1492,1491,28,1233,1348,1338,1771,1344,1345,1343,1346,27]),
  ([(23,false),(224,true),(44,false),(11,true)],[388,418,524,565,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  ([(10,false),(33,true),(32,true),(229,true),(230,true),(22,true),(28,true),(23,true),(26,true),(27,true),(31,true),(36,true),(35,true),(30,true),(39,true),(38,true)],[563,936,996,18,17,407]),
  ([(25,false),(9,false),(59,true),(58,true),(234,true),(235,true),(71,true),(233,false),(44,false),(21,false)],[1280,1272,1455,540,527,488,1320,1266,528,1174,1502,1248,1761,1768,544]),
  ([(8,true),(234,true),(229,true),(230,true),(235,true),(232,true),(71,true),(22,true),(28,true),(224,true),(233,false),(44,false),(21,false)],[388,395,1773,1741,1082,1081,1079,741,740,564,555,532,1769,1772,1250,1244,1774,12,530,1775,17,407,18,931,1104,1564]),
  ([(102,false),(17,true),(224,true),(233,false),(44,false),(21,false)],[390,1741,741,740,555,398,15,397,1458,1476,1073,1468,1456,14,167,172,164,162,171,1776,1143,496,1759,1104,1444,1564,1233]),
  ([(226,false),(233,false),(8,false),(224,true),(44,false),(21,false)],[390,680,1741,741,740,555,398,15,1455,1447,1362,395,164,174,28,1777,542,614,1585]),
  ([(233,false),(8,false),(224,true),(44,false),(21,false)],[390,1082,903,1741,1455,540,1439,398,15,397,1778,1542,1599,1755,1058,1246,1512,1468,14,1261,1603,1144,499]),
  ([(8,false),(224,true),(44,false),(21,false)],[390,1741,1455,540,1439,398,15,1447,1362,447,680,1779,21,1472,1581,1599,1073,169,28]),
  ([(51,false),(224,true),(44,false),(21,false)],[388,1780,1082,395,1085,1181,12]),
  ([(10,false),(224,true),(44,false),(21,false)],[390,1470,1780,1741,447,1781,21,1772,1244,1769,1250,1058,1512,1468,395,1773,1082,1081,1079,741,740,564,555,532,1455,477,398,15,397,445,936,1152,566,14,1765,18,1473,1494,167,173,162,171,1564,1774,605,1501,1499,1500,1504,24,1768,544]),
  ([(226,false),(224,true),(44,false),(21,false)],[390,388,395,1780,1782,12,1280,522,447,1781,21,1058,1512,1468,1456,1728,1741,1772,1244,1769,1250,741,740,555,532,398,15,167,172,164,162,171,1776,1160,1564,1255,1104,533,18,534,549,1505,1506,1768]),
  ([(224,true),(44,false),(21,false)],[390,388,555,398,15,447,397,395,1741,1780,1781,1058,21,1512,1468,1782,12,1783,1752,14,931,1104,1600,1564]),
  ([(226,false),(225,true),(233,false),(8,true),(44,false),(21,false)],[390,1470,389,1355,1723,1058,1512,1468,1456,1784,1455,540,1082,1081,1079,741,740,564,555,532,527,488,477,398,15,1320,396,87,78,81,85,84,86,77,1592,1564,1473,1494,605,1289,24,1254,1354,1357,1593,13,666,446,1360,1449,1020,651,457,614,1310,1607,652,17,1066,1613,1330]),
  ([(23,false),(49,false),(13,false),(17,false),(233,false),(44,false),(21,false)],[390,1355,666,1246,499,1254,614,1310,1019,1018,1245,1020,1289,794,1288,1308,1784,398,15,793,1349,1350,1351,1330,1165,1066,30,27,130]),
  ([(22,false),(92,true),(47,false),(90,true),(49,false),(17,false),(233,false),(44,false),(21,false)],[390,1355,1308,1342,1488,719,1290,1784,1341,1340,398,15,779,1352,781,782,1607,26,129]),
  ([(85,false),(240,true),(47,false),(72,false),(44,false),(21,false)],[1447,1362,1337,1338,28]),
  ([(86,false),(239,true),(47,false),(100,true),(96,true),(95,true),(99,true),(94,true),(72,false),(44,false),(21,false)],[1345,1346,1613]),
  ([(49,false),(13,false),(17,false),(233,false),(44,false),(21,false)],[390,1355,1488,719,1308,1290,1784,1082,1081,1079,564,398,15,1289,1729,666,454,457,1786,651,1245,1246,614,652,1020,499,1018,1019,720,1310,1313,1254,725,1342,1787,17,118,119,120,1788,1789,1771,1312,1339,1613]),
  ([(226,true),(225,true),(233,false),(44,false),(21,false)],[390,389,1470,1784,1455,477,398,15,397,396,1542,1560,13,458,1334,1451,1494,1790,1489,1564,24,125]),
  ([(225,true),(233,false),(44,false),(21,false)],[390,389,1784,1455,540,741,740,555,532,527,488,398,15,396,1723,1058,1512,1468,1456,1791,78,81,84,1785,1592,1564,1729,1759,13,531]),
  ([(233,false),(44,false),(21,false)],[390,1784,741,740,555,532,398,15,397,1792,46,47,34,44,1666,1581,1564,1058,1512,1468,14,1790,620,614,1759,1769,1772,1250,1244,18]),
  ([(44,false),(21,false)],[390,398,15,1455,447,540,1439,1784,1793,21,1581,1723,1599,33]),
  ([(51,false),(224,false),(21,false)],[390,1794,398,15,739,1475,1581,1723,1489,49,33,45,48,1749]),
  ([(16,true),(49,false),(226,true),(231,true),(21,false)],[602,582,570,1794,397,14,938,443,19]),
  ([(102,false),(32,false),(31,true),(25,true),(26,true),(27,true),(229,true),(21,false)],[1203,608,594,433,1458,1476,17]),
  ([(32,false),(31,true),(25,true),(16,false),(26,true),(27,true),(240,true),(229,true),(21,false)],[1447,1362,433,594,608,1203,1797,28,1052,1430,1051,17]),
  ([(37,true),(38,true),(34,true),(32,true),(16,false),(36,true),(39,true),(35,true),(230,true)],[639,18]),
  ([(23,false),(101,true),(37,false),(41,false),(16,false),(47,false),(94,true),(240,true),(242,true),(239,true),(21,false)],[1461,1357,1354,1447,1362,793,1066,1336,27,1481,28,1052,1477,1478,1479,1480,30]),
  ([(22,false),(16,false),(240,true),(21,false)],[1447,1362,1051,1476,1052,28])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  ([(28,true),(37,false),(31,true),(25,true),(41,false),(16,false),(47,false),(26,true),(27,true),(94,true),(240,true),(242,true),(229,true),(239,true),(21,false)],[557,408,407,1801,1060,17,1800]),
  ([(28,false),(16,false),(240,true),(21,false)],[1447,1362,1430,1458,1052,28]),
  ([(38,false),(59,true),(58,true),(57,true),(55,true),(60,true),(54,true),(16,false),(56,true),(234,true)],[1454,1251,482,478,894,1486,22]),
  ([(225,false),(224,false),(21,false)],[390,447,1795,21,1794,398,15,397,51,52,54,43,46,47,50,56,34,55,44,1743,1666,1625,1564,582,1289,1092,1093,1091,1749,1254,544,1796,1251,1084,1471,1474,1075,1076,1028,858,859,1798,1464,1803,1802,639,1463,1804,1626,1799]),
  ([(49,false),(224,false),(21,false)],[389,1805,1794,396,1737,13,666,1696]),
  ([(224,false),(21,false)],[390,1794,398,15,447,397,1795,21,1805,1806,1489,1697,1591,126,125,81,1560,1666,1559]),
  ([(231,true),(226,true),(233,false),(49,true),(21,false)],[390,1470,1489,1807,1741,1794,1455,477,398,15,397,1666,1473,1494,1564,233,232,1559,1749,24,14,1482]),
  ([(46,false),(21,false)],[1807,1794,1002,1104,1758]),
  ([(233,false),(43,true),(49,true),(21,false)],[390,1809,1564,1489,1807,1741,1794,398,15,233,167,226,232,1749]),
  ([(43,true),(49,true),(21,false)],[390,1470,1809,1564,1489,1494,1473,1807,1741,1794,1455,477,398,15,447,397,1758,601,1173,501,1617,1810,21,1472,1252,14,168,165,1748,24,19,1321]),
  ([(49,true),(21,false)],[390,1809,1807,1741,398,15,447,1564,1811,739,21,167,226,1808]),
  ([(21,false)],[390,388,395,397,398,447,1362,1447,15,1794,1807,1741,1812,570,582,1475,602,1758,21,601,931,936,1173,1246,637,12,19,680,497,230,166,28,14,1338,1308]),
  ([(228,true)],[1813,16]),
  ([(81,false)],[1813,1507]),
  ([(34,false),(42,true),(44,true),(231,true),(49,false)],[582,570,601,1173,19]),
  ([(41,true),(42,true),(44,true),(18,true),(226,true),(231,true),(49,false)],[582,570,1084,19,14,443]),
  ([(47,false),(44,true),(226,true),(237,true),(231,true),(49,false)],[1815,1561,466,596,25,1817,938,1260,475]),
  ([(44,true),(226,true),(236,true),(237,true),(231,true),(49,false)],[1815,1470,1561,610,605,392,1818,1254,1558,1559,25,14,816,1077,1474,24,1530]),
  ([(156,false),(155,false),(159,false),(157,false),(158,false)],[391,1355,1]),
  ([(175,false),(176,false),(159,false),(158,false),(177,false)],[391,1355,3]),
  ([(179,false),(178,false),(177,false),(176,false),(175,false)],[391,1355,4]),
  ([(156,false),(157,false),(159,false),(158,false),(201,false)],[391,1355,6]),
  ([(202,false),(157,false),(159,false),(158,false),(201,false)],[391,1355,7]),
  ([(179,false),(178,false),(177,false),(176,false),(201,false)],[391,1355,9]),
  ([(9,true),(8,true),(224,true),(10,true),(11,true)],[388,12]),
  ([(14,true),(13,true),(225,true),(15,true)],[389,13]),
  ([(227,true),(20,true)],[390,15]),
  ([(57,true),(62,true),(63,true),(56,true),(58,true),(60,true),(55,true),(53,true),(59,true),(234,true),(52,true),(54,true)],[1454,22])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  ([(74,true),(76,true),(236,true),(77,true),(75,true),(73,true)],[1470,24]),
  ([(80,true),(79,true),(237,true)],[1815,25]),
  ([(121,true),(122,true),(124,true),(123,true),(125,true),(126,true)],[1691,31]),
  ([(226,false),(224,false),(227,false),(225,false)],[1814,32]),
  ([(226,false),(237,false),(224,false),(225,false)],[1814,36]),
  ([(231,false),(224,false),(227,false),(225,false)],[1814,37]),
  ([(232,false),(224,false),(227,false),(225,false)],[1814,38]),
  ([(224,false),(227,false),(225,false),(233,false)],[1814,39]),
  ([(236,false),(224,false),(227,false),(225,false)],[1814,40]),
  ([(237,false),(224,false),(227,false),(225,false)],[1814,41]),
  ([(229,false),(224,false),(225,false),(237,false)],[1814,59]),
  ([(230,false),(237,false),(224,false),(225,false)],[1814,60]),
  ([(231,false),(224,false),(225,false),(237,false)],[1814,61]),
  ([(237,false),(232,false),(224,false),(225,false)],[1814,62]),
  ([(236,false),(224,false),(233,false),(225,false)],[1814,63]),
  ([(237,false),(224,false),(233,false),(225,false)],[1814,64]),
  ([(240,false),(224,false),(225,false),(237,false)],[1814,65]),
  ([(241,false),(224,false),(225,false),(237,false)],[1814,66]),
  ([(230,false),(226,false),(227,false),(224,false)],[1814,69]),
  ([(231,false),(226,false),(227,false),(224,false)],[1814,70]),
  ([(226,false),(232,false),(227,false),(224,false)],[1814,71]),
  ([(226,false),(227,false),(233,false),(224,false)],[1814,72]),
  ([(235,false),(226,false),(227,false),(224,false)],[1814,73]),
  ([(236,false),(226,false),(224,false),(227,false)],[1814,74]),
  ([(237,false),(226,false),(227,false),(224,false)],[1814,75]),
  ([(226,false),(237,false),(224,false),(232,false)],[1814,91]),
  ([(229,false),(236,false),(224,false),(227,false)],[1814,96]),
  ([(229,false),(237,false),(227,false),(224,false)],[1814,97])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  ([(237,false),(230,false),(227,false),(224,false)],[1814,98]),
  ([(231,false),(237,false),(227,false),(224,false)],[1814,99]),
  ([(237,false),(232,false),(227,false),(224,false)],[1814,102]),
  ([(236,false),(227,false),(233,false),(224,false)],[1814,103]),
  ([(237,false),(227,false),(233,false),(224,false)],[1814,104]),
  ([(234,false),(237,false),(227,false),(224,false)],[1814,107]),
  ([(235,false),(237,false),(227,false),(224,false)],[1814,108]),
  ([(236,false),(237,false),(227,false),(224,false)],[1814,109]),
  ([(238,false),(236,false),(224,false),(227,false)],[1814,110]),
  ([(239,false),(236,false),(224,false),(227,false)],[1814,111]),
  ([(240,false),(236,false),(224,false),(227,false)],[1814,112]),
  ([(240,false),(237,false),(227,false),(224,false)],[1814,115]),
  ([(229,false),(237,false),(224,false),(232,false)],[1814,133]),
  ([(237,false),(229,false),(224,false),(233,false)],[1814,134]),
  ([(238,false),(229,false),(237,false),(224,false)],[1814,135]),
  ([(240,false),(229,false),(237,false),(224,false)],[1814,136]),
  ([(237,false),(232,false),(224,false),(233,false)],[1814,144]),
  ([(239,false),(232,false),(237,false),(224,false)],[1814,145]),
  ([(239,false),(237,false),(224,false),(233,false)],[1814,146]),
  ([(237,false),(240,false),(224,false),(233,false)],[1814,147]),
  ([(239,false),(240,false),(237,false),(224,false)],[1814,149]),
  ([(229,false),(226,false),(227,false),(225,false)],[1814,151]),
  ([(230,false),(226,false),(227,false),(225,false)],[1814,152]),
  ([(231,false),(226,false),(227,false),(225,false)],[1814,153]),
  ([(226,false),(232,false),(227,false),(225,false)],[1814,154]),
  ([(226,false),(227,false),(233,false),(225,false)],[1814,155]),
  ([(234,false),(226,false),(225,false),(227,false)],[1814,156]),
  ([(236,false),(226,false),(227,false),(225,false)],[1814,157])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  ([(226,false),(237,false),(227,false),(225,false)],[1814,158]),
  ([(240,false),(226,false),(227,false),(225,false)],[1814,159]),
  ([(242,false),(226,false),(225,false),(227,false)],[1814,160]),
  ([(229,false),(237,false),(225,false),(226,false)],[1814,177]),
  ([(230,false),(237,false),(225,false),(226,false)],[1814,178]),
  ([(237,false),(226,false),(225,false),(231,false)],[1814,179]),
  ([(237,false),(226,false),(225,false),(232,false)],[1814,180]),
  ([(236,false),(226,false),(225,false),(233,false)],[1814,181]),
  ([(237,false),(226,false),(225,false),(233,false)],[1814,182]),
  ([(229,false),(231,false),(227,false),(225,false)],[1814,184]),
  ([(229,false),(237,false),(227,false),(225,false)],[1814,186]),
  ([(230,false),(231,false),(227,false),(225,false)],[1814,187]),
  ([(230,false),(232,false),(227,false),(225,false)],[1814,188]),
  ([(230,false),(227,false),(233,false),(225,false)],[1814,189]),
  ([(230,false),(236,false),(227,false),(225,false)],[1814,190]),
  ([(230,false),(237,false),(227,false),(225,false)],[1814,191]),
  ([(231,false),(232,false),(227,false),(225,false)],[1814,193]),
  ([(231,false),(227,false),(225,false),(233,false)],[1814,194]),
  ([(236,false),(231,false),(227,false),(225,false)],[1814,195]),
  ([(237,false),(231,false),(225,false),(227,false)],[1814,196]),
  ([(242,false),(231,false),(227,false),(225,false)],[1814,197]),
  ([(232,false),(233,false),(227,false),(225,false)],[1814,199]),
  ([(236,false),(232,false),(227,false),(225,false)],[1814,200]),
  ([(237,false),(232,false),(227,false),(225,false)],[1814,201]),
  ([(240,false),(232,false),(227,false),(225,false)],[1814,202]),
  ([(242,false),(232,false),(225,false),(227,false)],[1814,203]),
  ([(236,false),(227,false),(233,false),(225,false)],[1814,205]),
  ([(237,false),(227,false),(233,false),(225,false)],[1814,206])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  ([(234,false),(237,false),(227,false),(225,false)],[1814,208]),
  ([(236,false),(237,false),(227,false),(225,false)],[1814,209]),
  ([(236,false),(242,false),(227,false),(225,false)],[1814,210]),
  ([(229,false),(230,false),(225,false),(237,false)],[1814,240]),
  ([(229,false),(237,false),(225,false),(232,false)],[1814,241]),
  ([(236,false),(229,false),(225,false),(233,false)],[1814,242]),
  ([(229,false),(237,false),(225,false),(233,false)],[1814,243]),
  ([(237,false),(230,false),(225,false),(233,false)],[1814,246]),
  ([(234,false),(230,false),(225,false),(237,false)],[1814,247]),
  ([(237,false),(231,false),(225,false),(232,false)],[1814,250]),
  ([(236,false),(231,false),(225,false),(233,false)],[1814,251]),
  ([(237,false),(231,false),(225,false),(233,false)],[1814,252]),
  ([(236,false),(233,false),(225,false),(232,false)],[1814,253]),
  ([(237,false),(232,false),(225,false),(233,false)],[1814,254]),
  ([(240,false),(237,false),(225,false),(232,false)],[1814,255]),
  ([(234,false),(237,false),(233,false),(225,false)],[1814,257]),
  ([(236,false),(237,false),(233,false),(225,false)],[1814,258]),
  ([(240,false),(236,false),(225,false),(233,false)],[1814,259]),
  ([(239,false),(237,false),(233,false),(225,false)],[1814,261]),
  ([(240,false),(237,false),(233,false),(225,false)],[1814,262]),
  ([(229,false),(226,false),(227,false),(232,false)],[1814,266]),
  ([(229,false),(226,false),(227,false),(233,false)],[1814,267]),
  ([(230,false),(231,false),(227,false),(226,false)],[1814,268]),
  ([(230,false),(226,false),(227,false),(232,false)],[1814,269]),
  ([(230,false),(226,false),(227,false),(233,false)],[1814,270]),
  ([(230,false),(237,false),(227,false),(226,false)],[1814,271]),
  ([(226,false),(232,false),(227,false),(231,false)],[1814,273]),
  ([(231,false),(226,false),(227,false),(233,false)],[1814,274])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  ([(236,false),(231,false),(226,false),(227,false)],[1814,275]),
  ([(226,false),(237,false),(231,false),(227,false)],[1814,276]),
  ([(226,false),(233,false),(232,false),(227,false)],[1814,279]),
  ([(235,false),(226,false),(232,false),(227,false)],[1814,280]),
  ([(236,false),(226,false),(227,false),(232,false)],[1814,281]),
  ([(237,false),(226,false),(227,false),(232,false)],[1814,282]),
  ([(240,false),(226,false),(227,false),(232,false)],[1814,283]),
  ([(242,false),(226,false),(232,false),(227,false)],[1814,284]),
  ([(235,false),(226,false),(227,false),(233,false)],[1814,286]),
  ([(236,false),(226,false),(233,false),(227,false)],[1814,287]),
  ([(237,false),(226,false),(227,false),(233,false)],[1814,288]),
  ([(240,false),(226,false),(227,false),(233,false)],[1814,289]),
  ([(234,false),(237,false),(227,false),(226,false)],[1814,292]),
  ([(235,false),(236,false),(227,false),(226,false)],[1814,293]),
  ([(235,false),(237,false),(227,false),(226,false)],[1814,294]),
  ([(236,false),(237,false),(227,false),(226,false)],[1814,296]),
  ([(229,false),(237,false),(231,false),(226,false)],[1814,331]),
  ([(237,false),(230,false),(232,false),(226,false)],[1814,332]),
  ([(231,false),(232,false),(226,false),(237,false)],[1814,334]),
  ([(236,false),(231,false),(233,false),(226,false)],[1814,335]),
  ([(231,false),(237,false),(233,false),(226,false)],[1814,336]),
  ([(237,false),(235,false),(226,false),(231,false)],[1814,337]),
  ([(236,false),(226,false),(233,false),(232,false)],[1814,339]),
  ([(226,false),(237,false),(233,false),(232,false)],[1814,340]),
  ([(235,false),(237,false),(232,false),(226,false)],[1814,341]),
  ([(239,false),(237,false),(233,false),(226,false)],[1814,343]),
  ([(229,false),(237,false),(227,false),(232,false)],[1814,345]),
  ([(237,false),(230,false),(227,false),(232,false)],[1814,346])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  ([(237,false),(230,false),(227,false),(233,false)],[1814,347]),
  ([(230,false),(236,false),(227,false),(237,false)],[1814,348]),
  ([(236,false),(231,false),(227,false),(232,false)],[1814,349]),
  ([(237,false),(231,false),(227,false),(232,false)],[1814,350]),
  ([(237,false),(231,false),(227,false),(233,false)],[1814,351]),
  ([(236,false),(237,false),(227,false),(231,false)],[1814,352]),
  ([(236,false),(227,false),(233,false),(232,false)],[1814,354]),
  ([(237,false),(232,false),(227,false),(233,false)],[1814,355]),
  ([(236,false),(237,false),(227,false),(232,false)],[1814,356]),
  ([(240,false),(236,false),(227,false),(232,false)],[1814,357]),
  ([(237,false),(236,false),(227,false),(233,false)],[1814,360]),
  ([(240,false),(236,false),(227,false),(233,false)],[1814,361]),
  ([(242,false),(236,false),(227,false),(233,false)],[1814,362]),
  ([(239,false),(237,false),(233,false),(227,false)],[1814,363]),
  ([(242,false),(237,false),(227,false),(233,false)],[1814,364]),
  ([(236,false),(230,false),(233,false),(232,false)],[1814,377]),
  ([(237,false),(230,false),(232,false),(233,false)],[1814,378]),
  ([(236,false),(231,false),(233,false),(232,false)],[1814,380]),
  ([(237,false),(231,false),(233,false),(232,false)],[1814,381]),
  ([(239,false),(237,false),(232,false),(233,false)],[1814,383]),
  ([(239,false),(242,false),(233,false),(237,false)],[1814,385]),
  ([(17,false),(51,false),(55,false)],[1454,503]),
  ([(59,false),(9,false)],[1281,529]),
  ([(59,false),(42,false),(20,false)],[1454,615]),
  ([(23,false),(17,false),(20,false),(51,false),(13,false)],[1355,1307]),
  ([(100,false),(37,false),(17,false),(13,false)],[1355,1310]),
  ([(89,false),(17,false)],[1355,719]),
  ([(90,false),(37,false),(13,false)],[1355,720])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC27 : List Step := [
  ([(84,false),(37,false),(20,false),(13,false)],[1355,1311]),
  ([(96,false),(20,false)],[1355,723]),
  ([(156,false),(37,false),(24,true),(17,false),(13,false)],[1355,1313]),
  ([(156,true),(92,false),(13,false),(17,false)],[1355,725]),
  ([(125,false),(13,false)],[1813,854]),
  ([(55,false),(13,false),(51,false)],[1470,862]),
  ([(85,false),(17,false),(8,false),(37,false)],[1815,1025]),
  ([(127,false),(51,false)],[1813,1126]),
  ([(242,false),(232,true),(49,true),(51,true),(225,true),(227,false),(226,false)],[1814,1566]),
  ([(16,false),(237,true),(46,true),(49,true),(232,true)],[1815,1640]),
  ([(51,false),(237,true)],[1815,1642]),
  ([(16,false),(50,false),(237,true),(224,true),(230,true),(226,true),(232,true),(225,false),(44,true),(231,true),(227,false),(242,true)],[1815,1814,1643]),
  ([(71,true),(76,false),(44,false),(224,true),(237,false),(14,false),(51,false),(49,false),(227,false)],[1814,1657]),
  ([(17,false),(13,false),(47,false),(237,true)],[1815,1670]),
  ([(237,false),(20,false),(49,false),(17,true),(224,false),(225,true),(13,false)],[1814,1692]),
  ([(17,false),(49,true),(51,true),(227,false),(224,false),(225,true)],[1814,1703]),
  ([(226,false),(233,false),(46,true),(79,true),(47,true),(49,true),(224,false)],[1813,1706]),
  ([(51,true),(224,false),(49,true),(18,true),(227,false),(225,true),(44,true)],[1814,1714]),
  ([(75,true),(50,true),(44,false),(226,true),(236,true),(237,true),(49,false)],[1561,610,605,392,1558,1559,1831,14,1468,1512,1164]),
  ([(16,false),(80,false),(47,false)],[1260,475]),
  ([(75,false),(44,false),(226,true),(230,true),(237,true),(224,true),(49,false)],[1561,924,1254,1161,466,598,1134,1831,2017,14,1585,2011,614,620]),
  ([(227,false),(233,false),(225,false),(232,true),(49,false)],[392,1837,1903,1913,1899,1912,1883,1819,2018,2016,1577,1520]),
  ([(44,false),(226,true),(80,false),(20,false),(49,false)],[584,627,939,14,1335]),
  ([(80,false),(20,false),(233,false),(225,false),(49,false)],[621,1254,1434,1425,873,584,452,610,605,816,1141,826,1830,1844,1919,1893,1924,1931,28,1371,2020,941,1817,591,731,1172,938,435,1206,1826,418,420,909,700,993,992,17]),
  ([(44,true),(231,true),(229,true),(226,true),(224,true),(20,false),(49,false)],[584,452,941,1817,591,731,1172,938,1431,435,1077,1206,1826,418,420,909,700,1484,993,1432,992,1435,1433,17,855,991,1832]),
  ([(233,false),(225,false),(232,true),(49,false)],[924,2019,1828,452,584,872,2021,1831,1845,1894,1920,1925,1921,2022,627,625,893,939,14,445,1308,1585,614,931,620,1826,1288,716,496,1285,1370,1392,1304,1820]),
  ([(28,false),(224,true),(44,false),(51,false),(20,false),(49,false)],[939,1409,913,1181,946,452,1485,1160,1826,1370,1392,1283,1286,1820]),
  ([(8,false),(28,true),(44,false),(51,false),(20,false),(237,false),(225,false),(49,false)],[939,1409,1991,1308,1439,494,710,481,1993,1403,1143,714,1261,1370,1550,1392,1283,1286,713,915,1401,1922,1820,1829,699])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC28 : List Step := [
  ([(229,true),(234,true),(58,true),(53,true),(62,true),(24,true),(22,true),(28,true),(23,true),(59,true),(17,false),(67,false),(26,true),(27,true),(31,true),(30,true),(51,false)],[1991,494,710,481,1618,1602,1829,1266,493,17]),
  ([(224,true),(44,false),(51,false),(20,false),(237,false),(225,false),(49,false)],[939,1993,1409,1439,913,1181,712,625,1079,564,1170,452,924,1773,2024,2025,1826,522,525,530,1280,1467,931,1464,1585,1922,2026,1917]),
  ([(32,false),(28,true),(22,true),(229,true),(26,true),(27,true),(31,true),(30,true)],[433,608,1100,1203,17]),
  ([(34,true),(32,true),(230,true),(33,true),(17,false),(35,true),(38,true),(36,true),(39,true)],[618,18]),
  ([(28,true),(105,false),(230,true),(229,true),(44,false),(51,false),(20,false),(49,false)],[632,939,1993,1244,1409,913,712,625,1079,564,532,1170,924,2028,2029,425,871,614,613,1547,620]),
  ([(44,false),(51,false),(20,false),(237,false),(225,false),(49,false)],[1170,1296,1434,1425,924,532,625,939,1409,1993,1244,2027,1847,1846,1840,1841,28,1550,2030,619,890,614,18,617,1388,1389,1390,622,623,1419,1420,1421,29]),
  ([(32,false),(28,false),(241,true),(51,false),(20,false),(49,false)],[604,966,1388,1389,1390,1419,1420,1421,970,971,29]),
  ([(28,false),(16,false),(34,true),(230,true),(241,true),(51,false),(20,false),(49,false)],[965,628,638,1511,1170,924,2032,1799,1422,1424,630,1423,1832]),
  ([(37,false),(28,true),(16,false),(105,false),(229,true),(51,false),(20,false),(49,false)],[1206,1076,1075,632,407,557,730,408,634,17,629]),
  ([(224,false),(51,false),(20,false),(237,false),(225,false),(49,false)],[2031,941,880,1170,1296,1434,1425,584,924,1847,1846,1840,1842,1834,1841,28,1816,14,632,638,628,1076,1206,2033,2034,1799,594,1218,2028]),
  ([(32,false),(224,true),(51,false),(20,false)],[452,509,525,917,1826,1181]),
  ([(9,false),(17,true),(42,true),(44,true),(18,true),(237,false),(225,false),(49,false)],[582,570,435,960,938,14,19,1891]),
  ([(226,false),(30,true),(37,true),(29,true),(25,true),(31,true),(24,true),(22,true),(23,true),(26,true),(28,true),(32,true),(237,false),(225,false)],[1890,1889,17,559,1622]),
  ([(26,true),(28,true),(51,false),(20,false),(237,false),(225,false),(49,false)],[584,2031,941,880,2037,2035,2036,2005,1170,452,924,1181,1826,418,420,909,896,536,700,1514,947,2038,14,1549,637,638,628,1917,1799]),
  ([(26,false),(32,true),(17,true),(36,true),(20,false),(237,false),(225,false),(49,false)],[584,924,428,487,1132,882,925,1206,18,14,1890]),
  ([(40,false),(37,false),(8,false),(51,false),(20,false),(49,false)],[1286,1125,1417,964,1416,1418,1408,1832]),
  ([(41,false),(158,false),(159,false),(8,false),(20,false),(49,false)],[938,1484,975,976,1821]),
  ([(20,false),(237,false),(233,true),(225,false),(49,false)],[582,570,451,452,584,21,1170,2031,941,880,2035,2036,2037,2040,1181,2039,1826,1485,1286,1391,2041,2042,1084,19,14,1891]),
  ([(41,true),(44,true),(42,true),(226,true),(231,true),(49,false)],[582,570,19,1817,579]),
  ([(8,false),(42,true),(28,false),(13,true),(51,false),(226,true),(231,true),(49,false)],[1144,1391,2044,1259,938,1484,1511,1518,879,634,631,978,1509,975,1832,1513]),
  ([(18,false),(236,true),(49,false)],[610,605,473,1268,569,1830,1254]),
  ([(17,false),(9,true),(28,false),(13,true),(224,true),(49,false)],[445,784,620,1826,1391]),
  ([(28,false),(13,true),(51,false),(18,true),(224,true),(226,true),(231,true),(49,false)],[1542,1160,2047,14,521,1162,460,1826,2045]),
  ([(16,false),(28,true),(51,false),(224,true),(230,true),(229,true),(49,false)],[2005,1512,1170,924,435,521,1162,1468,637,638,1084,1075,1076,1206,1826,909,993,418,420,509,700,1514,17,1799,429]),
  ([(8,false),(44,true),(26,true),(27,true),(17,false),(28,true),(127,true),(229,true),(49,false)],[1402,418,420,536,700,895,909,17]),
  ([(51,false),(18,true),(224,true),(234,true),(226,true),(230,true),(229,true),(231,true),(20,true),(49,false)],[924,1170,2005,1652,2048,2049,14,445,784,1402,880,1284,620,593,684,910,614,1585,2050,1826,522,524,525,1992,530,1280,1467,1238,1464,2026]),
  ([(237,false),(225,false),(232,true),(49,false)],[2023,392,2043,1828,1905,1896,1901,1886,1914,1915,1839,2046,2051,21,1577,1520]),
  ([(16,true),(224,true),(226,true),(230,true),(231,true),(50,false),(18,true),(49,false)],[1001,938,14,1817,1667])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC29 : List Step := [
  ([(225,false),(232,true),(49,false)],[924,392,2023,2052,1561,2008,21,451,1179,1180,1520,1828,1577,1904,1900,1885,1916,1838,2053,399,435,521,1162,2009,637,1826,1759]),
  ([(8,false),(13,false),(17,false),(237,true),(227,false),(49,false)],[392,2011,1254,1559,666,614,1262,1288,2008,496,1392,1283,1285,1304,1823,1508,21,1981,1982,1671,1831,810,811,1373,1374,1372,30]),
  ([(104,false),(50,false),(229,true),(238,true),(28,true),(13,false),(17,false),(49,false)],[666,614,652,2000,2001,1290,1138,1997,1262,1341,1340,564,487,485,457,454,1488,1402,1996,1328,881,1547,752,1168,1529,26]),
  ([(22,false),(98,true),(97,true),(50,false),(239,true),(100,true),(99,true),(49,false)],[1289,611,1130,1131,27]),
  ([(226,true),(237,true),(227,false),(225,true),(49,false)],[2008,1561,1289,392,1560,1542,445,449,784,1402,1827,416,666,454,457,2011,1245,485,487,1262,614,1254,1020,564,1995,1559,2055,1826,651,1866,1861,1856,1867,1868,652,21,476,1831,1140,1141,2056,28,1295,655,2057,17,1327,1329,1330,27]),
  ([(224,false),(237,true),(227,false),(232,true),(49,false)],[2054,2058,2008,392,1851,1853,21,1577,1520]),
  ([(50,false),(236,true),(232,true),(49,false)],[392,1520,1577]),
  ([(13,false),(44,false),(224,true),(237,true),(227,false),(49,false)],[416,508,1004,666,1826,1245,2055,1449]),
  ([(15,false),(76,true),(236,true),(49,false)],[610,605,1154,1531,1254,1830]),
  ([(75,true),(14,false),(76,true),(236,true),(237,true),(49,false)],[610,605,1558,1830,1831,1210]),
  ([(44,false),(76,true),(235,true),(236,true),(224,true),(237,true),(227,false),(225,true),(49,false)],[2062,488,527,2061,1827,437,1456,2063,1254,471,1157,1593]),
  ([(76,true),(231,true),(235,true),(236,true),(224,true),(237,true),(227,false),(225,true),(49,false)],[610,605,582,2062,2064,1546,596,1127,1254,1830]),
  ([(76,false),(237,true)],[816,866,1831]),
  ([(236,true),(237,true),(227,false),(232,true),(49,false)],[2066,2059,2054,2058,2008,2060,21,1950,1941,2065]),
  ([(237,true),(227,false),(232,true),(49,false)],[2054,582,2008,2058,2059,2067,1951,1942,1955,21,1001,1150,1440,1546,488,527,1326,2061,1827,437,1270,1278,1237,1456,479,863,23]),
  ([(50,false),(230,true),(224,true),(231,true),(226,true),(225,true),(49,false)],[474,2053,1560,1251,1387]),
  ([(16,false),(13,true),(225,true)],[437,547,1827]),
  ([(15,true),(51,false),(224,true),(231,true),(226,true),(225,true),(49,false)],[1543,1652,1653,1827,519,535,1542,550,1724,1658,1826]),
  ([(51,false),(224,true),(49,false),(231,true),(226,true),(225,true)],[2071,449,520,1560]),
  ([(236,false),(237,false),(227,false),(225,true),(49,false)],[1957,1975,1865,1971,1980,2069,21,2072]),
  ([(15,false),(230,true),(235,true),(234,true),(231,true),(51,false),(236,true),(49,false)],[1170,924,582,570,547,1177,1178,1183,1184,1201,1225,1156,1226,2062,1456,1440,1441,1463,1094,19,1464,488,527,532,18,504,1155,1539,1538,1537,1535,1540,1536,1829,480,859,23]),
  ([(13,false),(231,true),(224,true),(51,false),(232,true),(49,false)],[2054,1652,1677,1544]),
  ([(231,true),(224,true),(51,false),(227,false),(232,true),(49,false)],[2054,2068,2073,610,605,2072,1954,1956,1939,2074,1648,1254,2075,1827,1270,1158,1830,1653,478,2010]),
  ([(224,true),(51,false),(227,false),(232,true),(49,false)],[2054,2068,2073,2046,2076,1943,1560,1542,1543,449,1827,1652]),
  ([(51,false),(227,false),(232,true),(49,false)],[2054,2068,2073,2046,1296,2077,1863,1864,1854,1857,1858,1869,1859,1560,1542,2074,1827,666,1652,1262,1425,1434,1550,28,651,2030]),
  ([(227,false),(232,true),(49,false)],[2054,610,605,2068,2073,2046,2060,2078,21,1862,1952,1560,1542,445,449,784,1827,416,1288,2002,666,1826,1262,614,496,1392,1283,1285,2004,1304,1820,497,1370,1314,1305,1254,1830,1367,803,804,1369,1368,1832]),
  ([(17,false),(8,false),(13,false),(20,false),(49,false)],[666,1288,614,1261,1392,1283,1285,1282,1304,1820]),
  ([(13,false),(224,true),(233,false),(232,true),(49,false)],[2079,1828,872,584,452,2054,416,508,666,1826,1411,1831,2080,1560,1676,1962])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC30 : List Step := [
  ([(14,false),(233,false),(232,true),(49,false)],[2079,1828,621,1254,873,587,584,2054,610,605,582,444,1542,1409,939,1546,1961,1962,1830,2066]),
  ([(105,false),(229,true),(239,true),(44,false),(13,false),(20,false),(49,false)],[666,1245,1449,2080,651,614,1995,457,939,1020,867,487,485,658,454,1376,1999,1289,655,613,1547,1386,611,27]),
  ([(22,false),(100,true),(239,true),(17,false),(99,true),(44,false),(20,false),(49,false)],[1376,1999,1289,1386,611,624,27]),
  ([(233,false),(232,true),(49,false)],[2079,1828,1434,1425,872,587,2054,2082,1827,666,454,658,2081,1245,485,487,1696,1411,867,1020,939,1449,1831,457,614,2080,1876,1877,1871,1995,651,2083,28,2084,706,1547]),
  ([(22,false),(100,true),(44,false),(17,false),(99,true),(232,true),(49,false)],[2079,1828,451,2085,21,2054,1544,2008,1296,1434,1425,632,2084,28,1878]),
  ([(17,false),(13,false),(232,true),(49,false)],[666,1245,1020,2079,1828,867,658,454,451,2085,21,734,515,2008,1296,1434,1425,2054,1290,1996,1488,1544,457,1262,614,2080,1994,656,1340,1341,1997,1995,1998,651,652,2000,2001,657,2086,1547,1872,1873,28,654,653,26]),
  ([(13,false),(232,true),(49,false)],[2079,1828,451,2085,21,2008,2005,584,452,2054,416,508,515,734,666,454,658,867,2087,1560,2012,1676,1409,1826,1958,864,418,420,700,1547]),
  ([(232,true),(49,false)],[582,2054,2079,1828,451,584,1279,587,2085,21,2008,2088,2070,1827,1456,1270,1278,1237,1542,946,1196,930,1516,479,494,929,1546,23,1963]),
  ([(225,true),(51,false),(237,false),(20,false),(13,true),(49,false)],[587,584,2089,582,1827,1542,946,1196,1960,1546]),
  ([(225,false),(237,false),(20,false),(49,false)],[2089,1927,2043]),
  ([(237,false),(20,false),(13,true),(49,false)],[587,584,451,2089,2091,1827,2090,1542,21,1965]),
  ([(20,false),(13,true),(49,false)],[2089,610,605,451,584,587,621,872,873,1254,2092,2008,2066,1831,21,1830,2021,1964,1827,1542]),
  ([(225,true),(237,true),(227,false),(49,false)],[2066,2089,2058,1850,1945,1946,1940,2065]),
  ([(237,true),(227,false),(49,false)],[2089,610,605,2008,2066,2094,1907,1836,1898,1908,1902,1882,21,1819,1519,2018,1830]),
  ([(227,false),(49,false)],[2089,2095,1947,1860,1909,1977,1969,1973,2069,2072,21]),
  ([(17,false),(49,false)],[2096,1828,872,2093,666,1411,1831,1245,1020,867,487,485,658,454,508,416,452,451,2089,457,1262,614,2080,1995,651,1826,1870,1874,1875,21,2084,1994,1547]),
  ([(49,false)],[2089,2096,1828,584,872,2093,666,1411,1831,2091,2097,1560,1676,1960]),
  ([(13,false),(42,true),(32,true),(51,false),(230,true),(20,false)],[2098,2005,1170,419,501,495,682,673,1309,18]),
  ([(44,true),(32,true),(51,false),(230,true),(235,true),(231,true),(225,true),(20,false)],[739,587,1279,941,1440,1441,2099,2070,1827,1456,554,1270,1278,646,1237,930,929,19,23,543]),
  ([(226,false),(225,true),(232,false),(237,false),(20,false)],[2098,587,452,451,1855,1965,1960,1966,1959,21,2036,2100,939,913,946,1404,1181,1827,416,1826,496,726]),
  ([(25,false),(239,true),(8,false),(13,false),(17,false),(20,false)],[1293,818,1376,1999,686,1452,700,1297,844,701,1300,1299,842,843,1291,27,846,1301,1377,1822]),
  ([(225,true),(232,false),(237,false),(20,false)],[2098,587,584,451,2101,1560,1542,442,443,1404,1827,939,880,419,683,501,1309,21,1719,1989,1986,1988,2102,671,869,821,19,511,2029,1393,1394,1395,1396,1397,1398,904,10]),
  ([(44,true),(22,true),(51,false),(224,true),(229,true),(231,true),(226,true),(20,false)],[2005,739,584,452,941,880,14,400,435,521,1511,977,1826,19,418,560,1518,879,947,909,700,591,731,993,1432,1433,17,1832,991]),
  ([(232,false),(237,false),(20,false)],[2098,1434,1425,584,451,2103,1927,1892,1928,1923,1918,1843,21,1296,1412,28,632,2104,939,1468,1404,14]),
  ([(44,false),(226,true),(237,false),(20,false)],[2098,451,874,621,2105,20,461,21,1090,1434,1425,584,452,555,876,625,1560,14,839,1921,1933,1845,435,521,1468,1826,1512,856,1759,831,986,28,1427,1429,980,1426,1428,1832]),
  ([(8,false),(127,false),(45,false),(76,false),(234,true),(239,true),(17,false),(20,false)],[1308,850,1264,1403,713,714,869,1385,561,1469,2102,1463,1094,905,1400,1399,1829,847]),
  ([(128,false),(45,false),(76,false),(224,true),(234,true),(239,true),(230,true),(17,false),(48,false),(20,false)],[486,445,1090,452,1253,1512,614,2107,1826,525,918,1212,919,2029]),
  ([(9,false),(127,true),(45,false),(230,true),(229,true),(17,false),(48,false),(20,false)],[1213,486,1402,1090,522,524,525,530,918,1238,526,926,892,1212,919,17,2029,487])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC31 : List Step := [
  ([(225,false),(226,true),(237,false),(20,false)],[2098,584,874,621,2105,20,2106,941,467,14,445,443,442,451,461,21,581,1254,1414,1413,873,452,1920,1921,1932,1929,1845,1930,1925,1830,19,2108,1297,2109,1826,700,869,686]),
  ([(226,true),(237,false),(20,false)],[2098,451,874,621,2105,20,461,21,587,584,1542,2106,941,467,14,2110,1827,1309,1364,839,1719,845,821,861,943,1300,848,849,2102,701,836,1990,672,997,30,837,838,840,5]),
  ([(237,false),(20,false)],[2098,874,872,621,587,452,451,2105,20,461,21,2111,1894,2014,1967,1962,1678,1827,416,508,1677,839,1826,821,2102]),
  ([(20,false)],[2098,451,584,587,621,872,873,874,1413,1414,1254,2112,2008,2066,1831,21,1830,1332,1171,826,20,1926,1964,1985,1987,1560,1542,442,443,1404,1363,1024,1827,939,853,419,683,501,673,19,2029,486]),
  ([(227,true)],[2113,1828]),
  ([(225,true),(233,false),(226,true),(237,true)],[2098,2114,1561,1542,1560,449,458,1565,1827,1976,2011,1559,1254]),
  ([(233,false),(226,true),(237,true)],[2114,2098,1561,2115,1907,1903,1666,1563,2007,1831,14,1332,1024,20,1528]),
  ([(17,false),(225,false),(233,true),(237,true)],[2098,2114,2008,21,463,462,458,1576,20,1908]),
  ([(25,false),(37,true),(77,true),(8,false),(231,true),(236,true),(230,true),(16,false),(80,false),(75,true),(36,true),(35,true),(42,true),(43,true),(76,true)],[509,400,425,731,423,537,1799,19,1321,1241,1830]),
  ([(44,true),(45,true),(77,true),(231,true),(236,true),(16,false),(50,false),(76,true)],[400,462,1254,1001,1000,19,1252,1323,1527,1830]),
  ([(232,false),(225,false),(226,true),(237,true)],[2114,1561,2116,2117,14,1162,521,435,2008,21,476,1831,1141,1140,462,1254,1180,1179,1001,1000,2066,1836,1898,1908,1910,1902,1911,1826,1666,1374,810,811,1373,1473,30,1372,1514,2118,869,2119,1143,643,1510,1136,28]),
  ([(225,false),(226,true),(237,true)],[2098,2114,2008,2116,21,476,1831,1180,1179,463,462,1561,2117,14,435,521,1162,2120,20,1255,1104,1159,1580,1666,1080,1205,1207,1512,1835,1897,1906,1895,1468,1826,909,418,420,509,1374,810,811,1373,562,700,30,1372,1514,17,1799,429]),
  ([(226,true),(237,true)],[2098,2114,2008,1561,1542,2116,21,476,1000,1001,1150,1831,1140,1141,2121,1560,2013,1827,442,443,445,784,1565,1576,416,501,1979,1972,1826,618,1391,496,19,869,686,1510,1136,28]),
  ([(25,false),(28,true),(8,false),(36,true),(35,true),(15,true),(17,true),(230,true),(225,true)],[1514,509,425,561,423,944,1175,18,1827,673]),
  ([(29,false),(103,true),(102,true),(50,false),(240,true)],[1510,1136,28]),
  ([(27,false),(37,true),(32,true),(230,true)],[559,1622]),
  ([(30,false),(44,true),(45,true),(37,true),(32,true),(36,true),(35,true),(42,true),(43,true),(231,true),(230,true)],[402,429,523,19,512,601,18]),
  ([(31,false),(37,true),(32,true),(36,true),(35,true),(230,true)],[430,432,510,558,18]),
  ([(26,false),(50,false),(225,true)],[1150,1007,1239,1827]),
  ([(24,true),(25,true),(28,true),(8,false),(26,true),(29,true),(36,true),(35,true),(42,true),(43,true),(231,true),(230,true),(229,true)],[509,1514,2127,2125,869,420,418,1143,17,2126]),
  ([(8,false),(26,true),(29,true),(80,false),(36,true),(35,true),(15,true),(42,true),(43,true),(17,true),(231,true),(230,true),(229,true),(242,true),(225,true)],[509,1374,810,811,1373,30,1372,1514,2123,2129,403,434,556,652,18,1827,531]),
  ([(24,false),(8,true),(224,true)],[530,996,1219,1826]),
  ([(10,false),(15,true),(225,true)],[508,519,1827]),
  ([(9,false),(80,false),(50,false),(231,true),(236,true),(235,true),(230,true),(225,true),(76,true)],[1001,1440,462,1254,1180,1179,1150,1000,416,525,918,928,960,1532,1827,531,1270,1278,646,647,1237,1210,479,863,1473,1830,1321,19,527,532,555,23,18,1148]),
  ([(232,false),(225,true),(237,true)],[2114,2122,2066,2008,1850,1949,1934,1937,1948,1945,1946,1944,1940,1576,21,476,1000,1001,1150,1179,1180,1831,1140,1141,2124,2128,2130,2132,2133,1826,535,1004,1827]),
  ([(11,false),(15,true),(225,true)],[535,1004,1827]),
  ([(9,false),(15,true),(225,true),(237,true)],[2098,2114,2134,2122,2008,416,928,960,1532,1827,646,647,1563,1831,1332,20,1248,415,462,596,1315,471,21,1950,1941,1593,527,1410,19]),
  ([(224,false),(15,true),(225,true),(237,true)],[2098,2114,2134,2122,2066,2008,1561,2015,1851,1848,1852,1853,1849,488,527,532,555,21,1578,1001,1179,1180,1577,1456,1440,1255,647,1318,1104,1827,419,683,1316,18,1325,1324,727,23])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC32 : List Step := [
  ([(50,false),(13,false),(8,false),(225,true),(237,true)],[2098,2114,501,419,509,2122,2008,2134,2006,462,463,476,1179,1180,20,1831,1159,1580,1374,810,811,1373,673,30,1372,1514,496,18,1646,1936]),
  ([(46,false),(44,true),(231,true),(40,true)],[732,733,1002,1003,19]),
  ([(46,true),(13,false),(232,true),(237,true)],[2098,1563,1831,1332,852,20,1314]),
  ([(13,false),(15,true),(225,true),(237,true)],[2098,2114,2132,2136,2135,2137,1826,2122,2008,2134,2006,1565,436,2138,21,1953,1938,1935,1941,2140,1002,1003,1190,1580,750,2139,700,1143,496,580,1485,1671,2130,1831]),
  ([(15,true),(225,true),(237,true)],[2098,2114,2122,2008,2134,2006,2132,2135,2136,2137,1826,2141,2070,1827,1456,531,554,1270,1278,646,647,1237,479,1563,1831,1332,1171,1182,1374,810,811,1373,20,30,1248,415,462,596,1315,851,1372,471,21,1175,1950,1938,1941,869,1739,19,1759]),
  ([(225,true),(237,true)],[2098,2134,2142,1153,1650,1563,1332,1831]),
  ([(11,true),(28,true),(8,true),(44,false),(237,true)],[2114,2098,2122,2143,1833,2131,1079,564,532,1887,2008,1883,21,476,1831,1140,1141,2124,1882,2066,1885,1577,1159,1152,1104,1180,1179,1880,1879,1773,1826,522,525,918,528,1216,18,17,730]),
  ([(11,false),(38,true),(237,true)],[2114,2122,2143,1882,2066,1885,2008,1883,21,1577,1159,1104,1180,1179,1880,1217,1222,1223,18]),
  ([(44,false),(13,true),(237,true)],[2114,2122,2143,1882,2066,1885,2008,1883,21,1577,1159,1152,1104,1255,1180,1179,1880,1884,1833,532,1759,2145,1826,2144,525,1992,1280,918,1467,1272,533,1197,1464,18,1523,1524,534,549,1522,1525,1829]),
  ([(40,false),(237,true)],[2114,2122,2143,1887,2008,1883,21,476,1831,1140,1141,2124,1882,2066,1885,1577,1152,1180,1179,1001,1000,1880,1879,1881,1888,1833,548,606,960,1102,2145,1826,1374,810,811,1373,1215,30,2129,1372]),
  ([(237,true)],[2114,2008,2066,2122,2143,1883,1882,1833,1888,1885,1881,21,476,1577,1831,1152,2147,2139,532,2146,2145,416,1826,1374,810,811,1373,496,30,1372]),
  ([(44,false),(46,false)],[2148,2114,1580,1512,1003,1440,1190,1159,1153,1152,1104,860,1318,647,458,1255,488,527,532,1468,1456,14,1952,1854,1956,1939,1886,1827,2135,416,419,1288,683,1316,750,1826,18,496,727,1485,1306,1304,1442,1824,1443,21,1325,1324,23]),
  ([(225,false),(46,false)],[2148,2114,860,1905,1886,1666]),
  ([(46,false)],[2114,2148,458,647,860,1153,2149,2150,1560,1827,1943,436,2139]),
  ([(77,false)],[2151,1473]),
  ([(50,false),(232,true)],[2151,2098,462,463,20]),
  ([(226,false),(15,true),(225,true)],[2148,2114,2151,2098,1952,1947,2153,21,461,1648,20]),
  ([(17,false),(8,false),(230,true),(236,true),(229,true),(75,true),(51,false),(13,false)],[2098,2152,2005,700,420,418,673,495,734,515,1170,501,683,419,1402,1451,472,618,2029,686,1830,1391,453,1303,17]),
  ([(51,false),(15,true),(225,true),(13,false)],[2151,2098,2148,2114,2152,2154,1004,508,416,399,461,1648,1254,20,1860,1968,1978,1969,1826,2155,14,473,1268,1211,1830]),
  ([(47,true),(233,false),(226,true),(225,true),(13,false)],[2114,2148,2151,2098,2152,508,1004,416,1862,1826,1974,1984,1980,1977,1983,436,1254,20,581,1365,1366,1089,798,1364,839,830,959,1830,1268,865,1560,496,1293,19,912,869,998,1295,686,1452,700,1297,701,841,1300,1299,1291,836,835,997,27,30,1380,1298,837,5]),
  ([(233,false),(226,true),(225,true),(13,false)],[2098,2148,2114,501,1004,683,508,436,419,416,1983,1862,1970,1974,1826,2157,415,569,596,598,1354,1357,1147,1560,442,1293,618,1391,496,19,486,869,2029,686,1452,673,1291,1297,1027,1300,1299,785,27,1380,1298,1825,1356]),
  ([(15,true),(225,true),(13,false)],[2098,2148,2114,2152,501,683,1288,436,419,2154,2156,2158,21,462,474,1000,1001,1179,1180,2153,1254,1560,1978,1969,1973,442,1451,483,618,1830,1267,1331,19,673,486,18]),
  ([(225,true),(13,false)],[2098,2114,2148,2159,449,520,1177,1560,839,1947,1650]),
  ([(13,false)],[2114,2148,2151,2098,2160,1913,1909,2153,21,461,2003,20,1314]),
  ([(225,false),(226,true)],[2148,2114,2151,2098,1913,1909,1905,1901,1839,2153,21,461,739,1170,2005,20,1512,569,596,598,1134,668,14,400,435,521,1468,1521,1826,19,509,486,1385,869,1245,561,1133,634,1799]),
  ([(18,true),(226,true),(225,true)],[2161,1560,1542,449,1827]),
  ([(18,false)],[2152,2114,2148,2151,2098,473,474,1268,569,1211,1254,1830,1978,1980,20,21,461]),
  ([(226,true)],[2164,2162,2163])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC33 : List Step := [
  ([(233,false)],[2165,2114,2148,1952]),
  ([(232,false)],[2165,2114,2148,1947]),
  ([(225,false)],[2165,2114,2148,1886]),
  ([(15,true)],[2165,2168,2154]),
  ([(50,false)],[2167,2153]),
  ([(48,true)],[2169,2098,2167,1650]),
  ([(51,true)],[2170,2166,21]),
  ([],[2172,2171,461])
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL10001
namespace FLTrial.K9RefinedL10001
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,5,6,7,8,9,10] [⟨141,-1⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨155,-2⟩],
  .ray [0,2,3,5,6,7,8,9,11] [⟨141,-1⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨175,-1⟩],
  .ray [0,2,3,5,6,7,9,10,11] [⟨141,-1⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,3,5,7,8,9,10,11] [⟨141,-1⟩,⟨160,-1⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,4,6,7,8,9,10,11] [⟨127,-2⟩,⟨128,-2⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,3,5,6,7,8,9,12] [⟨141,-1⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨201,-2⟩],
  .ray [0,2,3,5,6,7,8,11,12] [⟨141,-1⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨202,-1⟩,⟨201,-2⟩],
  .ray [0,2,3,5,6,7,9,10,12] [⟨141,-1⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨177,-1⟩,⟨176,-2⟩,⟨201,-2⟩],
  .ray [0,2,3,5,7,8,9,10,12] [⟨141,-1⟩,⟨160,-1⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨201,-2⟩],
  .ray [0,2,5,7,8,9,10,11,12] [⟨180,-1⟩,⟨205,-1⟩,⟨129,-2⟩,⟨203,-1⟩,⟨204,-2⟩,⟨202,-1⟩,⟨201,-2⟩],
  .ray [0,3,4,7,8,9,10,11,12] [⟨161,-1⟩,⟨209,-1⟩,⟨210,-1⟩,⟨144,-3⟩,⟨208,-1⟩,⟨207,-1⟩,⟨206,-3⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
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
  .capacity [1,2,3,4,5]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [1,2,3,4,9],
  .capacity [1,2,3,4,10],
  .capacity [1,2,3,4,20],
  .capacity [1,2,3,5,14],
  .capacity [1,2,4,5,8],
  .capacity [1,2,4,5,9],
  .capacity [1,2,4,5,10],
  .capacity [1,2,4,5,13],
  .capacity [1,2,4,5,14],
  .capacity [1,2,4,5,20],
  .capacity [1,2,4,6,10],
  .capacity [1,2,4,7,10],
  .capacity [1,2,4,8,9],
  .capacity [1,2,4,8,10],
  .capacity [1,2,4,9,10],
  .capacity [1,2,4,9,13]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [1,2,4,9,14],
  .capacity [1,2,4,10,11],
  .capacity [1,2,4,10,13],
  .capacity [1,2,4,10,14],
  .capacity [1,2,4,10,15],
  .capacity [1,2,4,10,16],
  .capacity [1,2,4,10,17],
  .capacity [1,2,4,10,19],
  .capacity [1,2,4,10,20],
  .capacity [1,2,4,19,20],
  .capacity [1,2,5,6,14],
  .capacity [1,2,5,7,14],
  .capacity [1,2,5,8,14],
  .capacity [1,2,5,9,14],
  .capacity [1,2,5,10,13],
  .capacity [1,2,5,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [1,2,5,14,17],
  .capacity [1,2,5,14,18],
  .capacity [1,2,5,14,20],
  .capacity [1,2,14,19,20],
  .capacity [1,3,4,5,7],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,10],
  .capacity [1,3,4,5,12],
  .capacity [1,3,4,5,13],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,20],
  .capacity [1,3,4,6,10],
  .capacity [1,3,4,7,10],
  .capacity [1,3,4,8,9],
  .capacity [1,3,4,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [1,3,4,9,10],
  .capacity [1,3,4,9,13],
  .capacity [1,3,4,9,20],
  .capacity [1,3,4,10,12],
  .capacity [1,3,4,10,13],
  .capacity [1,3,4,10,16],
  .capacity [1,3,4,10,17],
  .capacity [1,3,4,10,20],
  .capacity [1,3,5,8,14],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,10,13],
  .capacity [1,3,5,10,14],
  .capacity [1,3,5,14,20],
  .capacity [1,3,5,19,20],
  .capacity [1,4,5,6,13]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,4,5,6,14],
  .capacity [1,4,5,7,14],
  .capacity [1,4,5,8,14],
  .capacity [1,4,5,9,10],
  .capacity [1,4,5,9,13],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,10,13],
  .capacity [1,4,5,10,14],
  .capacity [1,4,5,10,19],
  .capacity [1,4,5,10,20],
  .capacity [1,4,5,11,14],
  .capacity [1,4,5,12,14],
  .capacity [1,4,5,13,14],
  .capacity [1,4,5,13,15],
  .capacity [1,4,5,13,16],
  .capacity [1,4,5,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,4,5,13,19],
  .capacity [1,4,5,13,20],
  .capacity [1,4,5,14,17],
  .capacity [1,4,5,14,20],
  .capacity [1,4,6,9,13],
  .capacity [1,4,6,10,15],
  .capacity [1,4,6,10,16],
  .capacity [1,4,6,10,17],
  .capacity [1,4,6,10,20],
  .capacity [1,4,8,9,10],
  .capacity [1,4,8,9,14],
  .capacity [1,4,8,10,14],
  .capacity [1,4,9,10,13],
  .capacity [1,4,9,10,14],
  .capacity [1,4,9,10,20],
  .capacity [1,4,9,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,4,10,15,17],
  .capacity [1,4,10,16,19],
  .capacity [1,4,10,17,20],
  .capacity [1,4,10,19,20],
  .capacity [1,5,6,9,14],
  .capacity [1,5,6,10,14],
  .capacity [1,5,6,14,15],
  .capacity [1,5,6,14,17],
  .capacity [1,5,6,14,19],
  .capacity [1,5,7,9,14],
  .capacity [1,5,7,10,14],
  .capacity [1,5,7,14,19],
  .capacity [1,5,8,10,13],
  .capacity [1,5,8,10,14],
  .capacity [1,5,9,10,13],
  .capacity [1,5,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,5,9,14,16],
  .capacity [1,5,10,14,16],
  .capacity [1,5,10,14,17],
  .capacity [1,5,10,14,20],
  .capacity [1,5,14,16,17],
  .capacity [1,5,14,17,19],
  .capacity [2,3,4,5,6],
  .capacity [2,3,4,5,7],
  .capacity [2,3,4,5,8],
  .capacity [2,3,4,5,9],
  .capacity [2,3,4,5,10],
  .capacity [2,3,4,5,11],
  .capacity [2,3,4,5,13],
  .capacity [2,3,4,5,14],
  .capacity [2,3,4,5,17],
  .capacity [2,3,4,5,19]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [2,3,4,5,20],
  .capacity [2,3,4,6,10],
  .capacity [2,3,4,7,9],
  .capacity [2,3,4,7,10],
  .capacity [2,3,4,8,9],
  .capacity [2,3,4,8,10],
  .capacity [2,3,4,9,10],
  .capacity [2,3,4,9,13],
  .capacity [2,3,4,9,17],
  .capacity [2,3,4,9,19],
  .capacity [2,3,4,10,11],
  .capacity [2,3,4,10,12],
  .capacity [2,3,4,10,13],
  .capacity [2,3,4,10,17],
  .capacity [2,3,4,10,20],
  .capacity [2,3,4,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,3,5,6,14],
  .capacity [2,3,5,7,14],
  .capacity [2,3,5,8,14],
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,10,13],
  .capacity [2,3,5,10,14],
  .capacity [2,3,5,14,20],
  .capacity [2,4,5,6,8],
  .capacity [2,4,5,6,13],
  .capacity [2,4,5,6,14],
  .capacity [2,4,5,7,8],
  .capacity [2,4,5,7,9],
  .capacity [2,4,5,7,10],
  .capacity [2,4,5,7,13],
  .capacity [2,4,5,7,14],
  .capacity [2,4,5,7,20]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,4,5,8,9],
  .capacity [2,4,5,8,10],
  .capacity [2,4,5,8,13],
  .capacity [2,4,5,8,14],
  .capacity [2,4,5,8,19],
  .capacity [2,4,5,8,20],
  .capacity [2,4,5,9,10],
  .capacity [2,4,5,9,13],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,9,17],
  .capacity [2,4,5,9,19],
  .capacity [2,4,5,9,20],
  .capacity [2,4,5,10,13],
  .capacity [2,4,5,10,14],
  .capacity [2,4,5,10,20],
  .capacity [2,4,5,11,14]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [2,4,5,13,14],
  .capacity [2,4,5,13,19],
  .capacity [2,4,5,14,20],
  .capacity [2,4,6,7,10],
  .capacity [2,4,6,8,10],
  .capacity [2,4,6,9,10],
  .capacity [2,4,6,10,11],
  .capacity [2,4,6,10,19],
  .capacity [2,4,7,8,10],
  .capacity [2,4,7,9,10],
  .capacity [2,4,7,9,13],
  .capacity [2,4,7,10,11],
  .capacity [2,4,7,10,13],
  .capacity [2,4,7,10,14],
  .capacity [2,4,7,10,15],
  .capacity [2,4,7,10,17]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [2,4,7,19,20],
  .capacity [2,4,8,9,10],
  .capacity [2,4,8,10,11],
  .capacity [2,4,8,10,13],
  .capacity [2,4,8,10,14],
  .capacity [2,4,8,10,17],
  .capacity [2,4,8,10,19],
  .capacity [2,4,9,10,13],
  .capacity [2,4,9,10,14],
  .capacity [2,4,9,10,17],
  .capacity [2,4,9,13,16],
  .capacity [2,4,9,13,17],
  .capacity [2,4,9,19,20],
  .capacity [2,4,10,13,19],
  .capacity [2,4,17,19,20],
  .capacity [2,5,6,7,14]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [2,5,6,9,14],
  .capacity [2,5,6,10,13],
  .capacity [2,5,6,10,14],
  .capacity [2,5,6,14,19],
  .capacity [2,5,6,14,20],
  .capacity [2,5,7,10,14],
  .capacity [2,5,7,11,14],
  .capacity [2,5,7,14,20],
  .capacity [2,5,7,19,20],
  .capacity [2,5,8,9,14],
  .capacity [2,5,8,10,13],
  .capacity [2,5,8,10,14],
  .capacity [2,5,9,10,13],
  .capacity [2,5,9,10,14],
  .capacity [2,5,9,14,17],
  .capacity [2,5,9,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource15 : source15.all checkSource = true := by decide +kernel
noncomputable def source16 : List Source := [
  .capacity [2,5,10,11,14],
  .capacity [2,5,10,13,14],
  .capacity [2,5,10,13,17],
  .capacity [2,5,10,13,20],
  .capacity [2,5,10,14,16],
  .capacity [2,5,10,14,17],
  .capacity [2,5,10,14,20],
  .capacity [2,5,14,17,20],
  .capacity [2,9,14,19,20],
  .capacity [3,4,5,6,9],
  .capacity [3,4,5,6,10],
  .capacity [3,4,5,7,8],
  .capacity [3,4,5,7,9],
  .capacity [3,4,5,7,10],
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,7,19]
]
set_option maxHeartbeats 0 in
theorem oksource16 : source16.all checkSource = true := by decide +kernel
noncomputable def source17 : List Source := [
  .capacity [3,4,5,8,9],
  .capacity [3,4,5,8,10],
  .capacity [3,4,5,8,13],
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,19],
  .capacity [3,4,5,8,20],
  .capacity [3,4,5,9,10],
  .capacity [3,4,5,9,12],
  .capacity [3,4,5,9,13],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,17],
  .capacity [3,4,5,9,19],
  .capacity [3,4,5,9,20],
  .capacity [3,4,5,10,12],
  .capacity [3,4,5,10,13],
  .capacity [3,4,5,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource17 : source17.all checkSource = true := by decide +kernel
noncomputable def source18 : List Source := [
  .capacity [3,4,5,10,17],
  .capacity [3,4,5,10,19],
  .capacity [3,4,5,10,20],
  .capacity [3,4,5,11,14],
  .capacity [3,4,5,12,13],
  .capacity [3,4,5,12,14],
  .capacity [3,4,5,12,19],
  .capacity [3,4,5,13,14],
  .capacity [3,4,5,13,19],
  .capacity [3,4,5,13,20],
  .capacity [3,4,5,14,19],
  .capacity [3,4,6,8,10],
  .capacity [3,4,6,9,10],
  .capacity [3,4,6,10,12],
  .capacity [3,4,7,8,10],
  .capacity [3,4,7,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource18 : source18.all checkSource = true := by decide +kernel
noncomputable def source19 : List Source := [
  .capacity [3,4,7,10,12],
  .capacity [3,4,7,10,13],
  .capacity [3,4,7,10,17],
  .capacity [3,4,7,10,19],
  .capacity [3,4,7,10,20],
  .capacity [3,4,8,9,10],
  .capacity [3,4,8,9,13],
  .capacity [3,4,8,9,17],
  .capacity [3,4,8,9,20],
  .capacity [3,4,8,10,12],
  .capacity [3,4,8,10,13],
  .capacity [3,4,8,10,17],
  .capacity [3,4,8,10,20],
  .capacity [3,4,8,19,20],
  .capacity [3,4,9,10,12],
  .capacity [3,4,9,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource19 : source19.all checkSource = true := by decide +kernel
noncomputable def source20 : List Source := [
  .capacity [3,4,9,10,17],
  .capacity [3,4,9,10,20],
  .capacity [3,4,9,13,17],
  .capacity [3,4,9,13,20],
  .capacity [3,4,9,19,20],
  .capacity [3,4,10,12,17],
  .capacity [3,4,10,12,19],
  .capacity [3,4,10,12,20],
  .capacity [3,4,10,13,19],
  .capacity [3,4,10,13,20],
  .capacity [3,5,6,8,14],
  .capacity [3,5,7,9,14],
  .capacity [3,5,7,14,20],
  .capacity [3,5,8,9,14],
  .capacity [3,5,8,10,13],
  .capacity [3,5,8,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource20 : source20.all checkSource = true := by decide +kernel
noncomputable def source21 : List Source := [
  .capacity [3,5,8,12,14],
  .capacity [3,5,8,14,20],
  .capacity [3,5,9,10,13],
  .capacity [3,5,9,10,14],
  .capacity [3,5,9,12,14],
  .capacity [3,5,10,13,19],
  .capacity [3,5,10,14,16],
  .capacity [3,9,14,19,20],
  .capacity [4,5,6,9,14],
  .capacity [4,5,7,9,14],
  .capacity [4,5,7,10,14],
  .capacity [4,5,7,13,14],
  .capacity [4,5,8,9,13],
  .capacity [4,5,8,9,14],
  .capacity [4,5,8,10,14],
  .capacity [4,5,8,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource21 : source21.all checkSource = true := by decide +kernel
noncomputable def source22 : List Source := [
  .capacity [4,5,8,14,20],
  .capacity [4,5,9,10,13],
  .capacity [4,5,9,10,14],
  .capacity [4,5,9,13,14],
  .capacity [4,5,9,13,17],
  .capacity [4,5,9,13,20],
  .capacity [4,5,9,14,20],
  .capacity [4,5,10,13,14],
  .capacity [4,5,10,13,17],
  .capacity [4,5,10,13,19],
  .capacity [4,5,10,14,16],
  .capacity [4,5,10,14,19],
  .capacity [4,5,10,14,20],
  .capacity [4,5,10,17,20],
  .capacity [4,5,13,14,19],
  .capacity [4,6,8,10,20]
]
set_option maxHeartbeats 0 in
theorem oksource22 : source22.all checkSource = true := by decide +kernel
noncomputable def source23 : List Source := [
  .capacity [4,6,9,10,13],
  .capacity [4,7,9,10,13],
  .capacity [4,8,10,13,20],
  .capacity [4,9,10,13,17],
  .capacity [4,9,13,16,17],
  .capacity [4,9,13,16,20],
  .capacity [4,9,13,19,20],
  .capacity [4,9,14,19,20],
  .capacity [5,7,9,10,13],
  .capacity [5,7,9,10,14],
  .capacity [5,7,9,14,19],
  .capacity [5,8,9,10,13],
  .capacity [5,8,9,10,14],
  .capacity [5,8,10,14,20],
  .capacity [5,9,10,14,16],
  .capacity [5,9,10,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource23 : source23.all checkSource = true := by decide +kernel
noncomputable def source24 : List Source := [
  .capacity [5,10,14,16,19],
  .capacity [5,10,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource24 : source24.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14,source15,source16,source17,source18,source19,source20,source21,source22,source23,source24].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact of_decide_eq_true (List.all_eq_true.mp oksource19 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource20 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource21 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource22 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource23 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource24 s hm)
noncomputable def units : List Lit := [(1,true),(7,false),(12,false),(19,false),(141,true)]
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

end FLTrial.K9RefinedL10001

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL10001_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10001_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10001_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10001_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10001.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10001_141 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10001.rows 222 (fun j => gap a j) (flagAssign a 9 222) 141 = true ↔ 3 * a 1 = 2 * a 2 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10001.rows 222 a h0
    (flagAssign a 9 222) [(1,3),(2,-2)] (by decide) ⟨141,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL10001 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ 3 * a 1 = 2 * a 2)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hb
  apply FLTrial.K9RefinedL10001.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,true), (7,false), (12,false), (19,false), (141,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact (br_K9RefinedL10001_1 a h0).2 c0
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL10001_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL10001_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL10001_19 a h0).1 h))
  · exact (br_K9RefinedL10001_141 a h0).2 c4

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1_H4_R1.H2 := FLTrial.Step.S9_K9RefinedL10001
