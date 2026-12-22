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
namespace FLTrial.K9RefinedL11100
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
  scl [-140,-139,-138,-137,-136,-149,-148],
  scl [-140,-139,-138,-137,-136,-149,-168],
  scl [-140,-139,-138,-137,-136,-169,-168],
  scl [-140,-139,-138,-137,-150,-169,-168],
  scl [-154,-153,-152,-151,-150,-169,-168],
  scl [-140,-139,-138,-137,-136,-149,-194],
  scl [-140,-139,-138,-137,-136,-169,-194],
  scl [-140,-139,-138,-137,-136,-195,-194],
  scl [-140,-139,-138,-137,-150,-169,-194],
  scl [-154,-153,-152,-151,-150,-169,-194],
  scl [-154,-153,-152,-151,-150,-195,-194],
  scl [-174,-171,-172,-173,-170,-195,-194],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51]
]
noncomputable def baseTableC1 : List Clause := [
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-226,-227,-228,-229,-230],
  scl [-226,-227,-228,-229,-231],
  scl [-226,-227,-228,-229,-232],
  scl [-226,-227,-228,-229,-233],
  scl [-226,-227,-228,-229,-235],
  scl [-226,-227,-228,-229,-236],
  scl [-226,-227,-228,-229,-237],
  scl [-226,-227,-228,-229,-240],
  scl [-226,-227,-228,-229,-242],
  scl [-226,-227,-228,-229,-243],
  scl [-226,-227,-228,-230,-231],
  scl [-226,-227,-228,-230,-232]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-226,-227,-228,-230,-233],
  scl [-226,-227,-228,-230,-237],
  scl [-226,-227,-228,-230,-239],
  scl [-226,-227,-228,-230,-240],
  scl [-226,-227,-228,-230,-242],
  scl [-226,-227,-228,-231,-232],
  scl [-226,-227,-228,-231,-233],
  scl [-226,-227,-228,-231,-235],
  scl [-226,-227,-228,-231,-236],
  scl [-226,-227,-228,-231,-237],
  scl [-226,-227,-228,-231,-239],
  scl [-226,-227,-228,-231,-240],
  scl [-226,-227,-228,-231,-242],
  scl [-226,-227,-228,-231,-243],
  scl [-226,-227,-228,-232,-233],
  scl [-226,-227,-228,-232,-236],
  scl [-226,-227,-228,-232,-237],
  scl [-226,-227,-228,-232,-240],
  scl [-226,-227,-228,-232,-242],
  scl [-226,-227,-228,-232,-243]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-226,-227,-228,-233,-236],
  scl [-226,-227,-228,-233,-237],
  scl [-226,-227,-228,-233,-240],
  scl [-226,-227,-228,-233,-242],
  scl [-226,-227,-228,-233,-243],
  scl [-226,-227,-228,-235,-237],
  scl [-226,-227,-228,-235,-239],
  scl [-226,-227,-228,-236,-240],
  scl [-226,-227,-228,-236,-243],
  scl [-226,-227,-228,-237,-239],
  scl [-226,-227,-228,-237,-240],
  scl [-226,-227,-228,-237,-242],
  scl [-226,-227,-228,-239,-240],
  scl [-226,-227,-228,-240,-243],
  scl [-226,-227,-229,-230,-233],
  scl [-226,-227,-229,-231,-233],
  scl [-226,-227,-229,-232,-233],
  scl [-226,-227,-229,-233,-235],
  scl [-226,-227,-229,-233,-236],
  scl [-226,-227,-229,-233,-242]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-226,-227,-229,-233,-243],
  scl [-226,-227,-230,-231,-233],
  scl [-226,-227,-230,-232,-233],
  scl [-226,-227,-230,-233,-235],
  scl [-226,-227,-230,-233,-236],
  scl [-226,-227,-230,-233,-242],
  scl [-226,-227,-230,-233,-243],
  scl [-226,-227,-231,-232,-233],
  scl [-226,-227,-231,-233,-235],
  scl [-226,-227,-231,-233,-236],
  scl [-226,-227,-231,-233,-239],
  scl [-226,-227,-231,-233,-243],
  scl [-226,-227,-231,-242,-243],
  scl [-226,-227,-232,-233,-235],
  scl [-226,-227,-232,-233,-236],
  scl [-226,-227,-232,-233,-237],
  scl [-226,-227,-232,-233,-239],
  scl [-226,-227,-232,-233,-242],
  scl [-226,-227,-232,-233,-243],
  scl [-226,-227,-233,-235,-242]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-226,-227,-233,-235,-243],
  scl [-226,-227,-233,-236,-237],
  scl [-226,-227,-233,-236,-242],
  scl [-226,-227,-233,-236,-243],
  scl [-226,-227,-233,-239,-242],
  scl [-226,-228,-229,-233,-237],
  scl [-226,-228,-229,-237,-240],
  scl [-226,-228,-230,-232,-237],
  scl [-226,-228,-230,-233,-237],
  scl [-226,-228,-230,-237,-243],
  scl [-226,-228,-231,-233,-237],
  scl [-226,-228,-232,-233,-237],
  scl [-226,-228,-232,-237,-240],
  scl [-226,-228,-233,-236,-237],
  scl [-226,-228,-233,-236,-240],
  scl [-226,-228,-233,-237,-240],
  scl [-226,-228,-233,-240,-243],
  scl [-226,-232,-237,-242,-243],
  scl [-227,-228,-229,-230,-231],
  scl [-227,-228,-229,-230,-233]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-227,-228,-229,-230,-236],
  scl [-227,-228,-229,-230,-237],
  scl [-227,-228,-229,-230,-239],
  scl [-227,-228,-229,-231,-232],
  scl [-227,-228,-229,-231,-236],
  scl [-227,-228,-229,-231,-237],
  scl [-227,-228,-229,-232,-233],
  scl [-227,-228,-229,-232,-236],
  scl [-227,-228,-229,-232,-237],
  scl [-227,-228,-229,-232,-240],
  scl [-227,-228,-229,-233,-236],
  scl [-227,-228,-229,-233,-237],
  scl [-227,-228,-229,-233,-240],
  scl [-227,-228,-229,-233,-243],
  scl [-227,-228,-229,-236,-237],
  scl [-227,-228,-229,-236,-240],
  scl [-227,-228,-229,-237,-240],
  scl [-227,-228,-229,-240,-243],
  scl [-227,-228,-230,-231,-232],
  scl [-227,-228,-230,-231,-233]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-227,-228,-230,-231,-236],
  scl [-227,-228,-230,-231,-237],
  scl [-227,-228,-230,-231,-239],
  scl [-227,-228,-230,-232,-233],
  scl [-227,-228,-230,-232,-236],
  scl [-227,-228,-230,-232,-237],
  scl [-227,-228,-230,-232,-240],
  scl [-227,-228,-230,-232,-242],
  scl [-227,-228,-230,-233,-236],
  scl [-227,-228,-230,-233,-237],
  scl [-227,-228,-230,-233,-239],
  scl [-227,-228,-230,-233,-240],
  scl [-227,-228,-230,-233,-242],
  scl [-227,-228,-230,-233,-243],
  scl [-227,-228,-230,-236,-237],
  scl [-227,-228,-230,-236,-240],
  scl [-227,-228,-230,-237,-239],
  scl [-227,-228,-230,-237,-240],
  scl [-227,-228,-230,-237,-242],
  scl [-227,-228,-231,-232,-233]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-227,-228,-231,-232,-236],
  scl [-227,-228,-231,-232,-237],
  scl [-227,-228,-231,-232,-240],
  scl [-227,-228,-231,-233,-236],
  scl [-227,-228,-231,-233,-237],
  scl [-227,-228,-231,-233,-239],
  scl [-227,-228,-231,-233,-240],
  scl [-227,-228,-231,-233,-242],
  scl [-227,-228,-231,-236,-240],
  scl [-227,-228,-231,-237,-240],
  scl [-227,-228,-231,-237,-242],
  scl [-227,-228,-231,-237,-243],
  scl [-227,-228,-231,-239,-240],
  scl [-227,-228,-232,-233,-235],
  scl [-227,-228,-232,-233,-236],
  scl [-227,-228,-232,-233,-237],
  scl [-227,-228,-232,-233,-239],
  scl [-227,-228,-232,-233,-240],
  scl [-227,-228,-232,-236,-237],
  scl [-227,-228,-232,-236,-240]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-227,-228,-232,-236,-242],
  scl [-227,-228,-232,-236,-243],
  scl [-227,-228,-232,-237,-240],
  scl [-227,-228,-232,-237,-242],
  scl [-227,-228,-232,-237,-243],
  scl [-227,-228,-233,-236,-237],
  scl [-227,-228,-233,-236,-240],
  scl [-227,-228,-233,-236,-242],
  scl [-227,-228,-233,-237,-240],
  scl [-227,-228,-233,-237,-243],
  scl [-227,-228,-233,-240,-243],
  scl [-227,-228,-236,-237,-240],
  scl [-227,-228,-236,-237,-242],
  scl [-227,-228,-236,-240,-243],
  scl [-227,-229,-230,-231,-233],
  scl [-227,-229,-230,-233,-239],
  scl [-227,-229,-231,-233,-243],
  scl [-227,-229,-232,-233,-236],
  scl [-227,-229,-232,-233,-237],
  scl [-227,-229,-232,-233,-239]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-227,-229,-233,-236,-239],
  scl [-227,-229,-233,-239,-243],
  scl [-227,-230,-231,-232,-233],
  scl [-227,-230,-231,-233,-236],
  scl [-227,-230,-231,-233,-239],
  scl [-227,-230,-231,-233,-241],
  scl [-227,-230,-231,-233,-242],
  scl [-227,-230,-232,-233,-236],
  scl [-227,-230,-232,-233,-237],
  scl [-227,-230,-232,-233,-239],
  scl [-227,-230,-233,-239,-242],
  scl [-227,-231,-232,-233,-236],
  scl [-227,-231,-232,-233,-237],
  scl [-227,-231,-232,-233,-242],
  scl [-227,-231,-233,-236,-239],
  scl [-227,-231,-233,-236,-242],
  scl [-227,-231,-233,-236,-243],
  scl [-227,-231,-233,-239,-242],
  scl [-227,-232,-233,-235,-237],
  scl [-227,-232,-233,-236,-237]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-227,-232,-233,-236,-239],
  scl [-227,-232,-233,-236,-242],
  scl [-227,-232,-236,-239,-243],
  scl [-227,-232,-236,-242,-243],
  scl [-227,-232,-237,-242,-243],
  scl [-228,-229,-230,-233,-237],
  scl [-228,-229,-231,-233,-237],
  scl [-228,-229,-232,-233,-237],
  scl [-228,-229,-232,-237,-240],
  scl [-228,-229,-233,-236,-240],
  scl [-228,-229,-233,-237,-240],
  scl [-228,-229,-237,-240,-242],
  scl [-228,-230,-231,-233,-237],
  scl [-228,-230,-231,-237,-240],
  scl [-228,-230,-232,-233,-237],
  scl [-228,-230,-232,-237,-240],
  scl [-228,-230,-233,-237,-240],
  scl [-228,-231,-232,-233,-237],
  scl [-228,-231,-232,-240,-242],
  scl [-228,-231,-233,-236,-240]
]
noncomputable def baseTableC12 : List Clause := [
  scl [-228,-231,-233,-237,-240],
  scl [-228,-231,-233,-237,-243],
  scl [-228,-232,-233,-236,-237],
  scl [-228,-232,-233,-236,-240],
  scl [-228,-232,-233,-237,-240],
  scl [-228,-232,-233,-237,-243],
  scl [-228,-233,-237,-242,-243],
  scl [1],
  scl [7],
  scl [12],
  scl [-19],
  scl [-128]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [48,47], ⟨0, 0, [(47,1),(48,1)]⟩),
  (scl [75,74], ⟨0, 0, [(74,1),(75,1)]⟩),
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [22,7], ⟨0, 0, [(7,-1),(22,1)]⟩),
  (scl [43,26,12,7], ⟨0, 0, [(7,1),(26,-1),(43,-1)]⟩),
  (scl [34,31,7], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [45,31,12,7], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [1,28,7,-128], ⟨128, 1, [(1,1),(7,1),(28,1)]⟩),
  (scl [51,21,7,-28], ⟨28, 1, [(7,-1),(21,1),(51,1)]⟩),
  (scl [1,24,16,12,7,-139], ⟨139, 1, [(1,1),(7,1),(12,1),(16,1),(24,-1)]⟩),
  (scl [1,24,16,12,7,-137], ⟨137, 1, [(1,1),(7,2),(12,2),(16,1),(24,-1)]⟩),
  (scl [1,24,16,12,7,-138], ⟨138, 1, [(1,1),(7,2),(12,1),(16,1),(24,-1)]⟩),
  (scl [1,24,16,12,7,-136], ⟨136, 1, [(1,1),(7,2),(12,2),(16,2),(24,-1)]⟩),
  (scl [24,16,12,7,-140], ⟨140, 1, [(7,1),(12,1),(16,1),(24,-1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [32,12], ⟨0, 0, [(12,-1),(32,1)]⟩),
  (scl [1,33,16,12,-128], ⟨128, 1, [(1,1),(12,1),(16,1),(33,-1)]⟩),
  (scl [-59,1,33], ⟨59, 1, [(1,1),(33,-1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [-60,1,34], ⟨60, 1, [(1,1),(34,-1)]⟩),
  (scl [-67,1,34,21,12], ⟨67, 1, [(1,1),(12,1),(21,-1),(34,-1)]⟩),
  (scl [-55,1,34,21], ⟨55, 1, [(1,-1),(21,1),(34,1)]⟩),
  (scl [16,7,-92], ⟨92, 1, [(7,1),(16,-1)]⟩),
  (scl [1,37,12,-128], ⟨128, 1, [(1,1),(12,1),(37,1)]⟩),
  (scl [23,12,-28], ⟨28, 1, [(12,1),(23,-1)]⟩),
  (scl [1,38,16,12,7,-138], ⟨138, 1, [(1,1),(7,1),(12,1),(16,1),(38,1)]⟩),
  (scl [1,38,16,12,7,-136], ⟨136, 1, [(1,1),(7,1),(12,2),(16,2),(38,1)]⟩),
  (scl [1,38,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(38,1)]⟩),
  (scl [1,38,16,12,7,-137], ⟨137, 1, [(1,1),(7,1),(12,2),(16,1),(38,1)]⟩),
  (scl [38,7,-24], ⟨24, 1, [(7,1),(38,-1)]⟩),
  (scl [43,27,12,7], ⟨0, 0, [(27,1),(43,-1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [48,25,21,12,7], ⟨0, 0, [(7,1),(12,1),(21,-1),(25,-1),(48,-1)]⟩),
  (scl [-75,47,1], ⟨75, 1, [(1,1),(47,-1)]⟩),
  (scl [-71,1,16], ⟨71, 1, [(1,1),(16,-1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [36,27], ⟨0, 0, [(27,1),(36,-1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [-61,1,12], ⟨61, 1, [(1,1),(12,-1)]⟩),
  (scl [75,-47,1], ⟨47, 1, [(1,1),(75,-1)]⟩),
  (scl [-65,46,1,16], ⟨65, 1, [(1,-1),(16,1),(46,1)]⟩),
  (scl [-77,46,1], ⟨77, 1, [(1,1),(46,-1)]⟩),
  (scl [94,47,1,21,7], ⟨0, 0, [(47,-1),(94,1)]⟩),
  (scl [95,47,1,7], ⟨0, 0, [(47,-1),(95,1)]⟩),
  (scl [-70,47,1,21,16], ⟨70, 1, [(1,1),(16,-1),(21,1),(47,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [-85,47,1,16,7], ⟨85, 1, [(1,1),(7,1),(16,-1),(47,-1)]⟩),
  (scl [39,24,7], ⟨0, 0, [(7,-1),(24,1),(39,1)]⟩),
  (scl [43,24,21,12,7], ⟨0, 0, [(7,-1),(12,-1),(21,1),(24,1),(43,1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [45,24,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-1),(24,-1),(45,-1)]⟩),
  (scl [46,25,12,7], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [51,25,20,17,7], ⟨0, 0, [(7,1),(17,1),(20,-1),(25,-1),(51,-1)]⟩),
  (scl [35,30,20,7], ⟨0, 0, [(7,1),(20,-2),(30,1),(35,1)]⟩),
  (scl [45,26,7], ⟨0, 0, [(7,1),(26,-1),(45,-1)]⟩),
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [81,1,18], ⟨0, 0, [(1,1),(18,-1),(81,-1)]⟩),
  (scl [102,50,1,7], ⟨0, 0, [(50,-1),(102,1)]⟩),
  (scl [51,25,20,16,12,7], ⟨0, 0, [(7,1),(12,1),(16,1),(20,-2),(25,-1),(51,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [51,140,20], ⟨0, 0, [(20,-2),(51,-1),(140,1)]⟩),
  (scl [-67,48,1,16], ⟨67, 1, [(1,1),(16,-1),(48,1)]⟩),
  (scl [74,140,50,49,1], ⟨0, 0, [(1,-1),(49,-1),(50,1),(74,-1),(140,1)]⟩),
  (scl [76,140,50,49,1], ⟨0, 0, [(1,-1),(49,-1),(50,1),(76,1),(140,2)]⟩),
  (scl [104,140,50,1,7], ⟨0, 0, [(1,-1),(7,-1),(50,1),(104,1),(140,1)]⟩),
  (scl [47,26,16,12,7], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [39,26,7], ⟨0, 0, [(7,1),(26,-1),(39,-1)]⟩),
  (scl [41,26,12,7], ⟨0, 0, [(26,-1),(41,1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [44,25,12,7], ⟨0, 0, [(7,1),(25,-1),(44,-1)]⟩),
  (scl [41,36,12], ⟨0, 0, [(36,1),(41,1)]⟩),
  (scl [73,1,39,16,12], ⟨0, 0, [(39,1),(73,1)]⟩),
  (scl [76,1,34,30,7], ⟨0, 0, [(1,-2),(7,1),(30,1),(34,1),(76,2)]⟩),
  (scl [80,47,1,34,30,7], ⟨0, 0, [(1,1),(47,-1),(80,-1)]⟩),
  (scl [49,36,16,12], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [46,36,16,12], ⟨0, 0, [(36,1),(46,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [49,35,16,12], ⟨0, 0, [(16,1),(35,-1),(49,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [74,81,41,16], ⟨0, 0, [(41,-1),(74,1),(81,1)]⟩),
  (scl [76,140,41,1,16], ⟨0, 0, [(1,-1),(16,-1),(41,1),(76,1),(140,1)]⟩),
  (scl [-70,41,1], ⟨70, 1, [(1,1),(41,-1)]⟩),
  (scl [-66,47,1,16], ⟨66, 1, [(1,-1),(16,1),(47,1)]⟩),
  (scl [-54,41,1,12], ⟨54, 1, [(1,-1),(12,1),(41,1)]⟩),
  (scl [140,47,1,16,12,7,-148], ⟨148, 1, [(1,1),(7,1),(12,1),(16,1),(47,1),(140,2)]⟩),
  (scl [74,80,140,41,16], ⟨0, 0, [(16,-1),(41,1),(74,-1),(80,-1),(140,1)]⟩),
  (scl [74,108,12,7], ⟨0, 0, [(7,1),(74,-1),(108,-1)]⟩),
  (scl [74,140,1,16,12,7,-168], ⟨168, 1, [(1,2),(7,1),(12,1),(16,1),(74,1),(140,2)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [140,12,7,-29], ⟨29, 1, [(7,-1),(12,-1),(140,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [45,12,-34], ⟨34, 1, [(12,1),(45,-1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [137,12,7,-139], ⟨139, 1, [(7,-1),(12,-1),(137,1)]⟩),
  (scl [70,140,137,-49,16,12,7], ⟨49, 1, [(7,1),(12,1),(16,1),(70,1),(137,-1),(140,1)]⟩),
  (scl [140,49,12,7,-114], ⟨114, 1, [(7,1),(12,1),(49,1),(140,-1)]⟩),
  (scl [73,137,21,16,12,7,-194], ⟨194, 1, [(7,-1),(12,-1),(16,1),(21,1),(73,1),(137,2)]⟩),
  (scl [73,-83,16,7], ⟨83, 1, [(7,-1),(16,1),(73,1)]⟩),
  (scl [73,137,16,12,7,-195], ⟨195, 1, [(7,-1),(12,-1),(16,1),(73,1),(137,2)]⟩),
  (scl [140,42,21,16,7,-101], ⟨101, 1, [(7,1),(16,1),(21,1),(42,-1),(140,-1)]⟩),
  (scl [139,12,7,-137], ⟨137, 1, [(7,1),(12,1),(139,1)]⟩),
  (scl [75,95,7], ⟨0, 0, [(75,1),(95,1)]⟩),
  (scl [95,55,16,12,7], ⟨0, 0, [(55,-1),(95,1)]⟩),
  (scl [56,99,21,16,12,7], ⟨0, 0, [(56,1),(99,-1)]⟩),
  (scl [42,21,12,-34], ⟨34, 1, [(12,1),(21,-1),(42,1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [73,61,42,16,12], ⟨0, 0, [(42,-1),(73,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [77,61,42,16,12], ⟨0, 0, [(16,1),(42,-1),(77,-1)]⟩),
  (scl [75,42,16], ⟨0, 0, [(16,1),(42,-1),(75,-1)]⟩),
  (scl [80,55,16,12], ⟨0, 0, [(12,1),(55,-1),(80,-1)]⟩),
  (scl [138,7,-139], ⟨139, 1, [(7,-1),(138,1)]⟩),
  (scl [79,102,7], ⟨0, 0, [(79,-1),(102,1)]⟩),
  (scl [79,116,12,7], ⟨0, 0, [(79,-1),(116,1)]⟩),
  (scl [79,117,12,7], ⟨0, 0, [(7,1),(79,-1),(117,-1)]⟩),
  (scl [79,118,140,12,7], ⟨0, 0, [(7,-1),(12,-1),(79,1),(118,1),(140,1)]⟩),
  (scl [79,119,139,12,7], ⟨0, 0, [(7,-1),(12,-1),(79,1),(119,1),(139,1)]⟩),
  (scl [80,103,7], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [80,102,7], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,104,140,7], ⟨0, 0, [(7,-1),(80,-1),(104,1),(140,1)]⟩),
  (scl [51,105,140,7], ⟨0, 0, [(7,-1),(51,-1),(105,1),(140,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [116,50,1,12,7], ⟨0, 0, [(50,-1),(116,1)]⟩),
  (scl [117,50,1,12,7], ⟨0, 0, [(12,1),(50,-1),(117,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [80,149,139,-194], ⟨194, 1, [(80,-1),(139,1),(149,1)]⟩),
  (scl [51,169,140,-194], ⟨194, 1, [(51,-1),(140,1),(169,1)]⟩),
  (scl [51,-78,148,139,16,12,7], ⟨78, 1, [(7,1),(12,1),(16,1),(51,-1),(139,2),(148,-1)]⟩),
  (scl [80,105,139,7], ⟨0, 0, [(7,-3),(80,-3),(105,3),(139,1)]⟩),
  (scl [51,149,140,-168], ⟨168, 1, [(51,-1),(140,1),(149,1)]⟩),
  (scl [104,118,12], ⟨0, 0, [(104,1),(118,-1)]⟩),
  (scl [104,-51,139,140,7], ⟨51, 1, [(7,-1),(104,1),(139,-1),(140,2)]⟩),
  (scl [105,20,7], ⟨0, 0, [(7,1),(20,-1),(105,-1)]⟩),
  (scl [66,-85,7], ⟨85, 1, [(7,1),(66,-1)]⟩),
  (scl [105,50,29,12], ⟨0, 0, [(29,1),(50,1),(105,1)]⟩),
  (scl [61,104,50,29], ⟨0, 0, [(29,1),(50,1),(61,-1),(104,1)]⟩),
  (scl [61,81,50,29,7], ⟨0, 0, [(29,1),(50,1),(61,-1),(81,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [33,29,17,7], ⟨0, 0, [(7,1),(17,-2),(29,1),(33,1)]⟩),
  (scl [44,29,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-2),(29,1),(44,-1)]⟩),
  (scl [74,55,12], ⟨0, 0, [(55,-1),(74,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [76,61,42,24,7], ⟨0, 0, [(24,-1),(42,1),(61,-1),(76,1)]⟩),
  (scl [73,61,25,12,7], ⟨0, 0, [(25,-1),(73,1)]⟩),
  (scl [60,73,12], ⟨0, 0, [(60,1),(73,1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩),
  (scl [50,27,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-3),(27,1),(50,1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [75,61,50,12], ⟨0, 0, [(12,-1),(50,1),(61,-1),(75,1)]⟩),
  (scl [74,61,50,17,12], ⟨0, 0, [(12,1),(17,-1),(50,-1),(61,1),(74,1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [60,74,50,30,7], ⟨0, 0, [(30,1),(50,1),(60,-1),(74,-1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (scl [50,27,16,12,7], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [127,12,7,-23], ⟨23, 1, [(7,1),(12,1),(127,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [-74,96,7], ⟨74, 1, [(7,1),(96,-1)]⟩),
  (scl [51,-74,100,7], ⟨74, 1, [(7,1),(51,-1),(100,-1)]⟩),
  (scl [45,25,7], ⟨0, 0, [(7,1),(25,-1),(45,-1)]⟩),
  (scl [44,24,7], ⟨0, 0, [(7,1),(24,-1),(44,-1)]⟩),
  (scl [64,24,7], ⟨0, 0, [(24,-1),(64,1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [76,50,44,1,17], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [76,1,18], ⟨0, 0, [(1,1),(18,-1),(76,-1)]⟩),
  (scl [77,1,18], ⟨0, 0, [(1,1),(18,-1),(77,-1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [44,35,12], ⟨0, 0, [(12,1),(35,-1),(44,-1)]⟩),
  (scl [33,29,18,7], ⟨0, 0, [(7,1),(18,-2),(29,1),(33,1)]⟩),
  (scl [44,34,12], ⟨0, 0, [(12,1),(34,-1),(44,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [80,1,18], ⟨0, 0, [(1,1),(18,-1),(80,-1)]⟩),
  (scl [94,49,1,7], ⟨0, 0, [(49,1),(94,1)]⟩),
  (scl [99,49,1,7], ⟨0, 0, [(49,1),(99,-1)]⟩),
  (scl [49,25,7], ⟨0, 0, [(7,1),(25,-1),(49,-1)]⟩),
  (scl [40,26,12,7], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [44,26,7], ⟨0, 0, [(7,1),(26,-1),(44,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [79,1,18], ⟨0, 0, [(1,1),(18,-2),(79,1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [47,45,21], ⟨0, 0, [(21,-1),(45,1),(47,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [47,34,21,16], ⟨0, 0, [(16,1),(21,-1),(34,-1),(47,1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [61,51,81,38,16], ⟨0, 0, [(38,1),(51,-1),(61,-1),(81,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [159,1,7], ⟨0, 0, [(1,1),(7,1),(159,-1)]⟩),
  (scl [76,97,7], ⟨0, 0, [(76,1),(97,-1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (scl [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (scl [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩),
  (scl [51,103,1], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [102,42,17,7], ⟨0, 0, [(7,1),(17,-1),(42,-1),(102,1)]⟩),
  (scl [70,17,7,-159], ⟨159, 1, [(7,1),(17,1),(70,1)]⟩),
  (scl [44,27,20], ⟨0, 0, [(27,1),(44,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [42,30,20], ⟨0, 0, [(20,-1),(30,1),(42,1)]⟩),
  (scl [-72,1,17], ⟨72, 1, [(1,1),(17,-1)]⟩),
  (scl [104,20,7], ⟨0, 0, [(7,1),(20,-1),(104,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [68,47,1], ⟨0, 0, [(1,-1),(47,1),(68,1)]⟩),
  (scl [66,46,1,21], ⟨0, 0, [(1,-1),(21,1),(46,1),(66,-1)]⟩),
  (scl [70,46,1], ⟨0, 0, [(1,-1),(46,1),(70,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,36,21], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [68,1,21], ⟨0, 0, [(1,-1),(21,1),(68,1)]⟩),
  (scl [77,41,1], ⟨0, 0, [(1,1),(41,-1),(77,-1)]⟩),
  (scl [74,45,1,21], ⟨0, 0, [(21,-1),(45,1),(74,1)]⟩),
  (scl [73,45,1], ⟨0, 0, [(45,1),(73,1)]⟩),
  (scl [73,42,1,21], ⟨0, 0, [(42,-1),(73,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [74,41,1,21], ⟨0, 0, [(1,1),(21,-1),(41,-1),(74,1)]⟩),
  (scl [73,41,1], ⟨0, 0, [(41,-1),(73,1)]⟩),
  (scl [72,74,50,49,44,1], ⟨0, 0, [(50,-1),(72,1),(74,1)]⟩),
  (scl [68,50,49,44,1], ⟨0, 0, [(1,-1),(50,1),(68,1)]⟩),
  (scl [80,48,1], ⟨0, 0, [(48,1),(80,-1)]⟩),
  (scl [79,48,1], ⟨0, 0, [(48,1),(79,1)]⟩),
  (scl [77,1,17], ⟨0, 0, [(1,1),(17,-1),(77,-1)]⟩),
  (scl [80,42,1,17], ⟨0, 0, [(1,1),(42,-1),(80,-1)]⟩),
  (scl [79,42,1,17], ⟨0, 0, [(1,1),(17,-1),(42,-1),(79,1)]⟩),
  (scl [85,100,44,21], ⟨0, 0, [(44,-1),(85,1),(100,-1)]⟩),
  (scl [72,90,47,44,1,21], ⟨0, 0, [(21,-1),(44,1),(47,1),(72,1),(90,-2)]⟩),
  (scl [103,47,1,7], ⟨0, 0, [(1,1),(47,-1),(103,-1)]⟩),
  (scl [96,47,1], ⟨0, 0, [(1,1),(47,-1),(96,-1)]⟩),
  (scl [100,1,17,7], ⟨0, 0, [(1,1),(7,1),(17,-2),(100,-1)]⟩),
  (scl [98,47,7], ⟨0, 0, [(7,-1),(47,1),(98,1)]⟩),
  (scl [80,43,1,17], ⟨0, 0, [(1,1),(17,-1),(43,1),(80,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [74,43,1], ⟨0, 0, [(43,1),(74,1)]⟩),
  (scl [95,48,1], ⟨0, 0, [(48,1),(95,1)]⟩),
  (scl [79,56,17], ⟨0, 0, [(17,-1),(56,1),(79,1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [74,80,17], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  (scl [98,21,7], ⟨0, 0, [(7,-1),(21,1),(98,1)]⟩),
  (scl [50,26,17], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [34,30,20], ⟨0, 0, [(20,-1),(30,1),(34,1)]⟩),
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [48,29,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-2),(29,1),(48,-1)]⟩),
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [41,27,12,7], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [35,31,20,7], ⟨0, 0, [(7,1),(20,-2),(31,1),(35,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [39,30,20,7], ⟨0, 0, [(7,1),(20,-1),(30,1),(39,-1)]⟩),
  (scl [43,39,20,12], ⟨0, 0, [(12,1),(20,-1),(39,1),(43,-1)]⟩),
  (scl [43,25,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-1),(25,-1),(43,-1)]⟩),
  (scl [49,30,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-2),(30,1),(49,-1)]⟩),
  (scl [73,56,16,12], ⟨0, 0, [(56,1),(73,1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [49,26,20,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-1),(26,-1),(49,-1)]⟩),
  (scl [44,36,12], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [102,33,20,17,12,7], ⟨0, 0, [(7,1),(17,-1),(20,-1),(102,1)]⟩),
  (scl [49,24,17,12,7], ⟨0, 0, [(7,1),(12,1),(17,-1),(24,-1),(49,-1)]⟩),
  (scl [48,24,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-1),(24,-1),(48,-1)]⟩),
  (scl [42,24,20,7], ⟨0, 0, [(7,1),(20,-1),(24,-1),(42,1)]⟩),
  (scl [49,24,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-1),(24,-1),(49,-1)]⟩),
  (scl [49,31,7], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [49,29,20,7], ⟨0, 0, [(7,1),(20,-1),(29,1),(49,-1)]⟩),
  (scl [49,30,20,7], ⟨0, 0, [(7,1),(20,-1),(30,1),(49,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [51,102,7], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [116,51,12,7], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [51,117,12,7], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [51,119,49,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-2),(119,-1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [51,24,20,17,12], ⟨0, 0, [(12,1),(17,1),(20,-1),(24,-1),(51,-1)]⟩),
  (scl [51,118,49,20,12], ⟨0, 0, [(12,1),(20,-1),(49,-1),(51,1),(118,-2)]⟩),
  (scl [48,35,12], ⟨0, 0, [(12,1),(35,-1),(48,-1)]⟩),
  (scl [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (scl [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (scl [102,1,24,20,17,12], ⟨0, 0, [(1,1),(20,-2),(102,1)]⟩),
  (scl [120,20,12], ⟨0, 0, [(12,1),(20,-1),(120,-1)]⟩),
  (scl [102,43,1,17,7], ⟨0, 0, [(1,1),(7,1),(17,-3),(43,1),(102,1)]⟩),
  (scl [94,45,1,7], ⟨0, 0, [(45,1),(94,1)]⟩),
  (scl [102,45,1,20,17,7], ⟨0, 0, [(1,1),(7,1),(20,-3),(45,1),(102,1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [40,35,20], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [40,36,20,12], ⟨0, 0, [(12,1),(20,-2),(36,1),(40,1)]⟩),
  (scl [40,27,20,12,7], ⟨0, 0, [(7,1),(12,1),(20,-3),(27,1),(40,1)]⟩),
  (scl [73,34,16,12], ⟨0, 0, [(34,-1),(73,1)]⟩),
  (scl [51,34,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-1),(34,-1),(51,-1)]⟩),
  (scl [77,1,20], ⟨0, 0, [(1,1),(20,-1),(77,-1)]⟩),
  (scl [73,1,20], ⟨0, 0, [(1,1),(20,-2),(73,1)]⟩),
  (scl [41,38,20,12], ⟨0, 0, [(12,1),(20,-2),(38,1),(41,1)]⟩),
  (scl [49,27,16,12], ⟨0, 0, [(27,1),(49,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [49,26,16,12], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [81,1,20], ⟨0, 0, [(1,1),(20,-1),(81,-1)]⟩),
  (scl [102,1,29,20,12,7], ⟨0, 0, [(1,1),(7,1),(20,-3),(102,1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [102,41,1,20,16,7], ⟨0, 0, [(1,1),(7,1),(20,-3),(102,1)]⟩),
  (scl [103,1,20,7], ⟨0, 0, [(1,1),(7,1),(20,-2),(103,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [75,99,7], ⟨0, 0, [(75,1),(99,-1)]⟩),
  (scl [81,50,1], ⟨0, 0, [(1,-1),(50,1),(81,1)]⟩),
  (scl [67,1,-42], ⟨42, 1, [(1,1),(67,-1)]⟩),
  (scl [72,51,1,-42], ⟨42, 1, [(1,1),(51,-1),(72,-1)]⟩),
  (scl [72,61,49,24,7], ⟨0, 0, [(7,1),(24,-1),(49,-1),(61,-1),(72,1)]⟩),
  (scl [1,34,24,21,-97], ⟨97, 1, [(1,1),(21,-1),(24,1),(34,-1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [96,42,1], ⟨0, 0, [(1,1),(42,-1),(96,-1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [73,1,17], ⟨0, 0, [(1,1),(17,-2),(73,1)]⟩),
  (scl [42,25,21,7], ⟨0, 0, [(7,1),(21,-1),(25,-1),(42,1)]⟩),
  (scl [48,42,1,30,12,7,-152], ⟨152, 1, [(1,1),(7,2),(12,1),(30,1),(42,1),(48,1)]⟩),
  (scl [48,42,1,30,12,7,-151], ⟨151, 1, [(1,1),(7,2),(12,2),(30,1),(42,1),(48,1)]⟩),
  (scl [48,42,1,30,12,7,-153], ⟨153, 1, [(1,1),(7,1),(12,1),(30,1),(42,1),(48,1)]⟩),
  (scl [48,42,1,30,12,7,-168], ⟨168, 1, [(1,1),(7,3),(12,3),(30,2),(42,3),(48,2)]⟩),
  (scl [48,42,1,30,12,7,-150], ⟨150, 1, [(1,1),(7,2),(12,2),(30,1),(42,2),(48,2)]⟩),
  (scl [-55,42,1,12], ⟨55, 1, [(1,-1),(12,1),(42,1)]⟩),
  (scl [48,42,30,12,7,-154], ⟨154, 1, [(7,1),(12,1),(30,1),(42,1),(48,1)]⟩),
  (scl [126,81,1,33,29,7], ⟨0, 0, [(1,-1),(29,1),(33,1),(81,1),(126,-1)]⟩),
  (scl [1,29,12,7,-137], ⟨137, 1, [(1,1),(7,2),(12,2),(29,1)]⟩),
  (scl [1,29,16,12,7,-136], ⟨136, 1, [(1,1),(7,2),(12,2),(16,1),(29,1)]⟩),
  (scl [-53,40,1,12], ⟨53, 1, [(1,-1),(12,1),(40,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [53,126,1,29,21,7], ⟨0, 0, [(21,-1),(29,1),(53,1),(126,-1)]⟩),
  (scl [122,1,29,21,12,7], ⟨0, 0, [(7,1),(21,-1),(29,1),(122,-1)]⟩),
  (scl [1,33,29,-90], ⟨90, 1, [(1,1),(29,-1),(33,-1)]⟩),
  (scl [-81,1,21], ⟨81, 1, [(1,1),(21,-1)]⟩),
  (scl [48,1,29,12,-97], ⟨97, 1, [(1,1),(12,-1),(29,-1),(48,1)]⟩),
  (scl [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (scl [71,1,-16], ⟨16, 1, [(1,1),(71,-1)]⟩),
  (scl [105,118,1,12], ⟨0, 0, [(105,1),(118,-1)]⟩),
  (scl [51,104,1,7,-139], ⟨139, 1, [(1,2),(7,1),(51,1),(104,-1)]⟩),
  (scl [140,16,12,-38], ⟨38, 1, [(12,-1),(16,-1),(140,1)]⟩),
  (scl [139,47,1,29,16,-148], ⟨148, 1, [(1,-2),(16,1),(29,-1),(47,1),(139,3)]⟩),
  (scl [120,-81,1,12], ⟨81, 1, [(1,1),(12,-1),(120,1)]⟩),
  (scl [97,1,21,-101], ⟨101, 1, [(1,-1),(21,1),(97,1)]⟩),
  (scl [122,1,33,21,7], ⟨0, 0, [(1,1),(21,-1),(122,-1)]⟩),
  (scl [112,43,1,25,21,16], ⟨0, 0, [(43,1),(112,-1)]⟩),
  (scl [-67,45,1,21], ⟨67, 1, [(1,1),(21,-1),(45,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [61,152,1,-151], ⟨151, 1, [(1,1),(61,-1),(152,1)]⟩),
  (scl [36,21,7,-31], ⟨31, 1, [(7,-1),(21,1),(36,1)]⟩),
  (scl [56,1,21,7,-25], ⟨25, 1, [(1,1),(7,1),(21,-1),(56,-1)]⟩),
  (scl [35,21,7,-25], ⟨25, 1, [(7,1),(21,-1),(35,1)]⟩),
  (scl [29,16,7,-38], ⟨38, 1, [(7,1),(16,-1),(29,1)]⟩),
  (scl [152,1,7,-154], ⟨154, 1, [(1,-1),(7,-1),(152,1)]⟩),
  (scl [152,7,-153], ⟨153, 1, [(7,-1),(152,1)]⟩),
  (scl [75,1,21,16,-41], ⟨41, 1, [(1,1),(16,1),(21,-1),(75,-1)]⟩),
  (scl [44,1,16,-128], ⟨128, 1, [(1,1),(16,1),(44,1)]⟩),
  (scl [-56,43,1,12], ⟨56, 1, [(1,1),(12,-1),(43,1)]⟩),
  (scl [78,1,-19], ⟨19, 1, [(1,1),(78,-1)]⟩),
  (scl [139,137,46,1,16,-169], ⟨169, 1, [(1,-1),(16,1),(46,1),(137,1),(139,1)]⟩),
  (scl [-74,46,1,21], ⟨74, 1, [(1,-1),(21,1),(46,1)]⟩),
  (scl [92,1,30,16,12,-150], ⟨150, 1, [(1,1),(12,2),(16,4),(30,1),(92,2)]⟩),
  (scl [92,1,34,30,16,12,-169], ⟨169, 1, [(1,1),(12,2),(16,5),(30,2),(34,1),(92,3)]⟩),
  (scl [92,1,30,16,12,-153], ⟨153, 1, [(1,1),(12,1),(16,2),(30,1),(92,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [92,1,30,16,12,-152], ⟨152, 1, [(1,1),(12,1),(16,3),(30,1),(92,2)]⟩),
  (scl [92,1,29,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(29,1),(92,1)]⟩),
  (scl [34,12,-45], ⟨45, 1, [(12,1),(34,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [83,1,36,21,12], ⟨0, 0, [(36,1),(83,1)]⟩),
  (scl [83,1,35,21,12], ⟨0, 0, [(35,-1),(83,1)]⟩),
  (scl [61,174,12,7,-172], ⟨172, 1, [(7,1),(12,1),(61,1),(174,1)]⟩),
  (scl [61,174,12,7,-173], ⟨173, 1, [(7,1),(12,2),(61,1),(174,1)]⟩),
  (scl [61,174,12,-171], ⟨171, 1, [(12,1),(61,1),(174,1)]⟩),
  (scl [30,16,12,7,-154], ⟨154, 1, [(7,1),(12,1),(16,1),(30,1)]⟩),
  (scl [71,74,39,21,16,12], ⟨0, 0, [(21,-1),(39,1),(74,1)]⟩),
  (scl [25,7,-39], ⟨39, 1, [(7,1),(25,-1)]⟩),
  (scl [138,12,-137], ⟨137, 1, [(12,1),(138,1)]⟩),
  (scl [138,16,12,-136], ⟨136, 1, [(12,1),(16,1),(138,1)]⟩),
  (scl [77,1,-46], ⟨46, 1, [(1,1),(77,-1)]⟩),
  (scl [114,1,12,-100], ⟨100, 1, [(1,1),(12,-1),(114,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [77,107,21,12], ⟨0, 0, [(21,-1),(77,1),(107,1)]⟩),
  (scl [77,106,12], ⟨0, 0, [(77,1),(106,1)]⟩),
  (scl [-70,49,1,16], ⟨70, 1, [(1,1),(16,-1),(49,1)]⟩),
  (scl [169,21,-168], ⟨168, 1, [(21,1),(169,1)]⟩),
  (scl [111,21,12], ⟨0, 0, [(12,-1),(21,1),(111,1)]⟩),
  (scl [-112,94,12], ⟨112, 1, [(12,1),(94,-1)]⟩),
  (scl [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩),
  (scl [139,1,-140], ⟨140, 1, [(1,-1),(139,1)]⟩),
  (scl [100,1,25,16,12,7,-170], ⟨170, 1, [(1,2),(7,3),(12,2),(16,2),(25,-1),(100,-1)]⟩),
  (scl [100,1,25,16,12,7,-174], ⟨174, 1, [(1,1),(7,2),(12,1),(16,1),(25,-1),(100,-1)]⟩),
  (scl [100,1,25,16,12,7,-195], ⟨195, 1, [(1,3),(7,4),(12,2),(16,2),(25,-1),(100,-2)]⟩),
  (scl [100,1,25,21,16,12,7,-194], ⟨194, 1, [(1,3),(7,4),(12,2),(16,2),(21,1),(25,-1),(100,-2)]⟩),
  (scl [109,154,46,1,21,12,7], ⟨0, 0, [(1,-1),(7,-1),(12,-1),(46,1),(109,1),(154,1)]⟩),
  (scl [113,154,46,1,12,7], ⟨0, 0, [(1,-1),(7,-1),(12,-1),(46,1),(113,1),(154,1)]⟩),
  (scl [110,154,46,21,12,7], ⟨0, 0, [(7,-1),(12,-1),(46,1),(110,1),(154,1)]⟩),
  (scl [115,154,46,12], ⟨0, 0, [(12,-1),(46,1),(115,1),(154,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [154,41,1,12,7,-195], ⟨195, 1, [(1,1),(7,1),(12,1),(41,1),(154,2)]⟩),
  (scl [154,1,16,12,7,-150], ⟨150, 1, [(1,1),(7,1),(12,1),(16,1),(154,1)]⟩),
  (scl [154,45,1,12,7,-169], ⟨169, 1, [(1,1),(7,1),(12,1),(45,-1),(154,2)]⟩),
  (scl [100,45,1,16,7,-152], ⟨152, 1, [(1,2),(7,2),(16,1),(45,1),(100,-1)]⟩),
  (scl [101,7,-19], ⟨19, 1, [(7,1),(101,-1)]⟩),
  (scl [100,41,1,12,7,-38], ⟨38, 1, [(1,1),(7,1),(12,-1),(41,-1),(100,-1)]⟩),
  (scl [91,41,1,-28], ⟨28, 1, [(1,1),(41,-1),(91,-1)]⟩),
  (scl [100,41,1,16,7,-138], ⟨138, 1, [(1,2),(7,2),(16,1),(41,-1),(100,-1)]⟩),
  (scl [99,47,21,7], ⟨0, 0, [(21,1),(47,-1),(99,-1)]⟩),
  (scl [51,21,12,-37], ⟨37, 1, [(12,-1),(21,1),(51,1)]⟩),
  (scl [34,29,16,7,-19], ⟨19, 1, [(7,1),(16,-1),(29,1),(34,1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [70,139,12,7,-149], ⟨149, 1, [(7,1),(12,1),(70,-1),(139,2)]⟩),
  (scl [65,139,12,7,-169], ⟨169, 1, [(7,1),(12,1),(65,1),(139,2)]⟩),
  (scl [139,7,-138], ⟨138, 1, [(7,1),(139,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [70,139,21,12,7,-148], ⟨148, 1, [(7,1),(12,1),(21,1),(70,-1),(139,2)]⟩),
  (scl [44,16,7,-28], ⟨28, 1, [(7,-1),(16,1),(44,1)]⟩),
  (scl [61,81,29,21,7,-138], ⟨138, 1, [(7,2),(21,2),(29,1),(61,-1),(81,2)]⟩),
  (scl [61,81,29,21,7,-140], ⟨140, 1, [(7,1),(21,1),(29,1),(61,-1),(81,1)]⟩),
  (scl [70,61,41,29,7,-149], ⟨149, 1, [(7,3),(29,2),(41,5),(61,-3),(70,4)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [126,47,17], ⟨0, 0, [(17,-1),(47,1),(126,1)]⟩),
  (scl [-71,47,41,1,21], ⟨71, 1, [(1,1),(21,-1),(41,-1),(47,1)]⟩),
  (scl [169,140,46,44,1,12,7], ⟨0, 0, [(1,1),(7,1),(44,-1),(46,1),(140,3),(169,-1)]⟩),
  (scl [72,140,46,44,1], ⟨0, 0, [(1,-1),(44,-1),(46,1),(72,1),(140,2)]⟩),
  (scl [40,27,21,12,7], ⟨0, 0, [(27,1),(40,1)]⟩),
  (scl [51,26,12], ⟨0, 0, [(12,1),(26,-1),(51,-1)]⟩),
  (scl [69,59], ⟨0, 0, [(59,1),(69,-1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [24,7,-38], ⟨38, 1, [(7,1),(24,-1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [70,90,49,7], ⟨0, 0, [(49,-1),(70,1),(90,-1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩),
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (scl [140,38,12,-16], ⟨16, 1, [(12,-1),(38,-1),(140,1)]⟩),
  (scl [1,21,12,7,123], ⟨0, 0, [(7,1),(21,-1),(123,-1)]⟩),
  (scl [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (scl [124,21,12,7], ⟨0, 0, [(12,1),(21,-1),(124,-1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [47,38,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(38,1),(47,1)]⟩),
  (scl [75,66,33,29], ⟨0, 0, [(29,1),(33,1),(66,-1),(75,-1)]⟩),
  (scl [75,-49,1,21], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  (scl [74,65,1,33,21,12,-128], ⟨128, 1, [(1,1),(12,1),(21,1),(33,-1),(65,1),(74,-1)]⟩),
  (scl [72,74,33,21,12], ⟨0, 0, [(21,-1),(72,1),(74,1)]⟩),
  (scl [40,36,21,12], ⟨0, 0, [(36,1),(40,1)]⟩),
  (scl [40,25], ⟨0, 0, [(25,-1),(40,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [94,48,1,21,7], ⟨0, 0, [(48,1),(94,1)]⟩),
  (scl [99,48,1,21,7], ⟨0, 0, [(48,1),(99,-1)]⟩),
  (scl [94,140,1,17,7], ⟨0, 0, [(1,1),(7,1),(17,-5),(94,1),(140,1)]⟩),
  (scl [99,140,1,17,7], ⟨0, 0, [(1,1),(7,1),(17,-4),(99,-1),(140,1)]⟩),
  (scl [138,140,33,-150], ⟨150, 1, [(33,1),(138,1),(140,1)]⟩),
  (scl [74,1,31,21,12,7], ⟨0, 0, [(21,-1),(31,1),(74,1)]⟩),
  (scl [72,46,1,24,12,7], ⟨0, 0, [(1,-1),(46,1),(72,1)]⟩),
  (scl [112,46,1,12,7], ⟨0, 0, [(12,1),(46,-1),(112,-1)]⟩),
  (scl [65,46,1,24,12,7,-137], ⟨137, 1, [(1,2),(7,2),(12,2),(24,-1),(46,-1),(65,1)]⟩),
  (scl [65,100,24,12], ⟨0, 0, [(24,-1),(65,1),(100,1)]⟩),
  (scl [70,49,1,24,12,7,-137], ⟨137, 1, [(1,2),(7,2),(12,2),(24,-1),(49,1),(70,-1)]⟩),
  (scl [126,-70,49,1,21], ⟨70, 1, [(1,1),(21,-1),(49,1),(126,-1)]⟩),
  (scl [122,1,24,21], ⟨0, 0, [(1,1),(21,-1),(122,-1)]⟩),
  (scl [121,1,21,12,7], ⟨0, 0, [(21,-1),(121,1)]⟩),
  (scl [74,1,21,-46], ⟨46, 1, [(1,1),(21,-1),(74,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [81,1,-21], ⟨21, 1, [(1,1),(81,-1)]⟩),
  (scl [54,126,-75,12], ⟨75, 1, [(12,1),(54,-1),(126,1)]⟩),
  (scl [56,95,16,12,7], ⟨0, 0, [(56,1),(95,1)]⟩),
  (scl [75,105,-70,16,7], ⟨70, 1, [(7,1),(16,-1),(75,1),(105,-1)]⟩),
  (scl [103,50,7], ⟨0, 0, [(7,1),(50,-1),(103,-1)]⟩),
  (scl [79,55,17,12], ⟨0, 0, [(12,1),(17,-1),(55,-1),(79,1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [49,38,17,12], ⟨0, 0, [(12,1),(17,-1),(38,1),(49,-1)]⟩),
  (scl [77,34,12], ⟨0, 0, [(12,1),(34,-1),(77,-1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [51,49,35,29,12], ⟨0, 0, [(12,1),(29,1),(35,-1),(49,-1),(51,-1)]⟩),
  (scl [51,29,18,12], ⟨0, 0, [(12,1),(18,-1),(29,1),(51,-1)]⟩),
  (scl [51,27,12], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [51,49,42,38,12], ⟨0, 0, [(12,1),(38,1),(42,-1),(49,-1),(51,-1)]⟩),
  (scl [51,30,18,12], ⟨0, 0, [(12,1),(18,-1),(30,1),(51,-1)]⟩),
  (scl [99,46,7], ⟨0, 0, [(7,1),(46,-1),(99,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [94,46,7], ⟨0, 0, [(46,-1),(94,1)]⟩),
  (scl [51,59,66,46,29,12,7], ⟨0, 0, [(7,1),(12,-1),(29,1),(46,2),(59,-2),(66,-2)]⟩),
  (scl [51,59,68,46,29,12,7], ⟨0, 0, [(12,-1),(46,1),(59,-1),(68,1)]⟩),
  (scl [72,59,49,29,12,7], ⟨0, 0, [(7,1),(12,-1),(29,1),(59,-2),(72,2)]⟩),
  (scl [51,59,68,49,29,12,7], ⟨0, 0, [(7,1),(12,-1),(29,1),(59,-2),(68,2)]⟩),
  (scl [51,49,24,18,12,7], ⟨0, 0, [(7,1),(12,1),(18,-1),(24,-1),(51,-1)]⟩),
  (scl [97,47,1,29,12], ⟨0, 0, [(1,-1),(29,1),(47,1),(97,1)]⟩),
  (scl [51,47,1,34,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(34,-1),(47,1),(51,1)]⟩),
  (scl [75,66,24,12,7,-140], ⟨140, 1, [(7,1),(12,1),(24,-1),(66,1),(75,1)]⟩),
  (scl [71,153,47,12,7,-194], ⟨194, 1, [(7,1),(12,1),(47,1),(71,-1),(153,2)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [80,104,154,7], ⟨0, 0, [(7,-1),(80,-1),(104,1),(154,1)]⟩),
  (scl [80,105,1,7], ⟨0, 0, [(1,1),(7,-1),(80,-1),(105,1)]⟩),
  (scl [153,42,1,12,7,-168], ⟨168, 1, [(1,-1),(7,1),(12,1),(42,1),(153,2)]⟩),
  (scl [119,153,50,1,12,7], ⟨0, 0, [(1,-1),(7,-1),(12,-1),(50,1),(119,1),(153,1)]⟩),
  (scl [140,44,1,7,-90], ⟨90, 1, [(1,1),(7,1),(44,1),(140,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [74,68,24,12,7], ⟨0, 0, [(68,1),(74,1)]⟩),
  (scl [46,31,12,7], ⟨0, 0, [(31,1),(46,1)]⟩),
  (scl [50,46,26,12,7], ⟨0, 0, [(26,-1),(46,1),(50,1)]⟩),
  (scl [50,49,26,12,7], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [74,65,50,24,12,7], ⟨0, 0, [(24,-1),(50,1),(65,1),(74,-1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [75,36], ⟨0, 0, [(36,1),(75,-1)]⟩),
  (scl [100,46,1,7,-127], ⟨127, 1, [(1,1),(7,1),(46,-1),(100,-1)]⟩),
  (scl [98,50,46,7], ⟨0, 0, [(7,-1),(46,1),(50,1),(98,1)]⟩),
  (scl [95,50,46,1,7,-128], ⟨128, 1, [(1,2),(7,1),(46,-1),(50,-1),(95,1)]⟩),
  (scl [97,50,46,1,7], ⟨0, 0, [(1,-1),(7,-1),(46,1),(50,1),(97,1)]⟩),
  (scl [74,50,46,1], ⟨0, 0, [(1,-1),(46,1),(50,1),(74,-1)]⟩),
  (scl [46,26,16,12], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [48,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [80,54,47,41,38,12], ⟨0, 0, [(38,1),(41,1),(47,-1),(80,-1)]⟩),
  (scl [54,47,41,38,21,12,7,-149], ⟨149, 1, [(7,1),(12,4),(21,2),(38,2),(41,4),(47,-2),(54,-1)]⟩),
  (scl [34,24,7,-19], ⟨19, 1, [(7,1),(24,-1),(34,1)]⟩),
  (scl [73,48,21], ⟨0, 0, [(48,1),(73,1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [74,50,41,1,16,-128], ⟨128, 1, [(1,2),(16,1),(41,-1),(50,-1),(74,1)]⟩),
  (scl [66,47,1,17], ⟨0, 0, [(1,1),(17,-1),(47,-1),(66,1)]⟩),
  (scl [74,65,50,33,12], ⟨0, 0, [(33,-1),(50,1),(65,1),(74,-1)]⟩),
  (scl [70,1,33,12,-19], ⟨19, 1, [(1,1),(12,1),(33,-1),(70,-1)]⟩),
  (scl [72,46,1,33,12], ⟨0, 0, [(1,-1),(46,1),(72,1)]⟩),
  (scl [65,46,1,33,12,-127], ⟨127, 1, [(1,1),(12,1),(33,-1),(46,-1),(65,1)]⟩),
  (scl [68,50,46,1,33,12], ⟨0, 0, [(1,-1),(46,1),(50,1),(68,1)]⟩),
  (scl [66,50,46,1,33,12], ⟨0, 0, [(1,-1),(46,1),(50,1),(66,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [46,27,16], ⟨0, 0, [(27,1),(46,1)]⟩),
  (scl [99,34,16,12,7], ⟨0, 0, [(12,1),(34,-1),(99,-1)]⟩),
  (scl [70,74,80,1,16,-127], ⟨127, 1, [(1,-1),(16,1),(70,1),(74,1),(80,1)]⟩),
  (scl [49,48], ⟨0, 0, [(48,1),(49,-1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [104,50,49,1,33,17,12,7], ⟨0, 0, [(1,1),(7,1),(17,-1),(49,-1),(50,-1),(104,-1)]⟩),
  (scl [104,97,50,41,1,16,7], ⟨0, 0, [(97,1),(104,-1)]⟩),
  (scl [104,95,41,16], ⟨0, 0, [(41,-1),(95,1),(104,1)]⟩),
  (scl [98,50,41,16,7], ⟨0, 0, [(7,-1),(50,1),(98,1)]⟩),
  (scl [105,50,7], ⟨0, 0, [(7,-1),(50,1),(105,1)]⟩),
  (scl [76,51,105,49,1,7], ⟨0, 0, [(1,-1),(7,1),(76,1),(105,-1)]⟩),
  (scl [50,49,44,27,12,7], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [50,40,27,12,7], ⟨0, 0, [(27,1),(40,1),(50,1)]⟩),
  (scl [73,56,21,12], ⟨0, 0, [(56,1),(73,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩),
  (scl [74,104,25,16,12], ⟨0, 0, [(25,-1),(74,1),(104,1)]⟩),
  (scl [74,80,41,24,12,7], ⟨0, 0, [(7,1),(24,-1),(41,1),(74,-1),(80,-1)]⟩),
  (scl [74,104,45,16,7], ⟨0, 0, [(7,-1),(45,1),(74,1),(104,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-22],[249,257]),
  (scl [-43,-26],[250,249,258]),
  (scl [-34,-31],[249,259]),
  (scl [-45,-31],[250,249,260]),
  (scl [-28],[248,249,252,261]),
  (scl [-51,-21],[249,837,262]),
  (scl [-24,-16,139],[248,250,249,263]),
  (scl [-24,-16,137],[248,250,249,264]),
  (scl [-24,-16,138],[248,250,249,265]),
  (scl [-24,-16,136],[248,250,249,266]),
  (scl [-24,-16,140],[250,249,267]),
  (scl [-32],[250,269]),
  (scl [-33,-16],[248,250,252,270]),
  (scl [59,-33],[248,271]),
  (scl [60,-34],[248,273]),
  (scl [67,-34,-21],[248,250,274]),
  (scl [55,-34,-21],[248,275]),
  (scl [-16,92],[249,276]),
  (scl [-37],[248,250,252,277]),
  (scl [-23],[250,837,278]),
  (scl [-38,-16,138],[248,250,249,279]),
  (scl [-38,-16,136],[248,250,249,280]),
  (scl [-38,-16,139],[248,250,281]),
  (scl [-38,-16,137],[248,250,249,282]),
  (scl [-38,24],[249,283]),
  (scl [-43,-27],[250,249,284]),
  (scl [-48,-25,-21],[250,249,285]),
  (scl [75,-47],[248,286])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [71,-16],[248,287]),
  (scl [61],[248,250,294]),
  (scl [-75,47],[248,295]),
  (scl [65,-46,-16],[248,296]),
  (scl [77,-46],[248,297]),
  (scl [-94,-47,-21],[248,249,298]),
  (scl [-95,-47],[248,249,299]),
  (scl [70,-47,-21,-16],[248,300]),
  (scl [85,-47,-16],[248,249,301]),
  (scl [-39,-24],[249,302]),
  (scl [-43,-24,-21],[250,249,303]),
  (scl [-45,-24,-17],[250,249,305]),
  (scl [-46,-25],[250,249,306]),
  (scl [-51,-25,-20,-17],[249,309]),
  (scl [-35,-30,-20],[249,310]),
  (scl [-45,-26],[249,311]),
  (scl [-81,-18],[248,314]),
  (scl [-102,-50],[248,249,315]),
  (scl [-51,-25,-20,-16],[250,249,316]),
  (scl [67,-48,-16],[248,318]),
  (scl [-74,-140,-50,-49],[248,319]),
  (scl [-76,-140,-50,-49],[248,320]),
  (scl [-104,-140,-50],[248,249,321]),
  (scl [-47,-26,-16],[250,249,322]),
  (scl [-39,-26],[249,323]),
  (scl [-41,-26],[250,249,324]),
  (scl [-44,-25],[250,249,326]),
  (scl [-41,-36],[250,327])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-73,-39,-16],[248,250,328]),
  (scl [-76,-34,-30],[248,249,329]),
  (scl [-80,-47,-34,-30],[248,249,330]),
  (scl [-49,-36,-16],[250,331]),
  (scl [-46,-36,-16],[250,332]),
  (scl [-49,-35,-16],[250,333]),
  (scl [-76,-140,-41,-16],[248,338]),
  (scl [70,-41],[248,339]),
  (scl [66,-47,-16],[248,340]),
  (scl [54,-41],[248,250,341]),
  (scl [-140,-47,-16,148],[248,250,249,342]),
  (scl [-74,-108],[250,249,344]),
  (scl [-74,-140,-16,168],[248,250,249,345]),
  (scl [-140,29],[250,249,348]),
  (scl [-45,34],[250,349]),
  (scl [-137,139],[250,249,351]),
  (scl [-70,-140,-137,49,-16],[250,249,352]),
  (scl [-140,-49,114],[250,249,353]),
  (scl [-73,-137,-21,-16,194],[250,249,354]),
  (scl [-73,83,-16],[249,355]),
  (scl [-73,-137,-16,195],[250,249,356]),
  (scl [-140,-42,-21,-16,101],[249,357]),
  (scl [-139,137],[250,249,358]),
  (scl [-75,-95],[249,359]),
  (scl [-95,-55,-16],[250,249,360]),
  (scl [-56,-99,-21,-16],[250,249,361]),
  (scl [-42,-21,34],[250,362]),
  (scl [-73,-42,-16],[862,250,364])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-77,-42,-16],[862,250,365]),
  (scl [-80,-55,-16],[250,367]),
  (scl [-138,139],[249,368]),
  (scl [-79,-102],[249,369]),
  (scl [-79,-116],[250,249,370]),
  (scl [-79,-117],[250,249,371]),
  (scl [-79,-118,-140],[250,249,372]),
  (scl [-79,-119,-139],[250,249,373]),
  (scl [-80,-103],[249,374]),
  (scl [-80,-102],[249,375]),
  (scl [-80,-104,-140],[249,376]),
  (scl [-51,-105,-140],[249,377]),
  (scl [-116,-50],[248,250,249,379]),
  (scl [-117,-50],[248,250,249,380]),
  (scl [-51,78,-148,-139,-16],[250,249,383]),
  (scl [-80,-105,-139],[249,384]),
  (scl [-104,-118],[250,386]),
  (scl [-104,51,-139,-140],[249,387]),
  (scl [-105,-20],[249,388]),
  (scl [-66,85],[249,389]),
  (scl [-105,-50,-29],[250,390]),
  (scl [-104,-50,-29],[862,391]),
  (scl [-81,-50,-29],[862,249,392]),
  (scl [-33,-29,-17],[249,394]),
  (scl [-44,-29,-17],[250,249,395]),
  (scl [-74,-55],[250,396]),
  (scl [-76,-42,-24],[862,249,397]),
  (scl [-73,-25],[862,250,249,398])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-60,-73],[250,399]),
  (scl [-50,-27,-17],[250,249,401]),
  (scl [-75,-50],[862,250,404]),
  (scl [-74,-50,-17],[862,250,405]),
  (scl [-60,-74,-50,-30],[249,407]),
  (scl [-50,-27,-16],[250,249,410]),
  (scl [-127],[250,249,852,412]),
  (scl [74,-96],[249,415]),
  (scl [-51,74,-100],[249,416]),
  (scl [-45,-25],[249,417]),
  (scl [-44,-24],[249,418]),
  (scl [-64,-24],[249,419]),
  (scl [-76,-50,-44,-17],[248,428]),
  (scl [-76,-18],[248,436]),
  (scl [-77,-18],[248,437]),
  (scl [-44,-35],[250,442]),
  (scl [-33,-29,-18],[249,443]),
  (scl [-44,-34],[250,444]),
  (scl [-80,-18],[248,447]),
  (scl [-94,-49],[248,249,448]),
  (scl [-99,-49],[248,249,449]),
  (scl [-49,-25],[249,450]),
  (scl [-40,-26],[250,249,451]),
  (scl [-44,-26],[249,453]),
  (scl [-79,-18],[248,456]),
  (scl [-34,-17],[851,471]),
  (scl [-51,-81,-38,-16],[862,476]),
  (scl [-159],[248,249,482])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-76,-97],[249,483]),
  (scl [-51,-103],[248,489]),
  (scl [-102,-42,-17],[249,490]),
  (scl [-70,-17],[249,972,491]),
  (scl [72,-17],[248,494]),
  (scl [-104,-20],[249,495]),
  (scl [-68,-47],[248,499]),
  (scl [-66,-46,-21],[248,500]),
  (scl [-70,-46],[248,501]),
  (scl [-68,-21],[248,504]),
  (scl [-77,-41],[248,505]),
  (scl [-74,-45,-21],[248,506]),
  (scl [-73,-45],[248,507]),
  (scl [-73,-42,-21],[248,508]),
  (scl [-74,-41,-21],[248,509]),
  (scl [-73,-41],[248,510]),
  (scl [-72,-74,-50,-49,-44],[248,511]),
  (scl [-68,-50,-49,-44],[248,512]),
  (scl [-80,-48],[248,513]),
  (scl [-79,-48],[248,514]),
  (scl [-77,-17],[248,515]),
  (scl [-80,-42,-17],[248,516]),
  (scl [-79,-42,-17],[248,517]),
  (scl [-72,-90,-47,-44,-21],[248,519]),
  (scl [-103,-47],[248,249,520]),
  (scl [-96,-47],[248,521]),
  (scl [-100,-17],[248,249,522]),
  (scl [-98,-47],[249,523])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-80,-43,-17],[248,524]),
  (scl [-74,-43],[248,525]),
  (scl [-95,-48],[248,526]),
  (scl [-98,-21],[249,530]),
  (scl [-48,-29,-20],[250,249,537]),
  (scl [-41,-27],[250,249,539]),
  (scl [-35,-31,-20],[249,540]),
  (scl [-39,-30,-20],[249,541]),
  (scl [-43,-39,-20],[250,542]),
  (scl [-43,-25,-20],[250,249,543]),
  (scl [-49,-30,-17],[250,249,544]),
  (scl [-73,-56,-16],[250,545]),
  (scl [-49,-26,-20,-17],[250,249,547]),
  (scl [-44,-36],[250,548]),
  (scl [-102,-33,-20,-17],[250,249,549]),
  (scl [-49,-24,-17],[250,249,550]),
  (scl [-48,-24,-20],[250,249,551]),
  (scl [-42,-24,-20],[249,552]),
  (scl [-49,-24,-20],[250,249,553]),
  (scl [-49,-31],[249,554]),
  (scl [-49,-29,-20],[249,555]),
  (scl [-49,-30,-20],[249,556]),
  (scl [-51,-102],[249,557]),
  (scl [-116,-51],[250,249,558]),
  (scl [-51,-117],[250,249,559]),
  (scl [-51,-119,-49,-20],[250,249,560]),
  (scl [-51,-24,-20,-17],[250,562]),
  (scl [-51,-118,-49,-20],[250,563])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-48,-35],[250,564]),
  (scl [-105,-119],[250,565]),
  (scl [-102,-24,-20,-17],[248,250,567]),
  (scl [-120,-20],[250,568]),
  (scl [-102,-43,-17],[248,249,569]),
  (scl [-94,-45],[248,249,570]),
  (scl [-102,-45,-20,-17],[248,249,571]),
  (scl [-40,-36,-20],[250,581]),
  (scl [-40,-27,-20],[250,249,582]),
  (scl [-73,-34,-16],[250,583]),
  (scl [-51,-34,-20,-16],[250,584]),
  (scl [-77,-20],[248,585]),
  (scl [-73,-20],[248,586]),
  (scl [-41,-38,-20],[250,587]),
  (scl [-49,-27,-16],[250,588]),
  (scl [-49,-26,-16],[250,589]),
  (scl [-81,-20],[248,590]),
  (scl [-102,-29,-20],[248,250,249,591]),
  (scl [-102,-41,-20,-16],[248,249,593]),
  (scl [-103,-20],[248,249,594]),
  (scl [-75,-99],[249,599]),
  (scl [-81,-50],[248,600]),
  (scl [-67,42],[248,601]),
  (scl [-72,-51,42],[248,602]),
  (scl [-72,-49,-24],[862,249,603]),
  (scl [-34,-24,-21,97],[248,604]),
  (scl [-96,-42],[248,606]),
  (scl [-73,-17],[248,608])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-42,-25,-21],[249,609]),
  (scl [-48,-42,-30,152],[248,250,249,610]),
  (scl [-48,-42,-30,151],[248,250,249,611]),
  (scl [-48,-42,-30,153],[248,250,249,612]),
  (scl [-48,-42,-30,168],[248,250,249,613]),
  (scl [-48,-42,-30,150],[248,250,249,614]),
  (scl [55,-42],[248,250,615]),
  (scl [-48,-42,-30,154],[250,249,616]),
  (scl [-126,-81,-33,-29],[248,249,617]),
  (scl [-29,137],[248,250,249,618]),
  (scl [-29,-16,136],[248,250,249,619]),
  (scl [53,-40],[248,250,620]),
  (scl [-53,-126,-29,-21],[248,249,621]),
  (scl [-122,-29,-21],[248,250,249,622]),
  (scl [-33,-29,90],[248,623]),
  (scl [81,-21],[248,624]),
  (scl [-48,-29,97],[248,250,625]),
  (scl [-71,16],[248,627]),
  (scl [-105,-118],[248,250,628]),
  (scl [-51,-104,139],[248,249,629]),
  (scl [-140,-16,38],[250,630]),
  (scl [-139,-47,-29,-16,148],[248,631]),
  (scl [-120,81],[248,250,632]),
  (scl [-97,-21,101],[248,633]),
  (scl [-122,-33,-21],[248,249,634]),
  (scl [-112,-43,-25,-21,-16],[248,635]),
  (scl [67,-45,-21],[248,636]),
  (scl [-152,151],[862,248,637])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-36,-21,31],[249,638]),
  (scl [-56,-21,25],[248,249,639]),
  (scl [-35,-21,25],[249,640]),
  (scl [-29,-16,38],[249,641]),
  (scl [-152,154],[248,249,642]),
  (scl [-152,153],[249,643]),
  (scl [-75,-21,-16,41],[248,644]),
  (scl [-44,-16],[248,252,645]),
  (scl [56,-43],[248,250,646]),
  (scl [-78],[248,251,647]),
  (scl [-139,-137,-46,-16,169],[248,648]),
  (scl [74,-46,-21],[248,649]),
  (scl [-92,-30,-16,150],[248,250,650]),
  (scl [-92,-34,-30,-16,169],[248,250,651]),
  (scl [-92,-30,-16,153],[248,250,652]),
  (scl [-92,-30,-16,152],[248,250,653]),
  (scl [-92,-29,-16,139],[248,250,654]),
  (scl [-34,45],[250,655]),
  (scl [-83,-36,-21],[248,250,657]),
  (scl [-83,-35,-21],[248,250,658]),
  (scl [-174,172],[862,250,249,659]),
  (scl [-174,173],[862,250,249,660]),
  (scl [-174,171],[862,250,661]),
  (scl [-30,-16,154],[250,249,662]),
  (scl [-71,-74,-39,-21,-16],[250,663]),
  (scl [-25,39],[249,664]),
  (scl [-138,137],[250,665]),
  (scl [-138,-16,136],[250,666])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-77,46],[248,667]),
  (scl [-114,100],[248,250,668]),
  (scl [-77,-107,-21],[250,669]),
  (scl [-77,-106],[250,670]),
  (scl [70,-49,-16],[248,671]),
  (scl [-111,-21],[250,673]),
  (scl [112,-94],[250,674]),
  (scl [-139,140],[248,676]),
  (scl [-100,-25,-16,170],[248,250,249,677]),
  (scl [-100,-25,-16,174],[248,250,249,678]),
  (scl [-100,-25,-16,195],[248,250,249,679]),
  (scl [-100,-25,-21,-16,194],[248,250,249,680]),
  (scl [-109,-154,-46,-21],[248,250,249,681]),
  (scl [-113,-154,-46],[248,250,249,682]),
  (scl [-110,-154,-46,-21],[250,249,683]),
  (scl [-115,-154,-46],[250,684]),
  (scl [-154,-41,195],[248,250,249,685]),
  (scl [-154,-16,150],[248,250,249,686]),
  (scl [-154,-45,169],[248,250,249,687]),
  (scl [-100,-45,-16,152],[248,249,688]),
  (scl [-101],[249,251,689]),
  (scl [-100,-41,38],[248,250,249,690]),
  (scl [-91,-41],[248,837,691]),
  (scl [-100,-41,-16,138],[248,249,692]),
  (scl [-99,-47,-21],[249,693]),
  (scl [-51,-21],[250,851,694]),
  (scl [-34,-29,-16],[249,251,695]),
  (scl [-70,-139,149],[250,249,698])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-65,-139,169],[250,249,699]),
  (scl [-139,138],[249,700]),
  (scl [-70,-139,-21,148],[250,249,701]),
  (scl [-44,-16],[249,837,702]),
  (scl [-81,-29,-21,138],[862,249,703]),
  (scl [-81,-29,-21,140],[862,249,704]),
  (scl [-70,-41,-29,149],[862,249,705]),
  (scl [71,-47,-41,-21],[248,708]),
  (scl [-169,-140,-46,-44],[248,250,249,709]),
  (scl [-72,-140,-46,-44],[248,710]),
  (scl [-40,-27,-21],[250,249,711]),
  (scl [-51,-26],[250,712]),
  (scl [-24,38],[249,715]),
  (scl [-70,-90,-49],[249,717]),
  (scl [-140,-38,16],[250,721]),
  (scl [-21,-123],[248,250,249,722]),
  (scl [-125,-21],[250,723]),
  (scl [-124,-21],[250,249,724]),
  (scl [-47,-38,-21,-17],[250,726]),
  (scl [-75,49,-21],[248,728]),
  (scl [-74,-65,-33,-21],[248,250,252,729]),
  (scl [-72,-74,-33,-21],[250,730]),
  (scl [-40,-36,-21],[250,731]),
  (scl [-94,-48,-21],[248,249,734]),
  (scl [-99,-48,-21],[248,249,735]),
  (scl [-94,-140,-17],[248,249,736]),
  (scl [-99,-140,-17],[248,249,737]),
  (scl [-74,-31,-21],[248,250,249,739])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-72,-46,-24],[248,250,249,740]),
  (scl [-112,-46],[248,250,249,741]),
  (scl [-65,-46,-24,137],[248,250,249,742]),
  (scl [-65,-100,-24],[250,743]),
  (scl [-70,-49,-24,137],[248,250,249,744]),
  (scl [-126,70,-49,-21],[248,745]),
  (scl [-122,-24,-21],[248,746]),
  (scl [-121,-21],[248,250,249,747]),
  (scl [-74,-21,46],[248,748]),
  (scl [-81,21],[248,749]),
  (scl [-54,-126,75],[250,750]),
  (scl [-56,-95,-16],[250,249,751]),
  (scl [-75,-105,70,-16],[249,752]),
  (scl [-103,-50],[249,753]),
  (scl [-79,-55,-17],[250,754]),
  (scl [-49,-38,-17],[250,756]),
  (scl [-77,-34],[250,757]),
  (scl [-51,-49,-35,-29],[250,759]),
  (scl [-51,-29,-18],[250,760]),
  (scl [-51,-27],[250,761]),
  (scl [-51,-49,-42,-38],[250,762]),
  (scl [-51,-30,-18],[250,763]),
  (scl [-99,-46],[249,764]),
  (scl [-94,-46],[249,765]),
  (scl [-51,-59,-66,-46,-29],[250,249,766]),
  (scl [-51,-59,-68,-46,-29],[250,249,767]),
  (scl [-72,-59,-49,-29],[250,249,768]),
  (scl [-51,-59,-68,-49,-29],[250,249,769])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-51,-49,-24,-18],[250,249,770]),
  (scl [-97,-47,-29],[248,250,771]),
  (scl [-51,-47,-34,-16,139],[248,250,772]),
  (scl [-75,-66,-24,140],[250,249,773]),
  (scl [-71,-153,-47,194],[250,249,774]),
  (scl [-80,-104,-154],[249,776]),
  (scl [-80,-105],[248,249,777]),
  (scl [-153,-42,168],[248,250,249,778]),
  (scl [-119,-153,-50],[248,250,249,779]),
  (scl [-140,-44,90],[248,249,780]),
  (scl [-74,-68,-24],[250,249,782]),
  (scl [-46,-31],[250,249,783]),
  (scl [-50,-46,-26],[250,249,784]),
  (scl [-50,-49,-26],[250,249,785]),
  (scl [-74,-65,-50,-24],[250,249,786]),
  (scl [-100,-46],[248,249,951,789]),
  (scl [-98,-50,-46],[249,790]),
  (scl [-95,-50,-46],[248,249,252,791]),
  (scl [-97,-50,-46],[248,249,792]),
  (scl [-74,-50,-46],[248,793]),
  (scl [-46,-26,-16],[250,794]),
  (scl [-80,-54,-47,-41,-38],[250,798]),
  (scl [-54,-47,-41,-38,-21,149],[250,249,799]),
  (scl [-34,-24],[249,251,800]),
  (scl [-74,-50,-41,-16],[248,252,805]),
  (scl [-66,-47,-17],[248,806]),
  (scl [-74,-65,-50,-33],[250,807]),
  (scl [-70,-33],[248,250,251,808])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-72,-46,-33],[248,250,809]),
  (scl [-65,-46,-33],[248,250,951,810]),
  (scl [-68,-50,-46,-33],[248,250,811]),
  (scl [-66,-50,-46,-33],[248,250,812]),
  (scl [-99,-34,-16],[250,249,814]),
  (scl [-70,-74,-80,-16],[248,951,815]),
  (scl [-104,-50,-49,-33,-17],[248,250,249,820]),
  (scl [-104,-97,-50,-41,-16],[248,249,821]),
  (scl [-98,-50,-41,-16],[249,823]),
  (scl [-105,-50],[249,824]),
  (scl [-76,-51,-105,-49],[248,249,825]),
  (scl [-50,-49,-44,-27],[250,249,826]),
  (scl [-50,-40,-27],[250,249,827]),
  (scl [-73,-56,-21],[250,828]),
  (scl [-74,-104,-25,-16],[250,830]),
  (scl [-74,-80,-41,-24],[250,249,831]),
  (scl [-74,-104,-45,-16],[249,832]),
  (scl [-49,29,229,27,26,-20],[837,852,833,966,1019,1020,1022,16]),
  (scl [-24,226,-51,-20],[317,1120,457,839,1027,13]),
  (scl [-25,226,-51,-20],[457,874,879,13]),
  (scl [-30,38,230,36,-20],[851,844,272,875,534,1008,17]),
  (scl [226,230,229,-51,-20],[837,852,833,851,844,317,1120,904,1066,796,1188,1152,1243,857,1244,1245,16,835,293,439,1007,17]),
  (scl [-51,-20,-228,-242,-243],[1048,1045,538,535,978,473,935,317,334,393,1023,1152,1188,1120,23,25,904,232,1066,1242,19,118,236,1246]),
  (scl [-26,43,45,231],[886,967,968,572,18]),
  (scl [-20,-228,-242,-243],[1094,837,852,833,312,935,473,978,535,536,538,1040,1041,1045,1048,863,1247,20,247,23,926,991,528,25,22,240,230,244,19,446,966,455,1019,1020,1021,1022,1248,16,485,492,1006,1037,18]),
  (scl [-27,-227,-228,-242],[851,844,289,290,420,421,427,440,1188,17,153,45,20,946,409,950,13]),
  (scl [-49,236,-16,76,-50],[1094,947,468,470,706,22,1221]),
  (scl [-46,-16,45,-230,-50,-227,-228],[1133,1092,268,596,595,497,1191,1192,1212,1213,1214,1215,1216,18,952,143,24])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-16,45,24,25,-80,232,-230,-50,29,229,27,-227,-228,-243],[837,852,833,528,1234,1182,336,335,878,1252,19,1020,1251,194,25,1202,1210,16,1108]),
  (scl [-17,24,25,232,-50,29,229,27],[837,852,833,336,335,313,531,19,1020,1011,16]),
  (scl [-45,232,-50],[336,335,446,498,19]),
  (scl [-16,25,-80,232,-230,-50,29,229,27,-227,-228,-243],[1255,902,1120,839,1253]),
  (scl [25,-80,226,232,-230,-50,29,229,27,-227,-228,-243],[409,336,335,1256,13,313,977,1254,19,1053]),
  (scl [-230,-50,29,229,-228,-242,-243],[251,1050,413,336,335,1249,14,1250,148,159,45,23,1257,873,966,19]),
  (scl [-25,232,-50],[336,335,873,966,19]),
  (scl [-16,39,34,230,36,35,138],[851,844,845,853,17]),
  (scl [38,39,26,31,25,34,230,36,35,29,229,27],[851,844,837,852,833,1153,17,16,272]),
  (scl [-46,232,-50,29,229,-228,-242,-243],[251,1259,1255,1102,1258,803,802,596,595,409,902,1120,919,1249,14,1250,313,497,1208,1209,787,1260,13,93,1261,431,435,18]),
  (scl [232,-50,29,229,-228,-242,-243],[251,1258,803,802,596,595,409,336,335,902,1120,919,1249,14,1250,1255,1102,1259,1262,19,1020,575,1210,1260,1261,577,431,435,1184,18,13,53]),
  (scl [-17,77,76,236,-50],[1094,947,1056,948,22]),
  (scl [39,-16,77,76,236,230,-50,29,229,27],[837,852,833,1094,902,1120,839,803,802,947,919,1110,1260,835,847,423,1038,16,949,22]),
  (scl [77,-80,226,236,-232,230,-50,29,229,27,-227,-228],[1094,837,852,833,528,1234,1182,596,595,409,947,878,902,1120,1264,13,839,268,1092,1265,293,885,889,422,426,22,18,163,25,1202,1239,1108,16]),
  (scl [-50,29,229,-228,-242,-243],[251,902,1120,919,1249,14,1250,409,413,1050,802,803,1258,1263,224,225,59,23,1266,993,574,1185,13,1260]),
  (scl [-77,42,44,40,231,43],[983,775,18]),
  (scl [45,42,44,38,40,231,230,36,26,43,29,229,27],[1102,18,426,458,496,592,1261]),
  (scl [-16,232,231,230,-51,29,229,27],[796,1152,502,334,902,1120,919,268,853,1092,325,1268,865,1269,903,446,1199,19]),
  (scl [-45,16,232,226,48],[903,446,498,970,19,13,445]),
  (scl [-47,16,226,-51],[445,484,13]),
  (scl [-17,-49,26,29,229,27],[837,852,833,1020,966,1011,1016,16]),
  (scl [46,47,16,236,232,226,26,48,29,229,27],[1094,863,1113,19,468,1273,13,408,958,22]),
  (scl [47,16,27,236,232,226,26,48,29,229],[1274,313,532,13]),
  (scl [-51,29,229,-227,-228,-242],[1250,838,334,378,393,1152,1178,23,72,159,171,184,193,1270,1272,1275]),
  (scl [-26,45,231],[834,1248]),
  (scl [-48,236,237],[1094,991,992,546,714,818,23,414,1178,22,801]),
  (scl [-81,16,231,226,236,29,229,27],[1094,877,414,1178,13,313,970,993,1056,1177,903,22,1277,1160,1273]),
  (scl [-79,16,226,236],[1094,346,969,533,829,863,13,993,1056,22])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [16,231,226,236,237,29,229,27],[1094,1279,1280,23,963,528,13,993,1056,529,607,22,1222,863]),
  (scl [-47,81,-16,237],[897,346,411,23]),
  (scl [43,74,76,42,75,44,40,231,236],[1094,1268,22,985,988,18]),
  (scl [-79,75,-16,231,236],[1094,1092,268,363,533,829,1283,597,1093,1113,1012,22]),
  (scl [74,77,42,76,75,-16,231,236],[1094,1092,268,1283,22,1093,1012]),
  (scl [-74,42,-104,36,-16,231,230,29,229,27],[1092,902,1120,919,853,268,1002,1241,1248,1269]),
  (scl [81,-16,231,230,240,236,237,29,229,27],[1092,268,1282,863,1284,23,925,926,528,1203,797,918,25,1063,1286,1283,1285,597,1113]),
  (scl [-77,-16,231],[1092,268,917,1113,1268,597]),
  (scl [74,75,77,76,236,-16,231],[1094,1285,22,916]),
  (scl [29,229,-228,-242,-243],[251,1249,14,1250,902,1120,919,1267,1276,20,247,188,191,64,153,168,1281,268,853,1092,1287,414,1178,1288,865,1177,1289,863,366,433,434,788,884,1269]),
  (scl [-75,42,231,-16,-29],[1139,903,1092,1067,268,1066,904,1142,1120,863,433,899,18,1,896,1147]),
  (scl [-41,79,75,77,237,236,-16,-140],[1094,988,477,895,22,23,343]),
  (scl [42,231,237,236,-16,-29],[1288,1139,903,656,1092,268,1066,904,1120,1291,1284,1292,18,871,1002,1178,1289,23,528]),
  (scl [-233,236,-16,-29,-228,-242,-243],[251,1094,656,1249,14,247,168,1288,1293,916,366,943,755,22]),
  (scl [-42,233,-16],[325,596,20]),
  (scl [231,42,236,-16,-29,-227,-228,-242],[350,1067,1066,904,1142,1120,1288,865,1291,1293,860,184,19,706,1117,895,1140,1289,2,901]),
  (scl [-80,240,-139],[1120,925,926,927,932,25]),
  (scl [-79,233],[378,413,20]),
  (scl [-81,233,-16,-29],[1066,904,1120,1077,939,971,20]),
  (scl [-46,239,-50],[1133,1191,1192,1212,1213,1214,1215,1216,24,952]),
  (scl [236,-16,-29,-228,-242,-243],[251,1066,904,1249,14,1294,1295,350,1296,172,1298,1299,23,393,528,1297,20,173,239,1251,1300,1282,19]),
  (scl [-16,-29,-228,-242,-243],[251,1066,904,1249,14,1301,193,194,188,1297,1298,1299,23]),
  (scl [-81,233,-29],[939,1178,20,838]),
  (scl [-51,232,226,16,-29],[334,1187,1272,13,313,487,19,966]),
  (scl [240,233,16,-29,-227,-228,-242],[1303,1298,1066,904,1120,1297,23,72,184,1304,934,20,878,937,1182,25]),
  (scl [232,226,233,16,-29],[1304,20,409,1259,13,487]),
  (scl [233,-29,-228,-242,-243],[251,1302,1249,14,1298,1303,1305,74,194,1306,225,23,393,963,528,20,13,993,1264]),
  (scl [-29,-228,-242,-243],[251,1094,1249,14,1066,904,1302,1307,247,188,191,64,1297,1280,23,877,414,1178,13,313,487,993,1056,1177,966,22,1160])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-81,233],[1050,1178,20,838]),
  (scl [-17,-104,-50,36,76,48,-229,-227,-228,-242],[851,844,802,335,313,970,993,1264,181,121,19,575,1184,1231,17]),
  (scl [-236,44,38,33,40,-50,36,-229,-227,-228,-242],[851,844,802,596,595,181,121,125,1255,1102,18,17,426]),
  (scl [232,49,38,-16,-50,36,48,-227,-228],[851,844,845,802,335,1255,19,1102,787,1252,17]),
  (scl [-80,138,240,233,-229,-227,-228,-242],[37,925,926,393,963,991,528,1203,797,20,25,947,595,596,1310,13,268,845,853,1092,1311,1251,1312,124,1283,1241,1221,18]),
  (scl [-16,-50,232,230,138,-227,-228],[1255,1102,803,802,336,853,1260,1312,575]),
  (scl [-50,232,231,230,138,240,-229,-227,-228,-242],[37,878,336,409,595,596,1182,803,1234,1255,25,1314,13,304,307,1310,18,957]),
  (scl [-17,47,-105,-51,236,232],[1094,863,334,313,993,1056,406,19,22,1235]),
  (scl [16,-105,-51,236,232,226],[1094,1272,863,1316,13,408,958,959,817,22]),
  (scl [-75,42,-16,-105,-51,231],[1092,268,502,863,1181,869,432,481,18,1135]),
  (scl [-228,-242,-243],[844,851,251,1249,14,1308,902,1290,1120,37,134,138,919,1298,1309,1313,23,159,171,184,193,1315,20,334,974,1023,1076,796,25,1317,845,853,1295,1288,865,1318,860,19,575,475,894,17]),
  (scl [-75,230,231,-16,-21],[851,844,845,863,366,788,464,474,463,1291,17,479,857]),
  (scl [-152,-45,-42,-16],[1084,1089,1090,1130,1131,1204,5]),
  (scl [-42,-16,-21],[251,1094,837,852,833,1133,850,1072,414,838,308,20,256,14,1080,1004,910,915,916,917,366,485,486,572,1055,1057,1063,755,1146,843,1102,1229,22,913,1034,1321,1100,1132,16,24,201]),
  (scl [-46,-16,-21,-242],[251,851,844,1322,1051,848,1092,845,268,838,308,20,256,14,865,893,597,1096,787,804,864,1268,207,17,1260,854,855,856,1120,1141,901,3]),
  (scl [47,232,46,-16,-21],[1322,350,478,19,706]),
  (scl [-239,-75,-16,-21,-242],[251,838,308,20,256,14,218,211,1320]),
  (scl [-47,-16,-21,-242],[1133,1323,1177,952,1080,1004,860,867,1137,866,868,1091,898,1325,24,1134,1136,854,855,856,1219,1120,1143,1]),
  (scl [-16,-21,-242],[251,1072,414,838,308,20,256,14,1323,1113,1177,1326,863,1324,222,214,1289]),
  (scl [-232,75,-21,-242],[251,1094,1327,1072,414,838,308,20,256,14,255,222,98,13,313,993,1056,1177,22]),
  (scl [-73,46,232,47,-21],[468,801,19]),
  (scl [-49,26,-17,96,-21,-243],[251,1133,837,852,833,999,838,308,20,256,14,1080,1004,964,965,966,1020,719,1011,1016,675,487,24,16,202]),
  (scl [46,47,-242,-243],[251,1094,1319,15,863,1328,1327,1072,414,838,308,20,256,14,255,1113,1177,952,1329,22,103,216,13,304,307,970,903,915,1277,1330,19,454,795,18]),
  (scl [-40,230,36,35,39,34],[851,844,435,465,17]),
  (scl [-46,-242,-243],[251,851,844,1319,15,1327,1074,838,308,20,256,14,982,255,865,313,980,981,597,598,733,1208,787,804,13,1051,1085,93,100,86,1332,1268,424,430,431,17,1225,1226,21]),
  (scl [-242,-243],[844,851,833,852,837,1133,251,1319,15,255,256,838,308,982,1004,1072,1080,14,20,1327,1074,1333,1177,1331,952,860,288,867,461,462,464,781,463,1137,1148,866,402,1160,1102,1110,1020,719,720,1330,13,93,100,105,80,86,24,1332,18,955,424,430,431,441,518,16,17,936,1066,1145,1146,846,1224,738,904,1195,21,1141,672,4]),
  (scl [-169,-150,-140,-138,-137,-21],[904,672,4]),
  (scl [-47,-33,-29,-44,67,235,-21],[1066,904,1072,1145,1146,738,1335,1141,1224,1071,1092,1074,430,424,982,860,996,727,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [47,232,236,46,-21],[1094,1177,1113,1072,414,863,1329,22]),
  (scl [-44,26,67,-47,230,229,235,-21],[837,852,833,851,844,848,860,1160,719,1020,463,1110,781,464,955,431,441,16,17,1336]),
  (scl [42,-47,231,230,229,235,-21],[288,860,1320,1160,577,463,781,464,1051,848,1083,1277,1332,1338,18]),
  (scl [-47,231,-21,230,229,235],[1339,462]),
  (scl [-226,46,-21,-243],[251,838,308,20,256,14,101,104,81,87,92,99,1337,1340]),
  (scl [230,-16,-47,-21],[851,844,860,1091,898,868,845,461,1102,463,781,464,1260,17,919,1111,1112,1219,1120,1143,1]),
  (scl [-38,-16,-47,-21],[860,1091,898,868,853,854,855,856,1219,1120,1143,1]),
  (scl [-47,46,-21,-243],[251,1133,837,852,833,1341,1177,952,838,308,20,256,14,1080,1004,255,860,867,463,1137,866,1160,1110,1020,719,720,1330,13,850,861,1091,1343,1153,1088,1134,24,202,16,1108,1097,1099,1100,1129,626,1201,11]),
  (scl [-41,47,226,-21],[255,304,478,13]),
  (scl [25,24,49,231,-17,41,47,46,-21],[251,1094,837,852,833,970,903,1277,1072,414,1113,1177,863,1056,22,915,307,838,308,20,256,14,1086,487,1093,18,441,696,697,795,16,19,198]),
  (scl [-25,-17,46,-21,-243],[1094,251,1133,1177,952,970,903,838,308,20,256,14,1072,414,1113,1344,863,1056,22,217,1277,1330,999,1080,1004,859,488,19,1146,223,1166,1167,24,675]),
  (scl [-17,46,-21,-243],[251,1094,1341,1344,1345,863,1177,952,1113,1072,414,838,308,20,256,14,307,970,1056,903,915,22,217,1277,1330,1347,1086,1346,1093,955,18]),
  (scl [-24,46,-21,-243],[251,1094,1341,255,1348,13,1322,1051,1083,1092,268,1344,1345,863,1177,1113,1072,414,838,308,20,256,14,839,840,841,842,843,871,18,217,22,909,907,8]),
  (scl [-231,46,-21,-243],[251,1094,851,844,1349,857,1341,255,1348,13,1322,1051,848,1344,1324,845,863,1177,1113,1072,414,838,308,20,256,14,217,203,22,889,908,1103,1104,17]),
  (scl [46,-21,-243],[251,1133,1072,414,256,14,1080,1004,255,1113,1177,952,1341,1344,863,1345,1348,13,268,1092,1322,1324,1051,1083,1350,1289,18,223,1093,914,1086,1180,1082,1119,24,1121,1122,1123,1124,1105,1106,1107,12]),
  (scl [-138,-65,-16,-74],[919,1111,1112,1120,1141,901,3]),
  (scl [-16,-21,-243],[251,837,852,833,1351,1212,1114,1208,1085,1096,900,865,1116,1115,804,787,1170,733,873,838,308,20,256,14,1118,1072,1217,813,864,1288,197,1352,1145,841,1260,16,206,1108,1125,1126,1127,1128,26]),
  (scl [-21,-243],[251,851,844,255,256,838,308,982,14,20,1351,313,497,498,980,981,597,598,733,1208,787,804,1051,1085,1353,1074,13,101,87,92,1332,18,424,430,431,17,1225,1226,21]),
  (scl [36,230,229,231,240,233,-226,-46,71,21],[251,851,844,498,1277,1298,598,1051,538,14,804,787,1208,733,597,981,873,865,1178,15,1332,1268,424,430,431,17,846,440,1225,1226,1261,1066,904,1297,23,70,66,1300,20,1193,1194,21]),
  (scl [-36,233],[796,803,20]),
  (scl [-46,16,-243],[251,1074,1354,1178,15,313,532,538,13,14,65,74,54,38,1298,1356,1355,42,43,23,1300,393,20]),
  (scl [-40,31,26,25,29,-50,229],[837,852,833,429,469,1237,16]),
  (scl [-226,231,-227,-230,16,-243],[837,852,833,1354,15,154,1298,1357,1178,69,74,38,60,42,23,1278,925,926,393,1203,25,20,335,938,595,596,1255,1259,19,1277,1020,577,1358,18,955,441,1236,16]),
  (scl [-50,226,231,-227,-230,77,16,-228],[837,852,833,409,595,596,13,304,307,970,946,531,903,18,887,955,441,696,941,957,16,1264,121]),
  (scl [231,-227,-230,16,-243],[1354,15,154,1298,1357,1113,1178,1359,1360,20,334,393,1152,1188,1272,23,185,155,122,1306,1275]),
  (scl [-227,-230,16,-243],[1357,1113,1354,1178,15,154,1298,1361,39,172,141,23,393,963,528,20,13,1264]),
  (scl [-51,-231,103,79,104,105,-230,21],[1178,15,393,1023,23,25,234]),
  (scl [-231,75,103,73,74,79,104,105,50,-230,77,-243],[1094,1354,1178,15,1363,20,242,23,926,528,25,22,240])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-80,-233,-230,16,-243],[251,1094,1357,1113,1362,14,312,935,978,535,536,1041,1048,473,863,1364,457,1354,15,926,991,528,25,22,117,244,13,1271,304,307,994,1001,18,578]),
  (scl [-233,-230,16,-243],[251,1357,1113,1362,14,312,935,978,535,536,1041,1048,473,863,1364,457,1354,1178,15,1365,23,237,110,25,13,975,1033,1035,304,307,578,18]),
  (scl [-230,16,-243],[251,1357,1354,1178,1079,15,1334,1362,14,312,935,473,978,535,1048,1366,20,334,393,1023,1024,1025,23,25,236,19,1026,1028,27]),
  (scl [-49,-51,-20,-243],[1025,1024,1354,1178,1079,1334,1026,1028,27]),
  (scl [-20,-240,-237,233,16,-243],[1367,1357,1354,15,312,473,20,334,1368,19,113,229,1246]),
  (scl [-51,26,48,29,236,229,226,232,16],[1188,1272,1275]),
  (scl [48,236,229,226,232,231,233,16],[1306,1271,1277,1370,20,335,409,1275,13,946]),
  (scl [-48,233],[334,336,20]),
  (scl [-50,232,104,-237,233,16,-243],[251,1372,1354,15,312,878,1182,1234,14,25,172,74,138,194,1371]),
  (scl [229,-49,29,226,-51,16],[837,852,833,1020,966,1188,1152,1273,13,1190,1197,16]),
  (scl [226,232,104,-237,233,16,-243],[251,1373,20,1023,974,1372,1357,1354,15,1306,1272,19,1368,14,1374,138,135,25,1317]),
  (scl [-105,-51,-243],[1025,1024,1354,1178,1079,1334,1030,1075,27]),
  (scl [232,104,-237,233,16,-243],[251,1354,15,1373,20,974,1023,1375,1376,25,1369,74,14]),
  (scl [104,-237,233,16,-243],[251,1354,15,1377,185,14,312,935,1048,1369,20,25,1023]),
  (scl [-49,235,38,-139,-51,36,230,71],[851,844,1120,902,1142,911,446,575,1186,906,1102,1114,17,953,846,718,1224,738,403,605,713,1195,1196,21,1141,382,9]),
  (scl [-33,72,68,-75,235,-139,-51,71],[402,1120,902,1142,911,846,718,1224,738,727,713,21,1141,382,9]),
  (scl [-51,232,231,-104,-237,233,230,46,16,-228],[251,1133,851,844,978,14,1372,1356,1074,502,1076,1120,902,1155,1306,70,66,1379,19,860,867,462,464,467,979,998,1000,1198,1049,1052,953,24,1034,1102,1380,17,426,438,573,18]),
  (scl [-237,233,16,-243],[251,851,844,1372,1356,1367,1357,1354,15,1378,978,14,172,185,1381,20,335,409,595,596,802,1255,1259,938,19,1102,1277,1020,575,577,1332,18,431,1236,17,1261,1231,38,13]),
  (scl [-17,-104,233,16,-243],[251,851,844,1298,1354,1178,1382,23,393,20,312,14,802,335,528,1372,1356,1367,1357,1113,15,970,1264,182,19,575,1184,1231,17]),
  (scl [-104,233,16,-243],[251,1298,1354,1178,1382,23,393,20,312,14,802,596,595,335,963,1372,1356,1367,1357,15,938,1383,13,60,38,54,1255,1259,19,1102,1277,1020,575,577,1358,18,431,1236,1261]),
  (scl [233,16,-243],[251,1357,1113,1354,1178,15,1298,1382,23,925,926,393,963,528,1203,20,312,14,1384,25,74,194,13,1264]),
  (scl [-50,240,104],[878,1182,1234,25]),
  (scl [-102,237,81],[920,926,23]),
  (scl [-103,-227,16,-243],[837,852,833,851,844,1385,1354,15,134,65,190,1367,1357,1178,925,997,23,969,992,1280,13,217,175,304,307,970,977,995,527,19,1271,1053,1093,966,1020,575,1184,1011,1277,18,487,16,960,1014,440,17]),
  (scl [-227,104,16,-243],[1385,1354,1178,1079,15,1334,190,191,1387,1388,25,1030,1075,1203,23,921,922,27]),
  (scl [-17,231,-102,-20],[304,307,975,1033,1035,578,18]),
  (scl [-41,34,-20,230],[851,844,888,896,426,1042,592,17,1224]),
  (scl [-40,34,-20,230],[573,580,1036,1332])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-43,232,47,46],[454,455,19]),
  (scl [45,42,43,231,-20,230],[578,1102,1391,1392,18]),
  (scl [-45,229,29,-20],[837,852,833,836,876,903,954,819,534,1220,16]),
  (scl [-102,-20,16,-243],[837,852,833,473,457,1385,1367,1357,1354,1178,15,1387,1046,242,246,1390,13,106,1393,1395,1277,1394,480,485,493,1018,579,1110,16,696]),
  (scl [-42,-17,-240,-20,-233,230,21],[970,535,1178,15,459,460,472,480,485,994,572,579,1110,23,696,941,231,1261]),
  (scl [-237,104,16,-243],[251,1354,1367,1385,1389,14,935,1048,1396,25,457,15,117,13,1397,970,903,473,1357,242,246,1394,1393]),
  (scl [104,16,-243],[251,1094,1385,1367,1357,1113,1354,1178,15,1389,14,935,457,473,535,536,1041,1048,863,1396,25,117,13,970,903,1397,1398,23,528,1001,22,1394,240]),
  (scl [236,226,237,77,16,81],[1094,1280,23,963,528,13,1056,529,607,22,1222,863]),
  (scl [-17,43,45,42,231,229,230],[851,844,1277,1102,304,307,18,887,431,438,960,1014,696,941,17,1261,440]),
  (scl [-18,237,81],[963,969,23]),
  (scl [-43,232,46],[288,1393]),
  (scl [16,-243],[251,1354,1178,15,1357,1113,1367,1385,1399,978,14,190,65,134,1400,217,175,1402,13,1403,970,903,1401,994,995,23]),
  (scl [-42,237,-243],[1404,1354,1178,363,1063,23,918]),
  (scl [-139,240,237,-243],[1354,1178,1079,1334,1120,1297,23,921,922,924,923,27]),
  (scl [-49,138,230,-16],[892,575,475,894,1260]),
  (scl [-27,138,230,-16],[289,290,420,421,1260]),
  (scl [-232,-227,-233,-243],[1404,1354,15,154,190,191,1406,919,1408,850,1101,134,1178,160,182,1287]),
  (scl [39,34,26,36,35,31,27,29,38,229,230],[1110,1261]),
  (scl [-227,-233,-243],[851,844,1404,845,1354,1178,15,154,190,191,1282,1405,350,1406,919,855,1407,1409,19,804,893,787,733,17]),
  (scl [-232,-233,-243],[251,1094,1411,14,473,863,1048,1041,1040,536,535,978,935,1354,1178,15,246,1387,23,25,528,244,22]),
  (scl [-233,-243],[251,1094,1404,1092,1354,1178,15,1411,14,935,473,978,535,536,538,1040,1041,1048,579,863,350,1412,19,1043,1044,475,706,1021,1391,1047,1242,25,230,226,22,23,528]),
  (scl [-240,237,46,-243],[251,1413,1298,1354,1178,23,393,20,312,14,1404,950,528,1282,1113,1295,1372,15,138,74,194,1251,19,147,163,1266,1293]),
  (scl [231,236,-104,-50,76,75,-243],[595,1404,1413,1295,1092,268,1283,1241,1221,18]),
  (scl [-232,29,-104,75,-80,77,-243],[251,1413,393,20,312,14,1404,950,528,1354,15,182,60,1415,139,124,1266]),
  (scl [237,46,-243],[251,1113,1413,1372,1298,1404,850,1354,1178,15,1282,1387,23,863,925,393,528,1203,20,312,950,14,1414,1406,25,919,1101,1416,19,1314,1259,1251,1256,121]),
  (scl [-138,-70,240,-243],[1413,1404,919,1111,1112,1120,1140,2,385,20,934,1386]),
  (scl [-20,-49,-243],[1413,312,1368,20]),
  (scl [-51,139,240,-243],[974,1023,1376,1076,25])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-49,240,-237,-243],[251,1133,1413,1404,1354,15,964,965,706,1117,1418,1142,1407,1136,1419,14,157,1420,20,1386,1221,1233,1232,822,952,24]),
  (scl [-47,240,-237,-243],[251,1404,1413,1295,1354,15,860,335,473,20,14,1420,172,1120,1291,902]),
  (scl [240,46,-243],[251,1417,1413,1372,1354,15,1421,1422,19,185,14,312,935,978,1048,20,25,1023]),
  (scl [-232,-51,46,-243],[251,1423,1417,1354,15,236,185,113,229,14,1246]),
  (scl [-47,-51,46,-243],[251,1424,1188,1423,1417,1404,1413,1295,1354,15,860,473,14,172,158,138,1291,1270]),
  (scl [-51,46,-243],[251,1423,1417,1413,1372,1404,1354,15,1188,1424,1425,19,706,1117,1419,14,172,158,138,1407,1270,919,1111,1112,1147,1120,2,385]),
  (scl [46,-243],[251,1413,1372,1404,1354,15,1417,1423,1426,20,312,335,14,185,158,194,19,1407,1251,919,882,1120]),
  (scl [-243],[251,1354,15,1178,1404,1413,1298,1356,1427,865,498,538,733,787,804,1288,14,172,23,393,20,1252,1300,1260,173,919,1406]),
  (scl [230,-46,34,138,-50],[251,851,844,1300,787,981,313,865,596,1051,312,14,308,15,803,802,595,409,1260,1332,1074,13,51,67,1268,424,430,431,17,1225,1226,1227,1228,21]),
  (scl [-46,45,138,-50],[251,1102,312,14,308,15,409,313,1300,1429,1252,43,13]),
  (scl [226,16,-230,-49,77,29,-50],[251,1210,312,14,308,15,409,1360,13,119,946,1273]),
  (scl [16,-230,-49,77,45,25,29,-50],[251,837,852,833,1210,1020,312,14,308,15,596,595,577,1431,29,39,1358,18,955,441,1236,16]),
  (scl [-230,232,-104,-50],[251,1133,837,852,833,335,336,883,1120,919,1255,1430,19,1210,1020,965,964,1113,1259,938,312,14,308,15,1050,413,1432,950,843,855,706,1134,1221,1233,1232,822,952,24,157,123,23,16,1202,1108]),
  (scl [27,229,232,-104,-50],[251,1094,335,336,883,1120,919,1255,1430,19,1433,1407,577,1074,1102,802,803,575,1332,1210,1020,468,1113,1259,904,938,596,1051,312,14,308,15,1050,595,413,409,947,1273,1261,13,857,431,576,956,1053,1173,18,50,49,48,23,528,22,605,1207,1211,21]),
  (scl [-27,230,39,34,-50],[851,844,803,802,427,440,17]),
  (scl [-33,232,-104,-50],[251,1094,1255,1102,335,336,883,1120,919,1430,19,575,1433,1435,1434,1407,577,1074,802,803,1332,468,1113,596,1051,312,14,308,15,1050,595,413,409,947,846,718,1224,1231,713,13,35,34,33,30,23,18,528,990,22,605,989,1223,21]),
  (scl [232,-104,-50],[251,851,844,883,1120,919,312,14,308,15,803,802,596,595,409,336,335,1255,1102,1430,19,575,1433,1407,1332,577,1435,1434,1436,17,431,1184,18,13,30]),
  (scl [-229,16,77,-232,-50],[251,312,14,308,15,1050,31,128,129,1400]),
  (scl [-38,45,-80,236,231,-50],[528,596,595,947,857,431,435,18,1283,1240]),
  (scl [39,38,26,34,229,230,29,-50],[851,844,803,802,1110,1435,17,1261,439]),
  (scl [45,-80,236,231,229,230,29,-50],[803,596,595,1102,1277,1439,1440,420,438,573,1269]),
  (scl [-226,71,229,230,240,233,-50],[251,837,852,833,1094,878,1182,1234,25,1437,938,312,14,308,15,803,1050,413,947,46,57,56,1355,23,1113,528,1441,836,876,903,954,985,819,847,1220,16,22,949]),
  (scl [16,229,230,240,233,-50],[251,878,1182,1234,25,1437,312,14,308,15,1050,596,595,409,1074,1442,13,970,993,903,1401,162,161,1400]),
  (scl [45,-16,229,230,-104,-50],[251,883,1120,855,950,1092,268,1437,919,938,312,14,308,15,803,802,1050,596,595,413,1102,1430,1260,1113,885,1269,46,162,161,23,1266]),
  (scl [229,230,240,233,-50],[251,837,852,833,878,1182,1234,25,1437,938,883,933,1050,1079,312,14,308,15,930,929,1443,850,950,843,1444,836,876,903,954,422,775,16,1099,890,1205,1265,27,181]),
  (scl [-45,-229,-104,-50],[251,1094,413,1050,1437,312,14,308,15,129,23,528,128,947,985,775,1438,22,1241]),
  (scl [-229,-104,-50],[251,1437,883,1120,919,312,14,308,15,1050,596,595,413,947,124,128,129,23,528,1446,1430,1113,1438,268,1092,1289,18,1221]),
  (scl [45,237,231,236,226,138,-50],[413,1050,23,528,596,595,947,1430,1113,1400,268,1092,1289,18,1221])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [240,233,-50],[251,837,852,833,1094,312,14,308,15,1234,1182,1050,413,947,878,25,883,938,1120,919,1437,1447,1445,40,145,139,146,23,528,1448,836,876,903,954,985,775,819,847,1220,16,22,949]),
  (scl [-45,-240,-50],[251,312,14,308,15,1050,413,409,903,775,819,1255,970,1220,147,183,58,180,130,13,656,23,1266]),
  (scl [-232,230,236,-240,-50],[251,1450,312,14,308,15,1050,596,595,413,409,163,183,58,130,1401,23,13,1441,1293]),
  (scl [-29,226,237,232,236,233,-50],[251,413,1050,23,528,1449,312,14,308,15,596,336,335,1306,1251,1293,19,173,1300]),
  (scl [226,237,230,236,233,-50],[251,1449,1451,312,14,308,15,1050,409,1452,902,1120,919,1314,13,1400,993]),
  (scl [237,230,236,233,-50],[251,1094,1449,1451,1450,312,14,308,15,1050,413,947,336,335,23,528,1453,36,73,52,1300,1441,1113,19,1066,468,904,22,1120,881]),
  (scl [230,236,233,-50],[251,1449,1450,312,14,308,15,596,595,336,335,1451,1454,170,137,71,1371,1288,268,1092,1314,865,18,919,19,1120,1251,895]),
  (scl [236,233,-50],[251,1449,1450,312,14,308,15,1050,413,336,335,1455,158,44,147,23,1452,528,902,1120,919,1430,1113,19,1400,1251]),
  (scl [233,-50],[251,312,14,308,15,1050,596,595,413,409,1449,1450,1456,192,156,68,180,169,136,23,1401,13,268,1092,1314,18,919,1111,1112,896,1120,1140,6,381]),
  (scl [-236,-50],[251,1457,312,14,308,15,1234,1182,878,175,187,1437,25]),
  (scl [232,-50],[251,1458,1457,312,14,308,15,1050,596,595,413,409,1255,1437,1386,63,152,189,167,133,23,1401,1439,1441,13,1088]),
  (scl [-50],[251,308,312,878,413,1050,1182,1234,15,14,1457,1458,1459,55,160,176,178,127,144,177,23,25,1300,938,1113,1266,1441,819]),
  (scl [-16,81,230,229,240,237,231,236],[850,1282,863,1284,23,1297,919,1101,1408,1287]),
  (scl [81,230,229,240,237,231,226,236],[1402,1461,13,1400,993]),
  (scl [-17,75,-21,76,236],[1094,313,993,1056,1177,22]),
  (scl [-233,-228,-227,-232,236],[55,160,176,178,127,144,174,1462,877,414,1178,1340,863,1463,13,1288,865,1289,1177]),
  (scl [-105,242,117,116,120],[1030,1075,27]),
  (scl [-74,42,-16,-139,-104,230,229,231,27,43,36],[1092,268,1142,1120,911,1286,1241,1067,18,901,896,1147,2]),
  (scl [-16,-104,230,229,231,233],[1460,20,1076,1120,902,911,1188,502,1356,268,1092,1295,1466,953,1139,1114,903,906,18,905,896]),
  (scl [-228,-227,236,-232],[1094,1460,1464,1298,1309,20,1079,393,974,1023,1024,1025,23,184,162,129,57,146,183,1465,25,1076,1120,902,1467,1187,13,1272,993,1056,561,406,940,863,22,1063,725]),
  (scl [-237,-227,-232,236],[1460,1468,15,1072,414,838,20,255,209,219,199,213,96,1340,863,1463,13,1288,1289,865,1177]),
  (scl [-74,-16,-21,-227,-232],[1460,1322,1051,1083,848,1092,861,268,838,20,1072,1002,1109,1168,1177,337,1085,804,864,18,1352,203,1260]),
  (scl [230,74,-16,-21,236],[1094,851,844,1096,1113,1322,1051,848,845,1072,414,1342,863,22,889,908,1103,1104,17,1260,854,855,856,1120,909,907,8]),
  (scl [-16,-227,-232,236],[1460,1133,1469,1468,15,1072,414,838,20,1080,1004,1322,1470,952,1096,1113,1471,203,210,1293,1289,479,863,912,1049,1091,857,866,1134,24]),
  (scl [-230,96,-227,-232,236],[1460,1133,1472,1468,15,1072,414,838,20,1080,1004,255,210,83,13,999,1463,863,912,1049,866,24]),
  (scl [100,-75,96,16,-21,-227,-232],[1460,1133,1160,720,719,863,866,1049,912,838,20,1080,1072,1004,255,1114,24,906,97,200,1146,13,1273]),
  (scl [-75,230,96,16,-21,-227,-232],[1460,838,20,255,863,1474,999,13,77,94,88,1340]),
  (scl [-38,43,231,41,42,45],[431,435,18])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-40,34,35,230,-21],[573,1163,1332]),
  (scl [74,-227,-232,236],[1460,1094,851,844,1428,1472,1468,15,1072,414,838,20,1176,1158,1157,1156,255,952,1096,1113,1473,1475,1463,22,13,944,945,985,986,988,1238,77,88,1087,847,1093,1277,1476,1477,18,438,503,696,697,17,1410,1081,1065,28]),
  (scl [-227,-232,236],[1428,833,852,837,844,851,1460,1468,15,255,838,1072,1156,1157,1158,1176,20,414,1472,1478,254,942,984,1002,1168,1177,755,987,1463,849,1085,865,873,787,804,13,83,77,88,1477,1268,1277,1476,955,441,697,17,16,1081,1065,28]),
  (scl [43,45,41,42,231,-237,-20,-232],[578,256,15,457,1394,18,108,268,307,13]),
  (scl [45,41,42,231,-237,-20,-232],[1460,837,852,833,256,15,1048,978,457,935,1102,1277,1480,858,425,502,1009,1010,20,235,228,245,112,25,1046,1390,902,13,1120,843,919,855,1260,1245,1007,16]),
  (scl [-233,-45,-237,-20,-232],[256,15,1048,978,935,228,245,1395,25,1046]),
  (scl [-45,-237,-20,-232],[1460,256,15,1048,978,457,935,903,970,1482,20,1023,1039,25,13,113]),
  (scl [-230,-237,-228,103,104,105,-232],[1460,236,235,25,20,1023]),
  (scl [-51,-237,-20,-232],[935,978,1048,256,15,1484,1023,25,113,229,1246]),
  (scl [-232,236],[1460,1094,251,1479,14,256,935,457,473,978,535,536,1040,1041,1045,1048,15,863,22,528,23,1483,1102,1484,1391,1485,20,245,112,25,238,1390,1481,13,579,1144]),
  (scl [231,45,226,230,-102,43,-20],[457,1390,1394,13,579,1144]),
  (scl [-42,229,34,230,29,-20],[459,460,485,572,579,472,480,696,1410]),
  (scl [35,39,36,34,226,230,-102,-20],[851,844,1046,902,1120,919,457,1260,13,1015,1031,17,857]),
  (scl [-35,229,29,-20,232],[538,473,290,292,1029,1242,19]),
  (scl [-39,67,229,226,29,-20,232],[837,852,833,538,473,457,293,870,885,420,1008,575,16,19,488,880,13]),
  (scl [34,226,230,-102,-233,-20,-237,-228,232],[1046,538,1403,473,457,903,1487,227,1488,1051,1490,1491,1489,289,716,19,892,1242,13,1013]),
  (scl [226,230,-102,-233,-20,-237,-228,232],[538,473,457,1492,962,970,1102,579,13,446,350,19]),
  (scl [230,-102,-233,-20,-237,-228,232],[1046,538,1403,1493,106,111,1395,1394,1102,1488]),
  (scl [-102,-233,-20,-237,-228,232],[538,1403,457,1046,1494,109,233,226,1390,1395,13,268,1092,1047,18,579]),
  (scl [-42,-233,226,230,-240,-20],[457,256,579,1397,1092,13]),
  (scl [-233,226,230,-240,-237,-20,232],[538,1403,256,15,473,231,241,1496,1394,446,1395,19,1005]),
  (scl [226,230,-240,-237,-20,232],[1460,256,15,1032,538,473,1497,1372,20,19,1024,1025,1246,1026,1028,232,27]),
  (scl [-49,229,27,-20,26],[1242,1021]),
  (scl [-226,-240,-237,-20,232],[1460,256,15,538,473,116,107,1372,20,19,1152,1188,1499]),
  (scl [-240,-237,-20,232],[1460,256,15,1032,538,473,1500,1498,237,1372,20,19,1024,1025,1152,1188,1499,1026,1028,232,27]),
  (scl [-20,236],[1094,1460,1486,256,935,473,978,535,536,1040,1041,1045,1048,15,863,22,528,23,1501,25,1023,1495,20]),
  (scl [29,27,26,-49,47,229,230,226,232,236],[816,902,1275,1120,1407,919]),
  (scl [-29,-49,-76,226],[966,958,1066,487,904,13,1120,706,895])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-49,-76,47,229,230,226,231,232,236],[851,844,446,575,1102,1277,1504,1503,289,290,427,440,17]),
  (scl [-27,230],[851,844,289,290,420,421,427,440,17]),
  (scl [38,35,39,36,26,34,229,230,226],[851,844,837,852,833,1110,1506,1153,17,845,272,439,16,961,487,13]),
  (scl [-137,-38,45,49,47,231,236,232],[857,863,904,1120,1155,905,1288,896,865,1403,19,1476,714,943,1289]),
  (scl [-73,16,226],[1056,817,13]),
  (scl [-38,45,49,47,229,230,226,231,236,232],[1094,1277,863,1506,857,1508,1066,856,1275,454,714,818,1509,22,958,943,13,1401]),
  (scl [-35,49,47,232],[1029,804,19]),
  (scl [-39,45,49,47,226,231,236,232],[863,426,438,573,574,787,1403,19,18,714,400,1063,566,13,845,1289,725]),
  (scl [34,49,47,229,230,226,231,236,232],[1511,903,1277,1510,1512,1507,888,425,459,1014,1401,18,268,452,13]),
  (scl [49,47,229,230,226,231,236,232],[1094,837,852,833,863,1506,1513,835,847,291,423,733,1185,1220,945,19,714,22,973,890,1073,16]),
  (scl [47,229,230,226,231,236,232],[1094,1506,863,1514,446,966,468,470,1505,1277,22,1503,408,1066,487,13,904,656,843,1407,706,1117,1067,901,1147,2]),
  (scl [-16,-29,81,-228,-47],[251,1094,1460,1066,904,473,14,462,860,1282,1291,1078,165,931,20]),
  (scl [-29,81,-228,-47,232,229,230,226],[251,473,14,462,445,346,288,253,1516,1306,1271,13,1222,1401,607,165,23]),
  (scl [-231,237,-228,-233,16,-47],[251,1133,473,14,860,1049,1000,998,445,867,47,166,164,13,993,999,1400,1178,1080,866,24]),
  (scl [227,20],[251,14]),
  (scl [30,24,31,26,29,27,25,229],[833,852,837,16]),
  (scl [33,38,230,35,36,39,34],[844,851,17]),
  (scl [51,233],[1460,20]),
  (scl [76,73,77,74,236,75],[1094,22]),
  (scl [94,97,96,95,239,99,98,100],[1133,24]),
  (scl [122,121,123,124,125,126],[1428,28]),
  (scl [-97,-21],[1133,1080]),
  (scl [-17,38,26,-21,-228,-233,29,-47],[860,1160,719,463,402,848,1176,1158,1157,1156,473,1519,781,464,707,1273,1525,120,1081,1521]),
  (scl [-81,231,-228,-233,16,29,-47],[1074,473,1519,860,402,781,464,462,445,288,1178,434,848,463,1160,1148,1277,1110,1020,719,1476,1527,13,41,32,1261]),
  (scl [39,38,45,29,229,230,231,-47],[1277,1102,1506,781,464,462,288,1332,1410,1269,696]),
  (scl [-39,45,231,-47],[462,288,426,438,573,18]),
  (scl [45,29,-80,229,230,231,-47],[462,288,1530,1529,1476,898,1218]),
  (scl [-226,81,231,-228,-233,-47],[473,1519,346,41,62,63,32,1506,23,1297,904,1066,1531,836,876,903,954,1220,891,1520])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [81,231,-228,-233,16,-47],[473,1519,462,445,346,288,1532,13,304,307,970,1222,903,607,1530,1476,18,23,941,150,132,1529]),
  (scl [231,-228,-233,16,-47],[1074,473,1519,860,402,781,464,462,445,288,1533,1178,434,1528,1156,1157,1158,1176,1070,848,463,1148,1476,1525,1065,707,1521,13,41]),
  (scl [-228,-233,16,-47],[473,1519,1534,165,1518]),
  (scl [-29,16,-21,-233,-231,-47],[463,1110,860,402,848,1176,1158,1157,1156,1072,473,1519,781,464,445,1146,1070,487,1155,1525,13,1065,82,1521]),
  (scl [-226,230,16,-21,-233,-231,-47],[1536,902,1120,904,1074,860,1160,720,719,1020,866,463,402,848,1526,473,1519,1049,781,1000,998,979,464,867,76,89,91,1410,1524,857,576,1172,956,1200,1053,1173,21]),
  (scl [230,16,-21,-233,-231,-47],[463,860,402,848,1176,1158,1157,1156,781,464,445,1537,13,707,1159,1525,1521,1081]),
  (scl [16,-21,-233,-231,-47],[860,1160,720,719,473,1519,445,1536,1538,82,195,13,1273]),
  (scl [-21,-233,-231,-47],[473,1519,860,1049,1000,998,867,1526,866,1160,1539,706,1342,1343,1134,205,1524]),
  (scl [-233,-231,-47],[473,1519,1540,15,1178,1535,165,1282]),
  (scl [-231,-47],[473,1519,997,346,1541,1309,1522,1072,1079,393,1023,1024,1025,15,23,50,162,170,171,142,126,1517,1465,902,25,1120,1076]),
  (scl [-16,230,-51,-47],[1542,781,464,462,288,860,268,845,1092,869,1291,481,902,479,1135,1120,857,18,1199,1521,422]),
  (scl [230,233,-47],[346,1309,1522,393,23,1072,15,1025,1024,1023,1079,1542,473,1519,781,997,1543,1074,1272,57,71,35,72,1355,1465,1381,25]),
  (scl [233,-47],[1542,473,1519,997,462,346,860,1309,1522,1072,1079,393,1023,1024,1025,15,23,1544,159,158,42,1465,1272,25,1291,1076,902,1120]),
  (scl [-228,-230,-47],[1545,1542,473,1519,860,1049,1000,998,462,867,288,1535,150,151,268,1092,897,1291,1282,347,479,1178,18,857,1526,866,1134,1524]),
  (scl [-16,-230,-47],[1546,15,860,1160,719,1020,463,1110,1542,402,1083,1277,866,1526,1545,473,1519,1049,1000,998,462,867,850,861,1291,1343,1091,479,1134,1524,196,1520,1108,1097,1099,1100,1129,626,1201,11]),
  (scl [-17,-230,-47],[1546,15,860,1160,719,463,1110,1542,402,1083,1277,866,1526,1545,473,1519,1049,1000,998,867,999,487,1273,1524,196]),
  (scl [-30,-230,-47],[860,1546,15,1160,1547,577,402,1083,1542,462,288,429,441,18]),
  (scl [-230,-47],[1545,1542,473,1519,860,402,462,445,288,1546,15,1072,1156,1157,1158,1176,1083,463,1160,1277,1110,1020,719,1547,577,1548,1476,13,1153,75,1549,1520,1146,1070,1525,1174,1069,1154,1068,1206,18]),
  (scl [-29,-47],[1550,1545,1542,860,402,781,464,462,1066,1291,904,1535,1120,15,1155,1072,1156,1157,1158,1176,848,463,1070,1521,1525,1065]),
  (scl [16,-47],[1550,1545,1542,860,402,781,464,462,288,1074,1535,15,1156,1157,1158,1176,848,1083,463,1160,1148,1476,1521,1224,1081,1174,1525]),
  (scl [-47],[288,462,473,781,1519,1542,1545,1550,1506,1551,902,1120,1552,268,850,861,1092,1342,884,479,855,15,1178,1282,132,1269,836,903,954,1520,1108,1098,1100,1099,1097,1084,1201,10]),
  (scl [-75],[1553,863]),
  (scl [-232,21,-233],[1178,15,1486,175,244,243,1519,1387,935,978,1048,25]),
  (scl [21,-16,-233,42,231,230],[1553,1554,1288,865,1051,880,15,1178,1079,1555,1403,19,446,1407,706,1117,1394,919,1111,1112,1140,1519,1120,2,6,895,901,381,1289,186,188,23,921,922,924,923,27]),
  (scl [-16,-233,42,231,230],[1553,1051,268,1092,1288,865,1556,256,1004,1526,1177,1083,1471,1324,478,1519,952,221,18,1093,914,1086,1180,1082,1119,1524,1121,1122,1123,1124,1105,1106,1107,12]),
  (scl [-232,-21,-233,42,231,230],[1553,256,1519,1051,1083,1526,1072,1004,255,1557,1486,198,221,95,1345,13,313,999,1401,1177,455,871,952,1346,488,1146,1167,1166,675,1524]),
  (scl [-25,41,43,45,42,231],[887,732,18]),
  (scl [41,46,-21,-233,42,231,230],[1553,1558,1337,1403,1051,1083,1277,256,1519,848,1176,1158,1157,1156,1072,255,1557,1506,1476,1153,1559,1087,1477,18,438,1014,696,1521,1224,1081,1525,1065,1174,1261,1346,79,13])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [-41,34,-21,230],[1554,1176,1158,1157,1156,888,896,898,426,592,1224,1179,1521,1525,857,1175]),
  (scl [-21,-233,42,231,230],[1557,1074,1051,1506,255,256,982,1072,1156,1157,1158,1176,848,1083,1519,1277,1561,1560,873,313,981,597,1208,787,804,980,1096,13,1476,1085,1332,1521,18,718,1162,1161,1081,430,1525,21,1065,78,1261]),
  (scl [-139,242,240,237,81],[1079,1120,1297,23,921,922,924,923,27]),
  (scl [-46,-233,42,231,230],[1562,1178,15,1557,1506,865,873,313,497,498,532,538,597,733,1208,787,804,13,1277,1519,1476,32,62,63,64,1153,1563,904,1066,1261,1520,1014,429,1268]),
  (scl [-226,-227,46,232,81,-228,16,-233,42,231,27],[1553,1403,61,32,62,63,64,1278,1563,19,904,446,966,1020,577,1066,1277,1476,1153,1520,429,441,18]),
  (scl [237,-227,-233,42,231,230],[1506,1557,1562,15,1178,1555,1564,1565,1403,1113,1402,1400,13,131,970,1401,903]),
  (scl [-227,-233,42,231,230],[1553,1564,1562,1555,1178,15,1557,1506,1565,1566,186,132,1515]),
  (scl [-233,42,230,231],[1553,1557,1562,15,1178,1555,1564,1403,1567,1519,457,535,1502,1394,903,446,970,19,13,991,114,23]),
  (scl [-20,233],[1298,1309,1522,393,23,1023,974,935,978,1485,1501,25]),
  (scl [-105,232,233,231,230],[1553,1569,1519,1298,1309,1522,393,23,1072,15,1025,1024,1079,1372,928,1465,1120,72,193,919,1317,1407,1288,19,865]),
  (scl [-16,-139,232,-51,48,42,231],[1553,1120,902,1142,911,502,268,1092,1288,1112,1139,865,903,19,18,1117,1147,2,385]),
  (scl [240,232,42,231,230],[1568,1570,1569,1519,1298,1309,1522,393,23,1072,15,561,1023,974,1372,1356,25,1076,1120,902,1187,1571,1074,13,1381,35,1355]),
  (scl [232,42,231,230],[1553,1568,1569,1519,1298,1309,1522,393,23,1072,15,1572,137,71,192,1515]),
  (scl [42,231,230],[1568,1298,1309,1522,1072,393,15,23,1569,1519,1573,1486,179]),
  (scl [-237,-227,-236,-232],[179,220,15,1522,1138]),
  (scl [-21,-227,-232,-42],[1486,400,838,915,1322,1522,970,13,95]),
  (scl [-227,-232,-42],[1486,1575,1576,1178,1555,1298,1522,23,393]),
  (scl [-232,-42],[1577,1519,256,1569,1555]),
  (scl [-237,-20,232],[256,15,1569,1048,978,935,1501,1495,25]),
  (scl [-20,-42],[1578,400,256,935,978,535,1045,1048,1502,1569,579,15,1092,1579,23,1387,994,25,13,115]),
  (scl [233,237],[1298,1309,1522,23,393]),
  (scl [-80,-228,-233,-42],[1553,1554,1580,1519,1578,598,1113,755,1063,400,991,528,994,918,19,13,468,61,1523]),
  (scl [81,237,-42],[1553,1554,1581,1580,1519,1578,598,1113,755,1063,400,1072,15,1582,23,992,533,363,1183,19,13,468,61,1523]),
  (scl [237,-42,27],[1553,1580,1519,1578,598,572,400,1581,1583,1178,1526,915,1322,1054,466,486,1057,1337,970,1102,19,13,1073,79,1520,1058,1059,1060,1061,1062,1064,5,1131]),
  (scl [-236,-233,-237,-42],[1580,1519,400,102,186,15,915,1322,970,13]),
  (scl [-233,231,230],[1553,1506,1574,1584,1580,1519,1578,598,1585,1337,15,62,132,1515]),
  (scl [231,230],[1553,1506,1574,598,1578,1580,1519,1584,1586,1309,1522,1295,1570,1072,974,1023,15,1381,25,137,71,192,1515]),
  (scl [-149,-136,-139,-51],[1142,1120,911,2,385])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC27 : List Step := [
  (scl [233,-231],[1553,1309,1372,1522,1569,1581,1072,1079,974,1023,1024,1025,1519,15,50,162,170,171,1465,25,1076,911,1120,1142,902,1306,1112,1588,1140,1117,19,1095,382,7]),
  (scl [-20,-237,-233],[256,1579,1555]),
  (scl [-237,-16,230],[1553,1587,1589,1590,1519,165,213,15,1324,733,787,804,1096,893,864,1260,1352]),
  (scl [232,-21,-16,230],[1553,478,706,1506,1591,1584,1051,848,1324,1511,787,1096,893,864,1260,1352]),
  (scl [-232,-227,-231],[1589,1486,212]),
  (scl [-227,-16,230],[1553,1506,1591,1584,350,845,1587,1589,1593,1592,15,1178,168,167,1563,919,855,1407,19,1511,733,787,893,1521]),
  (scl [-16,230],[1587,1589,1591,1594,1519,256,935,978,1045,1048,1502,15,1387,240,25]),
  (scl [-20,21,-231],[1589,1555,1178,15,935,978,1048,1502,1579,240,1387,25]),
  (scl [21,230],[1595,1587,1589,15,1178,1596,1519,165,47,164,1402,13,1400,993]),
  (scl [-140,-46,34,230],[1597,1208,1085,804,787,1176,1158,1157,1156,1072,1595,902,1155,1070,1521,1525,1065]),
  (scl [38,236,34,230],[1554,1553,1597,1072,1587,256,1519,1593,1337,1598,1146,1589,1595,255,414,1463,13,76,1208,1085,804,787,873,1506,1521,1261,758]),
  (scl [236,67,230],[1553,1554,1597,848,1587,256,1519,1593,1072,414,982,255,1595,1074,1589,1337,1463,981,980,13,89,1598,1120,904,1599,857,576,956,1169,1171,21]),
  (scl [-48,96,100,239,-21],[1526,1004,1003,1164,1165,1524]),
  (scl [-236,230],[1553,1587,1597,256,1519,1593,1526,1004,255,1595,1589,215,90,13,313,999,1177,952,1601,19,964,965,675,1524]),
  (scl [230],[1553,1587,1597,256,1519,1593,1602,1337,1600,598,1051]),
  (scl [-231,236,-21],[1554,1553,1603,1486,1337,1096,900,1212,1114,865,1115,1116,1208,1170,873,1072,414,1463,838,1522,256,1519,1118,255,82,206,195,13,1217,864,813,1352,1145,841,1520,1108,1125,1126,1127,1128,26]),
  (scl [-30,231,42,43,45,41],[429,441,18]),
  (scl [-27,236,-21],[1553,1604,1486,1337,598,597,865,697,1151,1268]),
  (scl [236,-21],[1553,1554,1603,1072,414,838,1522,256,1519,1176,1158,1157,1156,982,255,1486,1337,1463,865,873,497,498,981,597,598,1208,980,1051,1604,1288,1277,1476,1074,13,1153,75,84,1605,1606,1520,1066,1070,1146,904,1525,1069,1068,1268,424,430,1149,1150,1141,21]),
  (scl [-29,38,-21],[1603,1553,838,1522,256,1519,1607,208,85,1176,1158,1157,1156,1526,255,1073,1070,1088,1525,13,313,976,19,1174]),
  (scl [46,24,-21],[1553,1603,857,1608,838,1522,256,1519,1607,85,1345,208,204,1526,1004,255,1177,1324,952,13,970,999,488,903,1346,1277,964,965,719,1273,675,196,1524]),
  (scl [-46,-21],[1603,838,1522,256,1519,1607,204,85,255,865,313,1288,13]),
  (scl [-21],[1603,1553,255,256,838,1519,1522,1607,85,204,208,1345,1610,1403,1324,1609,13,1153,1220,872,915,1476]),
  (scl [228],[1611,15]),
  (scl [-81],[1611,1178]),
  (scl [-120],[1613,1079]),
  (scl [232,231,-17,46,-24],[1553,1016,304,1220,903,469,955,1403,19,18,566]),
  (scl [-232,-17],[1611,1578,1555,561,1522])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC28 : List Step := [
  (scl [-17,46,-24],[1553,1603,1612,1613,1016,1616,19,1615,991,992,1372,233,23]),
  (scl [-231],[1611,1603,1612,1589,1596,140,1519]),
  (scl [-48,-233,-24],[1613,1612,1603,991,992,1017,23,1519,150]),
  (scl [-233,232,46,-24],[1553,1612,1603,1613,1618,1113,1153,427,1619,19,1019,1519,149,150,41,1584,1400,1293,479]),
  (scl [232,46,-24],[1553,1603,1612,1618,1617,1153,1620,1372,1522,1569,1581,19,1189,1197,1519,42,13,1571,839]),
  (scl [-232],[1611,1603,1612,1486,1555,145,1569,1519]),
  (scl [-24],[1622,1618,955,469,1621,865,597,598,1268]),
  (scl [-226,-227],[1612,1603,41,42,1581]),
  (scl [-46],[1618,865,313,532,538,1288,1519,13,1624]),
  (scl [-77],[1625,1113]),
  (scl [-43],[1625,1622,1403]),
  (scl [233],[1603,1612,1614,1618,1622,1372,1522,1569,1581,974,1023,1024,1025,1519,159,155,158,42,122,1465,1371,25,1295,1571,1076]),
  (scl [-237],[1612,1603,1628,150,1590,1519]),
  (scl [-102],[1629,1613,1387]),
  (scl [-42],[1629,1613,1583]),
  (scl [-20],[1630,1629,1613,1612,1628,1625,1553,1622,1623,1627,1631,1618,935,978,535,1048,1502,578,25,23,230,991,19,446,966,1020,1022,1021,1277,1520,1006,1037,18]),
  (scl [227],[1632,1519]),
  (scl [-226],[1633,1624]),
  (scl [-236],[1633,1603,1612,1628,149]),
  (scl [-48],[1635,1629,1278]),
  (scl [16],[1635,1626,1634,1629,1613,1400]),
  (scl [49],[1636,1622,1553,1625,19]),
  (scl [70],[1637,1638,1117]),
  (scl [-79],[1637,1554,1635,1618,1284]),
  (scl [-73],[1638,468]),
  (scl [80],[1640,1613,1629,23]),
  (scl [-76],[1642,528]),
  (scl [-74],[1642,1639,1637,1230])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC29 : List Step := [
  ([],[1643,1644,1641,1626,1635,1554,1523])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24,traceTableC25,traceTableC26,traceTableC27,traceTableC28,traceTableC29].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL11100
namespace FLTrial.K9RefinedL11100
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,3,4,5,6,7,9,10] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,3,4,5,6,7,9,11] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,4,5,6,7,10,11] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,4,5,6,8,10,11] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,4,5,6,7,8,10,11] [⟨154,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,4,5,6,7,9,12] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨194,-1⟩],
  .ray [0,1,3,4,5,6,7,10,12] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨169,-1⟩,⟨194,-1⟩],
  .ray [0,1,3,4,5,6,7,11,12] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨195,-1⟩,⟨194,-1⟩],
  .ray [0,1,3,4,5,6,8,10,12] [⟨140,-1⟩,⟨139,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨194,-1⟩],
  .ray [0,1,4,5,6,7,8,10,12] [⟨154,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨194,-1⟩],
  .ray [0,1,4,5,6,7,8,11,12] [⟨154,-1⟩,⟨153,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨195,-1⟩,⟨194,-1⟩],
  .ray [0,1,5,6,7,8,9,11,12] [⟨174,-1⟩,⟨171,-1⟩,⟨172,-1⟩,⟨173,-1⟩,⟨170,-1⟩,⟨195,-1⟩,⟨194,-1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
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
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [3,4,5,6,7],
  .capacity [3,4,5,6,8],
  .capacity [3,4,5,6,9],
  .capacity [3,4,5,6,10]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [3,4,5,6,12],
  .capacity [3,4,5,6,13],
  .capacity [3,4,5,6,14],
  .capacity [3,4,5,6,17],
  .capacity [3,4,5,6,19],
  .capacity [3,4,5,6,20],
  .capacity [3,4,5,7,8],
  .capacity [3,4,5,7,9],
  .capacity [3,4,5,7,10],
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,7,16],
  .capacity [3,4,5,7,17],
  .capacity [3,4,5,7,19],
  .capacity [3,4,5,8,9],
  .capacity [3,4,5,8,10],
  .capacity [3,4,5,8,12]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [3,4,5,8,13],
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,16],
  .capacity [3,4,5,8,17],
  .capacity [3,4,5,8,19],
  .capacity [3,4,5,8,20],
  .capacity [3,4,5,9,10],
  .capacity [3,4,5,9,13],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,17],
  .capacity [3,4,5,9,19],
  .capacity [3,4,5,9,20],
  .capacity [3,4,5,10,13],
  .capacity [3,4,5,10,14],
  .capacity [3,4,5,10,17],
  .capacity [3,4,5,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [3,4,5,10,20],
  .capacity [3,4,5,12,14],
  .capacity [3,4,5,12,16],
  .capacity [3,4,5,13,17],
  .capacity [3,4,5,13,20],
  .capacity [3,4,5,14,16],
  .capacity [3,4,5,14,17],
  .capacity [3,4,5,14,19],
  .capacity [3,4,5,16,17],
  .capacity [3,4,5,17,20],
  .capacity [3,4,6,7,10],
  .capacity [3,4,6,8,10],
  .capacity [3,4,6,9,10],
  .capacity [3,4,6,10,12],
  .capacity [3,4,6,10,13],
  .capacity [3,4,6,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [3,4,6,10,20],
  .capacity [3,4,7,8,10],
  .capacity [3,4,7,9,10],
  .capacity [3,4,7,10,12],
  .capacity [3,4,7,10,13],
  .capacity [3,4,7,10,19],
  .capacity [3,4,7,10,20],
  .capacity [3,4,8,9,10],
  .capacity [3,4,8,10,12],
  .capacity [3,4,8,10,13],
  .capacity [3,4,8,10,16],
  .capacity [3,4,8,10,20],
  .capacity [3,4,8,19,20],
  .capacity [3,4,9,10,12],
  .capacity [3,4,9,10,13],
  .capacity [3,4,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [3,4,9,10,16],
  .capacity [3,4,9,10,19],
  .capacity [3,4,9,10,20],
  .capacity [3,4,10,12,19],
  .capacity [3,4,10,12,20],
  .capacity [3,4,10,13,14],
  .capacity [3,4,10,13,19],
  .capacity [3,4,10,13,20],
  .capacity [3,4,10,16,19],
  .capacity [3,5,6,10,14],
  .capacity [3,5,6,14,17],
  .capacity [3,5,7,9,14],
  .capacity [3,5,7,10,14],
  .capacity [3,5,7,14,20],
  .capacity [3,5,8,10,14],
  .capacity [3,5,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [3,5,9,14,17],
  .capacity [3,5,10,13,14],
  .capacity [3,5,10,13,17],
  .capacity [3,5,10,14,17],
  .capacity [3,5,10,17,20],
  .capacity [3,9,14,19,20],
  .capacity [4,5,6,7,8],
  .capacity [4,5,6,7,10],
  .capacity [4,5,6,7,13],
  .capacity [4,5,6,7,14],
  .capacity [4,5,6,7,16],
  .capacity [4,5,6,8,9],
  .capacity [4,5,6,8,13],
  .capacity [4,5,6,8,14],
  .capacity [4,5,6,9,10],
  .capacity [4,5,6,9,13]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [4,5,6,9,14],
  .capacity [4,5,6,9,17],
  .capacity [4,5,6,10,13],
  .capacity [4,5,6,10,14],
  .capacity [4,5,6,10,17],
  .capacity [4,5,6,10,20],
  .capacity [4,5,6,13,14],
  .capacity [4,5,6,13,17],
  .capacity [4,5,6,14,17],
  .capacity [4,5,6,17,20],
  .capacity [4,5,7,8,9],
  .capacity [4,5,7,8,10],
  .capacity [4,5,7,8,13],
  .capacity [4,5,7,8,14],
  .capacity [4,5,7,8,16],
  .capacity [4,5,7,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [4,5,7,9,13],
  .capacity [4,5,7,9,14],
  .capacity [4,5,7,9,17],
  .capacity [4,5,7,9,19],
  .capacity [4,5,7,10,13],
  .capacity [4,5,7,10,14],
  .capacity [4,5,7,10,16],
  .capacity [4,5,7,10,17],
  .capacity [4,5,7,10,19],
  .capacity [4,5,7,10,20],
  .capacity [4,5,7,13,14],
  .capacity [4,5,7,13,17],
  .capacity [4,5,7,14,16],
  .capacity [4,5,7,14,17],
  .capacity [4,5,7,14,19],
  .capacity [4,5,8,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [4,5,8,9,13],
  .capacity [4,5,8,9,14],
  .capacity [4,5,8,9,17],
  .capacity [4,5,8,10,13],
  .capacity [4,5,8,10,14],
  .capacity [4,5,8,10,16],
  .capacity [4,5,8,10,17],
  .capacity [4,5,8,10,19],
  .capacity [4,5,8,13,17],
  .capacity [4,5,8,14,17],
  .capacity [4,5,8,14,19],
  .capacity [4,5,8,14,20],
  .capacity [4,5,8,16,17],
  .capacity [4,5,9,10,12],
  .capacity [4,5,9,10,13],
  .capacity [4,5,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [4,5,9,10,16],
  .capacity [4,5,9,10,17],
  .capacity [4,5,9,13,14],
  .capacity [4,5,9,13,17],
  .capacity [4,5,9,13,19],
  .capacity [4,5,9,13,20],
  .capacity [4,5,9,14,17],
  .capacity [4,5,9,14,19],
  .capacity [4,5,9,14,20],
  .capacity [4,5,10,13,14],
  .capacity [4,5,10,13,17],
  .capacity [4,5,10,13,19],
  .capacity [4,5,10,14,17],
  .capacity [4,5,10,14,20],
  .capacity [4,5,10,17,20],
  .capacity [4,5,13,14,17]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [4,5,13,14,19],
  .capacity [4,5,13,17,20],
  .capacity [4,6,7,8,10],
  .capacity [4,6,7,10,16],
  .capacity [4,6,8,10,20],
  .capacity [4,6,9,10,13],
  .capacity [4,6,9,10,14],
  .capacity [4,6,9,10,16],
  .capacity [4,6,10,13,16],
  .capacity [4,6,10,16,20],
  .capacity [4,7,8,9,10],
  .capacity [4,7,8,10,13],
  .capacity [4,7,8,10,16],
  .capacity [4,7,8,10,18],
  .capacity [4,7,8,10,19],
  .capacity [4,7,9,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [4,7,9,10,14],
  .capacity [4,7,9,10,16],
  .capacity [4,7,10,16,19],
  .capacity [4,8,9,10,13],
  .capacity [4,8,9,10,14],
  .capacity [4,8,9,10,19],
  .capacity [4,8,10,13,16],
  .capacity [4,8,10,13,19],
  .capacity [4,8,10,13,20],
  .capacity [4,8,10,16,19],
  .capacity [4,9,10,12,14],
  .capacity [4,9,10,13,14],
  .capacity [4,9,10,13,16],
  .capacity [4,9,10,13,19],
  .capacity [4,9,13,16,20],
  .capacity [4,9,13,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [4,9,14,19,20],
  .capacity [5,6,7,10,14],
  .capacity [5,6,8,10,14],
  .capacity [5,6,9,10,14],
  .capacity [5,6,9,14,17],
  .capacity [5,6,10,13,17],
  .capacity [5,6,10,14,17],
  .capacity [5,6,14,17,19],
  .capacity [5,7,8,10,14],
  .capacity [5,7,8,14,17],
  .capacity [5,7,9,10,14],
  .capacity [5,7,9,14,17],
  .capacity [5,7,10,14,17],
  .capacity [5,8,9,10,14],
  .capacity [5,8,9,17,19],
  .capacity [5,8,10,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [5,8,10,14,17],
  .capacity [5,8,10,14,20],
  .capacity [5,9,10,13,14],
  .capacity [5,9,10,13,17],
  .capacity [5,9,10,14,17],
  .capacity [5,9,10,14,20],
  .capacity [5,10,14,19,20]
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
noncomputable def units : List Lit := scl [1,7,12,-19,-128]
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

end FLTrial.K9RefinedL11100

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL11100_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL11100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL11100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL11100_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL11100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL11100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL11100_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL11100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL11100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL11100_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL11100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL11100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL11100_128 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL11100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 128 = true ↔ 3 * a 1 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL11100.rows 222 a h0
    (flagAssign a 9 222) [(1,3),(3,-1)] (by decide) ⟨128,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL11100 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (3 * a 1 = a 3))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hb
  apply FLTrial.K9RefinedL11100.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,true), (7,true), (12,true), (19,false), (128,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact (br_K9RefinedL11100_1 a h0).2 c0
  · exact (br_K9RefinedL11100_7 a h0).2 c1
  · exact (br_K9RefinedL11100_12 a h0).2 c2
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL11100_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL11100_128 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1_H4_R1.H3 := FLTrial.Step.S9_K9RefinedL11100
