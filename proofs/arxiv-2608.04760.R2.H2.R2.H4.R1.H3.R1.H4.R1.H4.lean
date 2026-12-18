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
namespace FLTrial.K9L0100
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
  scl [-127,-128,-129,-130,-131,-135,-134],
  scl [-141,-142,-159,-158,-157,-156,-155],
  scl [-141,-142,-159,-158,-157,-156,-175],
  scl [-127,-160,-179,-178,-177,-176,-175],
  scl [223,1,2,3,4,5,6],
  scl [225,12,13,14,15],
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
  scl [239,94,95,96,97,98,99,100,101]
]
noncomputable def baseTableC1 : List Clause := [
  scl [240,102,103,104,105],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-223,-225,-226,-227,-228],
  scl [-223,-225,-226,-227,-230],
  scl [-223,-225,-226,-227,-231],
  scl [-223,-225,-226,-227,-232],
  scl [-223,-225,-226,-227,-233],
  scl [-223,-225,-226,-227,-234],
  scl [-223,-225,-226,-227,-235],
  scl [-223,-225,-226,-227,-236],
  scl [-223,-225,-226,-227,-237],
  scl [-223,-225,-226,-227,-242],
  scl [-223,-225,-226,-227,-243],
  scl [-223,-225,-226,-228,-233],
  scl [-223,-225,-226,-228,-240],
  scl [-223,-225,-227,-228,-229],
  scl [-223,-225,-227,-228,-230],
  scl [-223,-225,-227,-228,-231],
  scl [-223,-225,-227,-228,-232]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-225,-227,-228,-233],
  scl [-223,-225,-227,-228,-234],
  scl [-223,-225,-227,-228,-235],
  scl [-223,-225,-227,-228,-236],
  scl [-223,-225,-227,-228,-237],
  scl [-223,-225,-227,-228,-239],
  scl [-223,-225,-227,-228,-240],
  scl [-223,-225,-227,-229,-233],
  scl [-223,-225,-227,-230,-233],
  scl [-223,-225,-227,-230,-237],
  scl [-223,-225,-227,-231,-233],
  scl [-223,-225,-227,-232,-233],
  scl [-223,-225,-227,-232,-237],
  scl [-223,-225,-227,-232,-239],
  scl [-223,-225,-227,-233,-234],
  scl [-223,-225,-227,-233,-235],
  scl [-223,-225,-227,-233,-236],
  scl [-223,-225,-227,-233,-237],
  scl [-223,-225,-227,-233,-239],
  scl [-223,-225,-227,-233,-242]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-225,-227,-237,-242],
  scl [-223,-225,-228,-229,-240],
  scl [-223,-225,-228,-230,-240],
  scl [-223,-225,-228,-231,-240],
  scl [-223,-225,-228,-232,-233],
  scl [-223,-225,-228,-232,-240],
  scl [-223,-225,-228,-233,-237],
  scl [-223,-225,-228,-233,-240],
  scl [-223,-225,-228,-233,-243],
  scl [-223,-225,-228,-234,-240],
  scl [-223,-225,-228,-237,-240],
  scl [-223,-225,-228,-240,-243],
  scl [-223,-226,-227,-228,-229],
  scl [-223,-226,-227,-228,-230],
  scl [-223,-226,-227,-228,-231],
  scl [-223,-226,-227,-228,-232],
  scl [-223,-226,-227,-228,-233],
  scl [-223,-226,-227,-228,-234],
  scl [-223,-226,-227,-228,-235],
  scl [-223,-226,-227,-228,-236]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-226,-227,-228,-237],
  scl [-223,-226,-227,-228,-238],
  scl [-223,-226,-227,-228,-240],
  scl [-223,-226,-227,-229,-233],
  scl [-223,-226,-227,-230,-233],
  scl [-223,-226,-227,-231,-232],
  scl [-223,-226,-227,-231,-233],
  scl [-223,-226,-227,-231,-234],
  scl [-223,-226,-227,-231,-235],
  scl [-223,-226,-227,-231,-236],
  scl [-223,-226,-227,-231,-237],
  scl [-223,-226,-227,-232,-233],
  scl [-223,-226,-227,-232,-234],
  scl [-223,-226,-227,-232,-235],
  scl [-223,-226,-227,-232,-237],
  scl [-223,-226,-227,-232,-242],
  scl [-223,-226,-227,-233,-234],
  scl [-223,-226,-227,-233,-235],
  scl [-223,-226,-227,-233,-236],
  scl [-223,-226,-227,-233,-237]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-226,-227,-233,-239],
  scl [-223,-226,-227,-233,-242],
  scl [-223,-226,-228,-231,-233],
  scl [-223,-226,-228,-231,-240],
  scl [-223,-226,-228,-232,-233],
  scl [-223,-226,-228,-232,-240],
  scl [-223,-226,-228,-233,-237],
  scl [-223,-226,-228,-233,-240],
  scl [-223,-226,-228,-233,-243],
  scl [-223,-227,-228,-229,-231],
  scl [-223,-227,-228,-229,-232],
  scl [-223,-227,-228,-229,-233],
  scl [-223,-227,-228,-229,-235],
  scl [-223,-227,-228,-229,-236],
  scl [-223,-227,-228,-229,-237],
  scl [-223,-227,-228,-229,-239],
  scl [-223,-227,-228,-229,-240],
  scl [-223,-227,-228,-230,-232],
  scl [-223,-227,-228,-230,-233],
  scl [-223,-227,-228,-230,-237]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-223,-227,-228,-231,-232],
  scl [-223,-227,-228,-231,-233],
  scl [-223,-227,-228,-231,-234],
  scl [-223,-227,-228,-231,-235],
  scl [-223,-227,-228,-231,-236],
  scl [-223,-227,-228,-231,-237],
  scl [-223,-227,-228,-231,-240],
  scl [-223,-227,-228,-231,-243],
  scl [-223,-227,-228,-232,-233],
  scl [-223,-227,-228,-232,-234],
  scl [-223,-227,-228,-232,-235],
  scl [-223,-227,-228,-232,-236],
  scl [-223,-227,-228,-232,-237],
  scl [-223,-227,-228,-232,-239],
  scl [-223,-227,-228,-232,-240],
  scl [-223,-227,-228,-233,-234],
  scl [-223,-227,-228,-233,-235],
  scl [-223,-227,-228,-233,-236],
  scl [-223,-227,-228,-233,-237],
  scl [-223,-227,-228,-233,-239]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-223,-227,-228,-233,-240],
  scl [-223,-227,-228,-233,-243],
  scl [-223,-227,-228,-234,-237],
  scl [-223,-227,-228,-235,-237],
  scl [-223,-227,-228,-235,-240],
  scl [-223,-227,-228,-236,-237],
  scl [-223,-227,-228,-236,-240],
  scl [-223,-227,-228,-237,-239],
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
  scl [-223,-227,-229,-233,-239],
  scl [-223,-227,-229,-233,-242]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-223,-227,-230,-231,-233],
  scl [-223,-227,-230,-232,-233],
  scl [-223,-227,-230,-232,-237],
  scl [-223,-227,-231,-232,-233],
  scl [-223,-227,-231,-233,-234],
  scl [-223,-227,-231,-233,-235],
  scl [-223,-227,-231,-233,-236],
  scl [-223,-227,-231,-233,-237],
  scl [-223,-227,-231,-233,-239],
  scl [-223,-227,-231,-233,-242],
  scl [-223,-227,-232,-234,-237],
  scl [-223,-227,-232,-235,-237],
  scl [-223,-227,-232,-236,-237],
  scl [-223,-227,-232,-236,-239],
  scl [-223,-227,-232,-237,-242],
  scl [-223,-227,-233,-234,-236],
  scl [-223,-227,-233,-234,-237],
  scl [-223,-227,-233,-234,-239],
  scl [-223,-227,-233,-235,-237],
  scl [-223,-227,-233,-235,-239]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-223,-227,-233,-236,-237],
  scl [-223,-227,-233,-236,-242],
  scl [-223,-227,-233,-237,-239],
  scl [-223,-227,-233,-239,-242],
  scl [-223,-228,-229,-232,-233],
  scl [-223,-228,-229,-233,-237],
  scl [-223,-228,-229,-233,-240],
  scl [-223,-228,-229,-237,-240],
  scl [-223,-228,-230,-232,-233],
  scl [-223,-228,-230,-232,-240],
  scl [-223,-228,-231,-232,-233],
  scl [-223,-228,-231,-233,-237],
  scl [-223,-228,-231,-233,-240],
  scl [-223,-228,-232,-233,-234],
  scl [-223,-228,-232,-233,-237],
  scl [-223,-228,-232,-233,-240],
  scl [-223,-228,-233,-236,-240],
  scl [-223,-228,-233,-236,-243],
  scl [-223,-228,-233,-237,-240],
  scl [-223,-228,-234,-237,-240]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-223,-228,-236,-237,-240],
  scl [-223,-232,-233,-237,-243],
  scl [-1],
  scl [7],
  scl [-12],
  scl [-19]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [44,40], ⟨0, 0, [(40,1),(44,1)]⟩),
  (scl [75,74], ⟨0, 0, [(74,1),(75,1)]⟩),
  (scl [21,15], ⟨0, 0, [(15,-1),(21,1)]⟩),
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [22,7], ⟨0, 0, [(7,-1),(22,1)]⟩),
  (scl [28,7,-127], ⟨127, 1, [(7,1),(28,1)]⟩),
  (scl [51,21,7,-28], ⟨28, 1, [(7,-1),(21,1),(51,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [16,7,-92], ⟨92, 1, [(7,1),(16,-1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩),
  (scl [38,7,-24], ⟨24, 1, [(7,1),(38,-1)]⟩),
  (scl [47,41,21,13], ⟨0, 0, [(13,-1),(21,1),(41,1),(47,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [36,27], ⟨0, 0, [(27,1),(36,-1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [16,14], ⟨0, 0, [(14,-1),(16,1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [39,30,17,7], ⟨0, 0, [(7,1),(17,-1),(30,1),(39,-1)]⟩),
  (scl [34,30,17,7], ⟨0, 0, [(7,1),(17,-2),(30,1),(34,1)]⟩),
  (scl [127,44,17], ⟨0, 0, [(17,-1),(44,-1),(127,1)]⟩),
  (scl [127,49,17], ⟨0, 0, [(17,-1),(49,-1),(127,1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [17,14], ⟨0, 0, [(14,-1),(17,1)]⟩),
  (scl [47,27,13], ⟨0, 0, [(27,1),(47,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [51,25,20,17,7], ⟨0, 0, [(7,1),(17,1),(20,-1),(25,-1),(51,-1)]⟩),
  (scl [51,27,17,7], ⟨0, 0, [(7,1),(17,-1),(27,1),(51,-1)]⟩),
  (scl [37,30,7], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [49,24,17,13,7], ⟨0, 0, [(7,1),(13,1),(17,-1),(24,-1),(49,-1)]⟩),
  (scl [45,29,17,7], ⟨0, 0, [(7,1),(17,-1),(29,1),(45,-1)]⟩),
  (scl [44,29,13,7], ⟨0, 0, [(7,1),(13,-1),(29,1),(44,-1)]⟩),
  (scl [45,26,7], ⟨0, 0, [(7,1),(26,-1),(45,-1)]⟩),
  (scl [17,15], ⟨0, 0, [(15,-1),(17,1)]⟩),
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [49,25,13], ⟨0, 0, [(13,1),(25,-1),(49,-1)]⟩),
  (scl [49,29,17,13], ⟨0, 0, [(13,1),(17,-1),(29,1),(49,-1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [2,7], ⟨0, 0, [(2,-1),(7,1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [74,81,41,16], ⟨0, 0, [(41,-1),(74,1),(81,1)]⟩),
  (scl [78,-91,16,7], ⟨91, 1, [(7,1),(16,-1),(78,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [104,81,7], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [81,-1,48,45,16], ⟨1, 1, [(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [75,95,7], ⟨0, 0, [(75,1),(95,1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [80,103,7], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [80,102,7], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [105,20,7], ⟨0, 0, [(7,1),(20,-1),(105,-1)]⟩),
  (scl [75,96,7], ⟨0, 0, [(75,1),(96,-1)]⟩),
  (scl [66,-85,7], ⟨85, 1, [(7,1),(66,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [58,29,7], ⟨0, 0, [(29,1),(58,-1)]⟩),
  (scl [53,29,16,7], ⟨0, 0, [(16,-1),(29,1),(53,1)]⟩),
  (scl [58,30,16,7], ⟨0, 0, [(30,1),(58,-1)]⟩),
  (scl [61,81,50,29,7], ⟨0, 0, [(29,1),(50,1),(61,-1),(81,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [53,24,7], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [59,24,7], ⟨0, 0, [(7,1),(24,-1),(59,-1)]⟩),
  (scl [58,24,7], ⟨0, 0, [(7,1),(24,-1),(58,-1)]⟩),
  (scl [56,68,24,7], ⟨0, 0, [(7,1),(24,-1),(56,-1),(68,1)]⟩),
  (scl [54,24,17,7], ⟨0, 0, [(7,1),(17,-1),(24,-1),(54,1)]⟩),
  (scl [63,68,42,24,17,7], ⟨0, 0, [(7,1),(17,-1),(24,-1),(42,1),(63,-1),(68,1)]⟩),
  (scl [60,72,24,7], ⟨0, 0, [(7,1),(24,-1),(60,-1),(72,1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [77,127,7,-100], ⟨100, 1, [(7,1),(77,1),(127,-1)]⟩),
  (scl [127,49,7,-101], ⟨101, 1, [(7,1),(49,1),(127,-1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [51,78,95,7], ⟨0, 0, [(51,1),(78,1),(95,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [127,78,94,7], ⟨0, 0, [(78,1),(94,1)]⟩),
  (scl [51,127,81,-71,16], ⟨71, 1, [(16,-1),(51,-1),(81,1),(127,1)]⟩),
  (scl [51,127,85,-70,7], ⟨70, 1, [(7,-1),(51,-1),(85,1),(127,1)]⟩),
  (scl [-74,96,7], ⟨74, 1, [(7,1),(96,-1)]⟩),
  (scl [51,-74,100,7], ⟨74, 1, [(7,1),(51,-1),(100,-1)]⟩),
  (scl [45,25,7], ⟨0, 0, [(7,1),(25,-1),(45,-1)]⟩),
  (scl [52,23,7], ⟨0, 0, [(23,-1),(52,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [58,23,7], ⟨0, 0, [(7,1),(23,-1),(58,-1)]⟩),
  (scl [60,73,13], ⟨0, 0, [(13,-1),(60,1),(73,1)]⟩),
  (scl [54,23,17,7], ⟨0, 0, [(7,1),(17,-1),(23,-1),(54,1)]⟩),
  (scl [61,81,50,23,7], ⟨0, 0, [(23,-1),(50,1),(61,-1),(81,1)]⟩),
  (scl [74,56,13], ⟨0, 0, [(13,-1),(56,1),(74,1)]⟩),
  (scl [60,77,13], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [63,68,50,23,7], ⟨0, 0, [(23,-1),(50,1),(63,-1),(68,1)]⟩),
  (scl [57,66,44,13], ⟨0, 0, [(13,-1),(57,1),(66,1)]⟩),
  (scl [59,81,50,44,23,7], ⟨0, 0, [(23,-1),(44,1),(50,1),(59,-1),(81,1)]⟩),
  (scl [44,24,7], ⟨0, 0, [(7,1),(24,-1),(44,-1)]⟩),
  (scl [50,27,17,7], ⟨0, 0, [(7,1),(17,-2),(27,1),(50,1)]⟩),
  (scl [52,24,7], ⟨0, 0, [(24,-1),(52,1)]⟩),
  (scl [67,55,13], ⟨0, 0, [(13,-1),(55,1),(67,1)]⟩),
  (scl [64,24,7], ⟨0, 0, [(24,-1),(64,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [72,61,17,13], ⟨0, 0, [(13,-1),(17,1),(61,-1),(72,1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [45,30,17,13], ⟨0, 0, [(13,1),(17,-1),(30,1),(45,-1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [61,81,50,34,17], ⟨0, 0, [(34,-1),(50,1),(61,-1),(81,1)]⟩),
  (scl [72,51,56], ⟨0, 0, [(51,-1),(56,1),(72,-1)]⟩),
  (scl [63,51,67], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩),
  (scl [51,35,13], ⟨0, 0, [(13,1),(35,-1),(51,-1)]⟩),
  (scl [77,63,13], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [63,78,13], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [-44,141,34,17,13], ⟨44, 1, [(13,-1),(17,-1),(34,1),(141,1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [51,141,34,13,-20], ⟨20, 1, [(13,-1),(34,1),(51,-1),(141,1)]⟩),
  (scl [51,55,-61,17], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [60,39], ⟨0, 0, [(39,1),(60,-1)]⟩),
  (scl [58,39,17], ⟨0, 0, [(39,1),(58,-1)]⟩),
  (scl [54,39], ⟨0, 0, [(39,1),(54,1)]⟩),
  (scl [81,55,39], ⟨0, 0, [(39,1),(55,1),(81,1)]⟩),
  (scl [73,37,17,13], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [68,81,17], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [57,81,17], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [61,51,81,25,17,7], ⟨0, 0, [(7,1),(25,-1),(51,-1),(61,-1),(81,1)]⟩),
  (scl [71,61,105,81,13,7], ⟨0, 0, [(7,1),(13,-1),(71,-1),(81,1),(105,-1)]⟩),
  (scl [61,51,69,81,97,17,13,7], ⟨0, 0, [(7,1),(17,-1),(81,1),(97,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [81,103,7], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [51,105,59,13,7], ⟨0, 0, [(7,1),(13,-1),(51,1),(59,-1),(105,-1)]⟩),
  (scl [60,78,23,7], ⟨0, 0, [(7,-1),(23,1),(60,1),(78,-1)]⟩),
  (scl [51,26,17,7], ⟨0, 0, [(7,1),(26,-1),(51,-1)]⟩),
  (scl [63,69,23,17,13,7], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [51,66,17], ⟨0, 0, [(17,-1),(51,1),(66,1)]⟩),
  (scl [53,13], ⟨0, 0, [(13,-1),(53,1)]⟩),
  (scl [75,102,23,17,13], ⟨0, 0, [(13,-2),(23,1),(75,1),(102,1)]⟩),
  (scl [51,23,18,13,7], ⟨0, 0, [(7,1),(13,1),(18,-1),(23,-1),(51,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [41,18], ⟨0, 0, [(18,-1),(41,1)]⟩),
  (scl [51,26,13], ⟨0, 0, [(13,1),(26,-1),(51,-1)]⟩),
  (scl [18,15], ⟨0, 0, [(15,-1),(18,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [71,57,51,44,14], ⟨0, 0, [(57,1),(71,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [34,14], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [54,14], ⟨0, 0, [(14,-1),(54,1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [60,78,37], ⟨0, 0, [(37,-1),(60,1),(78,-1)]⟩),
  (scl [33,14], ⟨0, 0, [(14,-1),(33,1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [67,78,35,14], ⟨0, 0, [(14,-1),(35,1),(67,1),(78,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [53,44,23,14,7], ⟨0, 0, [(14,-1),(53,1)]⟩),
  (scl [57,66,23,7], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [57,81,14], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [16,15], ⟨0, 0, [(15,-1),(16,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [55,37,18], ⟨0, 0, [(18,-1),(37,1),(55,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [3,7], ⟨0, 0, [(3,-1),(7,1)]⟩),
  (scl [4,7], ⟨0, 0, [(4,-1),(7,1)]⟩),
  (scl [51,18,14,-37], ⟨37, 1, [(14,-1),(18,1),(51,1)]⟩),
  (scl [40,14], ⟨0, 0, [(14,-1),(40,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [35,29,18], ⟨0, 0, [(18,-1),(29,1),(35,1)]⟩),
  (scl [34,30,18], ⟨0, 0, [(18,-1),(30,1),(34,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [34,29,18], ⟨0, 0, [(18,-1),(29,1),(34,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [35,30,18], ⟨0, 0, [(18,-1),(30,1),(35,1)]⟩),
  (scl [66,18], ⟨0, 0, [(18,-1),(66,1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [81,-61,18,14], ⟨61, 1, [(14,-1),(18,1),(81,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [34,23,18,7], ⟨0, 0, [(7,1),(18,-1),(23,-1),(34,1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [48,23,18,14,7], ⟨0, 0, [(7,-1),(14,-1),(18,1),(23,1),(48,1)]⟩),
  (scl [49,25,7], ⟨0, 0, [(7,1),(25,-1),(49,-1)]⟩),
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [127,48,18], ⟨0, 0, [(18,-1),(48,-1),(127,1)]⟩),
  (scl [44,26,7], ⟨0, 0, [(7,1),(26,-1),(44,-1)]⟩),
  (scl [44,29,18,7], ⟨0, 0, [(7,1),(18,-1),(29,1),(44,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [20,15], ⟨0, 0, [(15,-1),(20,1)]⟩),
  (scl [42,39,21], ⟨0, 0, [(21,-1),(39,1),(42,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [32,30], ⟨0, 0, [(30,1),(32,1)]⟩),
  (scl [45,35,21], ⟨0, 0, [(21,1),(35,-1),(45,-1)]⟩),
  (scl [47,45,21], ⟨0, 0, [(21,-1),(45,1),(47,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [73,47,21], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [77,47,21], ⟨0, 0, [(21,1),(47,-1),(77,-1)]⟩),
  (scl [72,54,37], ⟨0, 0, [(37,1),(54,1),(72,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [64,40], ⟨0, 0, [(40,-1),(64,1)]⟩),
  (scl [54,68,37,21], ⟨0, 0, [(37,1),(54,1),(68,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [53,127,44,37], ⟨0, 0, [(37,1),(44,1),(53,1),(127,-1)]⟩),
  (scl [59,83,49,23], ⟨0, 0, [(23,1),(49,1),(59,1),(83,1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (scl [59,-71,34,17], ⟨71, 1, [(17,-1),(34,1),(59,1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩),
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [53,37,16], ⟨0, 0, [(16,-1),(37,1),(53,1)]⟩),
  (scl [61,51,104,23], ⟨0, 0, [(23,1),(51,1),(61,1),(104,-1)]⟩),
  (scl [65,49,16], ⟨0, 0, [(16,-1),(49,1),(65,1)]⟩),
  (scl [68,55,37], ⟨0, 0, [(37,1),(55,1),(68,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [54,-61,47,21,16], ⟨61, 1, [(16,1),(21,-1),(47,1),(54,-1)]⟩),
  (scl [51,120,32], ⟨0, 0, [(32,1),(51,1),(120,-1)]⟩),
  (scl [51,38,21,16], ⟨0, 0, [(16,1),(21,-1),(38,1),(51,-1)]⟩),
  (scl [47,34,21,16], ⟨0, 0, [(16,1),(21,-1),(34,-1),(47,1)]⟩),
  (scl [51,-12,33,21,16], ⟨12, 1, [(16,-1),(21,1),(33,1),(51,1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [65,47,21,16], ⟨0, 0, [(16,-1),(21,1),(47,-1),(65,1)]⟩),
  (scl [75,59,47,32,16], ⟨0, 0, [(32,1),(47,-1),(59,1),(75,-1)]⟩),
  (scl [75,81,46], ⟨0, 0, [(46,1),(75,1),(81,-1)]⟩),
  (scl [51,78,81,46], ⟨0, 0, [(46,1),(51,1),(78,1),(81,-1)]⟩),
  (scl [73,46], ⟨0, 0, [(46,-1),(73,1)]⟩),
  (scl [51,117,32,28,21], ⟨0, 0, [(21,-1),(32,1),(117,-1)]⟩),
  (scl [51,118,32,28,21], ⟨0, 0, [(21,-1),(32,1),(118,-1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [51,49,35,16], ⟨0, 0, [(16,1),(35,-1),(49,-1)]⟩),
  (scl [51,124,23,16], ⟨0, 0, [(23,1),(51,1),(124,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [59,-71,33,16], ⟨71, 1, [(16,-1),(33,1),(59,1)]⟩),
  (scl [61,51,81,38,16], ⟨0, 0, [(38,1),(51,-1),(61,-1),(81,1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [60,81,41,21], ⟨0, 0, [(21,-1),(41,1),(60,1),(81,-1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [80,127,21], ⟨0, 0, [(21,-1),(80,-1),(127,1)]⟩),
  (scl [61,83,49,44,23], ⟨0, 0, [(23,1),(44,1),(49,1),(61,1),(83,1)]⟩),
  (scl [49,44,37,14,-161], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [105,37,18,14,-28], ⟨28, 1, [(14,1),(18,-1),(37,1),(105,-1)]⟩),
  (scl [61,102,49,44,37,18,14], ⟨0, 0, [(18,-1),(102,1)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [32,14], ⟨0, 0, [(14,-1),(32,1)]⟩),
  (scl [41,14], ⟨0, 0, [(14,-1),(41,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [46,14], ⟨0, 0, [(14,-1),(46,1)]⟩),
  (scl [51,59,104,44,23], ⟨0, 0, [(23,1),(44,-1),(51,1),(59,1),(104,-1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [59,13,-142], ⟨142, 1, [(13,1),(59,1)]⟩),
  (scl [59,-70,17,13], ⟨70, 1, [(13,1),(17,-1),(59,1)]⟩),
  (scl [24,13,-28], ⟨28, 1, [(13,1),(24,-1)]⟩),
  (scl [142,44,37,23,13,-158], ⟨158, 1, [(13,1),(23,2),(37,1),(44,1),(142,2)]⟩),
  (scl [142,-59,13], ⟨59, 1, [(13,-1),(142,1)]⟩),
  (scl [88,44,37,23], ⟨0, 0, [(44,1),(88,-1)]⟩),
  (scl [61,90,44,23], ⟨0, 0, [(23,1),(44,1),(61,1),(90,-1)]⟩),
  (scl [61,44,37,23,13,-159], ⟨159, 1, [(13,1),(23,1),(37,1),(44,1),(61,1)]⟩),
  (scl [61,44,13,-142], ⟨142, 1, [(13,1),(44,1),(61,1)]⟩),
  (scl [61,44,37,23,13,-157], ⟨157, 1, [(13,2),(23,1),(37,1),(44,1),(61,1)]⟩),
  (scl [61,44,37,23,17,13,-156], ⟨156, 1, [(13,3),(17,2),(23,2),(37,1),(44,3),(61,2)]⟩),
  (scl [61,51,104,37], ⟨0, 0, [(37,-1),(51,1),(61,1),(104,-1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [105,98,44,37,17,13], ⟨0, 0, [(98,1),(105,-1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [51,86,44,37,17,13,-156], ⟨156, 1, [(13,3),(17,4),(37,1),(44,3),(51,-2),(86,2)]⟩),
  (scl [51,104,44,37,23,13], ⟨0, 0, [(13,-1),(23,1),(44,-1),(51,2),(104,-2)]⟩),
  (scl [76,63,51,44,37,13], ⟨0, 0, [(37,-1),(51,1),(63,1),(76,-1)]⟩),
  (scl [76,56,44,37,13], ⟨0, 0, [(44,-1),(56,1),(76,-1)]⟩),
  (scl [58,49,17,13], ⟨0, 0, [(13,-1),(17,1),(49,1),(58,-1)]⟩),
  (scl [54,49,13], ⟨0, 0, [(13,-1),(49,1),(54,1)]⟩),
  (scl [49,31,13], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [76,97,7], ⟨0, 0, [(76,1),(97,-1)]⟩),
  (scl [76,102,141,37,17,13,7], ⟨0, 0, [(7,1),(17,-2),(76,1),(102,1)]⟩),
  (scl [71,61,81,21,13], ⟨0, 0, [(13,-1),(21,1),(71,-1),(81,1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [38,17,13,-45], ⟨45, 1, [(13,1),(17,-1),(38,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (scl [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩),
  (scl [127,13,-38], ⟨38, 1, [(13,-1),(127,1)]⟩),
  (scl [51,105,30,13], ⟨0, 0, [(30,1),(51,-1),(105,1)]⟩),
  (scl [73,51,127,81,17], ⟨0, 0, [(17,-3),(51,-1),(73,1),(81,1),(127,2)]⟩),
  (scl [51,127,78,81,17], ⟨0, 0, [(17,-1),(51,-1),(78,-1),(81,1),(127,1)]⟩),
  (scl [51,127,81,99,28,17], ⟨0, 0, [(17,-3),(28,-1),(51,-1),(81,1),(99,-1),(127,3)]⟩),
  (scl [51,127,81,94,28,17], ⟨0, 0, [(17,-4),(28,-1),(51,-1),(81,1),(94,1),(127,3)]⟩),
  (scl [127,81,95,28,17], ⟨0, 0, [(17,-3),(28,-1),(81,1),(95,1),(127,2)]⟩),
  (scl [127,81,97,28,17], ⟨0, 0, [(17,-1),(28,-1),(81,1),(97,-1),(127,1)]⟩),
  (scl [127,81,102], ⟨0, 0, [(81,1),(102,1)]⟩),
  (scl [71,57,51,127], ⟨0, 0, [(57,1),(71,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [71,116,51,13,7], ⟨0, 0, [(7,1),(13,-2),(51,1),(116,1)]⟩),
  (scl [71,51,117,13,7], ⟨0, 0, [(7,1),(13,-1),(51,1),(117,-1)]⟩),
  (scl [71,51,127,118,13,7], ⟨0, 0, [(7,1),(51,1),(118,-1),(127,-1)]⟩),
  (scl [60,51,127,68,13], ⟨0, 0, [(13,-2),(51,-1),(60,-1),(68,1),(127,2)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [51,95,142,37,23,17,13], ⟨0, 0, [(17,-1),(23,1),(37,1),(51,1),(95,1),(142,-1)]⟩),
  (scl [60,75,51,37], ⟨0, 0, [(37,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [75,104,23,17,13], ⟨0, 0, [(13,-1),(23,1),(75,1),(104,-1)]⟩),
  (scl [51,105,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(105,-1)]⟩),
  (scl [75,103,23,17,13], ⟨0, 0, [(13,-1),(23,1),(75,1),(103,-1)]⟩),
  (scl [103,42,37,23,17], ⟨0, 0, [(23,1),(37,1),(42,-1),(103,-1)]⟩),
  (scl [102,42,17,7], ⟨0, 0, [(7,1),(17,-1),(42,-1),(102,1)]⟩),
  (scl [70,17,7,-159], ⟨159, 1, [(7,1),(17,1),(70,1)]⟩),
  (scl [70,17,13,7,-157], ⟨157, 1, [(7,1),(13,1),(17,1),(70,1)]⟩),
  (scl [70,61,37,17,7,-158], ⟨158, 1, [(7,2),(17,3),(37,-1),(61,-1),(70,3)]⟩),
  (scl [70,-59,17,13], ⟨59, 1, [(13,-1),(17,1),(70,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [61,98,-70,42,17,13,7], ⟨70, 1, [(7,1),(13,1),(17,-1),(42,-1),(61,1),(98,-1)]⟩),
  (scl [-44,61,142,13], ⟨44, 1, [(13,-1),(61,-1),(142,1)]⟩),
  (scl [75,-61,42,13], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩),
  (scl [78,-61,17,13], ⟨61, 1, [(13,-1),(17,1),(78,1)]⟩),
  (scl [71,-70,37,17,13], ⟨70, 1, [(13,1),(17,-1),(37,1),(71,1)]⟩),
  (scl [62,-1,13], ⟨1, 1, [(13,1),(62,1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [76,98,142,42,23,13,7], ⟨0, 0, [(7,1),(76,1),(98,-1),(142,-1)]⟩),
  (scl [76,63,42,23,17,7], ⟨0, 0, [(7,-1),(17,1),(23,1),(42,-1),(63,1),(76,-1)]⟩),
  (scl [76,56,23,7], ⟨0, 0, [(7,-1),(23,1),(56,1),(76,-1)]⟩),
  (scl [60,-1,23,17,7], ⟨1, 1, [(7,-1),(17,1),(23,1),(60,1)]⟩),
  (scl [142,20,13,7,-155], ⟨155, 1, [(7,1),(13,1),(20,1),(142,1)]⟩),
  (scl [51,103,7], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [44,27,20], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [42,30,20], ⟨0, 0, [(20,-1),(30,1),(42,1)]⟩),
  (scl [76,57,13], ⟨0, 0, [(57,1),(76,-1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [63,141,37,17,-128], ⟨128, 1, [(17,1),(37,-1),(63,1),(141,1)]⟩),
  (scl [74,63,51,13], ⟨0, 0, [(13,-1),(51,1),(63,1),(74,1)]⟩),
  (scl [142,7,-159], ⟨159, 1, [(7,1),(142,1)]⟩),
  (scl [91,142,37,7,-176], ⟨176, 1, [(7,2),(37,-1),(91,-1),(142,2)]⟩),
  (scl [141,142,34,7,-156], ⟨156, 1, [(7,2),(34,2),(141,1),(142,2)]⟩),
  (scl [104,20,7], ⟨0, 0, [(7,1),(20,-1),(104,-1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [51,42,34,29], ⟨0, 0, [(29,1),(34,1),(42,-1),(51,-1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [51,27,13], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [44,36,21], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [43,35,13], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [46,36,13], ⟨0, 0, [(13,-1),(36,1),(46,1)]⟩),
  (scl [43,39,21,13], ⟨0, 0, [(13,-1),(21,1),(39,-1),(43,1)]⟩),
  (scl [98,47,7], ⟨0, 0, [(7,-1),(47,1),(98,1)]⟩),
  (scl [120,21,13], ⟨0, 0, [(13,-1),(21,1),(120,1)]⟩),
  (scl [48,42,13], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  (scl [127,48,13,179,-175], ⟨175, 1, [(13,2),(48,-2),(127,2),(179,1)]⟩),
  (scl [121,159,141,50,13], ⟨0, 0, [(13,-3),(50,-2),(121,2),(141,-1),(159,2)]⟩),
  (scl [122,159,141,50,13], ⟨0, 0, [(13,-1),(50,-2),(122,-2),(141,-1),(159,2)]⟩),
  (scl [159,141,50,13,123], ⟨0, 0, [(50,-1),(123,-1),(141,-1),(159,1)]⟩),
  (scl [98,50,23,17,13,7], ⟨0, 0, [(7,-1),(50,1),(98,1)]⟩),
  (scl [81,97,141,23,17,13,7], ⟨0, 0, [(7,1),(17,-1),(81,1),(97,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [74,80,17], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  (scl [98,35,23], ⟨0, 0, [(23,1),(35,-1),(98,-1)]⟩),
  (scl [159,20,13,-155], ⟨155, 1, [(13,1),(20,1),(159,1)]⟩),
  (scl [73,63,127,13], ⟨0, 0, [(13,-2),(63,1),(73,1),(127,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [57,127,66], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [73,56,13], ⟨0, 0, [(13,-1),(56,1),(73,1)]⟩),
  (scl [127,58,13], ⟨0, 0, [(13,-1),(58,-1),(127,1)]⟩),
  (scl [77,56,13], ⟨0, 0, [(56,1),(77,-1)]⟩),
  (scl [127,103,20], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  (scl [61,100,17,13], ⟨0, 0, [(13,1),(17,-1),(61,1),(100,-1)]⟩),
  (scl [61,127,99,17,13], ⟨0, 0, [(17,-1),(99,-1),(127,1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [127,67,-81,17], ⟨81, 1, [(17,1),(67,1),(127,-1)]⟩),
  (scl [79,127,68,17], ⟨0, 0, [(17,-2),(68,1),(79,1),(127,1)]⟩),
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [56,127,81,17], ⟨0, 0, [(17,1),(56,1),(81,-1),(127,-1)]⟩),
  (scl [56,102,13,7], ⟨0, 0, [(7,1),(13,-2),(56,1),(102,1)]⟩),
  (scl [71,61,127,13,7,-177], ⟨177, 1, [(7,2),(13,3),(61,1),(71,1),(127,2)]⟩),
  (scl [71,-86,20,7], ⟨86, 1, [(7,1),(20,-1),(71,1)]⟩),
  (scl [71,61,127,13,7,-179], ⟨179, 1, [(7,2),(13,1),(61,1),(71,1),(127,2)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [71,127,13,7,-178], ⟨178, 1, [(7,1),(13,1),(71,1),(127,1)]⟩),
  (scl [71,127,17,13,7,-176], ⟨176, 1, [(7,1),(13,1),(17,1),(71,1),(127,1)]⟩),
  (scl [71,61,127,13,-160], ⟨160, 1, [(13,1),(61,1),(71,1),(127,2)]⟩),
  (scl [75,35,13], ⟨0, 0, [(13,1),(35,-1),(75,-1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [80,55,13], ⟨0, 0, [(13,1),(55,-1),(80,-1)]⟩),
  (scl [98,21,7], ⟨0, 0, [(7,-1),(21,1),(98,1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [61,66,95,47,13,7], ⟨0, 0, [(7,1),(13,-1),(47,-1),(95,1)]⟩),
  (scl [61,127,66,97,47,13,7], ⟨0, 0, [(7,-1),(13,-1),(47,1),(61,-1),(97,1),(127,1)]⟩),
  (scl [54,45,13], ⟨0, 0, [(13,-1),(45,1),(54,1)]⟩),
  (scl [71,79,35,17,13], ⟨0, 0, [(35,-1),(79,1)]⟩),
  (scl [61,102,43,29,20,17,13,7], ⟨0, 0, [(7,2),(20,-3),(29,1),(102,1)]⟩),
  (scl [81,102,141,7], ⟨0, 0, [(7,1),(81,1),(102,1),(141,-2)]⟩),
  (scl [61,69,97,42,23,13,7], ⟨0, 0, [(23,1),(42,-1),(61,1),(97,-1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [61,67,42,13], ⟨0, 0, [(13,-1),(42,1),(61,-1),(67,1)]⟩),
  (scl [80,118,23], ⟨0, 0, [(23,1),(80,1),(118,-1)]⟩),
  (scl [79,61,97,157,141,23,17,7], ⟨0, 0, [(7,-1),(79,1),(97,1)]⟩),
  (scl [79,61,95,157,141,23,17,7], ⟨0, 0, [(7,1),(17,-1),(79,-1),(95,1)]⟩),
  (scl [79,61,98,157,141,23,17,7], ⟨0, 0, [(7,-1),(79,1),(98,1)]⟩),
  (scl [75,79,141,23,17,13,7], ⟨0, 0, [(75,1),(79,1),(141,-1)]⟩),
  (scl [75,80,141,23,17,13,7], ⟨0, 0, [(75,1),(80,-1)]⟩),
  (scl [124,141,50,13,7], ⟨0, 0, [(7,2),(13,1),(50,-2),(124,-2),(141,-1)]⟩),
  (scl [126,141,50,23,13,7], ⟨0, 0, [(13,-1),(50,1),(126,1)]⟩),
  (scl [63,66,50,23,7], ⟨0, 0, [(50,-1),(63,1),(66,1)]⟩),
  (scl [75,142,23,21,17,13,7], ⟨0, 0, [(21,1),(75,1),(142,-1)]⟩),
  (scl [-47,23,21,17,13,7], ⟨47, 1, [(7,-1),(13,-1),(17,1),(21,1),(23,1)]⟩),
  (scl [21,17,13,7,-110], ⟨110, 1, [(7,1),(13,1),(17,-1),(21,-1)]⟩),
  (scl [141,142,23,21,17,-175], ⟨175, 1, [(17,2),(21,2),(23,2),(141,1),(142,2)]⟩),
  (scl [117,142,23,21], ⟨0, 0, [(21,-1),(23,1),(117,-1)]⟩),
  (scl [117,141,142,44,21,13,7], ⟨0, 0, [(7,1),(21,-1),(117,-1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [118,158,141,21], ⟨0, 0, [(21,-4),(118,-4),(141,-1),(158,1)]⟩),
  (scl [125,13,-21], ⟨21, 1, [(13,1),(125,-1)]⟩),
  (scl [81,142,37,17,13,-20], ⟨20, 1, [(13,-1),(17,1),(37,-1),(81,-1),(142,1)]⟩),
  (scl [54,35], ⟨0, 0, [(35,-1),(54,1)]⟩),
  (scl [91,55,23,21], ⟨0, 0, [(23,1),(55,-1),(91,-1)]⟩),
  (scl [97,55,141,37,23,13], ⟨0, 0, [(23,1),(55,-1),(97,-1)]⟩),
  (scl [100,55,141,37,23,21,13], ⟨0, 0, [(21,1),(23,1),(55,-1),(100,-1),(141,-1)]⟩),
  (scl [116,141,37,21,7], ⟨0, 0, [(7,1),(21,-1),(116,1),(141,-1)]⟩),
  (scl [117,55,141,37,17,7], ⟨0, 0, [(7,1),(55,-1),(117,-1)]⟩),
  (scl [118,55,141,37,17,7], ⟨0, 0, [(7,1),(37,-1),(55,-1),(118,-1)]⟩),
  (scl [80,56,141,37,17], ⟨0, 0, [(56,1),(80,-1)]⟩),
  (scl [176,122,20], ⟨0, 0, [(20,-4),(122,-4),(176,1)]⟩),
  (scl [73,63,13], ⟨0, 0, [(13,-1),(63,1),(73,1)]⟩),
  (scl [97,55,44,23,13,7], ⟨0, 0, [(7,1),(44,-1),(55,-1),(97,-1)]⟩),
  (scl [52,13], ⟨0, 0, [(13,-1),(52,1)]⟩),
  (scl [61,67,47,13], ⟨0, 0, [(13,-1),(47,1),(61,-1),(67,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [61,68,47,13], ⟨0, 0, [(13,-1),(47,1),(61,-1),(68,1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [71,55,47], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  (scl [71,57,141,47,23,7], ⟨0, 0, [(47,1),(57,1),(71,-1),(141,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [58,35,18], ⟨0, 0, [(18,1),(35,-1),(58,-1)]⟩),
  (scl [45,44], ⟨0, 0, [(44,-1),(45,1)]⟩),
  (scl [73,61,45,13], ⟨0, 0, [(13,-1),(45,1),(73,1)]⟩),
  (scl [78,97,142,45,23,18,13,7], ⟨0, 0, [(7,1),(18,-1),(97,-1)]⟩),
  (scl [78,94,142,45,23,13,7], ⟨0, 0, [(7,-1),(13,-2),(23,2),(45,3),(94,1)]⟩),
  (scl [78,99,142,45,23,13,7], ⟨0, 0, [(13,-1),(23,1),(45,2),(99,-1)]⟩),
  (scl [78,95,142,45,23,18,13,7], ⟨0, 0, [(13,-1),(18,-1),(23,1),(45,2),(95,1)]⟩),
  (scl [78,100,7], ⟨0, 0, [(78,1),(100,-1)]⟩),
  (scl [56,78,23,7], ⟨0, 0, [(7,-1),(23,1),(56,1),(78,-1)]⟩),
  (scl [61,78,18,13], ⟨0, 0, [(13,1),(18,-1),(61,1),(78,-1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [57,78,13], ⟨0, 0, [(57,1),(78,-1)]⟩),
  (scl [57,65,44,13], ⟨0, 0, [(13,-1),(57,1),(65,1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [78,142,44,18], ⟨0, 0, [(18,-1),(44,-1),(78,-1),(142,1)]⟩),
  (scl [35,20,13,-127], ⟨127, 1, [(13,1),(20,1),(35,-1)]⟩),
  (scl [61,-74,50,17,13], ⟨74, 1, [(13,-1),(17,1),(50,1),(61,-1)]⟩),
  (scl [51,98,44,34,18,13,7], ⟨0, 0, [(7,1),(18,-1),(98,-1)]⟩),
  (scl [51,97,44,34,18,13,7], ⟨0, 0, [(7,2),(18,-1),(34,-1),(44,-2),(51,1),(97,-2)]⟩),
  (scl [51,-78,55,13], ⟨78, 1, [(13,1),(51,-1),(55,-1)]⟩),
  (scl [75,51,142,34,13,-141], ⟨141, 1, [(13,1),(34,-1),(51,1),(75,-1),(142,1)]⟩),
  (scl [63,66,50], ⟨0, 0, [(50,-1),(63,1),(66,1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [60,74,51,23,7], ⟨0, 0, [(7,-1),(23,1),(51,1),(60,1),(74,1)]⟩),
  (scl [74,68,23,13,7], ⟨0, 0, [(13,-1),(68,1),(74,1)]⟩),
  (scl [55,20,13,7,-159], ⟨159, 1, [(7,1),(13,1),(20,1),(55,-1)]⟩),
  (scl [51,34,20,13,-141], ⟨141, 1, [(13,1),(20,1),(34,-1),(51,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [70,61,105,42,34,7], ⟨0, 0, [(7,1),(42,-1),(70,-1),(105,-1)]⟩),
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [48,45,20,14], ⟨0, 0, [(14,-1),(20,1),(45,-1),(48,1)]⟩),
  (scl [36,23,7], ⟨0, 0, [(7,-1),(23,1),(36,1)]⟩),
  (scl [81,55,161,14], ⟨0, 0, [(14,-1),(55,1),(81,1)]⟩),
  (scl [75,57,23,16,7], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [53,23,17,7], ⟨0, 0, [(7,1),(17,-1),(23,-1),(53,1)]⟩),
  (scl [71,102,48,17,7], ⟨0, 0, [(7,1),(17,-2),(48,1),(102,1)]⟩),
  (scl [41,26,7], ⟨0, 0, [(26,-1),(41,1)]⟩),
  (scl [127,102,20,7], ⟨0, 0, [(7,1),(20,-3),(102,1),(127,1)]⟩),
  (scl [72,61,45,24,7], ⟨0, 0, [(7,1),(24,-1),(45,-1),(61,-1),(72,1)]⟩),
  (scl [42,24,20,7], ⟨0, 0, [(7,1),(20,-1),(24,-1),(42,1)]⟩),
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [62,65,49], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  (scl [72,62,49,24,7], ⟨0, 0, [(7,1),(24,-1),(49,-1),(62,-1),(72,1)]⟩),
  (scl [49,29,14,7], ⟨0, 0, [(7,1),(14,-1),(29,1),(49,-1)]⟩),
  (scl [49,31,7], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [49,29,20,7], ⟨0, 0, [(7,1),(20,-1),(29,1),(49,-1)]⟩),
  (scl [49,30,20,7], ⟨0, 0, [(7,1),(20,-1),(30,1),(49,-1)]⟩),
  (scl [51,102,7], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [121,51,49,23,20,16], ⟨0, 0, [(16,1),(20,-3),(23,1),(121,1)]⟩),
  (scl [61,51,49,23,20,16,7,123], ⟨0, 0, [(7,1),(16,1),(20,-2),(123,-1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [81,-71,20,17], ⟨71, 1, [(17,-1),(20,1),(81,1)]⟩),
  (scl [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (scl [142,-70,17], ⟨70, 1, [(17,-1),(142,1)]⟩),
  (scl [156,17,-158], ⟨158, 1, [(17,-2),(156,1)]⟩),
  (scl [110,-85,142,13], ⟨85, 1, [(13,-1),(110,1),(142,1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [102,159,20], ⟨0, 0, [(20,-1),(102,1)]⟩),
  (scl [92,17,7], ⟨0, 0, [(7,1),(17,-1),(92,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [53,30], ⟨0, 0, [(30,1),(53,1)]⟩),
  (scl [45,27,20,17], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [65,17], ⟨0, 0, [(17,-1),(65,1)]⟩),
  (scl [78,-75,42,17], ⟨75, 1, [(17,1),(42,-1),(78,1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [48,26,7], ⟨0, 0, [(7,1),(26,-1),(48,-1)]⟩),
  (scl [142,-66,49,41,20], ⟨66, 1, [(20,1),(41,1),(49,1),(142,-1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [81,49,20,-142], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [141,49,42,20,-17], ⟨17, 1, [(20,-1),(42,1),(49,-1),(141,1)]⟩),
  (scl [65,41], ⟨0, 0, [(41,-1),(65,1)]⟩),
  (scl [51,44,20,14], ⟨0, 0, [(14,-1),(20,1),(44,-1),(51,1)]⟩),
  (scl [28,14,-25], ⟨25, 1, [(14,1),(28,-1)]⟩),
  (scl [60,100,24], ⟨0, 0, [(24,1),(60,1),(100,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [41,38,20], ⟨0, 0, [(20,-1),(38,1),(41,1)]⟩),
  (scl [59,142,16], ⟨0, 0, [(16,1),(59,1),(142,-1)]⟩),
  (scl [51,125,49,20,16], ⟨0, 0, [(16,1),(20,-1),(49,-1),(51,1),(125,-2)]⟩),
  (scl [57,51,142,49,20,16], ⟨0, 0, [(16,1),(57,1),(142,-1)]⟩),
  (scl [63,51,142,20,16], ⟨0, 0, [(16,1),(63,1),(142,-1)]⟩),
  (scl [51,126,41,20,16], ⟨0, 0, [(16,1),(20,-1),(126,-1)]⟩),
  (scl [51,45,20,16], ⟨0, 0, [(16,1),(20,-1),(45,1),(51,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [63,69,41,16], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [5,7], ⟨0, 0, [(5,-1),(7,1)]⟩),
  (scl [74,35,13], ⟨0, 0, [(35,-1),(74,1)]⟩),
  (scl [61,127,68,45,21,13], ⟨0, 0, [(13,-1),(21,1),(61,-1),(68,1)]⟩),
  (scl [57,127,65,21], ⟨0, 0, [(57,1),(65,1)]⟩),
  (scl [61,67,45,21,13], ⟨0, 0, [(13,-1),(21,1),(45,-1),(61,-1),(67,1)]⟩),
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [105,50,44,23,13,7], ⟨0, 0, [(7,-1),(50,1),(105,1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [74,81,34,13], ⟨0, 0, [(34,-1),(74,1),(81,1)]⟩),
  (scl [44,25,7], ⟨0, 0, [(7,1),(25,-1),(44,-1)]⟩),
  (scl [73,35,13], ⟨0, 0, [(35,-1),(73,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [77,35,13], ⟨0, 0, [(13,1),(35,-1),(77,-1)]⟩),
  (scl [75,80,141,34,13], ⟨0, 0, [(75,1),(80,-1)]⟩),
  (scl [71,81,50,44], ⟨0, 0, [(44,1),(50,1),(71,-1),(81,1)]⟩),
  (scl [70,81,50,49,44], ⟨0, 0, [(44,1),(49,1),(50,1),(70,-1),(81,1)]⟩),
  (scl [72,61,49,24,7], ⟨0, 0, [(7,1),(24,-1),(49,-1),(61,-1),(72,1)]⟩),
  (scl [63,66,44,21,13], ⟨0, 0, [(21,-1),(63,1),(66,1)]⟩),
  (scl [60,97,44,23,21,13,7], ⟨0, 0, [(7,1),(21,-1),(44,-1),(60,1),(97,-1)]⟩),
  (scl [60,100,44,23,13,7], ⟨0, 0, [(7,1),(13,-1),(44,-1),(60,1),(100,-1)]⟩),
  (scl [100,44,34,23,13,7], ⟨0, 0, [(7,1),(34,-1),(44,-1),(100,-1)]⟩),
  (scl [60,66,21], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [63,68,21,13], ⟨0, 0, [(13,-1),(21,1),(63,-1),(68,1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [71,75,34,21,13], ⟨0, 0, [(13,-2),(21,1),(34,1),(71,-1),(75,1)]⟩),
  (scl [70,75,21,13], ⟨0, 0, [(13,-1),(21,1),(70,-1),(75,1)]⟩),
  (scl [60,67,21,13], ⟨0, 0, [(13,-1),(21,1),(60,-1),(67,1)]⟩),
  (scl [61,67,34,21,13], ⟨0, 0, [(13,-2),(21,1),(34,1),(61,-1),(67,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [68,55,13], ⟨0, 0, [(13,-1),(55,1),(68,1)]⟩),
  (scl [75,66,13], ⟨0, 0, [(13,-1),(66,1),(75,1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [68,78,21], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [84,55,7], ⟨0, 0, [(55,-1),(84,1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [60,97,141,21,13,7], ⟨0, 0, [(7,2),(13,1),(21,-2),(60,2),(97,-2),(141,-1)]⟩),
  (scl [100,141,34,13,7], ⟨0, 0, [(7,2),(13,1),(34,-2),(100,-2),(141,-1)]⟩),
  (scl [61,69,81,34,21,17,13], ⟨0, 0, [(13,-1),(21,1),(61,-1),(81,1)]⟩),
  (scl [61,66,117,34,21,17,7], ⟨0, 0, [(7,1),(21,-1),(117,-1)]⟩),
  (scl [116,61,66,34,21,17,7], ⟨0, 0, [(7,1),(17,-1),(21,-1),(116,1)]⟩),
  (scl [97,55,34,17,7], ⟨0, 0, [(7,1),(17,-1),(34,1),(55,-1),(97,-1)]⟩),
  (scl [100,55,34,21,17,7], ⟨0, 0, [(7,1),(17,-1),(100,-1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [121,104,141,13], ⟨0, 0, [(104,1),(121,1),(141,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [85,118,37,17], ⟨0, 0, [(37,-1),(85,1),(118,-1)]⟩),
  (scl [104,13,123], ⟨0, 0, [(104,1),(123,-1)]⟩),
  (scl [104,122,141,13], ⟨0, 0, [(104,1),(122,-1)]⟩),
  (scl [71,57,141,46,37,21], ⟨0, 0, [(21,1),(46,1),(57,1),(71,-1),(141,-2)]⟩),
  (scl [60,74,21,13], ⟨0, 0, [(21,-1),(60,1),(74,1)]⟩),
  (scl [60,80,141,46,21,13], ⟨0, 0, [(21,-1),(46,1),(60,1),(80,-1)]⟩),
  (scl [74,142,46,21], ⟨0, 0, [(21,1),(46,1),(74,-1),(142,-1)]⟩),
  (scl [54,47,21,13], ⟨0, 0, [(13,-1),(21,1),(47,-1),(54,1)]⟩),
  (scl [65,47,21,13], ⟨0, 0, [(13,-1),(21,1),(47,-1),(65,1)]⟩),
  (scl [70,61,46,13], ⟨0, 0, [(13,-1),(46,1),(61,-1),(70,1)]⟩),
  (scl [70,54,13], ⟨0, 0, [(13,-1),(54,1),(70,1)]⟩),
  (scl [72,61,127,46,13], ⟨0, 0, [(13,-2),(46,1),(61,-2),(72,2),(127,1)]⟩),
  (scl [74,61,65,46,21,13], ⟨0, 0, [(13,-1),(21,1),(46,1),(61,-1),(74,-1)]⟩),
  (scl [72,54,127,13], ⟨0, 0, [(13,-2),(54,1),(72,1),(127,1)]⟩),
  (scl [54,65], ⟨0, 0, [(54,-1),(65,1)]⟩),
  (scl [54,127,68,21,13], ⟨0, 0, [(13,-3),(21,1),(54,1),(68,1),(127,1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [61,127,68,46,21,13], ⟨0, 0, [(13,-3),(21,1),(46,1),(61,-1),(68,1),(127,1)]⟩),
  (scl [54,67,21,13], ⟨0, 0, [(13,-2),(21,1),(54,1),(67,1)]⟩),
  (scl [54,66,21,13], ⟨0, 0, [(13,-1),(21,1),(54,1),(66,-1)]⟩),
  (scl [71,54,46], ⟨0, 0, [(46,1),(54,-1),(71,-1)]⟩),
  (scl [70,61,41,13], ⟨0, 0, [(13,-1),(41,1),(61,-1),(70,1)]⟩),
  (scl [61,67,41,21,13], ⟨0, 0, [(13,-2),(21,1),(41,1),(61,-1),(67,1)]⟩),
  (scl [61,127,68,41,21,13], ⟨0, 0, [(13,-3),(21,1),(41,1),(61,-1),(68,1),(127,1)]⟩),
  (scl [72,61,127,41,13], ⟨0, 0, [(13,-2),(41,1),(61,-1),(72,1),(127,1)]⟩),
  (scl [72,61,127,42,21,13], ⟨0, 0, [(13,-1),(21,-1),(42,1),(61,-1),(72,1),(127,1)]⟩),
  (scl [61,127,68,42,13], ⟨0, 0, [(13,-2),(42,1),(61,-1),(68,1),(127,1)]⟩),
  (scl [65,42,21], ⟨0, 0, [(42,-1),(65,1)]⟩),
  (scl [70,42,21], ⟨0, 0, [(21,1),(42,-1),(70,-1)]⟩),
  (scl [51,142,21], ⟨0, 0, [(21,1),(51,1),(142,-1)]⟩),
  (scl [43,27,7], ⟨0, 0, [(27,1),(43,-1)]⟩),
  (scl [43,26,7], ⟨0, 0, [(7,1),(26,-1),(43,-1)]⟩),
  (scl [80,128,21], ⟨0, 0, [(21,-2),(80,-2),(128,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [70,84,21,7], ⟨0, 0, [(21,-1),(70,1),(84,1)]⟩),
  (scl [127,104,-80,7], ⟨80, 1, [(7,-1),(104,1),(127,1)]⟩),
  (scl [59,90,23], ⟨0, 0, [(23,1),(59,1),(90,-1)]⟩),
  (scl [35,21,7,-25], ⟨25, 1, [(7,1),(21,-1),(35,1)]⟩),
  (scl [29,16,7,-38], ⟨38, 1, [(7,1),(16,-1),(29,1)]⟩),
  (scl [119,21,7], ⟨0, 0, [(7,1),(21,-1),(119,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [25,7,-39], ⟨39, 1, [(7,1),(25,-1)]⟩),
  (scl [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [101,7,-19], ⟨19, 1, [(7,1),(101,-1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [94,47,21,7], ⟨0, 0, [(47,-1),(94,1)]⟩),
  (scl [54,127,-66,23,21,7], ⟨66, 1, [(7,1),(21,1),(23,-1),(54,1),(127,-1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [127,66,-54,23,21,7], ⟨54, 1, [(7,-1),(21,-1),(23,1),(66,1),(127,1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [99,47,21,7], ⟨0, 0, [(21,1),(47,-1),(99,-1)]⟩),
  (scl [116,127,32,21,7], ⟨0, 0, [(21,-1),(32,1),(116,1)]⟩),
  (scl [127,47,21,7,-101], ⟨101, 1, [(7,1),(21,1),(47,-1),(127,-1)]⟩),
  (scl [80,45,21,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(80,-1)]⟩),
  (scl [80,30,21,16,7], ⟨0, 0, [(7,1),(16,1),(21,-2),(30,1),(80,-2)]⟩),
  (scl [80,29,21,7], ⟨0, 0, [(7,1),(21,-1),(29,1),(80,-1)]⟩),
  (scl [78,-60,24,7], ⟨60, 1, [(7,1),(24,-1),(78,1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩),
  (scl [58,38,16], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [41,27,21], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [47,25,21,16], ⟨0, 0, [(16,1),(21,-1),(25,-1),(47,1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [80,44,21,16], ⟨0, 0, [(16,1),(21,-1),(44,1),(80,-1)]⟩),
  (scl [44,16,7,-28], ⟨28, 1, [(7,-1),(16,1),(44,1)]⟩),
  (scl [-44,61,81,23,21,16,7], ⟨44, 1, [(7,1),(16,-1),(21,1),(23,-1),(61,-1),(81,1)]⟩),
  (scl [61,81,29,21,7,-140], ⟨140, 1, [(7,1),(21,1),(29,1),(61,-1),(81,1)]⟩),
  (scl [70,55,23,21,7], ⟨0, 0, [(21,1),(55,-1),(70,-1)]⟩),
  (scl [70,62,41,16], ⟨0, 0, [(16,1),(41,-1),(62,1),(70,-1)]⟩),
  (scl [62,66,41,21,16], ⟨0, 0, [(16,1),(21,-1),(41,-1),(62,1),(66,1)]⟩),
  (scl [-12,140,29,7], ⟨12, 1, [(7,-1),(29,-1),(140,1)]⟩),
  (scl [57,66,29,7], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [75,62,41,23,21,16,7], ⟨0, 0, [(16,2),(21,-1),(41,-1),(62,1),(75,-1)]⟩),
  (scl [62,78,41,23,16,7], ⟨0, 0, [(7,-1),(16,1),(23,1),(41,-1),(62,1),(78,-1)]⟩),
  (scl [60,75,23,21,16,7], ⟨0, 0, [(16,1),(21,-1),(60,1),(75,-1)]⟩),
  (scl [80,61,67,41,23,21,7], ⟨0, 0, [(21,-1),(41,1),(67,1),(80,-2)]⟩),
  (scl [61,69,120,23,21,16,7], ⟨0, 0, [(16,-1),(21,1),(61,1),(69,-1),(120,1)]⟩),
  (scl [61,69,117,23,21,16,7], ⟨0, 0, [(7,1),(21,-1),(117,-1)]⟩),
  (scl [116,61,69,23,21,16,7], ⟨0, 0, [(7,1),(16,-1),(21,-1),(69,-1),(116,1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [72,61,41,23,7], ⟨0, 0, [(23,-1),(41,1),(61,-1),(72,1)]⟩),
  (scl [61,68,41,23,21,7], ⟨0, 0, [(23,-1),(41,1),(61,-1),(68,1)]⟩),
  (scl [57,69,41,23,21,16,7], ⟨0, 0, [(16,-1),(21,1),(57,1),(69,-2)]⟩),
  (scl [75,55,23,16,7], ⟨0, 0, [(16,1),(55,-1),(75,-1)]⟩),
  (scl [63,67,78,23,21,16,7], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [74,51,-84,44,21,7], ⟨84, 1, [(7,-1),(21,1),(44,-1),(51,1),(74,1)]⟩),
  (scl [51,128,130,-61,21,7], ⟨61, 1, [(7,1),(21,-1),(51,-1),(128,2),(130,-1)]⟩),
  (scl [128,120,21,7,-130], ⟨130, 1, [(7,1),(21,1),(120,1),(128,1)]⟩),
  (scl [44,29,14,7], ⟨0, 0, [(7,1),(14,-1),(29,1),(44,-1)]⟩),
  (scl [48,44,21,14], ⟨0, 0, [(14,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,47,14], ⟨0, 0, [(14,-1),(47,1),(51,1)]⟩),
  (scl [51,45,21,14], ⟨0, 0, [(14,-1),(21,1),(45,-1),(51,1)]⟩),
  (scl [125,127,40,21], ⟨0, 0, [(21,-2),(40,1),(125,-2),(127,1)]⟩),
  (scl [127,69,122,40,21,7], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (scl [53,124,127,69,40,21,7], ⟨0, 0, [(21,-1),(40,1),(124,-1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [121,53,127,69,40,21,7], ⟨0, 0, [(21,-1),(69,-1),(121,1)]⟩),
  (scl [71,61,40,23,7], ⟨0, 0, [(23,-1),(40,1),(61,-1),(71,1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [24,7,-38], ⟨38, 1, [(7,1),(24,-1)]⟩),
  (scl [92,48,21,7,-45], ⟨45, 1, [(7,-1),(21,1),(48,1),(92,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [49,36,21], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [129,7,-128], ⟨128, 1, [(7,-1),(129,1)]⟩),
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (scl [75,142,21], ⟨0, 0, [(21,1),(75,1),(142,-1)]⟩),
  (scl [37,26,21], ⟨0, 0, [(21,1),(26,-1),(37,-1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [51,126,40], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [75,105,-70,16,7], ⟨70, 1, [(7,1),(16,-1),(75,1),(105,-1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [103,50,7], ⟨0, 0, [(7,1),(50,-1),(103,-1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [74,127,68,40], ⟨0, 0, [(40,1),(68,1),(74,1)]⟩),
  (scl [66,48,17], ⟨0, 0, [(17,-1),(48,1),(66,1)]⟩),
  (scl [60,100,33], ⟨0, 0, [(33,1),(60,1),(100,-1)]⟩),
  (scl [62,100,41,29,16], ⟨0, 0, [(16,2),(29,-1),(41,-1),(62,1),(100,-1)]⟩),
  (scl [51,91,-66,7], ⟨66, 1, [(7,1),(51,-1),(91,-1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [71,53,37], ⟨0, 0, [(37,1),(53,1),(71,1)]⟩),
  (scl [59,44,33,23,7,-129], ⟨129, 1, [(7,2),(23,-1),(33,2),(44,1),(59,1)]⟩),
  (scl [23,7,-37], ⟨37, 1, [(7,1),(23,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [61,51,124,69,40,7], ⟨0, 0, [(40,1),(51,1),(124,-1)]⟩),
  (scl [121,61,51,69,40,23,7], ⟨0, 0, [(40,1),(51,1),(121,1)]⟩),
  (scl [51,69,40,23,123], ⟨0, 0, [(40,1),(51,1),(123,-1)]⟩),
  (scl [57,51,65,23,7], ⟨0, 0, [(57,1),(65,1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [63,78,44,37], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [59,-85,47,37,7], ⟨85, 1, [(7,1),(37,-1),(47,-1),(59,1)]⟩),
  (scl [75,59,47,44,37,7,-28], ⟨28, 1, [(7,-1),(37,1),(44,1),(47,1),(59,-1),(75,1)]⟩),
  (scl [70,54,-12], ⟨12, 1, [(54,1),(70,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [50,15], ⟨0, 0, [(15,-1),(50,1)]⟩),
  (scl [49,30,14,7], ⟨0, 0, [(7,1),(14,-1),(30,1),(49,-1)]⟩),
  (scl [46,15], ⟨0, 0, [(15,-1),(46,1)]⟩),
  (scl [47,15], ⟨0, 0, [(15,-1),(47,1)]⟩),
  (scl [75,62,51,49,37], ⟨0, 0, [(37,-1),(49,1),(51,1),(62,1),(75,-1)]⟩),
  (scl [66,37,15], ⟨0, 0, [(15,-1),(66,1)]⟩),
  (scl [51,49,32,15], ⟨0, 0, [(15,-1),(32,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [75,36], ⟨0, 0, [(36,1),(75,-1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  (scl [120,47,44,23,21,17,7], ⟨0, 0, [(7,1),(17,-1),(21,1),(23,-1),(44,-1),(120,1)]⟩),
  (scl [59,117,47,44,23,21,17,7], ⟨0, 0, [(7,1),(21,-1),(117,-1)]⟩),
  (scl [116,59,47,44,23,21,17,7], ⟨0, 0, [(7,1),(17,-1),(21,-1),(116,1)]⟩),
  (scl [62,97,47,44,23,21,17], ⟨0, 0, [(23,1),(47,-1),(62,1),(97,-1)]⟩),
  (scl [62,100,47,44,23,21,17], ⟨0, 0, [(17,-1),(23,1),(62,1),(100,-1)]⟩),
  (scl [61,81,47,44,23,21,17,7], ⟨0, 0, [(7,1),(17,-1),(21,1),(23,-1),(44,-1),(61,-1),(81,1)]⟩),
  (scl [48,45,21,17], ⟨0, 0, [(17,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [48,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [61,51,46,44,37,28,21,-135], ⟨135, 1, [(21,6),(28,-1),(37,-2),(44,-1),(46,1),(51,6),(61,1)]⟩),
  (scl [61,51,37,28,21,-130], ⟨130, 1, [(21,4),(28,-1),(37,-2),(51,4),(61,1)]⟩),
  (scl [51,37,28,21,-23], ⟨23, 1, [(21,1),(28,-1),(37,-1),(51,1)]⟩),
  (scl [61,51,46,44,37,28,21,-134], ⟨134, 1, [(21,7),(28,-1),(37,-2),(44,-1),(46,1),(51,6),(61,1)]⟩),
  (scl [51,44,37,21,-33], ⟨33, 1, [(21,1),(37,-1),(44,-1),(51,1)]⟩),
  (scl [61,51,44,37,28,21,-131], ⟨131, 1, [(21,5),(28,-1),(37,-2),(44,-1),(51,5),(61,1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  (scl [61,51,37,28,21,-129], ⟨129, 1, [(21,3),(28,-1),(37,-1),(51,3),(61,1)]⟩),
  (scl [74,63,51,44,37,21], ⟨0, 0, [(51,1),(63,1),(74,1)]⟩),
  (scl [74,51,56,44,37,21], ⟨0, 0, [(56,1),(74,1)]⟩),
  (scl [74,62,51,46,44,37,21], ⟨0, 0, [(37,-1),(46,-1),(51,1),(62,1),(74,1)]⟩),
  (scl [74,57,51,40,37,21], ⟨0, 0, [(40,1),(57,1),(74,1)]⟩),
  (scl [74,63,51,40,37,21], ⟨0, 0, [(40,1),(51,1),(63,1),(74,1)]⟩),
  (scl [74,51,56,40,37,21], ⟨0, 0, [(40,1),(56,1),(74,1)]⟩),
  (scl [74,62,51,46,40,37,21], ⟨0, 0, [(21,-1),(40,1),(46,-1),(62,1),(74,1)]⟩),
  (scl [74,51,65,40], ⟨0, 0, [(40,1),(51,1),(65,-1),(74,1)]⟩),
  (scl [74,51,59,46,40,37], ⟨0, 0, [(37,-1),(40,1),(46,-1),(51,1),(59,1),(74,1)]⟩),
  (scl [72,74,51,40,21], ⟨0, 0, [(21,-1),(40,1),(72,1),(74,1)]⟩),
  (scl [70,74,51,40], ⟨0, 0, [(40,1),(51,1),(70,1),(74,1)]⟩),
  (scl [74,51,55,40,37,21], ⟨0, 0, [(40,1),(55,-1),(74,1)]⟩),
  (scl [116,51,59,44,33,7], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [51,59,117,44,33,7], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [59,118,44,33,21,7], ⟨0, 0, [(7,1),(21,-1),(118,-1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  (scl [51,44,33,21,7,-23], ⟨23, 1, [(7,1),(21,-1),(33,1),(44,1),(51,-1)]⟩),
  (scl [72,62,41,38], ⟨0, 0, [(38,1),(41,1),(62,-1),(72,1)]⟩),
  (scl [71,80,161,49,23,21,14,7], ⟨0, 0, [(14,-1),(21,1),(49,-1),(71,-1),(80,1)]⟩),
  (scl [75,80,161,49], ⟨0, 0, [(75,1),(80,-1)]⟩),
  (scl [80,57,161,14], ⟨0, 0, [(57,1),(80,-1)]⟩),
  (scl [75,62,161,49,21,14], ⟨0, 0, [(14,-1),(21,1),(49,-1),(62,-1),(75,1)]⟩),
  (scl [60,75,21,14], ⟨0, 0, [(14,-1),(21,1),(60,-1),(75,1)]⟩),
  (scl [80,61,161,23,21,7], ⟨0, 0, [(7,1),(21,1),(23,-1),(61,-1),(80,1),(161,-1)]⟩),
  (scl [80,59,161,44,23,21,7], ⟨0, 0, [(7,1),(21,1),(23,-1),(44,1),(59,-1),(80,1),(161,-1)]⟩),
  (scl [61,81,161,23,21,7], ⟨0, 0, [(7,1),(21,1),(23,-1),(61,-1),(81,1),(161,-1)]⟩),
  (scl [59,81,161,44,23,21,7], ⟨0, 0, [(7,1),(21,1),(23,-1),(44,1),(59,-1),(81,1),(161,-1)]⟩),
  (scl [75,55,14], ⟨0, 0, [(14,-1),(55,1),(75,1)]⟩),
  (scl [75,57,47,21,14], ⟨0, 0, [(21,1),(47,-1),(57,1),(75,-1)]⟩),
  (scl [70,62,47,44,23,21,14,7], ⟨0, 0, [(21,1),(47,-1),(62,1),(70,-1)]⟩),
  (scl [62,66,47,44,23,21,14,7], ⟨0, 0, [(47,-1),(62,1),(66,1)]⟩),
  (scl [80,61,47,44,23,21,14,7], ⟨0, 0, [(14,-1),(21,1),(44,-1),(61,-1),(80,1)]⟩)
]
noncomputable def conflictTableC49 : List (Clause × Conflict) := [
  (scl [61,81,47,44,23,21,14,7], ⟨0, 0, [(14,-1),(21,1),(61,-1),(81,1)]⟩),
  (scl [80,59,47,44,23,21,14,7], ⟨0, 0, [(14,-1),(21,1),(59,-1),(80,1)]⟩),
  (scl [59,81,47,44,23,21,14,7], ⟨0, 0, [(14,-1),(21,1),(59,-1),(81,1)]⟩),
  (scl [71,57,47,44,23,21,14,7], ⟨0, 0, [(14,-1),(21,1),(57,1),(71,-1)]⟩),
  (scl [67,55,47,44,23,21,14,7], ⟨0, 0, [(14,-1),(55,1),(67,1)]⟩),
  (scl [62,67,47,44,23,21,14,7], ⟨0, 0, [(14,-1),(21,1),(44,-1),(62,-1),(67,1)]⟩),
  (scl [75,62,47,44,37,21,14], ⟨0, 0, [(14,-1),(21,-1),(47,2),(62,-1),(75,1)]⟩),
  (scl [67,55,161,37], ⟨0, 0, [(37,3),(55,1),(67,1),(161,-1)]⟩),
  (scl [63,66,161,37,21], ⟨0, 0, [(21,-1),(63,1),(66,1)]⟩),
  (scl [25,14,-28], ⟨28, 1, [(14,1),(25,-1)]⟩),
  (scl [34,24,7,-19], ⟨19, 1, [(7,1),(24,-1),(34,1)]⟩),
  (scl [78,55,33,21], ⟨0, 0, [(33,1),(55,-1),(78,-1)]⟩),
  (scl [48,45,21,14], ⟨0, 0, [(14,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [48,42,14], ⟨0, 0, [(14,-1),(42,1),(48,1)]⟩),
  (scl [37,18,-35], ⟨35, 1, [(18,1),(37,-1)]⟩),
  (scl [35,15], ⟨0, 0, [(15,-1),(35,1)]⟩)
]
noncomputable def conflictTableC50 : List (Clause × Conflict) := [
  (scl [42,15], ⟨0, 0, [(15,-1),(42,1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [44,28,-92], ⟨92, 1, [(28,-1),(44,1)]⟩),
  (scl [71,57,44,37,18], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [80,142,-21], ⟨21, 1, [(80,-1),(142,1)]⟩),
  (scl [48,35,14], ⟨0, 0, [(14,-1),(35,1),(48,1)]⟩),
  (scl [79,35,14], ⟨0, 0, [(35,-1),(79,1)]⟩),
  (scl [80,35,14], ⟨0, 0, [(14,1),(35,-1),(80,-1)]⟩),
  (scl [41,15], ⟨0, 0, [(15,-1),(41,1)]⟩),
  (scl [34,15], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [51,47,41,38], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [73,51,47], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [51,42,14], ⟨0, 0, [(14,-1),(42,1),(51,1)]⟩),
  (scl [28,15,-26], ⟨26, 1, [(15,1),(28,-1)]⟩)
]
noncomputable def conflictTableC51 : List (Clause × Conflict) := [
  (scl [33,15], ⟨0, 0, [(15,-1),(33,1)]⟩),
  (scl [50,49,27,16], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [49,26,16], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [105,35,24], ⟨0, 0, [(24,1),(35,-1),(105,-1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [60,95,48,45,38,18,14,7], ⟨0, 0, [(7,1),(14,-1),(18,-1),(38,1),(95,1)]⟩),
  (scl [98,48,45,38,18,14,7], ⟨0, 0, [(7,1),(18,-1),(98,-1)]⟩),
  (scl [60,97,48,45,38,18,14,7], ⟨0, 0, [(7,1),(14,-1),(45,-1),(48,1),(97,-1)]⟩),
  (scl [60,99,48,45,38,18,14,7], ⟨0, 0, [(7,1),(14,-1),(45,1),(99,-1)]⟩),
  (scl [60,94,48,45,38,18,14,7], ⟨0, 0, [(7,1),(18,-2),(45,1),(94,1)]⟩),
  (scl [98,50,41,16,7], ⟨0, 0, [(7,-1),(50,1),(98,1)]⟩),
  (scl [105,50,7], ⟨0, 0, [(7,-1),(50,1),(105,1)]⟩),
  (scl [7,6], ⟨0, 0, [(6,-1),(7,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,1)]⟩)
]
noncomputable def conflictTableC52 : List (Clause × Conflict) := [
  (scl [51,53,35], ⟨0, 0, [(35,-1),(53,1)]⟩),
  (scl [51,40,15], ⟨0, 0, [(15,-1),(40,1)]⟩),
  (scl [51,53,49,15], ⟨0, 0, [(15,-1),(53,1)]⟩),
  (scl [51,55,49,44,37,15], ⟨0, 0, [(15,-1),(55,1)]⟩),
  (scl [74,51,56,49,44,37,15], ⟨0, 0, [(15,-1),(74,1)]⟩),
  (scl [51,54,49,44,37,15], ⟨0, 0, [(15,-1),(54,1)]⟩),
  (scl [62,51,68,49,44,37,15], ⟨0, 0, [(37,1),(51,-1),(62,-1),(68,1)]⟩),
  (scl [74,62,51,49,44,37,15], ⟨0, 0, [(15,-1),(62,1),(74,1)]⟩),
  (scl [71,57,51,49,44,37,15], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [74,63,51,49,44,37,15], ⟨0, 0, [(15,-1),(63,1),(74,1)]⟩),
  (scl [51,93,49,44,37,15,7], ⟨0, 0, [(7,1),(15,-1),(93,-1)]⟩),
  (scl [51,59,82,49,44,37,15,7], ⟨0, 0, [(7,1),(15,-2),(82,1)]⟩),
  (scl [51,59,84,49,44,37,15,7], ⟨0, 0, [(7,1),(15,-2),(84,1)]⟩),
  (scl [51,92,49,44,37,15,7], ⟨0, 0, [(7,1),(15,-1),(92,-1)]⟩),
  (scl [51,87,49,44,37,15,7], ⟨0, 0, [(7,1),(15,-1),(87,-1)]⟩),
  (scl [51,86,49,44,37,15,7], ⟨0, 0, [(7,1),(15,-1),(86,-1)]⟩)
]
noncomputable def conflictTableC53 : List (Clause × Conflict) := [
  (scl [61,51,82,49,44,37,15,7], ⟨0, 0, [(7,1),(15,-2),(82,1)]⟩),
  (scl [61,51,84,49,44,37,15,7], ⟨0, 0, [(7,1),(15,-2),(84,1)]⟩),
  (scl [51,89,49,44,37,15,7], ⟨0, 0, [(7,1),(15,-1),(37,-1),(44,3),(49,3),(51,-1),(89,-4)]⟩),
  (scl [102,97,49], ⟨0, 0, [(97,1),(102,1)]⟩),
  (scl [62,100,41,23,16], ⟨0, 0, [(23,1),(41,-1),(62,1),(100,-1)]⟩),
  (scl [70,61,41,23,16,7,-19], ⟨19, 1, [(7,1),(16,-1),(23,-1),(41,2),(61,-1),(70,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [71,75,61,51,49,24,17,7], ⟨0, 0, [(7,1),(24,-1),(49,-1),(51,-1),(71,-1),(75,1)]⟩),
  (scl [75,61,51,159,49,24,17,7], ⟨0, 0, [(7,1),(24,-1),(49,-1),(51,-1),(61,-1),(75,1)]⟩),
  (scl [75,57,51,49,35], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [99,49,7], ⟨0, 0, [(49,1),(99,-1)]⟩),
  (scl [61,51,97,49,44,23,18], ⟨0, 0, [(18,-1),(23,1),(61,1),(97,-1)]⟩),
  (scl [62,51,68,49,44,23,18,7], ⟨0, 0, [(7,1),(23,-1),(49,-1),(62,-1),(68,1)]⟩),
  (scl [51,59,97,49,44,23,18], ⟨0, 0, [(18,-1),(23,1),(59,1),(97,-1)]⟩),
  (scl [76,63,51,49,44,18,14], ⟨0, 0, [(44,-1),(51,1),(63,1),(76,-1)]⟩)
]
noncomputable def conflictTableC54 : List (Clause × Conflict) := [
  (scl [62,51,95,49,44,18,14,7], ⟨0, 0, [(7,1),(14,-2),(51,1),(62,1),(95,1)]⟩),
  (scl [94,49,7], ⟨0, 0, [(49,1),(94,1)]⟩),
  (scl [60,51,95,49,44,18,14,7], ⟨0, 0, [(7,1),(18,-2),(95,1)]⟩),
  (scl [51,161,49,44,-18], ⟨18, 1, [(44,-1),(49,-1),(51,-1),(161,1)]⟩),
  (scl [65,14], ⟨0, 0, [(14,-1),(65,1)]⟩),
  (scl [74,56,161,49,14], ⟨0, 0, [(56,1),(74,1),(161,-1)]⟩),
  (scl [75,62,161,50,49,14], ⟨0, 0, [(14,-1),(50,1),(62,-1),(75,1)]⟩),
  (scl [60,75,161,50,49,14], ⟨0, 0, [(14,-1),(50,1),(60,-1),(75,1)]⟩),
  (scl [74,62,161,50,49,14], ⟨0, 0, [(14,1),(49,3),(50,-2),(62,2),(74,2),(161,-1)]⟩),
  (scl [60,74,161,50,49,14], ⟨0, 0, [(14,1),(49,1),(50,-2),(60,2),(74,2),(161,-1)]⟩),
  (scl [62,78,161,49,14], ⟨0, 0, [(14,1),(49,3),(62,2),(78,-2),(161,-1)]⟩),
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48,conflictTableC49,conflictTableC50,conflictTableC51,conflictTableC52,conflictTableC53,conflictTableC54].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-22],[204,213]),
  (scl [-28,127],[204,214]),
  (scl [-51,-21,28],[204,215]),
  (scl [-16,92],[204,218]),
  (scl [-38,24],[204,221]),
  (scl [-39,-30,-17],[204,231]),
  (scl [-34,-30,-17],[204,232]),
  (scl [-51,-25,-20,-17],[204,239]),
  (scl [-51,-27,-17],[204,240]),
  (scl [-37,-30],[204,241]),
  (scl [-49,-24,-17,-13],[204,242]),
  (scl [-45,-29,-17],[204,243]),
  (scl [-44,-29,-13],[204,244]),
  (scl [-45,-26],[204,245]),
  (scl [-2],[204,251]),
  (scl [-78,91,-16],[204,257]),
  (scl [-104,-81],[204,260]),
  (scl [-81,-48,-45,-16],[203,262]),
  (scl [-75,-95],[204,263]),
  (scl [-80,-103],[204,265]),
  (scl [-80,-102],[204,266]),
  (scl [-105,-20],[204,268]),
  (scl [-75,-96],[204,269]),
  (scl [-66,85],[204,270]),
  (scl [-58,-29],[204,271]),
  (scl [-53,-29,-16],[204,272]),
  (scl [-58,-30,-16],[204,273]),
  (scl [-61,-81,-50,-29],[204,274])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-53,-24],[204,276]),
  (scl [-59,-24],[204,277]),
  (scl [-58,-24],[204,278]),
  (scl [-56,-68,-24],[204,279]),
  (scl [-54,-24,-17],[204,280]),
  (scl [-63,-68,-42,-24,-17],[204,281]),
  (scl [-60,-72,-24],[204,282]),
  (scl [-80,-50],[203,290]),
  (scl [-77,-127,100],[204,291]),
  (scl [-127,-49,101],[204,292]),
  (scl [-51,-78,-95],[204,294]),
  (scl [-127,-78,-94],[204,296]),
  (scl [-51,-127,-85,70],[204,298]),
  (scl [74,-96],[204,299]),
  (scl [-51,74,-100],[204,300]),
  (scl [-45,-25],[204,301]),
  (scl [-52,-23],[204,302]),
  (scl [-58,-23],[204,303]),
  (scl [-54,-23,-17],[204,305]),
  (scl [-61,-81,-50,-23],[204,306]),
  (scl [-63,-68,-50,-23],[204,309]),
  (scl [-59,-81,-50,-44,-23],[204,311]),
  (scl [-44,-24],[204,312]),
  (scl [-50,-27,-17],[204,313]),
  (scl [-52,-24],[204,314]),
  (scl [-64,-24],[204,316]),
  (scl [-61,-51,-81,-25,-17],[204,348]),
  (scl [-71,-61,-105,-81,-13],[204,349])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-61,-51,-69,-81,-97,-17,-13],[204,350]),
  (scl [-81,-103],[204,351]),
  (scl [-51,-105,-59,-13],[204,352]),
  (scl [-60,-78,-23],[204,353]),
  (scl [-51,-26,-17],[204,354]),
  (scl [-63,-69,-23,-17,-13],[204,355]),
  (scl [-51,-23,-18,-13],[204,359]),
  (scl [-53,-44,-23,-14],[204,377]),
  (scl [-57,-66,-23],[204,378]),
  (scl [-3],[204,385]),
  (scl [-4],[204,386]),
  (scl [-34,-23,-18],[204,399]),
  (scl [-48,-23,-18,-14],[204,402]),
  (scl [-49,-25],[204,403]),
  (scl [-44,-26],[204,406]),
  (scl [-44,-29,-18],[204,407]),
  (scl [-51,-33,-21,-16],[205,451]),
  (scl [-76,-97],[204,505]),
  (scl [-76,-102,-141,-37,-17,-13],[204,506]),
  (scl [-71,-116,-51,-13],[204,527]),
  (scl [-71,-51,-117,-13],[204,528]),
  (scl [-71,-51,-127,-118,-13],[204,529]),
  (scl [-102,-42,-17],[204,538]),
  (scl [-70,-17,159],[204,539]),
  (scl [-70,-17,-13,157],[204,540]),
  (scl [-70,-61,-37,-17,158],[204,541]),
  (scl [-61,-98,70,-42,-17,-13],[204,543]),
  (scl [-62,-13],[203,548])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-76,-98,-142,-42,-23,-13],[204,550]),
  (scl [-76,-63,-42,-23,-17],[204,551]),
  (scl [-76,-56,-23],[204,552]),
  (scl [-60,-23,-17],[203,204,553]),
  (scl [-142,-20,-13,155],[204,554]),
  (scl [-51,-103],[204,555]),
  (scl [-142,159],[204,561]),
  (scl [-91,-142,-37,176],[204,562]),
  (scl [-141,-142,-34,156],[204,563]),
  (scl [-104,-20],[204,564]),
  (scl [-98,-47],[204,577]),
  (scl [-98,-50,-23,-17,-13],[204,584]),
  (scl [-81,-97,-141,-23,-17,-13],[204,585]),
  (scl [-56,-102,-13],[204,603]),
  (scl [-71,-61,-127,-13,177],[204,604]),
  (scl [-71,86,-20],[204,605]),
  (scl [-71,-61,-127,-13,179],[204,606]),
  (scl [-71,-127,-13,178],[204,607]),
  (scl [-71,-127,-17,-13,176],[204,608]),
  (scl [-98,-21],[204,614]),
  (scl [-61,-66,-95,-47,-13],[204,616]),
  (scl [-61,-127,-66,-97,-47,-13],[204,617]),
  (scl [-61,-102,-43,-29,-20,-17,-13],[204,620]),
  (scl [-81,-102,-141],[204,621]),
  (scl [-61,-69,-97,-42,-23,-13],[204,622]),
  (scl [-79,-61,-97,-157,-141,-23,-17],[204,625]),
  (scl [-79,-61,-95,-157,-141,-23,-17],[204,626]),
  (scl [-79,-61,-98,-157,-141,-23,-17],[204,627])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-75,-79,-141,-23,-17,-13],[204,628]),
  (scl [-75,-80,-141,-23,-17,-13],[204,629]),
  (scl [-124,-141,-50,-13],[204,630]),
  (scl [-126,-141,-50,-23,-13],[204,631]),
  (scl [-63,-66,-50,-23],[204,632]),
  (scl [-75,-142,-23,-21,-17,-13],[204,633]),
  (scl [47,-23,-21,-17,-13],[204,634]),
  (scl [-21,-17,-13,110],[204,635]),
  (scl [-117,-141,-142,-44,-21,-13],[204,638]),
  (scl [-116,-141,-37,-21],[204,646]),
  (scl [-117,-55,-141,-37,-17],[204,647]),
  (scl [-118,-55,-141,-37,-17],[204,648]),
  (scl [-97,-55,-44,-23,-13],[204,652]),
  (scl [-71,-57,-141,-47,-23],[204,658]),
  (scl [-78,-97,-142,-45,-23,-18,-13],[204,664]),
  (scl [-78,-94,-142,-45,-23,-13],[204,665]),
  (scl [-78,-99,-142,-45,-23,-13],[204,666]),
  (scl [-78,-95,-142,-45,-23,-18,-13],[204,667]),
  (scl [-78,-100],[204,668]),
  (scl [-56,-78,-23],[204,669]),
  (scl [-51,-98,-44,-34,-18,-13],[204,677]),
  (scl [-51,-97,-44,-34,-18,-13],[204,678]),
  (scl [-60,-74,-51,-23],[204,683]),
  (scl [-74,-68,-23,-13],[204,684]),
  (scl [-55,-20,-13,159],[204,685]),
  (scl [-70,-61,-105,-42,-34],[204,687]),
  (scl [-36,-23],[204,692]),
  (scl [-75,-57,-23,-16],[204,694])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-53,-23,-17],[204,696]),
  (scl [-71,-102,-48,-17],[204,697]),
  (scl [-41,-26],[204,698]),
  (scl [-127,-102,-20],[204,699]),
  (scl [-72,-61,-45,-24],[204,700]),
  (scl [-42,-24,-20],[204,701]),
  (scl [-72,-62,-49,-24],[204,704]),
  (scl [-49,-29,-14],[204,705]),
  (scl [-49,-31],[204,706]),
  (scl [-49,-29,-20],[204,707]),
  (scl [-49,-30,-20],[204,708]),
  (scl [-51,-102],[204,709]),
  (scl [-61,-51,-49,-23,-20,-16,-123],[204,711]),
  (scl [-92,-17],[204,720]),
  (scl [-48,-26],[204,732]),
  (scl [-5],[204,753]),
  (scl [-105,-50,-44,-23,-13],[204,761]),
  (scl [-44,-25],[204,765]),
  (scl [-72,-61,-49,-24],[204,771]),
  (scl [-60,-97,-44,-23,-21,-13],[204,773]),
  (scl [-60,-100,-44,-23,-13],[204,774]),
  (scl [-100,-44,-34,-23,-13],[204,775]),
  (scl [-84,-55],[204,787]),
  (scl [-60,-97,-141,-21,-13],[204,790]),
  (scl [-100,-141,-34,-13],[204,791]),
  (scl [-61,-66,-117,-34,-21,-17],[204,793]),
  (scl [-116,-61,-66,-34,-21,-17],[204,794]),
  (scl [-97,-55,-34,-17],[204,795])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-100,-55,-34,-21,-17],[204,796]),
  (scl [-43,-27],[204,828]),
  (scl [-43,-26],[204,829]),
  (scl [-70,-84,-21],[204,831]),
  (scl [-127,-104,80],[204,832]),
  (scl [-35,-21,25],[204,834]),
  (scl [-29,-16,38],[204,835]),
  (scl [-119,-21],[204,836]),
  (scl [-25,39],[204,840]),
  (scl [-101],[204,206,843]),
  (scl [-71,-16],[203,844]),
  (scl [-94,-47,-21],[204,845]),
  (scl [-54,-127,66,-23,-21],[204,846]),
  (scl [-127,-66,54,-23,-21],[204,847]),
  (scl [-99,-47,-21],[204,849]),
  (scl [-116,-127,-32,-21],[204,850]),
  (scl [-127,-47,-21],[204,1260,851]),
  (scl [-80,-30,-21,-16],[204,853]),
  (scl [-80,-29,-21],[204,854]),
  (scl [-78,60,-24],[204,855]),
  (scl [-44,-16,28],[204,864]),
  (scl [44,-61,-81,-23,-21,-16],[204,865]),
  (scl [-61,-81,-29,-21,140],[204,866]),
  (scl [-70,-55,-23,-21],[204,867]),
  (scl [-140,-29],[205,204,870]),
  (scl [-57,-66,-29],[204,871]),
  (scl [-75,-62,-41,-23,-21,-16],[204,872]),
  (scl [-62,-78,-41,-23,-16],[204,873])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-60,-75,-23,-21,-16],[204,874]),
  (scl [-80,-61,-67,-41,-23,-21],[204,875]),
  (scl [-61,-69,-120,-23,-21,-16],[204,876]),
  (scl [-61,-69,-117,-23,-21,-16],[204,877]),
  (scl [-116,-61,-69,-23,-21,-16],[204,878]),
  (scl [-72,-61,-41,-23],[204,879]),
  (scl [-61,-68,-41,-23,-21],[204,880]),
  (scl [-57,-69,-41,-23,-21,-16],[204,881]),
  (scl [-75,-55,-23,-16],[204,882]),
  (scl [-63,-67,-78,-23,-21,-16],[204,883]),
  (scl [-74,-51,84,-44,-21],[204,885]),
  (scl [-51,-128,-130,61,-21],[204,886]),
  (scl [-128,-120,-21,130],[204,887]),
  (scl [-44,-29,-14],[204,888]),
  (scl [-127,-69,-122,-40,-21],[204,893]),
  (scl [-53,-124,-127,-69,-40,-21],[204,894]),
  (scl [-121,-53,-127,-69,-40,-21],[204,895]),
  (scl [-71,-61,-40,-23],[204,896]),
  (scl [-24,38],[204,898]),
  (scl [-92,-48,-21,45],[204,899]),
  (scl [-129,128],[204,902]),
  (scl [-75,-105,70,-16],[204,910]),
  (scl [-103,-50],[204,911]),
  (scl [-51,-91,66],[204,917]),
  (scl [-59,-44,-33,-23,129],[204,920]),
  (scl [-23,37],[204,921]),
  (scl [-61,-51,-124,-69,-40],[204,923]),
  (scl [-121,-61,-51,-69,-40,-23],[204,924])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-57,-51,-65,-23],[204,926]),
  (scl [-59,85,-47,-37],[204,929]),
  (scl [-75,-59,-47,-44,-37,28],[204,930]),
  (scl [-70,-54],[205,931]),
  (scl [-49,-30,-14],[204,934]),
  (scl [-120,-47,-44,-23,-21,-17],[204,943]),
  (scl [-59,-117,-47,-44,-23,-21,-17],[204,944]),
  (scl [-116,-59,-47,-44,-23,-21,-17],[204,945]),
  (scl [-61,-81,-47,-44,-23,-21,-17],[204,948]),
  (scl [-116,-51,-59,-44,-33],[204,972]),
  (scl [-51,-59,-117,-44,-33],[204,973]),
  (scl [-59,-118,-44,-33,-21],[204,974]),
  (scl [-51,-44,-33,-21,23],[204,975]),
  (scl [-71,-80,-161,-49,-23,-21,-14],[204,977]),
  (scl [-80,-61,-161,-23,-21],[204,982]),
  (scl [-80,-59,-161,-44,-23,-21],[204,983]),
  (scl [-61,-81,-161,-23,-21],[204,984]),
  (scl [-59,-81,-161,-44,-23,-21],[204,985]),
  (scl [-70,-62,-47,-44,-23,-21,-14],[204,988]),
  (scl [-62,-66,-47,-44,-23,-21,-14],[204,989]),
  (scl [-80,-61,-47,-44,-23,-21,-14],[204,990]),
  (scl [-61,-81,-47,-44,-23,-21,-14],[204,991]),
  (scl [-80,-59,-47,-44,-23,-21,-14],[204,992]),
  (scl [-59,-81,-47,-44,-23,-21,-14],[204,993]),
  (scl [-71,-57,-47,-44,-23,-21,-14],[204,994]),
  (scl [-67,-55,-47,-44,-23,-21,-14],[204,995]),
  (scl [-62,-67,-47,-44,-23,-21,-14],[204,996]),
  (scl [-34,-24],[204,206,1001])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-60,-95,-48,-45,-38,-18,-14],[204,1030]),
  (scl [-98,-48,-45,-38,-18,-14],[204,1031]),
  (scl [-60,-97,-48,-45,-38,-18,-14],[204,1032]),
  (scl [-60,-99,-48,-45,-38,-18,-14],[204,1033]),
  (scl [-60,-94,-48,-45,-38,-18,-14],[204,1034]),
  (scl [-98,-50,-41,-16],[204,1035]),
  (scl [-105,-50],[204,1036]),
  (scl [-6],[204,1037]),
  (scl [223],[1342,203,1097,1148,1149,1238,5]),
  (scl [-51,-93,-49,-44,-37,-15],[204,1049]),
  (scl [-51,-59,-82,-49,-44,-37,-15],[204,1050]),
  (scl [-51,-59,-84,-49,-44,-37,-15],[204,1051]),
  (scl [-51,-92,-49,-44,-37,-15],[204,1052]),
  (scl [-51,-87,-49,-44,-37,-15],[204,1053]),
  (scl [-51,-86,-49,-44,-37,-15],[204,1054]),
  (scl [-61,-51,-82,-49,-44,-37,-15],[204,1055]),
  (scl [-61,-51,-84,-49,-44,-37,-15],[204,1056]),
  (scl [-51,-89,-49,-44,-37,-15],[204,1057]),
  (scl [-70,-61,-41,-23,-16],[204,206,1060]),
  (scl [-71,-75,-61,-51,-49,-24,-17],[204,1063]),
  (scl [-75,-61,-51,-159,-49,-24,-17],[204,1064]),
  (scl [-99,-49],[204,1066]),
  (scl [-62,-51,-68,-49,-44,-23,-18],[204,1068]),
  (scl [-62,-51,-95,-49,-44,-18,-14],[204,1071]),
  (scl [-94,-49],[204,1072]),
  (scl [-60,-51,-95,-49,-44,-18,-14],[204,1073]),
  (scl [-46,226,225,18,15],[205,250,479,7,6,212]),
  (scl [-16,225,15],[205,212,229,6])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-50,-37,43,45,-13,40,41,237,231,240],[1118,293,760,1301,1341,18,12,1099,481,21,1190]),
  (scl [-49,-13,-17,229,237,233,231,240],[1083,235,230,234,1093,248,249,401,409,503,504,1084,1089,323,326,436,10,1363,14,267,275,1172,1234,535,18,21,1099]),
  (scl [-51,49,-17,232],[250,253,508,13]),
  (scl [-17,232,229,237,233,231,225,240],[205,236,246,250,6,1364,1365,14,254,255,13]),
  (scl [-16,225],[382,1362]),
  (scl [-51,104,105,240],[1172,1234,21]),
  (scl [-43,230,229,234,34,37,63,57,-102,-13,-17,-20],[1083,1304,719,1173,483,1226,1084,485,1219,675,511,1180,653,1166,512,357,224,360,1252,1253,11,227,1088,341,342,343,15,1189,516,10]),
  (scl [-102,-13,-17,237,-233,-20,-228],[1343,1083,235,230,690,688,442,1103,1161,1226,719,18,735,1084,675,1173,1162,713,736,347,485,601,317,547,336,13,1304,194,185,189,191,1369,12,1094,1096,1126,324,514,723,10]),
  (scl [-103,-233,-228,-243],[205,206,1343,1083,142,8,411,69,109,1367,410,7,236,6,235,230,690,688,442,1102,1140,595,18,1084,675,202,186,192,485,601,13,249,401,1152,409,1231,1233,504,323,326,436,10,537,735,12]),
  (scl [-102,-233,-228,-243],[205,206,1343,142,8,411,69,109,1367,410,7,236,6,235,230,690,442,1161,1226,1370,735,675,202,192,601,13,401,409,12]),
  (scl [44,-49,231,40,41,-20],[409,401,737,12]),
  (scl [-49,231,229,237,-13,-17,-20],[1083,235,230,688,234,1093,249,1152,1231,1233,504,1084,323,326,436,10,1373,735,481,264,797,18,713,736,547,486,1171,1173,1175,1163,2]),
  (scl [-233,-228,-243],[1343,205,206,198,69,109,142,1367,8,1104,410,411,442,1176,688,689,690,7,236,6,1371,1372,21,199,187,193,196,1374,13,601,695,914,1027,675,766,797,18,295,713,17,1184,1185,546,1181,1183,609,580,4]),
  (scl [49,39,38,-13,-17,-240,-51,-228],[1343,512,224,712,415,951,336,1365,440,190,11]),
  (scl [-81,-141,-49,-13,-17,-20],[504,436,713,736,547,1171,1173,1175,1163,2,716]),
  (scl [-71,-37,-141,-13,-17,-51,-20],[712,737,547,1182,1162,1163,542,497,589,483,716,2]),
  (scl [-17,225,28,-51,-20,-228],[205,1343,1083,1176,1104,1368,275,689,688,411,236,712,1091,1143,1090,6,439,476,557,1228,737,515,357,1166,653,860,1376,427,433,501,502,504,437,436,1377,18,188,200,201,10,1170,1378,438,487,491,545,546,338,17,499,500,558,15]),
  (scl [-13,41,-49,231,17,-51,-20],[228,504,1373,686,735,738]),
  (scl [-20,21,-228,-243],[1343,205,1375,247,1104,410,411,442,1176,690,14,253,909,1368,1084,72,1367,1379,7,104,106,13,734,1380,6,388,740,1373]),
  (scl [-18,44,41,-49,231],[409,401,283,404,12]),
  (scl [-42,-51,225,13],[205,1007,1021,6]),
  (scl [-40,-51,225,13],[205,388,1040,6]),
  (scl [-61,-23,-37,238,-15,-44,-51,-49],[938,1302,496,488,1349,1344,1352,1347,1348,1350,1351,472,489,19]),
  (scl [-57,-23,-37,235,-15,67,-44,-51,-49],[938,365,327,320,611,659,1307,1047,16]),
  (scl [-56,78,-37,236,-15,-44,76,-51,-49],[433,427,379,1043,17]),
  (scl [-60,78,-23,-37,236,76,-51,-49],[433,427,533,1217,17]),
  (scl [-62,78,-37,236,-15,-44,76,-51,-49],[433,427,937,1046,17]),
  (scl [78,59,61,-23,-37,235,234,236,-15,67,-44,76,-51,-49],[1386,1042,1044,938,340,339,1041,365,327,433,427,1387,1388,1389,15,318,728,1048,1061,17,940,317,16])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [59,61,-23,-37,235,234,236,-15,67,-44,76,-51,-49],[1386,1042,1044,938,340,339,1041,365,327,1390,1142,371,1214,928,15,322,702,703,1045,16]),
  (scl [-62,-161,76,236,-14,-50,-49],[433,427,1077,1079,1081,17]),
  (scl [-74,63,62,59,61,53,55,-161,52,58,57,234,-14,-50,-49],[369,1076,1080,15]),
  (scl [-75,63,62,59,61,53,55,-161,52,58,57,234,-14,-50,-49],[369,379,1078,15]),
  (scl [63,59,61,53,55,-23,-161,52,58,57,76,234,236,-14,-50,-49],[1392,369,433,427,1393,1394,17,1142,1214,15]),
  (scl [-37,-100,-81,-16,-50,235,234,229,-49],[1260,1083,884,468,940,379,284,466,1024,1025,445,856,1261,1120,1084,1231,1152,219,220,1092,339,340,443,452,10,463,915,1130,1222,1059,839,15,318,1199,751,1061,16]),
  (scl [-63,68,67,-41,65,-16,-50,235],[856,1261,318,681,751,1061,16]),
  (scl [38,37,27,-16,36,35,230,229,-49],[1260,1083,465,1304,1025,460,1120,1084,727,1231,1152,1297,1257,11,10,416]),
  (scl [-57,-29,69,68,67,65,64,71,235],[611,659,16,1276]),
  (scl [61,59,57,62,60,52,58,53,63,56,55,-16,234,-49],[839,15]),
  (scl [-50,239,240,235,234,230,229,226,-49,17,237],[1260,1359,1356,288,1118,293,1301,1008,1009,1341,7,18,1261,856,445,884,1024,1099,256,466,468,1340,21,1124,1101,284,379,940,1058,20,1396,1397,1398,1087,718,729,857,1135,470,742,916,1399,858,1400,1110]),
  (scl [-24,63,62,57,60,-16,-81,-51,234,-49],[884,468,379,466,1111,1112,1113,1135,1297,1400,464]),
  (scl [37,38,35,-16,36,230,229,-49],[460,727,465,1398,11,1038]),
  (scl [-16,-105,-81,-51,234,230,229,-49],[1260,1083,951,1120,1084,1231,1152,1261,884,1025,461,466,468,379,1300,531,659,702,1061,1402,1087,837,1403,1092,339,340,443,452,565,463,10,1400,1353]),
  (scl [-95,74,76,-51,236,-49],[433,427,1101,1121,17]),
  (scl [-78,63,60,62,59,61,-23,67,-44,-18,-51,235,234],[1304,1005,1039,642,383,1128,1127,365,327,396,371,1214,15,320,659,1307,1011,16]),
  (scl [63,60,62,59,61,-23,67,-44,-18,76,-51,236,235,234,-49],[1304,1005,1039,642,383,1128,1127,287,433,427,1406,17,379,1065,15]),
  (scl [-63,-37,67,-44,66,74,76,236,235,-49],[365,327,433,427,317,318,728,928,1061,17,16,940]),
  (scl [-75,63,59,61,-35,55,-37,58,52,-51,234,-49],[1039,642,379,533,937,1065,15]),
  (scl [-18,74,76,-51,41,-13,-49,231,-227,-228],[1083,1343,1260,1125,1124,504,326,323,1120,1084,485,1359,1356,1231,1152,1382,1154,1216,1215,1145,391,10,114,116,1405,20]),
  (scl [-16,-44,-81,105,103,-227,-228],[1343,1099,1367,1271,47,1084,21,525]),
  (scl [-46,-50,231,225,44],[205,933,760,759,479,568,569,6,12,228]),
  (scl [-50,231,232,225,16,44],[205,254,255,759,760,933,1412,13,401,734,12,228,388,6]),
  (scl [13,41,45,-51,231,225,44],[571,1383,1384,12]),
  (scl [-49,-105,-51,231,229,225,16,44],[1260,1083,571,1120,401,1152,1231,734,1084,1414,228,485,504,363,570,518,535,12,10,567]),
  (scl [-42,49,48,232],[419,763,13]),
  (scl [-45,49,-81,-51,236,232],[295,253,569,918,381,927,13,426,1019,17]),
  (scl [41,45,42,-51,231,225,44],[571,1414,12,228])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-226,44,-227,-228],[1343,205,1083,77,83,24,73,74,76,80,75,81,1367,1413,14,253,267,275,1172,1234,951,18,1099,21,1415,1416,1417,1418,361,413,423,478,566,568,1225,743,1016,13,6,237,1018,224,512,518,535,1297,11,482,10,219]),
  (scl [-30,38,36,230,35,34,39],[217,1092,416,11]),
  (scl [-27,38,36,230,35,34,39],[392,565,1038,11]),
  (scl [-47,28,240,237,234,233,230,229,-16,-41],[1083,1261,743,1225,566,423,413,361,254,258,932,14,275,1172,1234,1018,18,1297,1257,1099,466,468,21,379,1300,531,659,868,1310,1061,1420,1421,10,1127,1128,1304,1353,443,452,15,463]),
  (scl [-41,49,44,-227,-228],[1343,1419,230,362,568,7,1367,848,37,38,40,41,42,45,47,1084,1422,13,253,255,14]),
  (scl [-50,232,231,41,49,226,44],[254,255,288,759,760,13,250,569,7,12,216]),
  (scl [-225,49,44,-227,-228],[1343,1423,1419,39,40,41,44,45,1424,14,253,267,275,571,1365,1416,18,1417,12,216,404,7]),
  (scl [232,-51,16,49,226],[253,1365,7,400,673,13]),
  (scl [-18,-81,231,236,-51,225,41,44],[295,283,287,1026,1418,918,381,927,17]),
  (scl [-45,34,-13,-17,-81,230,236,-51],[440,512,224,712,415,286,295,951,325,918,381,927,11,17,511,519]),
  (scl [25,31,28,24,23,30,26,27,-17,229],[1083,515,10]),
  (scl [-51,49,44,-227,-228],[1343,205,1425,1367,1423,1419,267,275,1172,1234,951,1426,132,133,135,111,118,121,130,18,1099,295,21,1427,7,236,246,712,1091,1143,286,347,6,415,224,357,512,1166,653,336,518,1141,535,440,1428,510,1297,11,482,227,341,342,343,726,344,1429,1137,545,546,17,592,651,15]),
  (scl [-232,49,44,-227,-228],[1343,205,1430,1425,1367,1423,1419,129,133,135,118,121,14,288,1118,293,759,760,1301,933,1008,1009,1341,7,18,235,236,1099,12,6,21,325,224,512,336,525,440,511,11]),
  (scl [-229,49,44,-227,-228],[1343,1431,1430,1425,1367,110,112,1413,14]),
  (scl [-43,46,232,49],[223,408,13]),
  (scl [-42,-13,232,49],[579,1416]),
  (scl [61,56,75,57,76,58,-127,74,59,54,77,234,236,-13,-17],[334,653,1166,357,546,17,304,590,15]),
  (scl [-81,58,69,-127,-47,-45,240,235,234,236,-13,-17],[426,376,484,618,918,509,724,1099,295,1140,346,347,259,381,525,602,21,1435,319,1138,654,16]),
  (scl [-47,-45,240,239,237,235,234,230,236,34,-13,-17],[1260,376,484,618,918,758,325,440,512,224,258,421,426,1177,11,1124,1087,511,729,1113,1436,18,586,797,784,785,591,1435,596,597,1188,663,1187,20,17,1122]),
  (scl [81,-24,66,74,75,-35,77,70,237,235,236,-13,-17],[1297,729,485,1084,797,766,509,724,18,599,600,619,682,16,17,371]),
  (scl [-24,66,74,75,-35,77,70,240,237,235,236,-13,-17],[797,485,1028,1084,1255,1438,1140,525,21]),
  (scl [231,-17,49,44,-227,-228],[205,1343,1431,1425,246,236,6,1434,250,1433,336,440,1304,235,1432,1430,1367,1423,1413,14,138,119,136,137,139,140,141,12,1096,1126,324,376,514,918,1029,1437,13,601,695,897,914,1439,482,1429]),
  (scl [-17,49,44,-227,-228],[1343,1431,1430,250,1440,122,14,254,255,13]),
  (scl [-78,98,-23,58,55,-13,-45,239,234,-18],[1260,618,653,1166,357,287,1124,333,1142,1213,1214,670,671,15,483,1209,1212,1210,1211,20]),
  (scl [-76,237],[295,586,682,18]),
  (scl [-13,-78,-45,239,234,-48,-18,229],[1083,1029,514,1126,405,1084,1237,695,601,334,485,390,395,661,10,588,1442]),
  (scl [49,44,-227,-228],[1343,205,1260,1419,1423,1425,1367,1430,1431,1432,1441,7,283,287,288,364,400,404,673,1026,1124,14,13,1433,138,119,122,136,139,140,695,900,1027,12,325,1443,17,1213,1444,6,367,373,477,1013,1005,11,1087,1336,1270,1335,1337,1338,1339,20]),
  (scl [75,-42,-17,76,236,-49],[912,433,427,725,17])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-233,44,-227,-228],[1343,205,1083,1260,1445,1120,1084,1359,1356,1231,409,1152,401,1419,138,112,122,41,137,139,140,141,1367,1443,734,1382,7,235,236,246,724,515,12,6,264,513,1161,721,912,509,504,485,1124,1089,436,10,537,1446,1101,284,534,940,545,21,319,596,1220,547,1165,16,20,1191]),
  (scl [-235,237,231,-17,233,-227,-228],[1343,145,113,131,43,1366]),
  (scl [-239,237,231,-17,233,-227,-228],[1343,151,116,134,46,1366]),
  (scl [-13,239,235,-81,-51,-42,-17,-75,-49,44],[1260,208,1125,264,724,940,284,1105,1101,1359,1356,509,504,545,436,335,680,319,483,542,547,1165,16,20,1139]),
  (scl [38,229,230,34,23,-42,-17,36,-49],[1260,721,513,415,1120,1084,727,1231,1152,1297,1420,1429]),
  (scl [-72,-38,234,57,-51,-17,56,-49],[1087,1135,1115,1113,858,718,1117,318,1229,1241,338,15]),
  (scl [-71,-38,234,57,-51,-17,-75,-49],[1087,1135,1115,1113,858,718,379,317,322,1062,1354,338,15]),
  (scl [-38,234,235,57,-51,66,-17,-75,-49],[724,940,379,284,1087,718,729,858,1113,1115,1135,1136,1452,1453,16,531,1162,702,1061,1355,338,15]),
  (scl [237,231,-17,-75,44,-227,-228],[1343,1447,230,235,1445,409,401,12,760,14,267,264,797,942,18,347,1448,1449,1450,441,1414,1304,436,38,42,1454,37,1451]),
  (scl [231,-17,-75,44,-227,-228],[1343,205,1445,230,884,246,236,235,1447,409,401,12,760,14,1455,149,115,45,6,1415,504,545,1368,436,494]),
  (scl [-17,-75,44,-227,-228],[1260,1343,205,1083,1447,1445,1120,1084,1231,1152,236,246,515,1456,127,110,39,6,504,485,1089,323,326,10,536,358,534,21,1341,535,14]),
  (scl [-34,229,-18,-49],[1260,1083,1120,1084,1231,1152,323,326,1334,391,393,1150,10]),
  (scl [225,17,44,-227,-228],[1260,1343,205,1447,1445,1120,1084,1419,1367,734,7,288,364,1382,14,126,127,110,267,275,1172,1234,18,1099,21,1458,504,6,387,474]),
  (scl [17,44,-227,-228],[1343,1447,1445,1419,1459,37,38,39,42,43,45,47,46,1401,14,267,275,1172,1234,18,1099,21,1404,734,7,1382]),
  (scl [-225,-42,44,-227,-228],[1343,1460,1457,1445,44,45,1446,1443]),
  (scl [237,231,229,44,-227,-228],[205,1343,1460,236,246,230,235,1445,409,401,12,1461,6,1457,1447,1443,1364,1446,147]),
  (scl [231,229,44,-227,-228],[205,1083,1343,1260,1445,1460,230,884,1457,1152,515,246,236,235,1447,1120,1084,1359,1356,1231,409,401,12,513,721,760,912,14,1124,1125,1461,6,1415,357,1166,653,502,504,485,501,334,1089,436,10,1170,1462,149,143,146,148,1368,1446,444,1156,1168,1169,558,15,483,532,1167,20]),
  (scl [-231,44,-227,-228],[1343,205,1460,1457,246,236,1447,1445,433,427,125,126,39,1443,6,1446,504,712,14,1118,293,18,764,328,17,546]),
  (scl [44,-227,-228],[1343,1445,401,409,427,433,1460,230,235,1457,1464,12,1463,912,725,114,115,17,1443]),
  (scl [-236,237,231,-17,-227,-228],[1343,147,114,132,138,44,1366]),
  (scl [-50,229,75,236,237,-49,-17,-44],[1083,1443,433,427,1236,1010,1240,515,860,1153,394,1133,1118,293,1134,18,10,1130,1304,440,441,764,546,17]),
  (scl [74,-23,-13,239,75,236,237,-49,-17,-44],[1260,504,1244,436,481,1443,1446,735,1359,1356,433,427,1124,17,546,491,493,490,492,641,486,3,636,1012,18,1192,1194,1193,20]),
  (scl [229,75,236,237,-49,-17,-227,-228],[1343,205,1083,1443,1446,712,1465,1236,1010,1240,515,246,236,860,1153,394,1133,1467,14,41,140,6,504,323,10,1468,587,764,1082,18]),
  (scl [75,237,231,-49,-17,-227,-228],[1343,205,1466,1443,409,246,236,230,1465,662,207,1446,712,1469,112,117,37,14,6,504,1363,436]),
  (scl [-229,237,231,-49,-17,-227,-228],[1343,205,409,1465,1236,1010,246,236,230,662,207,112,117,37,6,504,436,1363,481,14,1379,337]),
  (scl [-13,239,233,229,-75,237,231,-49,-17,-44],[1083,1260,1105,1101,1359,1356,1236,1010,1240,515,860,1153,394,1133,1374,504,784,323,436,797,10,481,1244,1195,337,18,14,1179,1178,20]),
  (scl [13,229,36,-49,-17,-227,-228],[205,1343,1465,1236,1010,246,236,860,1240,1153,394,389,368,1133,441,6,1304,436,38,1429,226,1421]),
  (scl [233,237,231,-49,-17,-227,-228],[1470,942,1471,1473,1465,1449,1472])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [237,231,-49,-17,-227,-228],[1083,1343,1260,1359,1356,1465,1236,1010,1240,515,860,1153,394,1133,1470,1101,1105,942,1471,1473,504,784,323,436,797,10,481,536,358,534,1244,1195,18,1179,1474,140,141,20,21,495]),
  (scl [-105,-23,-13,233,-44],[1239,535,14]),
  (scl [74,77,75,76,73,-17,-50,-13,236],[17,676,546]),
  (scl [-159,126,-50,-141,-13,243],[238,640,1197,581,582,583,23]),
  (scl [104,-23,-13,226,225,236,235,234,233,232,243,240,-44],[1304,481,1476,1128,653,1166,357,1367,365,327,1368,14,254,255,288,1301,933,1198,7,21,1361,724,1129,1170,345,1180,1157,358,13,334,433,1477,285,1218,789,1478,1173,1162,490,483,547,16,318,611,15]),
  (scl [-23,-13,226,225,236,235,234,233,232,243,240,-44],[1304,481,1479,498,798,800,801,14,238,1197,1198,640,23]),
  (scl [-27,230,-44],[389,368,225,226,323,1421]),
  (scl [28,23,27,16,226,229,-44],[1083,860,1240,1153,394,1133,10,1429,1154,7]),
  (scl [-28,225,-44],[205,1240,1153,1133,1022,482,741,6]),
  (scl [76,75,59,61,-49,-51,-18,-14,-23,236,235,234,-44],[1304,473,433,1005,1026,287,17,928,370,375,1081,1407]),
  (scl [-57,-51,66,-14,235,-44],[1075,365,327,320,366,549,611,659,16]),
  (scl [63,60,59,61,-49,-51,-18,-14,-23,239,236,235,234,-44],[1260,396,1485,1359,1356,287,1125,1304,1005,588,1124,383,1146,369,1128,1127,1409,1484,1156,1169,20,15,1358]),
  (scl [-63,-49,-51,-18,-14,-37,236,235,-44],[396,287,330,1070,1408]),
  (scl [-14,-23,28,16,239,226,236,235,234,233,232,240,-44],[1260,1304,1128,1127,236,479,7,287,288,400,1005,383,1151,474,1124,14,13,588,1125,1368,1356,1359,444,480,1487,1409,1486,1484,1360,1156,20]),
  (scl [-237,-227,-228],[1343,205,1465,149,150,115,120,133,139,143,144,146,45,81,148,1367,1481,1483,1482,1480,1488,6,246,364,7]),
  (scl [-15,225,-227,-228],[1343,1083,1465,1483,1367,1489,1443,860,1240,1153,394,389,368,1133,246,364,933,935,936,1006,1017,1023,7,77,82,73,74,76,78,79,80,14,1481,253,267,275,951,13,18,939,374,11,219,938,1348,1344,1349,1352,1347,10,1302,488,1385,496,1391,435,833,1345,1346,19]),
  (scl [-51,-37,232,18,-14,-44],[479,253,890,13,1074,473]),
  (scl [18,-14,225,-227,-228],[1343,1083,1465,1292,1075,479,236,1483,1367,1489,1443,860,1240,1153,394,365,327,1133,7,77,73,74,76,78,79,80,1481,10,1127,1128,1304,1146,1491,14,254,255,1118,293,13,18,473,374,1132,1130,770,769,380,693,1395,1131,318,1199,16]),
  (scl [-226,-37,-18,225,-227,-228],[1343,205,1005,288,1490,1465,1483,1489,77,83,14,267,275,331,18,6,1099,474,1368]),
  (scl [-51,-23,-18,225,-227,-228],[205,1343,1260,1304,1493,1005,588,287,1124,1490,1465,1483,1367,1489,1443,267,275,331,1125,18,6,1099,398,474,1368,135,147,151,1426,1356,1359,1405,1067,20]),
  (scl [-14,240,232,-23,-18,28,237,-44],[1304,1005,673,400,1151,474,1014,1015,13,18,1099,1140,398,21,475]),
  (scl [-23,-18,225,-227,-228],[1343,205,1026,288,287,1490,1465,1483,1489,1443,1127,1128,1304,1005,383,642,1494,14,138,129,136,141,1495,6,357,1166,610,767,17,674,928,370,670,671,1214,483,15]),
  (scl [-37,-18,225,-227,-228],[1083,1343,205,1496,1465,1154,288,1490,1483,1489,860,1240,1153,394,1133,565,1005,10,112,117,14,267,275,331,18,6,1099,474,1368]),
  (scl [-233,23,29,28,-227,-228],[1343,1083,1465,860,1240,1153,394,1133,112,119,10,1481]),
  (scl [-18,225,-227,-228],[205,1083,1343,1490,1465,1483,1367,1489,1443,860,1240,1153,394,1133,287,288,362,1154,1496,1497,1498,14,387,6,570,10,110,111,73,1410,1426]),
  (scl [-51,23,225,-227,-228],[205,1083,1343,1465,1490,1499,1492,6,1095,1483,1367,1489,860,1240,1153,394,1133,570,10,110,111,73,1426,7,1475]),
  (scl [-229,-50,225,-227,-228],[1343,255,254,1499,1490,1367,1489,110,111,73,7,1361,1475,13]),
  (scl [23,225,-227,-228],[205,1083,1343,1465,1490,1499,1492,6,1095,1483,1367,860,1240,1153,394,389,368,1133,1498,1500,14,1008,1009,1501,10,323,1421,1134,74,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [226,225,-227,-228],[205,1343,1502,1304,1490,1499,1492,6,1367,1489,1465,7,440,336,1475,121,122,123,124,125,127,128,1480]),
  (scl [-50,231,232,240,-37,-13,16,237,45,40],[254,255,759,1363,568,734,13]),
  (scl [225,-227,-228],[205,1343,1489,1465,662,207,1367,1490,1499,1492,6,1502,1304,1503,77,83,76,75,1476,1504,14,498,1368]),
  (scl [-13,-23,16,240,233,232,231,237,-44],[1304,662,207,1476,1504,14,498,1368]),
  (scl [-51,-23,16,-227,-228],[1343,1260,1465,1489,1505,39,40,41,47,1506,1304,1221,1128,1127,46,24,44,43,42,37,1443,365,327,267,275,1426,18,427,433,1356,1359,1473,374,7,287,396,1005,383,1124,1125,1408,1405,588,20,1067,1069,1409,17,371,370,1407,322,702,703,1357,16]),
  (scl [-23,16,-227,-228],[1343,1505,24,47,41,40,39,1489,1465,1304,1506,1507,14,254,255,288,7,250,441,13]),
  (scl [16,-227,-228],[1343,1260,1465,1505,38,1481,24,41,40,37,1508,1482,1084,1120,233,1426,7,14,288]),
  (scl [-50,-227,-228],[1509,1489,1465,1118,293,1301,1341,18,1411]),
  (scl [-227,-228],[1343,1465,1489,1505,41,1509,1261,1271,1084,1510,14,267,275,297,18]),
  (scl [-44,-16,-228],[206,1343,1367,1511,8,1176,1104,247,735,1271,252,1084,14,595,1226,68,21]),
  (scl [-102,-49,237,-20],[688,1103,719,18,1173,736]),
  (scl [-233,-16,-228],[206,1343,1511,8,1512,737,261,1367,690,688,1176,442,1104,65,67,68,13,1513,21,1102,1140,18]),
  (scl [-16,-228],[206,1343,1083,1511,8,211,1381,690,688,1176,442,1104,247,216,1367,1512,737,848,261,1084,1514,14,275,571,951,1368,750,71,64,62,63,66,70,12,18,13,361,413,423,566,1225,743,744,749,468,736,466,1232,1233,746,1403,1421,1297,379,937,533,733,745,747,748,339,340,443,10,1106,1400,462,710,496,1235,23,1174,650]),
  (scl [-225,-51,-228],[206,1343,1511,8,211,909,1084,1176,1104,1368,1515,410,36,71,64,62,66,7,1426,230,235,1091,1374,1373,1482,441,1304]),
  (scl [-51,-228],[206,1343,205,1515,1511,8,690,1176,442,411,410,1104,211,253,909,1368,1084,1516,1379,7,104,106,13,401,734,1380,6,1414,740]),
  (scl [-240,225,-228],[206,1343,205,1511,8,247,1517,14,1515,690,689,688,442,411,410,197,199,187,193,196,108,1443,7,236,6,1374,13,695,914,1027,601,797,766,675,18,17,713,546,1184,1185,1181,1183,609,580,4]),
  (scl [-127,240,-20],[1176,1104,595,1226,21]),
  (scl [-13,-48,127,-20],[601,675]),
  (scl [49,232,225,-228],[206,205,1343,1511,8,1518,1519,247,1517,14,1515,690,442,411,410,1433,13,1520,6,236,388,478,691,1004,7,735,103,12]),
  (scl [237,-49,240,-20],[688,1176,1104,1513,21,1102,1140,18]),
  (scl [-49,225,-228],[206,1343,205,1511,8,1518,1519,1084,247,1517,14,1515,1176,411,410,1104,1152,1231,734,1233,1522,186,192,107,7,235,236,1373,6,1133,1153,556,735,504,1429,1161,436,21,537]),
  (scl [225,-228],[206,1343,205,1511,8,247,1517,14,1515,688,1176,411,410,1104,1518,1523,1521,105,195,7,236,6,1370,21,1102,1140,18]),
  (scl [-228],[206,1343,1511,8,247,1104,410,442,1176,688,690,1515,1517,14,1524,35,65,67,68,7,1522,13,914,797,18,1140,713,21,1224]),
  (scl [21],[1525,9]),
  (scl [-15],[1526,209]),
  (scl [-18],[1526,210]),
  (scl [-20],[1526,211]),
  (scl [-50],[1526,238])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-98],[1526,1186]),
  (scl [-79],[1526,778]),
  (scl [-119],[1526,1258]),
  (scl [227],[1529,206,8]),
  (scl [-45,-17,49,232],[1526,250,418,949,13]),
  (scl [-59,118,-47,-23,-44,-17,242],[1526,1533,1312,1313,1314,22]),
  (scl [-62,-47,-23,-44,-17,239],[1526,1260,1531,1265,841,426,1124,1262,946,947,20]),
  (scl [-55,96,-34,99,94,-17,239],[1526,1260,1531,841,1250,1251,20]),
  (scl [-63,68,67,-41,-47,-16,235],[1526,453,856,1261,318,612,751,1061,16]),
  (scl [-53,27,26,31,25,-16,28,229],[1083,1108,1111,443,722,10,1304]),
  (scl [24,23,27,26,31,25,34,36,35,39,-16,28,230,229],[1083,1087,837,1420,10]),
  (scl [-57,-75,27,26,31,25,65,34,36,35,39,-16,28,230,229,235],[940,284,856,1261,1222,1541,470,1297,1399,729]),
  (scl [-62,-75,-41,25,65,34,36,35,39,-16,28,230,229,235],[1526,940,284,859,1225,413,856,1261,868,869,1277,1541,1297,729,976,16]),
  (scl [-52,27,26,31,25,34,36,35,39,-16,28,230,229],[1127,1135,1541]),
  (scl [-58,27,26,31,25,-16,28,229],[1083,1107,1109,1113,1128,10]),
  (scl [-59,-75,-47,-16,230],[1526,450,932,421,420,1261,454,463,858,452,11]),
  (scl [61,59,58,52,62,57,53,63,56,55,60,-47,-16,234],[1526,447,15]),
  (scl [42,47,44,-16,231,49,232],[1526,469,216,261,13,569,762,12]),
  (scl [-61,-78,-23,-41,65,-16,-80,242,235],[1526,1533,786,371,624,289,856,1261,1353,1280,16,1281,1282,1283,22]),
  (scl [-63,-78,-23,-41,-47,-16,235],[1526,786,1288,1539]),
  (scl [-78,52,-23,58,53,-41,-47,-16,-80,242,235,234],[1526,1261,1304,452,463,453,289,856,371,1278,372,1214,786,1002,1549,1550,1547,549,659,1286,16]),
  (scl [-16,-80,76,231,230,229,242,236,235,234,49,232],[1083,1526,1533,471,1084,952,1269,216,1086,1261,856,863,289,852,1268,470,1298,1087,1416,1548,223,420,421,426,450,453,861,428,429,12,1421,413,1225,1540,1545,10,1544,1304,624,452,463,1551,17,284,379,940,1287,1279,1542,1543,1539,1547,1284,1353,16,1281,1282,1283,22]),
  (scl [-127,226,237,49,232],[1526,1532,842,471,1426,18,1261,297]),
  (scl [-48,-16,-81],[1526,1086,1298,1100]),
  (scl [-16,-81,28,231,230,229,235,234,49,232],[1526,216,1271,1554,1416,1548,223,418,420,421,932,450,453,861,12,413,1225,859,468,467,466,1544,1540,1545,284,379,940,1542,1543,1546,1539,1547,1272,1541,470,1275,1273]),
  (scl [-59,-47,-23,-44,-17,242],[1304,1536,1308,799]),
  (scl [-44,-17,-81,28,230,229,242,239,235,234,49,232],[1526,347,346,724,250,1133,327,365,394,1153,1240,860,1481,950,374,1429,13,1127,1128,1304,1129,1170,1223,1537,426,1315,1262,1265,440,1124,788,752,1538,1556,15,317,318,1061,16]),
  (scl [-81,28,231,230,229,226,242,239,235,234,49,232],[1528,1555,7,230,235,250,1535,1433,1557,12,714,1416])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-233,-225,49,232],[1534,1343,1532,1528,1083,1526,1533,55,56,57,58,59,60,28,48,49,51,1443,1553,1084,1558,18,1269,1552,7,230,235,250,1535,797,516,1433,264,656,776,785,914,12,13,1133,394,1153,860,1481,612,10,1127,1128,1304,1129,1223,1537,1147,624,1312,1556,440,15,1248,1249,22]),
  (scl [-37,-61,-44,-46,-51],[1526,1085,1084,953,956,954,958,959,1299,1]),
  (scl [-32,242,-51],[1526,1533,1085,1084,448,458,459,1266,22]),
  (scl [37,-44,32,230,35,39,34,-51],[1526,368,951,1304,11,1319]),
  (scl [-54,-23,-51],[1526,1085,1084,1263,1310,1106,1123]),
  (scl [74,78,75,76,236,73,-51],[1526,1085,1084,1125,17,1119]),
  (scl [-59,61,-33,-23,-44,242,-51],[1533,1526,1303,1317,1318,1316,1299,22,1290,1291]),
  (scl [-44,-74,-81,235,234,230,242,-46,-51],[1526,1561,1020,941,907,1085,1084,327,365,374,1562,339,340,955,434,957,1560,1563,1264,1217,1289,961,962,1245,1254,1565,960,15,320,526,611,756,16]),
  (scl [-53,-37,70,72,65,68,-40,66,67,243,235,-51],[1526,1085,955,1084,892,908,431,919,16,1293,925,1294,1295,23]),
  (scl [-226,-46,42,-51,-225],[1534,1343,1532,1526,1020,941,907,569,568,457,1085,1084,951,571,275,33,25,29,30,31,26,32,34,1443,18,455,456,1561,1564,1566,285,789,12,384,422,431,908,892,913,967,969,970,11,339,340,955,963,964,965,966,968,971,1563,1217,1567,15,1296,16,1293,925,1305,1306,23]),
  (scl [-225,49,232],[1526,1343,1534,1530,1559,14,253,951,1085,1416,1084,1267,13,907,941,1020,1568,1553,1426,61,50,449,1155,1561,452,11]),
  (scl [-61,-74,-81,235,-13,-46,-127],[1526,789,285,517,729,509,810,815,507,808,811,16]),
  (scl [-72,61,60,63,56,55,234,59,-13,-127],[593,653,1166,357,611,812,15]),
  (scl [-71,61,60,63,56,55,234,59,58,52,62,53,-46,-51],[1526,1085,1084,526,818,15]),
  (scl [-65,61,60,63,56,55,234,59,58,52,62,53,-127],[1526,813,756,15]),
  (scl [-68,61,60,63,56,55,234,59,-13,-127],[1526,593,653,1166,357,320,814,15]),
  (scl [-51,49,232],[1527,205,1534,1343,1532,1526,1569,1367,253,275,1085,827,1426,1416,1084,1483,1267,13,457,479,568,569,6,1418,357,509,1166,653,517,593,483,88,89,90,91,729,1443,18,455,456,334,1564,285,789,307,560,803,1570,1571,1572,1573,1574,16,659,809,15]),
  (scl [-70,59,55,60,56,61,58,-13,234],[653,1166,357,659,809,1061,15]),
  (scl [-54,70,68,66,67,69,-37,64,-46,235],[430,813,818,16]),
  (scl [-63,70,68,66,67,69,64,235],[317,318,728,16]),
  (scl [-74,61,-23,-44,-37,-13,-46,235,234],[1526,365,481,339,653,1166,509,357,208,285,789,805,307,1218,803,334,483,1576,1577,1578,15,611,672,802,16]),
  (scl [-57,70,-44,-37,-13,-46,235],[1526,365,481,509,310,320,549,611,672,802,16]),
  (scl [-75,63,54,56,57,61,-141,58,-13,-46,237,234],[1532,1526,653,1166,357,455,905,18,483,613,804,15]),
  (scl [-60,75,74,-23,-13,73,76,236],[308,1142,17]),
  (scl [-142,-23,-44,-37,-13,242],[1526,1533,481,1204,578,486,637,639,22]),
  (scl [-54,67,66,70,69,-37,64,-46,235],[1526,432,1577]),
  (scl [63,54,56,57,74,61,59,-23,-141,58,-13,-46,237,236,234],[653,1166,357,457,1443,1581,334,1582,15]),
  (scl [67,66,56,57,70,74,61,59,-23,69,-141,-37,-13,-46,237,236,235,234],[1526,339,509,1584,1585,777,1578])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-67,56,57,74,61,59,58,-13,73,76,236,234],[1526,653,1166,357,284,315,781,816,15,332,333,17]),
  (scl [56,70,61,59,-23,-44,-37,-13,-46,237,236,235,234],[1526,1580,1579,365,481,339,653,1166,357,457,1443,1587,1586,656,776,817,772,15]),
  (scl [-56,74,-23,-13,73,76,236],[379,594,1214,17]),
  (scl [61,59,-23,-44,-37,-13,-46,237,236,235,234],[1526,339,457,1443,1579,1589,1588,531,1274,1576]),
  (scl [-46,242,237,236,235,234,231,230,229,127,225],[1527,205,1526,1083,1084,479,568,569,762,763,907,941,1020,6,1259,224,228,512,511,485,575,11,12,1420,1421,219,397,906,10,1583,483,1590,491]),
  (scl [-70,56,61,59,58,-23,-13,234],[1526,531,1274,1576]),
  (scl [-78,60,55,56,61,59,54,-37,-44,-13,234],[339,653,1166,357,928,671,15]),
  (scl [60,55,61,59,-47,-23,-37,-44,-13,76,236,235,234],[1526,339,428,426,1589,1592,806,429,807,481,365,653,1166,509,357,1593,17,284,940,784,1578,15,611,1208,16]),
  (scl [-60,96,99,94,-23,-44,-13,239],[1526,1260,1531,841,1242,1243,20]),
  (scl [-44,-13,-226,49,232],[1343,1534,1530,1083,1526,1260,1531,1575,842,1084,485,511,336,512,224,1569,14,84,85,87,97,98,99,100,102,1591,1443,101,389,394,1153,1240,860,1481,572,573,1095,601,11,10,13,481,1583,426,1262,1265,483,491,1124,841,1595,1594,644,645,20]),
  (scl [-47,44,42,-13,43,231],[1526,228,418,222,12]),
  (scl [-13,-226,49,232],[1343,1534,1530,1526,1569,1575,842,14,84,85,87,97,98,99,100,102,1591,1433,228,1434,1596,1597,13,601,417,743,12]),
  (scl [-48,44,-14,43,231],[1526,478,388,1003,1004,12]),
  (scl [44,-226,49,232],[1343,1534,1530,205,1527,1526,1569,1598,6,478,388,1575,842,14,84,85,87,97,98,99,100,102,1591,1433,1599,1416,13,12,418]),
  (scl [-62,-78,-47,-23,-44,-14,235],[1526,786,371,365,327,1075,322,1325,1326,1333,16]),
  (scl [-78,56,60,55,61,59,-47,-23,-37,-44,-14,235,234],[1526,1146,340,339,365,327,1075,369,371,928,786,1601,15,549,659,1147,1331,16]),
  (scl [56,60,55,61,59,-47,-23,-37,-44,-14,76,236,235,234],[1526,429,428,426,1146,340,339,365,327,369,1602,17,284,940,997,987,15,612,1061,1578]),
  (scl [-56,77,73,74,-23,76,236],[379,1214,17]),
  (scl [-60,77,73,74,-23,-14,76,236],[1526,1142,981,17]),
  (scl [-55,-47,-23,-37,-44,-14,76,236,235],[1526,429,428,426,365,327,1075,446,656,657,1274,986,1332,16,17,371]),
  (scl [-61,-47,-23,-44,-14,237],[1526,1532,1327,1328,18]),
  (scl [-226,49,232],[1530,1534,1343,1527,205,1083,1526,1532,1575,842,1084,14,1569,84,85,87,97,98,99,100,102,1443,1591,1598,6,367,373,477,1000,1256,1600,1133,368,389,394,1153,860,1481,1292,573,889,11,10,13,426,428,429,1604,1605,1606,1607,1603,1329,1330,18]),
  (scl [-44,38,34,32,33,226,28,-233,16],[1528,1526,1534,1343,7,440,1304,389,572,573,862,11,1482,152]),
  (scl [35,49,232],[1528,205,1527,1343,1534,1530,1526,1575,14,1569,1367,1608,7,236,6,1434,230,1535,1361,1433,235,842,1084,224,512,336,511,1609,12,161,440,601,13,420,932,11]),
  (scl [49,232],[1526,1532,1343,1534,205,1527,1528,1530,1569,1367,1575,14,842,1084,1608,7,1361,230,235,236,1535,1433,6,224,512,336,1434,511,1609,12,167,168,1443,1610,615,754,766,1256,610,767,797,516,17,18,1275,546,1273]),
  (scl [-81,70,68,-61,235,-17,-34,-13],[1526,436,547,782,319,660,509,788,792,16]),
  (scl [-61,-23,237,235,242,44,-17,-34,-13],[1532,1526,1533,1201,578,544,655,483,542,1612,18,624,797,1248,1249,22]),
  (scl [44,-17,-13,-49],[1530,1260,1534,1343,1526,1532,504,1089,501,212,734,1120,1084,485,502,653,1166,509,357,228,1085,14,838,1124,904,903,424,1359,1356,1231,433,427,409,1152,401,12,153,167,170,165,166,168,169,1429,1443,1538,1170,1604,1613,546,17,284,940,784,1200,780,797,483,18,347,15,1144,1578])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-23,-81,61,-17,-13,-49],[1530,1526,1529,1260,1531,1534,1343,1533,504,436,641,483,542,752,788,347,346,1614,374,481,1247,1204,365,501,578,502,653,1166,509,357,1120,1084,1085,14,838,1124,1356,841,1359,1170,1179,20,184,178,180,1578,15,1205,1206,22]),
  (scl [-81,61,-17,-13,-49],[1530,1529,1083,1534,1343,1260,1531,1526,504,436,1614,481,1247,1089,501,1152,515,1120,1084,485,502,653,1166,357,1085,14,838,1124,1356,841,904,903,1359,1231,295,641,374,347,788,752,483,1615,10,157,155,156,159,1408,1538,20,15,1246]),
  (scl [-229,81,78,-141,-13,-49],[1260,1526,1530,1534,1343,1532,504,1120,1084,1085,14,838,433,427,157,158,1443,18,17,768]),
  (scl [76,236,-23,61,-17,-13,-49],[1260,1530,1526,1532,1534,1343,1201,1170,1616,546,504,436,1614,481,1120,1084,1085,14,838,1124,1359,1356,433,427,17,1196,1309,18,183,177,179,1538,1594]),
  (scl [-76,100,-49],[1526,1530,1260,1531,1534,1343,1120,1084,1085,14,838,1124,1356,841,1359,1156,1443,20,183]),
  (scl [61,226,-13,-49],[1260,1530,1528,1534,1343,1532,1526,504,212,7,436,1614,481,1247,1619,501,502,653,1166,357,1120,1084,1085,14,903,546,1616,1617,1482,1170,1201,1618,181,182,176,18,1556,830,613,649,797,559,310,15]),
  (scl [226,-13,-49],[1530,1260,1528,1533,1526,1534,1343,1083,578,1120,1084,485,504,212,1085,14,904,903,1231,1152,7,515,1202,1089,436,1614,481,1204,1620,491,1173,715,1175,1203,717,1163,1164,799,3,22,636,160,10]),
  (scl [-13,-49],[1530,1534,1343,1083,1260,1531,1526,1120,1084,1085,14,838,1124,1356,841,904,903,424,1359,1231,433,427,409,1152,401,212,228,357,509,1166,653,502,504,485,734,660,1621,84,87,97,98,99,100,101,102,12,1443,365,394,1095,10,1128,1304,1244,1583,1595,1604,20,483,491,1207,1576,1593,17,284,940,784,779,16,1408,611,15]),
  (scl [-75,-44,61,-23,-49],[1528,1343,1260,1530,1534,205,1527,1532,1526,1304,1622,1120,1084,1085,14,441,1271,7,28,6,473,99,100,1443,433,838,427,1605,1146,369,1604,98,97,1128,1127,284,986,980,978,18,380,1324,15,999,1408]),
  (scl [-57,-161,-14,237],[1532,380,979,18]),
  (scl [-55,70,68,72,-161,-14,237,235,69,64,-23,-49],[1532,1526,1075,1304,656,998,693,16,18,1320]),
  (scl [-59,-161,237,-44,-23],[1526,1532,1324,1322,18]),
  (scl [-44,61,-23,-49],[1260,1530,1528,1534,1343,1527,205,1526,1622,1304,441,1128,1127,1120,1084,1085,14,838,433,427,327,365,1271,7,97,98,99,100,28,1443,6,1604,369,1146,1605,473,1623,17,371,928,786,1081,1624,1626,15,1274,1625]),
  (scl [-14,44,17,-49],[1260,1526,1530,1528,1534,1343,1120,1084,1085,14,424,409,401,229,388,478,7,12,87]),
  (scl [-55,76,-225,-23,-49],[1343,1260,1530,1534,1528,1526,1622,1304,441,1120,1084,1085,14,28,7,57,838,433,427,643,1287,1098,17]),
  (scl [-75,234,59,76,61,-23,-49],[1528,205,1527,1343,1534,1260,1530,1526,433,838,427,1120,1084,1085,14,1622,1304,441,1627,1628,6,57,1604,1629,48,903,1152,1231,904,28,7,1540,445,884,469,460,49,56,1128,1127,901,425,727,284,940,1279,1542,1543,1539,1547]),
  (scl [234,59,237,61,-23,-49],[1528,205,1527,1343,1534,1260,1526,1530,1532,1443,1120,1084,1085,14,1622,1304,441,1627,1628,6,48,903,1152,1231,904,28,7,1540,884,469,60,57,56,1128,1127,838,433,427,1630,17,468,1551,18]),
  (scl [61,-23,-49],[1260,1526,1530,1527,205,1528,1534,1343,1622,1304,441,1120,1084,1085,14,1627,1628,6,28,7,1261,452,55,463,1631,58]),
  (scl [14,225,13],[205,1527,6]),
  (scl [226,16,17],[1528,7]),
  (scl [23,30,229,27,25,31,26,28,24,29],[1083,10]),
  (scl [51,233],[1530,14]),
  (scl [80,81,237],[1532,18]),
  (scl [97,100,96,95,99,94,239],[1531,1260,20]),
  (scl [118,117,242,116,120],[1533,22]),
  (scl [-232,-226,-225],[1343,1534,27]),
  (scl [-226,-225,-233],[1343,1534,28]),
  (scl [-229,-225,-233],[1343,1534,48])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-230,-225,-233],[1343,1534,49]),
  (scl [-231,-225,-233],[1343,1534,51]),
  (scl [-232,-225,-233],[1343,1534,52]),
  (scl [-232,-225,-237],[1343,1534,53]),
  (scl [-232,-225,-239],[1343,1534,54]),
  (scl [-234,-225,-233],[1343,1534,55]),
  (scl [-235,-225,-233],[1343,1534,56]),
  (scl [-237,-225,-233],[1343,1534,58]),
  (scl [-242,-225,-233],[1343,1534,60]),
  (scl [-229,-226,-233],[1343,1534,84]),
  (scl [-231,-232,-226],[1343,1534,86]),
  (scl [-232,-226,-233],[1343,1534,92]),
  (scl [-232,-234,-226],[1343,1534,93]),
  (scl [-232,-235,-226],[1343,1534,94]),
  (scl [-232,-237,-226],[1343,1534,95]),
  (scl [-232,-242,-226],[1343,1534,96]),
  (scl [-226,-237,-233],[1343,1534,100]),
  (scl [-232,-229,-233],[1343,1534,154]),
  (scl [-230,-232,-233],[1343,1534,162]),
  (scl [-230,-237,-232],[1343,1534,163]),
  (scl [-232,-231,-233],[1343,1534,164]),
  (scl [-234,-237,-232],[1343,1534,171]),
  (scl [-235,-237,-232],[1343,1534,172]),
  (scl [-236,-232,-237],[1343,1534,173]),
  (scl [-236,-232,-239],[1343,1534,174]),
  (scl [-237,-232,-242],[1343,1534,175]),
  (scl [28,-51],[1526,1085]),
  (scl [-127,-49],[1260,1120])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-42,-39],[1526,412]),
  (scl [-42,-49],[1526,424]),
  (scl [-35,-49],[1526,425]),
  (scl [-60,-81,-41],[1526,467]),
  (scl [-41,47,-16],[1526,469]),
  (scl [-43,-39,-13],[1526,576]),
  (scl [-120,-13],[1526,578]),
  (scl [-61,-68,-127,-45,-13],[1526,755]),
  (scl [-67,-61,-45,-13],[1526,757]),
  (scl [-60,-66],[1526,776]),
  (scl [-63,-68,-13],[1526,777]),
  (scl [-60,-67,-13],[1526,781]),
  (scl [-54,-68,-127,-13],[1526,814]),
  (scl [-54,-67,-13],[1526,816]),
  (scl [-67,-41,-61,-13],[1526,820]),
  (scl [-68,-41,-127,-61,-13],[1526,821]),
  (scl [-72,-61,-127,-42,-13],[1526,823]),
  (scl [-65,-42],[1526,825]),
  (scl [-70,-42],[1526,826]),
  (scl [-142,-51],[1526,827]),
  (scl [51,-127],[1526,842]),
  (scl [-80,-29],[1526,1269]),
  (scl [-27,-44],[1526,862]),
  (scl [-16,44,-81,-23,-61],[1526,1272]),
  (scl [140,-61,-81,-29],[1526,1273]),
  (scl [-67,-80,-61,-41,-23],[1526,1280]),
  (scl [-120,-69,-61,-23,-16],[1526,1281]),
  (scl [-117,-69,-61,-23,-16],[1526,1282])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-116,-69,-61,-23,-16],[1526,1283]),
  (scl [-68,-41,-61,-23],[1526,1285]),
  (scl [-14,-45,-51],[1526,891]),
  (scl [-36,-49],[1526,901]),
  (scl [-27,-49],[1526,903]),
  (scl [-26,-49],[1526,904]),
  (scl [-161,-80,-61,-23],[1526,1321]),
  (scl [-161,-81,-61,-23],[1526,1323]),
  (scl [-16,-23,-49],[1632,1670,1084,1669,1636,1261,856,1367,1271,884,445,1353,1649,1650,1651,1694,1284,1700,1637,624,289,1696,16,1697,1698,1699,1639]),
  (scl [-23,-49],[1622,1670,1084,1669,1636,1304,441,1632,1707,1634,1659,1641,1633,1628,473,1705,1706,1637]),
  (scl [-14,16,-49],[1708,1670,1084,1669,1636,1704,1703,1231,1152,236,1311,1230,1628,1634,1133,1652,1635]),
  (scl [16,-49],[1708,1622,1670,1084,1669,1636,1703,1672,409,401,734,1709,1633,1641,1642,1644,1634,1482,235,12]),
  (scl [-49],[1670,1152,1231,727,1673,1703,1704,1702,1084,1669,1636,1708,1710,1367,884,445,460,1648,1649,1650,1642,1643,1675,1540,1545,1544,1541,1112,470,1275,1692,1637,468,466,1674,1695,284,379,940,1542,1543,1400,1539]),
  (scl [232],[1711,1611]),
  (scl [-16],[1712,1261,1367,1645,1646,1636,275,1669,1637,1084,297]),
  (scl [-225],[1712,1713,1645,1646,1647,1640,1636,1634,275,1669,286,1637,1084,1124,1125,521,522,524,523,1638]),
  (scl [237,-45,-17,-51],[1712,286,1125,1124,1669,1084,275,1443,1637,521,522,519,520,524,523,381,1638,1564,1667]),
  (scl [-71,242,-13,-51],[1677,1669,1084,1160,1158,1159,1639]),
  (scl [68,-17,-13,-51],[1711,1712,1669,1084,517,510,1715,1668,1716,1662,336,1666,1428,599,1665,1664,1690,483,542,482,1115,356,724,729,593,653,1166,509,357,1578,16,371,611,1117,319,329,679,15]),
  (scl [-17,-13,-51],[1712,1690,483,1669,1084,517,482,712,510,1715,1664,1717,1114,1116,783,1678,530,1574]),
  (scl [-68,-13,-51,44],[1713,1712,1714,1718,1634,1653,1655,1690,483,1669,1084,593,482,653,1166,357,320,1114,1681,783,1683,530,15,1678,824,1686,1418]),
  (scl [-41,-61,68,-13,-51],[1713,1712,1718,1634,1658,1716,1656,1669,1084,517,729,509,739,1685,822,819,16,1123,1106]),
  (scl [-42,-61,68,71,235,-13,-127],[517,729,509,264,1688,1689,1687,623,16]),
  (scl [-61,-13,-51,44],[1713,1712,1714,1719,1718,1634,1658,1716,275,1657,1637,1653,1656,1669,1084,517,729,482,509,1720,1721,1418,376,922,259,1679,1227,16]),
  (scl [-67,61,-13,-51],[1713,1712,1718,1634,1655,1690,483,1669,1084,593,653,1166,357,321,549,315,1682,1684,330,15]),
  (scl [56,60,55,61,68,-13,-51],[1713,1712,1723,1718,1634,1658,1716,1656,1655,1669,1084,517,729,1690,483,593,653,1166,509,357,1576,1123,1106,1578,1573,1571,16]),
  (scl [-56,67,68,71,235,69,64,-51],[730,731,785,329,16]),
  (scl [-60,67,68,71,235,69,-24,64],[531,598,1680,1117,16])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-13,-51,44],[1713,1712,1669,1084,509,482,517,729,1718,1634,1656,1658,1716,1719,1722,1723,1725,1726,1270,1724,679]),
  (scl [-51,44],[1712,1714,1713,1727,1383,1633,712,478,1701,1634,1414,1653]),
  (scl [-43,51],[1714,1711,1712,1713,1636,1654,1634,236,1633,336,440,1691,511,512,224,1661,360,574,1676,11]),
  (scl [-42,51],[1714,1711,1712,1713,1636,1654,1634,236,1633,336,440,1691,511,512,224,1661,414,415,1671,11]),
  (scl [44,23],[1712,1713,1714,1728,1636,1691,1660,1663,1654,1084,1634,230,235,236,1633,485,1729,1730,12,1096,1126,514,1029,324,1429]),
  (scl [23],[1714,1712,1713,1731,1693,1483,1669,1636,1660,1654,1482]),
  (scl [37],[1732,1304]),
  (scl [-17],[1733,1714,1711,236,440,1633,336]),
  (scl [226],[1734,1713,1634]),
  (scl [-233],[1735,1712,1654]),
  (scl [51],[1736,1636]),
  (scl [28],[1737,1669]),
  (scl [44],[1737,1728]),
  ([],[1738,1739,1714,1483])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23].flatten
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
end FLTrial.K9L0100
namespace FLTrial.K9L0100
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,3,4,5,6,8,9] [⟨127,-1⟩,⟨128,-1⟩,⟨129,-1⟩,⟨130,-1⟩,⟨131,-1⟩,⟨135,-1⟩,⟨134,-1⟩],
  .ray [0,2,3,4,6,7,8,9,10] [⟨141,-1⟩,⟨142,-2⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨155,-2⟩],
  .ray [0,2,3,4,6,7,8,9,11] [⟨141,-1⟩,⟨142,-2⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨175,-1⟩],
  .ray [0,2,4,5,7,8,9,10,11] [⟨127,-2⟩,⟨160,-1⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,2,3,4,5],
  .capacity [0,2,3,4,7],
  .capacity [0,2,3,4,8],
  .capacity [0,2,3,4,9],
  .capacity [0,2,3,4,10],
  .capacity [0,2,3,4,11],
  .capacity [0,2,3,4,12],
  .capacity [0,2,3,4,13],
  .capacity [0,2,3,4,14]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,2,3,4,19],
  .capacity [0,2,3,4,20],
  .capacity [0,2,3,5,10],
  .capacity [0,2,3,5,17],
  .capacity [0,2,4,5,6],
  .capacity [0,2,4,5,7],
  .capacity [0,2,4,5,8],
  .capacity [0,2,4,5,9],
  .capacity [0,2,4,5,10],
  .capacity [0,2,4,5,11],
  .capacity [0,2,4,5,12],
  .capacity [0,2,4,5,13],
  .capacity [0,2,4,5,14],
  .capacity [0,2,4,5,16],
  .capacity [0,2,4,5,17],
  .capacity [0,2,4,6,10]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,2,4,7,10],
  .capacity [0,2,4,7,14],
  .capacity [0,2,4,8,10],
  .capacity [0,2,4,9,10],
  .capacity [0,2,4,9,14],
  .capacity [0,2,4,9,16],
  .capacity [0,2,4,10,11],
  .capacity [0,2,4,10,12],
  .capacity [0,2,4,10,13],
  .capacity [0,2,4,10,14],
  .capacity [0,2,4,10,16],
  .capacity [0,2,4,10,19],
  .capacity [0,2,4,14,19],
  .capacity [0,2,5,6,17],
  .capacity [0,2,5,7,17],
  .capacity [0,2,5,8,17]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,2,5,9,10],
  .capacity [0,2,5,9,17],
  .capacity [0,2,5,10,14],
  .capacity [0,2,5,10,17],
  .capacity [0,2,5,10,20],
  .capacity [0,2,5,11,17],
  .capacity [0,2,5,14,17],
  .capacity [0,2,5,17,20],
  .capacity [0,3,4,5,6],
  .capacity [0,3,4,5,7],
  .capacity [0,3,4,5,8],
  .capacity [0,3,4,5,9],
  .capacity [0,3,4,5,10],
  .capacity [0,3,4,5,11],
  .capacity [0,3,4,5,12],
  .capacity [0,3,4,5,13]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,3,4,5,14],
  .capacity [0,3,4,5,15],
  .capacity [0,3,4,5,17],
  .capacity [0,3,4,6,10],
  .capacity [0,3,4,7,10],
  .capacity [0,3,4,8,9],
  .capacity [0,3,4,8,10],
  .capacity [0,3,4,8,11],
  .capacity [0,3,4,8,12],
  .capacity [0,3,4,8,13],
  .capacity [0,3,4,8,14],
  .capacity [0,3,4,9,10],
  .capacity [0,3,4,9,11],
  .capacity [0,3,4,9,12],
  .capacity [0,3,4,9,14],
  .capacity [0,3,4,9,19]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,3,4,10,11],
  .capacity [0,3,4,10,12],
  .capacity [0,3,4,10,13],
  .capacity [0,3,4,10,14],
  .capacity [0,3,4,10,16],
  .capacity [0,3,4,10,19],
  .capacity [0,3,5,8,10],
  .capacity [0,3,5,8,17],
  .capacity [0,3,5,9,10],
  .capacity [0,3,5,9,17],
  .capacity [0,3,5,10,14],
  .capacity [0,3,5,10,17],
  .capacity [0,3,5,10,20],
  .capacity [0,4,5,6,8],
  .capacity [0,4,5,6,9],
  .capacity [0,4,5,6,10]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [0,4,5,6,12],
  .capacity [0,4,5,6,13],
  .capacity [0,4,5,6,14],
  .capacity [0,4,5,6,16],
  .capacity [0,4,5,6,17],
  .capacity [0,4,5,7,9],
  .capacity [0,4,5,7,10],
  .capacity [0,4,5,7,14],
  .capacity [0,4,5,8,9],
  .capacity [0,4,5,8,10],
  .capacity [0,4,5,8,11],
  .capacity [0,4,5,8,12],
  .capacity [0,4,5,8,13],
  .capacity [0,4,5,8,14],
  .capacity [0,4,5,8,17],
  .capacity [0,4,5,8,20]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [0,4,5,9,10],
  .capacity [0,4,5,9,11],
  .capacity [0,4,5,9,12],
  .capacity [0,4,5,9,13],
  .capacity [0,4,5,9,14],
  .capacity [0,4,5,9,16],
  .capacity [0,4,5,9,17],
  .capacity [0,4,5,10,11],
  .capacity [0,4,5,10,12],
  .capacity [0,4,5,10,13],
  .capacity [0,4,5,10,14],
  .capacity [0,4,5,10,16],
  .capacity [0,4,5,10,17],
  .capacity [0,4,5,10,20],
  .capacity [0,4,5,11,14],
  .capacity [0,4,5,12,14]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [0,4,5,12,17],
  .capacity [0,4,5,13,14],
  .capacity [0,4,5,13,17],
  .capacity [0,4,5,14,16],
  .capacity [0,4,5,14,17],
  .capacity [0,4,5,14,20],
  .capacity [0,4,5,16,17],
  .capacity [0,4,6,7,10],
  .capacity [0,4,6,8,10],
  .capacity [0,4,6,9,10],
  .capacity [0,4,6,10,11],
  .capacity [0,4,6,10,12],
  .capacity [0,4,6,10,13],
  .capacity [0,4,6,10,14],
  .capacity [0,4,6,10,16],
  .capacity [0,4,6,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [0,4,7,8,10],
  .capacity [0,4,7,9,10],
  .capacity [0,4,7,9,14],
  .capacity [0,4,8,9,10],
  .capacity [0,4,8,10,11],
  .capacity [0,4,8,10,12],
  .capacity [0,4,8,10,13],
  .capacity [0,4,8,10,14],
  .capacity [0,4,8,10,16],
  .capacity [0,4,8,10,19],
  .capacity [0,4,9,11,14],
  .capacity [0,4,9,12,14],
  .capacity [0,4,9,13,14],
  .capacity [0,4,9,13,16],
  .capacity [0,4,9,14,19],
  .capacity [0,4,10,11,13]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [0,4,10,11,14],
  .capacity [0,4,10,11,16],
  .capacity [0,4,10,12,14],
  .capacity [0,4,10,12,16],
  .capacity [0,4,10,13,14],
  .capacity [0,4,10,13,19],
  .capacity [0,4,10,14,16],
  .capacity [0,4,10,16,19],
  .capacity [0,5,6,9,10],
  .capacity [0,5,6,10,14],
  .capacity [0,5,6,10,17],
  .capacity [0,5,6,14,17],
  .capacity [0,5,7,9,10],
  .capacity [0,5,7,9,17],
  .capacity [0,5,8,9,10],
  .capacity [0,5,8,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [0,5,8,10,17],
  .capacity [0,5,9,10,11],
  .capacity [0,5,9,10,14],
  .capacity [0,5,9,10,17],
  .capacity [0,5,10,13,17],
  .capacity [0,5,10,13,20],
  .capacity [0,5,10,14,17],
  .capacity [0,5,11,14,17],
  .capacity [0,5,13,14,17],
  .capacity [0,9,10,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [-1,7,-12,-19]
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

end FLTrial.K9L0100

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L0100_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0100_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0100_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L0100_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L0100.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L0100.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L0100 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 4 ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3⟩ := hb
  apply FLTrial.K9L0100.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,true), (12,false), (19,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9L0100_1 a h0).1 h))
  · exact (br_K9L0100_7 a h0).2 c1
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9L0100_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9L0100_19 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1_H4_R1.H4 := FLTrial.Step.S9_K9L0100
