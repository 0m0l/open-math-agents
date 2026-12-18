import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1_H3_R1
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
namespace FLTrial.K9RefinedL000000010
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
  scl [-186,-142,-185,-184,-183,-182,-206],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [242,116,117,118,119,120],
  scl [-223,-224,-225,-226,-228]
]
noncomputable def baseTableC1 : List Clause := [
  scl [-223,-224,-225,-227,-228],
  scl [-223,-224,-225,-228,-229],
  scl [-223,-224,-225,-228,-230],
  scl [-223,-224,-225,-228,-232],
  scl [-223,-224,-225,-228,-237],
  scl [-223,-224,-225,-228,-240],
  scl [-223,-224,-226,-227,-228],
  scl [-223,-224,-226,-228,-231],
  scl [-223,-224,-226,-228,-232],
  scl [-223,-224,-226,-228,-237],
  scl [-223,-224,-227,-228,-229],
  scl [-223,-224,-227,-228,-231],
  scl [-223,-224,-227,-228,-232],
  scl [-223,-224,-227,-228,-234],
  scl [-223,-224,-227,-228,-235],
  scl [-223,-224,-227,-228,-236],
  scl [-223,-224,-227,-228,-237],
  scl [-223,-224,-227,-228,-238],
  scl [-223,-224,-227,-228,-240],
  scl [-223,-224,-228,-229,-237]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-224,-228,-230,-232],
  scl [-223,-224,-228,-232,-237],
  scl [-223,-224,-228,-234,-237],
  scl [-223,-224,-228,-236,-237],
  scl [-223,-224,-228,-237,-239],
  scl [-223,-224,-228,-237,-240],
  scl [-223,-225,-226,-227,-228],
  scl [-223,-225,-226,-228,-229],
  scl [-223,-225,-226,-228,-230],
  scl [-223,-225,-226,-228,-231],
  scl [-223,-225,-226,-228,-232],
  scl [-223,-225,-226,-228,-234],
  scl [-223,-225,-226,-228,-235],
  scl [-223,-225,-226,-228,-236],
  scl [-223,-225,-226,-228,-237],
  scl [-223,-225,-227,-228,-229],
  scl [-223,-225,-227,-228,-230],
  scl [-223,-225,-227,-228,-231],
  scl [-223,-225,-227,-228,-232],
  scl [-223,-225,-227,-228,-234]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-225,-227,-228,-235],
  scl [-223,-225,-227,-228,-236],
  scl [-223,-225,-227,-228,-237],
  scl [-223,-225,-227,-228,-240],
  scl [-223,-225,-227,-228,-242],
  scl [-223,-225,-228,-229,-230],
  scl [-223,-225,-228,-229,-232],
  scl [-223,-225,-228,-230,-232],
  scl [-223,-225,-228,-230,-234],
  scl [-223,-225,-228,-230,-235],
  scl [-223,-225,-228,-230,-236],
  scl [-223,-225,-228,-230,-237],
  scl [-223,-225,-228,-232,-234],
  scl [-223,-225,-228,-232,-237],
  scl [-223,-225,-228,-232,-240],
  scl [-223,-226,-227,-228,-229],
  scl [-223,-226,-227,-228,-230],
  scl [-223,-226,-227,-228,-231],
  scl [-223,-226,-227,-228,-232],
  scl [-223,-226,-227,-228,-234]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-226,-227,-228,-235],
  scl [-223,-226,-227,-228,-236],
  scl [-223,-226,-227,-228,-237],
  scl [-223,-226,-227,-228,-240],
  scl [-223,-226,-228,-229,-231],
  scl [-223,-226,-228,-229,-232],
  scl [-223,-226,-228,-230,-231],
  scl [-223,-226,-228,-230,-232],
  scl [-223,-226,-228,-231,-232],
  scl [-223,-226,-228,-231,-234],
  scl [-223,-226,-228,-231,-235],
  scl [-223,-226,-228,-231,-237],
  scl [-223,-226,-228,-232,-234],
  scl [-223,-226,-228,-232,-235],
  scl [-223,-226,-228,-232,-236],
  scl [-223,-226,-228,-232,-237],
  scl [-223,-227,-228,-229,-230],
  scl [-223,-227,-228,-229,-231],
  scl [-223,-227,-228,-229,-236],
  scl [-223,-227,-228,-229,-237]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-227,-228,-230,-232],
  scl [-223,-227,-228,-231,-232],
  scl [-223,-227,-228,-231,-236],
  scl [-223,-227,-228,-231,-237],
  scl [-223,-227,-228,-232,-234],
  scl [-223,-227,-228,-232,-236],
  scl [-223,-227,-228,-232,-237],
  scl [-223,-227,-228,-234,-237],
  scl [-223,-227,-228,-235,-237],
  scl [-223,-227,-228,-236,-237],
  scl [-223,-227,-228,-237,-240],
  scl [-224,-225,-226,-227,-228],
  scl [-224,-225,-226,-228,-229],
  scl [-224,-225,-226,-228,-230],
  scl [-224,-225,-226,-228,-231],
  scl [-224,-225,-226,-228,-232],
  scl [-224,-225,-226,-228,-237],
  scl [-224,-225,-227,-228,-229],
  scl [-224,-225,-227,-228,-230],
  scl [-224,-225,-227,-228,-231]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-225,-227,-228,-232],
  scl [-224,-225,-227,-228,-234],
  scl [-224,-225,-227,-228,-235],
  scl [-224,-225,-227,-228,-236],
  scl [-224,-225,-227,-228,-237],
  scl [-224,-225,-227,-228,-240],
  scl [-224,-225,-228,-229,-230],
  scl [-224,-225,-228,-229,-232],
  scl [-224,-225,-228,-230,-232],
  scl [-224,-225,-228,-230,-237],
  scl [-224,-225,-228,-232,-240],
  scl [-224,-225,-228,-237,-240],
  scl [-224,-226,-227,-228,-229],
  scl [-224,-226,-227,-228,-230],
  scl [-224,-226,-227,-228,-231],
  scl [-224,-226,-227,-228,-232],
  scl [-224,-226,-227,-228,-234],
  scl [-224,-226,-227,-228,-235],
  scl [-224,-226,-227,-228,-236],
  scl [-224,-226,-227,-228,-237]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-224,-226,-227,-228,-238],
  scl [-224,-226,-227,-228,-239],
  scl [-224,-226,-227,-228,-240],
  scl [-224,-226,-228,-229,-232],
  scl [-224,-226,-228,-230,-231],
  scl [-224,-226,-228,-230,-232],
  scl [-224,-226,-228,-231,-232],
  scl [-224,-226,-228,-231,-234],
  scl [-224,-226,-228,-231,-235],
  scl [-224,-226,-228,-231,-237],
  scl [-224,-226,-228,-231,-240],
  scl [-224,-226,-228,-232,-234],
  scl [-224,-226,-228,-232,-235],
  scl [-224,-226,-228,-232,-236],
  scl [-224,-226,-228,-232,-237],
  scl [-224,-226,-228,-232,-240],
  scl [-224,-227,-228,-229,-231],
  scl [-224,-227,-228,-229,-232],
  scl [-224,-227,-228,-229,-236],
  scl [-224,-227,-228,-229,-237]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-224,-227,-228,-229,-242],
  scl [-224,-227,-228,-230,-232],
  scl [-224,-227,-228,-231,-232],
  scl [-224,-227,-228,-231,-236],
  scl [-224,-227,-228,-231,-237],
  scl [-224,-227,-228,-231,-240],
  scl [-224,-227,-228,-232,-234],
  scl [-224,-227,-228,-232,-236],
  scl [-224,-227,-228,-232,-237],
  scl [-224,-227,-228,-237,-240],
  scl [-224,-227,-228,-240,-242],
  scl [-224,-228,-229,-235,-237],
  scl [-224,-228,-229,-237,-240],
  scl [-224,-228,-230,-232,-237],
  scl [-224,-228,-230,-232,-240],
  scl [-225,-226,-227,-228,-229],
  scl [-225,-226,-227,-228,-230],
  scl [-225,-226,-227,-228,-231],
  scl [-225,-226,-227,-228,-232],
  scl [-225,-226,-227,-228,-234]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-225,-226,-227,-228,-235],
  scl [-225,-226,-227,-228,-236],
  scl [-225,-226,-227,-228,-237],
  scl [-225,-226,-227,-228,-242],
  scl [-225,-226,-228,-229,-232],
  scl [-225,-226,-228,-229,-237],
  scl [-225,-226,-228,-230,-231],
  scl [-225,-226,-228,-230,-232],
  scl [-225,-226,-228,-230,-234],
  scl [-225,-226,-228,-230,-237],
  scl [-225,-226,-228,-231,-232],
  scl [-225,-226,-228,-231,-237],
  scl [-225,-226,-228,-232,-237],
  scl [-225,-226,-228,-232,-240],
  scl [-225,-226,-228,-237,-240],
  scl [-225,-227,-228,-229,-230],
  scl [-225,-227,-228,-229,-231],
  scl [-225,-227,-228,-229,-232],
  scl [-225,-227,-228,-229,-237],
  scl [-225,-227,-228,-230,-231]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-225,-227,-228,-230,-232],
  scl [-225,-227,-228,-230,-234],
  scl [-225,-227,-228,-230,-235],
  scl [-225,-227,-228,-230,-236],
  scl [-225,-227,-228,-230,-237],
  scl [-225,-227,-228,-231,-232],
  scl [-225,-227,-228,-231,-234],
  scl [-225,-227,-228,-231,-235],
  scl [-225,-227,-228,-231,-236],
  scl [-225,-227,-228,-231,-237],
  scl [-225,-227,-228,-232,-234],
  scl [-225,-227,-228,-232,-235],
  scl [-225,-227,-228,-232,-236],
  scl [-225,-227,-228,-232,-237],
  scl [-225,-227,-228,-234,-236],
  scl [-225,-227,-228,-234,-237],
  scl [-225,-227,-228,-235,-236],
  scl [-225,-227,-228,-235,-237],
  scl [-225,-227,-228,-235,-239],
  scl [-225,-227,-228,-237,-240]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-225,-228,-229,-230,-232],
  scl [-225,-228,-229,-230,-237],
  scl [-225,-228,-229,-232,-237],
  scl [-225,-228,-230,-234,-237],
  scl [-225,-228,-230,-234,-238],
  scl [-225,-228,-230,-237,-240],
  scl [-226,-227,-228,-229,-230],
  scl [-226,-227,-228,-229,-231],
  scl [-226,-227,-228,-229,-232],
  scl [-226,-227,-228,-229,-234],
  scl [-226,-227,-228,-229,-237],
  scl [-226,-227,-228,-229,-242],
  scl [-226,-227,-228,-230,-232],
  scl [-226,-227,-228,-230,-234],
  scl [-226,-227,-228,-230,-236],
  scl [-226,-227,-228,-230,-237],
  scl [-226,-227,-228,-230,-240],
  scl [-226,-227,-228,-231,-232],
  scl [-226,-227,-228,-231,-236],
  scl [-226,-227,-228,-231,-237]
]
noncomputable def baseTableC12 : List Clause := [
  scl [-226,-227,-228,-231,-240],
  scl [-226,-227,-228,-232,-234],
  scl [-226,-227,-228,-232,-236],
  scl [-226,-227,-228,-232,-237],
  scl [-226,-227,-228,-235,-237],
  scl [-226,-227,-228,-237,-240],
  scl [-226,-228,-229,-231,-237],
  scl [-226,-228,-229,-232,-237],
  scl [-226,-228,-229,-232,-240],
  scl [-226,-228,-230,-231,-232],
  scl [-226,-228,-230,-231,-237],
  scl [-226,-228,-230,-232,-237],
  scl [-226,-228,-231,-232,-237],
  scl [-226,-228,-231,-232,-240],
  scl [-226,-228,-232,-236,-240],
  scl [-226,-228,-232,-237,-240],
  scl [-227,-228,-229,-231,-237],
  scl [-227,-228,-229,-232,-237],
  scl [-227,-228,-229,-235,-237],
  scl [-227,-228,-229,-237,-240]
]
noncomputable def baseTableC13 : List Clause := [
  scl [-227,-228,-231,-232,-237],
  scl [-1],
  scl [-7],
  scl [-12],
  scl [-19],
  scl [-16],
  scl [-21],
  scl [-28],
  scl [51],
  scl [-61]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12,baseTableC13].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [39,34], ⟨0, 0, [(34,1),(39,1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [23,8], ⟨0, 0, [(8,-1),(23,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [22,8], ⟨0, 0, [(8,-1),(22,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩),
  (scl [38,24,8], ⟨0, 0, [(8,-1),(24,1),(38,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [17,14], ⟨0, 0, [(14,-1),(17,1)]⟩),
  (scl [17,10], ⟨0, 0, [(10,-1),(17,1)]⟩),
  (scl [17,15], ⟨0, 0, [(15,-1),(17,1)]⟩),
  (scl [20,11], ⟨0, 0, [(11,-1),(20,1)]⟩),
  (scl [49,25,13], ⟨0, 0, [(13,1),(25,-1),(49,-1)]⟩),
  (scl [35,30,20], ⟨0, 0, [(20,-1),(30,1),(35,1)]⟩),
  (scl [49,29,17,13], ⟨0, 0, [(13,1),(17,-1),(29,1),(49,-1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [54,34], ⟨0, 0, [(34,-1),(54,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [52,29], ⟨0, 0, [(29,1),(52,1)]⟩),
  (scl [58,29], ⟨0, 0, [(29,1),(58,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [54,29,17], ⟨0, 0, [(17,-1),(29,1),(54,1)]⟩),
  (scl [72,51,56], ⟨0, 0, [(51,-1),(56,1),(72,-1)]⟩),
  (scl [63,51,68,29], ⟨0, 0, [(29,1),(51,-1),(63,-1),(68,1)]⟩),
  (scl [60,51,67,29], ⟨0, 0, [(29,1),(51,-1),(60,-1),(67,1)]⟩),
  (scl [63,51,67], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩),
  (scl [51,35,13], ⟨0, 0, [(13,1),(35,-1),(51,-1)]⟩),
  (scl [63,78,13], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [44,13,8,-28], ⟨28, 1, [(8,-1),(13,1),(44,1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [51,141,34,13,-20], ⟨20, 1, [(13,-1),(34,1),(51,-1),(141,1)]⟩),
  (scl [51,55,-61,17], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩),
  (scl [75,63,51,13], ⟨0, 0, [(51,1),(63,1),(75,-1)]⟩),
  (scl [70,25,8], ⟨0, 0, [(8,1),(25,-1),(70,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [60,39], ⟨0, 0, [(39,1),(60,-1)]⟩),
  (scl [58,39,17], ⟨0, 0, [(39,1),(58,-1)]⟩),
  (scl [54,39], ⟨0, 0, [(39,1),(54,1)]⟩),
  (scl [81,55,39], ⟨0, 0, [(39,1),(55,1),(81,1)]⟩),
  (scl [73,37,17,13], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [58,25,17], ⟨0, 0, [(17,1),(25,-1),(58,-1)]⟩),
  (scl [54,25], ⟨0, 0, [(25,-1),(54,1)]⟩),
  (scl [52,25,17], ⟨0, 0, [(25,-1),(52,1)]⟩),
  (scl [60,72,25,17], ⟨0, 0, [(17,1),(25,-1),(60,-1),(72,1)]⟩),
  (scl [63,51,81,25,8], ⟨0, 0, [(8,-1),(25,1),(51,1),(63,1),(81,-1)]⟩),
  (scl [68,81,17], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [57,81,17], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [51,66,17], ⟨0, 0, [(17,-1),(51,1),(66,1)]⟩),
  (scl [53,13], ⟨0, 0, [(13,-1),(53,1)]⟩),
  (scl [13,10], ⟨0, 0, [(10,-1),(13,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [41,18], ⟨0, 0, [(18,-1),(41,1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [51,29,18,13], ⟨0, 0, [(13,1),(18,-1),(29,1),(51,-1)]⟩),
  (scl [51,26,13], ⟨0, 0, [(13,1),(26,-1),(51,-1)]⟩),
  (scl [37,25,17], ⟨0, 0, [(17,1),(25,-1),(37,-1)]⟩),
  (scl [65,2,25], ⟨0, 0, [(25,-1),(65,1)]⟩),
  (scl [65,25,8], ⟨0, 0, [(25,-1),(65,1)]⟩),
  (scl [14,10], ⟨0, 0, [(10,-1),(14,1)]⟩),
  (scl [18,15], ⟨0, 0, [(15,-1),(18,1)]⟩),
  (scl [22,9], ⟨0, 0, [(9,-1),(22,1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [51,31,18,9], ⟨0, 0, [(9,1),(18,-1),(31,1),(51,-1)]⟩),
  (scl [23,9], ⟨0, 0, [(9,-1),(23,1)]⟩),
  (scl [51,26,14], ⟨0, 0, [(14,1),(26,-1),(51,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [51,27,9], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [51,55,14], ⟨0, 0, [(14,-1),(51,1),(55,1)]⟩),
  (scl [71,57,51,44,14], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [51,58,18,14], ⟨0, 0, [(14,-1),(18,1),(51,1),(58,-1)]⟩),
  (scl [52,51,18,14], ⟨0, 0, [(14,-1),(52,1)]⟩),
  (scl [-49,25,9], ⟨49, 1, [(9,1),(25,-1)]⟩),
  (scl [59,9,-163], ⟨163, 1, [(9,1),(59,1)]⟩),
  (scl [51,44,25,18,9,-161], ⟨161, 1, [(9,1),(18,1),(25,-1),(44,1),(51,1)]⟩),
  (scl [24,9], ⟨0, 0, [(9,-1),(24,1)]⟩),
  (scl [51,29,18,14], ⟨0, 0, [(14,1),(18,-1),(29,1),(51,-1)]⟩),
  (scl [34,14], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [54,14], ⟨0, 0, [(14,-1),(54,1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [14,11], ⟨0, 0, [(11,-1),(14,1)]⟩),
  (scl [49,25,8], ⟨0, 0, [(8,1),(25,-1),(49,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [78,2,37,25], ⟨0, 0, [(2,1),(25,-1),(37,-1),(78,-1)]⟩),
  (scl [69,25,8], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩),
  (scl [44,25,8], ⟨0, 0, [(8,1),(25,-1),(44,-1)]⟩),
  (scl [33,14], ⟨0, 0, [(14,-1),(33,1)]⟩),
  (scl [75,81,25,8], ⟨0, 0, [(8,1),(25,-1),(75,-1),(81,1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [67,78,35,14], ⟨0, 0, [(14,-1),(35,1),(67,1),(78,-1)]⟩),
  (scl [81,102,37,8], ⟨0, 0, [(8,-1),(81,1),(102,1)]⟩),
  (scl [81,103,37,8], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,57,37,24,8], ⟨0, 0, [(57,1),(75,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [57,81,14], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [3,8], ⟨0, 0, [(3,-1),(8,1)]⟩),
  (scl [4,8], ⟨0, 0, [(4,-1),(8,1)]⟩),
  (scl [5,8], ⟨0, 0, [(5,-1),(8,1)]⟩),
  (scl [8,6], ⟨0, 0, [(6,-1),(8,1)]⟩),
  (scl [68,2,18], ⟨0, 0, [(2,-1),(18,1),(68,1)]⟩),
  (scl [-61,2,8], ⟨61, 1, [(2,1),(8,-1)]⟩),
  (scl [78,-70,24,8], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩),
  (scl [75,18,8,-183], ⟨183, 1, [(8,1),(18,1),(75,1)]⟩),
  (scl [4,9], ⟨0, 0, [(4,-1),(9,1)]⟩),
  (scl [18,6], ⟨0, 0, [(6,-1),(18,1)]⟩),
  (scl [55,37,18], ⟨0, 0, [(18,-1),(37,1),(55,1)]⟩),
  (scl [55,35], ⟨0, 0, [(35,-1),(55,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [163,-61,44,9], ⟨61, 1, [(9,-1),(44,-1),(163,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [163,3,-37], ⟨37, 1, [(3,-1),(163,1)]⟩),
  (scl [-62,2,9], ⟨62, 1, [(2,1),(9,-1)]⟩),
  (scl [51,18,14,-37], ⟨37, 1, [(14,-1),(18,1),(51,1)]⟩),
  (scl [62,3,9], ⟨0, 0, [(3,-1),(9,1),(62,1)]⟩),
  (scl [67,2,29,18], ⟨0, 0, [(2,1),(18,-1),(29,1),(67,-1)]⟩),
  (scl [40,14], ⟨0, 0, [(14,-1),(40,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [35,29,18], ⟨0, 0, [(18,-1),(29,1),(35,1)]⟩),
  (scl [37,26,18], ⟨0, 0, [(18,1),(26,-1),(37,-1)]⟩),
  (scl [51,102,2], ⟨0, 0, [(2,-1),(51,1),(102,1)]⟩),
  (scl [51,103,2], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [51,104,161,2], ⟨0, 0, [(2,1),(51,3),(104,-3),(161,-1)]⟩),
  (scl [34,30,18], ⟨0, 0, [(18,-1),(30,1),(34,1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [34,29,18], ⟨0, 0, [(18,-1),(29,1),(34,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [51,26,8], ⟨0, 0, [(8,1),(26,-1),(51,-1)]⟩),
  (scl [51,67,2,38,25], ⟨0, 0, [(2,-1),(25,1),(38,1),(51,-1),(67,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [51,78,142,18], ⟨0, 0, [(18,-1),(51,-1),(78,-1),(142,1)]⟩),
  (scl [78,2,35,25,18], ⟨0, 0, [(2,1),(18,-1),(25,-1),(35,1),(78,-1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [18,11], ⟨0, 0, [(11,-1),(18,1)]⟩),
  (scl [51,35,10], ⟨0, 0, [(10,-1),(35,1),(51,1)]⟩),
  (scl [2,35,23,18], ⟨0, 0, [(2,-1),(18,1),(23,1),(35,-1)]⟩),
  (scl [2,22], ⟨0, 0, [(2,-1),(22,1)]⟩),
  (scl [66,18], ⟨0, 0, [(18,-1),(66,1)]⟩),
  (scl [2,37,23], ⟨0, 0, [(2,-1),(23,1),(37,1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [-72,2,37,25], ⟨72, 1, [(2,1),(25,-1),(37,-1)]⟩),
  (scl [5,9], ⟨0, 0, [(5,-1),(9,1)]⟩),
  (scl [5,14], ⟨0, 0, [(5,-1),(14,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [4,22], ⟨0, 0, [(4,-1),(22,1)]⟩),
  (scl [4,23], ⟨0, 0, [(4,-1),(23,1)]⟩),
  (scl [4,44,-190], ⟨190, 1, [(4,1),(44,1)]⟩),
  (scl [81,-61,18,14], ⟨61, 1, [(14,-1),(18,1),(81,1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [20,15], ⟨0, 0, [(15,-1),(20,1)]⟩),
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [32,30], ⟨0, 0, [(30,1),(32,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [32,23], ⟨0, 0, [(23,-1),(32,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [101,49,22], ⟨0, 0, [(22,1),(49,1),(101,-1)]⟩),
  (scl [92,44,22], ⟨0, 0, [(22,1),(44,1),(92,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (scl [59,-61,42,20], ⟨61, 1, [(20,-1),(42,1),(59,1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩),
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [98,49,44,22,20,17], ⟨0, 0, [(20,-1),(22,1),(98,-1)]⟩),
  (scl [51,46,20], ⟨0, 0, [(20,-1),(46,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩),
  (scl [51,104,22], ⟨0, 0, [(22,1),(51,1),(104,-1)]⟩),
  (scl [49,44,37,14,-161], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [105,37,18,14,-28], ⟨28, 1, [(14,1),(18,-1),(37,1),(105,-1)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [32,14], ⟨0, 0, [(14,-1),(32,1)]⟩),
  (scl [41,14], ⟨0, 0, [(14,-1),(41,1)]⟩),
  (scl [46,14], ⟨0, 0, [(14,-1),(46,1)]⟩),
  (scl [51,120,44,34,18,13], ⟨0, 0, [(13,1),(18,-1),(120,-1)]⟩),
  (scl [51,119,44,34,18,13], ⟨0, 0, [(18,-1),(34,1),(51,1),(119,-2)]⟩),
  (scl [51,58,102,23], ⟨0, 0, [(23,-1),(51,1),(58,-1),(102,1)]⟩),
  (scl [51,58,104,44,34,23,18,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(104,-1)]⟩),
  (scl [51,58,103,23], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [51,58,86,44,34,22,18,13], ⟨0, 0, [(22,1),(34,-1),(51,1),(58,-1),(86,-1)]⟩),
  (scl [51,58,83,44,34,22,18,13], ⟨0, 0, [(18,-2),(22,1),(83,1)]⟩),
  (scl [58,84,44,22,18,13], ⟨0, 0, [(18,-1),(22,1),(84,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [51,87,44,34,22,18,13], ⟨0, 0, [(18,-1),(22,1),(87,-1)]⟩),
  (scl [51,58,88,44,34,22,18,13], ⟨0, 0, [(13,-1),(22,1),(58,-1),(88,-1)]⟩),
  (scl [51,58,89,44,34,22,18,13], ⟨0, 0, [(22,1),(34,-1),(58,-1),(89,-1)]⟩),
  (scl [51,93,44,34,22,18,13], ⟨0, 0, [(22,1),(34,-1),(93,-1)]⟩),
  (scl [51,58,91,44,22,18,13], ⟨0, 0, [(18,-1),(22,1),(91,-1)]⟩),
  (scl [58,85,44,22,18,13], ⟨0, 0, [(18,-1),(22,1),(85,-1)]⟩),
  (scl [51,58,82,44,34,22,18,13], ⟨0, 0, [(13,-2),(22,1),(58,-2),(82,1)]⟩),
  (scl [116,51,44,24], ⟨0, 0, [(24,-1),(44,-1),(51,1),(116,1)]⟩),
  (scl [51,102,55,23,18], ⟨0, 0, [(18,-1),(23,1),(55,-1),(102,1)]⟩),
  (scl [51,104,55,44,34,23,18,13], ⟨0, 0, [(13,-1),(23,1),(44,-1),(51,2),(104,-2)]⟩),
  (scl [51,103,55,23,18], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [51,91,55,44,22,13], ⟨0, 0, [(22,1),(55,-1),(91,-1)]⟩),
  (scl [51,83,55,44,34,22,18,13], ⟨0, 0, [(18,-1),(83,1)]⟩),
  (scl [84,55,44,22,13], ⟨0, 0, [(22,1),(55,-1),(84,1)]⟩),
  (scl [51,86,55,44,34,22,18,13], ⟨0, 0, [(18,-1),(22,1),(86,-1)]⟩),
  (scl [51,88,55,44,34,22,18,13], ⟨0, 0, [(13,-1),(22,1),(88,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [51,89,55,44,34,22,18,13], ⟨0, 0, [(18,-1),(22,1),(89,-1)]⟩),
  (scl [51,90,55,44,34,22,18,13], ⟨0, 0, [(18,-1),(22,1),(90,-1)]⟩),
  (scl [85,55,44,22,13], ⟨0, 0, [(22,1),(55,-1),(85,-1)]⟩),
  (scl [51,82,55,44,34,22,18,13], ⟨0, 0, [(13,-2),(22,1),(82,1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [59,13,-142], ⟨142, 1, [(13,1),(59,1)]⟩),
  (scl [24,13,-28], ⟨28, 1, [(13,1),(24,-1)]⟩),
  (scl [51,102,142,22], ⟨0, 0, [(22,1),(51,1),(102,1),(142,-2)]⟩),
  (scl [51,103,142,22], ⟨0, 0, [(22,1),(51,1),(103,-1),(142,-1)]⟩),
  (scl [142,-59,13], ⟨59, 1, [(13,-1),(142,1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [89,142,17], ⟨0, 0, [(17,-1),(89,-1),(142,1)]⟩),
  (scl [-91,92,142,44,17], ⟨91, 1, [(17,-1),(44,-1),(92,1),(142,1)]⟩),
  (scl [51,102,37,23], ⟨0, 0, [(51,1),(102,1)]⟩),
  (scl [51,104,44,37,23,13], ⟨0, 0, [(13,-1),(23,1),(44,-1),(51,2),(104,-2)]⟩),
  (scl [76,63,51,44,37,13], ⟨0, 0, [(37,-1),(51,1),(63,1),(76,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [76,56,44,37,13], ⟨0, 0, [(44,-1),(56,1),(76,-1)]⟩),
  (scl [76,103,44,37,23,17], ⟨0, 0, [(17,-1),(23,1),(37,1),(76,1),(103,-1)]⟩),
  (scl [60,51,96,22,13], ⟨0, 0, [(13,-1),(22,1),(51,1),(60,1),(96,-1)]⟩),
  (scl [60,51,97,44,37,22,13], ⟨0, 0, [(37,-1),(44,-1),(51,1),(60,1),(97,-1)]⟩),
  (scl [60,51,95,22,13], ⟨0, 0, [(13,-2),(22,1),(51,1),(60,1),(95,1)]⟩),
  (scl [58,49,17,13], ⟨0, 0, [(13,-1),(17,1),(49,1),(58,-1)]⟩),
  (scl [54,49,13], ⟨0, 0, [(13,-1),(49,1),(54,1)]⟩),
  (scl [49,31,13], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [4,13], ⟨0, 0, [(4,-1),(13,1)]⟩),
  (scl [142,3,37], ⟨0, 0, [(3,-1),(37,-1),(142,1)]⟩),
  (scl [70,2,17,-28], ⟨28, 1, [(2,-1),(17,1),(70,1)]⟩),
  (scl [51,69,20,17], ⟨0, 0, [(17,-1),(20,1),(51,1),(69,-1)]⟩),
  (scl [5,13], ⟨0, 0, [(5,-1),(13,1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [3,23], ⟨0, 0, [(3,-1),(23,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [142,39,13], ⟨0, 0, [(13,1),(39,1),(142,-1)]⟩),
  (scl [3,22,17,13], ⟨0, 0, [(3,-1),(22,1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [3,37,13,-183], ⟨183, 1, [(3,1),(13,1),(37,1)]⟩),
  (scl [3,37,-163], ⟨163, 1, [(3,1),(37,1)]⟩),
  (scl [3,13,-90], ⟨90, 1, [(3,1),(13,-1)]⟩),
  (scl [3,45,25], ⟨0, 0, [(3,-1),(25,1),(45,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [17,6], ⟨0, 0, [(6,-1),(17,1)]⟩),
  (scl [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (scl [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩),
  (scl [60,17,8,-159], ⟨159, 1, [(8,1),(17,1),(60,1)]⟩),
  (scl [29,8,-127], ⟨127, 1, [(8,1),(29,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [51,81,2,30,13], ⟨0, 0, [(2,-1),(13,1),(30,1),(51,-1),(81,1)]⟩),
  (scl [60,2,34], ⟨0, 0, [(2,-1),(34,1),(60,1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [60,75,51,37], ⟨0, 0, [(37,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [51,105,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(105,-1)]⟩),
  (scl [70,-59,17,13], ⟨59, 1, [(13,-1),(17,1),(70,1)]⟩),
  (scl [75,-61,42,13], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩),
  (scl [78,-61,17,13], ⟨61, 1, [(13,-1),(17,1),(78,1)]⟩),
  (scl [71,-70,37,17,13], ⟨70, 1, [(13,1),(17,-1),(37,1),(71,1)]⟩),
  (scl [62,-1,13], ⟨1, 1, [(13,1),(62,1)]⟩),
  (scl [57,142,42], ⟨0, 0, [(42,1),(57,1),(142,-1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [71,3,13], ⟨0, 0, [(3,-1),(13,1),(71,1)]⟩),
  (scl [42,30,20], ⟨0, 0, [(20,-1),(30,1),(42,1)]⟩),
  (scl [67,141,-72,37,20,17,13], ⟨72, 1, [(13,1),(17,-1),(20,1),(37,1),(67,1),(141,-1)]⟩),
  (scl [76,57,13], ⟨0, 0, [(57,1),(76,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [81,3,20,17,13], ⟨0, 0, [(3,-1),(13,1),(17,-1),(20,1),(81,1)]⟩),
  (scl [60,51,81,141,13], ⟨0, 0, [(13,1),(51,1),(60,1),(81,-1),(141,-1)]⟩),
  (scl [51,56,81,37,20,13], ⟨0, 0, [(37,-1),(56,1),(81,-1)]⟩),
  (scl [51,54,42,37], ⟨0, 0, [(37,1),(42,-1),(51,-1),(54,1)]⟩),
  (scl [51,47,37,25,13,8], ⟨0, 0, [(25,-1),(37,-1),(47,1),(51,1)]⟩),
  (scl [71,57,51,37,25,20,13,8], ⟨0, 0, [(8,2),(25,-2),(37,-1),(51,-1),(57,1),(71,-1)]⟩),
  (scl [142,2,-28], ⟨28, 1, [(2,-1),(142,1)]⟩),
  (scl [51,163,141,47,25,183], ⟨0, 0, [(25,-1),(47,1),(51,1),(163,-2),(183,1)]⟩),
  (scl [13,6], ⟨0, 0, [(6,-1),(13,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [46,25,13], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [51,58,42,34], ⟨0, 0, [(34,-1),(42,1),(51,1),(58,-1)]⟩),
  (scl [116,51,3], ⟨0, 0, [(3,-1),(51,1),(116,1)]⟩),
  (scl [51,117,3], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [51,3,42,34,30,13], ⟨0, 0, [(3,-1),(13,1),(30,1),(34,1),(42,-1),(51,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [51,42,34,29], ⟨0, 0, [(29,1),(34,1),(42,-1),(51,-1)]⟩),
  (scl [51,68,3,34], ⟨0, 0, [(3,-1),(34,1),(68,1)]⟩),
  (scl [70,3,34], ⟨0, 0, [(3,-1),(34,1),(70,1)]⟩),
  (scl [70,51,-55,44,13], ⟨55, 1, [(13,1),(44,1),(51,-1),(70,-1)]⟩),
  (scl [104,55,44,34,23,13], ⟨0, 0, [(23,1),(55,-1),(104,-1)]⟩),
  (scl [93,34,29], ⟨0, 0, [(29,1),(34,1),(93,1)]⟩),
  (scl [51,83,55,44,2,34,29,13], ⟨0, 0, [(29,1),(51,-1),(55,-1),(83,1)]⟩),
  (scl [51,87,55,44,2,34,29,13], ⟨0, 0, [(2,1),(13,-2),(29,3),(44,-2),(55,1),(87,1)]⟩),
  (scl [88,44,2], ⟨0, 0, [(44,1),(88,-1)]⟩),
  (scl [51,89,55,44,2,34,29,13], ⟨0, 0, [(13,1),(44,1),(51,-1),(55,-1),(89,-1)]⟩),
  (scl [82,44,2], ⟨0, 0, [(2,-1),(44,1),(82,1)]⟩),
  (scl [51,92,55,44,2,34,29,13], ⟨0, 0, [(29,1),(44,-1),(92,1)]⟩),
  (scl [51,84,55,44,2,34,29,13], ⟨0, 0, [(55,-1),(84,1)]⟩),
  (scl [86,55,29], ⟨0, 0, [(29,1),(55,1),(86,1)]⟩),
  (scl [51,91,55,44,2,34,29,13], ⟨0, 0, [(2,-1),(29,1),(44,-1),(51,1),(55,1),(91,2)]⟩),
  (scl [51,90,55,44,2,34,29,13], ⟨0, 0, [(2,1),(13,-1),(90,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [51,68,78,44,2,34,23,13], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [71,51,104,44,2,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(104,-1)]⟩),
  (scl [72,75,51,44,2,34,23,13], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [51,42,2,34,23], ⟨0, 0, [(2,-1),(23,1),(34,-1),(42,1),(51,1)]⟩),
  (scl [3,22], ⟨0, 0, [(3,-1),(22,1)]⟩),
  (scl [51,47,44,34], ⟨0, 0, [(34,-1),(44,-1),(47,1),(51,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [51,118,49,44,2,18,13], ⟨0, 0, [(2,1),(13,-1),(44,-1),(51,1),(118,-1)]⟩),
  (scl [57,51,49,2,13], ⟨0, 0, [(2,-1),(13,1),(57,1)]⟩),
  (scl [104,2,34,23,18], ⟨0, 0, [(2,1),(18,-1),(104,-1)]⟩),
  (scl [51,27,13], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [17,11], ⟨0, 0, [(11,-1),(17,1)]⟩),
  (scl [20,8,-110], ⟨110, 1, [(8,1),(20,-1)]⟩),
  (scl [98,35,23], ⟨0, 0, [(23,1),(35,-1),(98,-1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [81,118,8], ⟨0, 0, [(81,1),(118,-1)]⟩),
  (scl [73,56,13], ⟨0, 0, [(13,-1),(56,1),(73,1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [54,35], ⟨0, 0, [(35,-1),(54,1)]⟩),
  (scl [73,63,13], ⟨0, 0, [(13,-1),(63,1),(73,1)]⟩),
  (scl [52,13], ⟨0, 0, [(13,-1),(52,1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [58,35,18], ⟨0, 0, [(18,1),(35,-1),(58,-1)]⟩),
  (scl [57,78,13], ⟨0, 0, [(57,1),(78,-1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [51,68,58,44,34,18,13], ⟨0, 0, [(13,-1),(18,1),(58,-1),(68,1)]⟩),
  (scl [72,51,58,44,34,18,13], ⟨0, 0, [(13,-1),(18,1),(51,1),(58,-1),(72,1)]⟩),
  (scl [51,-78,55,13], ⟨78, 1, [(13,1),(51,-1),(55,-1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [51,44,34,18,13,-161], ⟨161, 1, [(13,1),(18,1),(34,-1),(44,1),(51,1)]⟩),
  (scl [60,51,81,44,34,18,13], ⟨0, 0, [(13,-1),(34,1),(44,-1),(51,1),(60,1),(81,-1)]⟩),
  (scl [75,57,51,34,13], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [75,51,142,34,13,-141], ⟨141, 1, [(13,1),(34,-1),(51,1),(75,-1),(142,1)]⟩),
  (scl [117,55,34,8], ⟨0, 0, [(8,1),(55,-1),(117,-1)]⟩),
  (scl [110,55,-59,8], ⟨59, 1, [(8,1),(55,-1),(110,-1)]⟩),
  (scl [34,30,20], ⟨0, 0, [(20,-1),(30,1),(34,1)]⟩),
  (scl [105,159,42,34,8,-160], ⟨160, 1, [(8,-1),(34,1),(42,-1),(105,-1),(159,2)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩),
  (scl [60,-2,45,8], ⟨2, 1, [(8,1),(45,-1),(60,1)]⟩),
  (scl [51,34,20,13,-141], ⟨141, 1, [(13,1),(20,1),(34,-1),(51,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [63,68,20,14], ⟨0, 0, [(14,-1),(20,1),(63,-1),(68,1)]⟩),
  (scl [71,81,20,14], ⟨0, 0, [(14,-1),(20,1),(71,-1),(81,1)]⟩),
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [62,65,49], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [51,64,20,17], ⟨0, 0, [(17,-1),(64,1)]⟩),
  (scl [100,49,22], ⟨0, 0, [(22,1),(49,1),(100,-1)]⟩),
  (scl [35,31,20], ⟨0, 0, [(20,-1),(31,1),(35,1)]⟩),
  (scl [104,2,20], ⟨0, 0, [(2,1),(20,-1),(104,-1)]⟩),
  (scl [2,38,24], ⟨0, 0, [(2,-1),(24,1),(38,1)]⟩),
  (scl [38,26,20], ⟨0, 0, [(20,1),(26,-1),(38,-1)]⟩),
  (scl [81,-71,20,17], ⟨71, 1, [(17,-1),(20,1),(81,1)]⟩),
  (scl [71,104,20,17], ⟨0, 0, [(17,1),(20,-1),(71,1),(104,-1)]⟩),
  (scl [71,141,142,-54,33,17], ⟨54, 1, [(17,1),(33,1),(71,1),(141,1),(142,-2)]⟩),
  (scl [142,-70,17], ⟨70, 1, [(17,-1),(142,1)]⟩),
  (scl [71,-78,141,142,17], ⟨78, 1, [(17,-1),(71,-1),(141,-1),(142,2)]⟩),
  (scl [156,17,-158], ⟨158, 1, [(17,-2),(156,1)]⟩),
  (scl [3,42,33,20], ⟨0, 0, [(3,-1),(20,1),(33,1),(42,-1)]⟩),
  (scl [5,33], ⟨0, 0, [(5,-1),(33,1)]⟩),
  (scl [3,44,33], ⟨0, 0, [(3,-1),(33,1),(44,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [-61,3,42,37,20,9], ⟨61, 1, [(3,1),(9,-1),(20,-1),(37,1),(42,1)]⟩),
  (scl [142,20,9,-206], ⟨206, 1, [(9,1),(20,1),(142,1)]⟩),
  (scl [42,20,8,-24], ⟨24, 1, [(8,1),(20,-1),(42,1)]⟩),
  (scl [160,17,8,-156], ⟨156, 1, [(8,2),(17,2),(160,1)]⟩),
  (scl [4,24], ⟨0, 0, [(4,-1),(24,1)]⟩),
  (scl [49,31,9], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [3,29,9,-183], ⟨183, 1, [(3,1),(9,1),(29,1)]⟩),
  (scl [3,29,-142], ⟨142, 1, [(3,1),(29,1)]⟩),
  (scl [3,184,-186], ⟨186, 1, [(3,-3),(184,1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩),
  (scl [55,38,20], ⟨0, 0, [(20,-1),(38,1),(55,1)]⟩),
  (scl [63,142,17], ⟨0, 0, [(17,1),(63,1),(142,-1)]⟩),
  (scl [53,142,9], ⟨0, 0, [(9,-1),(53,1)]⟩),
  (scl [49,31,8], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [59,35,20], ⟨0, 0, [(20,1),(35,-1),(59,-1)]⟩),
  (scl [71,159,158,37,24], ⟨0, 0, [(24,-1),(37,-2),(71,-1),(158,-1),(159,3)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [63,3,17], ⟨0, 0, [(3,-1),(17,1),(63,1)]⟩),
  (scl [55,26], ⟨0, 0, [(26,-1),(55,1)]⟩),
  (scl [72,2,17], ⟨0, 0, [(2,-1),(17,1),(72,1)]⟩),
  (scl [5,17], ⟨0, 0, [(5,-1),(17,1)]⟩),
  (scl [3,32], ⟨0, 0, [(3,-1),(32,1)]⟩),
  (scl [44,26,20], ⟨0, 0, [(20,1),(26,-1),(44,-1)]⟩),
  (scl [91,3,17], ⟨0, 0, [(3,-1),(17,1),(91,1)]⟩),
  (scl [71,90], ⟨0, 0, [(71,1),(90,-1)]⟩),
  (scl [83,142,17], ⟨0, 0, [(17,-1),(83,1)]⟩),
  (scl [71,84,141,20], ⟨0, 0, [(20,-1),(71,1),(84,1)]⟩),
  (scl [71,88,141], ⟨0, 0, [(71,1),(88,-1)]⟩),
  (scl [71,82,141], ⟨0, 0, [(71,1),(82,1),(141,-1)]⟩),
  (scl [71,86,141,142,20,183], ⟨0, 0, [(20,1),(71,-3),(86,1),(141,-1),(142,4),(183,-2)]⟩),
  (scl [71,87,141,142,20,183], ⟨0, 0, [(20,1),(87,1),(142,1),(183,-1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [71,93,141,142,17,183], ⟨0, 0, [(17,1),(71,-2),(93,1),(141,-1),(142,4),(183,-2)]⟩),
  (scl [71,56,141,20], ⟨0, 0, [(20,1),(56,2),(71,-2),(141,-1)]⟩),
  (scl [3,35,24,20], ⟨0, 0, [(3,-1),(20,1),(24,1),(35,-1)]⟩),
  (scl [3,38,24], ⟨0, 0, [(3,-1),(24,1),(38,1)]⟩),
  (scl [53,24], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [52,141,8], ⟨0, 0, [(8,-1),(52,1)]⟩),
  (scl [71,58,141,24,8], ⟨0, 0, [(8,-2),(24,1),(58,-1),(71,1),(141,1)]⟩),
  (scl [71,53,29], ⟨0, 0, [(29,1),(53,1),(71,1)]⟩),
  (scl [32,26,20], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩),
  (scl [75,163,20], ⟨0, 0, [(20,1),(75,1),(163,-1)]⟩),
  (scl [65,17], ⟨0, 0, [(17,-1),(65,1)]⟩),
  (scl [78,-75,42,17], ⟨75, 1, [(17,1),(42,-1),(78,1)]⟩),
  (scl [20,6], ⟨0, 0, [(6,-1),(20,1)]⟩),
  (scl [63,3,14], ⟨0, 0, [(3,-1),(14,1),(63,1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [37,26,20], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  (scl [52,35,20], ⟨0, 0, [(35,-1),(52,1)]⟩),
  (scl [60,3,25], ⟨0, 0, [(3,-1),(25,1),(60,1)]⟩),
  (scl [58,3,38,9], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [51,53,20,14], ⟨0, 0, [(14,-2),(20,1),(51,1),(53,1)]⟩),
  (scl [51,56,3,14], ⟨0, 0, [(3,-1),(14,1),(51,-1),(56,1)]⟩),
  (scl [67,142,20], ⟨0, 0, [(20,1),(67,1),(142,-1)]⟩),
  (scl [70,142,14], ⟨0, 0, [(14,-1),(70,-1),(142,1)]⟩),
  (scl [64,9], ⟨0, 0, [(9,-1),(64,1)]⟩),
  (scl [51,30,20,14], ⟨0, 0, [(14,1),(20,-1),(30,1),(51,-1)]⟩),
  (scl [70,2,29,14], ⟨0, 0, [(2,1),(14,-1),(29,1),(70,-1)]⟩),
  (scl [52,51,20,14], ⟨0, 0, [(14,-1),(52,1)]⟩),
  (scl [51,58,20,14], ⟨0, 0, [(14,-1),(20,1),(51,1),(58,-1)]⟩),
  (scl [51,66,14], ⟨0, 0, [(14,-1),(51,1),(66,1)]⟩),
  (scl [51,56,68,20,14], ⟨0, 0, [(14,-1),(20,1),(51,1),(56,-1),(68,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [60,72,51,20,14], ⟨0, 0, [(14,-1),(20,1),(51,1),(60,-1),(72,1)]⟩),
  (scl [49,34,9], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩),
  (scl [52,3,38,9], ⟨0, 0, [(9,-1),(38,1),(52,1)]⟩),
  (scl [51,142,49,3,35,9], ⟨0, 0, [(3,-1),(9,1),(35,-1),(49,-1),(51,-1),(142,1)]⟩),
  (scl [-44,78,3,25], ⟨44, 1, [(3,1),(25,-1),(78,-1)]⟩),
  (scl [-70,3,25], ⟨70, 1, [(3,1),(25,-1)]⟩),
  (scl [49,29,14,9], ⟨0, 0, [(9,1),(14,-1),(29,1),(49,-1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [51,37,20,14], ⟨0, 0, [(14,-1),(20,1),(37,-1),(51,1)]⟩),
  (scl [72,62,49,35,20], ⟨0, 0, [(20,1),(35,-1),(49,-1),(62,-1),(72,1)]⟩),
  (scl [69,35,20], ⟨0, 0, [(20,1),(35,-1),(69,-1)]⟩),
  (scl [72,62,49,38], ⟨0, 0, [(38,1),(49,-1),(62,-1),(72,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [69,142,13], ⟨0, 0, [(13,-1),(69,-1),(142,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [72,141,3,34], ⟨0, 0, [(3,-3),(34,2),(72,2),(141,1)]⟩),
  (scl [34,10], ⟨0, 0, [(10,-1),(34,1)]⟩),
  (scl [51,38,20,10], ⟨0, 0, [(10,-1),(20,1),(38,-1),(51,1)]⟩),
  (scl [5,10], ⟨0, 0, [(5,-1),(10,1)]⟩),
  (scl [51,64,142,49,20,14], ⟨0, 0, [(14,-4),(20,2),(49,-2),(51,2),(64,1),(142,1)]⟩),
  (scl [51,59,20,14], ⟨0, 0, [(14,-1),(20,1),(51,1),(59,-1)]⟩),
  (scl [60,4,29,14], ⟨0, 0, [(4,-1),(14,1),(29,-1),(60,1)]⟩),
  (scl [4,49,25], ⟨0, 0, [(4,-1),(25,1),(49,1)]⟩),
  (scl [142,-75,20], ⟨75, 1, [(20,-1),(142,1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [81,49,20,-142], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [141,49,42,20,-17], ⟨17, 1, [(20,-1),(42,1),(49,-1),(141,1)]⟩),
  (scl [40,35,20], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [51,81,161,142], ⟨0, 0, [(51,1),(81,-1),(142,1),(161,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [32,31], ⟨0, 0, [(31,1),(32,1)]⟩),
  (scl [51,105,2,-142], ⟨142, 1, [(2,1),(51,1),(105,-1)]⟩),
  (scl [73,51,45,2,29,20,14], ⟨0, 0, [(2,1),(20,-2),(29,3),(51,-2),(73,1)]⟩),
  (scl [73,45,2,29,14,9], ⟨0, 0, [(2,1),(9,-1),(14,-1),(29,1),(73,1)]⟩),
  (scl [-60,2,25], ⟨60, 1, [(2,1),(25,-1)]⟩),
  (scl [-71,3,9], ⟨71, 1, [(3,1),(9,-1)]⟩),
  (scl [55,3,20,9,-37], ⟨37, 1, [(3,-1),(9,1),(20,1),(55,-1)]⟩),
  (scl [51,30,20,8], ⟨0, 0, [(8,1),(20,-1),(30,1),(51,-1)]⟩),
  (scl [60,68,29,20,14,9], ⟨0, 0, [(14,-1),(20,1),(29,1),(60,-1),(68,1)]⟩),
  (scl [73,62,51,45,20,14], ⟨0, 0, [(20,-1),(45,2),(51,-1),(62,1),(73,1)]⟩),
  (scl [51,3,45,20,183,-184], ⟨184, 1, [(3,2),(20,1),(45,1),(51,1),(183,1)]⟩),
  (scl [51,3,45,20,14,183,-185], ⟨185, 1, [(3,1),(14,-3),(20,2),(45,-1),(51,2),(183,2)]⟩),
  (scl [51,3,45,20,183,-182], ⟨182, 1, [(3,1),(20,2),(45,-1),(51,2),(183,2)]⟩),
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [-3,55,37,20,9], ⟨3, 1, [(9,1),(20,1),(37,-1),(55,-1)]⟩),
  (scl [51,31,20,9], ⟨0, 0, [(9,1),(20,-1),(31,1),(51,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [41,38,20], ⟨0, 0, [(20,-1),(38,1),(41,1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [142,190], ⟨0, 0, [(142,1),(190,-1)]⟩),
  (scl [62,142,49,34], ⟨0, 0, [(34,1),(49,1),(62,1),(142,-1)]⟩),
  (scl [52,51,142,49,44,34,20], ⟨0, 0, [(34,-1),(52,1)]⟩),
  (scl [60,51,142,49,34,20], ⟨0, 0, [(20,1),(34,1),(51,1),(60,2),(142,-2)]⟩),
  (scl [63,51,142,49,34,20], ⟨0, 0, [(20,1),(51,1),(63,1),(142,-1)]⟩),
  (scl [62,51,142,49,44,20], ⟨0, 0, [(20,1),(44,-1),(49,1),(51,1),(62,1),(142,-1)]⟩),
  (scl [63,51,142,49,44,37,20], ⟨0, 0, [(20,1),(51,1),(63,1),(142,-1)]⟩),
  (scl [51,5,142,49,44,20], ⟨0, 0, [(5,-1),(44,-1),(142,1)]⟩),
  (scl [51,54,142,49,3,44,20], ⟨0, 0, [(3,-2),(20,-2),(44,1),(49,-1),(51,-2),(54,1),(142,3)]⟩),
  (scl [60,51,142,44,20], ⟨0, 0, [(20,1),(44,-1),(51,1),(60,1),(142,-1)]⟩),
  (scl [51,58,142,49,3,20], ⟨0, 0, [(3,-2),(20,-1),(49,-1),(51,-1),(58,-1),(142,3)]⟩),
  (scl [52,51,142,49,44,20,206], ⟨0, 0, [(52,1),(142,2),(206,-1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [41,27,8], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [35,11], ⟨0, 0, [(11,-1),(35,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [74,81,34,13], ⟨0, 0, [(34,-1),(74,1),(81,1)]⟩),
  (scl [42,11], ⟨0, 0, [(11,-1),(42,1)]⟩),
  (scl [34,11], ⟨0, 0, [(11,-1),(34,1)]⟩),
  (scl [13,11], ⟨0, 0, [(11,-1),(13,1)]⟩),
  (scl [72,51,42,2], ⟨0, 0, [(2,-1),(42,1),(51,1),(72,1)]⟩),
  (scl [70,142,8,-146], ⟨146, 1, [(8,1),(70,-1),(142,2)]⟩),
  (scl [60,99,13], ⟨0, 0, [(60,1),(99,-1)]⟩),
  (scl [60,94,13], ⟨0, 0, [(13,-1),(60,1),(94,1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [117,2,34,18], ⟨0, 0, [(2,1),(18,-2),(34,1),(117,-1)]⟩),
  (scl [116,2,18,13], ⟨0, 0, [(18,-1),(116,1)]⟩),
  (scl [104,44,2,34,18,13], ⟨0, 0, [(2,1),(18,-1),(104,-1)]⟩),
  (scl [68,2,17], ⟨0, 0, [(2,-1),(17,1),(68,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [67,42,2], ⟨0, 0, [(2,-1),(42,1),(67,1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [58,165,3,44,9], ⟨0, 0, [(3,-1),(9,-4),(44,-1),(58,-2),(165,1)]⟩),
  (scl [51,47,14], ⟨0, 0, [(14,-1),(47,1),(51,1)]⟩),
  (scl [3,44,24], ⟨0, 0, [(3,-1),(24,1),(44,1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩),
  (scl [75,66,37,24], ⟨0, 0, [(24,-1),(37,-1),(66,1),(75,1)]⟩),
  (scl [32,25], ⟨0, 0, [(25,-1),(32,1)]⟩),
  (scl [5,40], ⟨0, 0, [(5,-1),(40,1)]⟩),
  (scl [40,25], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,31], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [40,10], ⟨0, 0, [(10,-1),(40,1)]⟩),
  (scl [33,10], ⟨0, 0, [(10,-1),(33,1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [99,49,2], ⟨0, 0, [(49,1),(99,-1)]⟩),
  (scl [33,29,18], ⟨0, 0, [(18,-1),(29,1),(33,1)]⟩),
  (scl [4,33], ⟨0, 0, [(4,-1),(33,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [81,47,41,2,37,-24], ⟨24, 1, [(2,1),(37,-1),(41,1),(47,-1),(81,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [47,11], ⟨0, 0, [(11,-1),(47,1)]⟩),
  (scl [69,2,9], ⟨0, 0, [(2,1),(9,-1),(69,-1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [51,81,44,2,9], ⟨0, 0, [(2,1),(9,-1),(44,-1),(51,1),(81,-1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩),
  (scl [63,78,44,37], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [70,54,-12], ⟨12, 1, [(54,1),(70,1)]⟩),
  (scl [15,6], ⟨0, 0, [(6,-1),(15,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [15,11], ⟨0, 0, [(11,-1),(15,1)]⟩),
  (scl [46,10], ⟨0, 0, [(10,-1),(46,1)]⟩),
  (scl [46,15], ⟨0, 0, [(15,-1),(46,1)]⟩),
  (scl [47,15], ⟨0, 0, [(15,-1),(47,1)]⟩),
  (scl [49,26,9], ⟨0, 0, [(9,1),(26,-1),(49,-1)]⟩),
  (scl [103,25,15], ⟨0, 0, [(15,-1),(25,1),(103,-1)]⟩),
  (scl [105,25,15], ⟨0, 0, [(15,-1),(25,1),(105,-1)]⟩),
  (scl [75,51,3,38,25], ⟨0, 0, [(3,-1),(25,1),(38,1),(51,-1),(75,1)]⟩),
  (scl [78,3,10], ⟨0, 0, [(3,1),(10,-1),(78,-1)]⟩),
  (scl [75,62,51,49,37], ⟨0, 0, [(37,-1),(49,1),(51,1),(62,1),(75,-1)]⟩),
  (scl [4,51,56,10], ⟨0, 0, [(4,-1),(10,1),(51,-1),(56,1)]⟩),
  (scl [4,-61,49,37,10], ⟨61, 1, [(4,1),(10,-1),(37,1),(49,-1)]⟩),
  (scl [4,51,-75,10], ⟨75, 1, [(4,1),(10,-1),(51,1)]⟩),
  (scl [66,37,15], ⟨0, 0, [(15,-1),(66,1)]⟩),
  (scl [4,54,38,10], ⟨0, 0, [(10,-1),(38,1),(54,1)]⟩),
  (scl [71,4,49,38,10], ⟨0, 0, [(4,1),(10,-1),(38,1),(49,-1),(71,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [78,2,10], ⟨0, 0, [(2,1),(10,-1),(78,-1)]⟩),
  (scl [51,49,32,15], ⟨0, 0, [(15,-1),(32,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [51,58,119,3,44,9], ⟨0, 0, [(51,1),(58,-1),(119,-1)]⟩),
  (scl [51,-75,3,44,25], ⟨75, 1, [(3,1),(25,-1),(44,-1),(51,1)]⟩),
  (scl [164,3,-161], ⟨161, 1, [(3,-3),(164,1)]⟩),
  (scl [74,51,14], ⟨0, 0, [(14,-1),(51,1),(74,1)]⟩),
  (scl [74,81,25,9], ⟨0, 0, [(25,-1),(74,1),(81,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [75,51,163,-61,49,3], ⟨61, 1, [(3,-1),(49,-1),(51,-1),(75,1),(163,1)]⟩),
  (scl [-70,49,3,9], ⟨70, 1, [(3,1),(9,-1),(49,1)]⟩),
  (scl [75,-44,51,49,3,9], ⟨44, 1, [(3,1),(9,-1),(49,1),(51,1),(75,-1)]⟩),
  (scl [75,51,2,10], ⟨0, 0, [(2,1),(10,-1),(51,1),(75,-1)]⟩),
  (scl [4,64,49,26,18,10], ⟨0, 0, [(4,-1),(64,1)]⟩),
  (scl [4,58,49,38,26,18,10], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [4,57,38,26], ⟨0, 0, [(4,-1),(26,1),(38,1),(57,1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [4,32], ⟨0, 0, [(4,-1),(32,1)]⟩),
  (scl [163,161,49,3,44,-14], ⟨14, 1, [(3,1),(44,-1),(49,-1),(161,1),(163,-1)]⟩),
  (scl [52,161,3,44,9], ⟨0, 0, [(9,-1),(52,1)]⟩),
  (scl [75,51,49,2,35,18,9], ⟨0, 0, [(2,1),(9,-1),(18,-1),(35,1),(49,1),(51,1),(75,-1)]⟩),
  (scl [142,3,18,-26], ⟨26, 1, [(3,1),(18,1),(142,-1)]⟩),
  (scl [142,3,-29], ⟨29, 1, [(3,-1),(142,1)]⟩),
  (scl [59,-2,44,8], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  (scl [-61,44,2,24], ⟨61, 1, [(2,1),(24,-1),(44,-1)]⟩),
  (scl [5,32], ⟨0, 0, [(5,-1),(32,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [41,10], ⟨0, 0, [(10,-1),(41,1)]⟩),
  (scl [40,34], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [25,14,-28], ⟨28, 1, [(14,1),(25,-1)]⟩),
  (scl [37,18,-35], ⟨35, 1, [(18,1),(37,-1)]⟩),
  (scl [35,15], ⟨0, 0, [(15,-1),(35,1)]⟩),
  (scl [63,10,190], ⟨0, 0, [(10,1),(63,1),(190,-1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [62,49,10,190], ⟨0, 0, [(10,1),(49,1),(62,1),(190,-1)]⟩),
  (scl [60,10,190], ⟨0, 0, [(10,1),(60,1),(190,-1)]⟩),
  (scl [42,15], ⟨0, 0, [(15,-1),(42,1)]⟩),
  (scl [51,10,-26], ⟨26, 1, [(10,1),(51,-1)]⟩),
  (scl [-60,163,10], ⟨60, 1, [(10,-1),(163,1)]⟩),
  (scl [10,6], ⟨0, 0, [(6,-1),(10,1)]⟩),
  (scl [52,35,18], ⟨0, 0, [(35,-1),(52,1)]⟩),
  (scl [75,142,42,38], ⟨0, 0, [(38,1),(42,1),(75,1),(142,-1)]⟩),
  (scl [9,6], ⟨0, 0, [(6,-1),(9,1)]⟩),
  (scl [41,15], ⟨0, 0, [(15,-1),(41,1)]⟩),
  (scl [73,3,45,9], ⟨0, 0, [(9,-1),(45,1),(73,1)]⟩),
  (scl [34,15], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [146,142,8,-17], ⟨17, 1, [(8,-1),(142,-1),(146,1)]⟩),
  (scl [51,47,41,38], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [73,51,47], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [11,6], ⟨0, 0, [(6,-1),(11,1)]⟩),
  (scl [5,49,-220], ⟨220, 1, [(5,1),(49,1)]⟩),
  (scl [51,58,44,14,9,-211], ⟨211, 1, [(9,1),(14,1),(44,1),(51,-1),(58,1)]⟩),
  (scl [51,42,14], ⟨0, 0, [(14,-1),(42,1),(51,1)]⟩),
  (scl [72,75,44,35,14], ⟨0, 0, [(14,1),(35,-1),(72,1),(75,-1)]⟩),
  (scl [51,118,49,3,44,18], ⟨0, 0, [(3,1),(18,-1),(44,-1),(49,-1),(51,2),(118,-3)]⟩),
  (scl [51,49,3,44,18,-165], ⟨165, 1, [(3,3),(18,2),(44,-1),(49,2),(51,2)]⟩),
  (scl [51,49,3,44,18,-164], ⟨164, 1, [(3,3),(18,1),(44,1),(49,1),(51,1)]⟩),
  (scl [3,35,18,-163], ⟨163, 1, [(3,1),(18,1),(35,-1)]⟩),
  (scl [71,3,-9], ⟨9, 1, [(3,1),(71,-1)]⟩),
  (scl [68,142,49,3,44,35,14], ⟨0, 0, [(3,-2),(35,1),(68,1),(142,1)]⟩),
  (scl [35,6], ⟨0, 0, [(6,-1),(35,1)]⟩),
  (scl [14,6], ⟨0, 0, [(6,-1),(14,1)]⟩),
  (scl [68,2,35,29], ⟨0, 0, [(2,-1),(29,1),(35,1),(68,1)]⟩),
  (scl [56,2,35], ⟨0, 0, [(2,-1),(35,1),(56,1)]⟩),
  (scl [59,49,44,2,29,14], ⟨0, 0, [(2,1),(14,-1),(29,2),(49,-1),(59,-1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [71,95,49,44,2,35,23,14], ⟨0, 0, [(2,-1),(23,1),(35,-1),(95,1)]⟩),
  (scl [94,49,2], ⟨0, 0, [(2,-1),(49,1),(94,1)]⟩),
  (scl [71,101,49,2,23,14], ⟨0, 0, [(14,-1),(23,1),(101,-1)]⟩),
  (scl [71,100,49,44,2,23,14], ⟨0, 0, [(44,-1),(49,1),(71,1),(100,-1)]⟩),
  (scl [71,96,49,44,2,35,23,14], ⟨0, 0, [(23,1),(35,-1),(96,-1)]⟩),
  (scl [71,97,49,44,2,35,23,14], ⟨0, 0, [(23,1),(35,-1),(97,-1)]⟩),
  (scl [68,78,49,44,2,35,23,14], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [70,95,49,44,2,35,23,14], ⟨0, 0, [(2,-1),(23,1),(35,-1),(95,1)]⟩),
  (scl [70,101,49,2,23,14], ⟨0, 0, [(14,-1),(23,1),(101,-1)]⟩),
  (scl [70,100,49,44,2,23,14], ⟨0, 0, [(44,-1),(70,1),(100,-1)]⟩),
  (scl [70,96,49,44,2,35,23,14], ⟨0, 0, [(23,1),(35,-1),(96,-1)]⟩),
  (scl [70,97,44,2,35,23,14], ⟨0, 0, [(23,1),(35,-1),(97,-1)]⟩),
  (scl [70,14,190], ⟨0, 0, [(14,1),(70,1),(190,-1)]⟩),
  (scl [68,49,44,35,29,14,190], ⟨0, 0, [(14,1),(29,1),(68,1),(190,-1)]⟩),
  (scl [71,49,14,190], ⟨0, 0, [(14,1),(49,1),(71,1),(190,-1)]⟩),
  (scl [24,220], ⟨0, 0, [(24,1),(220,-1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [5,25], ⟨0, 0, [(5,-1),(25,1)]⟩),
  (scl [44,22,220], ⟨0, 0, [(22,1),(220,-1)]⟩),
  (scl [23,220], ⟨0, 0, [(23,1),(220,-1)]⟩),
  (scl [33,15], ⟨0, 0, [(15,-1),(33,1)]⟩),
  (scl [74,51,49,44,2,37,25,15], ⟨0, 0, [(2,-3),(15,-1),(37,-1),(44,-1),(49,3),(51,3),(74,4)]⟩),
  (scl [26,15,-28], ⟨28, 1, [(15,1),(26,-1)]⟩),
  (scl [75,51,49,44,2,33,23,18], ⟨0, 0, [(2,1),(18,-1),(23,-1),(33,1),(75,-1)]⟩),
  (scl [75,51,49,44,2,35,25,18], ⟨0, 0, [(2,1),(25,-1),(44,-1),(51,1),(75,-1)]⟩),
  (scl [32,26,18], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [51,49,44,27,18], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [51,65,49,44,2,33,23,18], ⟨0, 0, [(2,-1),(23,1),(33,-1),(49,1),(65,1)]⟩),
  (scl [71,51,49,44,2,33,23,18], ⟨0, 0, [(2,1),(18,-1),(23,-1),(33,1),(44,1),(49,-1),(71,-1)]⟩),
  (scl [70,51,49,44,2,33,23,18], ⟨0, 0, [(2,1),(18,-1),(23,-1),(33,1),(44,1),(70,-1)]⟩),
  (scl [64,49,2,38,29,17], ⟨0, 0, [(2,1),(17,-2),(29,3),(49,-2),(64,1)]⟩),
  (scl [71,49,2,29,17], ⟨0, 0, [(2,1),(17,-1),(29,1),(49,-1),(71,-1)]⟩),
  (scl [2,38,23], ⟨0, 0, [(2,-1),(23,1),(38,1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [51,69,104,49,2,33,23,17], ⟨0, 0, [(23,1),(33,-1),(51,1),(69,-1),(104,-1)]⟩),
  (scl [71,51,104,49,2,33,23,17], ⟨0, 0, [(2,1),(17,-1),(49,-1),(51,1),(104,-1)]⟩),
  (scl [32,24], ⟨0, 0, [(24,-1),(32,1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [105,35,24], ⟨0, 0, [(24,1),(35,-1),(105,-1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [47,26,9], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [-67,3,26], ⟨67, 1, [(3,1),(26,-1)]⟩),
  (scl [4,38,-163], ⟨163, 1, [(4,1),(38,1)]⟩),
  (scl [71,-3,9], ⟨3, 1, [(9,1),(71,1)]⟩),
  (scl [67,-71,29,18,9], ⟨71, 1, [(9,-1),(18,1),(29,-1),(67,1)]⟩),
  (scl [62,68,18,9], ⟨0, 0, [(9,-1),(18,1),(62,-1),(68,1)]⟩),
  (scl [51,96,49,2,38,9], ⟨0, 0, [(2,1),(9,-1),(38,-1),(49,1),(51,1),(96,-1)]⟩),
  (scl [100,49,2,38,9], ⟨0, 0, [(2,1),(9,-1),(38,-1),(49,1),(100,-1)]⟩),
  (scl [101,17,9], ⟨0, 0, [(9,-1),(17,1),(101,1)]⟩),
  (scl [51,95,49,2,38,9], ⟨0, 0, [(2,1),(9,-2),(38,-1),(49,1),(51,1),(95,1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [51,98,49,38,17,9], ⟨0, 0, [(9,-1),(17,1),(98,1)]⟩),
  (scl [51,97,2,38,17], ⟨0, 0, [(2,-1),(17,1),(38,1),(51,-1),(97,1)]⟩),
  (scl [46,26,9], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [47,44,26], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [33,11], ⟨0, 0, [(11,-1),(33,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,1)]⟩),
  (scl [24,11], ⟨0, 0, [(11,-1),(24,1)]⟩),
  (scl [23,11], ⟨0, 0, [(11,-1),(23,1)]⟩),
  (scl [25,11], ⟨0, 0, [(11,-1),(25,1)]⟩),
  (scl [51,46,32,11], ⟨0, 0, [(11,-1),(32,1),(46,1)]⟩),
  (scl [51,46,37,11], ⟨0, 0, [(11,-1),(46,1)]⟩),
  (scl [26,11], ⟨0, 0, [(11,-1),(26,1)]⟩),
  (scl [51,78,55,142,49,38], ⟨0, 0, [(38,2),(49,-1),(51,1),(55,1),(78,2),(142,-1)]⟩),
  (scl [51,68,49,2,38,9], ⟨0, 0, [(2,-1),(9,1),(38,2),(49,-1),(51,-1),(68,1)]⟩),
  (scl [51,49,42,30,8], ⟨0, 0, [(8,1),(30,1),(42,-1),(49,-1),(51,-1)]⟩),
  (scl [44,32,10], ⟨0, 0, [(10,-1),(32,1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  (scl [74,44,2,37,26], ⟨0, 0, [(26,-1),(74,1)]⟩),
  (scl [4,-78,10], ⟨78, 1, [(4,1),(10,-1)]⟩),
  (scl [72,51,3,35], ⟨0, 0, [(3,-1),(35,1),(51,1),(72,1)]⟩),
  (scl [51,53,35], ⟨0, 0, [(35,-1),(53,1)]⟩),
  (scl [52,51,3,44,35,25,9], ⟨0, 0, [(9,-1),(52,1)]⟩),
  (scl [51,58,120,3,44,35,25,9], ⟨0, 0, [(51,1),(58,-1),(120,-1)]⟩),
  (scl [51,58,118,3,44,35,25,9], ⟨0, 0, [(51,1),(58,-1),(118,-1)]⟩),
  (scl [51,40,15], ⟨0, 0, [(15,-1),(40,1)]⟩),
  (scl [51,53,49,15], ⟨0, 0, [(15,-1),(53,1)]⟩),
  (scl [70,51,58,104,49,3,44,15], ⟨0, 0, [(44,-1),(49,-1),(51,1),(70,1),(104,-1)]⟩),
  (scl [70,51,58,102,49,3,44,15], ⟨0, 0, [(3,-1),(51,1),(58,-1),(102,1)]⟩),
  (scl [70,55,49,44,15], ⟨0, 0, [(15,-1),(55,1)]⟩),
  (scl [70,52,51,49,44,15], ⟨0, 0, [(15,-1),(52,1)]⟩),
  (scl [51,104,49,2,15,9], ⟨0, 0, [(2,2),(9,-1),(15,-1),(49,-1),(51,1),(104,-2)]⟩),
  (scl [51,55,49,44,37,15], ⟨0, 0, [(15,-1),(55,1)]⟩),
  (scl [51,56,78,49,44,37,15], ⟨0, 0, [(44,-1),(56,1),(78,-1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  (scl [74,51,56,49,44,37,15], ⟨0, 0, [(15,-1),(74,1)]⟩),
  (scl [51,54,49,44,37,15], ⟨0, 0, [(15,-1),(54,1)]⟩),
  (scl [62,51,68,49,44,37,15], ⟨0, 0, [(37,1),(51,-1),(62,-1),(68,1)]⟩),
  (scl [74,62,51,49,44,37,15], ⟨0, 0, [(15,-1),(62,1),(74,1)]⟩),
  (scl [57,51,65,49,44,37,15], ⟨0, 0, [(37,-1),(44,3),(49,3),(51,-1),(57,1),(65,4)]⟩),
  (scl [60,74,51,49,44,37,15], ⟨0, 0, [(15,-1),(60,1),(74,1)]⟩),
  (scl [71,57,51,49,44,37,15], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [74,63,51,49,44,37,15], ⟨0, 0, [(15,-1),(63,1),(74,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [75,51,117,49,24,8,183], ⟨0, 0, [(8,2),(51,1),(117,-1),(183,-1)]⟩),
  (scl [51,120,49,34,24,18,8], ⟨0, 0, [(18,-1),(34,1),(120,-1)]⟩),
  (scl [51,119,49,24,18,8], ⟨0, 0, [(18,-1),(24,1),(49,-1),(51,2),(119,-3)]⟩),
  (scl [51,58,117,49,34,24,18,8], ⟨0, 0, [(51,1),(58,-1),(117,-1)]⟩),
  (scl [52,51,49,34,24,18,8], ⟨0, 0, [(8,-1),(52,1)]⟩),
  (scl [75,62,51,161,49,35], ⟨0, 0, [(35,1),(49,3),(51,3),(62,2),(75,-2),(161,-1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  (scl [60,75,51,161,49,35], ⟨0, 0, [(35,1),(49,1),(51,3),(60,2),(75,-2),(161,-1)]⟩),
  (scl [75,57,51,49,35], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [57,51,65,161,35,18], ⟨0, 0, [(18,-1),(65,1)]⟩),
  (scl [63,51,78,161,49,35], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [56,78,161,49,35], ⟨0, 0, [(35,1),(49,1),(56,3),(78,-3),(161,-1)]⟩),
  (scl [51,55,164,161,49,18,9], ⟨0, 0, [(9,-6),(18,3),(49,6),(51,6),(55,3),(161,-4),(164,1)]⟩),
  (scl [51,53,164,161,49,18,9], ⟨0, 0, [(9,-1),(53,1)]⟩),
  (scl [52,51,18,10], ⟨0, 0, [(10,-1),(52,1)]⟩),
  (scl [4,58,49,26,18,10,190], ⟨0, 0, [(18,1),(26,-1),(58,-1)]⟩),
  (scl [53,49,26,18,10,190], ⟨0, 0, [(10,-1),(18,2),(26,-2),(49,-1),(53,1)]⟩),
  (scl [59,49,26,18,10,190], ⟨0, 0, [(10,-1),(18,1),(26,-1),(49,-1),(59,-1),(190,1)]⟩),
  (scl [4,54,49,26,18,10,190], ⟨0, 0, [(10,-1),(54,1)]⟩),
  (scl [4,57,49,26,18,10,190], ⟨0, 0, [(18,2),(26,-1),(57,1),(190,-1)]⟩),
  (scl [76,63,51,49,44,18,14], ⟨0, 0, [(44,-1),(51,1),(63,1),(76,-1)]⟩),
  (scl [62,51,102,49,44,18,8], ⟨0, 0, [(8,1),(18,-2),(62,1),(102,1)]⟩),
  (scl [62,51,104,44,8], ⟨0, 0, [(44,-1),(51,1),(62,1),(104,-1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  (scl [62,51,103,49,44,18,8], ⟨0, 0, [(8,1),(18,-1),(62,1),(103,-1)]⟩),
  (scl [76,51,56,49,44,18,14], ⟨0, 0, [(44,-1),(56,1),(76,-1)]⟩),
  (scl [60,51,102,49,44,18,8], ⟨0, 0, [(8,1),(18,-2),(60,1),(102,1)]⟩),
  (scl [60,51,104,49,44,8], ⟨0, 0, [(44,-1),(49,-1),(51,1),(60,1),(104,-1)]⟩),
  (scl [60,51,103,49,44,18,8], ⟨0, 0, [(8,1),(18,-1),(60,1),(103,-1)]⟩),
  (scl [51,161,49,44,-18], ⟨18, 1, [(44,-1),(49,-1),(51,-1),(161,1)]⟩),
  (scl [120,49,3,44,35,14,211], ⟨0, 0, [(3,1),(14,1),(120,-1),(211,-1)]⟩),
  (scl [118,49,3,44,35,14,211], ⟨0, 0, [(3,1),(35,-1),(49,-1),(118,-1)]⟩),
  (scl [52,49,3,44,14,9], ⟨0, 0, [(3,-1),(52,1)]⟩),
  (scl [65,14], ⟨0, 0, [(14,-1),(65,1)]⟩),
  (scl [52,49,24,14,8], ⟨0, 0, [(8,-1),(52,1)]⟩),
  (scl [71,51,58,104,49,24,14], ⟨0, 0, [(14,-1),(24,1),(49,-1),(51,2),(104,-2)]⟩),
  (scl [51,58,102,49,24,14,8], ⟨0, 0, [(8,1),(14,-2),(51,1),(58,-1),(102,1)]⟩),
  (scl [58,103,49,35,24,14,8], ⟨0, 0, [(8,1),(35,-1),(103,-1)]⟩),
  (scl [70,58,104,49,35,24,14], ⟨0, 0, [(24,1),(35,-1),(104,-1)]⟩),
  (scl [57,3,18], ⟨0, 0, [(3,-1),(18,1),(57,1)]⟩)
]
noncomputable def conflictTableC49 : List (Clause × Conflict) := [
  (scl [30,9,-127], ⟨127, 1, [(9,1),(30,1)]⟩),
  (scl [75,142,44,35], ⟨0, 0, [(35,-1),(44,-1),(75,-1),(142,1)]⟩),
  (scl [77,142,3,44,14,183], ⟨0, 0, [(14,-1),(77,-1),(142,1)]⟩),
  (scl [73,142,3,44,14,183], ⟨0, 0, [(3,-2),(14,-1),(44,-2),(73,1),(142,4),(183,-1)]⟩),
  (scl [51,29,15,9], ⟨0, 0, [(9,1),(15,-1),(29,1),(51,-1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48,conflictTableC49].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [228],[267,7]),
  (scl [-48],[269,297]),
  (scl [-79],[269,300]),
  (scl [-80],[269,301]),
  (scl [-74,-17],[269,304]),
  (scl [-72,-56],[269,320]),
  (scl [-63,-68,-29],[269,321]),
  (scl [-60,-67,-29],[269,322]),
  (scl [-63,-67],[269,323]),
  (scl [-35,-13],[269,324]),
  (scl [-44,-13,-8],[268,326]),
  (scl [-141,-34,-13,20],[269,329]),
  (scl [-55,-17],[269,270,330]),
  (scl [-75,-63,-13],[269,331]),
  (scl [-63,-81,-25,-8],[269,344]),
  (scl [-66,-17],[269,347]),
  (scl [-29,-18,-13],[269,355]),
  (scl [-26,-13],[269,356]),
  (scl [-31,-18,-9],[269,364]),
  (scl [-26,-14],[269,366]),
  (scl [-27,-9],[269,367]),
  (scl [-55,-14],[269,370]),
  (scl [-71,-57,-44,-14],[269,371]),
  (scl [-58,-18,-14],[269,372]),
  (scl [-52,-18,-14],[269,373]),
  (scl [-44,-25,-18,-9,161],[269,376]),
  (scl [-29,-18,-14],[269,378]),
  (scl [-2,-8],[270,406])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-163,-44,-9],[270,414]),
  (scl [-18,-14,37],[269,417]),
  (scl [-102,-2],[269,424]),
  (scl [-103,-2],[269,425]),
  (scl [-104,-161,-2],[269,427]),
  (scl [-26,-8],[269,431]),
  (scl [-67,-2,-38,-25],[269,432]),
  (scl [-78,-142,-18],[269,434]),
  (scl [-35,-10],[269,438]),
  (scl [-81,-18,-14],[270,450]),
  (scl [-59,-42,-20],[270,472]),
  (scl [-46,-20],[269,478]),
  (scl [-105,-22],[269,479]),
  (scl [-104,-22],[269,480]),
  (scl [-105,-37,-18,-14],[268,482]),
  (scl [-120,-44,-34,-18,-13],[269,487]),
  (scl [-119,-44,-34,-18,-13],[269,488]),
  (scl [-58,-102,-23],[269,489]),
  (scl [-58,-104,-44,-34,-23,-18,-13],[269,490]),
  (scl [-58,-103,-23],[269,491]),
  (scl [-58,-86,-44,-34,-22,-18,-13],[269,492]),
  (scl [-58,-83,-44,-34,-22,-18,-13],[269,493]),
  (scl [-87,-44,-34,-22,-18,-13],[269,495]),
  (scl [-58,-88,-44,-34,-22,-18,-13],[269,496]),
  (scl [-58,-89,-44,-34,-22,-18,-13],[269,497]),
  (scl [-93,-44,-34,-22,-18,-13],[269,498]),
  (scl [-58,-91,-44,-22,-18,-13],[269,499]),
  (scl [-58,-82,-44,-34,-22,-18,-13],[269,501])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-116,-44,-24],[269,502]),
  (scl [-102,-55,-23,-18],[269,503]),
  (scl [-104,-55,-44,-34,-23,-18,-13],[269,504]),
  (scl [-103,-55,-23,-18],[269,505]),
  (scl [-91,-55,-44,-22,-13],[269,506]),
  (scl [-83,-55,-44,-34,-22,-18,-13],[269,507]),
  (scl [-86,-55,-44,-34,-22,-18,-13],[269,509]),
  (scl [-88,-55,-44,-34,-22,-18,-13],[269,510]),
  (scl [-89,-55,-44,-34,-22,-18,-13],[269,511]),
  (scl [-90,-55,-44,-34,-22,-18,-13],[269,512]),
  (scl [-82,-55,-44,-34,-22,-18,-13],[269,514]),
  (scl [-24,-13],[268,517]),
  (scl [-102,-142,-22],[269,518]),
  (scl [-103,-142,-22],[269,519]),
  (scl [91,-85],[269,521]),
  (scl [-102,-37,-23],[269,524]),
  (scl [-104,-44,-37,-23,-13],[269,525]),
  (scl [-76,-63,-44,-37,-13],[269,526]),
  (scl [-60,-96,-22,-13],[269,529]),
  (scl [-60,-97,-44,-37,-22,-13],[269,530]),
  (scl [-60,-95,-22,-13],[269,531]),
  (scl [-70,-2,-17],[268,538]),
  (scl [-69,-20,-17],[269,539]),
  (scl [-47,-17],[269,541]),
  (scl [-81,-2,-30,-13],[269,559]),
  (scl [-60,-75,-37],[269,562]),
  (scl [-105,-23,-13],[269,563]),
  (scl [-75,-42,-13],[270,565])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-78,-17,-13],[270,566]),
  (scl [-62,-13],[262,568]),
  (scl [-60,-81,-141,-13],[269,576]),
  (scl [-56,-81,-37,-20,-13],[269,577]),
  (scl [-54,-42,-37],[269,578]),
  (scl [-47,-37,-25,-13,-8],[269,579]),
  (scl [-71,-57,-37,-25,-20,-13,-8],[269,580]),
  (scl [-142,-2],[268,581]),
  (scl [-163,-141,-47,-25,-183],[269,582]),
  (scl [-58,-42,-34],[269,587]),
  (scl [-116,-3],[269,588]),
  (scl [-117,-3],[269,589]),
  (scl [-3,-42,-34,-30,-13],[269,590]),
  (scl [-42,-34,-29],[269,591]),
  (scl [-68,-3,-34],[269,592]),
  (scl [-70,55,-44,-13],[269,594]),
  (scl [-83,-55,-44,-2,-34,-29,-13],[269,597]),
  (scl [-87,-55,-44,-2,-34,-29,-13],[269,598]),
  (scl [-89,-55,-44,-2,-34,-29,-13],[269,600]),
  (scl [-92,-55,-44,-2,-34,-29,-13],[269,602]),
  (scl [-84,-55,-44,-2,-34,-29,-13],[269,603]),
  (scl [-91,-55,-44,-2,-34,-29,-13],[269,605]),
  (scl [-90,-55,-44,-2,-34,-29,-13],[269,606]),
  (scl [-68,-78,-44,-2,-34,-23,-13],[269,607]),
  (scl [-71,-104,-44,-2,-23,-13],[269,608]),
  (scl [-72,-75,-44,-2,-34,-23,-13],[269,609]),
  (scl [-42,-2,-34,-23],[269,610]),
  (scl [-47,-44,-34],[269,612])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-118,-49,-44,-2,-18,-13],[269,615]),
  (scl [-57,-49,-2,-13],[269,616]),
  (scl [-27,-13],[269,618]),
  (scl [-43],[269,619]),
  (scl [-68,-58,-44,-34,-18,-13],[269,636]),
  (scl [-72,-58,-44,-34,-18,-13],[269,637]),
  (scl [78,-55,-13],[269,638]),
  (scl [-44,-34,-18,-13,161],[269,639]),
  (scl [-60,-81,-44,-34,-18,-13],[269,640]),
  (scl [-75,-57,-34,-13],[269,641]),
  (scl [-75,-142,-34,-13,141],[269,642]),
  (scl [-34,-20,-13,141],[269,649]),
  (scl [-17,42],[269,655]),
  (scl [-64,-20,-17],[269,656]),
  (scl [-3,-42,-37,-20,-9],[270,671]),
  (scl [-53,-20,-14],[269,724]),
  (scl [-56,-3,-14],[269,725]),
  (scl [-30,-20,-14],[269,729]),
  (scl [-52,-20,-14],[269,731]),
  (scl [-58,-20,-14],[269,732]),
  (scl [-66,-14],[269,733]),
  (scl [-56,-68,-20,-14],[269,734]),
  (scl [-60,-72,-20,-14],[269,735]),
  (scl [-142,-49,-3,-35,-9],[269,738]),
  (scl [-37,-20,-14],[269,743]),
  (scl [-38,-20,-10],[269,753]),
  (scl [-64,-142,-49,-20,-14],[269,755]),
  (scl [-59,-20,-14],[269,756])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-49,-41],[266,760]),
  (scl [-81,-161,-142],[269,766]),
  (scl [-105,-2,142],[269,768]),
  (scl [-73,-45,-2,-29,-20,-14],[269,769]),
  (scl [-30,-20,-8],[269,774]),
  (scl [-73,-62,-45,-20,-14],[269,776]),
  (scl [-3,-45,-20,-183,184],[269,777]),
  (scl [-3,-45,-20,-14,-183,185],[269,778]),
  (scl [-3,-45,-20,-183,182],[269,779]),
  (scl [-31,-20,-9],[269,782]),
  (scl [-52,-142,-49,-44,-34,-20],[269,788]),
  (scl [-60,-142,-49,-34,-20],[269,789]),
  (scl [-63,-142,-49,-34,-20],[269,790]),
  (scl [-62,-142,-49,-44,-20],[269,791]),
  (scl [-63,-142,-49,-44,-37,-20],[269,792]),
  (scl [-5,-142,-49,-44,-20],[269,793]),
  (scl [-54,-142,-49,-3,-44,-20],[269,794]),
  (scl [-60,-142,-44,-20],[269,795]),
  (scl [-58,-142,-49,-3,-20],[269,796]),
  (scl [-52,-142,-49,-44,-20,-206],[269,797]),
  (scl [-72,-42,-2],[269,806]),
  (scl [-47,-14],[269,819]),
  (scl [-127],[269,267,830]),
  (scl [-78,-81,-45],[269,841]),
  (scl [-81,-44,-2,-9],[269,842]),
  (scl [-70,-54],[264,845]),
  (scl [-75,-3,-38,-25],[269,854]),
  (scl [-75,-62,-49,-37],[269,856])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-4,-56,-10],[269,857]),
  (scl [-4,-49,-37,-10],[270,858]),
  (scl [-4,75,-10],[269,859]),
  (scl [-49,-32,-15],[269,864]),
  (scl [-58,-119,-3,-44,-9],[269,866]),
  (scl [75,-3,-44,-25],[269,867]),
  (scl [-74,-14],[269,869]),
  (scl [-75,-163,-49,-3],[269,270,872]),
  (scl [-75,44,-49,-3,-9],[269,874]),
  (scl [-75,-2,-10],[269,875]),
  (scl [-75,-49,-2,-35,-18,-9],[269,882]),
  (scl [-44,-2,-24],[270,886]),
  (scl [-36],[269,888]),
  (scl [-25,-14],[268,891]),
  (scl [-10,26],[269,898]),
  (scl [-47,-41,-38],[269,908]),
  (scl [-73,-47],[269,909]),
  (scl [-58,-44,-14,-9,211],[269,913]),
  (scl [-42,-14],[269,914]),
  (scl [-118,-49,-3,-44,-18],[269,916]),
  (scl [-49,-3,-44,-18,165],[269,917]),
  (scl [-49,-3,-44,-18,164],[269,918]),
  (scl [-74,-49,-44,-2,-37,-25,-15],[269,947]),
  (scl [-26,-15],[268,948]),
  (scl [-75,-49,-44,-2,-33,-23,-18],[269,949]),
  (scl [-75,-49,-44,-2,-35,-25,-18],[269,950]),
  (scl [-49,-44,-27,-18],[269,952]),
  (scl [-65,-49,-44,-2,-33,-23,-18],[269,953])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-71,-49,-44,-2,-33,-23,-18],[269,954]),
  (scl [-70,-49,-44,-2,-33,-23,-18],[269,955]),
  (scl [-69,-104,-49,-2,-33,-23,-17],[269,959]),
  (scl [-71,-104,-49,-2,-33,-23,-17],[269,960]),
  (scl [-96,-49,-2,-38,-9],[269,971]),
  (scl [-95,-49,-2,-38,-9],[269,974]),
  (scl [-98,-49,-38,-17,-9],[269,975]),
  (scl [-97,-2,-38,-17],[269,976]),
  (scl [-46,-32,-11],[269,984]),
  (scl [-46,-37,-11],[269,985]),
  (scl [-78,-55,-142,-49,-38],[269,987]),
  (scl [-68,-49,-2,-38,-9],[269,988]),
  (scl [-49,-42,-30,-8],[269,989]),
  (scl [-72,-3,-35],[269,993]),
  (scl [-53,-35],[269,994]),
  (scl [-52,-3,-44,-35,-25,-9],[269,995]),
  (scl [-58,-120,-3,-44,-35,-25,-9],[269,996]),
  (scl [-58,-118,-3,-44,-35,-25,-9],[269,997]),
  (scl [-40,-15],[269,998]),
  (scl [-53,-49,-15],[269,999]),
  (scl [-70,-58,-104,-49,-3,-44,-15],[269,1000]),
  (scl [-70,-58,-102,-49,-3,-44,-15],[269,1001]),
  (scl [-70,-52,-49,-44,-15],[269,1003]),
  (scl [-104,-49,-2,-15,-9],[269,1004]),
  (scl [-55,-49,-44,-37,-15],[269,1005]),
  (scl [-56,-78,-49,-44,-37,-15],[269,1006]),
  (scl [-74,-56,-49,-44,-37,-15],[269,1007]),
  (scl [-54,-49,-44,-37,-15],[269,1008])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-62,-68,-49,-44,-37,-15],[269,1009]),
  (scl [-74,-62,-49,-44,-37,-15],[269,1010]),
  (scl [-57,-65,-49,-44,-37,-15],[269,1011]),
  (scl [-60,-74,-49,-44,-37,-15],[269,1012]),
  (scl [-71,-57,-49,-44,-37,-15],[269,1013]),
  (scl [-74,-63,-49,-44,-37,-15],[269,1014]),
  (scl [-75,-117,-49,-24,-8,-183],[269,1017]),
  (scl [-120,-49,-34,-24,-18,-8],[269,1018]),
  (scl [-119,-49,-24,-18,-8],[269,1019]),
  (scl [-58,-117,-49,-34,-24,-18,-8],[269,1020]),
  (scl [-52,-49,-34,-24,-18,-8],[269,1021]),
  (scl [-75,-62,-161,-49,-35],[269,1022]),
  (scl [-60,-75,-161,-49,-35],[269,1023]),
  (scl [-75,-57,-49,-35],[269,1024]),
  (scl [-57,-65,-161,-35,-18],[269,1025]),
  (scl [-63,-78,-161,-49,-35],[269,1026]),
  (scl [-55,-164,-161,-49,-18,-9],[269,1028]),
  (scl [-53,-164,-161,-49,-18,-9],[269,1029]),
  (scl [-52,-18,-10],[269,1030]),
  (scl [-76,-63,-49,-44,-18,-14],[269,1036]),
  (scl [-62,-102,-49,-44,-18,-8],[269,1037]),
  (scl [-62,-104,-44,-8],[269,1038]),
  (scl [-62,-103,-49,-44,-18,-8],[269,1039]),
  (scl [-76,-56,-49,-44,-18,-14],[269,1040]),
  (scl [-60,-102,-49,-44,-18,-8],[269,1041]),
  (scl [-60,-104,-49,-44,-8],[269,1042]),
  (scl [-60,-103,-49,-44,-18,-8],[269,1043]),
  (scl [-161,-49,-44,18],[269,1044])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-71,-58,-104,-49,-24,-14],[269,1050]),
  (scl [-58,-102,-49,-24,-14,-8],[269,1051]),
  (scl [-30,-9],[1222,1055]),
  (scl [-29,-15,-9],[269,1059]),
  (scl [-42,230,223,-142,-49,-20],[262,1240,786,1151,719,716,457,473,763,449,1215,2,537,693,884,668,1157,9]),
  (scl [-3,44,224,-75,67,-49,11],[263,401,966,1236,1242,3]),
  (scl [-4,225,224,15,11],[263,264,402,409,536,3,4,360]),
  (scl [-5,224,11],[263,403,445,754,3]),
  (scl [-40,225,15],[264,287,420,4]),
  (scl [-14,15,-49,-142,225,224,223],[262,263,1151,360,383,446,923,727,1318,2,873,401,3]),
  (scl [-13,2,224,223],[263,262,275,349,536,540,583,805,3,2,401]),
  (scl [15,-49,-142,225,224,223],[264,1151,1322,1321,4]),
  (scl [-15,49,232],[1061,849,850,11]),
  (scl [-46,15,231,225,224],[264,1175,263,1320,486,613,614,801,848,4,10,275,805,1070,3]),
  (scl [-47,15,225,224,223],[264,263,1221,839,4,275,349,1322,3,1087]),
  (scl [-13,224,223],[263,275,349,805,1322,3,1087]),
  (scl [-8,4,6,5,223],[262,401,1087,2]),
  (scl [-9,-37,-44,5,6,223,-81],[262,409,1088,1224,549,2]),
  (scl [-15,226],[266,291,361,5]),
  (scl [-14,226,-81],[266,289,1097,5]),
  (scl [-8,-17,223],[692,554,402,1328]),
  (scl [75,77,73,-17,236,76],[1184,1064,715,14]),
  (scl [-17,230,236,-225,223,224,-227,232,-81],[1061,263,1240,262,1060,1327,306,290,296,1075,1139,554,620,1184,692,714,345,11,457,464,467,719,475,470,1332,3,368,409,712,728,973,9,380,747,1262,1333,303,1317,2,968,833,928,1260,972,1261,1137,691,1263,13,17,219]),
  (scl [-9,-44,-49,5,-18,230,223,-81],[1240,262,380,719,410,368,409,712,736,1329,1088,1224,9,2,919]),
  (scl [-3,9,67,11,224],[263,401,966,3,1242]),
  (scl [-10,-44,39,-18,230],[1240,380,1096,752,829,990,892,9]),
  (scl [230,231,236,223,224,226,-227,232,-81],[264,266,1061,1175,263,1327,1330,1331,4,1334,5,302,353,410,437,451,453,635,1319,11,452,719,10,1335,1337,3,402,1328]),
  (scl [-18,44,46,40,231,232],[1175,1061,302,353,451,10,11,452])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-17,-13,236,232,76],[1061,296,1064,1139,1184,1144,11,1143,464,467,14]),
  (scl [-2,142,-34,-44,-18,-13,240],[1090,1091,1202,813,18]),
  (scl [-2,142,-20,240],[1090,1091,1202,659,18]),
  (scl [-3,-49,-13,-17,-237,-20,-224],[268,1060,1184,1098,564,535,470,567,295,293,471,763,817,1127,688,572,552,1185,1138,714,1075,543,546,1158,751,8,573,13,172]),
  (scl [-49,-13,-17,-237,223,-20,-224],[262,268,1060,1184,763,817,1098,520,536,1127,688,572,552,692,716,535,293,295,1343,2,440,1170,1342,8,173]),
  (scl [-17,225,-75,15],[264,289,1184,4,1143]),
  (scl [42,40,231,41,45,-20],[1175,761,10]),
  (scl [-226,225,-223,-20,-224],[1060,1061,1063,1062,264,455,1320,1099,476,29,30,28,11,15,452,1200,762,1346,759,1246,1143,4]),
  (scl [-22,-60,239,-49,-13,-17,-20],[809,808,535,470,1184,763,468,657,477,1134,1135,1136,17]),
  (scl [-49,142,-13,-17,-223,-20,-224],[1063,1062,1060,270,268,1184,763,817,630,1145,1127,348,688,572,552,1098,1072,762,535,293,533,532,295,15,470,46,45,40,42,43,44,1340,574,1133,527,12,1348,8,1142,1131,1132,528,18]),
  (scl [-39,-13,40,-81,231,236,234,226],[1175,266,270,630,1145,348,306,313,335,337,352,421,545,718,338,10,516,302,831,1143,5,715,14,346,336,624,629,12]),
  (scl [37,-17,39,32,38,35,33,230],[1240,470,9]),
  (scl [-17,39,-13,76,15,230,236,225],[1222,547,544,1069,277,1064,1345,1144,1351,474,339,328,14,467]),
  (scl [-3,30,31,25,29,27,24,26,229],[268,543,611,8]),
  (scl [-34,76,231,-227,-8,-223,-13],[1222,1175,268,1060,266,1070,558,278,276,1174,1127,1077,287,271,280,284,328,462,906,647,10,302,1268,8,76,97,99,56,5,1352]),
  (scl [-37,-47,229,-8,-13],[1222,268,558,278,276,1174,1127,1077,426,443,1149,8]),
  (scl [-229,-45,-9,4,-14,-226,-232,223,5,-20],[1060,1063,1062,262,716,248,249,15,652,400,772,759,2,1342]),
  (scl [-81,-45,-9,4,-14,-226,-232,223,5,-20],[268,262,1060,365,1079,1080,1209,1241,1189,377,362,1356,8,836,716,650,306,652,400,1223,772,759,2,1203,1342,14,255]),
  (scl [142,240,-29,4,223,5,-20],[262,716,678,1342,2]),
  (scl [4,-37,-15,-44,-49,240,229,223,224],[263,268,262,584,274,1251,1242,847,1319,846,817,436,1328,3,362,365,377,1088,8,549,852,853,2,1090,1279,18]),
  (scl [-40,225],[1274,1320]),
  (scl [-42,225,13],[264,897,1246,4]),
  (scl [49,232,231,225,223,224],[1061,1324,1325,1326,11]),
  (scl [-9,-14,26,31,30,-49,229],[268,1241,362,365,1080,377,741,8]),
  (scl [-8,5,6,223],[402,1328]),
  (scl [29,31,-17,229,-9],[268,1184,688,1314,377,1080,365,362,556,8]),
  (scl [-3,54,-25,58,52,59,53,-49,57,-17,234,-9],[270,1072,418,689,873,722,749,12]),
  (scl [70,58,72,52,53,59,-24,-8,67,69,64,-49,57,65,74,66,54,55,235,234,236,76],[270,467,464,407,14,397,865,13,307,311,1016,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [58,72,76,52,53,59,-24,-8,67,69,64,-49,57,65,74,66,54,55,235,234,236],[270,1367,561,653,749,1015,12]),
  (scl [-74,57,59,-37,-44,-49,-15,234],[270,1280,1283,334,333,1275,1282,1285,1287,1289,12]),
  (scl [70,74,57,59,-24,-8,55,54,66,-37,67,69,64,53,-49,235,234,236,76],[270,334,333,467,464,407,14,397,865,1227,1141,12,307,308,742,13]),
  (scl [57,-8,-37,67,-44,-49,-15,235,234,236,76],[270,1087,885,843,1280,1283,860,334,333,369,316,1275,1369,1370,561,653,749,1015,12]),
  (scl [-57,-37,67,-44,-49,-15,235],[860,369,316,309,626,631,1286,1288,13]),
  (scl [-68,74,59,57,-37,-44,-49,-15,234,236,76],[270,1280,1283,334,333,467,464,1275,865,1284,14,382,844,1281,12]),
  (scl [-65,59,57,55,54,52,58,53,-49,234],[270,625,654,742,748,12]),
  (scl [-72,74,59,57,55,54,-37,53,-49,234,236,76],[270,334,333,467,464,308,1065,385,14,1227,1141,12]),
  (scl [-9,-59,-44],[1088,375]),
  (scl [-60,72,65,-49,236,235,67,76,-44,-18],[467,369,316,962,441,305,382,561,1016,14,13,865]),
  (scl [-63,72,65,-49,236,235,230,229,67,76,-9,-44,-18],[268,1240,851,736,467,712,377,368,1080,365,362,817,436,421,380,369,316,962,441,305,307,1015,13,1066,865,8,14,1085,844,1299,9]),
  (scl [-81,-235,3,-9,-44,-18],[265,264,262,1060,445,409,275,454,6,410,361,1097,1224,4,2,61]),
  (scl [-235,3,-49,-9,-44,-18],[265,1063,1062,1060,264,851,275,817,436,454,6,361,1379,15,218,259,4,1363]),
  (scl [-14,-78,-67,-18],[1089,392,892]),
  (scl [-62,76,236,72,65,-49,-9,-44,-18],[265,1063,1062,264,1060,262,268,851,467,445,409,377,1080,365,362,275,817,436,369,316,454,6,962,441,410,361,305,311,418,653,970,1380,13,303,391,969,14,15,1381,4,63,199,2,8,771,382]),
  (scl [-223,44,-225,-18],[265,1060,454,6,635,453,58,59,1339]),
  (scl [-224,44,-225,-18],[265,1060,454,6,635,453,120,121,1339]),
  (scl [-10,-78,5,223,75,6],[262,1230,855,863,2]),
  (scl [-236,-13,-231,-227],[1060,103,164,1327]),
  (scl [224,30,31,25,-13,-231,-18],[265,263,1060,268,1076,1174,1127,1077,349,275,454,6,437,1327,3,98,276,278,8]),
  (scl [-231,-232,225,-18],[265,1060,1063,1062,264,454,6,361,102,163,261,1327,15,4,1097]),
  (scl [223,224,27,31,-232,225,-18],[265,264,263,1063,1062,1060,268,437,1319,454,6,410,361,1327,1364,4,360,1079,1241,1097,1086,1089,3,15,426,362,365,377,258,8]),
  (scl [-223,-45,-232,-18],[265,1060,1063,1062,836,454,6,962,305,107,106,15,306,400,1223,14]),
  (scl [-232,44,225,-18],[265,1175,1060,1063,1062,454,6,962,453,353,305,302,1388,10,553,836,964,1390,1389,169,168,15,306,400,1223,14]),
  (scl [-231,31,25,-34,29,27,5,4,24,26,223,-224,-18],[265,1060,262,268,428,454,6,410,166,157,1353,2,1090,1091,440,1151,1202,18,8,617]),
  (scl [-2,142,-44,-13,-224,-49,-18],[265,1060,535,1104,1103,454,6,812,811,1341,1172,171,19]),
  (scl [-81,223,-224,232,225,-18],[265,1061,264,262,1060,635,451,11,454,6,453,410,361,1097,4,1077,1127,536,540,1174,1076,535,293,534,428,1392,1339,1179,1103,1104,1201,1393,2,1154,1155,1353,1247,161,19]),
  (scl [-3,-44,-49,-13,-224,-18],[265,1060,535,1104,1103,428,534,293,1076,1174,1127,1077,454,6,1154,1155,1353,1247,161,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-49,-13,231,223,-224,-18],[1175,262,540,536,453,410,353,302,452,10,1395,2,1151,1393]),
  (scl [-13,231,223,-224,-18],[265,1222,1061,1060,1240,454,6,635,451,277,1069,544,547,892,1396,11,328,121,1391,162,421,9]),
  (scl [-232,13,-224,-18],[265,1060,264,1063,1062,454,6,361,121,169,4,15,1097]),
  (scl [-2,240,-161,105],[1090,1091,1092,18]),
  (scl [-4,229,29,25,26,27,31,30],[268,447,448,675,8]),
  (scl [-14,-44,-49,-224,-18],[265,1063,1062,1060,262,1254,817,436,454,6,410,1079,446,1241,1097,1086,1089,15,1102,481,37,170,160,1399,1400,2,820,1353]),
  (scl [-3,67,-44,14,-49,-224,-18],[265,264,1060,1240,1254,817,436,380,719,454,6,361,693,966,670,820,1249,883,1395,868,678,4,880,118,119,549,919,1353,9,280]),
  (scl [-25,223,2,3,-49,6],[262,943,758,2]),
  (scl [-4,26,229,25,27,31,30,38,14,39,-224,-18],[265,264,1060,1240,454,6,361,536,835,879,1400,4,274,422,430,119,9]),
  (scl [-29,230,32,33,38,39,-18],[1240,274,422,430,9]),
  (scl [26,229,223,2,3,-44,14,-49,-224,-18],[265,262,264,1060,268,410,1403,1254,817,436,380,719,454,6,361,1404,2,540,669,887,912,4,945,944,119,1405,942,8]),
  (scl [-26,38,14,39,-224,-18],[265,1240,264,1060,454,6,361,281,314,1077,423,832,951,9,4,119]),
  (scl [223,2,-44,-81,14,-49,-224,-18],[265,1060,719,380,1407,391,1402,454,6,1406,158,118,1394]),
  (scl [75,-22,59,60,56,54,-34,-13,238,234,236,235,67,-44,76,77,-18],[270,1113,1110,469,632,630,1145,348,369,316,962,441,305,327,14,1159,325,385,634,12,1176,1108,1109,494,1111,1112,1114,500,1115,13,16,696]),
  (scl [-58,90,-22,-34,-13,238,-44,-18],[1113,1110,469,1108,1109,494,1111,1112,1114,500,1115,16]),
  (scl [90,57,63,-22,59,60,56,54,-34,-13,238,234,-44,-18],[270,1113,1110,469,630,1145,348,1410,12,1120,1121,508,1122,1123,1124,513,1126,16]),
  (scl [-22,59,60,56,54,-34,-13,238,234,236,235,67,-44,76,77,-18],[270,632,630,1145,348,369,316,441,1409,865,1073,1181,1411,1125,696,1159,12,13,1177]),
  (scl [-58,-23,240,-34,-13,-44,-18],[1142,1106,1105,1107,18]),
  (scl [-75,55,58,59,60,56,234,54,-34,-13],[270,630,1145,348,1073,1181,12]),
  (scl [55,58,59,60,56,76,234,236,54,-34,-13,77,-18],[270,630,1145,348,962,305,1414,14,325,634,12]),
  (scl [-223,54,25,-34,-13,229,26,27,-44,77,-224,-18],[265,1060,1063,1062,268,1179,1076,1127,817,436,454,6,37,35,36,34,38,39,15,306,391,798,1180,1201,516,1412,8,1142,1413,1415,1117,1118,1119,18]),
  (scl [-13,229,26,-44,-49,-224,-18],[1254,817,467,1127,536,540,1076,535,293,533,1416,1397,1392]),
  (scl [-34,-104,24,-2,229,26,27,31,30,-18],[268,440,280,430,617,8]),
  (scl [-23,34,-2,67,76,236,230,235,-44,-49,-18],[1240,405,380,369,316,719,467,962,441,305,466,439,442,9,1257,1255,1256,1252,13,14,385]),
  (scl [-29,230,38,39,-18],[285,834,1405]),
  (scl [-225,-44,14,-49,-224,-18],[265,1060,1063,1062,268,1240,719,380,1407,1254,817,436,467,454,6,962,305,123,21,125,118,119,126,124,15,306,391,1408,1090,1091,440,1151,1202,1239,18,1418,1419,1420,8,433,823,771,382,14,1141,1253,9]),
  (scl [-44,14,-49,-224,-18],[265,264,1060,719,454,6,361,380,1407,1421,4,1417,157,31,1397]),
  (scl [14,-49,-224,-18],[265,1175,264,1060,452,454,6,453,361,353,302,1422,1384,10,4,32,1077,1127,536,540,1174,1076,535,293,534,1392])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-49,-224,-18],[265,1063,1062,1175,1060,454,6,453,353,302,452,1423,1097,1401,15,10,165]),
  (scl [-224,-18],[265,1061,1060,454,6,635,451,1424,11,121,1388,33,1398,1397]),
  (scl [223,225,-232,-18],[264,1391,817,1425,361,1389,1327,584,4,1089]),
  (scl [225,-232,-18],[265,1060,1063,1062,264,263,1425,454,6,437,361,1391,421,1426,107,101,15,1337,1097,4,275,1070,3]),
  (scl [-44,49,-18],[1060,265,1061,1062,1063,263,268,262,635,451,11,454,6,1427,214,15,410,437,1425,1319,59,1364,198,201,380,421,436,817,1337,391,1420,3,362,365,1080,377,409,1224,374,8,2,966]),
  (scl [-45,-232,-18],[1060,265,1062,1063,454,6,1427,214,15,306,213,962,305,836,400,1223,14]),
  (scl [49,-18],[265,1061,1060,1175,454,6,635,453,451,353,302,11,1427,1428,1429,206,10]),
  (scl [-29,-9,142,72,230,235,223,-18],[262,728,409,1430,719,437,1425,1319,441,410,678,1420,2,968,747,1267,416,419,653,654,13]),
  (scl [75,-225,44,-18],[1060,265,1175,1062,1063,263,268,1240,353,453,1430,452,302,10,454,6,210,15,306,410,437,1425,1319,1383,1364,209,200,208,197,719,467,962,441,305,14,385,1095,1385,3,362,365,1080,368,377,712,728,1314,1078,736,851,1431,8,739,1403,358,435,386,968,416,840,405,9,653,1094,13]),
  (scl [-9,-78,3,68,67,230,235,229,223,-18],[262,268,1095,385,1430,437,1425,1319,441,410,362,365,1080,377,409,728,1314,1078,851,1431,968,2,8,416,840,358,653,13]),
  (scl [-78,3,68,67,234,230,235,229,223,-18],[263,262,1240,410,437,1425,1319,1364,1430,719,441,385,1433,3,1096,752,829,1242,1302,863,892,690,951,2,9,862,876,680,747,815,967,861,878,877,899,1374,561,13]),
  (scl [-10,78,3,-75,223,-18],[262,437,1425,1319,410,1237,992,2]),
  (scl [-225,44,-18],[265,1175,1060,263,262,1240,353,453,1430,452,302,10,719,437,1425,1319,454,6,441,410,1383,197,208,200,207,1364,1432,303,865,1317,1434,1435,3,368,409,712,728,736,968,2,1238,416,840,892,653,654,9,13,746]),
  (scl [223,44,-18],[265,1175,264,263,1063,1062,1060,1436,353,453,1430,452,302,10,437,1425,1319,454,6,410,361,1364,1327,4,360,1079,1097,1089,3,15,426,443,1363,257]),
  (scl [44,-18],[265,1175,1060,1063,1062,264,1430,452,1425,454,6,453,361,353,302,10,1436,1437,104,15,1097,4,535,293,534,428,1387]),
  (scl [-13,-18],[263,1438,1425,437,275,349,1070,3]),
  (scl [-57,68,67,235,-14,-18],[1048,1438,369,316,441,1082,626,631,13]),
  (scl [-60,240,-8,105,-18],[1438,1430,1308,1309,1310,18]),
  (scl [-62,240,-8,105,-18],[1438,1430,1304,1305,1306,18]),
  (scl [68,-57,-18,235,-14],[1440,570]),
  (scl [-57,235,-14,-18],[309,1443]),
  (scl [-56,236,235,234,-8,-14,-18],[1444,1438,1087,885,843,1089,892,1270,1084,1083,1048,381,1081,369,316,1430,441,305,310,1065,1307,1368]),
  (scl [-8,225,-18],[265,1062,1063,264,1060,270,361,1439,4,1089,892,1270,1102,1097,15,1084,1083,1048,381,1081,437,1425,1318,1438,369,316,1430,1319,454,6,441,410,305,1087,1328,843,885,108,111,109,110,1441,1442,1444,1445,12,308,1068,1303,1368]),
  (scl [225,-18],[265,264,1063,1062,263,1060,262,1439,1438,817,436,1430,437,1425,1319,454,6,410,361,1318,4,360,1079,1097,1089,15,1102,481,1446,3,1088,1363,549,260,100,2,1399]),
  (scl [-3,34,163,33,32,230,-18],[1240,1438,380,1430,719,549,919,9]),
  (scl [-237,223,-18],[265,1060,263,268,262,410,437,1425,1319,1364,1447,1430,1438,1254,817,436,380,719,454,6,199,205,220,1337,1420,3,362,365,368,377,409,712,1088,736,851,8,1085,1448,2,1151,1202,1399]),
  (scl [-9,223,-18],[265,1062,1063,262,1060,270,1449,15,1447,1438,1430,437,1425,1319,454,6,410,409,1376,1224,1335,2,202,1248,1249,1054,772,418,873,818,868,1300,1301,307,1016,749,1225,881,12]),
  (scl [-4,-10,-18],[1060,265,270,1447,454,6,1438,1430,719,1337,202,1242,690,1302,449,1228,894,896,895,1032,1033,1035,1031,1034,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [223,-18],[265,1063,1062,263,1060,262,1447,1438,1430,719,467,437,1425,1319,454,6,962,410,305,1364,1449,15,306,391,1450,3,1336,1337,204,1451,2,863,1237,14]),
  (scl [-52,-8,-18],[1060,265,1240,1438,843,273,350,454,6,1447,1452,57,380,1430,719,334,901,1294,9]),
  (scl [-55,-8,-18],[1060,265,1062,1063,1240,1438,843,1116,1430,1292,273,454,6,1447,1452,63,15,623,350,57,65,380,719,411,412,9,1291,643,19]),
  (scl [-58,-8,-18],[1060,265,1062,1063,1240,1438,843,1116,1430,1292,273,454,6,1447,1452,63,15,623,350,57,65,380,719,333,633,9,1291,1293,19]),
  (scl [54,60,62,57,-8,-18],[1060,265,1062,1063,270,1455,1454,1453,1438,843,707,1087,885,454,6,1447,1452,63,15,391,306,62,60,61,369,316,1430,441,305,1374,1368,308,1065,12]),
  (scl [-54,-8,-18],[1060,265,1240,1438,843,273,350,454,6,1447,1452,57,380,1430,719,315,628,892,9]),
  (scl [57,-8,-18],[1060,265,1062,1063,1240,1457,1455,1454,1453,1438,843,1116,1430,1292,707,273,1087,885,454,6,1447,1452,63,15,623,350,391,306,62,60,64,57,65,61,380,369,316,719,467,962,441,305,1374,1368,385,1375,14,408,1290,19,1291,9,963,1441,1442,1456]),
  (scl [-8,-18],[1060,265,1062,1063,1240,454,6,1447,1452,63,15,306,62,57,65,1438,380,1430,719,467,962,305,350,623,843,273,1292,1116,1458,631,407,14,398,1297,408,9,1290,1291,19]),
  (scl [35,-18],[263,1060,265,1240,1430,437,1438,719,454,6,1447,1452,57,1337,1425,1459,3,736,712,368,380,892,9]),
  (scl [-57,-18],[1062,1063,268,263,1060,265,1460,437,1438,1430,719,454,6,1447,1452,57,1337,1425,1459,3,436,362,817,1254,377,365,380,1420,56,851,8,1085,368,712,1088,736,1448,968,63,15,391,61,369,316,441,309,626,631,1298,13]),
  (scl [72,70,-18],[1062,1063,268,263,1060,265,270,454,6,1447,1452,60,1430,1460,1270,901,1438,436,437,719,57,1337,1425,1459,3,362,817,1254,377,365,380,1420,56,851,8,341,412,1376,633,1461,1374,1085,368,712,1088,736,1448,968,63,15,391,306,62,61,369,316,467,962,441,305,1377,1382,13,1378,865,12,14,1027]),
  (scl [-72,-18],[1062,1063,268,263,1060,265,270,1461,1460,1270,901,633,412,437,1438,1430,719,454,6,1447,1452,57,1337,1425,1459,3,436,362,817,1254,377,365,380,1420,56,851,8,1085,341,1376,63,15,306,62,60,467,962,305,308,1065,385,14,1295,1296,12]),
  (scl [-18],[265,1060,1063,1062,263,268,270,437,454,6,1425,1430,719,1438,380,436,817,1254,1447,1452,61,63,56,57,60,62,15,1337,1420,306,391,1459,3,362,365,377,1376,851,8,341,1460,412,633,901,1270,1461,1374,1463,1377,1382,1378,1462,12,749]),
  (scl [-227,-231,-49,-35],[266,1464,1060,264,263,457,1184,5,922,893,800,1096,1069,281,135,78,228,178,1319,1364,4,3,1314,676,1363]),
  (scl [-40,-35],[266,1464,265,1060,263,457,1184,5,922,893,800,1096,765,785,824,1320,6,112,47,3,1364]),
  (scl [-231,-227,-35],[266,1464,1060,1061,457,1184,5,910,460,1465,238,11]),
  (scl [4,142,240,229,223,-14,-20,-35],[262,1342,1241,446,658,294,922,281,279,1358,2,705,1353]),
  (scl [-63,71,235,-14,65,64,69,-20,70,66],[308,1068,651,13]),
  (scl [-56,235,71,-14,65,64,69,-20,70,66],[310,1065,1193,13]),
  (scl [-81,-9,4,-14,-45,-20,70,-35,57],[266,1464,1061,1060,268,270,377,365,362,1191,1241,446,910,460,452,11,838,836,396,745,721,685,658,294,650,457,1184,5,1270,628,627,412,281,279,306,400,1223,652,1357,86,93,94,95,8,1469,14,1205,1470,12,1067,1194,775,13]),
  (scl [-45,-9,142,-81,-14,4,5,236,229,223,-35],[268,262,1314,377,365,362,306,1241,1234,922,281,279,553,836,400,1223,8,14,678,770,2]),
  (scl [224,223,-81,225,-49,-227,-35,57],[266,1464,1175,264,263,1060,262,270,922,1069,893,4,446,1364,783,1466,1467,457,452,10,817,436,1184,5,1270,800,628,1096,412,281,1318,3,1363,1376,1224,232,230,2,1154,1155,717,1188,1047,772,418,1016,12,1245,1232,1045,1046,19]),
  (scl [-3,235,229,67,-14,-44,-49,-35],[817,436,281,1363,1048,1241,369,316,627,279,820,920,1269,1353,678,727,921,13]),
  (scl [-72,236,76,-14,-44,77,73,-35],[1234,385,915,14]),
  (scl [-68,-2,236,229,76,-14,-44,-49,-35],[268,1239,440,1241,1234,817,436,467,464,281,279,865,924,14,8,933]),
  (scl [-70,-2,239,229,-14,-44,-49,-35],[268,1239,928,833,440,1241,817,436,281,279,730,8,622,935,936,938,934,937,17]),
  (scl [-23,-71,-2,239,-14,-44,-49,-35],[928,833,622,929,930,927,932,931,17]),
  (scl [-2,239,236,235,234,229,-81,-14,-44,-49,-35,57],[268,270,464,467,306,1475,391,1048,1241,817,436,369,316,1270,628,627,412,281,279,440,1239,925,1476,1477,13,307,311,1016,1478,8,317,318,926,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [223,-81,225,-49,-227,-35,57],[266,1464,264,1175,1060,262,783,1466,1467,457,452,10,391,306,1069,893,4,1048,1241,446,817,436,369,316,467,464,1184,5,922,627,281,279,1473,133,137,138,139,142,1474,1475,1479,2,449,1400,939,941,940,13]),
  (scl [-81,225,-49,-227,-35,57],[266,1464,1175,264,1060,263,1069,893,4,1048,1234,783,1466,1467,457,452,10,817,436,369,316,467,464,1184,5,1270,800,628,627,1096,412,281,306,391,1480,27,76,80,81,82,84,1363,1475,3,1087,843,885,1049,963,1368,1313,1052,18,1053,1312,407,13,14,865]),
  (scl [225,-49,-227,-35,57],[266,1464,1175,264,1063,1062,1060,263,783,1466,1467,457,452,10,817,436,1184,5,922,893,800,1096,1069,281,4,446,1481,15,140,83,231,1364,1363,3]),
  (scl [-49,-227,-35,57],[266,1464,1175,1060,1063,1062,263,262,268,270,1467,1466,457,1184,5,1270,922,800,783,628,1096,412,281,279,452,10,436,817,1482,112,184,47,183,176,180,1319,1364,15,3,362,365,377,409,1376,1224,2,1154,1155,1195,772,418,873,678,307,1016,749,8,1271,12,1232,1272,1273,19]),
  (scl [-44,-29,-9,-81,-14,4,5,236,234,223,-35],[262,270,318,317,399,306,1234,1270,922,628,412,1376,1224,2,717,1188,418,678,677,12,1056,1057,1058,382,14]),
  (scl [-45,-9,-81,-14,4,5,236,229,223,-35],[262,306,1234,922,836,400,1223,1472,14,1151,905,2]),
  (scl [-232,-35,-227],[266,1464,1060,264,1063,1062,263,1175,268,457,1184,5,1467,1466,922,893,800,783,1096,1069,281,279,136,179,79,242,229,244,243,1319,1318,4,1364,15,1241,3,362,365,377,1314,1485,10,817,1484,8]),
  (scl [-14,-35,-227],[266,1464,1061,1175,1063,1062,1060,783,1466,1467,457,910,460,1486,11,452,10,369,316,1483,631,626,570,309,1184,5,627,1048,1082,399,13,15,245]),
  (scl [-35,-227],[1464,266,1061,1175,264,1060,1063,1062,263,262,1069,1096,457,460,783,800,893,910,922,1466,1467,1184,5,1486,11,452,1483,10,631,1487,4,112,47,183,1319,1364,15,3,409,1224,873,2]),
  (scl [-47,8,9,-44,224],[263,839,978,3,1242]),
  (scl [-46,8,9,-44,230,224,35],[263,1240,421,380,827,848,3,979,1264,1265,9]),
  (scl [-37,-11,4,6,5,-44,229,223],[268,262,986,983,982,981,817,436,274,584,8,1353,440,2]),
  (scl [-11,4,6,5,-44,229,230,223,35],[1240,268,262,817,436,421,380,804,979,981,982,983,986,1491,9,285,693,980,8,2,440]),
  (scl [4,77,73,6,5,9,67,-44,76,236,229,230,223,224,35],[263,262,1240,1364,421,380,1492,1336,3,2,752,829,1242,990,863,1237,9,14,991]),
  (scl [-37,11,6,5,-44,-81,236,229,230,232,223,224,35],[263,1061,1364,391,306,1329,1489,1490,3,11,1229,464,467,1493]),
  (scl [-32,11,8,-44,224],[263,368,990,3]),
  (scl [-33,11,8,224],[263,712,829,3]),
  (scl [11,6,5,-44,-81,236,229,230,232,223,224,35],[1240,263,1061,1364,421,380,1494,1495,1496,9,752,827,1171,3,11,736]),
  (scl [6,5,-44,-81,236,229,230,232,223,224,35],[1240,817,436,421,380,1497,804,979,983,986,1492,879,9,274,584,1400]),
  (scl [-6,224],[263,404,900,903,911,3]),
  (scl [-44,-81,236,229,230,232,223,224,35],[1061,1240,268,1499,380,421,436,817,1498,403,445,669,887,943,1319,1489,1490,804,981,982,986,11,9,912,274,584,944,8]),
  (scl [-49,42,40,44,231],[1175,452,1200,10]),
  (scl [-5,44,232,231,224],[1061,1175,824,1319,803,839,1501,11,613,614,10]),
  (scl [-46,-11,44,230,231,35],[1175,1240,979,804,803,613,614,871,1264,1265,10,9,413]),
  (scl [-37,31,30,26,25,23,24,5,6,229,223],[268,262,274,584,1353,1400,8,2,440]),
  (scl [-11,5,44,6,229,230,232,231,223,35],[1061,1240,262,268,803,804,839,979,981,982,983,986,1503,11,719,1501,363,413,826,1504,9,285,693,879,980,2,8,440]),
  (scl [-40,11,8,224],[263,785,828,3]),
  (scl [-10,40,44,-81,236,232,231],[1175,1061,306,848,889,1242,688,1501,10,11,836,400,1223,463,1244,14])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-26,-9,232],[1061,851,965,977,11]),
  (scl [-45,-47,-81,236],[1244,463,306,836,400,1223,14]),
  (scl [-47,25,26,30,24,32,23,40,33,5,44,6,-81,236,229,230,231,223,35],[1175,1240,459,1509,10,352,456,462,1243,1504,9]),
  (scl [-46,40,44,231],[1175,613,614,801,10]),
  (scl [2,3,4,223,5,6],[262,2]),
  (scl [10,9,224,11,8],[263,3]),
  (scl [14,225,15,13],[264,4]),
  (scl [17,226],[266,1464,5]),
  (scl [227,20],[265,6]),
  (scl [29,31,229,22,26,24,23,25,27,30],[268,8]),
  (scl [37,38,33,39,35,32,230,34],[1240,9]),
  (scl [45,41,42,231,44,40],[1175,10]),
  (scl [47,49,232,46],[1061,11]),
  (scl [60,62,57,54,53,234,52,58,59,55,63,56],[270,12]),
  (scl [237,81],[1062,1063,15]),
  (scl [-223,-224,-226,-225],[1060,20]),
  (scl [-223,-224,-225,-227],[1060,21]),
  (scl [-229,-223,-225,-224],[1060,22]),
  (scl [-230,-223,-225,-224],[1060,23]),
  (scl [-223,-224,-225,-232],[1060,24]),
  (scl [-223,-224,-225,-237],[1060,25]),
  (scl [-240,-224,-223,-225],[1060,26]),
  (scl [-223,-224,-227,-226],[1060,27]),
  (scl [-224,-223,-232,-226],[1060,29]),
  (scl [-236,-224,-227,-223],[1060,36]),
  (scl [-224,-237,-227,-223],[1060,37]),
  (scl [-230,-223,-224,-232],[1060,41]),
  (scl [-223,-225,-226,-227],[1060,47])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-229,-223,-225,-226],[1060,48]),
  (scl [-230,-223,-225,-226],[1060,49]),
  (scl [-225,-223,-231,-226],[1060,50]),
  (scl [-223,-225,-232,-226],[1060,51]),
  (scl [-234,-223,-225,-226],[1060,52]),
  (scl [-235,-223,-225,-226],[1060,53]),
  (scl [-236,-223,-225,-226],[1060,54]),
  (scl [-223,-225,-237,-226],[1060,55]),
  (scl [-229,-223,-225,-227],[1060,56]),
  (scl [-230,-223,-225,-227],[1060,57]),
  (scl [-223,-225,-231,-227],[1060,58]),
  (scl [-223,-225,-232,-227],[1060,59]),
  (scl [-234,-223,-225,-227],[1060,60]),
  (scl [-223,-235,-225,-227],[1060,61]),
  (scl [-236,-223,-225,-227],[1060,62]),
  (scl [-223,-225,-237,-227],[1060,63]),
  (scl [-230,-229,-223,-225],[1060,66]),
  (scl [-229,-223,-225,-232],[1060,67]),
  (scl [-230,-223,-225,-232],[1060,68]),
  (scl [-230,-234,-223,-225],[1060,69]),
  (scl [-230,-235,-223,-225],[1060,70]),
  (scl [-230,-236,-223,-225],[1060,71]),
  (scl [-230,-223,-237,-225],[1060,72]),
  (scl [-234,-223,-225,-232],[1060,73]),
  (scl [-223,-237,-225,-232],[1060,74]),
  (scl [-240,-223,-225,-232],[1060,75]),
  (scl [-223,-229,-227,-226],[1060,76]),
  (scl [-230,-223,-227,-226],[1060,77])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-223,-231,-227,-226],[1060,78]),
  (scl [-223,-232,-226,-227],[1060,79]),
  (scl [-234,-223,-227,-226],[1060,80]),
  (scl [-235,-223,-227,-226],[1060,81]),
  (scl [-236,-223,-227,-226],[1060,82]),
  (scl [-223,-237,-226,-227],[1060,83]),
  (scl [-229,-223,-226,-231],[1060,85]),
  (scl [-223,-229,-226,-232],[1060,86]),
  (scl [-230,-223,-231,-226],[1060,87]),
  (scl [-230,-223,-226,-232],[1060,88]),
  (scl [-223,-232,-231,-226],[1060,89]),
  (scl [-234,-223,-226,-231],[1060,90]),
  (scl [-235,-223,-226,-231],[1060,91]),
  (scl [-223,-237,-226,-231],[1060,92]),
  (scl [-234,-223,-232,-226],[1060,93]),
  (scl [-235,-223,-232,-226],[1060,94]),
  (scl [-236,-223,-232,-226],[1060,95]),
  (scl [-223,-237,-226,-232],[1060,96]),
  (scl [-229,-237,-223,-227],[1060,100]),
  (scl [-230,-223,-232,-227],[1060,101]),
  (scl [-223,-232,-231,-227],[1060,102]),
  (scl [-223,-237,-231,-227],[1060,104]),
  (scl [-234,-223,-227,-232],[1060,105]),
  (scl [-236,-223,-227,-232],[1060,106]),
  (scl [-223,-237,-232,-227],[1060,107]),
  (scl [-225,-224,-226,-227],[1060,112]),
  (scl [-229,-224,-225,-226],[1060,113]),
  (scl [-230,-224,-225,-226],[1060,114])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-225,-224,-231,-226],[1060,115]),
  (scl [-224,-225,-232,-226],[1060,116]),
  (scl [-224,-225,-237,-226],[1060,117]),
  (scl [-229,-224,-225,-227],[1060,118]),
  (scl [-230,-224,-225,-227],[1060,119]),
  (scl [-224,-225,-232,-227],[1060,121]),
  (scl [-234,-224,-225,-227],[1060,122]),
  (scl [-235,-224,-225,-227],[1060,123]),
  (scl [-236,-224,-225,-227],[1060,124]),
  (scl [-224,-225,-237,-227],[1060,125]),
  (scl [-240,-224,-225,-227],[1060,126]),
  (scl [-230,-229,-224,-225],[1060,127]),
  (scl [-229,-224,-225,-232],[1060,128]),
  (scl [-230,-224,-225,-232],[1060,129]),
  (scl [-230,-224,-237,-225],[1060,130]),
  (scl [-240,-224,-225,-232],[1060,131]),
  (scl [-240,-224,-225,-237],[1060,132]),
  (scl [-229,-224,-227,-226],[1060,133]),
  (scl [-230,-224,-227,-226],[1060,134]),
  (scl [-224,-231,-227,-226],[1060,135]),
  (scl [-232,-224,-227,-226],[1060,136]),
  (scl [-234,-224,-227,-226],[1060,137]),
  (scl [-235,-224,-227,-226],[1060,138]),
  (scl [-236,-224,-227,-226],[1060,139]),
  (scl [-237,-224,-227,-226],[1060,140]),
  (scl [-238,-224,-227,-226],[1060,141]),
  (scl [-240,-224,-226,-227],[1060,143]),
  (scl [-229,-224,-226,-232],[1060,144])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-230,-224,-231,-226],[1060,145]),
  (scl [-230,-224,-226,-232],[1060,146]),
  (scl [-224,-232,-226,-231],[1060,147]),
  (scl [-234,-224,-231,-226],[1060,148]),
  (scl [-235,-224,-231,-226],[1060,149]),
  (scl [-237,-224,-226,-231],[1060,150]),
  (scl [-240,-224,-231,-226],[1060,151]),
  (scl [-234,-224,-226,-232],[1060,152]),
  (scl [-235,-224,-226,-232],[1060,153]),
  (scl [-236,-224,-226,-232],[1060,154]),
  (scl [-224,-237,-232,-226],[1060,155]),
  (scl [-240,-224,-226,-232],[1060,156]),
  (scl [-229,-236,-227,-224],[1060,159]),
  (scl [-229,-224,-227,-237],[1060,160]),
  (scl [-230,-224,-232,-227],[1060,162]),
  (scl [-232,-224,-231,-227],[1060,163]),
  (scl [-234,-224,-227,-232],[1060,167]),
  (scl [-236,-224,-227,-232],[1060,168]),
  (scl [-224,-237,-232,-227],[1060,169]),
  (scl [-230,-237,-224,-232],[1060,174]),
  (scl [-240,-230,-224,-232],[1060,175]),
  (scl [-229,-225,-227,-226],[1060,176]),
  (scl [-230,-225,-227,-226],[1060,177]),
  (scl [-225,-231,-227,-226],[1060,178]),
  (scl [-232,-225,-227,-226],[1060,179]),
  (scl [-234,-225,-227,-226],[1060,180]),
  (scl [-235,-225,-227,-226],[1060,181]),
  (scl [-236,-225,-227,-226],[1060,182])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-237,-225,-227,-226],[1060,183]),
  (scl [-229,-225,-226,-232],[1060,185]),
  (scl [-229,-237,-226,-225],[1060,186]),
  (scl [-230,-225,-226,-231],[1060,187]),
  (scl [-230,-225,-226,-232],[1060,188]),
  (scl [-230,-234,-226,-225],[1060,189]),
  (scl [-230,-237,-226,-225],[1060,190]),
  (scl [-232,-225,-226,-231],[1060,191]),
  (scl [-225,-237,-226,-231],[1060,192]),
  (scl [-225,-237,-232,-226],[1060,193]),
  (scl [-240,-225,-232,-226],[1060,194]),
  (scl [-240,-237,-225,-226],[1060,195]),
  (scl [-230,-229,-227,-225],[1060,196]),
  (scl [-229,-225,-227,-232],[1060,198]),
  (scl [-229,-225,-227,-237],[1060,199]),
  (scl [-230,-225,-227,-232],[1060,201]),
  (scl [-230,-234,-227,-225],[1060,202]),
  (scl [-230,-235,-227,-225],[1060,203]),
  (scl [-234,-225,-227,-231],[1060,207]),
  (scl [-234,-225,-232,-227],[1060,211]),
  (scl [-235,-225,-232,-227],[1060,212]),
  (scl [-225,-237,-227,-232],[1060,214]),
  (scl [-234,-236,-227,-225],[1060,215]),
  (scl [-234,-225,-227,-237],[1060,216]),
  (scl [-235,-236,-227,-225],[1060,217]),
  (scl [-235,-225,-227,-237],[1060,218]),
  (scl [-230,-229,-225,-232],[1060,221]),
  (scl [-230,-229,-225,-237],[1060,222])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-229,-237,-232,-225],[1060,223]),
  (scl [-234,-230,-225,-237],[1060,224]),
  (scl [-234,-238,-230,-225],[1060,225]),
  (scl [-230,-240,-225,-237],[1060,226]),
  (scl [-230,-229,-226,-227],[1060,227]),
  (scl [-229,-231,-226,-227],[1060,228]),
  (scl [-229,-232,-227,-226],[1060,229]),
  (scl [-229,-237,-227,-226],[1060,231]),
  (scl [-230,-232,-227,-226],[1060,233]),
  (scl [-230,-234,-226,-227],[1060,234]),
  (scl [-230,-236,-226,-227],[1060,235]),
  (scl [-230,-237,-227,-226],[1060,236]),
  (scl [-230,-240,-226,-227],[1060,237]),
  (scl [-232,-231,-227,-226],[1060,238]),
  (scl [-236,-231,-226,-227],[1060,239]),
  (scl [-237,-231,-227,-226],[1060,240]),
  (scl [-240,-231,-226,-227],[1060,241]),
  (scl [-236,-232,-226,-227],[1060,243]),
  (scl [-237,-232,-226,-227],[1060,244]),
  (scl [-240,-237,-226,-227],[1060,246]),
  (scl [-229,-237,-226,-231],[1060,247]),
  (scl [-229,-237,-232,-226],[1060,248]),
  (scl [-230,-232,-226,-231],[1060,250]),
  (scl [-230,-237,-226,-231],[1060,251]),
  (scl [-230,-237,-232,-226],[1060,252]),
  (scl [-237,-232,-231,-226],[1060,253]),
  (scl [-240,-232,-231,-226],[1060,254]),
  (scl [-240,-237,-232,-226],[1060,256])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-38,-13],[1222,544]),
  (scl [-29,-8],[1222,558]),
  (scl [-161,-49,-44],[1464,1311]),
  (scl [49,-9,40,33,5,44,6,-81,236,229,230,232,231,223,35],[1511,1508,1314,377,368,365,374,1520,1510]),
  (scl [-2,72,-38,-42,-49,-9,235],[747,299,728,816,416,1267,311,653,654,13]),
  (scl [-78,-38,-29,-42,-49,-9,5,6,234,235,223],[815,680,318,317,409,385,1708,1512,772,418,873,678,307,1016,631,749,1225,1266,1521]),
  (scl [25,-42,-49,26,-9,11,5,44,76,236,234,229,230,235,223,224,35],[831,676,736,719,467,464,1314,409,377,368,1080,365,362,1499,1364,1496,1504,1517,1518,1709,14,303,1317,1512,1220,1708]),
  (scl [-2,-38,-42,-49,-9,235],[1220,1708]),
  (scl [-3,-25,74,-49,-9,44,76,236],[467,464,1236,739,14]),
  (scl [-225,-226,-227],[1488,1589,1535,1646,1648,1643,1644,1642,1641,1645,1647,1522,306,1499,1500,1502,1364,1505,1496,1506,1507,1513,368,409,1508,1707,719,736,1501,831,1710,1712,1512,1220,444,1711,1518]),
  (scl [-9,240,229,44,13,223,5,6,236,-81,-49,232,225],[306,362,365,1080,377,409,1314,1508,676,1363,1514,1315,1517,852,853,870,1712,1512,1090,1279,18]),
  (scl [-10,13,225],[360,1242,1514,1251]),
  (scl [44,-9,13,223,5,6,236,-81,-49,232,-226,-227],[1713,1361,1360,1501,1681,1692,1714]),
  (scl [223,8,224,11,236,-81,-49,232,-226,-227],[1496,1319,1499,719,1713,1488,1327,1715,1513,1080,368,377,409,1314,1508,736,676,1716,380,1376,1224,1329,1518,1512,1685,1688,1680,772,418,873,1363,307,1016,631,749,1225,1514,1275,1315,1002,1278,1353,1521,852,853,1277,1276,18]),
  (scl [-9,235,234,231,230,229,33,236,-81,-49,232,225,35],[306,1200,719,452,1360,275,362,365,1080,368,377,728,1314,1508,736,676,1361,1363,1519,1514,369,380,391,1088,1376,1275,1315,1518,1517,333,334,549,860,1283,1280,1372,870,1374,968,1375,1373,13,561,749,1015,653,1521]),
  (scl [-10,225],[349,1715]),
  (scl [-37,-15,76,67,-44,-49,-8,235,234,236],[1371,1372]),
  (scl [-15,67,-44,235,234,230,-8,236,76,-49,35],[843,273,380,350,719,906,1518,1720]),
  (scl [13,235,234,231,230,-8,236,-81,-49,225,35],[350,306,1200,719,452,1360,1361,1519,380,391,1706,843,273,1721,1514,379,481,1518]),
  (scl [-8,5,6,236,-81,-49,-226,-227],[306,1713,1488,1364,1563,1564,1566,1567,1722,535,1354]),
  (scl [224,11,236,-81,-49,232,-226,-227],[1713,1719,1488,1499,1319,1723,1496,1717,1513,1562,1563,1564,1566,1567,1718]),
  (scl [-14,49,232],[486,1221,1520]),
  (scl [-3,-141,-37,31,30,-47,-13,229],[274,1174,1127,1077,548,549,1353,1152]),
  (scl [-44,-47,33,6,5,34,-13,-81,223,230,229,35],[1174,547,1704,536,1127,1077,421,436,817,1518,274,515,1146,1726,1512,440,442,771,1517]),
  (scl [-47,33,6,5,34,-13,-81,223,236,231,230,229,40,35],[1174,547,1704,536,1127,1077,459,1509,1727,1519,352,456,585,1518,274,426,837,1353,1512]),
  (scl [33,6,5,-13,49,-81,223,236,231,230,229,232,40,35],[328,1174,547,1704,536,1127,1077,1728,1520,871,586,1511,1518,436,817,274,1504,1353,442,1512]),
  (scl [6,33,35,-13,49,-81,223,236,231,230,229,232,40],[1729,540]),
  (scl [49,-81,223,236,231,230,229,232,225,35],[1360,1324,1725,1514,277,583,1730])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-63,74,-13,77,73,76,236],[325,1073,14]),
  (scl [-2,142,-44,-75,55,63,56,66,31,54,25,-34,-13,240,235,234,229],[516,1159,436,369,1181,865,303,632,630,1174,1145,542,1127,1077,348,1090,1091,440,1202,560,18,1521,318,1517,1168,1169,13]),
  (scl [78,56,66,74,-13,-49,76,240,223,236,235,234,231,229,40],[464,467,1732,534,533,293,535,1174,583,540,536,1127,1077,1200,452,1178,14,1143,1501,1346,436,1071,1182,1733,1512,1353,678]),
  (scl [-3,142,30,31,25,27,24,26,229],[1353,678]),
  (scl [86,93,83,84,238,82,87,88,89,90,91,92],[16,1130]),
  (scl [-75,63,56,66,-13,-49,240,223,238,235,234,231,229,40],[534,533,293,535,1174,583,540,536,1127,1077,1200,452,1143,1501,1346,436,1071,1182,1735,1512,1090,1091,440,1202,599,601,1733,18,595,1517,596,1160,1161,1162,1163,1164,604,1165,1166,1736]),
  (scl [-34,13,225],[379,906,1514]),
  (scl [-14,34,-44,-49,230,35],[1706,380,719,389,484,481,1518]),
  (scl [3,5,27,29,26,6,2,31,30,-49,223,229],[1512,1403,1400]),
  (scl [-3,75,27,29,26,-44,229],[817,436,820,1353,1233]),
  (scl [3,27,29,26,6,2,-44,-49,223,229],[817,436,1403,1740,912,942,945,944,1517]),
  (scl [-13,-44,90,-49,-81,240,223,238,236,235,234,231,229,40],[391,817,436,369,316,467,464,306,348,1077,1127,536,540,1145,583,1174,630,535,293,533,550,1512,632,802,810,798,1090,1091,440,1151,1202,1173,560,1732,1734,18,516,1737,385,327,1159,1521,318,1517,1168,1167,13]),
  (scl [-44,15,90,-49,-81,240,223,238,236,235,234,231,230,229,225,35],[1360,1743,1738,1514,1739]),
  (scl [-42,90,-49,-81,223,229,225],[552,688,1361,1127,536,540,583,535,293,534,550,1512,1157,440,1140,1170,1517]),
  (scl [-2,-37,-15,-44,-49,76,236,229],[584,274,1251,817,436,467,464,440,1239,442,1517,771,1250,386,1141,14]),
  (scl [90,-49,-81,240,223,238,236,235,234,231,230,229,225,35],[719,306,1360,1745,1501,380,1743,1744,1738,846,946,1251,1231,1518,274,584,1746,1742,549,1741,1235]),
  (scl [34,-44,-49,76,223,236,230,229,225,35],[380,719,535,1739,1514,846,946,1251,1231,1518,274,584,1746,1742,549,1741,1235]),
  (scl [-44,-49,-81,240,223,238,236,235,234,231,230,229,225,35],[1747,696,467,464,306,1360,316,369,436,817,391,1748,280,312,314,315,632,780,810,798,1738,1127,536,540,1145,583,630,802,1732,1734,1737,385,634,382,327,1159,13,1158,1512,440,1151,1167,516,1517,1521,318]),
  (scl [-2,31,25,-34,-13,-42,-81,229],[1157,1127,688,552,440,1140,1170,1517]),
  (scl [-224,-226,-227],[1713,1360,1488,1612,1616,1609,1610,1611,1613,1614,1615,1617,1530,1618,1522,1731,1749,1501,552,688,1361,1127,536,540,583,535,293,534,1157,1750,1512,1156,1353]),
  (scl [-42,-49,-226,-227],[1751,1713,803,1361,1327,1565,1569,1568,1522,1724]),
  (scl [-13,-44,224,10],[275,805,1070,1513]),
  (scl [-8,5,-81,-49,-226,-227],[1751,1499,1364,1723,1568]),
  (scl [-223,11,-81,-49,-226,-227],[1751,1565,1568,1724]),
  (scl [11,-81,-44,-49,-226,-227],[1713,1719,1751,1753,1738,380,719,1499,1488,1319,1754,1496,1513,1495,1755,1329,1518,1684,1686,1724]),
  (scl [-11,13,225],[383,847,1514]),
  (scl [-44,229,-49,-226,-227],[719,1751,1499,1713,1719,1488,380,1753,1738,1757,1319,1756,1522,1569,1687,1695,1364,1739,1496,1513,1495,1514,1518,409,1359]),
  (scl [-231,-49,-226,-227],[1751,1713,1690,1564,1691,1689,1327,1522,1757,1724])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-49,-226,-227],[1751,1713,1719,1360,1752,1759,1501,1753,1758,1757,1683,1756,1522]),
  (scl [-237,-226,-227],[1760,1751,1713,1694,1569,1691,1362]),
  (scl [-44,-9,33,230,34,223,5,-81,6,35],[368,380,421,1329,1518]),
  (scl [-39,44,42,231,40],[313,352,1519]),
  (scl [-41,13,225],[485,904,1514]),
  (scl [-14,31,78,75,-45,25,-9,236,229,223,5,76,6],[836,1314,409,377,1080,365,362,1079,1234,1517,14,905,770,1512]),
  (scl [31,78,75,-45,25,-9,236,229,13,223,5,76,6,225],[1314,377,1080,365,362,1765,1514,1251,1315,1517]),
  (scl [78,75,225,-45,25,-9,236,229,13,223,5,76,6],[1766,553]),
  (scl [223,231,11,-226,-227],[1751,1319,1761,1522,306,1760,1499,1713,1719,1360,1488,1327,1362,1364,1361,1738,1682,1684,1693,1496,1513,374,1762,1764,1519,400,1223,1767]),
  (scl [231,11,-226,-227],[1760,1751,1713,1719,1360,1488,1768,1565,1562,1563,1324,1725,1325,1514,1520,275,277,1704,547,328,1753,459,1513,1763,1355,1518]),
  (scl [-231,-226,-227],[1760,1751,1713,1564,1689,1327,1324,1725,1514]),
  (scl [-226,-227],[1713,1770,1769,805,1757]),
  (scl [229,-49,223,-13,-17],[535,470,426,295,534,293,536,1127,1184,688,552,692,554,1353,1504,1512,442]),
  (scl [232,223,-13,-227],[1327,1771,1515,1139,296,1520,1772,1632,1633,1340,1522,306]),
  (scl [223,231,225,-227],[1771,1330,1515,289,1514,288,1327,1773,1638,1636,1637,1634,1522,1350,1352,306]),
  (scl [-232,231,225,-227],[1774,1771,1330,1515,289,1514,288,1588,1583,1586,1587,1522,1350,306,1352]),
  (scl [76,232,-223,231,-13,-227],[1771,1515,1139,296,1520,535,275,620,290,1340,1354,1532,1513]),
  (scl [231,225,-227],[1771,1330,1515,289,1514,1127,275,1184,688,552,620,1139,296,290,1774,1775,1520,535,293,534,295,470,426,1776,306,1522,1582,1533,1513,276,278,1517]),
  (scl [-223,225,-227],[1771,1330,1515,289,1514,1777,1386,1584,1585,1340,1522,306]),
  (scl [225,-227],[1771,1515,289,1330,1514,1777,1778,1327,1773,1635]),
  (scl [223,-13,-227],[1779,1327,1773,1597]),
  (scl [-13,-227],[1779,1780,1551,1546,1547,1522,1776,306]),
  (scl [-8,-223,-227],[1771,1515,1781,1139,296,1779,1547,1520,475,470,719,1545,1544,1184,688,552,1488,276,278,350,1705,1268,384,684,1517,273,286,1518]),
  (scl [-62,71,-38,64,67,68,-49,235,-17],[747,714,1075,653,746,13]),
  (scl [-63,71,69,64,67,68,235,-17],[714,1075,308,1015,13]),
  (scl [-223,-227],[1781,1779,1771,1515,714,620,1139,1075,1072,296,290,1488,1524,1549,1551,1544,1545,1547,1548,1550,1522,1520,306,345,346,464,467,719,475,1333,470,303,397,1782,1496,1513,368,728,676,1518,1365,380,680,747,815,317,318,555,319,1317,968,1783,1784,1521,561,343,13]),
  (scl [-235,-81,-227],[1785,1779,1771,1515,1672,1599,1668,1665,1334]),
  (scl [71,70,67,-81,69,-9,-227],[1786,1771,1515,345,728,409,1785,714,692,554,1075,772,13,1512,691])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [70,67,-81,-38,-9,-227],[747,351,1314,377,1779,1771,1515,1184,688,552,1139,296,665,1787,968,873,678,740,1520,1353,1661]),
  (scl [-70,234,57,-38,-9,-227],[815,680,409,1785,1771,1515,692,554,1072,561,749,1225,1015,1137,1512,723,737,418,1521]),
  (scl [70,-81,-38,-9,-227],[351,1314,409,377,1785,1779,1771,1515,1184,688,552,692,554,1139,296,665,1788,816,1512,873,740,1520,1735,1661]),
  (scl [-81,-38,-9,-227],[1785,1779,1771,1515,346,1790,1789,1670,1598,1667,1664,1334]),
  (scl [-25,54,-9,-17,-3,59,53,-49,52,58,234],[1366,873,631]),
  (scl [-38,-9,-227],[409,1785,1779,1771,1515,692,1184,554,1139,296,351,680,815,1791,1522,1669,1671,1673,1662,1520,1365,1711,317,318,555,319,1512,1792]),
  (scl [-49,-3,234,-9,-227],[418,772,1771,1515,689,1793,712,368,1781,1779,1072,1488,719,475,676,873,1016,1351,415,631,749,1225,1660,375,1365,317,318,710,1521]),
  (scl [-3,234,-9,-227],[1793,1314,712,377,368,1779,1771,1515,1184,688,552,1139,296,1488,1794,1520,374,1663,1661,555,1353,283,443,1351]),
  (scl [3,-9,-227],[728,409,1785,1779,1771,1515,714,692,1184,554,1075,968,1512,1137,691,814,840,816,13,1787,1673,1522]),
  (scl [-234,-227],[1785,1779,1771,1670,1671,1598,1666,1667,1664,1522,1338]),
  (scl [-9,-227],[1797,1796,1795]),
  (scl [-33,-3,-227],[1779,1771,1515,290,620,554,692,1785,1364,1798,1513,1595,1184,688,552,272,273,429,433,1353,555]),
  (scl [-3,-227],[1771,1515,1779,290,620,554,692,1785,1364,1798,1513,1600,1139,296,1597,1520,464,1601,1522,306,467,1333,1781,475,719,1596,1595,1184,688,552,1488,693,1799,1351,282,351,706,902,1226,1735]),
  (scl [25,-38,-227],[351,282,1800,1771,1515,1139,296,1779,290,620,554,692,1785,1364,1798,1513,1597,1520,1595,1184,688,552,555,1740,440,660,958,1517]),
  (scl [-38,-227],[1800,1771,1515,1779,290,620,554,692,1785,1364,1798,1513,1600,1139,296,1597,1520,464,1601,1522,306,467,1333,303,345,1599,714,1075,747,1801,556,1403,957,956,1137,691,13]),
  (scl [-25,-227],[1802,1781,1771,1515,1139,296,1779,290,620,554,692,1785,1364,1798,1513,1597,1520,475,719,1596,1488,433,823,1351]),
  (scl [-32,-227],[1771,1515,1803,555,1800,1139,296,1779,290,620,554,692,1785,1364,1798,1513,1597,1520,1595,1184,688,552,458,466,767,961,1740,1517,440]),
  (scl [-227],[1488,1771,1515,290,296,1075,1139,554,620,1184,692,714,552,688,1779,1781,1785,1364,1798,1513,1599,1601,1595,1596,1602,1597,1600,1522,1520,306,345,464,467,719,475,1333,303,1800,1802,1803,555,1804,1351,272,273,429,821,1740,1090,1091,440,1151,1202,1137,691,18,1517,1258,1259,13]),
  (scl [20],[1805,1516]),
  (scl [-11],[1806,292]),
  (scl [-15],[1806,455]),
  (scl [-47],[1806,476]),
  (scl [-46],[1806,1099]),
  (scl [-74],[1806,650]),
  (scl [-6],[1806,716]),
  (scl [-2,-224,-225],[1809,1810,1806,1151,1342,1607,1608,1520,1522,762]),
  (scl [-33,-17],[1807,1812,1809,1810,1806,1184,763,692,290,273,277,712,835,670,843,1361,1513,1813,1512,1527,1528,1520,1522,471,662,762,665,664,1225]),
  (scl [-32,25,-17],[1807,1812,1809,1810,1806,555,1184,763,817,572,688,552,692,350,466,547,693,879,961,1495,1361,1813,1512,1527,1528,1525,1529,1520,1522,1517,762,1100,1101,1128,1129,18])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC27 : List Step := [
  (scl [-49,-223,-37,-17],[1806,1184,1098,763,290,475,1753,520,1349]),
  (scl [-223,-37,29,-17],[1809,1810,1807,1806,474,780,1184,1148,334,333,763,817,1098,1072,290,1816,1520,328,1361,1527,1561,1559,1553,1560,1365,1522,1513,346,662,798,673,393,394,307,311,663,18,1521,557,646,686,674,667]),
  (scl [-9,49,-37,29,-17],[1806,1810,1809,1812,1184,474,328,1361,1520,1817,763,817,692,1329,1365,1522,1676]),
  (scl [49,3,-37,25,-17],[1806,1809,1810,1807,1812,692,555,1817,1364,474,1184,763,817,572,688,552,290,1520,328,1361,1818,1513,1813,1604,1512,1400]),
  (scl [-49,223,-37,230,-17],[1806,1184,763,290,475,1316,1753,762,1344,1522]),
  (scl [230,25,-17],[1806,1812,1809,1810,1807,1815,555,1814,1184,763,817,483,572,473,688,552,457,692,290,1351,474,1817,1364,1820,1520,328,1818,1819,1361,1513,543,611,820,1604,1517]),
  (scl [-224,-232,223,-230,-17],[1808,1806,1812,692,289,1605,1640,1639,1345,1514,1522,759,536,575,1342,1512]),
  (scl [-232,223,25,-17],[1806,1812,1807,692,1364,1821,555,1184,763,817,290,1822,1327,1513,1361,1365,1674]),
  (scl [224,223,25,-17],[1812,1810,1809,1807,1806,1823,1520,692,1364,1821,555,1184,763,817,290,1327,1513,1361,1365,1675,1522,662,762,968,884]),
  (scl [-225,223,25,-17],[1810,1809,1812,1806,1824,1823,1520,1821,555,1184,763,817,688,552,1813,1606,1603,1522,1365,1742,662,920]),
  (scl [223,25,-17],[1809,1810,1808,1806,289,1823,1520,1824,1825,1345,1514,759,1344,762,1522]),
  (scl [-49,25,-17],[1807,1806,1811,555,1826,1817,470,1821,1184,763,817,1098,1138,1185,714,1075,1072,290,471,535,1361,1557,1526,1555,1556,1558,1552,1522,1365,306,346,662,391,762,1513,665,666,673,708,1225,385,707,709,1368]),
  (scl [25,-17],[1806,1809,1810,1808,1184,763,290,289,1821,1826,1827,1520,1554,1534,1514,1753]),
  (scl [49,-223,-17],[1806,1809,1810,1807,1814,1184,483,1828,823,473,457,357,1351,763,388,290,1520,374,1534,1513]),
  (scl [-223,-17],[1807,1806,1814,1184,483,1828,823,473,457,357,1351,556,763,388,342,340,341,1098,290,1829,293,1361,1526,1555,1558,1513,1522,662,968,710,1792]),
  (scl [-81,-9,-49,-17],[1806,1184,1828,293,1361,471,1814,483,823,473,457,357,1351,556,342,340,341,1098,763,1072,346,662,762,307,311,696,968,1016,700,698,704,699,710,522,697,695,677,1521,523,701,702,703,1678,1736]),
  (scl [-9,-49,-17],[1806,1184,1828,293,1361,758,1830,1814,483,823,473,457,357,1351,556,342,340,341,1098,763,692,1072,1831,1522,1679,1677,1358,759,569,1217,1213,683,682,397,1521]),
  (scl [-49,-17],[1807,1812,1806,1830,1814,1184,483,1828,823,473,457,357,1351,763,388,290,293,1361,1832,1513,1813,1606,1403,1522,920,662]),
  (scl [-17],[1806,1809,1810,1807,290,1184,457,763,473,483,1814,1828,823,357,388,1351,1830,1833,1520,374,1822,1513]),
  (scl [226],[1834,1515]),
  (scl [-230,224,-232],[1812,1807,1808,1806,1835,1319,1573,1652,1698,1700,1364,1327,1360,1719,1318,1522,1513,1361,1764,1514,1346,1357]),
  (scl [223,-81,225,-9,5,-232],[1808,1812,1806,1835,275,1514,652,772,1361,761,1764,785,409,1357,1512,1519,1090,1091,1151,1202,659,1702,18]),
  (scl [-81,225,25,-9,224,-232],[1807,1808,1835,1811,1806,275,1514,1187,1199,1196,1191,1190,1048,1192,381,1081,1079,1361,761,1764,1738,1209,1314,785,728,712,409,377,368,1080,365,362,1836,1319,306,399,652,1837,1574,1571,1578,1579,1580,1346,1763,1517,395,836,1471,400,1223,1518,14,747,1205,1469,1470,1521,1067,1194,775,13]),
  (scl [225,25,-9,224,-232],[1807,1808,1835,1812,1806,1209,1314,785,409,377,1080,365,362,275,1319,1361,1764,1514,1079,1838,1522,1581,1703,1697,1701,1517,1346,1358,1151,672,1512,677,1206,1207,1208,679,1]),
  (scl [-37,229,223,25,31,30,24,23,5],[1806,1812,720,1504]),
  (scl [-35,45,231,40],[1806,457,783,1346]),
  (scl [34,45,37,-81,231,223,-9,230,5],[1812,1806,785,1841,712,368,1762,763,1763,1519,1518,784]),
  (scl [-29,37,-81,240,231,223,-9,230,5],[1806,785,409,1358,759,400,1842,462,1157,1346])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC28 : List Step := [
  (scl [-9,224,49],[1807,1810,1809,1835,1806,1520,1836,1319,362,365,1080,368,377,712,785,1314,1209,374,1839,1539,1649,1657,1655,1658,1522,1840,1843,1517,281,314,688,694,661,1763,1518]),
  (scl [25,42,40,229,231,-8],[1806,761,687,1204,1705,1093,278,276,647,1346,456,799,1517]),
  (scl [-42,225,10,224],[1806,763,1361,1753]),
  (scl [-37,60,66,64,-13,-25,-81,235,234,-8],[1806,390,759,516,1145,348,327,332,1074,387,359,341,333,334,1147,1521,309,570,626,1150,13]),
  (scl [10,9,224,-232],[1807,1812,1835,1806,1808,1836,1319,1513,350,1087,1364,1581,1574,1571,1578,1579,1539,1522,1360,1846,761,1845,1763,433,585,1241,1346,1514,396,298,648,1069,1704,1847,280,1518]),
  (scl [224,49],[1810,1809,1806,1835,1520,1836,1844,1848,1096,752,828,829,1242,1719,1197,688,694,720,711,1655,1763,1518]),
  (scl [-32,225],[1808,484,547,1514]),
  (scl [-35,49],[1810,1809,1835,1808,1811,1806,1520,1849,1630,1522,306,1593,1360,1631,1629,1628,1627,1619,1622,1531,279,281,1069,412,627,628,1270,294,658,685,721,745,1841,1514,395,396,836,838,400,1223,1241,1191,399,652,1469,759,14,1470,1468,1205,1400,757,1521]),
  (scl [-29,-60,142,-14,49],[1835,1810,1809,1806,446,1520,1849,1631,1531,1358,757]),
  (scl [-38,42,49],[1810,1809,1835,1808,1811,1806,1812,1520,1849,1630,1522,306,1593,1360,1631,1629,1628,1627,1619,1622,1531,282,351,354,1704,680,747,815,661,681,784,1514,1346,381,446,1192,1241,1048,1190,1191,399,652,395,396,836,400,1223,1470,1469,759,14,1342,1205,1521,1852,1400,1512,1353,706]),
  (scl [-33,225],[1808,277,389,1514]),
  (scl [-3,-37,42,49],[1835,1810,1809,1808,1806,1520,1849,1593,1196,1514,1127,720,584,443,426,274,1360,1619,1622,1353,585,551,1346]),
  (scl [-2,240],[1806,1151,1342]),
  (scl [-34,49],[1835,1810,1809,1520,1849,1593,328,1738]),
  (scl [42,49],[1835,1810,1809,1806,1808,1812,1857,1520,1849,1631,1856,1593,1854,1851,1850,1360,1622,1621,1531,761,1763,1853,1518,1196,1855,1514,540,536,1512]),
  (scl [49],[1809,1810,1835,1806,1812,1520,1849,1531,1621,1593,1619,1631,1850,1851,1854,1856,1857,1858,552,688,763,473,483,1361,1518,536,540,1143,274,1512,1741]),
  (scl [-45],[1859,452]),
  (scl [-39],[1859,719]),
  (scl [-41],[1859,1200]),
  (scl [-3,8,-225,-37],[1859,1835,1807,1860,1862,1806,720,1242,537,762,1522,1656,1594,1506,1513,1346,1186]),
  (scl [-2,-225],[1859,1806,1835,1151,1856,762,1659,1522]),
  (scl [5,4,223,-225,-37],[1812,1864,1364,1512,1863]),
  (scl [-5,223,-225,-37],[1807,1835,1860,1862,1859,1812,1806,1864,720,584,274,403,824,1319,1863,1592,1590,1346,1742,763]),
  (scl [223,-225,-37],[1806,1859,1812,1807,1835,1864,720,1242,584,443,426,274,1866,1364,1865,1863,409,1740,1513,1590]),
  (scl [-9,25,229,26,27,31,30,29],[362,365,377,1517]),
  (scl [25,-142,76,235,236,234,229,231,224,2,-37],[1807,1834,1860,1806,1862,1859,1811,759,726,720,1242,584,443,426,274,1868,1513,276,278,621,907,1517,807,465,707,687,398,822,1346,316,369,885,1148,644,1370]),
  (scl [-37,13],[1808,1835,1860,1862,1807,1806,1859,274,333,334,1196,720,1514,1242,1864,1867,1523,1543,1538,1536,1540,1542,1541,1522,306,762,759,884,397,1227,1141,1869,341,825,390,1346,1513,763,1098,569,781,683,1214,1521]),
  (scl [-25,231,34,230],[1859,1862,1860,1806,1861,535,1870,433,823,825,1346,1841,473,1518])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC29 : List Step := [
  (scl [40,26,29,229,231,224,34,230],[1859,1862,1860,1807,1806,1861,1242,1871,535,1870,1346,1841,552,763,473,572,817,1868,1513,350,673,1518,273]),
  (scl [-40,224,34,230],[1859,1807,1861,535,1870,413,461,1466,1506,1518,350]),
  (scl [-223,-225,34,230],[1859,1835,1862,1860,1806,1861,1807,535,1870,1523,1538,1536,1873,1346,1841,688,473,1872,285,1705,1518,1496]),
  (scl [40,231,-225,34,230],[1862,1860,1859,1806,1835,1812,1807,1861,1874,535,1870,1346,1841,688,473,1316,762,1522,1594,1650,1319,1872,1364,285,1496,1518]),
  (scl [-40,-225,34,230],[1861,1835,1806,1859,1812,1874,1864,535,1870,363,413,461,824,826,1466,1873,1518,1590,285,693,980,711,1740]),
  (scl [-225,34,230],[1835,1806,1859,1812,1807,1861,535,1870,1864,1874,1876,1875,1592,1656,1319,1522,1364,762,1496,726,759,1316,713,761,1317,1512,409,879,967,1513,1518,1096]),
  (scl [224,31,223,-231,-14,225],[1812,1808,1807,1806,1859,1835,446,1364,1189,1079,1719,1323,1513,762,1363,1522,1696]),
  (scl [-35,223,-231,-14,225],[1835,1859,1806,1187,1199,1191,1190,1048,1192,381,1081,658,745,1878,1624,1623,1625,1522,762,399,652,726,759,1198,727,1470,865,1469,13,1194,744,1521]),
  (scl [223,34,230],[1862,1860,1808,1861,1835,1806,1859,535,1877,1514,1187,1199,1191,1190,1048,1192,381,1081,1360,1361,1346,1854,1850,1870,1879,1518,351,747,1878,1624,1623,1625,1522,762,399,652,726,759,1198,727,1470,865,1469,13,1194,746,1521]),
  (scl [-38,68,56,70,64,67,71,57,234,235,-14],[1806,1859,1187,1199,1191,1190,1048,1192,381,1081,747,1469,13,1194,746,1521]),
  (scl [34,230],[1808,1860,1862,1835,1861,1859,1806,535,1870,1877,1360,1850,1854,1361,1514,1346,1081,381,1192,1048,1190,1191,1199,1187,1880,1576,1575,1577,1522,762,399,652,726,759,1198,727,397,865,1881,1518,745,1469,13,1194,744,1521]),
  (scl [-223,225,-34],[1808,1834,1859,1862,1860,1806,1835,1807,890,379,1514,1183,764,1346,1127,736,645,752,314,312,284,280,1347,1570,1513,276,278,1705,1517]),
  (scl [225,-34],[1808,1834,1860,1862,1835,1812,1859,1806,890,632,379,1514,536,540,542,1183,764,1346,1883,1327,1624,1626,1625,1856,1522,1512,762,810,571,593,1158,751,726,750,13]),
  (scl [224,223,-34],[1859,1807,1812,736,752,1319,1513,1364]),
  (scl [223,230],[1835,1860,1862,1859,1806,1882,1884,890,1885,1592,1594,1346,1522,1316,762]),
  (scl [230],[1835,1807,1860,1862,1806,1859,1882,315,752,780,890,736,1884,1886,1523,1543,1538,1540,1513,1522,1346,621,762,798,763,1098,569,1153,644,1210,1211,1212,787,1521]),
  (scl [-225],[1887,1835,1860,1862,1807,1812,1806,1859,1537,1651,1591,1653,1654,1864,1867,1319,1522,1364,762,1506,786,759,1346,397,688,763,1098,569,1242,1213,1217,449,1513,1512,773,672,683,1218,1216,772,1219,307,1521]),
  (scl [-40],[1888,1360]),
  (scl [-34],[1888,1884]),
  (scl [-13],[1890,1859,535]),
  (scl [-42],[1891,1888,1361]),
  (scl [231],[1892,1862,1889,1806,1860,1346]),
  (scl [-237],[1893,1835,1887,1699]),
  (scl [-224],[1893,1835,1887,1620]),
  (scl [-223],[1893,1835,1887,1572]),
  (scl [81],[1894,1522]),
  (scl [-142],[1895,1859,1808,1888,1896,1323]),
  ([],[1897,1898,1806,1859,762])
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL000000010
namespace FLTrial.K9RefinedL000000010
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,3,5,6,7,8,9,10,12] [⟨186,-1⟩,⟨142,-3⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨206,-3⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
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
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .capacity [0,1,2,3,5],
  .capacity [0,1,2,4,5],
  .capacity [0,1,2,5,6],
  .capacity [0,1,2,5,7],
  .capacity [0,1,2,5,9],
  .capacity [0,1,2,5,14],
  .capacity [0,1,2,5,17],
  .capacity [0,1,3,4,5],
  .capacity [0,1,3,5,8],
  .capacity [0,1,3,5,9],
  .capacity [0,1,3,5,14],
  .capacity [0,1,4,5,6],
  .capacity [0,1,4,5,8]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,4,5,9],
  .capacity [0,1,4,5,11],
  .capacity [0,1,4,5,12],
  .capacity [0,1,4,5,13],
  .capacity [0,1,4,5,14],
  .capacity [0,1,4,5,15],
  .capacity [0,1,4,5,17],
  .capacity [0,1,5,6,14],
  .capacity [0,1,5,7,9],
  .capacity [0,1,5,9,14],
  .capacity [0,1,5,11,14],
  .capacity [0,1,5,13,14],
  .capacity [0,1,5,14,16],
  .capacity [0,1,5,14,17],
  .capacity [0,2,3,4,5],
  .capacity [0,2,3,5,6]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,2,3,5,7],
  .capacity [0,2,3,5,8],
  .capacity [0,2,3,5,9],
  .capacity [0,2,3,5,11],
  .capacity [0,2,3,5,12],
  .capacity [0,2,3,5,13],
  .capacity [0,2,3,5,14],
  .capacity [0,2,4,5,6],
  .capacity [0,2,4,5,7],
  .capacity [0,2,4,5,8],
  .capacity [0,2,4,5,9],
  .capacity [0,2,4,5,11],
  .capacity [0,2,4,5,12],
  .capacity [0,2,4,5,13],
  .capacity [0,2,4,5,14],
  .capacity [0,2,4,5,17]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,2,4,5,19],
  .capacity [0,2,5,6,7],
  .capacity [0,2,5,6,9],
  .capacity [0,2,5,7,9],
  .capacity [0,2,5,7,11],
  .capacity [0,2,5,7,12],
  .capacity [0,2,5,7,13],
  .capacity [0,2,5,7,14],
  .capacity [0,2,5,9,11],
  .capacity [0,2,5,9,14],
  .capacity [0,2,5,9,17],
  .capacity [0,3,4,5,6],
  .capacity [0,3,4,5,7],
  .capacity [0,3,4,5,8],
  .capacity [0,3,4,5,9],
  .capacity [0,3,4,5,11]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,3,4,5,12],
  .capacity [0,3,4,5,13],
  .capacity [0,3,4,5,14],
  .capacity [0,3,4,5,17],
  .capacity [0,3,5,6,8],
  .capacity [0,3,5,6,9],
  .capacity [0,3,5,7,8],
  .capacity [0,3,5,7,9],
  .capacity [0,3,5,8,9],
  .capacity [0,3,5,8,11],
  .capacity [0,3,5,8,12],
  .capacity [0,3,5,8,14],
  .capacity [0,3,5,9,11],
  .capacity [0,3,5,9,12],
  .capacity [0,3,5,9,13],
  .capacity [0,3,5,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,4,5,6,7],
  .capacity [0,4,5,6,8],
  .capacity [0,4,5,6,13],
  .capacity [0,4,5,6,14],
  .capacity [0,4,5,7,9],
  .capacity [0,4,5,8,9],
  .capacity [0,4,5,8,13],
  .capacity [0,4,5,8,14],
  .capacity [0,4,5,9,11],
  .capacity [0,4,5,9,13],
  .capacity [0,4,5,9,14],
  .capacity [0,4,5,11,14],
  .capacity [0,4,5,12,14],
  .capacity [0,4,5,13,14],
  .capacity [0,4,5,14,17],
  .capacity [1,2,3,4,5]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,2,3,5,6],
  .capacity [1,2,3,5,7],
  .capacity [1,2,3,5,8],
  .capacity [1,2,3,5,9],
  .capacity [1,2,3,5,14],
  .capacity [1,2,4,5,6],
  .capacity [1,2,4,5,7],
  .capacity [1,2,4,5,8],
  .capacity [1,2,4,5,9],
  .capacity [1,2,4,5,11],
  .capacity [1,2,4,5,12],
  .capacity [1,2,4,5,13],
  .capacity [1,2,4,5,14],
  .capacity [1,2,4,5,17],
  .capacity [1,2,5,6,7],
  .capacity [1,2,5,6,9]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,2,5,7,9],
  .capacity [1,2,5,7,14],
  .capacity [1,2,5,9,17],
  .capacity [1,2,5,14,17],
  .capacity [1,3,4,5,6],
  .capacity [1,3,4,5,7],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,11],
  .capacity [1,3,4,5,12],
  .capacity [1,3,4,5,13],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,15],
  .capacity [1,3,4,5,16],
  .capacity [1,3,4,5,17],
  .capacity [1,3,5,6,9]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,3,5,7,8],
  .capacity [1,3,5,7,9],
  .capacity [1,3,5,8,9],
  .capacity [1,3,5,8,11],
  .capacity [1,3,5,8,12],
  .capacity [1,3,5,8,14],
  .capacity [1,3,5,8,17],
  .capacity [1,3,5,9,11],
  .capacity [1,3,5,9,12],
  .capacity [1,3,5,9,13],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,9,17],
  .capacity [1,4,5,6,8],
  .capacity [1,4,5,6,9],
  .capacity [1,4,5,6,13],
  .capacity [1,4,5,6,14]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [1,4,5,6,19],
  .capacity [1,4,5,7,9],
  .capacity [1,4,5,8,9],
  .capacity [1,4,5,8,13],
  .capacity [1,4,5,8,14],
  .capacity [1,4,5,8,17],
  .capacity [1,4,5,9,11],
  .capacity [1,4,5,9,13],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,14,17],
  .capacity [1,4,5,17,19],
  .capacity [1,5,6,12,14],
  .capacity [1,5,6,14,17],
  .capacity [1,5,7,9,14],
  .capacity [1,5,7,9,17],
  .capacity [2,3,4,5,6]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,3,4,5,7],
  .capacity [2,3,4,5,8],
  .capacity [2,3,4,5,9],
  .capacity [2,3,4,5,11],
  .capacity [2,3,4,5,12],
  .capacity [2,3,4,5,13],
  .capacity [2,3,4,5,14],
  .capacity [2,3,4,5,19],
  .capacity [2,3,5,6,9],
  .capacity [2,3,5,6,14],
  .capacity [2,3,5,7,8],
  .capacity [2,3,5,7,9],
  .capacity [2,3,5,7,11],
  .capacity [2,3,5,7,14],
  .capacity [2,3,5,8,9],
  .capacity [2,3,5,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,9,17],
  .capacity [2,3,5,14,17],
  .capacity [2,4,5,6,7],
  .capacity [2,4,5,6,8],
  .capacity [2,4,5,6,9],
  .capacity [2,4,5,6,14],
  .capacity [2,4,5,7,8],
  .capacity [2,4,5,7,9],
  .capacity [2,4,5,7,11],
  .capacity [2,4,5,7,12],
  .capacity [2,4,5,7,13],
  .capacity [2,4,5,7,14],
  .capacity [2,4,5,8,9],
  .capacity [2,4,5,8,11],
  .capacity [2,4,5,8,12]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [2,4,5,8,13],
  .capacity [2,4,5,8,14],
  .capacity [2,4,5,9,11],
  .capacity [2,4,5,9,12],
  .capacity [2,4,5,9,13],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,11,13],
  .capacity [2,4,5,11,14],
  .capacity [2,4,5,12,13],
  .capacity [2,4,5,12,14],
  .capacity [2,4,5,12,16],
  .capacity [2,4,5,14,17],
  .capacity [2,5,6,7,9],
  .capacity [2,5,6,7,14],
  .capacity [2,5,6,9,14],
  .capacity [2,5,7,11,14]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [2,5,7,11,15],
  .capacity [2,5,7,14,17],
  .capacity [3,4,5,6,7],
  .capacity [3,4,5,6,8],
  .capacity [3,4,5,6,9],
  .capacity [3,4,5,6,11],
  .capacity [3,4,5,6,14],
  .capacity [3,4,5,6,19],
  .capacity [3,4,5,7,9],
  .capacity [3,4,5,7,11],
  .capacity [3,4,5,7,13],
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,7,17],
  .capacity [3,4,5,8,9],
  .capacity [3,4,5,8,13],
  .capacity [3,4,5,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [3,4,5,8,17],
  .capacity [3,4,5,9,11],
  .capacity [3,4,5,9,13],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,12,14],
  .capacity [3,4,5,14,17],
  .capacity [3,5,6,8,14],
  .capacity [3,5,6,9,14],
  .capacity [3,5,6,9,17],
  .capacity [3,5,7,8,9],
  .capacity [3,5,7,8,14],
  .capacity [3,5,7,9,14],
  .capacity [3,5,8,9,14],
  .capacity [3,5,8,9,17],
  .capacity [3,5,9,13,17],
  .capacity [3,5,9,14,17]
]
set_option maxHeartbeats 0 in
theorem oksource15 : source15.all checkSource = true := by decide +kernel
noncomputable def source16 : List Source := [
  .capacity [4,5,6,8,14],
  .capacity [4,5,6,9,14],
  .capacity [4,5,6,12,14],
  .capacity [4,5,6,14,17],
  .capacity [4,5,8,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource16 : source16.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14,source15,source16].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
noncomputable def units : List Lit := scl [-1,-7,-12,-19,-16,-21,-28,51,-61]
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

end FLTrial.K9RefinedL000000010

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL000000010_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000010_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000010_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000010_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000010_16 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 16 = true ↔ a 1 + a 5 = a 6 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(5,1),(6,-1)] (by decide) ⟨16,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000010_21 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 21 = true ↔ a 1 + a 7 = a 8 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(7,1),(8,-1)] (by decide) ⟨21,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000010_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000010_51 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 51 = true ↔ a 1 + a 8 = a 2 + a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(7,-1),(8,1)] (by decide) ⟨51,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000010_61 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 61 = true ↔ a 2 + a 5 = a 3 + a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000010.rows 222 a h0
    (flagAssign a 9 222) [(2,1),(3,-1),(4,-1),(5,1)] (by decide) ⟨61,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL000000010 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ ¬ (a 1 + a 4 = a 2 + a 3) ∧ a 1 + a 8 = a 2 + a 7 ∧ ¬ (a 2 + a 5 = a 3 + a 4))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hb
  apply FLTrial.K9RefinedL000000010.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,false), (19,false), (16,false), (21,false), (28,false), (51,true), (61,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL000000010_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL000000010_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL000000010_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL000000010_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL000000010_16 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c5 ((br_K9RefinedL000000010_21 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c6 ((br_K9RefinedL000000010_28 a h0).1 h))
  · exact (br_K9RefinedL000000010_51 a h0).2 c7
  · exact Bool.eq_false_iff.2 (fun h => c8 ((br_K9RefinedL000000010_61 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1_H3_R1.H1 := FLTrial.Step.S9_K9RefinedL000000010
