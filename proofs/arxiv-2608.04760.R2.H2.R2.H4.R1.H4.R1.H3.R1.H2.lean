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
namespace FLTrial.K9RefinedL000000110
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
  scl [-141,-128,-179,-178,-177,-176,-175],
  scl [-161,-162,-163,-184,-183,-182,-181],
  scl [-161,-142,-185,-184,-183,-182,-181],
  scl [-187,-188,-189,-190,-191,-192,-193],
  scl [-161,-142,-185,-184,-183,-207,-206],
  scl [-187,-188,-189,-213,-214,-212,-211],
  scl [-187,-215,-163,-213,-214,-212,-211],
  scl [-216,-217,-218,-219,-220,-221,-222],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78]
]
noncomputable def baseTableC1 : List Clause := [
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-223,-224,-225,-226,-228],
  scl [-223,-224,-225,-227,-228],
  scl [-223,-224,-225,-228,-230],
  scl [-223,-224,-225,-228,-232],
  scl [-223,-224,-225,-228,-237],
  scl [-223,-224,-225,-228,-241],
  scl [-223,-224,-225,-228,-242],
  scl [-223,-224,-225,-228,-243],
  scl [-223,-224,-226,-227,-228],
  scl [-223,-224,-226,-228,-231],
  scl [-223,-224,-226,-228,-232],
  scl [-223,-224,-227,-228,-231],
  scl [-223,-224,-227,-228,-232],
  scl [-223,-224,-227,-228,-236],
  scl [-223,-224,-227,-228,-237]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-224,-227,-228,-242],
  scl [-223,-224,-227,-228,-243],
  scl [-223,-225,-226,-227,-228],
  scl [-223,-225,-226,-228,-230],
  scl [-223,-225,-226,-228,-231],
  scl [-223,-225,-226,-228,-232],
  scl [-223,-225,-226,-228,-237],
  scl [-223,-225,-226,-228,-242],
  scl [-223,-225,-226,-228,-243],
  scl [-223,-225,-227,-228,-230],
  scl [-223,-225,-227,-228,-231],
  scl [-223,-225,-227,-228,-232],
  scl [-223,-225,-227,-228,-234],
  scl [-223,-225,-227,-228,-235],
  scl [-223,-225,-227,-228,-236],
  scl [-223,-225,-227,-228,-237],
  scl [-223,-225,-227,-228,-242],
  scl [-223,-225,-228,-230,-232],
  scl [-223,-225,-228,-232,-237],
  scl [-223,-225,-228,-232,-243]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-226,-227,-228,-230],
  scl [-223,-226,-227,-228,-231],
  scl [-223,-226,-227,-228,-232],
  scl [-223,-226,-227,-228,-234],
  scl [-223,-226,-227,-228,-235],
  scl [-223,-226,-227,-228,-236],
  scl [-223,-226,-227,-228,-237],
  scl [-223,-226,-227,-228,-241],
  scl [-223,-226,-227,-228,-242],
  scl [-223,-226,-228,-230,-231],
  scl [-223,-226,-228,-230,-232],
  scl [-223,-226,-228,-231,-232],
  scl [-223,-226,-228,-231,-234],
  scl [-223,-226,-228,-231,-235],
  scl [-223,-226,-228,-231,-237],
  scl [-223,-226,-228,-231,-242],
  scl [-223,-226,-228,-232,-234],
  scl [-223,-226,-228,-232,-235],
  scl [-223,-226,-228,-232,-236],
  scl [-223,-226,-228,-232,-237]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-226,-228,-232,-242],
  scl [-223,-226,-228,-232,-243],
  scl [-223,-226,-237,-242,-243],
  scl [-223,-227,-228,-230,-231],
  scl [-223,-227,-228,-230,-232],
  scl [-223,-227,-228,-230,-242],
  scl [-223,-227,-228,-231,-236],
  scl [-223,-227,-228,-231,-237],
  scl [-223,-227,-228,-231,-242],
  scl [-223,-227,-228,-231,-243],
  scl [-223,-227,-228,-232,-234],
  scl [-223,-227,-228,-232,-236],
  scl [-223,-227,-228,-232,-237],
  scl [-223,-227,-228,-234,-236],
  scl [-223,-227,-228,-234,-237],
  scl [-223,-227,-228,-235,-236],
  scl [-223,-227,-228,-235,-237],
  scl [-223,-227,-228,-236,-237],
  scl [-223,-227,-228,-236,-242],
  scl [-223,-227,-228,-237,-242]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-227,-228,-237,-243],
  scl [-223,-227,-232,-242,-243],
  scl [-223,-228,-230,-231,-232],
  scl [-223,-228,-230,-232,-234],
  scl [-223,-228,-230,-232,-236],
  scl [-223,-228,-230,-232,-237],
  scl [-223,-228,-230,-232,-242],
  scl [-223,-228,-232,-237,-242],
  scl [-223,-228,-234,-235,-237],
  scl [-223,-228,-234,-236,-237],
  scl [-223,-228,-235,-236,-237],
  scl [-223,-236,-237,-242,-243],
  scl [-224,-225,-226,-227,-228],
  scl [-224,-225,-226,-228,-230],
  scl [-224,-225,-226,-228,-231],
  scl [-224,-225,-226,-228,-232],
  scl [-224,-225,-226,-228,-237],
  scl [-224,-225,-226,-228,-241],
  scl [-224,-225,-226,-228,-242],
  scl [-224,-225,-226,-228,-243]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-225,-227,-228,-230],
  scl [-224,-225,-227,-228,-231],
  scl [-224,-225,-227,-228,-232],
  scl [-224,-225,-227,-228,-234],
  scl [-224,-225,-227,-228,-235],
  scl [-224,-225,-227,-228,-236],
  scl [-224,-225,-227,-228,-237],
  scl [-224,-225,-227,-228,-242],
  scl [-224,-225,-227,-228,-243],
  scl [-224,-225,-228,-230,-232],
  scl [-224,-225,-228,-230,-237],
  scl [-224,-225,-228,-230,-242],
  scl [-224,-225,-228,-232,-234],
  scl [-224,-225,-228,-232,-237],
  scl [-224,-225,-228,-232,-242],
  scl [-224,-225,-228,-232,-243],
  scl [-224,-225,-228,-237,-242],
  scl [-224,-225,-228,-237,-243],
  scl [-224,-225,-228,-241,-242],
  scl [-224,-226,-227,-228,-230]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-224,-226,-227,-228,-231],
  scl [-224,-226,-227,-228,-232],
  scl [-224,-226,-227,-228,-234],
  scl [-224,-226,-227,-228,-236],
  scl [-224,-226,-227,-228,-237],
  scl [-224,-226,-227,-228,-242],
  scl [-224,-226,-227,-228,-243],
  scl [-224,-226,-228,-230,-231],
  scl [-224,-226,-228,-230,-232],
  scl [-224,-226,-228,-231,-232],
  scl [-224,-226,-228,-231,-235],
  scl [-224,-226,-228,-231,-237],
  scl [-224,-226,-228,-231,-243],
  scl [-224,-226,-228,-232,-237],
  scl [-224,-226,-228,-232,-243],
  scl [-224,-226,-228,-242,-243],
  scl [-224,-227,-228,-230,-232],
  scl [-224,-227,-228,-230,-243],
  scl [-224,-227,-228,-231,-234],
  scl [-224,-227,-228,-231,-236]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-224,-227,-228,-231,-237],
  scl [-224,-227,-228,-231,-242],
  scl [-224,-227,-228,-231,-243],
  scl [-224,-227,-228,-232,-237],
  scl [-224,-227,-228,-232,-242],
  scl [-224,-227,-228,-236,-242],
  scl [-224,-227,-228,-236,-243],
  scl [-224,-227,-228,-237,-242],
  scl [-224,-227,-228,-237,-243],
  scl [-224,-228,-230,-242,-243],
  scl [-224,-228,-231,-242,-243],
  scl [-224,-228,-241,-242,-243],
  scl [-225,-226,-227,-228,-230],
  scl [-225,-226,-227,-228,-231],
  scl [-225,-226,-227,-228,-232],
  scl [-225,-226,-227,-228,-234],
  scl [-225,-226,-227,-228,-235],
  scl [-225,-226,-227,-228,-236],
  scl [-225,-226,-227,-228,-237],
  scl [-225,-226,-227,-228,-242]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-225,-226,-227,-228,-243],
  scl [-225,-226,-228,-230,-231],
  scl [-225,-226,-228,-230,-232],
  scl [-225,-226,-228,-230,-243],
  scl [-225,-226,-228,-231,-232],
  scl [-225,-226,-228,-231,-243],
  scl [-225,-226,-228,-232,-234],
  scl [-225,-226,-228,-232,-236],
  scl [-225,-226,-228,-232,-237],
  scl [-225,-226,-228,-232,-243],
  scl [-225,-226,-228,-237,-243],
  scl [-225,-227,-228,-230,-232],
  scl [-225,-227,-228,-230,-243],
  scl [-225,-227,-228,-231,-232],
  scl [-225,-227,-228,-232,-234],
  scl [-225,-227,-228,-232,-236],
  scl [-225,-227,-228,-232,-237],
  scl [-225,-227,-228,-232,-242],
  scl [-225,-227,-228,-232,-243],
  scl [-225,-227,-228,-237,-242]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-225,-227,-228,-237,-243],
  scl [-225,-228,-230,-232,-234],
  scl [-225,-228,-230,-232,-236],
  scl [-225,-228,-230,-232,-237],
  scl [-225,-228,-230,-242,-243],
  scl [-225,-228,-232,-237,-243],
  scl [-225,-228,-241,-242,-243],
  scl [-226,-227,-228,-230,-231],
  scl [-226,-227,-228,-230,-232],
  scl [-226,-227,-228,-230,-234],
  scl [-226,-227,-228,-230,-236],
  scl [-226,-227,-228,-230,-237],
  scl [-226,-227,-228,-230,-242],
  scl [-226,-227,-228,-231,-232],
  scl [-226,-227,-228,-231,-235],
  scl [-226,-227,-228,-231,-236],
  scl [-226,-227,-228,-231,-237],
  scl [-226,-227,-228,-231,-242],
  scl [-226,-227,-228,-231,-243],
  scl [-226,-227,-228,-232,-235]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-226,-227,-228,-232,-236],
  scl [-226,-227,-228,-232,-237],
  scl [-226,-227,-228,-232,-242],
  scl [-226,-227,-228,-232,-243],
  scl [-226,-227,-228,-234,-237],
  scl [-226,-227,-228,-234,-241],
  scl [-226,-227,-228,-234,-242],
  scl [-226,-227,-228,-236,-237],
  scl [-226,-227,-228,-236,-243],
  scl [-226,-227,-228,-237,-241],
  scl [-226,-227,-228,-237,-242],
  scl [-226,-228,-230,-237,-243],
  scl [-226,-228,-231,-234,-237],
  scl [-226,-228,-231,-235,-237],
  scl [-226,-228,-231,-235,-238],
  scl [-226,-228,-231,-235,-243],
  scl [-226,-228,-231,-237,-243],
  scl [-226,-228,-241,-242,-243],
  scl [-226,-231,-235,-242,-243],
  scl [-226,-231,-237,-242,-243]
]
noncomputable def baseTableC12 : List Clause := [
  scl [-227,-228,-231,-236,-237],
  scl [-227,-228,-231,-237,-242],
  scl [-227,-228,-231,-237,-243],
  scl [-227,-228,-241,-242,-243],
  scl [-227,-232,-237,-242,-243],
  scl [-228,-232,-241,-242,-243],
  scl [-228,-237,-241,-242,-243],
  scl [-1],
  scl [-7],
  scl [-12],
  scl [-19],
  scl [-16],
  scl [-21],
  scl [28],
  scl [51],
  scl [-61]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [44,40], ⟨0, 0, [(40,1),(44,1)]⟩),
  (scl [49,46], ⟨0, 0, [(46,1),(49,1)]⟩),
  (scl [10,9], ⟨0, 0, [(9,1),(10,-1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [17,14], ⟨0, 0, [(14,-1),(17,1)]⟩),
  (scl [17,10], ⟨0, 0, [(10,-1),(17,1)]⟩),
  (scl [17,15], ⟨0, 0, [(15,-1),(17,1)]⟩),
  (scl [20,11], ⟨0, 0, [(11,-1),(20,1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [39,28,17,8], ⟨0, 0, [(8,-1),(17,1),(28,-1),(39,1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [60,73,13], ⟨0, 0, [(13,-1),(60,1),(73,1)]⟩),
  (scl [74,56,13], ⟨0, 0, [(13,-1),(56,1),(74,1)]⟩),
  (scl [60,77,13], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [54,34], ⟨0, 0, [(34,-1),(54,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [71,51,56,17,13], ⟨0, 0, [(51,-1),(56,1),(71,-1)]⟩),
  (scl [72,51,56], ⟨0, 0, [(51,-1),(56,1),(72,-1)]⟩),
  (scl [63,51,67], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩),
  (scl [51,35,13], ⟨0, 0, [(13,1),(35,-1),(51,-1)]⟩),
  (scl [77,63,13], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [63,78,13], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [34,28,17,8,-141], ⟨141, 1, [(8,1),(17,1),(28,1),(34,-1)]⟩),
  (scl [141,34,17,13,8,-101], ⟨101, 1, [(8,1),(13,1),(17,1),(34,-2),(141,-1)]⟩),
  (scl [34,24,17,13,8,-141], ⟨141, 1, [(8,1),(13,1),(17,1),(24,-1),(34,-1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [51,141,34,13,-20], ⟨20, 1, [(13,-1),(34,1),(51,-1),(141,1)]⟩),
  (scl [51,55,-61,17], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [75,63,51,13], ⟨0, 0, [(51,1),(63,1),(75,-1)]⟩),
  (scl [70,25,8], ⟨0, 0, [(8,1),(25,-1),(70,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [54,37,17], ⟨0, 0, [(17,-1),(37,1),(54,1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [63,51,81,25,8], ⟨0, 0, [(8,-1),(25,1),(51,1),(63,1),(81,-1)]⟩),
  (scl [68,81,17], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [57,81,17], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [51,66,17], ⟨0, 0, [(17,-1),(51,1),(66,1)]⟩),
  (scl [53,13], ⟨0, 0, [(13,-1),(53,1)]⟩),
  (scl [13,10], ⟨0, 0, [(10,-1),(13,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [41,18], ⟨0, 0, [(18,-1),(41,1)]⟩),
  (scl [51,39,28,18,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(39,1)]⟩),
  (scl [62,69,28,8], ⟨0, 0, [(62,1),(69,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [71,57,51,34,28,18,13,8], ⟨0, 0, [(8,1),(18,-1),(28,1),(51,-1),(57,1),(71,-1)]⟩),
  (scl [51,120,34,28,18,8], ⟨0, 0, [(8,1),(18,-2),(28,1),(34,1),(120,-2)]⟩),
  (scl [51,58,117,34,28,18,8], ⟨0, 0, [(8,1),(18,-1),(51,1),(117,-1)]⟩),
  (scl [69,28,13,8], ⟨0, 0, [(8,1),(13,-1),(28,1),(69,-1)]⟩),
  (scl [63,51,68,34,28,18,8], ⟨0, 0, [(18,-1),(34,1),(63,1),(68,-1)]⟩),
  (scl [14,10], ⟨0, 0, [(10,-1),(14,1)]⟩),
  (scl [18,15], ⟨0, 0, [(15,-1),(18,1)]⟩),
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [45,25,9], ⟨0, 0, [(9,-1),(25,1),(45,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [51,55,14], ⟨0, 0, [(14,-1),(51,1),(55,1)]⟩),
  (scl [71,57,51,44,14], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [51,58,18,14], ⟨0, 0, [(14,-1),(18,1),(51,1),(58,-1)]⟩),
  (scl [52,51,18,14], ⟨0, 0, [(14,-1),(52,1)]⟩),
  (scl [18,9,-110], ⟨110, 1, [(9,1),(18,-1)]⟩),
  (scl [-49,25,9], ⟨49, 1, [(9,1),(25,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [59,9,-163], ⟨163, 1, [(9,1),(59,1)]⟩),
  (scl [62,51,78,44,25,18,14,9], ⟨0, 0, [(9,1),(14,1),(18,-1),(25,-1),(51,-1),(62,1),(78,-1)]⟩),
  (scl [73,25,9], ⟨0, 0, [(25,-1),(73,1)]⟩),
  (scl [51,44,25,18,9,-161], ⟨161, 1, [(9,1),(18,1),(25,-1),(44,1),(51,1)]⟩),
  (scl [34,14], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [53,28,9], ⟨0, 0, [(9,-1),(53,1)]⟩),
  (scl [54,14], ⟨0, 0, [(14,-1),(54,1)]⟩),
  (scl [56,78,44,18,14], ⟨0, 0, [(44,-1),(56,1),(78,-1)]⟩),
  (scl [63,78,44,28,9], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [62,78,44,28,14,9], ⟨0, 0, [(9,1),(14,-1),(28,1),(44,-1),(62,1),(78,-1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩),
  (scl [45,28,14,9], ⟨0, 0, [(9,-1),(14,1),(28,-1),(45,1)]⟩),
  (scl [14,11], ⟨0, 0, [(11,-1),(14,1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [69,25,8], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [33,14], ⟨0, 0, [(14,-1),(33,1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [67,78,35,14], ⟨0, 0, [(14,-1),(35,1),(67,1),(78,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [60,75,18,14], ⟨0, 0, [(14,1),(18,-1),(60,1),(75,-1)]⟩),
  (scl [75,63,18,14], ⟨0, 0, [(14,1),(18,-1),(63,1),(75,-1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [57,81,14], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [3,8], ⟨0, 0, [(3,-1),(8,1)]⟩),
  (scl [4,8], ⟨0, 0, [(4,-1),(8,1)]⟩),
  (scl [5,8], ⟨0, 0, [(5,-1),(8,1)]⟩),
  (scl [8,6], ⟨0, 0, [(6,-1),(8,1)]⟩),
  (scl [-61,2,8], ⟨61, 1, [(2,1),(8,-1)]⟩),
  (scl [78,-70,24,8], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [75,107,8], ⟨0, 0, [(8,-1),(75,1),(107,1)]⟩),
  (scl [75,108,8], ⟨0, 0, [(75,1),(108,-1)]⟩),
  (scl [75,18,8,-183], ⟨183, 1, [(8,1),(18,1),(75,1)]⟩),
  (scl [56,3,28,18], ⟨0, 0, [(3,-1),(18,1),(28,-1),(56,1)]⟩),
  (scl [4,9], ⟨0, 0, [(4,-1),(9,1)]⟩),
  (scl [18,6], ⟨0, 0, [(6,-1),(18,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [163,-61,44,9], ⟨61, 1, [(9,-1),(44,-1),(163,1)]⟩),
  (scl [163,14,-166], ⟨166, 1, [(14,1),(163,1)]⟩),
  (scl [52,3,28], ⟨0, 0, [(3,-1),(52,1)]⟩),
  (scl [161,2,37,-184], ⟨184, 1, [(2,3),(37,-3),(161,2)]⟩),
  (scl [161,2,14,-182], ⟨182, 1, [(2,3),(14,3),(161,1)]⟩),
  (scl [161,2,37,18,-181], ⟨181, 1, [(2,3),(18,3),(37,-3),(161,2)]⟩),
  (scl [2,28,-142], ⟨142, 1, [(2,1),(28,1)]⟩),
  (scl [2,28,9,-183], ⟨183, 1, [(2,1),(9,1),(28,1)]⟩),
  (scl [-62,2,9], ⟨62, 1, [(2,1),(9,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [161,2,-185], ⟨185, 1, [(2,3),(161,1)]⟩),
  (scl [72,2,28,14,-37], ⟨37, 1, [(2,1),(14,-1),(28,1),(72,-1)]⟩),
  (scl [115,28,14,9,-37], ⟨37, 1, [(9,1),(14,-1),(28,1),(115,-1)]⟩),
  (scl [51,18,14,-37], ⟨37, 1, [(14,-1),(18,1),(51,1)]⟩),
  (scl [62,3,9], ⟨0, 0, [(3,-1),(9,1),(62,1)]⟩),
  (scl [40,14], ⟨0, 0, [(14,-1),(40,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [39,24,8], ⟨0, 0, [(8,-1),(24,1),(39,1)]⟩),
  (scl [97,2,18], ⟨0, 0, [(2,1),(18,-1),(97,-1)]⟩),
  (scl [51,26,8], ⟨0, 0, [(8,1),(26,-1),(51,-1)]⟩),
  (scl [51,67,2,38,25], ⟨0, 0, [(2,-1),(25,1),(38,1),(51,-1),(67,1)]⟩),
  (scl [51,78,142,18], ⟨0, 0, [(18,-1),(51,-1),(78,-1),(142,1)]⟩),
  (scl [18,11], ⟨0, 0, [(11,-1),(18,1)]⟩),
  (scl [51,35,10], ⟨0, 0, [(10,-1),(35,1),(51,1)]⟩),
  (scl [66,18], ⟨0, 0, [(18,-1),(66,1)]⟩),
  (scl [5,9], ⟨0, 0, [(5,-1),(9,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [5,14], ⟨0, 0, [(5,-1),(14,1)]⟩),
  (scl [4,44,-190], ⟨190, 1, [(4,1),(44,1)]⟩),
  (scl [81,-61,18,14], ⟨61, 1, [(14,-1),(18,1),(81,1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [49,28,17,9], ⟨0, 0, [(9,-1),(17,1),(28,-1),(49,1)]⟩),
  (scl [20,15], ⟨0, 0, [(15,-1),(20,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [115,49,32], ⟨0, 0, [(32,1),(49,1),(115,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (scl [59,-61,42,20], ⟨61, 1, [(20,-1),(42,1),(59,1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (scl [53,33], ⟨0, 0, [(33,-1),(53,1)]⟩),
  (scl [111,49,42,32,20,17], ⟨0, 0, [(32,1),(42,-1),(111,-1)]⟩),
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩),
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [71,106,49,44,32,28,17], ⟨0, 0, [(17,-2),(32,1),(106,1)]⟩),
  (scl [71,107,49,44,32,28,20,17], ⟨0, 0, [(17,-1),(20,-1),(32,1),(107,1)]⟩),
  (scl [71,108,49,44,32,28,20,17], ⟨0, 0, [(20,-1),(32,1),(108,-1)]⟩),
  (scl [71,109,49,44,32,28,20,17], ⟨0, 0, [(20,-1),(32,1),(109,-1)]⟩),
  (scl [71,112,49,44,32,28,17], ⟨0, 0, [(17,-1),(32,1),(112,-1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [62,51,66,49,37], ⟨0, 0, [(37,-1),(49,1),(51,1),(62,1),(66,1)]⟩),
  (scl [51,46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [51,120,32], ⟨0, 0, [(32,1),(51,1),(120,-1)]⟩),
  (scl [75,81,46], ⟨0, 0, [(46,1),(75,1),(81,-1)]⟩),
  (scl [51,78,81,46], ⟨0, 0, [(46,1),(51,1),(78,1),(81,-1)]⟩),
  (scl [73,46], ⟨0, 0, [(46,-1),(73,1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [49,44,37,14,-161], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [32,14], ⟨0, 0, [(14,-1),(32,1)]⟩),
  (scl [41,14], ⟨0, 0, [(14,-1),(41,1)]⟩),
  (scl [46,14], ⟨0, 0, [(14,-1),(46,1)]⟩),
  (scl [116,51,44,24], ⟨0, 0, [(24,-1),(44,-1),(51,1),(116,1)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [59,13,-142], ⟨142, 1, [(13,1),(59,1)]⟩),
  (scl [-8,44,28,13], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [142,-59,13], ⟨59, 1, [(13,-1),(142,1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩),
  (scl [76,63,51,44,37,13], ⟨0, 0, [(37,-1),(51,1),(63,1),(76,-1)]⟩),
  (scl [76,56,44,37,13], ⟨0, 0, [(44,-1),(56,1),(76,-1)]⟩),
  (scl [58,49,17,13], ⟨0, 0, [(13,-1),(17,1),(49,1),(58,-1)]⟩),
  (scl [54,49,13], ⟨0, 0, [(13,-1),(49,1),(54,1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [4,13], ⟨0, 0, [(4,-1),(13,1)]⟩),
  (scl [51,3,28,20,17,13], ⟨0, 0, [(3,-1),(13,1),(17,-1),(20,1),(28,-1),(51,1)]⟩),
  (scl [51,69,20,17], ⟨0, 0, [(17,-1),(20,1),(51,1),(69,-1)]⟩),
  (scl [5,13], ⟨0, 0, [(5,-1),(13,1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [142,39,13], ⟨0, 0, [(13,1),(39,1),(142,-1)]⟩),
  (scl [51,39,20,13], ⟨0, 0, [(13,1),(20,-1),(39,1),(51,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [116,42,2,17], ⟨0, 0, [(42,-1),(116,1)]⟩),
  (scl [117,42,2,17], ⟨0, 0, [(17,1),(42,-1),(117,-1)]⟩),
  (scl [118,142,42,2,17], ⟨0, 0, [(2,1),(17,1),(42,-1),(118,-1),(142,-1)]⟩),
  (scl [-44,144,2,13], ⟨44, 1, [(2,-1),(13,-1),(144,1)]⟩),
  (scl [51,126,2,13,-144], ⟨144, 1, [(2,1),(13,1),(51,1),(126,-1)]⟩),
  (scl [3,39,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(39,1)]⟩),
  (scl [121,51,3,37,28,13], ⟨0, 0, [(3,-2),(13,1),(51,1),(121,1)]⟩),
  (scl [51,122,3,37,28,13], ⟨0, 0, [(3,-1),(13,1),(51,1),(122,-1)]⟩),
  (scl [51,126,3,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(51,1),(126,-1)]⟩),
  (scl [51,28,13,123], ⟨0, 0, [(28,-1),(51,1),(123,-1)]⟩),
  (scl [3,37,-163], ⟨163, 1, [(3,1),(37,1)]⟩),
  (scl [51,124,28,13], ⟨0, 0, [(28,-1),(51,1),(124,-1)]⟩),
  (scl [3,45,25], ⟨0, 0, [(3,-1),(25,1),(45,1)]⟩),
  (scl [17,6], ⟨0, 0, [(6,-1),(17,1)]⟩),
  (scl [101,159,17,13,8,-160], ⟨160, 1, [(8,-1),(13,1),(17,-1),(101,-1),(159,2)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [60,17,8,-159], ⟨159, 1, [(8,1),(17,1),(60,1)]⟩),
  (scl [157,13,-159], ⟨159, 1, [(13,-1),(157,1)]⟩),
  (scl [60,2,34], ⟨0, 0, [(2,-1),(34,1),(60,1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [60,75,51,37], ⟨0, 0, [(37,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [75,-61,42,13], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩),
  (scl [78,-61,17,13], ⟨61, 1, [(13,-1),(17,1),(78,1)]⟩),
  (scl [71,-70,37,17,13], ⟨70, 1, [(13,1),(17,-1),(37,1),(71,1)]⟩),
  (scl [62,-1,13], ⟨1, 1, [(13,1),(62,1)]⟩),
  (scl [158,141,-62,37,28,13], ⟨62, 2, [(13,-2),(28,2),(37,2),(141,-3),(158,1)]⟩),
  (scl [71,58,117,28,20,17,13,8], ⟨0, 0, [(17,1),(20,-1),(58,-1),(71,1),(117,-1)]⟩),
  (scl [71,58,120,28,20,17,13,8], ⟨0, 0, [(17,1),(20,-1),(58,-1),(71,1),(120,-1)]⟩),
  (scl [71,54,117,28,20,17,13,8], ⟨0, 0, [(20,-1),(54,1),(71,1),(117,-1)]⟩),
  (scl [71,54,120,28,20,17,13,8], ⟨0, 0, [(20,-1),(54,1),(71,1),(120,-1)]⟩),
  (scl [72,37,17,13,8,-157], ⟨157, 1, [(8,1),(13,1),(17,1),(37,1),(72,1)]⟩),
  (scl [67,141,-72,37,20,17,13], ⟨72, 1, [(13,1),(17,-1),(20,1),(37,1),(67,1),(141,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [76,68,141,37,13], ⟨0, 0, [(68,1),(76,-1)]⟩),
  (scl [76,57,13], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [63,141,37,17,8,-178], ⟨178, 1, [(8,1),(17,1),(37,-1),(63,1),(141,1)]⟩),
  (scl [63,141,17,13,8,-177], ⟨177, 1, [(8,2),(13,2),(17,2),(63,2),(141,1)]⟩),
  (scl [63,141,37,17,8,-176], ⟨176, 1, [(8,1),(17,2),(37,-1),(63,1),(141,1)]⟩),
  (scl [63,141,20,17,13,8,-175], ⟨175, 1, [(8,2),(13,2),(17,2),(20,2),(63,2),(141,1)]⟩),
  (scl [63,141,17,8,-179], ⟨179, 1, [(8,2),(17,2),(63,2),(141,1)]⟩),
  (scl [63,141,37,17,-128], ⟨128, 1, [(17,1),(37,-1),(63,1),(141,1)]⟩),
  (scl [56,-63,141,37,20,17,13], ⟨63, 1, [(13,1),(17,-1),(20,1),(37,1),(56,1),(141,-1)]⟩),
  (scl [74,63,51,13], ⟨0, 0, [(13,-1),(51,1),(63,1),(74,1)]⟩),
  (scl [60,51,81,141,13], ⟨0, 0, [(13,1),(51,1),(60,1),(81,-1),(141,-1)]⟩),
  (scl [37,28,8,-141], ⟨141, 1, [(8,1),(28,1),(37,1)]⟩),
  (scl [51,28,20,13,8,-17], ⟨17, 1, [(8,-1),(13,1),(20,1),(28,-1),(51,1)]⟩),
  (scl [51,54,81,46,37,28,13,8], ⟨0, 0, [(37,-1),(46,1),(51,1),(54,-1),(81,-1)]⟩),
  (scl [51,54,-61,47,28,13,8], ⟨61, 1, [(8,-1),(13,1),(28,-1),(47,1),(51,1),(54,-1)]⟩),
  (scl [63,51,81,47,37,28,13,8], ⟨0, 0, [(13,-1),(37,-1),(47,1),(51,2),(63,1),(81,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [51,56,81,47,37,28,13,8], ⟨0, 0, [(13,-1),(37,-1),(47,1),(51,1),(56,1),(81,-1)]⟩),
  (scl [57,81,46,37,28,13,8], ⟨0, 0, [(8,-1),(46,1),(57,1),(81,-1)]⟩),
  (scl [57,51,81,47,13], ⟨0, 0, [(13,-1),(47,1),(51,1),(57,1),(81,-1)]⟩),
  (scl [55,47,37,28,13,8,-158], ⟨158, 1, [(8,3),(13,2),(28,1),(37,1),(47,2),(55,-2)]⟩),
  (scl [60,51,3,42,28], ⟨0, 0, [(3,-1),(28,-1),(42,1),(51,1),(60,1)]⟩),
  (scl [121,51,2,13], ⟨0, 0, [(2,-1),(51,1),(121,1)]⟩),
  (scl [51,122,2,13], ⟨0, 0, [(51,1),(122,-1)]⟩),
  (scl [34,28,6], ⟨0, 0, [(6,-1),(34,1)]⟩),
  (scl [13,6], ⟨0, 0, [(6,-1),(13,1)]⟩),
  (scl [51,58,42,34], ⟨0, 0, [(34,-1),(42,1),(51,1),(58,-1)]⟩),
  (scl [57,51,3,42,34,28], ⟨0, 0, [(3,-1),(34,1),(57,1)]⟩),
  (scl [116,51,3], ⟨0, 0, [(3,-1),(51,1),(116,1)]⟩),
  (scl [51,117,3], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [70,51,-55,44,13], ⟨55, 1, [(13,1),(44,1),(51,-1),(70,-1)]⟩),
  (scl [51,47,44,34], ⟨0, 0, [(34,-1),(44,-1),(47,1),(51,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [60,49,3,18,13], ⟨0, 0, [(3,-1),(13,2),(18,-1),(49,-1),(60,1)]⟩),
  (scl [51,58,118,49,3,28,18,13], ⟨0, 0, [(51,1),(58,-1),(118,-1)]⟩),
  (scl [51,58,120,49,3,28,18,13], ⟨0, 0, [(13,1),(18,-1),(120,-1)]⟩),
  (scl [51,118,55,3,34,28,18], ⟨0, 0, [(18,-1),(34,1),(118,-1)]⟩),
  (scl [51,120,55,3,34,28,18], ⟨0, 0, [(18,-1),(34,1),(120,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [17,11], ⟨0, 0, [(11,-1),(17,1)]⟩),
  (scl [81,118,8], ⟨0, 0, [(81,1),(118,-1)]⟩),
  (scl [77,56,13], ⟨0, 0, [(56,1),(77,-1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [125,13,-21], ⟨21, 1, [(13,1),(125,-1)]⟩),
  (scl [52,13], ⟨0, 0, [(13,-1),(52,1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [76,58,18,13], ⟨0, 0, [(13,-1),(18,1),(58,-1),(76,1)]⟩),
  (scl [76,63,34,28,18,13,8], ⟨0, 0, [(13,1),(18,-1),(63,1),(76,-1)]⟩),
  (scl [60,76,28,18,13,8], ⟨0, 0, [(8,-1),(13,2),(18,-1),(28,-1),(60,1),(76,-1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [51,-78,55,13], ⟨78, 1, [(13,1),(51,-1),(55,-1)]⟩),
  (scl [51,44,34,18,13,183,-181], ⟨181, 1, [(13,-1),(18,2),(34,1),(44,2),(51,-1),(183,3)]⟩),
  (scl [51,55,44,34,18,13,-162], ⟨162, 1, [(13,2),(18,2),(34,1),(44,2),(51,-1),(55,-3)]⟩),
  (scl [51,44,34,18,13,183,-184], ⟨184, 1, [(13,-1),(18,-1),(34,1),(44,2),(51,-1),(183,3)]⟩),
  (scl [51,44,34,18,13,183,-182], ⟨182, 1, [(13,-2),(18,1),(34,2),(44,1),(51,1),(183,3)]⟩),
  (scl [51,44,34,18,13,-161], ⟨161, 1, [(13,1),(18,1),(34,-1),(44,1),(51,1)]⟩),
  (scl [13,183,-163], ⟨163, 1, [(13,-1),(183,1)]⟩),
  (scl [-55,18,13,8,183], ⟨55, 1, [(8,1),(13,1),(18,1),(183,-1)]⟩),
  (scl [60,51,81,44,34,18,13], ⟨0, 0, [(13,-1),(34,1),(44,-1),(51,1),(60,1),(81,-1)]⟩),
  (scl [74,51,34,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(34,-1),(51,1),(74,1)]⟩),
  (scl [75,57,51,34,13], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [60,75,51,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(51,1),(60,1),(75,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [75,51,58,120,34,28,13,8], ⟨0, 0, [(51,1),(58,-1),(120,-1)]⟩),
  (scl [75,51,58,117,34,28,13,8], ⟨0, 0, [(51,1),(58,-1),(117,-1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [75,51,106,8], ⟨0, 0, [(8,-1),(75,1),(106,1)]⟩),
  (scl [109,55,28,13], ⟨0, 0, [(13,1),(28,-1),(55,-1),(109,-1)]⟩),
  (scl [112,51,55,13,8], ⟨0, 0, [(8,1),(55,-1),(112,-1)]⟩),
  (scl [114,34,28,13], ⟨0, 0, [(13,1),(28,-1),(34,-1),(114,-1)]⟩),
  (scl [117,55,34,8], ⟨0, 0, [(8,1),(55,-1),(117,-1)]⟩),
  (scl [110,55,-59,8], ⟨59, 1, [(8,1),(55,-1),(110,-1)]⟩),
  (scl [51,111,120,34,28,13,8], ⟨0, 0, [(111,1),(120,-1)]⟩),
  (scl [51,115,55,-59,28,8], ⟨59, 1, [(8,1),(28,1),(51,-1),(55,-1),(115,-1)]⟩),
  (scl [28,20,13,8,-42], ⟨42, 1, [(8,-1),(13,1),(20,1),(28,-1)]⟩),
  (scl [76,56,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(56,1),(76,-1)]⟩),
  (scl [142,-55,42,24,13,8], ⟨55, 1, [(8,1),(13,1),(24,-1),(42,1),(142,-1)]⟩),
  (scl [60,-2,45,8], ⟨2, 1, [(8,1),(45,-1),(60,1)]⟩),
  (scl [51,58,44,34,20], ⟨0, 0, [(20,1),(34,-1),(44,-1),(51,1),(58,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [-8,42,28,20,13], ⟨8, 1, [(13,1),(20,1),(28,-1),(42,-1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [71,81,20,14], ⟨0, 0, [(14,-1),(20,1),(71,-1),(81,1)]⟩),
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [62,65,49], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [51,49,2,20,-143], ⟨143, 1, [(2,2),(20,1),(49,1),(51,1)]⟩),
  (scl [51,64,20,17], ⟨0, 0, [(17,-1),(64,1)]⟩),
  (scl [68,2,20], ⟨0, 0, [(2,-1),(20,1),(68,1)]⟩),
  (scl [38,26,20], ⟨0, 0, [(20,1),(26,-1),(38,-1)]⟩),
  (scl [81,-71,20,17], ⟨71, 1, [(17,-1),(20,1),(81,1)]⟩),
  (scl [71,141,142,-54,33,17], ⟨54, 1, [(17,1),(33,1),(71,1),(141,1),(142,-2)]⟩),
  (scl [142,-70,17], ⟨70, 1, [(17,-1),(142,1)]⟩),
  (scl [142,3,28], ⟨0, 0, [(3,-1),(28,-1),(142,1)]⟩),
  (scl [120,142,42,33,20,17], ⟨0, 0, [(33,1),(42,-1),(120,-1)]⟩),
  (scl [3,42,33,20], ⟨0, 0, [(3,-1),(20,1),(33,1),(42,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [3,44,33], ⟨0, 0, [(3,-1),(33,1),(44,1)]⟩),
  (scl [42,37,28,20,9,-161], ⟨161, 1, [(9,1),(20,1),(28,1),(37,1),(42,-1)]⟩),
  (scl [-61,3,42,37,20,9], ⟨61, 1, [(3,1),(9,-1),(20,-1),(37,1),(42,1)]⟩),
  (scl [142,20,9,-206], ⟨206, 1, [(9,1),(20,1),(142,1)]⟩),
  (scl [77,58,3,42,28,20,17,9], ⟨0, 0, [(9,-1),(17,1),(58,-1),(77,1)]⟩),
  (scl [77,54,3,42,28,20,17,9], ⟨0, 0, [(9,-1),(54,1),(77,1)]⟩),
  (scl [141,28,8,-37], ⟨37, 1, [(8,-1),(28,-1),(141,1)]⟩),
  (scl [115,-8,42,28,20,17], ⟨8, 1, [(17,1),(20,1),(28,-1),(42,-1),(115,1)]⟩),
  (scl [120,141,-8,42,28,17], ⟨8, 1, [(17,-1),(28,-1),(42,1),(120,1),(141,1)]⟩),
  (scl [160,141,-62,42,28,20,8], ⟨62, 2, [(8,-2),(20,2),(28,-2),(42,-2),(141,-1),(160,1)]⟩),
  (scl [42,20,8,-24], ⟨24, 1, [(8,1),(20,-1),(42,1)]⟩),
  (scl [60,4,42,37,28,20,17], ⟨0, 0, [(4,-1),(17,1),(37,-1),(60,1)]⟩),
  (scl [3,39,28,17], ⟨0, 0, [(3,-1),(17,1),(28,-1),(39,1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩),
  (scl [142,39,17], ⟨0, 0, [(17,1),(39,1),(142,-1)]⟩),
  (scl [63,142,17], ⟨0, 0, [(17,1),(63,1),(142,-1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [63,3,17], ⟨0, 0, [(3,-1),(17,1),(63,1)]⟩),
  (scl [57,3,20,9], ⟨0, 0, [(3,-1),(20,1),(57,1)]⟩),
  (scl [55,26], ⟨0, 0, [(26,-1),(55,1)]⟩),
  (scl [5,17], ⟨0, 0, [(5,-1),(17,1)]⟩),
  (scl [3,32], ⟨0, 0, [(3,-1),(32,1)]⟩),
  (scl [44,26,20], ⟨0, 0, [(20,1),(26,-1),(44,-1)]⟩),
  (scl [3,45,34], ⟨0, 0, [(3,-1),(34,1),(45,1)]⟩),
  (scl [53,24], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩),
  (scl [73,3,44,17,9], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [65,17], ⟨0, 0, [(17,-1),(65,1)]⟩),
  (scl [107,141,143,32,20], ⟨0, 0, [(20,-1),(32,1),(107,1),(141,-1)]⟩),
  (scl [108,141,143,32,20], ⟨0, 0, [(20,-1),(32,1),(108,-1)]⟩),
  (scl [109,143,32,20], ⟨0, 0, [(20,-1),(32,1),(109,-1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [141,-49,42,20,17], ⟨49, 1, [(17,-1),(20,-1),(42,1),(141,1)]⟩),
  (scl [143,2,-141], ⟨141, 1, [(2,-2),(143,1)]⟩),
  (scl [78,-75,42,17], ⟨75, 1, [(17,1),(42,-1),(78,1)]⟩),
  (scl [78,2,17,-92], ⟨92, 1, [(2,1),(17,-1),(78,-1)]⟩),
  (scl [20,6], ⟨0, 0, [(6,-1),(20,1)]⟩),
  (scl [63,3,14], ⟨0, 0, [(3,-1),(14,1),(63,1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [37,26,20], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  (scl [60,3,25], ⟨0, 0, [(3,-1),(25,1),(60,1)]⟩),
  (scl [58,3,38,9], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [51,53,20,14], ⟨0, 0, [(14,-2),(20,1),(51,1),(53,1)]⟩),
  (scl [51,56,3,14], ⟨0, 0, [(3,-1),(14,1),(51,-1),(56,1)]⟩),
  (scl [60,3,28,14], ⟨0, 0, [(3,-1),(14,1),(28,-1),(60,1)]⟩),
  (scl [67,142,20], ⟨0, 0, [(20,1),(67,1),(142,-1)]⟩),
  (scl [70,142,14], ⟨0, 0, [(14,-1),(70,-1),(142,1)]⟩),
  (scl [64,9], ⟨0, 0, [(9,-1),(64,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [51,78,3,28,20], ⟨0, 0, [(3,-1),(20,1),(28,-1),(51,1),(78,1)]⟩),
  (scl [75,3,28,20], ⟨0, 0, [(3,-1),(20,1),(28,-1),(75,1)]⟩),
  (scl [52,51,20,14], ⟨0, 0, [(14,-1),(52,1)]⟩),
  (scl [51,58,20,14], ⟨0, 0, [(14,-1),(20,1),(51,1),(58,-1)]⟩),
  (scl [51,66,14], ⟨0, 0, [(14,-1),(51,1),(66,1)]⟩),
  (scl [51,56,68,20,14], ⟨0, 0, [(14,-1),(20,1),(51,1),(56,-1),(68,1)]⟩),
  (scl [72,62,51,28,20,9], ⟨0, 0, [(9,-1),(20,1),(28,-1),(51,1),(62,-1),(72,1)]⟩),
  (scl [60,72,51,20,14], ⟨0, 0, [(14,-1),(20,1),(51,1),(60,-1),(72,1)]⟩),
  (scl [56,3,28,20,9], ⟨0, 0, [(3,-1),(20,1),(28,-1),(56,1)]⟩),
  (scl [49,34,9], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩),
  (scl [-44,78,3,25], ⟨44, 1, [(3,1),(25,-1),(78,-1)]⟩),
  (scl [-70,3,25], ⟨70, 1, [(3,1),(25,-1)]⟩),
  (scl [51,37,20,14], ⟨0, 0, [(14,-1),(20,1),(37,-1),(51,1)]⟩),
  (scl [69,35,20], ⟨0, 0, [(20,1),(35,-1),(69,-1)]⟩),
  (scl [72,62,49,38], ⟨0, 0, [(38,1),(49,-1),(62,-1),(72,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [34,10], ⟨0, 0, [(10,-1),(34,1)]⟩),
  (scl [51,38,20,10], ⟨0, 0, [(10,-1),(20,1),(38,-1),(51,1)]⟩),
  (scl [5,10], ⟨0, 0, [(5,-1),(10,1)]⟩),
  (scl [49,28,14,8], ⟨0, 0, [(8,1),(14,-1),(28,1),(49,-1)]⟩),
  (scl [4,49,28,14], ⟨0, 0, [(4,-1),(14,1),(28,-1),(49,1)]⟩),
  (scl [51,64,142,49,20,14], ⟨0, 0, [(14,-4),(20,2),(49,-2),(51,2),(64,1),(142,1)]⟩),
  (scl [51,59,20,14], ⟨0, 0, [(14,-1),(20,1),(51,1),(59,-1)]⟩),
  (scl [90,141,143,142,9], ⟨0, 0, [(9,-4),(90,-2),(141,-1),(142,-4),(143,3)]⟩),
  (scl [83,143,14], ⟨0, 0, [(14,-1),(83,1)]⟩),
  (scl [89,143,14], ⟨0, 0, [(14,-3),(89,-3),(143,1)]⟩),
  (scl [84,143,142,20,9], ⟨0, 0, [(9,-3),(20,-1),(84,1),(142,-3),(143,2)]⟩),
  (scl [88,143,142,9], ⟨0, 0, [(9,-1),(88,-1),(142,1)]⟩),
  (scl [82,143,142,9], ⟨0, 0, [(9,-1),(82,1)]⟩),
  (scl [87,143,142,20], ⟨0, 0, [(20,1),(87,2),(142,2),(143,-1)]⟩),
  (scl [93,14,9], ⟨0, 0, [(9,-1),(14,1),(93,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [86,141,143,20], ⟨0, 0, [(20,2),(86,2),(141,1),(143,-1)]⟩),
  (scl [92,143,142,9], ⟨0, 0, [(9,-1),(92,-1),(142,-2),(143,1)]⟩),
  (scl [142,-75,20], ⟨75, 1, [(20,-1),(142,1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [81,49,20,-142], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  (scl [141,143,49,40,37,20,123], ⟨0, 0, [(20,-1),(40,1),(123,-1)]⟩),
  (scl [125,141,49,40,37,20], ⟨0, 0, [(20,-1),(40,1),(125,-1)]⟩),
  (scl [124,141,143,142,49,40,37,20], ⟨0, 0, [(20,-1),(40,1),(124,-1)]⟩),
  (scl [121,141,143,49,40,37,20], ⟨0, 0, [(20,-1),(40,1),(121,1),(141,-1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [141,49,42,20,-17], ⟨17, 1, [(20,-1),(42,1),(49,-1),(141,1)]⟩),
  (scl [40,35,20], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [51,81,142,2,37,183], ⟨0, 0, [(2,1),(37,-1),(51,1),(81,-1),(142,1),(183,-1)]⟩),
  (scl [65,142,49,44], ⟨0, 0, [(44,1),(49,1),(65,1),(142,-1)]⟩),
  (scl [59,2,33], ⟨0, 0, [(2,-1),(33,1),(59,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [122,2,20], ⟨0, 0, [(2,1),(20,-1),(122,-1)]⟩),
  (scl [-60,2,25], ⟨60, 1, [(2,1),(25,-1)]⟩),
  (scl [-71,3,9], ⟨71, 1, [(3,1),(9,-1)]⟩),
  (scl [55,3,20,9,-37], ⟨37, 1, [(3,-1),(9,1),(20,1),(55,-1)]⟩),
  (scl [51,44,20,14], ⟨0, 0, [(14,-1),(20,1),(44,-1),(51,1)]⟩),
  (scl [4,45,25], ⟨0, 0, [(4,-1),(25,1),(45,1)]⟩),
  (scl [73,62,51,45,20,14], ⟨0, 0, [(20,-1),(45,2),(51,-1),(62,1),(73,1)]⟩),
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [28,14,-25], ⟨25, 1, [(14,1),(28,-1)]⟩),
  (scl [51,3,45,35,28], ⟨0, 0, [(3,-1),(28,-1),(35,1),(45,1),(51,1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [41,38,20], ⟨0, 0, [(20,-1),(38,1),(41,1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [142,190], ⟨0, 0, [(142,1),(190,-1)]⟩),
  (scl [51,142,49,40,20,8,123], ⟨0, 0, [(8,-1),(40,1),(51,1),(123,-1)]⟩),
  (scl [51,122,142,40,8], ⟨0, 0, [(8,-1),(40,1),(51,1),(122,-1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [51,124,40,8], ⟨0, 0, [(8,-1),(40,1),(51,1),(124,-1)]⟩),
  (scl [121,51,142,40,8], ⟨0, 0, [(8,-2),(40,1),(51,1),(121,1)]⟩),
  (scl [51,5,142,49,44,20], ⟨0, 0, [(5,-1),(44,-1),(142,1)]⟩),
  (scl [106,143,49,32], ⟨0, 0, [(32,3),(49,3),(106,3),(143,-2)]⟩),
  (scl [51,111,49,32,20], ⟨0, 0, [(20,-1),(32,1),(111,-1)]⟩),
  (scl [112,143,49,32], ⟨0, 0, [(32,3),(49,3),(112,-3),(143,-1)]⟩),
  (scl [51,113,143,49,32,20], ⟨0, 0, [(20,-1),(32,1),(113,-1)]⟩),
  (scl [51,114,49,32,28,20], ⟨0, 0, [(28,-1),(49,1),(114,-1)]⟩),
  (scl [110,51,49,32,28], ⟨0, 0, [(28,-1),(32,1),(49,1),(51,1),(110,-1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [163,-55,20,9], ⟨55, 1, [(9,1),(20,1),(163,-1)]⟩),
  (scl [3,45,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(45,1)]⟩),
  (scl [35,11], ⟨0, 0, [(11,-1),(35,1)]⟩),
  (scl [78,113,8], ⟨0, 0, [(78,1),(113,-1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [74,81,34,13], ⟨0, 0, [(34,-1),(74,1),(81,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [42,11], ⟨0, 0, [(11,-1),(42,1)]⟩),
  (scl [34,11], ⟨0, 0, [(11,-1),(34,1)]⟩),
  (scl [13,11], ⟨0, 0, [(11,-1),(13,1)]⟩),
  (scl [75,142,2,-97], ⟨97, 1, [(2,1),(75,1),(142,-1)]⟩),
  (scl [161,34,185,-207], ⟨207, 1, [(34,3),(161,1),(185,1)]⟩),
  (scl [51,113,-108], ⟨108, 1, [(51,1),(113,1)]⟩),
  (scl [92,38,28], ⟨0, 0, [(28,-1),(38,1),(92,-1)]⟩),
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [4,40,28], ⟨0, 0, [(4,-1),(40,1)]⟩),
  (scl [51,47,14], ⟨0, 0, [(14,-1),(47,1),(51,1)]⟩),
  (scl [3,44,24], ⟨0, 0, [(3,-1),(24,1),(44,1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩),
  (scl [2,39,24], ⟨0, 0, [(2,-1),(24,1),(39,1)]⟩),
  (scl [5,40], ⟨0, 0, [(5,-1),(40,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [40,10], ⟨0, 0, [(10,-1),(40,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [32,28,10], ⟨0, 0, [(10,-1),(32,1)]⟩),
  (scl [33,10], ⟨0, 0, [(10,-1),(33,1)]⟩),
  (scl [51,126,40], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [60,75,51,33], ⟨0, 0, [(33,1),(51,1),(60,1),(75,-1)]⟩),
  (scl [4,33], ⟨0, 0, [(4,-1),(33,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [75,163,47,28], ⟨0, 0, [(47,1),(75,1),(163,-1)]⟩),
  (scl [53,44,37,28,190], ⟨0, 0, [(44,1),(53,1),(190,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [47,11], ⟨0, 0, [(11,-1),(47,1)]⟩),
  (scl [69,2,9], ⟨0, 0, [(2,1),(9,-1),(69,-1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [51,81,44,2,9], ⟨0, 0, [(2,1),(9,-1),(44,-1),(51,1),(81,-1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [44,28,8,-13], ⟨13, 1, [(8,1),(28,1),(44,-1)]⟩),
  (scl [63,78,44,37], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [70,54,-12], ⟨12, 1, [(54,1),(70,1)]⟩),
  (scl [75,163,11], ⟨0, 0, [(11,-1),(75,-1),(163,1)]⟩),
  (scl [75,4,37,11], ⟨0, 0, [(4,1),(11,-1),(75,-1)]⟩),
  (scl [15,6], ⟨0, 0, [(6,-1),(15,1)]⟩),
  (scl [46,10], ⟨0, 0, [(10,-1),(46,1)]⟩),
  (scl [46,15], ⟨0, 0, [(15,-1),(46,1)]⟩),
  (scl [47,15], ⟨0, 0, [(15,-1),(47,1)]⟩),
  (scl [78,3,10], ⟨0, 0, [(3,1),(10,-1),(78,-1)]⟩),
  (scl [75,62,51,49,37], ⟨0, 0, [(37,-1),(49,1),(51,1),(62,1),(75,-1)]⟩),
  (scl [75,4,51,59,49,15,-189], ⟨189, 1, [(4,4),(15,-1),(49,2),(51,2),(59,3),(75,-3)]⟩),
  (scl [4,51,56,10], ⟨0, 0, [(4,-1),(10,1),(51,-1),(56,1)]⟩),
  (scl [4,-61,49,37,10], ⟨61, 1, [(4,1),(10,-1),(37,1),(49,-1)]⟩),
  (scl [4,51,59,15,10,-192], ⟨192, 1, [(4,1),(10,1),(15,1),(51,1),(59,1)]⟩),
  (scl [4,51,59,49,15,10,-193], ⟨193, 1, [(4,1),(10,3),(15,3),(49,2),(51,-1),(59,3)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [4,51,59,49,15,10,-191], ⟨191, 1, [(4,3),(10,1),(15,1),(49,2),(51,1),(59,1)]⟩),
  (scl [4,51,-75,10], ⟨75, 1, [(4,1),(10,-1),(51,1)]⟩),
  (scl [4,51,59,15,10,-188], ⟨188, 1, [(4,1),(10,-1),(15,1),(51,1),(59,1)]⟩),
  (scl [4,51,59,49,15,10,-187], ⟨187, 1, [(4,-1),(10,1),(15,1),(49,2),(51,1),(59,1)]⟩),
  (scl [4,51,-59,49,15,10,191], ⟨59, 1, [(4,-3),(10,-1),(15,-1),(49,-2),(51,-1),(191,1)]⟩),
  (scl [72,4,10], ⟨0, 0, [(4,-1),(10,1),(72,1)]⟩),
  (scl [4,64,49,38,28,10], ⟨0, 0, [(10,-1),(28,-1),(38,3),(49,-1),(64,1)]⟩),
  (scl [4,66,49,38,28,15,10], ⟨0, 0, [(15,-1),(38,1),(66,1)]⟩),
  (scl [71,4,49,38,10], ⟨0, 0, [(4,1),(10,-1),(38,1),(49,-1),(71,-1)]⟩),
  (scl [74,49,2,15,10], ⟨0, 0, [(15,-1),(74,1)]⟩),
  (scl [78,2,10], ⟨0, 0, [(2,1),(10,-1),(78,-1)]⟩),
  (scl [51,49,32,15], ⟨0, 0, [(15,-1),(32,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [51,68,78,142,2,14,183], ⟨0, 0, [(14,-1),(51,-1),(68,1),(78,-2),(142,1)]⟩),
  (scl [51,58,120,3,44,28,9], ⟨0, 0, [(51,1),(58,-1),(120,-1)]⟩),
  (scl [51,58,118,3,44,28,9], ⟨0, 0, [(51,1),(58,-1),(118,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [51,-75,3,44,25], ⟨75, 1, [(3,1),(25,-1),(44,-1),(51,1)]⟩),
  (scl [164,3,-161], ⟨161, 1, [(3,-3),(164,1)]⟩),
  (scl [75,-44,51,3,25], ⟨44, 1, [(3,1),(25,-1),(51,1),(75,-1)]⟩),
  (scl [74,51,14], ⟨0, 0, [(14,-1),(51,1),(74,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [75,-44,51,49,3,9], ⟨44, 1, [(3,1),(9,-1),(49,1),(51,1),(75,-1)]⟩),
  (scl [49,28,9,-14], ⟨14, 1, [(9,1),(28,1),(49,-1)]⟩),
  (scl [75,51,2,10], ⟨0, 0, [(2,1),(10,-1),(51,1),(75,-1)]⟩),
  (scl [51,28,18,10], ⟨0, 0, [(10,-1),(18,1),(28,-1),(51,1)]⟩),
  (scl [4,32], ⟨0, 0, [(4,-1),(32,1)]⟩),
  (scl [92,142,2,37,183,-184], ⟨184, 1, [(2,-1),(37,-1),(92,2),(142,2),(183,2)]⟩),
  (scl [76,122,163,37,18,14,9], ⟨0, 0, [(18,1),(76,2),(122,-1),(163,-1)]⟩),
  (scl [76,121,163,37,18,14,9], ⟨0, 0, [(18,1),(76,3),(121,1),(163,-2)]⟩),
  (scl [76,125,163,37,18,14,9], ⟨0, 0, [(14,1),(18,-1),(125,-1)]⟩),
  (scl [76,163,37,25,18,14,9,123], ⟨0, 0, [(18,1),(76,2),(123,-1),(163,-1)]⟩),
  (scl [124,37,25,18,14,9], ⟨0, 0, [(9,1),(18,-1),(124,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [59,-2,44,8], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  (scl [-61,44,2,24], ⟨61, 1, [(2,1),(24,-1),(44,-1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [41,10], ⟨0, 0, [(10,-1),(41,1)]⟩),
  (scl [40,34], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [37,18,-35], ⟨35, 1, [(18,1),(37,-1)]⟩),
  (scl [4,-75,28,15], ⟨75, 1, [(4,1),(15,-1),(28,1)]⟩),
  (scl [35,15], ⟨0, 0, [(15,-1),(35,1)]⟩),
  (scl [4,49,192,-191], ⟨191, 1, [(4,2),(49,2),(192,1)]⟩),
  (scl [4,120,49,28,15,10,190,-192], ⟨192, 1, [(4,1),(10,2),(15,-1),(28,2),(49,-1),(120,-1),(190,1)]⟩),
  (scl [4,117,49,28,15,10,190], ⟨0, 0, [(4,1),(15,-1),(117,-1)]⟩),
  (scl [116,15,10], ⟨0, 0, [(15,-1),(116,1)]⟩),
  (scl [4,52,49,28,10,190], ⟨0, 0, [(52,1),(190,-1)]⟩),
  (scl [4,58,118,49,28,15,10,190], ⟨0, 0, [(15,-1),(58,-1),(118,-1),(190,1)]⟩),
  (scl [63,10,190], ⟨0, 0, [(10,1),(63,1),(190,-1)]⟩),
  (scl [57,28,15,190], ⟨0, 0, [(15,1),(57,1),(190,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [4,54,49,28,10], ⟨0, 0, [(4,-1),(49,1),(54,1)]⟩),
  (scl [62,49,10,190], ⟨0, 0, [(10,1),(49,1),(62,1),(190,-1)]⟩),
  (scl [60,10,190], ⟨0, 0, [(10,1),(60,1),(190,-1)]⟩),
  (scl [42,15], ⟨0, 0, [(15,-1),(42,1)]⟩),
  (scl [76,51,142,49,44,37,28,10], ⟨0, 0, [(10,-1),(28,-1),(37,-1),(51,1),(76,-1),(142,1)]⟩),
  (scl [51,81,142,49,44,37,28,10], ⟨0, 0, [(10,-1),(28,-1),(44,-1),(51,1),(81,-1),(142,1)]⟩),
  (scl [51,10,-26], ⟨26, 1, [(10,1),(51,-1)]⟩),
  (scl [163,49,44,37,28,10,-212], ⟨212, 1, [(10,3),(28,3),(37,-1),(44,-1),(49,-1),(163,4)]⟩),
  (scl [163,49,44,37,28,10,-214], ⟨214, 1, [(10,1),(28,1),(37,-1),(44,-1),(49,1),(163,2)]⟩),
  (scl [51,163,28,10,-211], ⟨211, 1, [(10,1),(28,1),(51,-1),(163,1)]⟩),
  (scl [163,49,44,37,28,10,-213], ⟨213, 1, [(10,1),(28,1),(37,-3),(44,1),(49,1),(163,4)]⟩),
  (scl [-60,163,10], ⟨60, 1, [(10,-1),(163,1)]⟩),
  (scl [163,49,44,37,28,10,-215], ⟨215, 1, [(10,-1),(28,3),(37,-1),(44,-1),(49,-1),(163,4)]⟩),
  (scl [49,44,37,28,10,-187], ⟨187, 1, [(10,1),(28,1),(37,1),(44,1),(49,1)]⟩),
  (scl [10,6], ⟨0, 0, [(6,-1),(10,1)]⟩),
  (scl [44,28,-92], ⟨92, 1, [(28,-1),(44,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [78,-61,44,37,28,10,187], ⟨61, 1, [(10,1),(28,1),(37,2),(44,1),(78,1),(187,-1)]⟩),
  (scl [81,-61,37,28,15,10], ⟨61, 1, [(10,-1),(15,1),(28,-1),(37,1),(81,1)]⟩),
  (scl [142,44,35,28,18,14,9,-182], ⟨182, 1, [(9,1),(14,3),(18,1),(28,-2),(35,-1),(44,1),(142,3)]⟩),
  (scl [75,142,42,38], ⟨0, 0, [(38,1),(42,1),(75,1),(142,-1)]⟩),
  (scl [9,6], ⟨0, 0, [(6,-1),(9,1)]⟩),
  (scl [75,3,42,38,28], ⟨0, 0, [(3,-1),(28,-1),(38,1),(42,1),(75,1)]⟩),
  (scl [73,142,15], ⟨0, 0, [(15,-2),(73,1),(142,1)]⟩),
  (scl [41,15], ⟨0, 0, [(15,-1),(41,1)]⟩),
  (scl [73,3,45,9], ⟨0, 0, [(9,-1),(45,1),(73,1)]⟩),
  (scl [34,15], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [72,159,49,38,28,17,8], ⟨0, 0, [(8,1),(17,1),(38,1),(72,1),(159,-1)]⟩),
  (scl [75,59,49,42,33,28,17,8], ⟨0, 0, [(33,1),(42,-1),(59,1),(75,-1)]⟩),
  (scl [72,62,49,33,28,17,8], ⟨0, 0, [(17,-1),(33,1),(62,1),(72,-1)]⟩),
  (scl [63,69,49,33,28,17,8], ⟨0, 0, [(17,-1),(33,1),(63,1),(69,-1)]⟩),
  (scl [120,49,42,33,28,17,8], ⟨0, 0, [(33,1),(42,-1),(120,-1)]⟩),
  (scl [58,117,49,42,33,28,17,8], ⟨0, 0, [(33,1),(42,-1),(117,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [116,58,49,42,33,28,17,8], ⟨0, 0, [(8,-1),(17,-1),(33,2),(42,-1),(116,1)]⟩),
  (scl [54,117,49,42,33,28,17,8], ⟨0, 0, [(33,1),(42,-1),(117,-1)]⟩),
  (scl [116,54,49,42,33,28,17,8], ⟨0, 0, [(8,-1),(17,-1),(33,2),(42,-1),(116,1)]⟩),
  (scl [52,49,33,28,17,8], ⟨0, 0, [(33,-1),(52,1)]⟩),
  (scl [54,49,38,28,17,8], ⟨0, 0, [(17,-1),(38,1),(54,1)]⟩),
  (scl [64,49,38,28,17,8], ⟨0, 0, [(8,-1),(28,-1),(38,2),(64,1)]⟩),
  (scl [58,49,38,28,17,8], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [52,49,38,28,17,8], ⟨0, 0, [(8,-1),(52,1)]⟩),
  (scl [51,47,41,38], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [77,51,163,47,28], ⟨0, 0, [(47,1),(51,1),(77,1),(163,-1)]⟩),
  (scl [73,51,47], ⟨0, 0, [(47,-1),(73,1)]⟩),
  (scl [51,78,163,47], ⟨0, 0, [(47,1),(51,1),(78,1),(163,-1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [51,78,163,49,3,44,28,11], ⟨0, 0, [(11,-1),(51,-1),(78,-1),(163,1)]⟩),
  (scl [74,51,163,49,3,44,28,11], ⟨0, 0, [(3,1),(11,-2),(74,1)]⟩),
  (scl [11,6], ⟨0, 0, [(6,-1),(11,1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [51,5,49,44,37,28,11,-222], ⟨222, 1, [(5,5),(11,2),(28,2),(37,2),(44,2),(49,2),(51,-3)]⟩),
  (scl [51,5,49,44,37,28,11,-221], ⟨221, 1, [(5,5),(11,1),(28,1),(37,1),(44,1),(49,1),(51,1)]⟩),
  (scl [5,49,-220], ⟨220, 1, [(5,1),(49,1)]⟩),
  (scl [51,5,49,44,37,28,11,-218], ⟨218, 1, [(5,5),(11,-2),(28,-2),(37,3),(44,3),(49,3),(51,-2)]⟩),
  (scl [51,5,49,44,37,28,11,-217], ⟨217, 1, [(5,5),(11,-3),(28,2),(37,2),(44,2),(49,2),(51,-3)]⟩),
  (scl [51,5,49,44,37,28,11,-219], ⟨219, 1, [(5,5),(11,-1),(28,-1),(37,-1),(44,4),(49,4),(51,-1)]⟩),
  (scl [51,49,44,37,28,11,-216], ⟨216, 1, [(11,1),(28,1),(37,1),(44,1),(49,1),(51,1)]⟩),
  (scl [51,59,142,49,44,37,28,11], ⟨0, 0, [(11,-1),(59,-1),(142,1)]⟩),
  (scl [51,56,142,49,44,37,28,11], ⟨0, 0, [(11,-1),(56,-1),(142,1)]⟩),
  (scl [71,51,142,49,44,37,28,11], ⟨0, 0, [(11,-1),(28,-1),(71,-1),(142,1)]⟩),
  (scl [51,66,142,49,44,37,28,11], ⟨0, 0, [(11,-1),(28,-1),(37,-1),(44,3),(49,3),(51,3),(66,4),(142,-3)]⟩),
  (scl [62,51,142,49,44,37,28,11], ⟨0, 0, [(11,-1),(28,-1),(62,-1),(142,1)]⟩),
  (scl [51,53,142,49,44,37,28,11], ⟨0, 0, [(37,1),(44,1),(53,1),(142,-1)]⟩),
  (scl [51,55,142,49,44,37,28,11], ⟨0, 0, [(11,-2),(55,1),(142,1)]⟩),
  (scl [51,54,142,49,44,37,28,11], ⟨0, 0, [(11,-1),(28,-1),(37,3),(44,3),(49,3),(51,-1),(54,4),(142,-3)]⟩),
  (scl [60,51,142,49,44,37,28,11], ⟨0, 0, [(11,-1),(60,-1),(142,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [63,51,142,49,44,37,28,11], ⟨0, 0, [(11,-1),(51,-1),(63,-1),(142,1)]⟩),
  (scl [51,68,49,44,37,28,11,190], ⟨0, 0, [(11,1),(68,1),(190,-1)]⟩),
  (scl [74,51,49,44,37,28,11,190], ⟨0, 0, [(28,-1),(37,-1),(49,3),(51,3),(74,3),(190,-1)]⟩),
  (scl [57,51,49,44,37,28,11,190], ⟨0, 0, [(11,1),(57,1),(190,-1)]⟩),
  (scl [51,56,49,44,37,28,11,190], ⟨0, 0, [(11,1),(56,1),(190,-1)]⟩),
  (scl [51,59,49,44,37,28,11,190], ⟨0, 0, [(11,-1),(37,1),(49,-1),(59,-1),(190,1)]⟩),
  (scl [51,55,49,44,37,28,11,190], ⟨0, 0, [(28,-1),(44,1),(49,1),(51,1),(55,1),(190,-1)]⟩),
  (scl [51,54,37,11,190], ⟨0, 0, [(11,-1),(54,1)]⟩),
  (scl [58,3,44,28,9,-213], ⟨213, 1, [(3,3),(9,2),(28,1),(44,2),(58,1)]⟩),
  (scl [58,3,28,-188], ⟨188, 1, [(3,1),(28,1),(58,1)]⟩),
  (scl [58,3,44,28,9,-187], ⟨187, 1, [(3,-1),(9,2),(28,1),(44,2),(58,1)]⟩),
  (scl [58,3,44,28,9,-189], ⟨189, 1, [(3,1),(9,2),(28,-1),(44,2),(58,3)]⟩),
  (scl [58,3,28,9,-214], ⟨214, 1, [(3,1),(9,2),(28,1),(58,1)]⟩),
  (scl [58,3,44,28,14,9,-212], ⟨212, 1, [(3,1),(9,2),(14,4),(28,-1),(44,2),(58,3)]⟩),
  (scl [51,58,44,14,9,-211], ⟨211, 1, [(9,1),(14,1),(44,1),(51,-1),(58,1)]⟩),
  (scl [76,51,142,28,14,9,-161], ⟨161, 1, [(9,1),(14,-1),(28,1),(51,1),(76,-1),(142,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [76,51,161,28,14,9,-181], ⟨181, 1, [(9,-3),(14,6),(28,-6),(51,-6),(76,3),(161,5)]⟩),
  (scl [114,14,9], ⟨0, 0, [(9,1),(14,-1),(114,-1)]⟩),
  (scl [51,42,14], ⟨0, 0, [(14,-1),(42,1),(51,1)]⟩),
  (scl [51,111,120,44,28,14,9], ⟨0, 0, [(111,1),(120,-1)]⟩),
  (scl [51,111,118,3,44,28,14,9], ⟨0, 0, [(111,1),(118,-1)]⟩),
  (scl [51,109,3,44,14], ⟨0, 0, [(3,1),(14,-1),(44,-1),(51,1),(109,-1)]⟩),
  (scl [51,107,3,44,28,14,9], ⟨0, 0, [(14,-1),(51,1),(107,1)]⟩),
  (scl [51,108,3,44,28,14,9], ⟨0, 0, [(9,1),(14,-1),(51,1),(108,-1)]⟩),
  (scl [110,51,3,44,28,14,9,-164], ⟨164, 1, [(3,3),(9,2),(14,-1),(28,1),(44,1),(51,1),(110,-1)]⟩),
  (scl [110,51,44,28,14,9,181,-182], ⟨182, 1, [(9,-2),(14,1),(28,-1),(44,-1),(51,2),(110,1),(181,1)]⟩),
  (scl [110,51,44,28,14,9,181,-183], ⟨183, 3, [(9,-1),(14,-1),(28,1),(44,-2),(51,1),(110,2),(181,1)]⟩),
  (scl [110,9,181,-184], ⟨184, 1, [(9,-3),(110,3),(181,1)]⟩),
  (scl [110,51,44,28,14,9,181,-185], ⟨185, 1, [(9,-2),(14,-2),(28,-1),(44,-1),(51,2),(110,1),(181,1)]⟩),
  (scl [110,51,44,28,14,9,181,-142], ⟨142, 3, [(9,-4),(14,-1),(28,1),(44,-2),(51,1),(110,2),(181,1)]⟩),
  (scl [109,44,9,211], ⟨0, 0, [(9,2),(44,1),(109,-1),(211,-1)]⟩),
  (scl [112,51,44,28,14,9,211], ⟨0, 0, [(9,1),(14,-1),(112,-1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [107,44,35,28,9,211], ⟨0, 0, [(35,-1),(107,1)]⟩),
  (scl [106,44,35,28,14,9,211], ⟨0, 0, [(14,-1),(106,1)]⟩),
  (scl [108,44,35,28,9,211], ⟨0, 0, [(9,1),(35,-1),(108,-1)]⟩),
  (scl [117,44,35,28,14,9,211], ⟨0, 0, [(9,1),(14,1),(44,1),(117,-1),(211,-1)]⟩),
  (scl [116,44,9,211], ⟨0, 0, [(9,3),(44,1),(116,1),(211,-2)]⟩),
  (scl [118,44,35,28,14,9,211], ⟨0, 0, [(14,1),(28,-1),(35,-1),(118,-1)]⟩),
  (scl [110,44,9,211], ⟨0, 0, [(9,2),(44,1),(110,-1),(211,-1)]⟩),
  (scl [52,44,28,9], ⟨0, 0, [(9,-1),(52,1)]⟩),
  (scl [56,68,78,44,35,28,14,9], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [72,75,44,35,14], ⟨0, 0, [(14,1),(35,-1),(72,1),(75,-1)]⟩),
  (scl [51,40,37,28,11], ⟨0, 0, [(11,-1),(40,1)]⟩),
  (scl [51,32,28,11], ⟨0, 0, [(11,-1),(32,1)]⟩),
  (scl [52,142,49,33,17], ⟨0, 0, [(33,-1),(52,1)]⟩),
  (scl [59,3,33,28,17], ⟨0, 0, [(3,-1),(17,-1),(33,2),(59,1)]⟩),
  (scl [70,17,188], ⟨0, 0, [(17,1),(70,1),(188,-1)]⟩),
  (scl [72,49,3,33,28,17,188], ⟨0, 0, [(17,1),(72,1),(188,-1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [69,49,3,33,28,17,188], ⟨0, 0, [(17,1),(49,1),(69,1),(188,-1)]⟩),
  (scl [72,54,49,3,33,28,17], ⟨0, 0, [(33,-1),(54,1),(72,1)]⟩),
  (scl [62,49,3,33,28,17], ⟨0, 0, [(3,-1),(17,-1),(33,2),(62,1)]⟩),
  (scl [54,69,49,3,33,28,17], ⟨0, 0, [(3,-1),(33,1),(69,1)]⟩),
  (scl [51,58,120,142,49,33,17], ⟨0, 0, [(17,-1),(33,1),(51,1),(120,-1)]⟩),
  (scl [4,49,28,17], ⟨0, 0, [(4,-1),(17,1),(28,-1),(49,1)]⟩),
  (scl [51,49,28,18,220], ⟨0, 0, [(18,1),(28,-1),(49,1),(51,1),(220,-1)]⟩),
  (scl [51,49,44,18,184,-183], ⟨183, 3, [(18,1),(44,-2),(49,1),(51,1),(184,1)]⟩),
  (scl [51,49,44,34,28,18,190], ⟨0, 0, [(34,1),(44,1),(49,1),(190,-1)]⟩),
  (scl [51,49,44,35,28,190], ⟨0, 0, [(28,-1),(35,1),(44,1),(49,1),(51,1),(190,-1)]⟩),
  (scl [49,3,44,34,28], ⟨0, 0, [(3,-1),(28,-1),(34,1),(44,1),(49,1)]⟩),
  (scl [112,49,3], ⟨0, 0, [(49,1),(112,-1)]⟩),
  (scl [106,49,3], ⟨0, 0, [(3,-1),(49,1),(106,1)]⟩),
  (scl [51,-71,49,3,35,28], ⟨71, 1, [(3,1),(28,1),(35,-1),(49,-1),(51,-1)]⟩),
  (scl [51,3,18,-166], ⟨166, 1, [(3,1),(18,1),(51,1)]⟩),
  (scl [51,-61,49,3,44,35,28,18], ⟨61, 1, [(3,1),(18,1),(28,1),(35,-2),(44,-1),(49,-1),(51,-1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [3,35,18,-163], ⟨163, 1, [(3,1),(18,1),(35,-1)]⟩),
  (scl [51,166,3,-18], ⟨18, 1, [(3,-1),(51,-1),(166,1)]⟩),
  (scl [51,5,28,15], ⟨0, 0, [(5,-1),(15,1),(28,-1),(51,1)]⟩),
  (scl [28,15,-26], ⟨26, 1, [(15,1),(28,-1)]⟩),
  (scl [51,28,15,-10], ⟨10, 1, [(15,1),(28,-1),(51,1)]⟩),
  (scl [71,142,49,14], ⟨0, 0, [(14,-1),(49,-1),(71,-1),(142,1)]⟩),
  (scl [71,3,-9], ⟨9, 1, [(3,1),(71,-1)]⟩),
  (scl [14,6], ⟨0, 0, [(6,-1),(14,1)]⟩),
  (scl [33,15], ⟨0, 0, [(15,-1),(33,1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [-56,2,26], ⟨56, 1, [(2,1),(26,-1)]⟩),
  (scl [68,2,38,26], ⟨0, 0, [(2,-1),(26,1),(38,1),(68,1)]⟩),
  (scl [-67,3,26], ⟨67, 1, [(3,1),(26,-1)]⟩),
  (scl [126,-75,3,25], ⟨75, 1, [(3,1),(25,-1),(126,1)]⟩),
  (scl [4,38,-163], ⟨163, 1, [(4,1),(38,1)]⟩),
  (scl [71,-3,9], ⟨3, 1, [(9,1),(71,1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [91,-71,14,9], ⟨71, 1, [(9,-1),(14,1),(91,1)]⟩),
  (scl [47,44,26], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [33,11], ⟨0, 0, [(11,-1),(33,1)]⟩),
  (scl [51,46,37,11], ⟨0, 0, [(11,-1),(46,1)]⟩),
  (scl [4,-78,10], ⟨78, 1, [(4,1),(10,-1)]⟩),
  (scl [51,40,15], ⟨0, 0, [(15,-1),(40,1)]⟩),
  (scl [51,53,49,15], ⟨0, 0, [(15,-1),(53,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [75,62,51,161,49,35], ⟨0, 0, [(35,1),(49,3),(51,3),(62,2),(75,-2),(161,-1)]⟩),
  (scl [75,57,51,49,35], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [51,161,49,44,-18], ⟨18, 1, [(44,-1),(49,-1),(51,-1),(161,1)]⟩),
  (scl [65,14], ⟨0, 0, [(14,-1),(65,1)]⟩),
  (scl [57,3,18], ⟨0, 0, [(3,-1),(18,1),(57,1)]⟩),
  (scl [75,142,44,35], ⟨0, 0, [(35,-1),(44,-1),(75,-1),(142,1)]⟩),
  (scl [71,51,142,15], ⟨0, 0, [(15,-1),(51,-1),(71,-1),(142,1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  (scl [73,51,3,45,38,15,10], ⟨0, 0, [(15,-1),(38,2),(51,-1),(73,1)]⟩),
  (scl [77,-44,163,28,17], ⟨44, 1, [(17,-1),(28,1),(77,-1),(163,1)]⟩),
  (scl [75,51,81,163,37,28,17,9], ⟨0, 0, [(9,-1),(17,1),(28,-1),(75,1),(81,-1)]⟩),
  (scl [73,163,37,28,17,9], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [77,142,17], ⟨0, 0, [(17,-1),(77,-1),(142,1)]⟩),
  (scl [54,3,38,17,9], ⟨0, 0, [(17,-1),(38,1),(54,1)]⟩),
  (scl [51,56,3,38,28,17,9], ⟨0, 0, [(3,-1),(17,1),(28,-1),(38,1),(51,-1),(56,1)]⟩),
  (scl [73,142,17], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [60,166,3,44,34,28,9], ⟨0, 0, [(34,2),(60,1),(166,-1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [228],[253,14]),
  (scl [-39,-17,-8],[254,269]),
  (scl [-48],[255,270]),
  (scl [-79],[255,273]),
  (scl [-80],[255,274]),
  (scl [-74,-17],[255,278]),
  (scl [-71,-56,-17,-13],[255,292]),
  (scl [-72,-56],[255,293]),
  (scl [-63,-67],[255,294]),
  (scl [-35,-13],[255,295]),
  (scl [-34,-17,-8,141],[254,298]),
  (scl [-141,-34,-13,20],[255,303]),
  (scl [-55,-17],[255,256,304]),
  (scl [-75,-63,-13],[255,305]),
  (scl [-63,-81,-25,-8],[255,310]),
  (scl [-66,-17],[255,313]),
  (scl [-39,-18,-13,-8],[255,254,319]),
  (scl [-62,-69,-8],[254,320]),
  (scl [-71,-57,-34,-18,-13,-8],[255,254,321]),
  (scl [-120,-34,-18,-8],[255,254,322]),
  (scl [-58,-117,-34,-18,-8],[255,254,323]),
  (scl [-69,-13,-8],[254,324]),
  (scl [-63,-68,-34,-18,-8],[255,254,325]),
  (scl [-55,-14],[255,331]),
  (scl [-71,-57,-44,-14],[255,332]),
  (scl [-58,-18,-14],[255,333]),
  (scl [-52,-18,-14],[255,334]),
  (scl [-62,-78,-44,-25,-18,-14,-9],[255,338])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-44,-25,-18,-9,161],[255,340]),
  (scl [-53,-9],[254,343]),
  (scl [-63,-78,-44,-9],[254,346]),
  (scl [-62,-78,-44,-14,-9],[254,347]),
  (scl [-45,-14,-9],[254,349]),
  (scl [-2,-8],[256,367]),
  (scl [-56,-3,-18],[254,372]),
  (scl [-163,-44,-9],[256,376]),
  (scl [-52,-3],[254,378]),
  (scl [-2,142],[254,382]),
  (scl [-2,-9,183],[254,383]),
  (scl [-72,-2,-14,37],[254,386]),
  (scl [-115,-14,-9,37],[254,387]),
  (scl [-18,-14,37],[255,388]),
  (scl [-26,-8],[255,394]),
  (scl [-67,-2,-38,-25],[255,395]),
  (scl [-78,-142,-18],[255,396]),
  (scl [-35,-10],[255,398]),
  (scl [-81,-18,-14],[256,403]),
  (scl [-49,-17,-9],[254,408]),
  (scl [-59,-42,-20],[256,421]),
  (scl [-71,-106,-49,-44,-32,-17],[254,428]),
  (scl [-71,-107,-49,-44,-32,-20,-17],[254,429]),
  (scl [-71,-108,-49,-44,-32,-20,-17],[254,430]),
  (scl [-71,-109,-49,-44,-32,-20,-17],[254,431]),
  (scl [-71,-112,-49,-44,-32,-17],[254,432]),
  (scl [-62,-66,-49,-37],[255,433]),
  (scl [-46,-20],[255,434])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-120,-32],[255,435]),
  (scl [-78,-81,-46],[255,437]),
  (scl [-116,-44,-24],[255,445]),
  (scl [-13,24],[254,446]),
  (scl [8,-44,-13],[254,448]),
  (scl [91,-85],[255,450]),
  (scl [-76,-63,-44,-37,-13],[255,451]),
  (scl [-3,-20,-17,-13],[255,254,457]),
  (scl [-69,-20,-17],[255,458]),
  (scl [-47,-17],[255,460]),
  (scl [-39,-20,-13],[255,464]),
  (scl [-126,-2,-13,144],[255,470]),
  (scl [-3,-39,-13],[254,471]),
  (scl [-121,-3,-37,-13],[255,254,472]),
  (scl [-122,-3,-37,-13],[255,254,473]),
  (scl [-126,-3,-13],[255,254,474]),
  (scl [-13,-123],[255,254,475]),
  (scl [-124,-13],[255,254,477]),
  (scl [-60,-75,-37],[255,485]),
  (scl [-75,-42,-13],[256,486]),
  (scl [-78,-17,-13],[256,487]),
  (scl [-62,-13],[248,489]),
  (scl [-158,-141,62,-37,-13],[254,490]),
  (scl [-71,-58,-117,-20,-17,-13,-8],[254,491]),
  (scl [-71,-58,-120,-20,-17,-13,-8],[254,492]),
  (scl [-71,-54,-117,-20,-17,-13,-8],[254,493]),
  (scl [-71,-54,-120,-20,-17,-13,-8],[254,494]),
  (scl [-74,-63,-13],[255,506])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-60,-81,-141,-13],[255,507]),
  (scl [-37,-8,141],[254,508]),
  (scl [-20,-13,-8,17],[255,254,509]),
  (scl [-54,-81,-46,-37,-13,-8],[255,254,510]),
  (scl [-54,-47,-13,-8],[255,256,254,511]),
  (scl [-63,-81,-47,-37,-13,-8],[255,254,512]),
  (scl [-56,-81,-47,-37,-13,-8],[255,254,513]),
  (scl [-57,-81,-46,-37,-13,-8],[254,514]),
  (scl [-57,-81,-47,-13],[255,515]),
  (scl [-55,-47,-37,-13,-8,158],[254,516]),
  (scl [-60,-3,-42],[255,254,517]),
  (scl [-121,-2,-13],[255,518]),
  (scl [-122,-2,-13],[255,519]),
  (scl [-34,-6],[254,520]),
  (scl [-58,-42,-34],[255,522]),
  (scl [-57,-3,-42,-34],[255,254,523]),
  (scl [-116,-3],[255,524]),
  (scl [-117,-3],[255,525]),
  (scl [-70,55,-44,-13],[255,526]),
  (scl [-47,-44,-34],[255,527]),
  (scl [-58,-118,-49,-3,-18,-13],[255,254,531]),
  (scl [-58,-120,-49,-3,-18,-13],[255,254,532]),
  (scl [-118,-55,-3,-34,-18],[255,254,533]),
  (scl [-120,-55,-3,-34,-18],[255,254,534]),
  (scl [-43],[255,535]),
  (scl [-125,-13],[253,541]),
  (scl [-76,-63,-34,-18,-13,-8],[254,546]),
  (scl [-60,-76,-18,-13,-8],[254,547])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [78,-55,-13],[255,549]),
  (scl [-44,-34,-18,-13,-183,181],[255,550]),
  (scl [-55,-44,-34,-18,-13,162],[255,551]),
  (scl [-44,-34,-18,-13,-183,184],[255,552]),
  (scl [-44,-34,-18,-13,-183,182],[255,553]),
  (scl [-44,-34,-18,-13,161],[255,554]),
  (scl [-60,-81,-44,-34,-18,-13],[255,557]),
  (scl [-74,-34,-13,-8],[255,254,558]),
  (scl [-75,-57,-34,-13],[255,559]),
  (scl [-60,-75,-13,-8],[255,254,560]),
  (scl [-75,-58,-120,-34,-13,-8],[255,254,561]),
  (scl [-75,-58,-117,-34,-13,-8],[255,254,562]),
  (scl [-119],[255,254,563]),
  (scl [-75,-106,-8],[255,564]),
  (scl [-109,-55,-13],[254,565]),
  (scl [-112,-55,-13,-8],[255,566]),
  (scl [-114,-34,-13],[254,567]),
  (scl [-111,-120,-34,-13,-8],[255,254,570]),
  (scl [-115,-55,59,-8],[255,254,571]),
  (scl [-20,-13,-8,42],[254,572]),
  (scl [-76,-56,-13,-8],[254,573]),
  (scl [-58,-44,-34,-20],[255,576]),
  (scl [8,-42,-20,-13],[254,577]),
  (scl [-17,42],[255,582]),
  (scl [-49,-2,-20,143],[255,583]),
  (scl [-64,-20,-17],[255,584]),
  (scl [-142,-3],[254,590]),
  (scl [-42,-37,-20,-9,161],[254,594])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-3,-42,-37,-20,-9],[256,595]),
  (scl [-77,-58,-3,-42,-20,-17,-9],[254,597]),
  (scl [-77,-54,-3,-42,-20,-17,-9],[254,598]),
  (scl [-141,-8,37],[254,599]),
  (scl [-115,8,-42,-20,-17],[254,600]),
  (scl [-120,-141,8,-42,-17],[254,601]),
  (scl [-160,-141,62,-42,-20,-8],[254,602]),
  (scl [-60,-4,-42,-37,-20,-17],[254,604]),
  (scl [-3,-39,-17],[254,605]),
  (scl [-53,-20,-14],[255,635]),
  (scl [-56,-3,-14],[255,636]),
  (scl [-60,-3,-14],[254,637]),
  (scl [-78,-3,-20],[255,254,641]),
  (scl [-75,-3,-20],[254,642]),
  (scl [-52,-20,-14],[255,643]),
  (scl [-58,-20,-14],[255,644]),
  (scl [-66,-14],[255,645]),
  (scl [-56,-68,-20,-14],[255,646]),
  (scl [-72,-62,-20,-9],[255,254,647]),
  (scl [-60,-72,-20,-14],[255,648]),
  (scl [-56,-3,-20,-9],[254,649]),
  (scl [-37,-20,-14],[255,653]),
  (scl [-38,-20,-10],[255,659]),
  (scl [-49,-14,-8],[254,661]),
  (scl [-4,-49,-14],[254,662]),
  (scl [-64,-142,-49,-20,-14],[255,663]),
  (scl [-59,-20,-14],[255,664]),
  (scl [-49,-41],[252,676])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-81,-142,-2,-37,-183],[255,686]),
  (scl [-44,-20,-14],[255,693]),
  (scl [-73,-62,-45,-20,-14],[255,695]),
  (scl [-14,25],[254,697]),
  (scl [-3,-45,-35],[255,254,698]),
  (scl [-142,-49,-40,-20,-8,-123],[255,703]),
  (scl [-122,-142,-40,-8],[255,704]),
  (scl [-124,-40,-8],[255,705]),
  (scl [-121,-142,-40,-8],[255,706]),
  (scl [-5,-142,-49,-44,-20],[255,707]),
  (scl [-111,-49,-32,-20],[255,709]),
  (scl [-113,-143,-49,-32,-20],[255,711]),
  (scl [-114,-49,-32,-20],[255,254,712]),
  (scl [-110,-49,-32],[255,254,713]),
  (scl [-3,-45,-13],[254,716]),
  (scl [-113,108],[255,726]),
  (scl [-92,-38],[254,727]),
  (scl [-4,-40],[254,729]),
  (scl [-47,-14],[255,730]),
  (scl [-32,-10],[254,737]),
  (scl [-126,-40],[255,739]),
  (scl [-127],[255,253,740]),
  (scl [-60,-75,-33],[255,742]),
  (scl [-75,-163,-47],[254,745]),
  (scl [-53,-44,-37,-190],[254,746]),
  (scl [-78,-81,-45],[255,750]),
  (scl [-81,-44,-2,-9],[255,751]),
  (scl [-44,-8,13],[254,753])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-70,-54],[250,755]),
  (scl [-75,-62,-49,-37],[255,763]),
  (scl [-75,-4,-59,-49,-15,189],[255,764]),
  (scl [-4,-56,-10],[255,765]),
  (scl [-4,-49,-37,-10],[256,766]),
  (scl [-4,-59,-15,-10,192],[255,767]),
  (scl [-4,-59,-49,-15,-10,193],[255,768]),
  (scl [-4,-59,-49,-15,-10,191],[255,769]),
  (scl [-4,75,-10],[255,770]),
  (scl [-4,-59,-15,-10,188],[255,771]),
  (scl [-4,-59,-49,-15,-10,187],[255,772]),
  (scl [-4,59,-49,-15,-10,-191],[255,773]),
  (scl [-4,-64,-49,-38,-10],[254,775]),
  (scl [-4,-66,-49,-38,-15,-10],[254,776]),
  (scl [-49,-32,-15],[255,780]),
  (scl [-68,-78,-142,-2,-14,-183],[255,782]),
  (scl [-58,-120,-3,-44,-9],[255,254,783]),
  (scl [-58,-118,-3,-44,-9],[255,254,784]),
  (scl [75,-3,-44,-25],[255,785]),
  (scl [-75,44,-3,-25],[255,787]),
  (scl [-74,-14],[255,788]),
  (scl [-75,44,-49,-3,-9],[255,790]),
  (scl [-49,-9,14],[254,791]),
  (scl [-75,-2,-10],[255,792]),
  (scl [-18,-10],[255,254,793]),
  (scl [-44,-2,-24],[256,802]),
  (scl [-36],[255,803]),
  (scl [-4,75,-15],[254,807])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-4,-120,-49,-15,-10,-190,192],[254,810]),
  (scl [-4,-117,-49,-15,-10,-190],[254,811]),
  (scl [-4,-52,-49,-10,-190],[254,813]),
  (scl [-4,-58,-118,-49,-15,-10,-190],[254,814]),
  (scl [-57,-15,-190],[254,816]),
  (scl [-4,-54,-49,-10],[254,817]),
  (scl [-76,-142,-49,-44,-37,-10],[255,254,821]),
  (scl [-81,-142,-49,-44,-37,-10],[255,254,822]),
  (scl [-10,26],[255,823]),
  (scl [-163,-49,-44,-37,-10,212],[254,824]),
  (scl [-163,-49,-44,-37,-10,214],[254,825]),
  (scl [-163,-10,211],[255,254,826]),
  (scl [-163,-49,-44,-37,-10,213],[254,827]),
  (scl [-163,-49,-44,-37,-10,215],[254,829]),
  (scl [-49,-44,-37,-10,187],[254,830]),
  (scl [-44,92],[254,832]),
  (scl [-78,-44,-37,-10,-187],[256,254,833]),
  (scl [-81,-37,-15,-10],[256,254,834]),
  (scl [-142,-44,-35,-18,-14,-9,182],[254,835]),
  (scl [-75,-3,-42,-38],[254,838]),
  (scl [-72,-159,-49,-38,-17,-8],[254,843]),
  (scl [-75,-59,-49,-42,-33,-17,-8],[254,844]),
  (scl [-72,-62,-49,-33,-17,-8],[254,845]),
  (scl [-63,-69,-49,-33,-17,-8],[254,846]),
  (scl [-120,-49,-42,-33,-17,-8],[254,847]),
  (scl [-58,-117,-49,-42,-33,-17,-8],[254,848]),
  (scl [-116,-58,-49,-42,-33,-17,-8],[254,849]),
  (scl [-54,-117,-49,-42,-33,-17,-8],[254,850])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-116,-54,-49,-42,-33,-17,-8],[254,851]),
  (scl [-52,-49,-33,-17,-8],[254,852]),
  (scl [-54,-49,-38,-17,-8],[254,853]),
  (scl [-64,-49,-38,-17,-8],[254,854]),
  (scl [-58,-49,-38,-17,-8],[254,855]),
  (scl [-52,-49,-38,-17,-8],[254,856]),
  (scl [-47,-41,-38],[255,857]),
  (scl [-77,-163,-47],[255,254,858]),
  (scl [-73,-47],[255,859]),
  (scl [-78,-163,-47],[255,860]),
  (scl [-78,-163,-49,-3,-44,-11],[255,254,862]),
  (scl [-74,-163,-49,-3,-44,-11],[255,254,863]),
  (scl [-5,-49,-44,-37,-11,222],[255,254,865]),
  (scl [-5,-49,-44,-37,-11,221],[255,254,866]),
  (scl [-5,-49,-44,-37,-11,218],[255,254,868]),
  (scl [-5,-49,-44,-37,-11,217],[255,254,869]),
  (scl [-5,-49,-44,-37,-11,219],[255,254,870]),
  (scl [-49,-44,-37,-11,216],[255,254,871]),
  (scl [-59,-142,-49,-44,-37,-11],[255,254,872]),
  (scl [-56,-142,-49,-44,-37,-11],[255,254,873]),
  (scl [-71,-142,-49,-44,-37,-11],[255,254,874]),
  (scl [-66,-142,-49,-44,-37,-11],[255,254,875]),
  (scl [-62,-142,-49,-44,-37,-11],[255,254,876]),
  (scl [-53,-142,-49,-44,-37,-11],[255,254,877]),
  (scl [-55,-142,-49,-44,-37,-11],[255,254,878]),
  (scl [-54,-142,-49,-44,-37,-11],[255,254,879]),
  (scl [-60,-142,-49,-44,-37,-11],[255,254,880]),
  (scl [-63,-142,-49,-44,-37,-11],[255,254,881])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-68,-49,-44,-37,-11,-190],[255,254,882]),
  (scl [-74,-49,-44,-37,-11,-190],[255,254,883]),
  (scl [-57,-49,-44,-37,-11,-190],[255,254,884]),
  (scl [-56,-49,-44,-37,-11,-190],[255,254,885]),
  (scl [-59,-49,-44,-37,-11,-190],[255,254,886]),
  (scl [-55,-49,-44,-37,-11,-190],[255,254,887]),
  (scl [-54,-37,-11,-190],[255,888]),
  (scl [-58,-3,-44,-9,213],[254,889]),
  (scl [-58,-3,188],[254,890]),
  (scl [-58,-3,-44,-9,187],[254,891]),
  (scl [-58,-3,-44,-9,189],[254,892]),
  (scl [-58,-3,-9,214],[254,893]),
  (scl [-58,-3,-44,-14,-9,212],[254,894]),
  (scl [-58,-44,-14,-9,211],[255,895]),
  (scl [-76,-142,-14,-9,161],[255,254,896]),
  (scl [-76,-161,-14,-9,181],[255,254,897]),
  (scl [-42,-14],[255,899]),
  (scl [-111,-120,-44,-14,-9],[255,254,900]),
  (scl [-111,-118,-3,-44,-14,-9],[255,254,901]),
  (scl [-109,-3,-44,-14],[255,902]),
  (scl [-107,-3,-44,-14,-9],[255,254,903]),
  (scl [-108,-3,-44,-14,-9],[255,254,904]),
  (scl [-110,-3,-44,-14,-9,164],[255,254,905]),
  (scl [-110,-44,-14,-9,-181,182],[255,254,906]),
  (scl [-110,-44,-14,-9,-181,183],[255,254,907]),
  (scl [-110,-44,-14,-9,-181,185],[255,254,909]),
  (scl [-110,-44,-14,-9,-181,142],[255,254,910]),
  (scl [-112,-44,-14,-9,-211],[255,254,912])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-107,-44,-35,-9,-211],[254,913]),
  (scl [-106,-44,-35,-14,-9,-211],[254,914]),
  (scl [-108,-44,-35,-9,-211],[254,915]),
  (scl [-117,-44,-35,-14,-9,-211],[254,916]),
  (scl [-118,-44,-35,-14,-9,-211],[254,918]),
  (scl [-52,-44,-9],[254,920]),
  (scl [-56,-68,-78,-44,-35,-14,-9],[254,921]),
  (scl [-40,-37,-11],[255,254,923]),
  (scl [-32,-11],[255,254,924]),
  (scl [-59,-3,-33,-17],[254,926]),
  (scl [-72,-49,-3,-33,-17,-188],[254,928]),
  (scl [-69,-49,-3,-33,-17,-188],[254,929]),
  (scl [-72,-54,-49,-3,-33,-17],[254,930]),
  (scl [-62,-49,-3,-33,-17],[254,931]),
  (scl [-54,-69,-49,-3,-33,-17],[254,932]),
  (scl [-58,-120,-142,-49,-33,-17],[255,933]),
  (scl [-4,-49,-17],[254,934]),
  (scl [-49,-18,-220],[255,254,935]),
  (scl [-49,-44,-18,-184,183],[255,936]),
  (scl [-49,-44,-34,-18,-190],[255,254,937]),
  (scl [-49,-44,-35,-190],[255,254,938]),
  (scl [-49,-3,-44,-34],[254,939]),
  (scl [71,-49,-3,-35],[255,254,942]),
  (scl [-3,-18,166],[255,943]),
  (scl [-49,-3,-44,-35,-18],[255,256,254,944]),
  (scl [-166,-3,18],[255,946]),
  (scl [-5,-15],[255,254,947]),
  (scl [-15,26],[254,948])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-15,10],[255,254,949]),
  (scl [-46,-37,-11],[255,964]),
  (scl [-40,-15],[255,966]),
  (scl [-53,-49,-15],[255,967]),
  (scl [-75,-62,-161,-49,-35],[255,970]),
  (scl [-75,-57,-49,-35],[255,971]),
  (scl [-161,-49,-44,18],[255,972]),
  (scl [-71,-142,-15],[255,976]),
  (scl [-73,-3,-45,-38,-15,-10],[255,977]),
  (scl [-77,44,-163,-17],[254,978]),
  (scl [-75,-81,-163,-37,-17,-9],[255,254,979]),
  (scl [-73,-163,-37,-17,-9],[254,980]),
  (scl [-56,-3,-38,-17,-9],[255,254,983]),
  (scl [-60,-166,-3,-44,-34,-9],[254,985]),
  (scl [-42,-8,-142,55,-13],[574,1045]),
  (scl [-241,-242,-243],[249,250,988,252,989,990,251,986,172,207,238,244,246,247,13,21,267,407,409,427,1041,12,17,264,265,998,1033,1121,678,11,10,1336]),
  (scl [-13,-42,55,-142,-242,-243],[249,251,986,252,990,989,610,1218,741,721,275,261,449,1061,1336,1034,10,13,147,166,168,12,21,981,984,1062,280,20]),
  (scl [-227,8,-225,10,14,11,46,47,-242],[986,988,249,198,128,17,10,1204]),
  (scl [-9,-81,4,-44,6,-225,14,46,47,3,-243],[988,248,986,400,1204,1180,17,9,60]),
  (scl [-81,8,13,-42,-142,-242,-243],[250,251,249,986,252,988,248,1208,702,411,719,721,1282,610,1218,820,11,1339,13,683,402,441,422,629,205,410,275,1124,1337,1340,10,156,32,135,12,17,614,587,589,426,1130,420,9,1182,419,1122,588,15,424,1166,1167,1035,1036,1037,1038,1039,1165,23]),
  (scl [8,13,-42,-142,-242,-243],[250,990,989,986,249,988,820,1282,11,610,1218,721,719,411,1341,21,137,206,10,17,1204]),
  (scl [-42,55,-142,-242,-243],[250,248,986,251,1124,820,1282,1338,11,1342,364,365,366,1019,1181,9,683,57,13]),
  (scl [-225,-223,17,-242],[986,251,252,57,48,13,12,407]),
  (scl [-8,13,17,3,-242],[248,250,988,986,990,989,252,364,365,366,1019,1028,9,1321,1344,11,444,1149,1172,17,108,81,21,12,1032]),
  (scl [-18,-223,225,13,-242],[250,251,986,990,989,327,407,11,13,1032,100,21]),
  (scl [-223,225,13,42,-142,-242,-243],[252,986,251,990,989,250,1094,1121,1346,12,69,76,83,13,21,409,675,677,11,362,390,443,16]),
  (scl [-81,-2,-9,-14,-226,42,-142,-242,-243],[1094,986,251,749,1024,1018,1124,960,640,639,973,1142,443,390,1180,1154,16,1025,239,218,13,638,585,19]),
  (scl [-14,-226,223,8,42,-142,-242,-243],[249,248,990,989,986,251,1094,156,1124,326,350,390,401,443,952,10,373,1018,9,1348,21,231,237,13,16,677])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-226,225,13,42,-142,-242,-243],[250,251,986,988,990,989,1094,1208,1347,1124,1121,1345,1349,11,409,760,761,808,840,842,1322,953,1324,13,1173,213,218,223,231,17,21,405,631,1227,16,15,342]),
  (scl [225,13,42,-142,-242,-243],[252,250,251,990,989,986,249,248,1094,1124,1121,1345,1347,1350,12,318,327,374,397,406,407,1206,11,13,401,1157,1027,1032,806,21,168,242,10,373,1018,9,16,1024,1014,1228,379,381,385,3]),
  (scl [-18,-225,8,-242],[251,986,990,989,397,404,407,548,1206,13,200,1339,21,1032]),
  (scl [13,42,-142,-242,-243],[252,986,251,990,989,988,1094,249,1121,1124,1345,1351,1344,1352,12,119,181,186,190,191,1349,13,21,267,427,1041,675,677,17,362,1153,1204,16,10,736]),
  (scl [-8,-59,-24],[1019,609,801]),
  (scl [42,-142,-242,-243],[1175,249,986,252,1094,1208,1121,1353,261,262,263,995,315,1045,462,465,723,449,463,1354,1046,10,156,170,171,12,318,806,16,15,405,302]),
  (scl [8,-142,-242,-243],[252,986,249,1355,275,1343,998,12,156,610,1218,721,1342,10,261]),
  (scl [-142,-242,-243],[1124,1355,1343,998,1356,1345,1061,301]),
  (scl [17,18,-13,-223,-8,-242],[252,986,251,12,1072,69,13]),
  (scl [-49,-20,-42,-13,-8,-242,-243],[248,990,989,256,986,366,365,363,1357,1023,364,9,275,1358,621,1045,609,1061,301,1088,368,741,272,1007,542,1063,461,447,314,417,418,678,455,453,454,420,21,419,299,1132,112,488,480,20,482,481,1048,452,497,498,495,18,496,109,19]),
  (scl [49,-17,46,47,39,-13,-223,32,-242],[1175,988,986,1208,462,995,262,302,17,425,107,15]),
  (scl [-42,-13,-8,-242,-243],[248,1045,392,366,365,363,1357,1023,364,9,316,275,411,719,1358,1360,455,1359,996,997]),
  (scl [55,77,76,236,-18,-13,-8],[954,279,1045,609,1088,556,368,371,20]),
  (scl [-13,-8,-242,-243],[248,1175,251,986,1208,990,989,988,366,365,363,1357,1023,364,9,316,262,995,1045,462,392,609,1361,1121,1117,1358,13,404,548,806,86,99,100,102,15,21,17,1103,280,418,1362,301,1100,371,555,1099,1101,1102,2]),
  (scl [-8,-242,-243],[248,250,251,986,1357,1023,363,364,365,366,1028,9,1321,1363,1345,1181,264,1121,683,11,13,57]),
  (scl [-17,13,-223,-242,-243],[250,986,249,988,1364,264,265,266,268,1051,536,11,32,60,10,17,1204]),
  (scl [-226,-223,-242,-243],[986,251,990,989,988,1357,69,81,83,13,21,427,1041,678,17]),
  (scl [17,226,-223,8,-242],[252,251,986,249,1344,12,397,407,1206,1346,13,261,41,10]),
  (scl [-223,-242,-243],[249,251,986,1364,1366,1367,265,536,1121,1365,261,1120,10,13,42]),
  (scl [-227,-17,8,-242],[250,249,986,988,990,989,1121,536,1051,991,268,266,265,264,1339,11,261,1062,1061,10,165,166,168,17,21,417,418,280,20]),
  (scl [-224,-225,-20,47,46,142,-242],[986,988,990,989,135,137,17,21,678]),
  (scl [-17,-242,-243],[251,250,986,249,248,1208,1368,1364,1357,1023,264,265,266,268,998,1051,479,536,1121,614,410,1369,13,422,441,1120,11,205,1370,10,328,373,619,715,9,476,419,15]),
  (scl [-225,-226,-20,142,-243],[986,988,990,989,1041,427,190,191,17,21,678]),
  (scl [-14,-20,-242,-243],[252,986,249,1094,990,989,1371,407,12,156,267,1364,1357,326,390,443,1157,1282,1155,10,336,1018,678,16,21,240]),
  (scl [-20,-242,-243],[252,986,250,249,1371,1364,1357,267,407,409,12,156,1372,1373,11,261,315,10]),
  (scl [-13,224,8],[249,261,315,723,10]),
  (scl [10,-81,234,231,224,225,223,8,2],[250,249,248,1094,256,1375,1322,11,1009,344,350,390,401,443,1157,1282,952,361,10,1015,373,1018,9,16,1022,389,630,633,1136,1021,337,18,1273,1274,1275,1276,1277,1278,1279,6]),
  (scl [-226,225,-242,-243],[251,986,990,989,250,988,1094,1208,1374,13,1368,1364,1357,1023,156,218,223,231,213,227,21,1375,1376,326,1031,658,736,1173,738,759,804,1218,11,610,761,1227,17,405,631,16,15,342])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-14,-18,-242,-243],[251,990,989,986,249,988,248,1094,1206,548,406,404,397,374,318,275,1374,13,1368,1364,1357,1023,401,1032,1027,21,806,168,245,242,10,17,373,1018,9,16,1318]),
  (scl [225,-242,-243],[252,250,248,986,1094,1371,1368,1364,1357,1023,1377,12,275,318,327,374,406,1378,11,456,459,1046,1375,9,171,1168,16]),
  (scl [-242,-243],[252,986,251,1364,1371,1374,13,1379,1352,181,12]),
  (scl [-18,-225,8,-243],[251,986,249,988,990,989,397,404,407,548,1206,13,129,199,201,10,17,21,1204,1032]),
  (scl [-227,-17,-225,8,-243],[986,249,988,536,1051,268,265,129,199,10,17,1033]),
  (scl [-9,-20,-17,-225,-243],[988,990,989,1208,986,256,1121,683,441,422,1034,410,479,1051,998,991,268,264,328,1015,373,619,1033,1299,17,206,21,280,312,587,1340,284,288,1080,1126,620,1138,1139,1146,419,15,202,203,20,1127,1128,18]),
  (scl [-225,8,226,-243],[252,251,249,986,988,990,989,248,1110,1380,1381,12,265,268,1051,479,536,1121,614,1382,13,1383,10,33,136,138,17,21,1310,420,678,1131,1124,9,466,467,468,24]),
  (scl [-49,76,236,75,78,74],[417,418,20]),
  (scl [-17,225,8,-243],[250,1175,251,986,990,989,1208,248,264,266,991,479,1121,614,11,410,262,1045,456,462,465,1120,1062,1375,1061,13,158,42,167,169,21,280,1385,302,425,15,1054,733,9]),
  (scl [-224,-18,225,8,-243],[251,986,990,989,250,1175,1094,1208,407,13,406,327,318,275,163,158,169,21,1032,11,262,995,462,465,1046,806,16,289,405,15,302]),
  (scl [8,226,-243],[248,1094,986,989,990,250,249,251,252,1384,1386,12,275,318,327,374,397,406,407,1206,13,1387,1375,10,11,373,400,1157,1032,1027,1018,336,21,806,101,243,16,1318,1014,9,379,380,381,385,1023,1024,3]),
  (scl [-57,235,70,-34,67,-13,69,64,-18,-8],[544,399,286,1004,540,19]),
  (scl [-49,-81,231,-18,-8,242],[248,251,1094,1110,986,256,537,280,407,13,406,399,318,275,366,365,364,363,1019,9,405,418,16,291,330,1181,801,752,354,314,1063,542,455,454,1044,1005,544,714,1104,24,1006,568,1362,1088,94,96,1389,18,284,285,1008,19]),
  (scl [-18,-8,-243],[248,251,990,989,988,986,250,1175,1208,1028,1321,366,365,364,363,1019,9,316,1380,404,407,548,13,101,90,21,1032,1390,17,60,85,11,262,995,462,1002,302,806,15]),
  (scl [49,-227,226,-243],[248,252,988,986,250,1175,1208,1388,1391,12,1121,410,987,1051,268,264,1028,1321,366,365,364,363,1019,9,316,17,60,85,11,262,462,302,425,15]),
  (scl [-13,-49,-81,-17,-8],[1121,998,455,1336,996,678,997]),
  (scl [-63,-33,235,-49,68,-17,-8],[732,621,1001,284,285,994,1233,968,19]),
  (scl [75,236,-49,76,-17],[1121,991,627,1385]),
  (scl [-58,-33,-49,118,-17,-8,242],[1110,1121,1234,1235,1236,24]),
  (scl [-62,-33,67,235,-49,68,-17,-8],[732,621,1001,288,1003,580,1232,19]),
  (scl [-54,-33,-49,118,-17,-8,242],[1110,1121,1234,1237,1238,24]),
  (scl [-33,-75,235,234,-49,57,68,118,-17,-8,242],[256,360,276,1121,998,423,1239,1394,1176,1396,1397,1398,1231,18]),
  (scl [-60,-38,67,235,-49,68,-17,-8],[1241,656,621,1001,481,484,969,1230,19]),
  (scl [-62,64,-38,67,235,-49,68,-17],[656,621,1001,288,580,655,19]),
  (scl [-227,226,-243],[248,252,990,989,250,986,1208,256,1388,1391,12,1121,410,987,621,1001,998,264,1028,1321,366,365,364,363,1019,9,316,1380,101,21,280,537,311,312,1392,1393,11,426,53,54,193,55,419,1395,276,360,1399,15,606,656,728,1240,1242,1243,1241,1400,1401,18,284,285,968,19]),
  (scl [-63,-141,-20,-17,-8],[1129,1121,683,1181,499,500,501,502,503,504,1]),
  (scl [-57,67,72,71,-237,-49,75,78,70,-13,64,69,65,66,74,-223],[986,286,498,19,1385,111]),
  (scl [-49,-20,-17,-8],[248,990,989,256,986,1121,683,1181,1061,1062,542,1063,998,1088,603,618,1034,1123,1050,621,1001,991,366,365,364,363,1019,9,1393,420,455,453,454,21,299,1129,1132,480,488,482,481,495,496,1403,505,1404,18,109,110,19,1395,497])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-58,-20,-17,-8,242],[1208,986,248,988,989,990,1110,268,1051,1405,17,366,365,364,363,1019,9,1121,625,1071,603,260,316,987,410,422,683,1181,302,15,106,21,587,537,1044,1065,1066,24]),
  (scl [-60,76,236,75,78,-13,74],[281,283,20]),
  (scl [226,-243],[248,252,251,988,1208,986,990,989,256,1110,1380,1388,316,363,364,365,366,1019,9,1391,12,268,991,998,1051,1121,987,410,1402,13,603,1034,422,683,260,618,1044,1181,1063,542,1062,1061,1405,17,625,302,1071,15,104,105,106,21,280,537,312,587,284,992,1406,1407,18,1068,1067,24]),
  (scl [-8,-17,-243],[248,986,250,988,614,479,1051,268,266,264,1408,363,364,1019,9,49,82,11,17,455,1405,996,997]),
  (scl [-17,-243],[986,251,249,1408,265,536,1409,1386,181,120,13,10,1383]),
  (scl [-9,-49,231,-20],[1094,1153,405,701,1204,1282,1155,16]),
  (scl [-225,-20,8,-243],[986,988,249,1208,1041,427,267,1408,184,186,190,120,17,631,1411,10,1031,658,1173,738,1218,1148,632,15]),
  (scl [-72,56,3,57,-9,-14,-20,-226],[1094,248,256,986,373,390,443,1157,329,1282,1155,16,1152,1147,1141,1140,1135,401,344,1009,629,285,1025,1144,1145,9,18,73]),
  (scl [224,-20,8,-243],[250,249,1094,990,989,1208,248,986,1412,629,409,267,1408,1375,11,326,341,353,390,401,442,443,1142,1157,1282,973,1147,1155,10,329,16,373,640,336,236,237,631,21,678,361,579,1124,638,675,639,360,781,1413,19,654,656,749,15,9,70]),
  (scl [-14,41,45,231,-20],[1094,390,1282,1155,16]),
  (scl [-20,8,-243],[986,988,250,1094,1408,409,427,1041,1412,1414,153,155,17,405,1153,1415,11,263,1120,1046,16]),
  (scl [-59,-190,-4,-49,-15],[1209,1322,1187,1188,1189,1191,1192,1184,4]),
  (scl [-4,234,-44,-49,-15,242],[256,1110,1325,1321,613,1322,812,402,1211,1212,1215,1185,818,815,819,1214,1417,1193,18,809,1213,1210,24]),
  (scl [-230,-15,-227,-243],[988,1094,986,990,989,248,1324,840,820,1408,219,760,224,761,17,405,16,1322,1321,1320,758,229,1380,232,61,210,21,280,354,957,1418,9,1205,779,778,1385]),
  (scl [-2,-37,-44,-49,-15,236],[1322,1224,1226,1023,1205,778,1216,1385]),
  (scl [-15,-227,-243],[988,1094,1208,990,989,986,248,1408,229,224,219,758,760,761,808,820,840,842,1320,1322,953,1324,17,1173,405,631,16,342,1419,15,1227,1186,1224,21,67,1420,9,476,1219,1220,1221,1222,1223,7]),
  (scl [-37,2,8,-243],[988,1094,249,250,251,248,986,990,989,1408,1416,13,147,181,1375,1421,11,350,326,10,390,443,1282,219,1157,329,16,1021,373,444,224,1172,17,952,401,440,476,1328,9,1032,101,21]),
  (scl [-211,241,-35,115,-44,-9,-14,242],[1110,898,911,917,919,1293,1294,1295,1296,1297,1298,1169,24,23,1283]),
  (scl [-78,70,71,58,57,67,235,234,-35,-44,-9,-14],[256,1021,337,1299,330,640,1015,973,1142,344,1009,1016,1017,348,351,18,19,1300]),
  (scl [70,71,58,57,67,76,235,234,-35,77,-44,-9,-14,236],[330,640,1157,339,973,1202,1142,1424,20,781,922,19]),
  (scl [-70,58,57,234,59,52,53,-49,54,55],[256,484,580,657,968,18]),
  (scl [-223,-35,115,8,-243],[988,1094,249,250,251,986,990,989,1408,1416,13,147,181,1375,1421,11,350,326,10,390,443,1282,219,1157,329,16,1021,337,1299,444,224,1172,17,418,1015,344,1009,229,1380,101,68,64,65,21,280,354,361,1423,1279,1426,652,1425,960]),
  (scl [-111,-3,-44,-9,-14,242],[1110,1087,1086,1283,1284,24]),
  (scl [223,2,8,-243],[249,1094,988,250,251,248,986,990,989,1408,1416,13,181,147,1375,1421,11,444,224,1172,17,390,443,1282,219,350,326,10,1157,329,16,1422,1027,1328,1026,898,373,952,401,1380,9,1285,1286,1287,940,941,786,1169,1288,1428,23,230,226,21,1376]),
  (scl [2,8,-243],[988,249,1094,250,251,986,1208,1408,1416,13,181,147,1375,1421,11,390,443,1282,219,350,326,10,1157,329,16,342,444,224,1172,17,631,442,353,341,1422,1026,1429,61,1427,15]),
  (scl [35,230,-44,-49,-14],[1208,342,631,442,353,341,15,440,806,1328]),
  (scl [8,-243],[251,250,249,988,1094,990,989,986,1408,1416,13,147,219,224,229,181,1375,1421,11,326,350,390,443,444,1157,1172,1202,1282,10,329,17,16,1430,1023,690,1024,1180,348,21,232,1431,975,1385,1280,1281,380,385,1328,3,1027,379]),
  (scl [-14,-243],[248,986,988,1408,1432,366,365,364,1019,363,9,82,444,1149,1172,17])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-77,-46,-37,-243],[251,989,990,250,248,986,256,1408,1432,366,365,364,1019,363,9,49,1028,1321,1433,11,1410,1072,13,101,21,436,301,1077,1073,1071,1070,307,64,1045,1354,542,1063,314,296,538,18]),
  (scl [-46,-37,-243],[251,989,990,250,248,986,256,1408,1432,366,365,364,1019,363,9,49,1028,1321,1433,11,1410,1072,13,101,21,1071,1070,307,280,64,229,1045,1354,542,1063,314,438,436,1043,1073,1077,301,1434,20,282,1069,18]),
  (scl [49,-243],[1175,250,251,986,248,989,990,1208,988,256,1432,366,365,364,1019,363,9,1410,1408,49,1028,1321,1433,11,1072,13,101,21,64,61,1045,1354,392,542,1063,462,314,995,262,82,316,302,15,307,1071,1070,1064,1435,17,1074,1079,1075,1076,1078,18]),
  (scl [-55,-243],[251,989,990,250,248,986,1110,1408,1432,366,365,364,1019,363,9,49,1028,1321,1433,11,1436,455,1114,1410,1072,13,101,21,537,68,1045,609,1044,1354,1380,301,1098,1112,1113,569,1116,568,369,370,1111,718,24,23,1115]),
  (scl [-58,-243],[250,251,986,248,989,990,1110,1432,366,365,364,1019,363,9,1410,1408,49,1028,1321,1433,11,1072,13,101,21,280,1436,229,455,1105,1045,609,1437,1088,368,1385,537,1044,1380,1108,1109,24]),
  (scl [-243],[248,250,251,986,990,989,256,1408,1410,1432,363,364,365,366,1019,1028,9,1321,49,1433,11,314,1045,1063,542,1072,609,1354,13,229,101,64,21,280,1436,455,454,1105,714,1437,1088,368,1385,999,1106,1438,1107,18]),
  (scl [-18,-75,-8,55,-13],[556,371]),
  (scl [-75,-8,55,59,58,57,60,-13],[248,251,252,986,990,989,256,988,521,459,456,449,1023,363,9,542,1063,314,360,1061,999,1121,1117,13,1440,12,63,67,64,21,18,436,454,1074,17]),
  (scl [-54,-81,230,232,-8,-13],[1175,1208,988,1045,392,465,462,995,262,290,454,1074,15,17,1073]),
  (scl [-63,73,76,236,75,78,-13],[296,1069,20]),
  (scl [73,54,76,234,236,-8,55,59,58,57,60,-13],[256,1441,1045,609,1088,368,542,1063,314,1443,18,282,538,20]),
  (scl [-227,-226,-8,55,59,58,57,60,-13],[248,986,990,989,988,521,459,456,449,1023,363,9,63,66,61,67,64,21,280,1442,1444,438,1246,17,417]),
  (scl [-226,-8,55,59,58,57,60,-13],[1175,248,251,988,986,1208,521,459,456,449,1023,363,9,1045,392,465,462,995,262,1445,13,427,1041,1072,1405,1117,625,302,17,1071,71,15]),
  (scl [-20,46,-8,55,59,58,57,60,-13],[1175,248,988,1208,986,990,989,256,1110,1045,609,1044,521,459,456,449,1023,363,9,392,542,1063,465,462,314,995,262,427,1072,1405,1117,1360,625,302,17,1071,15,104,106,21,537,587,284,992,18,1068,1067,24]),
  (scl [34,230,226,39,-13],[1175,1208,252,465,462,995,262,15,425,806,12]),
  (scl [-232,-227,-8,55,59,58,57,60,-13],[248,986,990,989,1446,521,459,456,449,1023,363,9,1045,392,93,85,91,92,21,280,1448,290,302,1444,417]),
  (scl [-81,-18,74,-49,-227,75,78,-223,-8],[986,280,1385,99,87,1390]),
  (scl [-34,20,-8,55,59,58,57,60,-13],[248,251,252,990,989,986,256,13,1446,1441,1045,609,1088,368,521,459,456,449,1023,363,9,542,1063,314,290,302,1105,997,300,12,1450,21,95,98,1385,1096,1118,18]),
  (scl [-47,226],[252,404,1051,12]),
  (scl [17,49,-8,55,59,58,57,60,-13],[252,251,988,1446,1452,1072,12,13,548,1449,17]),
  (scl [49,-8,55,59,58,57,60,-13],[248,988,251,986,1446,1452,521,459,456,449,1023,363,9,1045,392,302,1448,1453,268,1447,17,13,85]),
  (scl [-8,55,-13,59,58,57,60],[1454,258,455,1447,1451]),
  (scl [-3,-37,-13],[1439,1095,1059,1058,1057,1055,1056,25]),
  (scl [-17,-227,-49,-224,2,-13],[248,986,990,989,455,521,459,456,991,1121,1062,419,1061,1456,9,40,39,21,1385,280]),
  (scl [-18,-227,-49,55,59,58,57,60,-13],[1094,986,248,990,989,256,454,1153,417,405,1455,1375,1046,449,1023,542,521,1063,459,456,314,263,275,16,37,159,160,161,9,21,1020,280,18,297,999,1443]),
  (scl [-227,-49,55,59,58,57,60,-13],[252,986,990,989,1094,256,454,455,1153,405,1455,1375,1046,449,1023,542,1063,314,263,1457,1458,12,143,145,141,144,21,16,280,714,720,1061,18,1385,297]),
  (scl [-49,55,59,58,57,60,-13],[251,1094,990,989,252,986,1455,1375,1046,449,263,405,1153,1459,13,407,1120,678,1121,16,21,12,152]),
  (scl [-20,49,17,-13],[1175,252,988,986,1208,248,1439,302,1095,521,1059,1058,465,462,459,456,995,262,407,427,1041,1072,1052,12,17,1046,1375,149,36,15,1456,9,1081,1082,469,25,1053])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-2,44,-13],[1439,1095,1059,1058,1081,1082,469,25,1053]),
  (scl [-3,230,34,-13],[1175,1208,465,462,995,262,1054,1456,15]),
  (scl [-2,-13],[1045,1207,1462]),
  (scl [-20,49,-3,-13],[1461,1049]),
  (scl [49,-3,-13],[251,986,988,252,363,1375,302,1463,1465,13,140,157,1452,17,268,548,12]),
  (scl [-55,242,-18,-34,-3],[1110,1087,1086,1092,1093,24]),
  (scl [-18,-227,-3,-13],[1094,986,1110,1466,455,1153,1124,447,363,1375,1045,731,1168,1087,1086,263,275,974,530,16,162,1467,1460,1090,1091,24]),
  (scl [-42,-3,-13],[1466,455,1124,447,1061,1084,1080,1085,301,1460]),
  (scl [-227,-3,-13],[1094,986,252,263,1168,1466,1153,1045,731,1469,16,1456,455,419,363,1375,1468,141,12]),
  (scl [-3,-13],[1094,251,252,990,989,986,1045,263,363,1124,1168,731,1456,1375,1466,1153,455,419,1469,16,1470,13,407,678,12,21,152]),
  (scl [17,-20,-231,-13],[248,252,986,407,521,459,456,1464,1471,9,1072,12,1375,35]),
  (scl [-20,-231,-13],[1175,248,988,986,1208,521,459,456,1464,1471,9,465,462,995,262,427,1041,1052,1472,1121,1120,1405,302,17,425,103,15]),
  (scl [-231,-13],[248,251,986,990,989,252,1110,521,459,456,1464,1471,9,1045,1473,13,37,84,62,87,88,89,1375,21,392,609,280,537,1448,1044,302,418,1393,12,1005,1362,24,568]),
  (scl [-55,-18,-34,-8,-13],[1045,609,1103,301,1100,371,555,1099,1101,1102,2]),
  (scl [-18,-49,-8,-227,-13],[248,990,989,986,455,1105,418,1045,1354,609,521,459,456,1464,1471,9,1475,1088,1440,368,1450,21,98,1362,498,545,1097,1460]),
  (scl [55,118,76,236,242,-49,-8,-13],[1110,455,1105,1045,609,1044,1354,1088,368,1385,1107,1106,1441,1108,1109,24]),
  (scl [-49,-8,17,-227,-13],[248,252,986,990,989,1110,1045,609,1044,1354,521,459,456,1464,1471,9,455,1114,1476,12,1358,67,66,68,21,280,537,1477,301,1098,1112,1113,569,1116,568,369,370,1111,718,23,24,1115]),
  (scl [-55,-37,-81,232,49,-8,-13],[988,1063,1071,1064,1079,301,17,436]),
  (scl [-226,49,-8,-227,-13],[1175,248,986,990,989,1208,988,302,1045,1354,392,521,459,456,1464,1471,9,465,462,995,262,63,67,61,21,15,307,1071,1070,1479,1455,1077,1078,17]),
  (scl [-8,17,-227,-13],[248,252,986,988,521,459,456,1464,1471,9,1045,392,1478,302,1480,1452,12,1448,548,85,17]),
  (scl [17,-227,-13],[248,986,252,1094,988,1474,521,459,456,1464,1471,9,263,1481,1046,1375,34,38,1452,12,275,318,548,16,17,405]),
  (scl [-224,-227,-13],[248,986,988,1482,1051,268,521,459,456,1464,1471,9,38,1457,17]),
  (scl [49,-227,-13],[248,988,986,1045,1483,1375,392,1482,1051,268,521,459,456,1464,1471,9,302,1480,17,1448,85]),
  (scl [-227,-13],[1482,1483,1375,1484,455,1405,997,996]),
  (scl [-8,-13],[1175,248,251,988,1208,986,990,989,1485,13,1052,578,1041,427,521,459,456,1464,1471,9,465,462,1045,995,262,1354,1072,1117,998,1062,1405,1061,302,1360,17,425,1406,15,105,106,21,280,312,1407,1455]),
  (scl [-13],[251,1094,263,1474,1485,13,1486,1046,1120,1121,1461,405,1153,16]),
  (scl [42,231,-20,40,-49],[1094,1153,405,677,16]),
  (scl [-20,17,-225,-224,40,6,-49],[252,986,990,989,248,407,12,115,26,117,21,678,1124,702,1488,683,684,1163,402,9,1122,626])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [17,-224,-34,-49],[250,1487,251,986,990,989,252,1094,248,341,842,11,805,1083,1153,405,1489,13,27,122,127,113,126,21,12,280,275,279,1311,16,867,1315,1313,402,9,1023,393,1030,724,1385]),
  (scl [-224,-34,-49],[1487,1490,426,419]),
  (scl [-34,-49,8],[249,650,658,722,10,1491]),
  (scl [-2,38,56,57,234,242,230,-17,34,-49],[1487,1110,1208,256,1121,410,426,998,631,1023,466,467,468,589,608,24,484,580,1182,1042,15,423,688,925,1309,18]),
  (scl [-54,-33,71,-3,67,68,235,-17,-49],[732,621,1001,1182,1306,1308,19]),
  (scl [-3,-75,68,57,234,235,230,-17,9,34,-49],[1487,1208,256,360,276,1121,410,426,621,1001,998,631,1022,615,1229,951,611,1080,15,423,732,1303,1307,1494,18,1274,927,1304,1305,19]),
  (scl [-227,-225,-17,9,-224,34,-49],[986,990,989,248,1310,614,1121,479,27,121,127,125,128,124,126,21,280,312,311,1395,360,1495,9,1023,1493,836]),
  (scl [-2,-81,120,115,-20,-225,-17,-224,34,-49],[1487,1110,986,1208,678,587,1121,420,589,1182,588,683,422,410,426,631,1122,466,467,468,24,132,139,15,424,1166,1167,1035,1036,1037,1038,1039,1165,23]),
  (scl [110,107,115,241,106,111,109,112,108,114],[23,1169]),
  (scl [-81,120,115,-20,-225,-17,-224,34,-49],[1487,248,986,1208,1121,420,683,422,410,1310,426,614,479,631,678,587,1124,589,1182,588,1497,9,28,31,15,424,1166,1167,1035,1036,1037,1038,1039,1498]),
  (scl [-2,242,120,-17],[1110,1121,1023,466,467,468,24]),
  (scl [-17,15,9,-224,-49,8],[1487,250,251,990,989,986,248,1208,1492,631,264,479,1121,614,426,1310,11,410,1496,13,422,420,1130,1131,1499,21,131,30,137,1500,9,592,615,15]),
  (scl [-42,17,15,-224,-49],[252,1487,250,986,251,275,1282,12,11,113,13,629,1489,683,257]),
  (scl [-32,115,-141,-143,241,-20,-49],[1164,1166,1167,624,708,710,622,623,1498]),
  (scl [-37,-141,122,-143,-142,-40,-20,-49],[1439,1174,679,681,682,680,25]),
  (scl [-20,6,-225,17,-224,34,-49],[252,986,990,989,248,1208,631,407,1489,12,375,413,685,1171,734,26,114,117,118,21,678,1124,9,1122,689,626,1504,15,416,1503]),
  (scl [-2,76,-18,236,-49],[279,1023,393,1030,724,1385]),
  (scl [-4,-44,-18,230,34,-49],[1208,342,631,402,743,794,1314,15,806]),
  (scl [6,-225,42,17,-224,34,-49],[251,986,990,989,252,1094,248,1208,1153,631,405,1505,13,27,121,122,127,113,126,21,12,280,406,1311,16,867,342,1506,1507,9,593,615,1318,15,806]),
  (scl [-225,42,-49,17,-224,34],[986,251,252,1508,374,629,12,13,113]),
  (scl [-3,-35,9,-49],[951,1316]),
  (scl [-227,-226,-14,42,9,-224,-49],[986,990,989,1094,248,1150,952,1202,1157,401,390,1153,405,140,145,141,144,34,21,16,280,1431,1510,9,1023,690,975,348,1385]),
  (scl [-226,-14,42,9,-224,34,-49],[251,986,990,989,248,1208,1150,973,952,1142,442,401,390,353,631,1511,13,1488,1147,35,148,151,152,21,678,579,1124,638,675,639,1151,9,781,1025,19,654,656,15]),
  (scl [15,9,-224,-49,8],[1487,250,252,251,990,989,986,1094,248,1492,1153,405,1501,1502,1509,11,390,401,952,1150,1512,12,407,1032,1027,13,21,806,40,161,1510,16,9,440,1023,380,381,385,379,1312,3]),
  (scl [-15,-224,34,-49],[252,251,986,990,989,1094,1208,1153,631,405,266,327,409,808,820,1322,953,1324,1196,12,13,140,145,141,21,16,1227,342,15]),
  (scl [-227,-226,35,42,-14,40,-224,-49],[986,1094,1153,405,140,141,1431,16]),
  (scl [-226,35,-9,-224,34,-49],[251,986,1208,990,989,248,1204,973,1142,1514,1033,1502,837,701,640,619,400,373,328,631,1515,13,1411,1147,35,148,151,152,15,21,656,678,579,1124,638,675,639,9,781,1025,19]),
  (scl [35,-9,-224,34,-49],[252,1204,1033,1516,12,1027,806])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-18,-35,42,-9,-224,-49],[251,990,989,986,1094,248,1204,837,701,400,373,1153,405,407,1032,1027,13,21,40,161,16,440,1318,9,1023,1024,380,381,385,379,3]),
  (scl [-37,-226,18,42,-14,40,-224,-49],[251,986,1094,1153,405,1147,13,141,16,1328,440]),
  (scl [-227,-226,42,-9,-224,-49],[986,990,989,1094,248,256,1110,1204,344,1009,837,701,400,373,1015,1153,405,143,145,146,141,34,21,16,361,1021,1299,1180,337,9,389,1086,1087,630,1136,1137,18,1198,1199,24]),
  (scl [-224,-49,8],[252,251,986,990,989,248,1492,1514,1513,373,400,640,701,837,1033,1204,1502,1142,973,1517,1518,12,1519,1520,13,1411,654,35,151,152,21,678,579,1124,638,675,639,9,781,1025,19]),
  (scl [-2,-81,-20,-226,-9,-49],[986,1204,361,678,1124,675,360,1413,579,961,1047,781,639,638,1411,973,1142,672,640,749,1122,19,626,666,667,668,669,670,671,674,673,665,235,22]),
  (scl [-81,-20,-226,-9,34,-49],[248,986,1208,1204,1147,1411,973,1142,837,640,619,400,373,328,631,678,361,579,1124,638,675,639,360,781,1413,1522,9,70,74,19,654,656,15]),
  (scl [-3,234,-20,-14,-9],[256,1152,1141,1140,344,1009,1015,389,630,1136,1137,612,18]),
  (scl [-20,-226,-9,34,-49],[990,989,986,248,1204,973,1142,837,640,400,373,1411,1147,1523,21,75,233,234,1524,960,9,1023,749,585,1025,638,639,19]),
  (scl [-67,37,-2,76,236,230,-9,34,-49],[1208,1204,1202,1157,619,328,631,276,1029,1385,15,355]),
  (scl [-2,-81,236,235,230,-9,34,-49],[280,1204,973,1202,1142,640,1023,1024,749,950,639,1154,1025,1526,19,781,1197,1385]),
  (scl [75,-3,76,236,-14,-49],[1202,1157,1200,1385,651]),
  (scl [-231,18,-9,34,-49],[252,251,990,989,248,986,256,1110,1033,12,1525,13,1204,344,1009,898,837,400,373,1015,208,215,217,218,216,62,21,280,361,1527,9,1022,389,1086,1087,630,1136,1137,940,941,1319,377,337,476,1026,1528,1203,1328,1285,1286,1287,1428,786,1288,1498,226,18,1198,1199,24]),
  (scl [234,60,63,223,56,57,-81,2,-44,231,-227,-226,54,55,-9,224,8],[248,256,986,1110,837,400,373,9,1087,1086,389,1021,337,1299,1015,259,18,1376,1198,1199,180,24]),
  (scl [223,56,-81,2,18,-9,-49,8],[252,251,1094,248,986,1204,361,1153,405,701,1282,1492,1529,16,1328,440,1026,1033,12,1525,13,344,1009,898,837,400,373,1521,9,630,1137,940,941,1285,1286,1287,786,1288,1530,226,227,1498,1428]),
  (scl [-223,-81,115,-44,-227,-226,-9,-49],[986,354,1204,361,280,1021,337,1299,1157,344,1009,1015,418,65,68,64,69,61,1431,1423,1279,1426,652,960,66,1425]),
  (scl [-81,2,18,-9,-49,8],[252,251,1094,248,1204,1153,405,701,1282,1492,1529,16,1328,440,1026,1033,12,1525,13,837,400,373,1532,9,1531,1136]),
  (scl [2,18,-9,-49,8],[252,251,1094,990,989,986,248,256,1204,1153,405,701,1282,1492,1529,16,1328,440,1026,1021,337,1299,1033,12,1525,13,344,1009,837,400,373,1015,1533,21,212,231,230,225,67,1431,9,1423,389,630,1136,1137,691,1279,18,1010]),
  (scl [18,-9,-49,8],[252,251,1094,990,989,986,1204,1282,1202,1033,701,1492,1153,405,12,1525,13,1529,16,1328,1534,1023,384,1180,1280,1017,21,212,228,1431,1385,975]),
  (scl [-44,-2,-18,-14,-9],[1024,1023,1027,806,1157,1225,1014,1228,795,381,385,3]),
  (scl [-2,-18,-9,-49],[251,989,990,1094,986,1204,1032,21,407,13,1027,1282,701,1153,405,1023,1024,1536,16,241,1506,1280,1281,380,385,379,3]),
  (scl [44,-18,-9,-49],[251,989,990,1094,986,248,1439,1537,1204,1157,1027,800,806,1032,21,407,13,1282,837,701,400,373,1153,405,16,88,241,9,945,1201,958,1528,798,799,796,797,25]),
  (scl [-181,-161,-44,-110,-14,-9],[1289,1291,1292,908,1290,3]),
  (scl [-78,235,234,71,-44,-18,-14,-9],[256,1021,337,330,1027,806,1012,1011,973,1157,1142,344,1009,640,1015,1013,345,1016,348,351,355,18,286,543,19]),
  (scl [-9,-49,8],[251,990,989,248,986,256,1015,373,400,837,1204,1009,344,1157,1202,1535,407,1032,1011,1012,1027,335,13,21,806,1537,1538,1021,1318,1014,337,960,9,98,95,97,1539,1281,1540,1385,358,360,1326,359,1327,18]),
  (scl [-14,-49,8],[249,1541,1521,326,350,10]),
  (scl [-5,-37,-44,-11,-49],[1255,1250,1251,1252,1253,1254,867,8]),
  (scl [-75,-37,67,-44,223,235,234,-11,-49],[248,256,1543,309,307,330,291,864,360,756,781,757,1183,1060,476,9,1023,687,1265,1256,1263,1258,1262,1259,1261,18,540,543,19]),
  (scl [-142,-37,67,-44,235,234,-11,-49],[256,309,307,330,291,687,1264,1260,1265,1256,1263,1258,1257,1262,1259,1261,18,286,540,543,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-190,75,-37,67,-44,76,235,236,234,-11,-49],[256,309,307,330,291,1268,1270,1272,1269,1266,1271,1267,1178,1385,1426,348,351,754,18,288,1040,581,19]),
  (scl [-44,-81,223,230,235,236,234,-11,34,-49],[1208,248,280,963,1302,864,717,631,342,354,15,1543,1544,1545,1023,1546,402,9,476,1248,1249,1385]),
  (scl [10,-49,8],[249,1487,250,251,252,986,990,989,1094,1208,1542,1541,1521,1492,1153,631,405,1322,10,11,267,397,536,717,721,1302,963,13,12,176,178,177,179,173,43,174,21,1547,16,375,1301,15]),
  (scl [-2,76,-15,236,-10,-49],[1205,779,778,1385]),
  (scl [67,2,-15,223,235,-38,-10,-49],[248,656,831,1218,660,957,9,959,1194,1195,777,1209,774,828,781,484,539,19]),
  (scl [-38,-231,-10,14,-49],[252,251,986,1487,250,990,989,248,265,1206,12,831,1218,660,586,13,174,215,217,216,62,11,21,280,1549,1550,276,277,1190,1385,9,762]),
  (scl [-230,-231,-226,14],[986,1487,250,251,182,208,11,13,409]),
  (scl [-231,-10,14,34,-49],[252,1208,251,986,1487,250,990,989,265,1206,12,1218,738,1173,1031,631,1551,1552,15,632,13,174,217,11,21,1227]),
  (scl [-37,-15,-227,-44,-10,-49],[252,990,989,986,248,265,1206,12,831,660,1186,1224,1227,21,228,67,1420,9,476,1219,1220,1221,1222,1223,7]),
  (scl [-15,-227,-44,-10,34,-49],[252,1208,986,990,989,248,342,265,1206,12,831,1218,738,1173,660,1031,631,1554,15,211,213,212,210,61,1418,21,280,354,1549,957,9]),
  (scl [-49,8],[252,1094,251,1487,250,986,990,989,1208,248,405,631,1153,1492,1542,1548,265,1031,660,736,1173,738,1206,1218,831,12,610,1553,1488,16,13,342,1555,11,179,173,43,21,15,1217,354,1186,1023,957,9]),
  (scl [-10,-44,232,49],[988,759,1218,17,962]),
  (scl [-9,-44,-37,-81,223],[248,373,400,837,1021,1180,476,9]),
  (scl [-11,-37,232,49],[988,748,1323,17]),
  (scl [-163,-47,76,236],[1246,415,1177,1245,1247,20]),
  (scl [-2,-9,-37,-81],[1023,1024,1154]),
  (scl [-9,-37,-81,236,232,231,223,49],[248,988,1094,280,373,400,701,837,1558,1561,9,476,1560,17,528,529,719,16]),
  (scl [-10,-81,236,232,231,49],[988,1094,280,736,759,804,1218,1557,17,610,415,1246,16,744,1179,362,20]),
  (scl [-11,232,231,230,49],[988,1208,1094,717,721,722,748,1302,963,1559,17,528,529,789,15,342,375,16]),
  (scl [-46,37,40,33,32,231,230],[1094,1208,528,529,719,735,789,861,16,15,342]),
  (scl [-44,-47,37,33,32,230],[1208,412,342,391,1089,15]),
  (scl [-39,44,42,40,231],[1094,289,317,16]),
  (scl [-45,73,74,-81,236],[280,744,1179,362,20]),
  (scl [-225,-226,-227,8],[986,990,989,249,988,1094,1208,1556,113,179,173,43,174,175,178,21,1563,1564,10,328,619,701,1562,1565,17,411,412,415,1246,1566,1567,1568,16,414,1244,15]),
  (scl [-47,225],[1487,250,1172,761,11]),
  (scl [-73,4,-38,223,-45,-15],[248,1322,1320,758,839,1330,1023,9]),
  (scl [-15,231,44,47,-226,-227,49],[988,1094,986,990,989,1208,248,758,760,808,820,840,842,1320,1321,1322,953,1324,17,16,1173,1567,63,209,220,221,222,356,357,747,21,1227,271,1179,15,965,656,1571,1568,277,957,9,1023,955,956,1329,993,19]),
  (scl [-14,-226,-227,8],[988,986,249,1569,1570,1556,326,350,444,1157,17,336,142,10])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-226,-227,8],[1487,250,988,986,990,989,1208,1556,1569,1570,1573,11,760,808,842,1322,953,17,1173,214,209,222,1572,21,342,391,1227,15]),
  (scl [-15,226],[252,266,327,12]),
  (scl [-14,-227,8],[252,988,249,990,989,986,1574,1452,1556,264,326,350,444,1157,12,17,336,1032,10,21,164]),
  (scl [-18,-227,8],[250,1487,988,986,249,990,989,1094,248,1208,256,1110,1574,1575,1576,11,1452,1556,275,279,318,374,397,406,548,1206,954,1352,17,52,194,123,196,195,197,192,10,21,328,1015,373,400,619,1568,16,342,391,1299,1558,1021,1180,337,9,389,1086,1087,691,1317,974,1020,945,284,15,290,1467,1335,18,1198,1199,24]),
  (scl [-44,-81,-9,230,223,-17],[1208,619,328,1121,410,342,391,1558,419,15]),
  (scl [-39,4,223,-17],[248,614,479,1134,607,9,1023]),
  (scl [-2,-38,76,236,-17],[1170,1121,991,1023,628,981,984,836,20]),
  (scl [-38,57,76,-9,234,236,223,-17],[248,256,373,1015,614,1121,479,998,728,1580,9,1022,389,634,982,1334,611,1080,18]),
  (scl [37,38,39,33,32,230,-17],[1208,1121,410,419,15]),
  (scl [-227,8],[1487,250,252,988,986,249,990,989,248,1556,1574,1452,1575,1576,11,1577,12,265,268,991,479,536,1121,614,17,52,123,196,195,197,192,10,21,328,373,619,280,312,1578,1579,1581,1582,1561,9,476,1333,1332,1331,627,20]),
  (scl [-9,4,-17,223,-37,-20],[248,425,614,1121,629,1125,1126,9,1023,1024,385,379,596,725,5]),
  (scl [4,-17,223,-37,-225,8],[988,251,249,986,990,989,256,248,425,696,1583,13,1121,1034,308,614,998,632,1218,309,307,427,1556,1041,17,629,267,1584,10,134,133,21,312,587,714,284,288,951,18,9,483]),
  (scl [-17,223,-37,-225,8],[988,251,249,986,990,989,256,1583,13,632,1218,309,307,427,1556,1041,17,267,998,1121,425,308,1034,696,1585,373,1133,10,134,133,21,312,587,714,284,288,18]),
  (scl [223,-37,-225,8],[988,251,252,986,990,989,249,248,1094,1583,13,632,1218,427,1556,1041,17,629,578,407,267,1586,12,185,189,116,188,21,10,373,400,701,1558,1561,683,9,476,715,439,16,1568,841]),
  (scl [-37,-225,8],[988,251,986,990,989,249,252,1583,13,427,1556,1041,17,407,267,632,1218,1587,59,29,46,21,10,12,587,1121,960,1126]),
  (scl [-223,-225,8],[988,251,986,252,249,1588,1583,13,427,1556,1041,17,407,267,29,46,58,12,265,1121,10,441,422,328,619,1582]),
  (scl [-9,-17,-225,8],[988,251,1208,986,990,989,256,1583,13,1121,683,1034,422,441,410,1588,419,998,427,1556,1041,17,578,328,1015,619,1299,15,202,203,204,21,280,312,587,284,288,960,620,1080,1138,1139,1146,20,1127,1128,18]),
  (scl [-33,3,242,-17,223,-20],[248,614,1121,629,743,9,1023,1500,591]),
  (scl [-17,-225,8],[988,251,249,986,990,989,1208,248,1589,1588,1583,13,427,1556,1041,17,629,267,265,1121,614,419,410,441,422,1590,10,135,130,134,21,587,951,1591,15,1042,794,1500,9]),
  (scl [-10,230,231,37,-20],[1208,1031,658,736,1173,738,1218,1148,15,610,616,1567]),
  (scl [-35,42,40,5,4,-81,231,223,-20],[1094,248,677,629,699,16,1158,362,9,675,1023]),
  (scl [-34,42,40,5,4,-81,231,223,-20],[1094,248,677,629,414,16,617,362,9,675,1023]),
  (scl [-45,-9,-81,236,223,-20],[248,400,373,629,578,1568,362,841,675,9,1023]),
  (scl [42,45,40,33,5,4,32,-81,230,231,223,37,-20],[1094,1208,677,1594,1595,16,1567,15,700]),
  (scl [-225,8],[988,251,252,986,990,989,249,1208,248,256,1583,13,427,1556,1041,17,629,407,267,1588,1589,1592,12,185,189,183,116,187,188,21,1593,10,328,1015,373,400,619,701,1596,1597,410,441,422,1034,683,15,1299,1180,290,1119,714,9,389,691,1080,612,692,284,18]),
  (scl [8],[251,988,1487,250,252,249,986,990,989,248,1556,1583,13,267,407,409,427,1041,629,17,1598,11,264,326,401,443,1157,12,336,10,150,154,36,1415,21,478,694,362,9,675,1023]),
  (scl [-32],[1599,316]),
  (scl [-3],[1599,363])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-4],[1599,364]),
  (scl [-5],[1599,365]),
  (scl [-6],[1599,366]),
  (scl [-2],[1599,1019]),
  (scl [-26],[1599,1028]),
  (scl [-44],[1599,1487,1181]),
  (scl [223],[1605,248,1601,1602,1603,1604,9]),
  (scl [-15],[1606,1321]),
  (scl [-24],[1607,1599,609]),
  (scl [-14,-20,-226],[988,1608,986,990,989,1605,1599,256,578,1041,427,1009,344,443,1142,1149,1157,973,1135,1140,1141,1152,17,306,352,72,77,78,79,80,1415,21,357,1568,575,579,361,1000,1156,18,287,993,1143,19]),
  (scl [-20,-226],[1610,1609,1487,250,986,1608,988,990,989,1600,1208,1439,1599,427,1041,603,1611,11,46,44,47,45,17,21,631,1488,678,375,413,685,1161,1174,805,1159,1160,1162,15,25,1071,680]),
  (scl [-227,-226],[988,1599,250,1487,1609,986,1608,43,63,1570,11,444,1149,17]),
  (scl [-226],[251,1612,13,1613]),
  (scl [-47],[1614,1452]),
  (scl [-14],[1599,1614,252,1615,988,251,990,989,1608,986,264,444,1149,12,17,407,1032,13,21,93]),
  (scl [225],[1616,250,1487,1609,11]),
  (scl [-20],[1610,1599,1614,252,407,603,12,1121]),
  (scl [227],[1618,251,13]),
  (scl [-236],[1619,1617,986,1608,55]),
  (scl [-242],[1619,1617,986,1608,57]),
  (scl [-237],[1619,1608,986,1617,56]),
  (scl [-232],[1619,1608,986,1617,52]),
  (scl [-231],[1619,1617,986,1608,51]),
  (scl [-234],[1619,1608,986,1617,53]),
  (scl [-235],[1619,1608,986,1617,54]),
  (scl [-230],[1619,1617,986,1608,50]),
  (scl [81],[1622,989,990,21]),
  (scl [-76],[1628,280])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-118],[1628,1599,537]),
  (scl [-46],[1614,252,268,548,12]),
  (scl [49],[1631,1623,988,1615,17]),
  (scl [-39],[1632,631]),
  (scl [-18],[1632,1624,1599,1628,1621,1390]),
  (scl [17],[1634,252,1614,12]),
  (scl [-55],[1635,998]),
  (scl [-66],[1635,1001]),
  (scl [42],[1635,1121]),
  (scl [-65],[1635,621]),
  (scl [-37],[1635,1487,1632,426]),
  (scl [-34],[1635,1640,419]),
  (scl [-57],[1635,1628,312]),
  (scl [-68],[1635,1628,311]),
  (scl [75],[1635,1632,1620,1629,1395]),
  (scl [-35],[1638,410]),
  (scl [-67],[1644,276]),
  (scl [-56],[1644,360]),
  (scl [-33],[1644,1626,1625,1630,1632,1643,1642,1635,1599,1621,1399]),
  (scl [38],[1645,1648,1627,1640,1208,1633,1641,1600,15]),
  (scl [-53],[1649,606]),
  (scl [-69],[1649,656]),
  (scl [-59],[1649,728]),
  (scl [-54],[1649,1632,1635,1599,1240]),
  (scl [-58],[1649,1632,1635,1599,1242]),
  (scl [-52],[1649,1632,1635,1599,1243]),
  (scl [-64],[1649,1632,1635,1599,1241]),
  (scl [-60],[1649,1646,1626,1632,1643,1635,1599,1400])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-70],[1652,1625,1636,1650,1654,1655,1632,1642,1653,1426]),
  (scl [-62],[1656,1646,1649,1626,1632,1643,1635,1401]),
  (scl [63],[1657,1652,1625,1642,1647,1659,1653,1654,1650,256,1655,1636,18]),
  (scl [-71],[1660,284]),
  (scl [-72],[1660,285]),
  ([],[1662,1661,1626,1646,1656,1643,1637,1658,1639,1651,19])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL000000110
namespace FLTrial.K9RefinedL000000110
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,6,7,8,9,10,11] [⟨141,-1⟩,⟨128,-2⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,3,4,5,6,8,9,10,11] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨184,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨181,-1⟩],
  .ray [0,3,4,6,7,8,9,10,11] [⟨161,-1⟩,⟨142,-3⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨181,-1⟩],
  .ray [0,4,5,6,7,8,9,10,11] [⟨187,-1⟩,⟨188,-2⟩,⟨189,-1⟩,⟨190,-4⟩,⟨191,-1⟩,⟨192,-2⟩,⟨193,-1⟩],
  .ray [0,3,4,6,7,8,9,11,12] [⟨161,-1⟩,⟨142,-3⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨207,-1⟩,⟨206,-3⟩],
  .ray [0,4,5,6,7,9,10,11,12] [⟨187,-1⟩,⟨188,-2⟩,⟨189,-1⟩,⟨213,-1⟩,⟨214,-2⟩,⟨212,-1⟩,⟨211,-4⟩],
  .ray [0,4,5,7,8,9,10,11,12] [⟨187,-1⟩,⟨215,-1⟩,⟨163,-4⟩,⟨213,-1⟩,⟨214,-2⟩,⟨212,-1⟩,⟨211,-4⟩],
  .ray [0,5,6,7,8,9,10,11,12] [⟨216,-1⟩,⟨217,-1⟩,⟨218,-1⟩,⟨219,-1⟩,⟨220,-5⟩,⟨221,-1⟩,⟨222,-1⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,2,3,5],
  .capacity [0,1,2,4,5],
  .capacity [0,1,2,5,7],
  .capacity [0,1,2,5,9],
  .capacity [0,1,2,5,14],
  .capacity [0,1,2,5,18],
  .capacity [0,1,2,5,19]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,2,5,20],
  .capacity [0,1,3,4,5],
  .capacity [0,1,3,5,8],
  .capacity [0,1,3,5,9],
  .capacity [0,1,4,5,8],
  .capacity [0,1,4,5,9],
  .capacity [0,1,4,5,13],
  .capacity [0,1,4,5,14],
  .capacity [0,1,4,5,19],
  .capacity [0,1,4,5,20],
  .capacity [0,2,3,4,5],
  .capacity [0,2,3,5,7],
  .capacity [0,2,3,5,8],
  .capacity [0,2,3,5,9],
  .capacity [0,2,3,5,14],
  .capacity [0,2,3,5,19]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,2,3,5,20],
  .capacity [0,2,4,5,7],
  .capacity [0,2,4,5,8],
  .capacity [0,2,4,5,9],
  .capacity [0,2,4,5,11],
  .capacity [0,2,4,5,12],
  .capacity [0,2,4,5,13],
  .capacity [0,2,4,5,14],
  .capacity [0,2,4,5,19],
  .capacity [0,2,5,7,9],
  .capacity [0,2,5,9,14],
  .capacity [0,2,5,9,20],
  .capacity [0,3,4,5,7],
  .capacity [0,3,4,5,8],
  .capacity [0,3,4,5,9],
  .capacity [0,3,4,5,11]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,3,4,5,12],
  .capacity [0,3,4,5,13],
  .capacity [0,3,4,5,14],
  .capacity [0,3,4,5,18],
  .capacity [0,3,4,5,19],
  .capacity [0,3,5,7,8],
  .capacity [0,3,5,7,9],
  .capacity [0,3,5,8,9],
  .capacity [0,3,5,8,11],
  .capacity [0,3,5,8,12],
  .capacity [0,3,5,8,14],
  .capacity [0,3,5,8,19],
  .capacity [0,3,5,9,11],
  .capacity [0,3,5,9,12],
  .capacity [0,3,5,9,13],
  .capacity [0,3,5,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,3,5,9,19],
  .capacity [0,3,5,9,20],
  .capacity [0,3,14,19,20],
  .capacity [0,4,5,7,8],
  .capacity [0,4,5,7,9],
  .capacity [0,4,5,7,19],
  .capacity [0,4,5,8,13],
  .capacity [0,4,5,8,14],
  .capacity [0,4,5,8,19],
  .capacity [0,4,5,8,20],
  .capacity [0,4,5,9,11],
  .capacity [0,4,5,9,13],
  .capacity [0,4,5,9,14],
  .capacity [0,4,5,11,13],
  .capacity [0,4,5,11,14],
  .capacity [0,4,5,12,13]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,4,5,12,14],
  .capacity [0,4,5,13,14],
  .capacity [0,4,5,13,19],
  .capacity [0,4,5,14,19],
  .capacity [0,4,5,14,20],
  .capacity [0,4,9,19,20],
  .capacity [0,5,7,8,9],
  .capacity [0,5,7,9,11],
  .capacity [0,5,7,9,13],
  .capacity [0,5,7,9,14],
  .capacity [0,5,7,9,19],
  .capacity [0,5,9,14,19],
  .capacity [0,5,11,12,14],
  .capacity [0,5,11,13,14],
  .capacity [0,5,12,13,14],
  .capacity [0,13,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,2,3,4,5],
  .capacity [1,2,3,5,7],
  .capacity [1,2,3,5,8],
  .capacity [1,2,3,5,9],
  .capacity [1,2,3,5,14],
  .capacity [1,2,3,5,18],
  .capacity [1,2,3,5,19],
  .capacity [1,2,3,5,20],
  .capacity [1,2,4,5,7],
  .capacity [1,2,4,5,8],
  .capacity [1,2,4,5,9],
  .capacity [1,2,4,5,11],
  .capacity [1,2,4,5,12],
  .capacity [1,2,4,5,13],
  .capacity [1,2,4,5,14],
  .capacity [1,2,4,5,19]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,2,4,5,20],
  .capacity [1,2,5,7,9],
  .capacity [1,2,5,7,14],
  .capacity [1,2,5,7,19],
  .capacity [1,2,5,9,11],
  .capacity [1,2,5,9,14],
  .capacity [1,2,5,9,19],
  .capacity [1,2,5,9,20],
  .capacity [1,2,5,14,19],
  .capacity [1,2,5,14,20],
  .capacity [1,2,5,18,19],
  .capacity [1,3,4,5,7],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,11],
  .capacity [1,3,4,5,13]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,19],
  .capacity [1,3,4,5,20],
  .capacity [1,3,5,7,8],
  .capacity [1,3,5,7,9],
  .capacity [1,3,5,8,9],
  .capacity [1,3,5,8,12],
  .capacity [1,3,5,8,14],
  .capacity [1,3,5,8,20],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,9,20],
  .capacity [1,3,5,19,20],
  .capacity [1,4,5,7,9],
  .capacity [1,4,5,7,20],
  .capacity [1,4,5,8,11],
  .capacity [1,4,5,8,13]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [1,4,5,8,14],
  .capacity [1,4,5,8,19],
  .capacity [1,4,5,8,20],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,9,19],
  .capacity [1,4,5,13,19],
  .capacity [1,4,5,13,20],
  .capacity [1,4,5,14,19],
  .capacity [1,4,5,14,20],
  .capacity [1,5,7,19,20],
  .capacity [1,5,8,19,20],
  .capacity [1,5,18,19,20],
  .capacity [2,3,4,5,7],
  .capacity [2,3,4,5,8],
  .capacity [2,3,4,5,9],
  .capacity [2,3,4,5,11]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,3,4,5,12],
  .capacity [2,3,4,5,13],
  .capacity [2,3,4,5,14],
  .capacity [2,3,4,5,19],
  .capacity [2,3,4,5,20],
  .capacity [2,3,5,7,8],
  .capacity [2,3,5,7,9],
  .capacity [2,3,5,7,20],
  .capacity [2,3,5,8,9],
  .capacity [2,3,5,8,20],
  .capacity [2,3,5,9,11],
  .capacity [2,3,5,9,13],
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,9,20],
  .capacity [2,3,5,14,20],
  .capacity [2,4,5,7,9]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,4,5,7,20],
  .capacity [2,4,5,8,9],
  .capacity [2,4,5,9,11],
  .capacity [2,4,5,9,13],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,9,19],
  .capacity [2,4,5,9,20],
  .capacity [2,4,5,14,19],
  .capacity [2,4,5,14,20],
  .capacity [2,5,7,9,11],
  .capacity [2,5,7,9,13],
  .capacity [2,5,7,9,14],
  .capacity [2,5,7,19,20],
  .capacity [2,5,9,14,20],
  .capacity [2,5,18,19,20],
  .capacity [3,4,5,7,8]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [3,4,5,7,9],
  .capacity [3,4,5,7,11],
  .capacity [3,4,5,7,13],
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,7,19],
  .capacity [3,4,5,8,9],
  .capacity [3,4,5,8,12],
  .capacity [3,4,5,8,13],
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,19],
  .capacity [3,4,5,8,20],
  .capacity [3,4,5,9,12],
  .capacity [3,4,5,9,13],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,19],
  .capacity [3,4,5,9,20]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [3,4,5,11,14],
  .capacity [3,4,5,11,18],
  .capacity [3,4,5,11,19],
  .capacity [3,4,5,13,14],
  .capacity [3,4,5,13,20],
  .capacity [3,4,5,14,18],
  .capacity [3,4,5,14,19],
  .capacity [3,5,7,14,20],
  .capacity [3,5,8,11,14],
  .capacity [3,5,8,12,14],
  .capacity [3,5,8,12,15],
  .capacity [3,5,8,12,20],
  .capacity [3,5,8,14,20],
  .capacity [3,5,18,19,20],
  .capacity [3,8,12,19,20],
  .capacity [3,8,14,19,20]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [4,5,8,13,14],
  .capacity [4,5,8,14,19],
  .capacity [4,5,8,14,20],
  .capacity [4,5,18,19,20],
  .capacity [4,9,14,19,20],
  .capacity [5,9,18,19,20],
  .capacity [5,14,18,19,20]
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
noncomputable def units : List Lit := scl [-1,-7,-12,-19,-16,-21,28,51,-61]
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

end FLTrial.K9RefinedL000000110

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL000000110_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000110.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000110.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000110_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000110.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000110.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000110_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000110.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000110.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000110_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000110.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000110.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000110_16 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000110.rows 222 (fun j => gap a j) (flagAssign a 9 222) 16 = true ↔ a 1 + a 5 = a 6 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000110.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(5,1),(6,-1)] (by decide) ⟨16,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000110_21 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000110.rows 222 (fun j => gap a j) (flagAssign a 9 222) 21 = true ↔ a 1 + a 7 = a 8 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000110.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(7,1),(8,-1)] (by decide) ⟨21,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000110_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000110.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000110.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000110_51 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000110.rows 222 (fun j => gap a j) (flagAssign a 9 222) 51 = true ↔ a 1 + a 8 = a 2 + a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000110.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(7,-1),(8,1)] (by decide) ⟨51,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL000000110_61 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL000000110.rows 222 (fun j => gap a j) (flagAssign a 9 222) 61 = true ↔ a 2 + a 5 = a 3 + a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL000000110.rows 222 a h0
    (flagAssign a 9 222) [(2,1),(3,-1),(4,-1),(5,1)] (by decide) ⟨61,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL000000110 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ a 1 + a 4 = a 2 + a 3 ∧ a 1 + a 8 = a 2 + a 7 ∧ ¬ (a 2 + a 5 = a 3 + a 4))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hb
  apply FLTrial.K9RefinedL000000110.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,false), (19,false), (16,false), (21,false), (28,true), (51,true), (61,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL000000110_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL000000110_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL000000110_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL000000110_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL000000110_16 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c5 ((br_K9RefinedL000000110_21 a h0).1 h))
  · exact (br_K9RefinedL000000110_28 a h0).2 c6
  · exact (br_K9RefinedL000000110_51 a h0).2 c7
  · exact Bool.eq_false_iff.2 (fun h => c8 ((br_K9RefinedL000000110_61 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1_H3_R1.H2 := FLTrial.Step.S9_K9RefinedL000000110
