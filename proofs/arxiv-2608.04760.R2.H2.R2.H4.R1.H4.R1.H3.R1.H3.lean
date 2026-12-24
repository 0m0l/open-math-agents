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
namespace FLTrial.K9L00000010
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
  scl [-141,-142,-143,-144,-145,-156,-155],
  scl [-161,-162,-163,-164,-165,-166,-167],
  scl [-141,-142,-143,-144,-145,-146,-175],
  scl [-141,-142,-143,-144,-145,-176,-175],
  scl [-141,-142,-143,-144,-177,-176,-175],
  scl [-161,-162,-163,-164,-165,-166,-181],
  scl [-161,-162,-163,-164,-165,-182,-181],
  scl [-161,-162,-163,-164,-183,-182,-181],
  scl [-161,-142,-185,-184,-183,-182,-181],
  scl [-187,-188,-189,-190,-191,-192,-193],
  scl [-141,-142,-143,-144,-145,-146,-201],
  scl [-161,-162,-163,-164,-165,-182,-206],
  scl [-161,-162,-163,-164,-183,-182,-206],
  scl [-161,-142,-185,-184,-183,-182,-206],
  scl [-186,-142,-210,-144,-208,-207,-206],
  scl [-187,-188,-189,-190,-191,-192,-211],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18]
]
noncomputable def baseTableC1 : List Clause := [
  scl [227,19,20],
  scl [228,21],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [241,106,107,108,109,110,111,112,113,114,115],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-223,-224,-225,-227,-228],
  scl [-223,-224,-225,-228,-233],
  scl [-223,-224,-226,-227,-228],
  scl [-223,-224,-226,-228,-233],
  scl [-223,-224,-227,-228,-231]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-224,-227,-228,-232],
  scl [-223,-224,-227,-228,-233],
  scl [-223,-224,-227,-228,-243],
  scl [-223,-224,-228,-231,-233],
  scl [-223,-224,-228,-232,-233],
  scl [-223,-224,-228,-233,-236],
  scl [-223,-224,-228,-233,-237],
  scl [-223,-224,-228,-233,-240],
  scl [-223,-224,-228,-233,-243],
  scl [-223,-225,-226,-227,-228],
  scl [-223,-225,-226,-228,-233],
  scl [-223,-225,-227,-228,-231],
  scl [-223,-225,-227,-228,-232],
  scl [-223,-225,-227,-228,-233],
  scl [-223,-225,-228,-231,-233],
  scl [-223,-225,-228,-232,-233],
  scl [-223,-225,-228,-233,-243],
  scl [-223,-226,-227,-228,-230],
  scl [-223,-226,-227,-228,-231],
  scl [-223,-226,-227,-228,-232]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-226,-227,-228,-233],
  scl [-223,-226,-227,-228,-234],
  scl [-223,-226,-227,-228,-235],
  scl [-223,-226,-227,-228,-236],
  scl [-223,-226,-227,-228,-237],
  scl [-223,-226,-227,-228,-240],
  scl [-223,-226,-228,-230,-233],
  scl [-223,-226,-228,-231,-233],
  scl [-223,-226,-228,-232,-233],
  scl [-223,-226,-228,-233,-236],
  scl [-223,-226,-228,-233,-237],
  scl [-223,-226,-228,-233,-240],
  scl [-223,-226,-228,-233,-243],
  scl [-223,-227,-228,-230,-232],
  scl [-223,-227,-228,-230,-233],
  scl [-223,-227,-228,-231,-233],
  scl [-223,-227,-228,-231,-243],
  scl [-223,-227,-228,-232,-233],
  scl [-223,-227,-228,-232,-240],
  scl [-223,-227,-228,-233,-234]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-227,-228,-233,-235],
  scl [-223,-227,-228,-233,-236],
  scl [-223,-227,-228,-233,-237],
  scl [-223,-227,-228,-233,-240],
  scl [-223,-227,-228,-233,-242],
  scl [-223,-227,-228,-233,-243],
  scl [-223,-227,-228,-234,-237],
  scl [-223,-227,-228,-235,-237],
  scl [-223,-227,-228,-235,-240],
  scl [-223,-227,-228,-236,-237],
  scl [-223,-227,-228,-237,-243],
  scl [-223,-228,-230,-232,-233],
  scl [-223,-228,-231,-232,-233],
  scl [-223,-228,-232,-233,-237],
  scl [-223,-228,-232,-233,-240],
  scl [-223,-228,-233,-234,-237],
  scl [-223,-228,-233,-235,-237],
  scl [-223,-228,-233,-236,-237],
  scl [-223,-228,-233,-236,-243],
  scl [-224,-225,-226,-227,-228]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-224,-225,-226,-228,-233],
  scl [-224,-225,-227,-228,-230],
  scl [-224,-225,-227,-228,-231],
  scl [-224,-225,-227,-228,-232],
  scl [-224,-225,-227,-228,-233],
  scl [-224,-225,-227,-228,-237],
  scl [-224,-225,-227,-228,-243],
  scl [-224,-225,-228,-230,-233],
  scl [-224,-225,-228,-231,-233],
  scl [-224,-225,-228,-232,-233],
  scl [-224,-225,-228,-233,-234],
  scl [-224,-225,-228,-233,-237],
  scl [-224,-225,-228,-233,-240],
  scl [-224,-225,-228,-233,-241],
  scl [-224,-225,-228,-233,-243],
  scl [-224,-226,-227,-228,-231],
  scl [-224,-226,-227,-228,-232],
  scl [-224,-226,-227,-228,-233],
  scl [-224,-226,-227,-228,-237],
  scl [-224,-226,-227,-228,-243]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-226,-228,-230,-233],
  scl [-224,-226,-228,-231,-233],
  scl [-224,-226,-228,-232,-233],
  scl [-224,-226,-228,-233,-240],
  scl [-224,-227,-228,-230,-233],
  scl [-224,-227,-228,-230,-243],
  scl [-224,-227,-228,-231,-232],
  scl [-224,-227,-228,-231,-233],
  scl [-224,-227,-228,-231,-234],
  scl [-224,-227,-228,-231,-237],
  scl [-224,-227,-228,-231,-243],
  scl [-224,-227,-228,-232,-233],
  scl [-224,-227,-228,-232,-237],
  scl [-224,-227,-228,-233,-236],
  scl [-224,-227,-228,-233,-237],
  scl [-224,-227,-228,-233,-240],
  scl [-224,-227,-228,-233,-243],
  scl [-224,-228,-230,-232,-233],
  scl [-224,-228,-231,-232,-233],
  scl [-224,-228,-231,-233,-236]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-224,-228,-231,-233,-237],
  scl [-224,-228,-231,-233,-240],
  scl [-224,-228,-233,-237,-243],
  scl [-225,-226,-227,-228,-230],
  scl [-225,-226,-227,-228,-231],
  scl [-225,-226,-227,-228,-232],
  scl [-225,-226,-227,-228,-233],
  scl [-225,-226,-227,-228,-235],
  scl [-225,-226,-227,-228,-236],
  scl [-225,-226,-227,-228,-237],
  scl [-225,-226,-227,-228,-243],
  scl [-225,-226,-228,-230,-233],
  scl [-225,-226,-228,-231,-233],
  scl [-225,-226,-228,-232,-233],
  scl [-225,-226,-228,-233,-236],
  scl [-225,-226,-228,-233,-237],
  scl [-225,-226,-228,-233,-240],
  scl [-225,-226,-228,-233,-243],
  scl [-225,-227,-228,-230,-233],
  scl [-225,-227,-228,-231,-232]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-225,-227,-228,-231,-233],
  scl [-225,-227,-228,-231,-237],
  scl [-225,-227,-228,-232,-233],
  scl [-225,-227,-228,-232,-237],
  scl [-225,-227,-228,-232,-243],
  scl [-225,-227,-228,-233,-236],
  scl [-225,-227,-228,-233,-237],
  scl [-225,-227,-228,-233,-240],
  scl [-225,-227,-228,-233,-243],
  scl [-225,-227,-228,-237,-243],
  scl [-225,-228,-230,-232,-233],
  scl [-225,-228,-231,-232,-233],
  scl [-225,-228,-231,-233,-240],
  scl [-225,-228,-231,-233,-243],
  scl [-225,-228,-232,-233,-236],
  scl [-225,-228,-232,-233,-237],
  scl [-225,-228,-232,-233,-243],
  scl [-226,-227,-228,-230,-233],
  scl [-226,-227,-228,-230,-237],
  scl [-226,-227,-228,-231,-233]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-226,-227,-228,-231,-236],
  scl [-226,-227,-228,-231,-237],
  scl [-226,-227,-228,-231,-243],
  scl [-226,-227,-228,-232,-233],
  scl [-226,-227,-228,-232,-237],
  scl [-226,-227,-228,-232,-243],
  scl [-226,-227,-228,-233,-234],
  scl [-226,-227,-228,-233,-235],
  scl [-226,-227,-228,-233,-236],
  scl [-226,-227,-228,-233,-237],
  scl [-226,-227,-228,-233,-240],
  scl [-226,-227,-228,-233,-242],
  scl [-226,-227,-228,-233,-243],
  scl [-226,-227,-228,-235,-237],
  scl [-226,-227,-228,-236,-237],
  scl [-226,-227,-228,-236,-243],
  scl [-226,-227,-228,-237,-240],
  scl [-226,-227,-228,-240,-243],
  scl [-226,-228,-230,-232,-233],
  scl [-226,-228,-230,-233,-237]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-226,-228,-230,-233,-240],
  scl [-226,-228,-230,-237,-243],
  scl [-226,-228,-231,-233,-235],
  scl [-226,-228,-231,-233,-236],
  scl [-226,-228,-231,-233,-237],
  scl [-226,-228,-231,-233,-240],
  scl [-226,-228,-231,-233,-243],
  scl [-226,-228,-232,-233,-237],
  scl [-226,-228,-232,-233,-240],
  scl [-226,-228,-232,-233,-243],
  scl [-226,-228,-233,-235,-240],
  scl [-226,-228,-233,-237,-240],
  scl [-226,-228,-233,-240,-243],
  scl [-227,-228,-230,-231,-233],
  scl [-227,-228,-230,-232,-233],
  scl [-227,-228,-230,-232,-237],
  scl [-227,-228,-230,-233,-234],
  scl [-227,-228,-230,-233,-236],
  scl [-227,-228,-230,-233,-237],
  scl [-227,-228,-230,-233,-240]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-227,-228,-230,-233,-243],
  scl [-227,-228,-231,-233,-237],
  scl [-227,-228,-231,-233,-240],
  scl [-227,-228,-231,-237,-243],
  scl [-227,-228,-232,-233,-236],
  scl [-227,-228,-232,-233,-237],
  scl [-227,-228,-232,-233,-239],
  scl [-227,-228,-232,-233,-240],
  scl [-227,-228,-232,-237,-243],
  scl [-227,-228,-233,-236,-237],
  scl [-227,-228,-233,-237,-240],
  scl [-227,-228,-233,-237,-242],
  scl [-227,-228,-233,-237,-243],
  scl [-227,-228,-233,-240,-243],
  scl [-1],
  scl [-7],
  scl [-12],
  scl [-19],
  scl [-16],
  scl [-21]
]
noncomputable def baseTableC12 : List Clause := [
  scl [28],
  scl [-51]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [14,13], ⟨0, 0, [(13,1),(14,-1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [38,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(38,1)]⟩),
  (scl [39,25,8], ⟨0, 0, [(8,-1),(25,1),(39,1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [38,24,8], ⟨0, 0, [(8,-1),(24,1),(38,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [17,14], ⟨0, 0, [(14,-1),(17,1)]⟩),
  (scl [17,10], ⟨0, 0, [(10,-1),(17,1)]⟩),
  (scl [17,15], ⟨0, 0, [(15,-1),(17,1)]⟩),
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [20,11], ⟨0, 0, [(11,-1),(20,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [49,26,8], ⟨0, 0, [(8,1),(26,-1),(49,-1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [36,28,20,8], ⟨0, 0, [(8,-1),(20,1),(28,-1),(36,1)]⟩),
  (scl [39,28,17,8], ⟨0, 0, [(8,-1),(17,1),(28,-1),(39,1)]⟩),
  (scl [45,28,17,8], ⟨0, 0, [(8,-1),(17,1),(28,-1),(45,1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [57,66,44,13], ⟨0, 0, [(13,-1),(57,1),(66,1)]⟩),
  (scl [72,55,50], ⟨0, 0, [(50,1),(55,-1),(72,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [63,67,50,13], ⟨0, 0, [(13,-1),(50,1),(63,-1),(67,1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [45,26,8], ⟨0, 0, [(8,1),(26,-1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [44,36,17,13], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [58,34,17], ⟨0, 0, [(17,1),(34,-1),(58,-1)]⟩),
  (scl [54,34], ⟨0, 0, [(34,-1),(54,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [61,81,50,34,17], ⟨0, 0, [(34,-1),(50,1),(61,-1),(81,1)]⟩),
  (scl [63,66,50,44,34,17,13], ⟨0, 0, [(50,-1),(63,1),(66,1)]⟩),
  (scl [63,78,13], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [34,28,17,8,-141], ⟨141, 1, [(8,1),(17,1),(28,1),(34,-1)]⟩),
  (scl [61,34,28,17,8,-143], ⟨143, 1, [(8,3),(17,1),(28,1),(34,-1),(61,2)]⟩),
  (scl [13,8,-92], ⟨92, 1, [(8,1),(13,-1)]⟩),
  (scl [61,34,28,17,13,8,-145], ⟨145, 1, [(8,3),(13,2),(17,1),(28,1),(34,-1),(61,2)]⟩),
  (scl [61,28,17,8,-146], ⟨146, 1, [(8,2),(17,1),(28,1),(61,1)]⟩),
  (scl [61,28,8,-144], ⟨144, 1, [(8,2),(28,1),(61,1)]⟩),
  (scl [61,-2,8], ⟨2, 1, [(8,1),(61,1)]⟩),
  (scl [61,28,8,-142], ⟨142, 1, [(8,1),(28,1),(61,1)]⟩),
  (scl [61,142,34,17,8,-143], ⟨143, 1, [(8,2),(17,1),(34,-1),(61,1),(142,1)]⟩),
  (scl [141,34,17,13,8,-101], ⟨101, 1, [(8,1),(13,1),(17,1),(34,-2),(141,-1)]⟩),
  (scl [59,13,8,-144], ⟨144, 1, [(8,1),(13,1),(59,1)]⟩),
  (scl [34,24,17,13,8,-141], ⟨141, 1, [(8,1),(13,1),(17,1),(24,-1),(34,-1)]⟩),
  (scl [-85,55,8], ⟨85, 1, [(8,1),(55,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [70,25,8], ⟨0, 0, [(8,1),(25,-1),(70,-1)]⟩),
  (scl [142,17,8,-146], ⟨146, 1, [(8,1),(17,1),(142,1)]⟩),
  (scl [68,81,17], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [57,81,17], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [53,13], ⟨0, 0, [(13,-1),(53,1)]⟩),
  (scl [13,10], ⟨0, 0, [(10,-1),(13,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [41,18], ⟨0, 0, [(18,-1),(41,1)]⟩),
  (scl [58,118,34,18,8], ⟨0, 0, [(8,1),(18,-1),(118,-1)]⟩),
  (scl [69,28,13,8], ⟨0, 0, [(8,1),(13,-1),(28,1),(69,-1)]⟩),
  (scl [118,55,34,8], ⟨0, 0, [(34,1),(55,-1),(118,-1)]⟩),
  (scl [77,25,8], ⟨0, 0, [(8,1),(25,-1),(77,-1)]⟩),
  (scl [14,10], ⟨0, 0, [(10,-1),(14,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [18,15], ⟨0, 0, [(15,-1),(18,1)]⟩),
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [18,9,-110], ⟨110, 1, [(9,1),(18,-1)]⟩),
  (scl [-49,25,9], ⟨49, 1, [(9,1),(25,-1)]⟩),
  (scl [59,9,-163], ⟨163, 1, [(9,1),(59,1)]⟩),
  (scl [61,44,9,-163], ⟨163, 1, [(9,1),(44,1),(61,1)]⟩),
  (scl [73,25,9], ⟨0, 0, [(25,-1),(73,1)]⟩),
  (scl [34,14], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [53,28,9], ⟨0, 0, [(9,-1),(53,1)]⟩),
  (scl [54,14], ⟨0, 0, [(14,-1),(54,1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩),
  (scl [45,28,14,9], ⟨0, 0, [(9,-1),(14,1),(28,-1),(45,1)]⟩),
  (scl [14,11], ⟨0, 0, [(11,-1),(14,1)]⟩),
  (scl [49,25,8], ⟨0, 0, [(8,1),(25,-1),(49,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [78,2,37,25], ⟨0, 0, [(2,1),(25,-1),(37,-1),(78,-1)]⟩),
  (scl [62,67,25,18,14,8], ⟨0, 0, [(8,1),(14,1),(18,-1),(25,-1),(62,1),(67,-1)]⟩),
  (scl [69,25,8], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩),
  (scl [33,14], ⟨0, 0, [(14,-1),(33,1)]⟩),
  (scl [62,81,18,14], ⟨0, 0, [(14,1),(18,-1),(62,1),(81,-1)]⟩),
  (scl [67,81,24,8], ⟨0, 0, [(8,-1),(24,1),(67,1),(81,-1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [44,28,14,8], ⟨0, 0, [(8,1),(14,-1),(28,1),(44,-1)]⟩),
  (scl [81,142,24,18,8], ⟨0, 0, [(8,-1),(18,-1),(24,1),(81,-1),(142,1)]⟩),
  (scl [81,103,37,8], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [60,75,18,14], ⟨0, 0, [(14,1),(18,-1),(60,1),(75,-1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [3,8], ⟨0, 0, [(3,-1),(8,1)]⟩),
  (scl [4,8], ⟨0, 0, [(4,-1),(8,1)]⟩),
  (scl [5,8], ⟨0, 0, [(5,-1),(8,1)]⟩),
  (scl [8,6], ⟨0, 0, [(6,-1),(8,1)]⟩),
  (scl [-61,2,8], ⟨61, 1, [(2,1),(8,-1)]⟩),
  (scl [78,-49,2,37,8], ⟨49, 1, [(2,-1),(8,1),(37,1),(78,1)]⟩),
  (scl [78,-70,24,8], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩),
  (scl [75,18,8,-183], ⟨183, 1, [(8,1),(18,1),(75,1)]⟩),
  (scl [71,2,24,-37], ⟨37, 1, [(2,1),(24,-1),(71,-1)]⟩),
  (scl [-71,2,35,24,18], ⟨71, 1, [(2,1),(18,-1),(24,-1),(35,1)]⟩),
  (scl [56,3,28,18], ⟨0, 0, [(3,-1),(18,1),(28,-1),(56,1)]⟩),
  (scl [4,9], ⟨0, 0, [(4,-1),(9,1)]⟩),
  (scl [18,6], ⟨0, 0, [(6,-1),(18,1)]⟩),
  (scl [55,35], ⟨0, 0, [(35,-1),(55,1)]⟩),
  (scl [2,39,28,14], ⟨0, 0, [(2,-1),(14,1),(28,-1),(39,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [163,-61,44,9], ⟨61, 1, [(9,-1),(44,-1),(163,1)]⟩),
  (scl [44,37,28,9,-161], ⟨161, 1, [(9,1),(28,1),(37,1),(44,1)]⟩),
  (scl [14,9,-101], ⟨101, 1, [(9,1),(14,-1)]⟩),
  (scl [163,44,37,28,9,-164], ⟨164, 1, [(9,1),(28,1),(37,-2),(44,1),(163,3)]⟩),
  (scl [163,44,37,28,9,-162], ⟨162, 1, [(9,-1),(28,2),(37,-1),(44,-1),(163,3)]⟩),
  (scl [163,14,-166], ⟨166, 1, [(14,1),(163,1)]⟩),
  (scl [163,3,-37], ⟨37, 1, [(3,-1),(163,1)]⟩),
  (scl [52,3,28], ⟨0, 0, [(3,-1),(52,1)]⟩),
  (scl [105,98,144,142,2,38,18,14], ⟨0, 0, [(2,1),(14,1),(18,-1),(38,1),(105,-1),(142,-1)]⟩),
  (scl [127,142], ⟨0, 0, [(127,1),(142,-1)]⟩),
  (scl [73,144,142,2,37,14], ⟨0, 0, [(2,-2),(14,-4),(37,-2),(73,1),(142,1),(144,2)]⟩),
  (scl [69,144,2,14], ⟨0, 0, [(2,-1),(14,-1),(69,-1),(144,1)]⟩),
  (scl [161,2,14,-182], ⟨182, 1, [(2,3),(14,3),(161,1)]⟩),
  (scl [161,2,37,18,-181], ⟨181, 1, [(2,3),(18,3),(37,-3),(161,2)]⟩),
  (scl [2,28,-142], ⟨142, 1, [(2,1),(28,1)]⟩),
  (scl [2,28,9,-183], ⟨183, 1, [(2,1),(9,1),(28,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [-62,2,9], ⟨62, 1, [(2,1),(9,-1)]⟩),
  (scl [161,2,-185], ⟨185, 1, [(2,3),(161,1)]⟩),
  (scl [72,2,28,14,-37], ⟨37, 1, [(2,1),(14,-1),(28,1),(72,-1)]⟩),
  (scl [76,161,2,28,18,9,-37], ⟨37, 1, [(2,-1),(9,-1),(18,1),(28,-2),(76,1),(161,1)]⟩),
  (scl [2,14,182,-161], ⟨161, 1, [(2,-3),(14,-3),(182,1)]⟩),
  (scl [62,3,9], ⟨0, 0, [(3,-1),(9,1),(62,1)]⟩),
  (scl [66,2,26], ⟨0, 0, [(26,-1),(66,1)]⟩),
  (scl [67,2,26], ⟨0, 0, [(2,1),(26,-1),(67,-1)]⟩),
  (scl [64,2,14,8], ⟨0, 0, [(14,-1),(64,1)]⟩),
  (scl [40,14], ⟨0, 0, [(14,-1),(40,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [39,24,8], ⟨0, 0, [(8,-1),(24,1),(39,1)]⟩),
  (scl [76,2,18,14,8], ⟨0, 0, [(2,-1),(8,1),(14,-1),(18,1),(76,1)]⟩),
  (scl [73,2,38,25,14,8], ⟨0, 0, [(25,-1),(73,1)]⟩),
  (scl [96,2,38,25,18,14,8], ⟨0, 0, [(2,1),(18,-1),(96,-1)]⟩),
  (scl [101,14,8], ⟨0, 0, [(8,1),(14,-1),(101,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [97,2,18], ⟨0, 0, [(2,1),(18,-1),(97,-1)]⟩),
  (scl [99,2,25,8], ⟨0, 0, [(8,1),(25,-1),(99,-1)]⟩),
  (scl [95,2,38,25,18,14,8], ⟨0, 0, [(8,1),(14,-1),(18,-1),(38,1),(95,1)]⟩),
  (scl [94,2,25,8], ⟨0, 0, [(25,-1),(94,1)]⟩),
  (scl [70,26,8], ⟨0, 0, [(8,1),(26,-1),(70,-1)]⟩),
  (scl [77,2,18,13,8], ⟨0, 0, [(2,1),(8,-1),(13,1),(18,-1),(77,-1)]⟩),
  (scl [80,2,18,13,8], ⟨0, 0, [(2,1),(8,-1),(13,1),(18,-1),(80,-1)]⟩),
  (scl [79,2,18,13,8], ⟨0, 0, [(18,-1),(79,1)]⟩),
  (scl [2,36,24], ⟨0, 0, [(2,-1),(24,1),(36,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [78,2,35,25,18], ⟨0, 0, [(2,1),(18,-1),(25,-1),(35,1),(78,-1)]⟩),
  (scl [25,10], ⟨0, 0, [(10,-1),(25,1)]⟩),
  (scl [18,11], ⟨0, 0, [(11,-1),(18,1)]⟩),
  (scl [66,18], ⟨0, 0, [(18,-1),(66,1)]⟩),
  (scl [5,9], ⟨0, 0, [(5,-1),(9,1)]⟩),
  (scl [5,14], ⟨0, 0, [(5,-1),(14,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [4,44,18,-211], ⟨211, 1, [(4,1),(18,1),(44,1)]⟩),
  (scl [4,44,-190], ⟨190, 1, [(4,1),(44,1)]⟩),
  (scl [81,-61,18,14], ⟨61, 1, [(14,-1),(18,1),(81,1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [49,28,17,9], ⟨0, 0, [(9,-1),(17,1),(28,-1),(49,1)]⟩),
  (scl [105,161,49,28,20], ⟨0, 0, [(20,1),(28,1),(49,1),(105,1),(161,-1)]⟩),
  (scl [20,15], ⟨0, 0, [(15,-1),(20,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [52,32], ⟨0, 0, [(32,-1),(52,1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (scl [59,-71,34,17], ⟨71, 1, [(17,-1),(34,1),(59,1)]⟩),
  (scl [59,-61,42,20], ⟨61, 1, [(20,-1),(42,1),(59,1)]⟩),
  (scl [111,49,42,32,20,17], ⟨0, 0, [(32,1),(42,-1),(111,-1)]⟩),
  (scl [53,113,49,32,28,17], ⟨0, 0, [(17,-1),(32,1),(113,-1)]⟩),
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩),
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [71,106,49,44,32,28,17], ⟨0, 0, [(17,-2),(32,1),(106,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [71,107,49,44,32,28,20,17], ⟨0, 0, [(17,-1),(20,-1),(32,1),(107,1)]⟩),
  (scl [71,108,49,44,32,28,20,17], ⟨0, 0, [(20,-1),(32,1),(108,-1)]⟩),
  (scl [71,109,49,44,32,28,20,17], ⟨0, 0, [(20,-1),(32,1),(109,-1)]⟩),
  (scl [71,112,49,44,32,28,17], ⟨0, 0, [(17,-1),(32,1),(112,-1)]⟩),
  (scl [114,49,44,32,28,17], ⟨0, 0, [(28,-1),(49,1),(114,-1)]⟩),
  (scl [110,49,44,32,28,20,17], ⟨0, 0, [(20,-1),(32,1),(110,-1)]⟩),
  (scl [44,35,20], ⟨0, 0, [(20,1),(35,-1),(44,-1)]⟩),
  (scl [75,81,46], ⟨0, 0, [(46,1),(75,1),(81,-1)]⟩),
  (scl [73,46], ⟨0, 0, [(46,-1),(73,1)]⟩),
  (scl [105,50,28], ⟨0, 0, [(28,1),(50,1),(105,1)]⟩),
  (scl [61,49,44,28,14,-166], ⟨166, 1, [(14,2),(28,-1),(44,1),(49,1),(61,1)]⟩),
  (scl [49,44,37,14,-161], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [61,49,44,37,28,14,-165], ⟨165, 1, [(14,5),(28,-3),(37,-1),(44,2),(49,5),(61,3)]⟩),
  (scl [61,49,44,37,28,18,14,-167], ⟨167, 1, [(14,4),(18,3),(28,-3),(37,-2),(44,4),(49,4),(61,3)]⟩),
  (scl [61,104,18,14], ⟨0, 0, [(14,1),(18,-1),(61,1),(104,-1)]⟩),
  (scl [32,14], ⟨0, 0, [(14,-1),(32,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [41,14], ⟨0, 0, [(14,-1),(41,1)]⟩),
  (scl [46,14], ⟨0, 0, [(14,-1),(46,1)]⟩),
  (scl [37,28,17,13,-101], ⟨101, 1, [(13,1),(17,-1),(28,-1),(37,1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [59,44,37,28,13,-145], ⟨145, 1, [(13,5),(28,-2),(37,1),(44,1),(59,2)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [59,44,37,28,13,-143], ⟨143, 1, [(13,3),(28,-2),(37,1),(44,1),(59,2)]⟩),
  (scl [59,13,-142], ⟨142, 1, [(13,1),(59,1)]⟩),
  (scl [-8,44,28,13], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩),
  (scl [59,-70,17,13], ⟨70, 1, [(13,1),(17,-1),(59,1)]⟩),
  (scl [142,-59,13], ⟨59, 1, [(13,-1),(142,1)]⟩),
  (scl [76,56,44,37,13], ⟨0, 0, [(44,-1),(56,1),(76,-1)]⟩),
  (scl [58,49,17,13], ⟨0, 0, [(13,-1),(17,1),(49,1),(58,-1)]⟩),
  (scl [54,49,13], ⟨0, 0, [(13,-1),(49,1),(54,1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [4,13], ⟨0, 0, [(4,-1),(13,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [5,13], ⟨0, 0, [(5,-1),(13,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [142,39,13], ⟨0, 0, [(13,1),(39,1),(142,-1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [127,3,28], ⟨0, 0, [(3,-1),(28,-1),(127,1)]⟩),
  (scl [3,39,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(39,1)]⟩),
  (scl [60,3,37,28,17], ⟨0, 0, [(3,-1),(17,1),(37,-1),(60,1)]⟩),
  (scl [61,3,37,28,17,-182], ⟨182, 1, [(3,4),(17,3),(28,1),(37,2),(61,-1)]⟩),
  (scl [61,3,37,28,-161], ⟨161, 1, [(3,1),(28,1),(37,2),(61,-1)]⟩),
  (scl [61,3,37,28,-164], ⟨164, 1, [(3,4),(28,1),(37,2),(61,-1)]⟩),
  (scl [3,37,13,-183], ⟨183, 1, [(3,1),(13,1),(37,1)]⟩),
  (scl [3,37,-163], ⟨163, 1, [(3,1),(37,1)]⟩),
  (scl [61,3,37,28,-162], ⟨162, 1, [(3,2),(28,2),(37,1),(61,1)]⟩),
  (scl [61,3,42,37,28,-181], ⟨181, 1, [(3,5),(28,2),(37,4),(42,3),(61,-2)]⟩),
  (scl [17,6], ⟨0, 0, [(6,-1),(17,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [101,159,17,13,8,-158], ⟨158, 1, [(8,1),(13,1),(17,-1),(101,-1),(159,2)]⟩),
  (scl [159,2,-127], ⟨127, 1, [(2,-1),(159,1)]⟩),
  (scl [60,17,8,-159], ⟨159, 1, [(8,1),(17,1),(60,1)]⟩),
  (scl [157,13,-159], ⟨159, 1, [(13,-1),(157,1)]⟩),
  (scl [127,81,102], ⟨0, 0, [(81,1),(102,1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [70,-59,17,13], ⟨59, 1, [(13,-1),(17,1),(70,1)]⟩),
  (scl [-44,61,142,13], ⟨44, 1, [(13,-1),(61,-1),(142,1)]⟩),
  (scl [75,-61,42,13], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩),
  (scl [78,-61,17,13], ⟨61, 1, [(13,-1),(17,1),(78,1)]⟩),
  (scl [71,-70,37,17,13], ⟨70, 1, [(13,1),(17,-1),(37,1),(71,1)]⟩),
  (scl [62,-1,13], ⟨1, 1, [(13,1),(62,1)]⟩),
  (scl [158,141,-62,37,28,13], ⟨62, 2, [(13,-2),(28,2),(37,2),(141,-3),(158,1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [72,37,17,13,8,-157], ⟨157, 1, [(8,1),(13,1),(17,1),(37,1),(72,1)]⟩),
  (scl [67,141,-72,37,20,17,13], ⟨72, 1, [(13,1),(17,-1),(20,1),(37,1),(67,1),(141,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [76,68,141,37,13], ⟨0, 0, [(68,1),(76,-1)]⟩),
  (scl [76,57,13], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [63,141,37,17,-128], ⟨128, 1, [(17,1),(37,-1),(63,1),(141,1)]⟩),
  (scl [81,3,20,17,13], ⟨0, 0, [(3,-1),(13,1),(17,-1),(20,1),(81,1)]⟩),
  (scl [37,28,8,-141], ⟨141, 1, [(8,1),(28,1),(37,1)]⟩),
  (scl [142,47,37,13,8,-155], ⟨155, 1, [(8,1),(13,1),(37,1),(47,1),(142,1)]⟩),
  (scl [77,142,46,37,28,8], ⟨0, 0, [(46,1),(77,1),(142,-1)]⟩),
  (scl [142,46,37,13,8,-176], ⟨176, 1, [(8,1),(13,1),(37,1),(46,1),(142,1)]⟩),
  (scl [75,142,47], ⟨0, 0, [(47,1),(75,1),(142,-1)]⟩),
  (scl [13,6], ⟨0, 0, [(6,-1),(13,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [17,11], ⟨0, 0, [(11,-1),(17,1)]⟩),
  (scl [48,42,13], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  (scl [80,116,8], ⟨0, 0, [(8,-1),(80,1),(116,1)]⟩),
  (scl [80,117,8], ⟨0, 0, [(80,1),(117,-1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [79,104,28], ⟨0, 0, [(28,1),(79,1),(104,1)]⟩),
  (scl [79,102,141,28], ⟨0, 0, [(79,-1),(102,1)]⟩),
  (scl [79,103,141,28], ⟨0, 0, [(28,1),(79,1),(103,1),(141,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [74,80,17], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  (scl [20,8,-110], ⟨110, 1, [(8,1),(20,-1)]⟩),
  (scl [35,20,17,13,8,-25], ⟨25, 1, [(8,1),(13,-1),(17,1),(20,-1),(35,1)]⟩),
  (scl [105,35,28,13], ⟨0, 0, [(13,1),(28,-1),(35,-1),(105,-1)]⟩),
  (scl [127,103,20], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [128,-56,20,13], ⟨56, 1, [(13,-1),(20,-1),(128,1)]⟩),
  (scl [75,35,13], ⟨0, 0, [(13,1),(35,-1),(75,-1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [45,2,17,13,-157], ⟨157, 1, [(2,1),(13,1),(17,1),(45,1)]⟩),
  (scl [125,13,-21], ⟨21, 1, [(13,1),(125,-1)]⟩),
  (scl [80,28,13,123], ⟨0, 0, [(28,-1),(80,1),(123,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [81,142,37,17,13,-20], ⟨20, 1, [(13,-1),(17,1),(37,-1),(81,-1),(142,1)]⟩),
  (scl [36,25,8], ⟨0, 0, [(8,-1),(25,1),(36,1)]⟩),
  (scl [52,13], ⟨0, 0, [(13,-1),(52,1)]⟩),
  (scl [79,105,143,142], ⟨0, 0, [(79,2),(105,2),(142,1),(143,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [58,35,18], ⟨0, 0, [(18,1),(35,-1),(58,-1)]⟩),
  (scl [71,120,34,28,18,13,8,183], ⟨0, 0, [(13,1),(18,-1),(120,-1)]⟩),
  (scl [71,116,34,28,18,13,8,183], ⟨0, 0, [(8,2),(18,-1),(116,1),(183,-1)]⟩),
  (scl [72,105,34,28,18,13,8,183], ⟨0, 0, [(13,1),(18,1),(72,1),(105,1),(183,-1)]⟩),
  (scl [72,103,34,18,13,8,183], ⟨0, 0, [(13,-1),(18,-1),(103,-1),(183,1)]⟩),
  (scl [72,102,34,18,13,8,183], ⟨0, 0, [(18,-1),(72,1),(102,1)]⟩),
  (scl [72,104,34,28,18,13,8,183], ⟨0, 0, [(8,-1),(18,-1),(28,-1),(104,-1),(183,1)]⟩),
  (scl [70,116,34,28,18,13,8,183], ⟨0, 0, [(8,2),(18,-1),(116,1),(183,-1)]⟩),
  (scl [70,120,34,28,18,13,8,183], ⟨0, 0, [(13,1),(18,-1),(120,-1)]⟩),
  (scl [119,34,28,18], ⟨0, 0, [(18,-1),(34,1),(119,-1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [70,116,58,34,28,18,8], ⟨0, 0, [(18,-2),(34,1),(116,1)]⟩),
  (scl [70,58,117,34,28,18,8], ⟨0, 0, [(8,3),(18,-2),(28,1),(34,-1),(117,-2)]⟩),
  (scl [70,58,120,34,28,18,8], ⟨0, 0, [(8,1),(18,-2),(28,1),(34,1),(120,-2)]⟩),
  (scl [57,78,13], ⟨0, 0, [(57,1),(78,-1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [78,142,44,18], ⟨0, 0, [(18,-1),(44,-1),(78,-1),(142,1)]⟩),
  (scl [35,20,13,-127], ⟨127, 1, [(13,1),(20,1),(35,-1)]⟩),
  (scl [61,-74,50,17,13], ⟨74, 1, [(13,-1),(17,1),(50,1),(61,-1)]⟩),
  (scl [71,61,141,143,50,17,13,-175], ⟨175, 1, [(13,1),(17,2),(50,2),(61,-1),(71,1),(141,1),(143,1)]⟩),
  (scl [-55,18,13,8,183], ⟨55, 1, [(8,1),(13,1),(18,1),(183,-1)]⟩),
  (scl [117,55,34,8], ⟨0, 0, [(8,1),(55,-1),(117,-1)]⟩),
  (scl [110,55,-59,8], ⟨59, 1, [(8,1),(55,-1),(110,-1)]⟩),
  (scl [60,75,50,13], ⟨0, 0, [(13,-1),(50,1),(60,-1),(75,1)]⟩),
  (scl [81,142,50], ⟨0, 0, [(50,1),(81,1),(142,-1)]⟩),
  (scl [58,81,50,28,8], ⟨0, 0, [(8,-1),(50,1),(58,-1),(81,1)]⟩),
  (scl [28,20,13,8,-42], ⟨42, 1, [(8,-1),(13,1),(20,1),(28,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [70,80,126,34,28,20,13,8], ⟨0, 0, [(8,1),(13,-1),(28,1),(80,-1),(126,1)]⟩),
  (scl [70,80,121,34,28,20,13,8], ⟨0, 0, [(8,1),(20,-2),(80,-1),(121,1)]⟩),
  (scl [70,80,122,34,28,20,13,8], ⟨0, 0, [(20,-1),(34,1),(122,-1)]⟩),
  (scl [70,80,124,34,28,20,13,8], ⟨0, 0, [(8,1),(20,-1),(124,-1)]⟩),
  (scl [70,-51,142,28,20,13,8], ⟨51, 1, [(8,1),(13,-1),(20,-1),(28,1),(70,-1),(142,1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩),
  (scl [60,-2,45,8], ⟨2, 1, [(8,1),(45,-1),(60,1)]⟩),
  (scl [-8,42,28,20,13], ⟨8, 1, [(13,1),(20,1),(28,-1),(42,-1)]⟩),
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [48,45,20,14], ⟨0, 0, [(14,-1),(20,1),(45,-1),(48,1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [48,44,20,17], ⟨0, 0, [(17,-1),(20,1),(44,-1),(48,1)]⟩),
  (scl [61,81,20,14], ⟨0, 0, [(14,-1),(20,1),(61,-1),(81,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [-55,2,24,20], ⟨55, 1, [(2,-1),(20,1),(24,1)]⟩),
  (scl [48,2,20,-159], ⟨159, 1, [(2,1),(20,1),(48,1)]⟩),
  (scl [104,2,20], ⟨0, 0, [(2,1),(20,-1),(104,-1)]⟩),
  (scl [2,38,24], ⟨0, 0, [(2,-1),(24,1),(38,1)]⟩),
  (scl [68,2,20], ⟨0, 0, [(2,-1),(20,1),(68,1)]⟩),
  (scl [81,-71,20,17], ⟨71, 1, [(17,-1),(20,1),(81,1)]⟩),
  (scl [71,104,20,17], ⟨0, 0, [(17,1),(20,-1),(71,1),(104,-1)]⟩),
  (scl [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (scl [71,141,142,-54,33,17], ⟨54, 1, [(17,1),(33,1),(71,1),(141,1),(142,-2)]⟩),
  (scl [142,-70,17], ⟨70, 1, [(17,-1),(142,1)]⟩),
  (scl [71,-78,141,142,17], ⟨78, 1, [(17,-1),(71,-1),(141,-1),(142,2)]⟩),
  (scl [142,3,28], ⟨0, 0, [(3,-1),(28,-1),(142,1)]⟩),
  (scl [3,44,33], ⟨0, 0, [(3,-1),(33,1),(44,1)]⟩),
  (scl [3,45,28,17], ⟨0, 0, [(3,-1),(17,1),(28,-1),(45,1)]⟩),
  (scl [61,42,37,28,20,17,9,-182], ⟨182, 1, [(9,4),(17,3),(20,4),(28,1),(37,-2),(42,-4),(61,3)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [61,42,37,28,20,9,-164], ⟨164, 1, [(9,4),(20,4),(28,1),(37,-2),(42,-4),(61,3)]⟩),
  (scl [-61,3,42,37,20,9], ⟨61, 1, [(3,1),(9,-1),(20,-1),(37,1),(42,1)]⟩),
  (scl [142,20,9,-206], ⟨206, 1, [(9,1),(20,1),(142,1)]⟩),
  (scl [55,141,142,42,32], ⟨0, 0, [(32,3),(42,1),(55,-3),(141,2),(142,-3)]⟩),
  (scl [141,28,8,-37], ⟨37, 1, [(8,-1),(28,-1),(141,1)]⟩),
  (scl [115,-8,42,28,20,17], ⟨8, 1, [(17,1),(20,1),(28,-1),(42,-1),(115,1)]⟩),
  (scl [42,20,8,-24], ⟨24, 1, [(8,1),(20,-1),(42,1)]⟩),
  (scl [164,162,161,42,20,-9], ⟨9, 3, [(20,-3),(42,3),(161,1),(162,-1),(164,1)]⟩),
  (scl [85,142,-8,20,13], ⟨8, 1, [(13,1),(20,1),(85,1),(142,-1)]⟩),
  (scl [105,-85,142,17], ⟨85, 1, [(17,-1),(105,1),(142,1)]⟩),
  (scl [102,142,28,20], ⟨0, 0, [(20,-1),(102,1)]⟩),
  (scl [20,183,-206], ⟨206, 1, [(20,1),(183,1)]⟩),
  (scl [142,36,20], ⟨0, 0, [(20,1),(36,1),(142,-1)]⟩),
  (scl [44,36,20], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [4,45,28,17], ⟨0, 0, [(4,-1),(17,1),(28,-1),(45,1)]⟩),
  (scl [103,49,2,20], ⟨0, 0, [(2,1),(20,-1),(103,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [3,39,28,17], ⟨0, 0, [(3,-1),(17,1),(28,-1),(39,1)]⟩),
  (scl [3,43,28,20,9], ⟨0, 0, [(3,-1),(20,1),(28,-1),(43,1)]⟩),
  (scl [48,3,28,20], ⟨0, 0, [(3,-1),(20,1),(28,-1),(48,1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩),
  (scl [142,39,17], ⟨0, 0, [(17,1),(39,1),(142,-1)]⟩),
  (scl [63,142,17], ⟨0, 0, [(17,1),(63,1),(142,-1)]⟩),
  (scl [43,8,-26], ⟨26, 1, [(8,1),(43,-1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [61,78,17,9], ⟨0, 0, [(9,-1),(17,1),(61,-1),(78,1)]⟩),
  (scl [63,3,17], ⟨0, 0, [(3,-1),(17,1),(63,1)]⟩),
  (scl [78,2,17,8,-13], ⟨13, 1, [(2,-1),(8,1),(17,1),(78,1)]⟩),
  (scl [5,17], ⟨0, 0, [(5,-1),(17,1)]⟩),
  (scl [3,32], ⟨0, 0, [(3,-1),(32,1)]⟩),
  (scl [3,35,24,20], ⟨0, 0, [(3,-1),(20,1),(24,1),(35,-1)]⟩),
  (scl [3,38,24], ⟨0, 0, [(3,-1),(24,1),(38,1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [73,3,44,17,9], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [77,3,44,20,17,9,-181], ⟨181, 1, [(3,1),(9,2),(17,2),(20,3),(44,1),(77,2)]⟩),
  (scl [77,3,44,17,9,-162], ⟨162, 1, [(3,1),(9,-1),(17,2),(44,1),(77,2)]⟩),
  (scl [65,17], ⟨0, 0, [(17,-1),(65,1)]⟩),
  (scl [66,2,20,9], ⟨0, 0, [(2,1),(9,-1),(20,-1),(66,1)]⟩),
  (scl [78,-75,42,17], ⟨75, 1, [(17,1),(42,-1),(78,1)]⟩),
  (scl [78,2,17,-92], ⟨92, 1, [(2,1),(17,-1),(78,-1)]⟩),
  (scl [105,-78,2,20], ⟨78, 1, [(2,1),(20,-1),(105,-1)]⟩),
  (scl [20,6], ⟨0, 0, [(6,-1),(20,1)]⟩),
  (scl [63,3,14], ⟨0, 0, [(3,-1),(14,1),(63,1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [60,3,28,14], ⟨0, 0, [(3,-1),(14,1),(28,-1),(60,1)]⟩),
  (scl [67,142,20], ⟨0, 0, [(20,1),(67,1),(142,-1)]⟩),
  (scl [70,142,14], ⟨0, 0, [(14,-1),(70,-1),(142,1)]⟩),
  (scl [64,9], ⟨0, 0, [(9,-1),(64,1)]⟩),
  (scl [75,3,28,20], ⟨0, 0, [(3,-1),(20,1),(28,-1),(75,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [3,36,28,20], ⟨0, 0, [(3,-1),(20,1),(28,-1),(36,1)]⟩),
  (scl [78,3,14,-92], ⟨92, 1, [(3,1),(14,-1),(78,-1)]⟩),
  (scl [78,3,28,20,14,-42], ⟨42, 1, [(3,-1),(14,1),(20,1),(28,-1),(78,1)]⟩),
  (scl [49,34,9], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩),
  (scl [-44,78,3,25], ⟨44, 1, [(3,1),(25,-1),(78,-1)]⟩),
  (scl [-70,3,25], ⟨70, 1, [(3,1),(25,-1)]⟩),
  (scl [78,166,25,20,9,-181], ⟨181, 1, [(9,2),(20,3),(25,-1),(78,1),(166,2)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [34,10], ⟨0, 0, [(10,-1),(34,1)]⟩),
  (scl [5,10], ⟨0, 0, [(5,-1),(10,1)]⟩),
  (scl [49,28,14,8], ⟨0, 0, [(8,1),(14,-1),(28,1),(49,-1)]⟩),
  (scl [4,49,28,14], ⟨0, 0, [(4,-1),(14,1),(28,-1),(49,1)]⟩),
  (scl [4,49,25], ⟨0, 0, [(4,-1),(25,1),(49,1)]⟩),
  (scl [25,24], ⟨0, 0, [(24,1),(25,-1)]⟩),
  (scl [70,78,35,20], ⟨0, 0, [(20,1),(35,-1),(70,-1),(78,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [142,-75,20], ⟨75, 1, [(20,-1),(142,1)]⟩),
  (scl [78,142,42,20,14], ⟨0, 0, [(14,-1),(20,-1),(42,1),(78,-1),(142,1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [141,144,40,20,-175], ⟨175, 1, [(20,2),(40,2),(141,1),(144,2)]⟩),
  (scl [141,144,49,40,-176], ⟨176, 1, [(40,1),(49,-1),(141,1),(144,1)]⟩),
  (scl [141,144,40,-177], ⟨177, 1, [(40,2),(141,1),(144,2)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [81,49,20,-142], ⟨142, 1, [(20,1),(49,1),(81,1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [40,35,20], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [65,142,49,44], ⟨0, 0, [(44,1),(49,1),(65,1),(142,-1)]⟩),
  (scl [72,144,142,49,44,20,123], ⟨0, 0, [(20,-1),(72,1),(123,-1),(142,-1),(144,1)]⟩),
  (scl [72,126,142,49,44,20], ⟨0, 0, [(20,1),(72,1),(126,1),(142,-1)]⟩),
  (scl [72,124,144,142,49,44,20], ⟨0, 0, [(20,-1),(124,-1),(142,-1),(144,1)]⟩),
  (scl [72,121,144,142,49,44,20], ⟨0, 0, [(20,-1),(72,2),(121,1),(142,-2),(144,1)]⟩),
  (scl [144,44,2,-13], ⟨13, 1, [(2,-1),(44,-1),(144,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [127,25,8,-17], ⟨17, 1, [(8,-1),(25,1),(127,1)]⟩),
  (scl [122,2,20], ⟨0, 0, [(2,1),(20,-1),(122,-1)]⟩),
  (scl [36,25,9], ⟨0, 0, [(9,-1),(25,1),(36,1)]⟩),
  (scl [-60,2,25], ⟨60, 1, [(2,1),(25,-1)]⟩),
  (scl [-71,3,9], ⟨71, 1, [(3,1),(9,-1)]⟩),
  (scl [3,45,28,14], ⟨0, 0, [(3,-1),(14,1),(28,-1),(45,1)]⟩),
  (scl [163,48,20], ⟨0, 0, [(20,1),(48,1),(163,-1)]⟩),
  (scl [48,20,190], ⟨0, 0, [(20,1),(48,1),(190,-1)]⟩),
  (scl [161,3,-164], ⟨164, 1, [(3,3),(161,1)]⟩),
  (scl [163,161,25,14,-162], ⟨162, 1, [(14,3),(25,-3),(161,-1),(163,3)]⟩),
  (scl [28,14,-25], ⟨25, 1, [(14,1),(28,-1)]⟩),
  (scl [161,-55,25,20,14,9,181], ⟨55, 3, [(9,6),(14,3),(20,6),(25,-3),(161,-1),(181,-1)]⟩),
  (scl [-3,55,37,20,9], ⟨3, 1, [(9,1),(20,1),(37,-1),(55,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [142,190], ⟨0, 0, [(142,1),(190,-1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [80,122,9], ⟨0, 0, [(80,1),(122,-1)]⟩),
  (scl [80,121,9], ⟨0, 0, [(9,-1),(80,1),(121,1)]⟩),
  (scl [80,20,9,-166], ⟨166, 1, [(9,1),(20,1),(80,1)]⟩),
  (scl [4,48,41], ⟨0, 0, [(4,-1),(41,1),(48,1)]⟩),
  (scl [4,80,49,37,28,20,10,190], ⟨0, 0, [(4,-1),(20,1),(28,-1),(37,-1),(49,1),(80,1)]⟩),
  (scl [48,45,37,28,20,10], ⟨0, 0, [(10,-1),(20,1),(28,-1),(37,-1),(48,2)]⟩),
  (scl [4,48,35,28,20], ⟨0, 0, [(4,-1),(20,1),(28,-1),(48,1)]⟩),
  (scl [3,45,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(45,1)]⟩),
  (scl [78,2,13,8,-17], ⟨17, 1, [(2,1),(8,-1),(13,1),(78,-1)]⟩),
  (scl [100,2,18], ⟨0, 0, [(2,1),(18,-1),(100,-1)]⟩),
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [74,81,34,13], ⟨0, 0, [(34,-1),(74,1),(81,1)]⟩),
  (scl [74,68,13,8], ⟨0, 0, [(8,-1),(68,1),(74,1)]⟩),
  (scl [13,11], ⟨0, 0, [(11,-1),(13,1)]⟩),
  (scl [75,47,2], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  (scl [73,35,13], ⟨0, 0, [(35,-1),(73,1)]⟩),
  (scl [77,35,13], ⟨0, 0, [(13,1),(35,-1),(77,-1)]⟩),
  (scl [74,141,142,2,13,-175], ⟨175, 1, [(2,2),(13,2),(74,2),(141,1),(142,2)]⟩),
  (scl [75,142,2,-97], ⟨97, 1, [(2,1),(75,1),(142,-1)]⟩),
  (scl [141,2,34,-146], ⟨146, 1, [(2,1),(34,1),(141,1)]⟩),
  (scl [75,141,142,2,13,-147], ⟨147, 1, [(2,2),(13,2),(75,-2),(141,1),(142,2)]⟩),
  (scl [72,75,105,144,142,2,34,13], ⟨0, 0, [(2,-1),(72,1),(75,-1),(105,1),(142,1)]⟩),
  (scl [72,75,103,144,142,2,34,13], ⟨0, 0, [(75,1),(103,-1)]⟩),
  (scl [72,75,104,144,142,2,34,13], ⟨0, 0, [(13,-1),(34,1),(75,1),(104,-1)]⟩),
  (scl [73,155,141,142,2,13], ⟨0, 0, [(13,1),(73,1),(142,2),(155,-1)]⟩),
  (scl [77,144,142,2,13,-41], ⟨41, 1, [(2,1),(13,1),(77,-1),(142,1),(144,-1)]⟩),
  (scl [147,141,142,50,46,28,13], ⟨0, 0, [(13,2),(46,2),(50,2),(141,1),(147,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [76,141,142,50,46], ⟨0, 0, [(46,1),(50,1),(76,1),(141,-1),(142,-1)]⟩),
  (scl [76,142,50,49], ⟨0, 0, [(50,1),(76,1),(142,-1)]⟩),
  (scl [71,81,50,44], ⟨0, 0, [(44,1),(50,1),(71,-1),(81,1)]⟩),
  (scl [70,81,50,49,44], ⟨0, 0, [(44,1),(49,1),(50,1),(70,-1),(81,1)]⟩),
  (scl [70,142,34,28,8,-141], ⟨141, 1, [(8,1),(28,1),(34,-1),(70,-1),(142,1)]⟩),
  (scl [70,142,8,-146], ⟨146, 1, [(8,1),(70,-1),(142,2)]⟩),
  (scl [75,66,13], ⟨0, 0, [(13,-1),(66,1),(75,1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [79,141,2,37,17,8,-201], ⟨201, 1, [(2,2),(8,-1),(17,1),(37,-2),(79,1),(141,2)]⟩),
  (scl [121,104,141,13], ⟨0, 0, [(104,1),(121,1),(141,-1)]⟩),
  (scl [102,119,141,2,8], ⟨0, 0, [(8,-1),(102,1),(119,1)]⟩),
  (scl [117,102,141,37], ⟨0, 0, [(37,1),(102,1),(117,1),(141,-1)]⟩),
  (scl [116,102,141,37], ⟨0, 0, [(102,-1),(116,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [102,118,37], ⟨0, 0, [(37,1),(102,1),(118,1)]⟩),
  (scl [102,120,2,37], ⟨0, 0, [(2,-1),(37,1),(102,1),(120,1)]⟩),
  (scl [85,-81,37,17,8], ⟨81, 1, [(8,-1),(17,1),(37,-1),(85,1)]⟩),
  (scl [126,104,141,2,37,13], ⟨0, 0, [(2,1),(13,-1),(104,-1),(126,1)]⟩),
  (scl [124,104,141,2,37,13,8], ⟨0, 0, [(2,-1),(13,1),(104,1),(124,-1)]⟩),
  (scl [104,13,123], ⟨0, 0, [(104,1),(123,-1)]⟩),
  (scl [104,122,141,13], ⟨0, 0, [(104,1),(122,-1)]⟩),
  (scl [103,141,2,37,17,-175], ⟨175, 1, [(2,4),(17,2),(37,-2),(103,-2),(141,3)]⟩),
  (scl [102,2,18], ⟨0, 0, [(2,1),(18,-2),(102,1)]⟩),
  (scl [103,44,2,34,18,13], ⟨0, 0, [(2,1),(18,-1),(103,-1)]⟩),
  (scl [117,2,34,18], ⟨0, 0, [(2,1),(18,-2),(34,1),(117,-1)]⟩),
  (scl [116,2,18,13], ⟨0, 0, [(18,-1),(116,1)]⟩),
  (scl [105,118,142,44,2,34,18,13], ⟨0, 0, [(2,1),(13,1),(18,-2),(118,-1)]⟩),
  (scl [104,44,2,34,18,13], ⟨0, 0, [(2,1),(18,-1),(104,-1)]⟩),
  (scl [105,120,142,44,2,34,18,13], ⟨0, 0, [(13,1),(18,-1),(120,-1)]⟩),
  (scl [55,163,50,34], ⟨0, 0, [(34,1),(50,1),(55,-1),(163,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [161,34,185,-207], ⟨207, 1, [(34,3),(161,1),(185,1)]⟩),
  (scl [126,81,142,44,35,17,13], ⟨0, 0, [(17,1),(35,-1),(44,-1),(126,-1)]⟩),
  (scl [79,142,44,35,17,13], ⟨0, 0, [(35,-1),(79,1)]⟩),
  (scl [103,144,143,18,13], ⟨0, 0, [(18,-3),(103,-3),(143,1)]⟩),
  (scl [102,146,142,35], ⟨0, 0, [(35,-1),(102,1)]⟩),
  (scl [104,146,142,35], ⟨0, 0, [(35,-1),(104,-1),(142,-2),(146,1)]⟩),
  (scl [103,146,142,35], ⟨0, 0, [(35,-3),(103,-2),(142,-3),(146,2)]⟩),
  (scl [81,146,142,2,35,13,123], ⟨0, 0, [(81,1),(123,-1)]⟩),
  (scl [122,81,146,142,2,35,13], ⟨0, 0, [(2,1),(13,4),(35,-3),(122,-1),(142,-2)]⟩),
  (scl [124,81,146,142,2,35,13], ⟨0, 0, [(2,-1),(13,1),(81,1),(124,-1)]⟩),
  (scl [121,81,146,142,2,35,13], ⟨0, 0, [(2,1),(13,5),(35,-4),(121,1),(142,-3)]⟩),
  (scl [81,85,146,144,142,47,44,13], ⟨0, 0, [(13,1),(47,1),(85,1),(144,-1)]⟩),
  (scl [81,102,146,144,142,47,44,13], ⟨0, 0, [(13,1),(47,1),(81,2),(102,1),(146,-1)]⟩),
  (scl [81,103,146,144,142,47,44,13], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [104,81,146,144,142,47,44,13], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [78,104,142,45,37,28,18,13], ⟨0, 0, [(13,1),(18,-1),(28,-1),(37,1),(104,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [92,45,28], ⟨0, 0, [(28,-1),(45,1),(92,-1)]⟩),
  (scl [92,38,28], ⟨0, 0, [(28,-1),(38,1),(92,-1)]⟩),
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [67,42,2], ⟨0, 0, [(2,-1),(42,1),(67,1)]⟩),
  (scl [61,142,2,-144], ⟨144, 1, [(2,1),(61,-1),(142,1)]⟩),
  (scl [61,142,41,2,37,-156], ⟨156, 1, [(2,2),(37,1),(41,2),(61,-3),(142,3)]⟩),
  (scl [61,142,2,37,-143], ⟨143, 1, [(2,2),(37,1),(61,-1),(142,1)]⟩),
  (scl [4,40,28], ⟨0, 0, [(4,-1),(40,1)]⟩),
  (scl [3,44,24], ⟨0, 0, [(3,-1),(24,1),(44,1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [2,39,24], ⟨0, 0, [(2,-1),(24,1),(39,1)]⟩),
  (scl [40,10], ⟨0, 0, [(10,-1),(40,1)]⟩),
  (scl [32,28,10], ⟨0, 0, [(10,-1),(32,1)]⟩),
  (scl [33,10], ⟨0, 0, [(10,-1),(33,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [81,103,141,28], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [81,102,141,28], ⟨0, 0, [(81,1),(102,1),(141,-1)]⟩),
  (scl [104,81,141,28], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [66,48,17], ⟨0, 0, [(17,-1),(48,1),(66,1)]⟩),
  (scl [4,33], ⟨0, 0, [(4,-1),(33,1)]⟩),
  (scl [61,45,2,34], ⟨0, 0, [(2,-1),(34,1),(45,1),(61,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [69,2,9], ⟨0, 0, [(2,1),(9,-1),(69,-1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩),
  (scl [44,28,8,-13], ⟨13, 1, [(8,1),(28,1),(44,-1)]⟩),
  (scl [70,54,-12], ⟨12, 1, [(54,1),(70,1)]⟩),
  (scl [68,142,47], ⟨0, 0, [(47,1),(68,1),(142,-1)]⟩),
  (scl [67,47,2], ⟨0, 0, [(2,-1),(47,1),(67,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [75,3,28,15], ⟨0, 0, [(3,1),(15,-1),(28,1),(75,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [15,6], ⟨0, 0, [(6,-1),(15,1)]⟩),
  (scl [15,11], ⟨0, 0, [(11,-1),(15,1)]⟩),
  (scl [50,15], ⟨0, 0, [(15,-1),(50,1)]⟩),
  (scl [46,10], ⟨0, 0, [(10,-1),(46,1)]⟩),
  (scl [46,15], ⟨0, 0, [(15,-1),(46,1)]⟩),
  (scl [47,15], ⟨0, 0, [(15,-1),(47,1)]⟩),
  (scl [78,3,10], ⟨0, 0, [(3,1),(10,-1),(78,-1)]⟩),
  (scl [4,65,49,37,28,10], ⟨0, 0, [(4,-1),(49,1),(65,1)]⟩),
  (scl [72,4,10], ⟨0, 0, [(4,-1),(10,1),(72,1)]⟩),
  (scl [49,36,28,15,10], ⟨0, 0, [(10,-1),(15,1),(28,-1),(36,1)]⟩),
  (scl [74,49,2,15,10], ⟨0, 0, [(15,-1),(74,1)]⟩),
  (scl [78,2,10], ⟨0, 0, [(2,1),(10,-1),(78,-1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [75,50,3,25,9], ⟨0, 0, [(3,-1),(50,1),(75,1)]⟩),
  (scl [74,81,25,9], ⟨0, 0, [(25,-1),(74,1),(81,1)]⟩),
  (scl [49,28,9,-14], ⟨14, 1, [(9,1),(28,1),(49,-1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [75,36], ⟨0, 0, [(36,1),(75,-1)]⟩),
  (scl [4,32], ⟨0, 0, [(4,-1),(32,1)]⟩),
  (scl [92,142,2,37,183,-184], ⟨184, 1, [(2,-1),(37,-1),(92,2),(142,2),(183,2)]⟩),
  (scl [-44,61,163,9], ⟨44, 1, [(9,-1),(61,-1),(163,1)]⟩),
  (scl [61,102,25,18], ⟨0, 0, [(18,-1),(102,1)]⟩),
  (scl [79,3,18,14], ⟨0, 0, [(18,-1),(79,1)]⟩),
  (scl [79,2,18,14,9], ⟨0, 0, [(18,-1),(79,1)]⟩),
  (scl [48,39,18,14], ⟨0, 0, [(14,1),(18,-1),(39,1),(48,-1)]⟩),
  (scl [48,2,18,183], ⟨0, 0, [(2,1),(18,1),(48,1),(183,-1)]⟩),
  (scl [80,38,18,14], ⟨0, 0, [(14,1),(18,-1),(38,1),(80,-1)]⟩),
  (scl [61,105,3,38,25,18,14,9], ⟨0, 0, [(18,-1),(25,1),(38,1),(105,-1)]⟩),
  (scl [61,103,38,18,14,9], ⟨0, 0, [(9,1),(18,-1),(38,1),(103,-1)]⟩),
  (scl [75,80,25,9], ⟨0, 0, [(75,1),(80,-1)]⟩),
  (scl [166,3,14,-37], ⟨37, 1, [(3,-1),(14,-1),(166,1)]⟩),
  (scl [3,35,18,14,-166], ⟨166, 1, [(3,1),(14,1),(18,1),(35,-1)]⟩),
  (scl [48,3,18,9,-142], ⟨142, 1, [(3,1),(9,-1),(18,1),(48,1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [59,-2,44,8], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  (scl [-61,44,2,24], ⟨61, 1, [(2,1),(24,-1),(44,-1)]⟩),
  (scl [58,141,142,32], ⟨0, 0, [(32,1),(58,1),(142,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [40,34], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [48,42,14], ⟨0, 0, [(14,-1),(42,1),(48,1)]⟩),
  (scl [4,48,28,18], ⟨0, 0, [(4,-1),(18,1),(28,-1),(48,1)]⟩),
  (scl [48,28,18,10], ⟨0, 0, [(10,-1),(18,1),(28,-1),(48,1)]⟩),
  (scl [102,49,3,44,28,18,10], ⟨0, 0, [(3,1),(10,-1),(18,-1),(102,1)]⟩),
  (scl [105,49,44,35,28,18,10], ⟨0, 0, [(10,-1),(18,1),(105,1)]⟩),
  (scl [103,49,3,44,35,28,18,10], ⟨0, 0, [(3,1),(35,-1),(103,-1)]⟩),
  (scl [104,49,3,44,35,28,18,10], ⟨0, 0, [(3,1),(35,-1),(44,-1),(104,-1)]⟩),
  (scl [49,44,36,28,18,10], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [4,49,35,28,18,10,190,-192], ⟨192, 1, [(4,1),(10,1),(18,1),(28,1),(35,-1),(49,-1),(190,1)]⟩),
  (scl [4,49,35,28,18,10,190,-191], ⟨191, 1, [(4,3),(10,1),(18,1),(28,1),(35,-1),(49,1),(190,1)]⟩),
  (scl [4,49,35,28,18,10,190,-188], ⟨188, 1, [(4,1),(10,-1),(18,1),(28,1),(35,-1),(49,-1),(190,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [4,49,35,28,18,10,190,-187], ⟨187, 1, [(4,-1),(10,1),(18,1),(28,1),(35,-1),(49,1),(190,1)]⟩),
  (scl [4,49,35,28,18,10,190,-189], ⟨189, 1, [(4,1),(10,-1),(18,3),(28,-1),(35,-3),(49,-1),(190,3)]⟩),
  (scl [75,4,28,18], ⟨0, 0, [(4,-1),(18,1),(28,-1),(75,1)]⟩),
  (scl [37,18,-35], ⟨35, 1, [(18,1),(37,-1)]⟩),
  (scl [4,49,37,28,10,190,-188], ⟨188, 1, [(4,1),(10,-1),(28,1),(37,1),(49,-1),(190,1)]⟩),
  (scl [35,15], ⟨0, 0, [(15,-1),(35,1)]⟩),
  (scl [42,15], ⟨0, 0, [(15,-1),(42,1)]⟩),
  (scl [68,50,10,187,190], ⟨0, 0, [(50,1),(68,1),(190,-1)]⟩),
  (scl [66,50,10,187,190], ⟨0, 0, [(10,3),(50,4),(66,-4),(187,1),(190,-4)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [74,163,50,49,3,44,28,10], ⟨0, 0, [(10,-1),(44,-1),(50,-1),(74,1),(163,1)]⟩),
  (scl [75,163,50,49,3,44,28,10], ⟨0, 0, [(3,-1),(50,1),(75,1)]⟩),
  (scl [49,44,37,28,10,-187], ⟨187, 1, [(10,1),(28,1),(37,1),(44,1),(49,1)]⟩),
  (scl [10,6], ⟨0, 0, [(6,-1),(10,1)]⟩),
  (scl [48,28,15,10], ⟨0, 0, [(10,-1),(15,1),(28,-1),(48,1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [61,37,10,187,-192], ⟨192, 1, [(10,2),(37,-2),(61,2),(187,1)]⟩),
  (scl [61,37,28,15,187,-193], ⟨193, 1, [(15,4),(28,-4),(37,-4),(61,4),(187,3)]⟩),
  (scl [61,37,28,187,-189], ⟨189, 1, [(28,-4),(37,-4),(61,4),(187,3)]⟩),
  (scl [44,28,-92], ⟨92, 1, [(28,-1),(44,1)]⟩),
  (scl [61,37,28,187,-190], ⟨190, 1, [(28,-1),(37,-2),(61,1),(187,1)]⟩),
  (scl [61,44,37,28,187,-191], ⟨191, 1, [(28,-4),(37,-8),(44,-4),(61,4),(187,5)]⟩),
  (scl [78,-61,44,37,28,10,187], ⟨61, 1, [(10,1),(28,1),(37,2),(44,1),(78,1),(187,-1)]⟩),
  (scl [163,44,35,28,18,9,-167], ⟨167, 1, [(9,1),(18,1),(28,1),(35,2),(44,1),(163,3)]⟩),
  (scl [163,44,35,28,18,9,-165], ⟨165, 1, [(9,2),(18,-1),(28,2),(35,1),(44,-1),(163,3)]⟩),
  (scl [125,58,3,44,28,18,14,9], ⟨0, 0, [(14,1),(18,-1),(125,-1)]⟩),
  (scl [58,3,44,28,18,14,9,123], ⟨0, 0, [(3,1),(18,-1),(123,-1)]⟩),
  (scl [125,55,3,44,28,18,14,9], ⟨0, 0, [(9,1),(18,-1),(28,1),(44,-1),(125,-1)]⟩),
  (scl [55,3,44,28,18,14,9,123], ⟨0, 0, [(14,1),(18,-1),(123,-1)]⟩),
  (scl [142,44,35,28,18,14,9,-182], ⟨182, 1, [(9,1),(14,3),(18,1),(28,-2),(35,-1),(44,1),(142,3)]⟩),
  (scl [80,142,-21], ⟨21, 1, [(80,-1),(142,1)]⟩),
  (scl [75,144,142,42,33,28], ⟨0, 0, [(33,1),(42,-1),(75,-1),(142,2),(144,-1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [75,142,42,38], ⟨0, 0, [(38,1),(42,1),(75,1),(142,-1)]⟩),
  (scl [105,144,48,2,38,25,18], ⟨0, 0, [(18,-1),(25,1),(38,1),(105,-1)]⟩),
  (scl [104,144,142,48,2,38,25,18], ⟨0, 0, [(25,1),(38,1),(48,1),(104,-1),(142,-1)]⟩),
  (scl [56,68,48,38,25,18,14,8], ⟨0, 0, [(38,1),(56,-1),(68,1)]⟩),
  (scl [71,56,48,38,25,18,14,8], ⟨0, 0, [(48,-1),(56,1),(71,-1)]⟩),
  (scl [58,48,38,25,18,14,8], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [52,48,38,25,18,14,8], ⟨0, 0, [(38,1),(52,1)]⟩),
  (scl [63,78,48,38,25,18,14,8], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [71,57,48,25,14,8], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [62,68,48,38,25,18,14,8], ⟨0, 0, [(14,-1),(18,1),(62,-1),(68,1)]⟩),
  (scl [55,48,38,25,18,14,8], ⟨0, 0, [(18,-1),(38,1),(55,1)]⟩),
  (scl [142,48,38,25,18,14,8,-207], ⟨207, 1, [(8,1),(14,1),(18,1),(25,2),(38,1),(48,1),(142,3)]⟩),
  (scl [142,48,38,25,18,14,8,-210], ⟨210, 1, [(8,1),(14,-2),(18,1),(25,2),(38,1),(48,1),(142,3)]⟩),
  (scl [142,18,8,-206], ⟨206, 1, [(8,1),(18,1),(142,1)]⟩),
  (scl [142,48,38,25,18,14,8,-208], ⟨208, 1, [(8,2),(14,-1),(18,2),(25,1),(38,-1),(48,2),(142,3)]⟩),
  (scl [48,38,25,18,14,8,-186], ⟨186, 1, [(8,1),(14,1),(18,1),(25,-1),(38,1),(48,1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [48,35,14], ⟨0, 0, [(14,-1),(35,1),(48,1)]⟩),
  (scl [161,48,44,184,207], ⟨0, 0, [(44,3),(48,6),(161,-3),(184,-1),(207,1)]⟩),
  (scl [45,28,17,9], ⟨0, 0, [(9,-1),(17,1),(28,-1),(45,1)]⟩),
  (scl [85,142,47,28,183,184], ⟨0, 0, [(28,1),(47,1),(85,1),(142,-1)]⟩),
  (scl [104,161,142,47,28,17,183,184], ⟨0, 0, [(17,1),(28,-2),(47,-1),(104,-1),(142,2),(183,-1)]⟩),
  (scl [165,161,47,-206], ⟨206, 3, [(47,3),(161,1),(165,1)]⟩),
  (scl [105,78,142,48,28,14,206], ⟨0, 0, [(28,-1),(48,1),(105,-1)]⟩),
  (scl [9,6], ⟨0, 0, [(6,-1),(9,1)]⟩),
  (scl [81,103,161,28], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [104,81,161,28], ⟨0, 0, [(81,1),(104,-1)]⟩),
  (scl [81,102,161,28], ⟨0, 0, [(81,1),(102,1),(161,-1)]⟩),
  (scl [81,166,162,161,-75,9], ⟨75, 3, [(9,3),(81,3),(161,1),(162,1),(166,-3)]⟩),
  (scl [80,166,9,-20], ⟨20, 1, [(9,-1),(80,-1),(166,1)]⟩),
  (scl [75,162,161,28,9,-35], ⟨35, 3, [(9,3),(28,3),(75,-3),(161,-2),(162,1)]⟩),
  (scl [79,105,162,161,28], ⟨0, 0, [(28,1),(79,1),(105,1),(161,-1)]⟩),
  (scl [79,103,161,28], ⟨0, 0, [(28,1),(79,1),(103,1),(161,-1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [79,102,161,28], ⟨0, 0, [(79,-1),(102,1)]⟩),
  (scl [75,105,161,142,28,9,182], ⟨0, 0, [(9,3),(28,3),(75,-6),(105,6),(142,12),(161,-1),(182,-2)]⟩),
  (scl [79,35,14], ⟨0, 0, [(35,-1),(79,1)]⟩),
  (scl [80,35,14], ⟨0, 0, [(14,1),(35,-1),(80,-1)]⟩),
  (scl [117,3,35,14], ⟨0, 0, [(3,1),(35,-1),(117,-1)]⟩),
  (scl [116,3,35,14], ⟨0, 0, [(35,-1),(116,1)]⟩),
  (scl [58,118,3,44,35,28,14,9], ⟨0, 0, [(3,1),(35,-1),(58,-1),(118,-1)]⟩),
  (scl [58,119,3,35,28,14], ⟨0, 0, [(14,1),(35,-1),(58,-1),(119,-1)]⟩),
  (scl [58,120,3,44,35,28,14,9], ⟨0, 0, [(3,1),(28,1),(35,-1),(44,-1),(58,-1),(120,-1)]⟩),
  (scl [161,3,44,35,28,9,-167], ⟨167, 1, [(3,3),(9,-3),(28,-3),(35,3),(44,-3),(161,4)]⟩),
  (scl [75,105,163,3,42,28,14,9], ⟨0, 0, [(14,-1),(28,1),(42,1),(105,1)]⟩),
  (scl [75,103,163,3,42,28,14,9], ⟨0, 0, [(75,1),(103,-1)]⟩),
  (scl [75,104,163,3,42,28,14,9], ⟨0, 0, [(28,-1),(75,1),(104,-1)]⟩),
  (scl [75,102,163,3,42,28,14,9], ⟨0, 0, [(3,-1),(75,1),(102,1)]⟩),
  (scl [75,3,42,38,28], ⟨0, 0, [(3,-1),(28,-1),(38,1),(42,1),(75,1)]⟩),
  (scl [68,142,42,38,28,9], ⟨0, 0, [(42,1),(68,1),(142,-1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [75,103,142,42,37,28,14,9], ⟨0, 0, [(75,1),(103,-1)]⟩),
  (scl [75,104,142,42,37,28,14,9], ⟨0, 0, [(28,-1),(75,1),(104,-1)]⟩),
  (scl [75,105,142,42,37,28,14,9], ⟨0, 0, [(14,-1),(28,1),(37,-1),(75,-1),(105,1),(142,1)]⟩),
  (scl [73,142,15], ⟨0, 0, [(15,-2),(73,1),(142,1)]⟩),
  (scl [41,15], ⟨0, 0, [(15,-1),(41,1)]⟩),
  (scl [78,161,28,15,183], ⟨0, 0, [(15,-4),(28,3),(78,-3),(161,-2),(183,3)]⟩),
  (scl [71,81,144,142,47,28,14], ⟨0, 0, [(14,-1),(47,1),(71,-1),(81,1)]⟩),
  (scl [105,67,78,144,142,48,28,14], ⟨0, 0, [(28,-1),(48,1),(105,-1)]⟩),
  (scl [67,78,104,144,142,48,28,14], ⟨0, 0, [(28,-1),(48,1),(104,-1)]⟩),
  (scl [67,78,102,144,142,48,28,14], ⟨0, 0, [(48,1),(102,1),(142,-1)]⟩),
  (scl [78,103,142,48,28], ⟨0, 0, [(28,-1),(48,2),(103,-1)]⟩),
  (scl [71,104,144,142,48,38,28,14], ⟨0, 0, [(28,-1),(48,1),(104,-1)]⟩),
  (scl [71,102,144,142,48,38,28,14], ⟨0, 0, [(28,-1),(48,3),(102,1),(142,-1)]⟩),
  (scl [71,105,144,48,38,28,14], ⟨0, 0, [(28,-1),(48,1),(105,-1)]⟩),
  (scl [66,144,142,48,38,28], ⟨0, 0, [(38,1),(48,1),(66,1),(142,-1)]⟩),
  (scl [73,3,45,9], ⟨0, 0, [(9,-1),(45,1),(73,1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  (scl [73,163,161,48,28], ⟨0, 0, [(28,1),(48,5),(73,1),(161,-2),(163,1)]⟩),
  (scl [34,15], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [78,102,163,3,45,28,15,9], ⟨0, 0, [(9,1),(15,-1),(28,-1),(45,3),(102,1),(163,-1)]⟩),
  (scl [78,104,163,3,45,28,15,9], ⟨0, 0, [(3,1),(15,-1),(104,-1)]⟩),
  (scl [105,78,163,3,45,28,15,9], ⟨0, 0, [(9,1),(15,-1),(105,-1)]⟩),
  (scl [78,103,163,3,45,28,15,9], ⟨0, 0, [(15,-1),(103,-1),(163,1)]⟩),
  (scl [104,3,45,38,28,15,9], ⟨0, 0, [(3,1),(15,-1),(104,-1)]⟩),
  (scl [105,78,3,45,38,28,15,9], ⟨0, 0, [(9,1),(15,-1),(105,-1)]⟩),
  (scl [146,142,8,-17], ⟨17, 1, [(8,-1),(142,-1),(146,1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [-78,3,44,28,14], ⟨78, 1, [(3,1),(14,-1),(28,1),(44,-1)]⟩),
  (scl [71,163,44,28,9,-165], ⟨165, 1, [(9,3),(28,2),(44,-1),(71,1),(163,2)]⟩),
  (scl [110,163,-71,35,9], ⟨71, 1, [(9,-2),(35,1),(110,1),(163,1)]⟩),
  (scl [52,44,28,9], ⟨0, 0, [(9,-1),(52,1)]⟩),
  (scl [104,162,161,50,28], ⟨0, 0, [(28,3),(50,3),(104,3),(161,-1),(162,-1)]⟩),
  (scl [102,162,50,28], ⟨0, 0, [(50,-1),(102,1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  (scl [103,162,50,28], ⟨0, 0, [(28,2),(50,2),(103,2),(162,-1)]⟩),
  (scl [50,28,11], ⟨0, 0, [(11,-1),(50,1)]⟩),
  (scl [4,49,28,17], ⟨0, 0, [(4,-1),(17,1),(28,-1),(49,1)]⟩),
  (scl [3,35,18,-163], ⟨163, 1, [(3,1),(18,1),(35,-1)]⟩),
  (scl [28,15,-26], ⟨26, 1, [(15,1),(28,-1)]⟩),
  (scl [71,142,49,14], ⟨0, 0, [(14,-1),(49,-1),(71,-1),(142,1)]⟩),
  (scl [71,3,-9], ⟨9, 1, [(3,1),(71,-1)]⟩),
  (scl [14,6], ⟨0, 0, [(6,-1),(14,1)]⟩),
  (scl [33,15], ⟨0, 0, [(15,-1),(33,1)]⟩),
  (scl [4,48,26], ⟨0, 0, [(4,-1),(26,1),(48,1)]⟩),
  (scl [48,25,9], ⟨0, 0, [(9,-1),(25,1),(48,1)]⟩),
  (scl [102,48,3,45,38], ⟨0, 0, [(3,-1),(48,1),(102,1)]⟩),
  (scl [103,48,3,45,38], ⟨0, 0, [(48,1),(103,-1)]⟩),
  (scl [49,48], ⟨0, 0, [(48,1),(49,-1)]⟩),
  (scl [68,48,2,38,8], ⟨0, 0, [(2,-1),(8,1),(38,1),(48,-1),(68,1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  (scl [103,2,25,18,8], ⟨0, 0, [(2,1),(8,1),(18,-1),(25,-1),(103,-1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [48,35,9], ⟨0, 0, [(9,-1),(35,1),(48,1)]⟩),
  (scl [-56,2,26], ⟨56, 1, [(2,1),(26,-1)]⟩),
  (scl [45,2,14,-144], ⟨144, 1, [(2,1),(14,1),(45,1)]⟩),
  (scl [78,45,2,37,9], ⟨0, 0, [(2,1),(9,-1),(37,-1),(45,1),(78,-1)]⟩),
  (scl [68,2,38,26], ⟨0, 0, [(2,-1),(26,1),(38,1),(68,1)]⟩),
  (scl [-67,3,26], ⟨67, 1, [(3,1),(26,-1)]⟩),
  (scl [126,-75,3,25], ⟨75, 1, [(3,1),(25,-1),(126,1)]⟩),
  (scl [124,44,25,18], ⟨0, 0, [(18,-1),(25,1),(124,-1)]⟩),
  (scl [78,3,44,26], ⟨0, 0, [(3,1),(26,-1),(44,-1),(78,-1)]⟩),
  (scl [4,38,-163], ⟨163, 1, [(4,1),(38,1)]⟩),
  (scl [71,-3,9], ⟨3, 1, [(9,1),(71,1)]⟩),
  (scl [40,26,8], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [75,50,49,2], ⟨0, 0, [(2,-1),(50,1),(75,1)]⟩),
  (scl [4,-78,10], ⟨78, 1, [(4,1),(10,-1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  (scl [68,50,49,2,34,24,8], ⟨0, 0, [(2,-1),(50,1),(68,1)]⟩),
  (scl [72,74,50,49,2,34,24,8], ⟨0, 0, [(50,-1),(72,1),(74,1)]⟩),
  (scl [102,97,49], ⟨0, 0, [(97,1),(102,1)]⟩),
  (scl [65,14], ⟨0, 0, [(14,-1),(65,1)]⟩),
  (scl [74,62,161,50,49,14], ⟨0, 0, [(14,1),(49,3),(50,-2),(62,2),(74,2),(161,-1)]⟩),
  (scl [57,3,18], ⟨0, 0, [(3,-1),(18,1),(57,1)]⟩),
  (scl [164,161,44,-165], ⟨165, 1, [(44,-3),(161,1),(164,1)]⟩),
  (scl [75,142,44,35], ⟨0, 0, [(35,-1),(44,-1),(75,-1),(142,1)]⟩),
  (scl [73,142,17], ⟨0, 0, [(17,-1),(73,1)]⟩),
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩),
  (scl [81,50,45,2,17], ⟨0, 0, [(2,-1),(45,1),(50,1),(81,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [228],[240,22]),
  (scl [-38,-13,-8],[241,247]),
  (scl [-36,-20,-8],[241,261]),
  (scl [-39,-17,-8],[241,262]),
  (scl [-45,-17,-8],[241,263]),
  (scl [-80,-50],[235,274]),
  (scl [-34,-17,-8,141],[241,294]),
  (scl [-61,-34,-17,-8,143],[241,295]),
  (scl [-61,-34,-17,-13,-8,145],[241,297]),
  (scl [-61,-17,-8,146],[241,298]),
  (scl [-61,-8,144],[241,299]),
  (scl [-61,-8,142],[241,301]),
  (scl [-69,-13,-8],[241,319]),
  (scl [-53,-9],[241,333]),
  (scl [-45,-14,-9],[241,336]),
  (scl [-44,-14,-8],[241,347]),
  (scl [-56,-3,-18],[241,365]),
  (scl [-2,-39,-14],[241,369]),
  (scl [-44,-37,-9,161],[241,372]),
  (scl [-163,-44,-37,-9,164],[241,374]),
  (scl [-163,-44,-37,-9,162],[241,375]),
  (scl [-52,-3],[241,378]),
  (scl [-2,142],[241,385]),
  (scl [-2,-9,183],[241,386]),
  (scl [-72,-2,-14,37],[241,389]),
  (scl [-76,-161,-2,-18,-9,37],[241,390]),
  (scl [-49,-17,-9],[241,428]),
  (scl [-105,-161,-49,-20],[241,429])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-53,-113,-49,-32,-17],[241,446]),
  (scl [-71,-106,-49,-44,-32,-17],[241,450]),
  (scl [-71,-107,-49,-44,-32,-20,-17],[241,451]),
  (scl [-71,-108,-49,-44,-32,-20,-17],[241,452]),
  (scl [-71,-109,-49,-44,-32,-20,-17],[241,453]),
  (scl [-71,-112,-49,-44,-32,-17],[241,454]),
  (scl [-114,-49,-44,-32,-17],[241,455]),
  (scl [-110,-49,-44,-32,-20,-17],[241,456]),
  (scl [-105,-50],[241,460]),
  (scl [-61,-49,-44,-14,166],[241,461]),
  (scl [-61,-49,-44,-37,-14,165],[241,463]),
  (scl [-61,-49,-44,-37,-18,-14,167],[241,464]),
  (scl [-37,-17,-13,101],[241,469]),
  (scl [-59,-44,-37,-13,145],[241,471]),
  (scl [-13,24],[241,472]),
  (scl [-59,-44,-37,-13,143],[241,473]),
  (scl [8,-44,-13],[241,475]),
  (scl [-127,-3],[241,488]),
  (scl [-3,-39,-13],[241,489]),
  (scl [-60,-3,-37,-17],[241,490]),
  (scl [-61,-3,-37,-17,182],[241,491]),
  (scl [-61,-3,-37,161],[241,492]),
  (scl [-61,-3,-37,164],[241,493]),
  (scl [-61,-3,-37,162],[241,496]),
  (scl [-61,-3,-42,-37,181],[241,497]),
  (scl [-62,-13],[235,510]),
  (scl [-158,-141,62,-37,-13],[241,511]),
  (scl [-37,-8,141],[241,519])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-77,-142,-46,-37,-8],[241,521]),
  (scl [-79,-104],[241,531]),
  (scl [-79,-102,-141],[241,532]),
  (scl [-79,-103,-141],[241,533]),
  (scl [-105,-35,-13],[241,538]),
  (scl [-125,-13],[240,545]),
  (scl [-80,-13,-123],[241,546]),
  (scl [-71,-120,-34,-18,-13,-8,-183],[241,554]),
  (scl [-71,-116,-34,-18,-13,-8,-183],[241,555]),
  (scl [-72,-105,-34,-18,-13,-8,-183],[241,556]),
  (scl [-72,-104,-34,-18,-13,-8,-183],[241,559]),
  (scl [-70,-116,-34,-18,-13,-8,-183],[241,560]),
  (scl [-70,-120,-34,-18,-13,-8,-183],[241,561]),
  (scl [-119,-34,-18],[241,562]),
  (scl [-70,-116,-58,-34,-18,-8],[241,563]),
  (scl [-70,-58,-117,-34,-18,-8],[241,564]),
  (scl [-70,-58,-120,-34,-18,-8],[241,565]),
  (scl [-58,-81,-50,-8],[241,577]),
  (scl [-20,-13,-8,42],[241,578]),
  (scl [-70,-80,-126,-34,-20,-13,-8],[241,579]),
  (scl [-70,-80,-121,-34,-20,-13,-8],[241,580]),
  (scl [-70,-80,-122,-34,-20,-13,-8],[241,581]),
  (scl [-70,-80,-124,-34,-20,-13,-8],[241,582]),
  (scl [-70,-142,-20,-13,-8],[242,241,583]),
  (scl [8,-42,-20,-13],[241,587]),
  (scl [-142,-3],[241,607]),
  (scl [-3,-45,-17],[241,609]),
  (scl [-61,-42,-37,-20,-17,-9,182],[241,610])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-61,-42,-37,-20,-9,164],[241,611]),
  (scl [-141,-8,37],[241,615]),
  (scl [-115,8,-42,-20,-17],[241,616]),
  (scl [-102,-142,-20],[241,621]),
  (scl [-4,-45,-17],[241,625]),
  (scl [-3,-39,-17],[241,627]),
  (scl [-3,-43,-20,-9],[241,628]),
  (scl [-48,-3,-20],[241,629]),
  (scl [-60,-3,-14],[241,654]),
  (scl [-75,-3,-20],[241,658]),
  (scl [-3,-36,-20],[241,659]),
  (scl [-78,-3,-20,-14,42],[241,661]),
  (scl [-49,-14,-8],[241,670]),
  (scl [-4,-49,-14],[241,671]),
  (scl [-49,-41],[239,677]),
  (scl [-3,-45,-14],[241,696]),
  (scl [-14,25],[241,701]),
  (scl [-4,-80,-49,-37,-20,-10,-190],[241,712]),
  (scl [-48,-45,-37,-20,-10],[241,713]),
  (scl [-4,-48,-35,-20],[241,714]),
  (scl [-3,-45,-13],[241,715]),
  (scl [-147,-141,-142,-50,-46,-13],[241,738]),
  (scl [-70,-142,-34,-8,141],[241,743]),
  (scl [-78,-104,-142,-45,-37,-18,-13],[241,786]),
  (scl [-92,-45],[241,787]),
  (scl [-92,-38],[241,788]),
  (scl [-4,-40],[241,794]),
  (scl [-32,-10],[241,801])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-81,-103,-141],[241,804]),
  (scl [-81,-102,-141],[241,805]),
  (scl [-104,-81,-141],[241,806]),
  (scl [-44,-8,13],[241,813]),
  (scl [-70,-54],[237,814]),
  (scl [-75,-3,-15],[241,818]),
  (scl [-4,-65,-49,-37,-10],[241,826]),
  (scl [-49,-36,-15,-10],[241,828]),
  (scl [-49,-9,14],[241,834]),
  (scl [-4,-48,-18],[241,857]),
  (scl [-48,-18,-10],[241,858]),
  (scl [-102,-49,-3,-44,-18,-10],[241,859]),
  (scl [-105,-49,-44,-35,-18,-10],[241,860]),
  (scl [-103,-49,-3,-44,-35,-18,-10],[241,861]),
  (scl [-104,-49,-3,-44,-35,-18,-10],[241,862]),
  (scl [-49,-44,-36,-18,-10],[241,863]),
  (scl [-4,-49,-35,-18,-10,-190,192],[241,864]),
  (scl [-4,-49,-35,-18,-10,-190,191],[241,865]),
  (scl [-4,-49,-35,-18,-10,-190,188],[241,866]),
  (scl [-4,-49,-35,-18,-10,-190,187],[241,867]),
  (scl [-4,-49,-35,-18,-10,-190,189],[241,868]),
  (scl [-75,-4,-18],[241,869]),
  (scl [-4,-49,-37,-10,-190,188],[241,871]),
  (scl [-74,-163,-50,-49,-3,-44,-10],[241,878]),
  (scl [-75,-163,-50,-49,-3,-44,-10],[241,879]),
  (scl [-49,-44,-37,-10,187],[241,880]),
  (scl [-48,-15,-10],[241,882]),
  (scl [-61,-37,-15,-187,193],[241,884])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-61,-37,-187,189],[241,885]),
  (scl [-44,92],[241,886]),
  (scl [-61,-37,-187,190],[241,887]),
  (scl [-61,-44,-37,-187,191],[241,888]),
  (scl [-78,61,-44,-37,-10,-187],[241,889]),
  (scl [-163,-44,-35,-18,-9,167],[241,890]),
  (scl [-163,-44,-35,-18,-9,165],[241,891]),
  (scl [-125,-58,-3,-44,-18,-14,-9],[241,892]),
  (scl [-58,-3,-44,-18,-14,-9,-123],[241,893]),
  (scl [-125,-55,-3,-44,-18,-14,-9],[241,894]),
  (scl [-55,-3,-44,-18,-14,-9,-123],[241,895]),
  (scl [-142,-44,-35,-18,-14,-9,182],[241,896]),
  (scl [-80,-142],[240,897]),
  (scl [-75,-144,-142,-42,-33],[241,898]),
  (scl [-45,-17,-9],[241,917]),
  (scl [-85,-142,-47,-183,-184],[241,918]),
  (scl [-104,-161,-142,-47,-17,-183,-184],[241,919]),
  (scl [-105,-78,-142,-48,-14,-206],[241,921]),
  (scl [-81,-103,-161],[241,923]),
  (scl [-104,-81,-161],[241,924]),
  (scl [-81,-102,-161],[241,925]),
  (scl [-75,-162,-161,-9,35],[241,928]),
  (scl [-79,-105,-162,-161],[241,929]),
  (scl [-79,-103,-161],[241,930]),
  (scl [-79,-102,-161],[241,931]),
  (scl [-75,-105,-161,-142,-9,-182],[241,932]),
  (scl [-58,-118,-3,-44,-35,-14,-9],[241,937]),
  (scl [-58,-119,-3,-35,-14],[241,938])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-58,-120,-3,-44,-35,-14,-9],[241,939]),
  (scl [-161,-3,-44,-35,-9,167],[241,940]),
  (scl [-75,-105,-163,-3,-42,-14,-9],[241,941]),
  (scl [-75,-103,-163,-3,-42,-14,-9],[241,942]),
  (scl [-75,-104,-163,-3,-42,-14,-9],[241,943]),
  (scl [-75,-102,-163,-3,-42,-14,-9],[241,944]),
  (scl [-75,-3,-42,-38],[241,945]),
  (scl [-68,-142,-42,-38,-9],[241,946]),
  (scl [-75,-103,-142,-42,-37,-14,-9],[241,947]),
  (scl [-75,-104,-142,-42,-37,-14,-9],[241,948]),
  (scl [-75,-105,-142,-42,-37,-14,-9],[241,949]),
  (scl [-78,-161,-15,-183],[241,952]),
  (scl [-71,-81,-144,-142,-47,-14],[241,953]),
  (scl [-105,-67,-78,-144,-142,-48,-14],[241,954]),
  (scl [-67,-78,-104,-144,-142,-48,-14],[241,955]),
  (scl [-67,-78,-102,-144,-142,-48,-14],[241,956]),
  (scl [-78,-103,-142,-48],[241,957]),
  (scl [-71,-104,-144,-142,-48,-38,-14],[241,958]),
  (scl [-71,-102,-144,-142,-48,-38,-14],[241,959]),
  (scl [-71,-105,-144,-48,-38,-14],[241,960]),
  (scl [-66,-144,-142,-48,-38],[241,961]),
  (scl [-73,-163,-161,-48],[241,963]),
  (scl [-78,-102,-163,-3,-45,-15,-9],[241,965]),
  (scl [-78,-104,-163,-3,-45,-15,-9],[241,966]),
  (scl [-105,-78,-163,-3,-45,-15,-9],[241,967]),
  (scl [-78,-103,-163,-3,-45,-15,-9],[241,968]),
  (scl [-104,-3,-45,-38,-15,-9],[241,969]),
  (scl [-105,-78,-3,-45,-38,-15,-9],[241,970])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [78,-3,-44,-14],[241,973]),
  (scl [-71,-163,-44,-9,165],[241,974]),
  (scl [-52,-44,-9],[241,976]),
  (scl [-104,-162,-161,-50],[241,977]),
  (scl [-102,-162,-50],[241,978]),
  (scl [-103,-162,-50],[241,979]),
  (scl [-50,-11],[241,980]),
  (scl [-4,-49,-17],[241,981]),
  (scl [-15,26],[241,983]),
  (scl [-141,-81,240,105],[1134,1135,1136,32]),
  (scl [-14,232,231,224,223,-81,-50],[236,235,576,1044,1224,720,719,265,264,322,396,418,467,468,1122,986,25,338,672,423,18,17,24,695,741]),
  (scl [-35,-146,-142,240,-13],[1082,775,776,777,32]),
  (scl [34,35,-17,36,39,38,230,-13],[487,246,447,23]),
  (scl [-17,-2,-8,230,240,-13,237],[1044,1174,1064,634,852,1032,411,398,1023,1031,605,1101,1229,1230,441,305,1029,1030,547,11,30,750]),
  (scl [35,38,39,36,32,33,34,-18,230],[870,23]),
  (scl [-8,232,223,-20,-14,17],[235,449,986,1122,468,418,355,356,1118,691,17,25,500,597]),
  (scl [-2,232,231,240,-20,-14],[449,1122,468,467,396,1044,694,598,1109,675,354,592,25,423,626,32,650,335,676,24]),
  (scl [37,-78,81,-3,39,8,-226,-20,-14,-233],[1022,236,660,1131,1122,664,674,1116,588,466,343,337,331,322,848,23,200,121,30,18,710]),
  (scl [-78,-3,-49,8,-226,-20,-14,-233],[1103,682,653,1122,1117,663,1235,495,462,376,699,700,1017,6,618,665]),
  (scl [-49,2,8,231,223,-226,-20,-14,-233],[235,986,467,418,396,423,426,1119,17,1236,1218,683,24]),
  (scl [-20,-14,-233,17,-243],[239,1022,468,467,396,427,449,20,73,213,207,210,1233,1234,1237,25,425,591,856,681,24]),
  (scl [-8,2,223,6,5],[235,355,356,17]),
  (scl [-37,44,-3,-9,-18,237,-14],[840,495,870,838,934,421,30]),
  (scl [-38,-3,-9,-18,237,240,-14],[840,1122,844,30,421,839,465,845,846,32]),
  (scl [2,-18,237,230,240,224,223,-14],[236,235,986,1122,466,418,343,337,331,322,1239,18,366,327,693,17,653,1241,1232,849,982,848,1240,1167,1168,1041,462,1042,2]),
  (scl [-9,-2,-18,237,-14],[1044,1174,387,841,344,30]),
  (scl [-38,-105,-8,-2,-18,-227,-14,-233],[1022,359,1032,1122,406,404,1118,402,717,403,1044,422,468,401,405,900,379,25,31,227]),
  (scl [-14,-233,17,-243],[238,239,236,1022,322,331,337,343,466,468,1122,1238,21,86,137,193,234,221,233,20,272,422,994,1242,1039,694,763,352,1243,18,1118,548,321,359,399,995,465,32,1244,1232,915,413,25,29,225])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-227,-233,17,-243],[1022,239,237,236,1245,86,137,169,193,233,20,323,367,415,19,245,314,1064,483,18,1239,409,410,1044,30,348]),
  (scl [-2,-13,232,231,240,-20,17],[251,590,449,1044,598,1109,675,354,592,25,423,1120,626,32,650,716,1066,1102,24]),
  (scl [-233,17,-243],[235,237,1022,239,238,1245,1246,21,427,430,449,590,651,20,73,158,213,207,210,19,251,482,483,1247,1239,17,1066,1102,1113,1126,25,426,1120,24]),
  (scl [2,-13,17,-243],[236,238,239,242,1022,1064,1248,26,1224,273,20,257,21,120,314,245,18,634,398,1034,1023,549,524,1075,487,484,483,313,246,198,196,877,876,1058,275,1027,1239,300,851,91,58,62,63,30,276,345,1095,741,1227,1077,23,289,308,552,707,747,723,439,440,742,361,29,575,831,28,278,279,543,27]),
  (scl [-49,235,146,78,-2,-8,-13,236,-50],[1044,744,1064,634,1034,484,439,440,481,1009,1011,740,685,731,29,1077,271,748,1012,363,28]),
  (scl [-13,17,-243],[238,242,239,236,1022,1248,26,273,20,257,21,196,186,120,1224,877,876,275,1027,265,264,245,246,314,1064,487,18,1023,398,634,1249,1044,359,716,576,477,971,1032,30,202,194,1250,308,25,23,459,1078,470,522,1063,1065,739,1127,4,732,729,29]),
  (scl [-2,17,-243],[236,237,238,242,239,1022,1248,26,273,20,257,21,151,821,1251,19,396,467,183,719,720,186,264,265,468,25,423,24,332,1224,120,322,1118,18,653,440,439,1122,466,343,331,196,877,876,275,1027,1044,694,1009,387,576,740,335,29,30,1015,202,462,23]),
  (scl [-223,17,-243],[237,238,242,239,1022,1248,26,273,20,257,21,151,821,1251,19,396,467,183,719,720,186,264,265,468,25,423,24,332,653,466,343,331,198,877,876,1058,275,1027,91,58,30,23,462,1180,1181,1182,32]),
  (scl [17,-243],[1022,235,236,237,239,238,242,1248,26,257,264,265,273,1027,275,1058,719,720,821,876,877,1224,21,20,151,120,183,186,198,1251,19,322,331,343,396,418,466,467,468,986,25,423,653,1118,1119,24,18,332,1252,1253,17,1228,30,202,23,495,462,1042,1221,1222,1223,32]),
  (scl [223,34,-13,-50,2,-243],[238,235,236,1022,1254,447,487,482,1064,246,245,257,21,877,876,638,527,498,255,1239,17,18,1068,641,126,23]),
  (scl [34,-232,-50,2,-243],[238,237,1022,236,1254,254,256,257,21,165,19,1064,245,877,876,527,255,1255,43,74,18,1023,398,1230]),
  (scl [-223,45,-37,-232,-50,-243],[238,237,1022,1254,254,256,257,21,165,19,275,1027,229,30,720,719,1058,253,252,77,79,24,1227,470]),
  (scl [-232,-50,2,-243],[238,237,236,1022,257,21,720,719,1254,638,527,498,256,255,254,253,252,165,19,245,1256,308,441,423,1257,1239,1066,18,24,131]),
  (scl [8,9,45,-227,42,43,-243],[236,1022,237,1254,527,256,255,254,253,252,18,131,107,24,19,1066]),
  (scl [-50,2,-243],[238,1022,1254,646,638,498,260,253,252,257,264,265,1027,275,1058,719,720,21,1258,25,423,1048,1259,1239,77,91,24,30,290,325,346,741,1137,812,311,742,1075,481,441,747,305,1062,1227,1076,499,89,502,28,513]),
  (scl [-227,2,-243],[242,1022,237,236,1260,26,1254,638,527,498,256,255,254,86,137,169,1239,19,18,245]),
  (scl [-49,76,-3,-224,44,42,-13,-20,-233,-17],[1022,1115,1104,589,253,252,426,439,440,481,24,441,140,494,495,29,622,508,1071,1072,1073,1070,13]),
  (scl [-13,223,2,-243],[242,238,236,235,1022,1254,638,498,1239,1261,21,588,449,1260,26,527,260,255,245,246,1064,482,487,1102,1066,18,17,143,1068,518,1113,640,1116,641,30,534,1262,25,308,138,447,23]),
  (scl [223,2,-243],[242,238,237,1022,236,235,1261,21,449,1260,26,1254,638,527,498,260,256,255,254,1239,1263,19,115,177,18,366,1142,17,25,1113]),
  (scl [49,48,35,36,39,38,-13,-223,47,-233,-17],[1022,487,246,260,25,308,92,447,23]),
  (scl [2,-243],[242,238,237,236,1022,1254,527,256,255,254,1260,26,1261,21,449,588,589,1264,49,57,99,19,245,313,1064,1075,549,18,673,250,634,398,300,536,1024,1096,537,593,851,507,508,574,268,477,749,1265,439,440,481,479,480,442,682,29,441,1076,303,30,478,516,499,96,541,501,517,27]),
  (scl [-13,-20,-233,-243],[236,1022,1266,1044,675,354,380,500,597,1109,598,449,1254,605,350,527,260,255,253,252,245,1101,18,1102,1066,619,24,620,139,142,25,32,626]),
  (scl [-20,-233,-243],[237,1022,236,1254,1266,1044,605,350,380,500,527,260,256,255,254,253,252,449,675,597,354,1267,19,115,174,177,25,1048,448,18,1107,1137,442,24]),
  (scl [-233,-243],[238,1022,237,236,1266,1254,527,256,255,254,1268,21,137,169,234,221,233,19,1231,245,18]),
  (scl [-243],[242,238,1022,237,1254,252,253,254,256,260,1266,1044,1174,605,350,1269,26,257,264,265,275,719,720,576,21,30,224,170,229,24,19,25,1066,812,852,481,310,1032,570,1128,302,1030,729,3]),
  (scl [-34,-17,-2,-8,-13,-50],[1044,310,605,359,1032,477,443,1128,302,1030,571,3]),
  (scl [-17,-2,-8,-13,-50],[238,1022,275,1027,1044,576,30,1023,1064,398,257,21,877,876,265,264,260,1271,481,1230,25,216]),
  (scl [-2,-8,-13,-50],[238,239,1022,1064,634,1023,398,487,246,257,21,877,876,275,1027,273,265,264,1044,359,576,477,1032,30,1272,20,716,971,179,185,194,195,1250,25,308,459,525,23,737,522,1063,1065,1077,4,1127,739,729,732,29])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-226,-8,-13,-50],[238,235,1022,1064,634,1273,851,300,524,482,355,483,17,1034,1023,398,549,1075,487,484,313,246,257,21,877,876,1058,275,1027,65,66,58,62,63,64,30,276,345,1227,1095,741,1077,23,289,308,552,707,747,723,439,440,742,361,29,575,831,28,278,279,543,27]),
  (scl [-81,-34,-8,-13,-50],[238,235,239,1022,273,1274,20,441,1075,1064,305,1076,1062,499,502,513,634,1273,851,505,509,646,524,482,355,483,17,1034,484,257,21,1058,311,345,1227,747,89,28]),
  (scl [-67,-34,-8,-13,-50],[1022,238,235,239,273,1274,20,441,1275,757,306,524,482,355,483,1273,17,257,21,275,1027,30,87,1075,1064,305,1076,1062,499,501,289,288,634,851,300,549,313,280,282,512,27]),
  (scl [-68,236,77,73,-141,-37,78,-8,-13],[515,724,831,29]),
  (scl [-34,-8,-13,-50],[238,235,239,1022,1064,634,1273,851,273,1274,20,505,300,508,646,524,482,355,483,17,1034,549,1075,484,313,257,21,275,1027,288,289,308,441,305,439,440,1062,509,1076,499,502,501,513,1275,30,757,87,88,90,306,1276,1277,28,277,292,746,27]),
  (scl [-8,-13,-50],[238,235,239,1022,524,483,482,1064,257,21,877,876,273,265,264,355,398,1023,1273,17,1274,20,260,1278,481,1230,25,74]),
  (scl [-232,-17,-13,-50],[238,236,1022,235,252,1279,1066,1224,245,314,18,524,483,482,251,257,21,720,719,275,1027,133,127,41,30,24,1104,1021,17]),
  (scl [-17,-13,-50],[238,236,1022,235,1279,1066,1224,245,314,18,549,524,1075,483,482,313,251,257,21,720,719,275,1027,265,264,252,260,1280,25,423,481,479,480,24,441,129,130,40,30,576,312,707,291,1044,474,17,636,495,1069,27,770]),
  (scl [-13,-50],[238,236,239,1022,235,257,21,1224,720,719,275,1027,273,265,264,245,251,314,482,483,524,1279,18,1066,1281,20,38,116,117,119,30,576,1044,17,1126,24,525,1120,25]),
  (scl [5,6,-81,231,224,10,45,41,2,223,-50],[236,235,1224,720,719,1239,18,366,705,17,24,695,741]),
  (scl [-5,224,10,11],[236,357,417,18]),
  (scl [-46,2,223,-226,-50],[238,237,1022,236,1282,257,21,1224,821,275,1027,468,525,526,822,19,150,100,145,30,1284,1283,358,922,18]),
  (scl [2,49,223,-226,-50],[238,1022,237,236,1282,257,21,1224,821,265,264,1285,25,117,146,19,322,418,1122,986,327,1239,18]),
  (scl [49,223,-226,-50],[238,1022,237,1282,257,21,821,275,1027,265,264,1286,1044,576,30,185,150,25,19,468]),
  (scl [-2,-49,-226,-50],[238,1022,237,236,1120,653,440,439,423,1282,257,21,1224,877,876,821,720,719,275,1027,1044,1009,576,740,30,119,179,182,195,150,19,322,331,343,396,466,1122,1118,24,694,18,332,335,387,23,29,462,1015]),
  (scl [-237,-3,-14,-49,-226,-50],[238,1022,1122,466,396,343,331,1120,653,423,257,21,877,876,720,719,1058,179,182,197,24,332,23,462,495,700,1221,1222,1223,32]),
  (scl [-14,223,-226,-50],[238,235,1022,236,1287,1288,1120,440,439,423,257,21,1224,720,719,275,1027,322,396,418,1122,986,1118,1119,17,664,1289,30,276,742,24,663,116,181,18,833,832,29]),
  (scl [-25,224,9,-49,11],[236,414,338,18]),
  (scl [-3,-37,-44,-10,76,236,-49,-50],[440,439,825,495,1157,1158,29]),
  (scl [-10,-81,230,235,231,236,2,-49,223,-50],[235,276,1120,653,423,877,876,720,719,668,669,800,1133,802,881,24,290,325,332,346,741,742,23,1159,1292,17,420,1140,827,874,875,28]),
  (scl [223,-226,-50],[238,237,1022,236,1282,257,21,1224,821,275,1027,1287,423,1120,1288,1290,19,1142,150,100,149,145,148,144,30,1293,1284,18,1283,358]),
  (scl [-226,-50],[238,1022,237,1282,257,21,877,876,821,720,719,1058,275,1027,265,264,1294,60,59,65,66,50,58,30,19,331,343,396,466,467,468,25,423,653,24,332,23,462,1180,1181,1182,32]),
  (scl [-223,-50],[238,239,237,1022,236,1282,821,273,1295,20,254,19,260,255,253,252,257,21,1224,720,719,265,264,53,36,52,25,423,1048,24,18,1137]),
  (scl [-44,-49,-50],[238,237,239,236,1022,235,273,1295,20,1282,448,441,1225,653,1048,1296,821,254,19,638,498,255,257,21,1224,877,876,275,1027,332,1137,18,106,102,30,576,1044,17,639,608,23]),
  (scl [-49,-50],[238,239,237,1022,236,1296,1282,821,273,1295,20,254,19,638,498,255,253,252,257,21,1224,720,719,275,1027,423,1048,1297,24,162,103,30,18,576,1239,1033,359]),
  (scl [-50],[238,239,237,1022,236,257,264,265,273,1027,275,821,1224,21,1282,1295,20,252,254,255,260,498,638,19,1296,1298,25,164,104,160,30,576,1044,1239,1283,18,1176]),
  (scl [233],[1299,242,26]),
  (scl [-3,-48,-18,-9],[1103,850])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-9,-45,49,232,226,223],[239,235,526,366,417,922,1176,20,422,25,1301,17,1045,843]),
  (scl [-18,8,9,46,49,232,224],[236,415,422,18,25,1144]),
  (scl [8,9,46,49,232,226,224],[239,236,1303,20,255,527,18]),
  (scl [-38,-48,103,102,-144,-18,-2,-25,240],[1044,900,901,32]),
  (scl [-45,49,240,232,230,226,224,237,236,223],[239,284,526,718,810,1302,1304,315,357,358,585,1026,1239,359,249,412,20,1044,1032,839,272,422,994,403,995,1174,25,730,1305,1232,413,29,276,584,30]),
  (scl [-8,5,-44,-18,237,223],[367,1137,1239,812,410,1044,409,348,30]),
  (scl [-18,41,45,49,232,231,224,237,223],[235,269,367,415,422,424,567,25,425,1143,1144,24,1284,1307,1303,1301,17,1045,843]),
  (scl [-34,-48,-44,-2,-9,-17],[1163,1045,1044,441,1040,837,388,916,771]),
  (scl [-48,-44,-2,-9,-17,230],[332,1044,631,642,324,797,997,1309,447,23]),
  (scl [34,36,35,38,39,-9,-17,230],[642,324,447,23]),
  (scl [-44,-2,-9,-17,49,240,232,230,237],[1044,631,1174,1045,260,332,1163,1310,25,266,434,817,30,1311,441,1040,837,1178,1180,1182,1177,32,620]),
  (scl [-47,44,40,41,45,231],[244,433,24]),
  (scl [44,-17,41,45,49,232,231],[260,253,1313,25,425,603,24]),
  (scl [-48,-3,-9,-44,-17,230,237,236],[643,397,332,592,796,797,807,996,997,1311,749,441,495,371,635,29,276,584,30]),
  (scl [-9,-44,-17,49,240,232,230,237,236,223],[235,397,332,638,498,260,366,1312,17,695,1315,25,434,817,1311,441,1040,495,699,1219,371,1042,920,1070,12]),
  (scl [41,49,240,232,231,230,226,224,237,236,223],[239,1306,1308,20,260,498,638,1314,1316,1304,1137,1239,1231]),
  (scl [-41,226],[239,252,317,20]),
  (scl [-2,-44,-18,77,73,237,236],[272,1044,403,1174,568,730,29,276,584,30]),
  (scl [-5,11,224],[669,1284]),
  (scl [-3,-35,-10,-44,-18,-49,240],[1146,1145,1147,1148,32]),
  (scl [-10,5,2,-44,-18,-49,240,230,223],[235,332,367,653,668,1133,802,1149,1232,1321,17,420,419,1150,1151,1152,1153,1154,16]),
  (scl [-18,-49,41,240,231,230,224,237,236,223],[236,440,439,426,423,269,415,424,24,1319,1320,1307,1322,1242,18,1142]),
  (scl [-76,80,237],[276,584,30]),
  (scl [41,240,223,232,231,230,226,224,237,236],[236,239,1317,423,426,439,440,653,1323,20,253,255,498,527,638,1048,18,315,1239,359,1231,637,1044,1032,1137,448,1174,24,441,431,432,803,1324,29,1175,899,23]),
  (scl [-225,223,-227],[1300,1022,166,167,105,147,159,161,163,168,1318,1325]),
  (scl [-17,47,-142,48,78,232,224,225],[237,236,254,255,256,260,527,605,19,25,505,245,1064,481,443,18,305,606]),
  (scl [-142,-75,78,232,226,224,225,223],[239,235,592,1103,523,1327,20,367,415,1155,1320,17,403,730]),
  (scl [-18,2,-75,78,232,231,41,224,225,223],[235,237,592,354,269,323,367,415,422,424,567,1155,1320,25,17,1239,423,24,1066,1218,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-75,78,232,231,226,224,225,223],[239,237,236,1318,1328,1044,1329,20,254,255,256,498,527,638,19,1239,245,18]),
  (scl [-74,80,232,226,237,225],[239,237,272,437,796,1020,20,30,254,256,260,19,25,723,481]),
  (scl [78,74,76,73,77,232,231,226,224,236,225,223],[1330,29]),
  (scl [-34,20,-2,-8,-61,-13,-17,80,237],[1033,1031,1032,1064,441,305,1030,1029,547,11,30,750]),
  (scl [-35,-142,-2,-146,-44,-13,-17,80,237],[1270,1083,773,30,778,781,779,772,780,35]),
  (scl [-17,224,80,237,75,-78,232,223,-227],[237,236,1300,1022,1326,254,255,256,260,498,527,638,648,19,245,1064,508,18,634,250,1032,1031,398,1239,1096,1033,287,1333,481,1334,540,1230,25,220,266,30,782,783,784,785,620,32]),
  (scl [-49,231,44,-18,41],[424,269,423,426,24]),
  (scl [-142,-81,-13,-18,76,41,223],[238,235,236,1300,1022,487,483,482,1064,314,246,245,427,21,994,567,424,422,415,367,272,269,380,1103,486,348,485,17,18,1066,403,763,411,125,128,132,134,136,730,1336,308,25,1232,425,996,1082,364,24,29,363,1206,1129,32]),
  (scl [2,-13,-18,41,223],[238,235,236,1300,1022,483,482,314,245,427,21,567,424,422,415,367,269,1239,17,18,1066,1126,128,132,24,1336,425,25]),
  (scl [-13,-18,80,237,41,223],[238,236,1300,1022,427,21,994,567,422,415,272,1324,245,246,314,1064,487,1338,1044,403,763,411,599,799,1337,730,30,410,1079,18,1066,125,128,132,134,136,1336,308,25,1232,996,1082,29,32,1206]),
  (scl [-224,44,-48,13,-18,41],[238,1300,1022,237,235,996,1143,797,592,425,427,21,994,424,367,323,272,269,125,128,134,135,136,42,105,24,19,284,1121,331,343,418,466,1122,915,17,1232,1044,763,999,844,1305,1324,1206,29]),
  (scl [-225,-227],[1022,1300,54,1326]),
  (scl [-48,8,13,-18,41],[238,237,236,1300,1022,323,427,21,1341,19,1122,466,343,331,415,797,1144,915,842,989,18,125,1340,1232,332]),
  (scl [35,-3,-49,237,230,-44,-14,-18],[840,397,332,466,343,331,870,1232,848,854,1059,30,421]),
  (scl [-224,-44,48,-14,-18],[238,1300,1022,235,418,427,21,994,567,422,367,125,132,134,135,42,25,440,1119,1319,17,840,1343,934,982,849,30,377,421,462,1061,1072,1073,1060,2]),
  (scl [-3,-35,-9,-44,-14,-18],[1122,327,982,849,377,1167,1168,1041,1042,462,2]),
  (scl [223,-35,-9,224,-44,-14,-18,226],[238,235,1300,1022,1345,1122,327,440,366,1163,418,427,21,1341,994,367,272,17,1044,413,1243,1045,1173,222,230,226,391,1332,388,1047,837,384,9]),
  (scl [-35,-9,224,-44,-14,-18,226],[238,1300,1022,326,427,21,933,934,1345,1007,975,1346,329,83,421,30]),
  (scl [-55,126,121,122,-3,-9,-44,-14,-18],[1270,1122,1004,1171,1172,35]),
  (scl [-44,48,13,-18,226],[238,237,236,1300,1022,235,1270,323,427,21,1341,19,322,1122,466,418,343,334,331,415,367,332,397,1137,1004,1344,18,1035,366,327,693,1220,1347,870,1232,217,219,75,1243,17,1038,1016,652,1114,840,392,848,377,1059,328,421,30,708,709,847,1003,1348,27,1169,1170,35]),
  (scl [-9,-2,-14,44,-18],[238,1300,1022,1122,427,21,317,327,1243,1336,222]),
  (scl [-48,38,-105,76,77,36,-206,75,39,-142,-14,-18],[238,1300,1022,466,343,331,427,21,994,272,915,1179,1232,29,218]),
  (scl [-105,-8,49,-2,-14,-18],[238,1300,1022,399,1122,321,548,1044,912,403,730,1039,466,343,331,427,21,994,567,422,272,1244,1351,25,225,215,29,1232,413]),
  (scl [-38,-48,-144,-8,-142,-14,-18],[912,1122,914,910,911,913,15]),
  (scl [-2,-14,224,44,-18],[238,236,1300,1022,1122,466,343,331,322,427,21,567,422,415,1044,1039,763,1350,1291,18,359,548,995,1032,465,1352,32,220,228,25,1353,915,1232]),
  (scl [-62,72,64,-38,-48,235,-8,-14,-18],[1122,342,309,1014,416,283,341,908,28]),
  (scl [-67,62,63,55,52,58,59,53,60,234,61,54],[282,512,27]),
  (scl [-68,62,63,60,-38,-48,234,61,-8,-14,-18],[1122,909,905,904,789,630,334,281,902,27])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-8,2,-14,-18],[238,1300,1022,1014,1122,466,418,343,334,331,427,21,994,567,424,422,416,367,317,272,269,1037,1118,248,1239,300,309,342,548,321,76,80,81,82,83,78,75,25,425,592,915,24,1232,351,586,630,789,844,904,905,909,1324,29,339,906,1355,1356,1357,28,903,907,27]),
  (scl [-223,44,48,-18],[238,1300,1022,427,21,567,422,317,76,78,1336,25]),
  (scl [49,8,-14,-18],[238,236,1300,1022,317,243,1342,1122,322,427,21,567,422,415,327,25,18,132]),
  (scl [44,8,-14,-18],[238,1300,1022,1360,317,243,1342,427,21,1359,1336,222,223,128,214,1354,1242]),
  (scl [8,-14,-18],[238,236,1300,1022,322,243,427,21,415,317,1342,1361,1344,1349,18,190,178,191,61,1243,1242]),
  (scl [-14,-18],[238,1300,1022,427,21,1122,1362,1037,1118,1358,763,1354,359,995,1352,136,465,32]),
  (scl [-35,223,-8,-18],[1022,1300,237,238,1270,427,21,1341,323,1363,19,483,367,1239,359,1032,1064,634,1307,231,763,1044,1083,1082,364,363,1077,793,774,32,751,758,759,760,761,35]),
  (scl [223,-8,-18],[237,238,1300,1022,427,21,1341,323,1363,19,1064,634,1023,398,487,483,246,367,1239,1307,1044,763,766,411,232,219,231,1364,1232,765,764,768,1091,32,769,767,34]),
  (scl [-2,-8,-18],[237,1022,1300,238,427,21,1365,83,82,1341,323,1363,19,1064,634,994,408,1319]),
  (scl [-75,71,-116,-105,-8,-18],[1022,1300,237,238,427,21,1341,323,1363,19,1365,78,567,422,1082,540,25,481,552,81,1034,484,416,270,831,362,1089,1087,28]),
  (scl [75,-116,-49,77,-8,-18],[237,1022,1300,238,427,21,1365,83,529,1324,1341,323,1363,19,480,481,1064,634,1366,851,300,82,80,549,1075,313,994,272,307,29,293,566,335,361,667,1092,27]),
  (scl [-116,-105,77,-8,-18],[1022,1300,237,238,427,21,1341,323,1363,19,1365,78,567,422,1082,540,25,481,1368,362,1367,1086]),
  (scl [-117,-49,77,-8,-18],[1022,1300,237,238,427,21,1341,323,1363,19,480,481,1064,634,1366,851,300,1365,83,82,80,549,1075,313,994,272,530,573,1324,572,362,29,293,566,335,361,667,1093,27]),
  (scl [-78,55,58,54,59,61,234,-8,-13],[1064,634,549,1075,313,293,566,335,361,27,667]),
  (scl [-76,237],[534,1324]),
  (scl [-75,117,116,-105,-8,-18],[1022,1300,237,238,427,21,1341,323,1363,19,1365,78,567,422,1082,540,25,481,1091,552,81,85,1034,484,416,270,831,362,572,1087,320,34,1085,1090,28]),
  (scl [-105,77,-8,-18],[237,1022,1300,238,427,21,1365,83,1372,1341,323,1363,19,1064,634,1366,851,300,78,82,80,85,994,567,422,272,1082,540,25,481,480,1091,1369,1370,1373,307,29,361,1371,318,1094,34]),
  (scl [75,-78,77,-8,-18],[1022,1300,237,238,427,21,1341,323,1363,19,1064,361,1138,634,1366,851,300,1365,78,80,85,567,422,307,1371,553,540,25,481,1370,1368,1091,318,1094,34]),
  (scl [-78,77,-8,-18],[237,1022,238,1300,427,21,1365,75,78,85,1341,323,1363,19,1023,1064,398,487,246,567,422,361,1375,592,835,542,362,25,1232,572,1089,1090,1370,1091,320,34]),
  (scl [-70,77,-8,-18],[1022,1300,237,238,427,21,1341,323,1363,19,246,1023,1365,83,1372,82,272,994,1376,29,542,487,75,1064,398,835,1232,362,572,320,1091,78,567,422,592,25,1370,85,1089,1090,34]),
  (scl [-71,77,-8,-18],[1022,1300,237,238,427,21,1341,323,1363,19,246,1023,1365,83,1372,82,272,994,1376,29,542,487,75,1064,398,835,1232,362,572,320,1091,78,567,422,592,25,1370,85,1086,1085,34]),
  (scl [77,-8,-18],[237,1022,1300,238,427,21,1365,83,1372,84,75,82,81,1341,323,1363,19,1023,1034,1064,398,487,484,246,994,416,272,1374,1376,29,270,831,835,542,362,1232,552,1377,1378,28,558,1088,32,557]),
  (scl [-8,-18],[238,1300,1022,427,21,567,422,1365,78,1379,440,996,25]),
  (scl [237,223,-18,-13,41],[1339,1338,1174,1044]),
  (scl [-18],[238,237,236,1300,1022,317,323,415,427,21,1341,1363,19,245,314,1380,18,135,42,1381]),
  (scl [-46,41,44,45,40],[1382,239,238,1300,1022,260,590,721,722,20,21,24,180]),
  (scl [-47,41,-224,44,45,40],[238,1300,1022,449,1313,21,128]),
  (scl [-232,34,-224,38,39,127,36,-13],[1300,1022,238,1382,239,132,138,123,21,20,569,1230])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-48,41,-224,-3,-13],[238,1300,1022,1064,795,1126,251,425,528,1113,24,21,128]),
  (scl [49,48,47,46,-224,38,39,127,36,-13],[308,25,1385]),
  (scl [-232,43,41,-224,44,45,40],[1300,1022,238,132,139,21,24,683]),
  (scl [-20,-49,41,-224,-3,76,-13],[1382,239,1300,1022,426,1064,795,1126,251,683,1262,24,20,122]),
  (scl [41,-224,-3,-80,76,-13],[238,1300,1022,1382,239,1064,641,795,1126,1068,1067,854,251,1383,1384,1386,1387,426,1389,21,128,118,24,20,268,749]),
  (scl [-80,76,-13,223],[235,236,1300,1022,238,725,524,483,482,1064,314,245,854,1174,1044,17,1239,1067,1068,641,18,1390,525,1120,704,1318,540,118,1387,21,449]),
  (scl [-41,-224,49,-13],[1300,1022,238,525,704,1318,540,118,123,25,21,449]),
  (scl [-3,49,-13],[236,725,1064,314,251,245,355,1067,1068,1126,795,641,18,1392,1383,1384,1386,1387,25,316,1388]),
  (scl [-46,41,44,40],[526,1383]),
  (scl [-47,41,-224,44,-2,-13],[238,1300,1022,1382,239,1044,380,500,502,251,449,1384,21,544,118,20]),
  (scl [8,-2,49,-13],[236,238,1300,1022,1382,239,1044,380,500,502,1064,799,599,411,725,314,251,245,1066,18,1392,1394,1395,1387,425,528,597,21,128,118,24,20,544]),
  (scl [-227,-224,-8,-2,237,-13],[1300,1022,1382,239,125,118,136,20,1231]),
  (scl [-224,-2,49,237,-13],[238,1396,1044,380,500,1064,799,599,411,1397,21,449,590,597,1387]),
  (scl [-20,-2,49,80,237,-13],[1382,239,1300,1022,1064,1396,634,1044,380,500,477,799,599,411,308,487,246,449,588,590,598,1109,597,457,1101,30,25,476,361,20,650,199,209,32,23,349]),
  (scl [-232,-227,-8,-2,237,-13],[1300,1022,1382,239,215,184,228,20,1231]),
  (scl [-46,-227,-8,-2,34,80,237,-13],[1382,239,1300,1022,1044,477,304,359,1064,634,799,599,411,1372,487,246,260,459,525,972,20,716,737,191,189,178,23,522,1077,793,1063,4,729,29,458,30,1079,1080,550,1081,32]),
  (scl [-226,-47,-227,-8,-2,34,237,-13],[1300,1022,726,437,434,1044,477,304,359,1064,634,799,599,411,1372,487,246,191,189,178,1231,23,716,1077,520,793,1063,736,1,29,792,737]),
  (scl [-47,49,237,-13,223],[238,235,1382,239,1300,1022,524,482,483,1393,17,1396,1372,1391,1399,21,1400,1341,1398,1044,477,304,1064,799,599,411,308,434,437,726,1402,1318,20,737,1335,1230,1019,214,218,1332]),
  (scl [-17,-35,-8,-2,80,237,-13],[1064,634,1044,310,1334]),
  (scl [49,237,-13,223],[235,238,1382,239,1300,1022,1372,1391,524,483,482,308,1393,17,1396,1399,21,1400,1401,1403,25,592,796,996,540,727,1404,20,716,189,29]),
  (scl [-74,-34,80,237,-13],[1020,723,30]),
  (scl [75,78,-226,-142,74,77,73,76],[238,1300,1022,675,29,21,189]),
  (scl [-20,102,66,68,67,71,70,78,-226,-144,-2,-44,69,-49,-13],[1300,1022,1270,1044,481,552,1083,484,598,692,626,650,32,211,28,686,687,688,689,35]),
  (scl [17,-226,-2,-8,74,-49,76,-13],[238,1300,1022,359,1032,1044,1064,634,1034,481,552,440,439,484,716,971,744,731,470,363,1407,270,831,730,745,1013,1408,21,191,188,28,733,734,735,32]),
  (scl [-17,-2,-8,-34,80,237,-13],[1044,359,1333,605,1101]),
  (scl [-8,237,-13,223],[1382,239,1372,1391,1405,481,1406,524,483,1239,1410,20,1409]),
  (scl [-226,-224,44,41,43,45,40],[1300,1022,238,118,122,21,24,683]),
  (scl [-20,78,-2,-224,44,-49,40],[1300,1022,1044,1120,426,423,598,1109,683,626,650,24,32,142])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-2,-224,44,74,-49,76,-13],[239,1382,238,1300,1022,251,423,426,1120,1412,20,440,439,1044,506,508,1413,21,134,128,29,24,507]),
  (scl [61,-42,236,-17,74,77,73,76,-13],[508,507,29]),
  (scl [237,-13,223],[236,1382,239,235,238,1300,1022,725,524,483,482,314,251,245,1372,1391,1405,423,426,439,440,1120,481,1406,1411,1066,18,1412,20,441,1414,17,1389,495,494,21,134,128,24,1415,1071,1072,1073,1070,1074,8]),
  (scl [44,-49,-237,11,-24,10,40,9],[236,1300,1022,238,1120,426,423,634,18,135,141,21,24,683]),
  (scl [-20,-2,-8,-49,-13],[1382,239,1044,477,1064,246,589,1101,596,476,798,20,1409]),
  (scl [-104,-141,-37,-2,-8,-13],[1270,1083,760,751,758,759,761,35]),
  (scl [-49,-13,223],[238,1300,1022,1382,239,1416,725,524,483,1064,314,251,245,481,1417,1066,1239,359,1044,1032,1418,21,232,231,190,20,441,310,1028,1030,1029,547,3,757,762,620,1419,32,752,753,754,755,756,34]),
  (scl [-17,-8,39,38,36,-142,34,-237,-13],[238,1300,1022,487,246,310,447,605,1101,21,219,231,23,1229]),
  (scl [-13,223],[235,1382,239,1300,1022,238,1064,482,483,524,1416,1420,308,1393,17,1044,411,599,799,1396,1421,20,190,208,212,205,21,1247]),
  (scl [-232,-20,-226,80,-61,13],[1300,1022,237,588,430,154,208,19,30,594]),
  (scl [-20,34,17,-8,223],[239,1382,237,1300,1022,20,357,358,1239,1044,380,500,1174,359,1032,1422,1137,315,430,449,590,597,683,1024,675,354,1423,1233,25,19,423,653,1120,153,152,24,370,435,684,23,1077,793,678,679,680,5]),
  (scl [-49,225,-8,13],[237,1118,259,19,1226]),
  (scl [-15,49,231,232,44,-8],[823,824,873,951,1226,25,285,1008,425,24]),
  (scl [-37,-48,-14,49,76,-226,-2,-8],[796,592,1122,321,359,1032,1044,381,360,1407]),
  (scl [-105,-78,68,-38,72,-48,69,64,-14,235,70,-144,-142],[1210,1014,1209,1203,28]),
  (scl [-67,105,-78,-48,240,-14,-144,-142],[1206,1204,1205,32]),
  (scl [-48,240,-14,49,76,230,235,34,17,-2,-8],[239,1382,1122,321,548,359,1032,382,395,1039,1014,343,1044,971,744,20,315,592,796,915,1427,1046,23,400,993,1210,1407,1206,1428,1429,28,1207,1208,32]),
  (scl [-47,77,64,-14,231,236,235,237,70,-144,-2,44],[382,1014,467,396,1372,1044,1174,266,437,726,816,815,1313,30,267,1202,28,339,1046,29,381]),
  (scl [34,17,-8,223],[239,1382,238,237,1300,1022,357,358,1239,1044,971,744,20,359,1032,1422,1137,1424,21,1341,190,184,188,189,178,180,1372,1425,1426,19,468,1122,395,321,1431,191,25,1430]),
  (scl [17,-8,223],[1382,239,237,1300,1022,238,357,358,1239,359,1422,1137,20,1432,286,331,436,855,964,809,633,19,1341,153,21,24,683]),
  (scl [-8,223],[237,238,1300,1022,1422,357,358,1137,1239,1044,380,500,1433,252,253,254,256,260,637,605,1026,19,407,1341,633,21,449,597,683,598,1109,650,24,172,173,25,32,626]),
  (scl [-231,48,-225,8],[238,1300,1022,1382,239,236,1341,21,590,449,258,172,109,153,25,20,1048,255,18]),
  (scl [44,45,40,41,231,43,-20],[683,24]),
  (scl [-49,-17,-2,-225,223],[238,236,1300,1022,1341,21,1044,675,354,1434,592,1435,252,253,605,350,1436,681,1422,690,791,444,1108,1138,551,504,631,632,255,353,623,1109,1174,598,588,258,1048,626,448,595,18,441,112,111,113,108,114,30,32,601,650,649,674,1131,442,604,23,438,1056,1057,445,614,1051,1052,1053,1054,1055,853,27,33,1050]),
  (scl [-17,-2,-225,223],[238,1300,1022,236,1341,21,1044,675,592,1174,1103,590,588,449,258,1434,255,1437,25,110,176,18,30,1007,601]),
  (scl [-2,14,-225,223],[238,1382,239,1300,1022,236,1341,21,590,449,258,1434,1044,598,1109,675,592,1438,20,157,101,154,25,1142,626,18,32,830,650]),
  (scl [-142,-44,5,2,6,223],[235,1103,706,17,420]),
  (scl [-4,-80,-37,-44,-10,-49,-20],[420,1123])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-49,230,236,231,224,237,2,14,-20,223],[236,235,258,1320,1372,651,589,588,1434,423,426,439,440,653,1120,1142,18,668,800,1133,802,1436,332,457,624,23,1440,682,30,1441,17,825,1115,29]),
  (scl [-226,14,-225,223],[238,1300,1022,235,236,1439,1341,21,651,590,449,258,1434,156,101,153,154,155,152,1320,1442,25,425,1113,697,698,797,17,366,420,1132,808,836,1006,1125,711,18,1436,668,1124,284,23]),
  (scl [-9,14,-225,223],[238,239,1382,235,1300,1022,1443,20,638,253,1318,1439,1341,21,651,590,589,449,1434,366,1142,1176,17,1111,1113,1115,1116,1112,1435,25,1436,171,175,176,332,643,681,457,1311,1372,648,441,29,1040,612,1105,1106,495,644,645,1017,7]),
  (scl [-3,231,232,237,9,-17,41,-20],[253,590,588,449,985,1113,1104,601,25,30,426,749,1436,268,681]),
  (scl [14,-225,223],[238,1382,239,236,1300,1022,235,1341,21,651,590,449,258,1434,1439,1443,1318,20,255,638,1444,18,112,110,109,1445,17,1110,1225,1314,25,593]),
  (scl [-225,223],[238,1382,239,1022,236,1300,1434,1341,21,258,1446,254,322,1122,20,157,101,153,154,18,1234,327,1237]),
  (scl [231,-9,-20,223],[239,1382,237,1300,1022,1422,1447,430,19,1122,327,653,426,1036,693,254,20,467,466,396,343,331,1434,1237,1436,1044,598,694,1045,626,332,1163,457,1109,613,335,650,32,201,23,462,837,383,388,14]),
  (scl [-2,240,235,-9,-14,-20],[1122,327,657,1014,1044,600,598,811,647,626,1109,655,656,984,32,28,650,339]),
  (scl [-9,-20,223],[237,239,1382,1022,235,1300,1422,1447,430,19,254,20,1122,418,651,589,1434,366,327,330,440,1448,203,204,205,206,1372,1449,17,1115,1236,29]),
  (scl [-20,223],[237,1382,239,236,1022,1300,235,1447,1434,1422,258,430,449,590,651,19,254,322,396,418,467,20,1450,18,122,123,124,1234,1237,25,425,1113,698,591,1412,17,420]),
  (scl [-17,223],[237,1447,1422,254,256,19]),
  (scl [-44,-3,-48,-15,223],[236,239,1382,238,1022,1300,1451,21,1452,20,118,820,1434,1160,18,324,996,797,796,592,987,1226,964,872,190,1372,178,189,332,397,1005,23,29,1040,495,1211]),
  (scl [-163,-78,-45,-3,-9,-15,240],[1212,1213,1214,1215,32]),
  (scl [-3,-48,-15,223],[236,239,1382,238,1022,1300,1451,21,1452,20,118,820,1434,1160,18,705,324,996,797,796,592,425,987,964,951,873,872,190,1372,180,178,189,191,1453,24,284,962,29,1454,495,23,991,990,1216,1217,32]),
  (scl [-45,38,-78,-2,-9,36,-15,230],[324,987,964,872,284,1000,23]),
  (scl [-48,-15,223],[239,1382,238,1022,1300,236,235,1451,21,1452,20,118,820,1320,987,1226,964,951,873,872,819,190,1372,180,178,189,188,1434,425,592,796,797,1160,996,988,18,324,657,705,1455,17,1007,1044,811,1045,393,394,998,950,666,667,29,339,1201,28,1001,1456,24,397,1040,23]),
  (scl [-2,14,223],[236,237,239,1382,238,1022,1300,1451,21,1452,20,118,1422,1447,19,820,1434,184,824,823,1457,25,1142,18,440,439,1226,190,1372,189,998,830,829,353,29]),
  (scl [78,14,223],[236,237,239,1382,238,1022,1300,235,1458,1451,21,1452,20,118,1422,1447,19,820,1434,184,824,823,1457,25,1142,18,440,439,1320,1226,819,190,1372,189,1010,17,1139,1002,29,271]),
  (scl [14,223],[239,1382,1022,238,1300,237,236,235,1451,21,1452,20,180,178,184,118,1447,1434,1422,19,819,820,823,824,872,873,951,964,1226,987,1320,1457,25,423,426,653,1142,18,800,1133,1141,24,332,23,1159,1458,1459,1005,1166,17,1164,1162,1165,883,1161,1156,10]),
  (scl [-37,-44,-3,223],[236,239,1382,238,1022,1300,1451,21,1452,20,118,1460,337,1434,322,18,695,1122,327,191,190,462,495,699,700,376,1219,927,2,1191,1183,926,30,1079,1185,1186,1184,32]),
  (scl [-78,-3,223],[236,239,1382,238,1022,1300,1460,1122,664,667,551,1451,21,1452,20,118,337,1434,322,18,392,1114,652,1043,327,653,693,1035,466,343,334,331,178,187,192,660,663,1131,1461,848,377,23,1059,328,368,935,936,27,1188,1189,1190,34]),
  (scl [-3,223],[236,239,1382,238,1022,1300,1460,1122,1451,21,1452,20,118,337,1434,322,18,327,653,440,426,1036,693,330,467,466,396,343,331,190,1372,180,178,189,191,1462,1218,24,432,803,29,1196,23,495,1192,1194,1195,1193,32]),
  (scl [-42,78,223],[235,236,239,1382,238,1022,1300,1460,986,1451,21,1452,20,118,337,1434,322,18,366,418,1463,17,1044,1122,327,653,440,693,330,466,343,331,190,1372,178,189,191,432,803,29,730,899,1013,23,1200,1199,1198,32]),
  (scl [-104,-161,223],[235,236,239,1382,238,1022,1300,1460,986,1451,21,1452,20,118,337,1434,322,18,366,418,1463,17,1044,1174,190,1079,1181,30]),
  (scl [-103,-161,223],[235,236,239,1382,238,1022,1300,1460,986,1451,21,1452,20,118,337,1434,322,18,366,418,1463,17,1044,1174,190,1185,1180,30]),
  (scl [-74,223],[235,236,239,1382,238,1022,1300,1460,986,1451,21,1452,20,118,337,1434,322,18,366,418,1463,17,1044,1174,1122,190,1020,833,30]),
  (scl [78,223],[235,236,239,1382,238,1022,1300,1467,1460,986,1451,21,1452,20,118,337,1434,322,18,366,418,1463,17,1044,1122,327,653,440,426,1036,693,330,467,466,396,343,331,190,1372,180,178,189,191,1464,24,332,29,730,1018,1013,23,462,383,1465,1466,1187,32]),
  (scl [223],[238,1382,239,1300,1022,236,235,1434,1451,21,1452,20,118,188,178,180,1460,322,331,337,343,396,418,466,467,1122,986,1014,18,366,657,327,693,1036,426,653,1463,17,1007,1044,694,811,656,1468,339,340,335,24,268,432,790,28,23,1197])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-14,75,-9,-78],[1382,239,1469,1022,238,1300,705,642,324,254,331,467,1122,1036,373,20,327,693,402,67,68,61,71,426,653,21,588,1236,675,1436,682,332,457,30,23,710,462,703,665,702]),
  (scl [-226,14,13],[1300,1022,1469,237,238,51,61,19,21,430]),
  (scl [75,-9,-78],[1382,239,237,1300,1469,1022,238,245,1470,1142,1471,1318,20,256,1176,648,19,1341,56,55,21,1314,681]),
  (scl [9,10,8,11,224],[236,18]),
  (scl [15,225,14,13],[237,19]),
  (scl [17,226],[239,1382,20]),
  (scl [227,20],[238,21]),
  (scl [123,126,122,124,125,121],[1270,35]),
  (scl [-224,-225],[1469,1022,1300,37]),
  (scl [-226,-224],[1469,1022,1300,39]),
  (scl [-224,-227],[1469,1022,1300,42]),
  (scl [-231,-224],[1022,1469,1300,44]),
  (scl [-232,-224],[1022,1469,1300,45]),
  (scl [-236,-224],[1022,1469,1300,46]),
  (scl [-224,-237],[1022,1469,1300,47]),
  (scl [-240,-224],[1022,1469,1300,48]),
  (scl [-231,-225],[1022,1469,1300,55]),
  (scl [-232,-225],[1022,1469,1300,56]),
  (scl [-226,-227],[1469,1022,1300,61]),
  (scl [-230,-226],[1022,1469,1300,67]),
  (scl [-231,-226],[1022,1469,1300,68]),
  (scl [-232,-226],[1022,1469,1300,69]),
  (scl [-236,-226],[1022,1300,1469,70]),
  (scl [-237,-226],[1022,1300,1469,71]),
  (scl [-240,-226],[1022,1300,1469,72]),
  (scl [-230,-227],[1022,1469,1300,75]),
  (scl [-232,-227],[1022,1469,1300,78]),
  (scl [-235,-227],[1022,1300,1469,81])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-236,-227],[1022,1300,1469,82]),
  (scl [-237,-227],[1022,1300,1469,83]),
  (scl [-240,-227],[1022,1300,1469,84]),
  (scl [-232,-230],[1022,1469,1300,92]),
  (scl [-231,-232],[1022,1469,1300,93]),
  (scl [-232,-237],[1022,1300,1469,94]),
  (scl [-240,-232],[1022,1300,1469,95]),
  (scl [-235,-237],[1022,1300,1469,97]),
  (scl [-236,-237],[1022,1300,1469,98]),
  (scl [-17,39,49,48,36,38,-13,35,47],[1300,1469,1265]),
  (scl [14,48,-9],[245,1142,1471,1475,256,260,1474,1341,1487,1476,25,449]),
  (scl [-9,-78],[705,1472,354,592,1508,254,467,1122,1036,1475,327,847,1490,1488,1493,1476,588,1436,30,681,682,676]),
  (scl [-14,48,9],[254,337,468,1122,1475,1479,1491,1488,1291,25,1476,449]),
  (scl [-226,-20,-75,9],[590,449,258,592,1510,1479,1491,1471,25,314,1473,1096,1418,507,300]),
  (scl [-42,-8,-17,-20,-78],[683,617,1137,361,508,1101,1033]),
  (scl [-8,45,-20,-75,-78],[1509,1511,1475,253,1318,430,592,1510,354,1512,1096,681,1474,1436,1486]),
  (scl [45,-20,-75,-78],[1509,1511,1475,255,253,1318,430,258,592,1510,354,1513,1473,1478,1481,1474,1436,1066]),
  (scl [-20,-75,-78],[592,1509,258,449,590,1511,1475,255,1514,423,1026,25,1473,1482]),
  (scl [-75,-78],[1509,592,1510,1515,1476,1341,1499,1480,1488,1495,1500,1475,255,256,527,1473,1474,1231,508,300]),
  (scl [-227,-78],[1509,1341,1499,1480,1488,1495,1500,1475,254,255,256,527,1473,1474,1231,508,300]),
  (scl [-17,-8,-78],[1516,1517,1476,675,1033,430,252,253,254,648,1026,508,681,1474,1487,1486,1314,1436,426]),
  (scl [13,-8,-78],[1518,1475,1490,1517,1476,1509,1471,1137,396,467,1510,683,425,591,24]),
  (scl [-8,-78],[1516,1517,1476,675,590,588,449,1518,1475,1491,1493,1519,1064,1083,1096,361,528,25,481,682,30,1084,1098,1099,1097,1100,1477]),
  (scl [-10],[255,314,322,1475,1471]),
  (scl [-49,-78],[1521,1517,1476,1516,1520,258,1509,1473,1479,1475,648,681,253,1318,1481,423,426,1436]),
  (scl [-78],[1521,1509,1517,1476,258,430,449,588,590,1520,1473,1484,1485,1478,1479,1482,1475,254,1474,1522,25,540,807,1082,569,749,539,30,601,503,602,32]),
  (scl [-13,8,-48,-20],[1521,1523,996,592,589,258,245,540,1473,727,1484,1483,1372,29]),
  (scl [8,-45,-48,-20],[1521,591,430,258,1524,1471,1474,1475,1478,1176,1473])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-45,-48,-20],[1130,591,1525,1026,296,1475,1471]),
  (scl [-226,44,13,-48,-20],[1526,425,1490,1471,396,467,1436]),
  (scl [13,-8,232,-48,-20],[1526,992,430,1137,1527,1318,1475,254,1314,1474,1486]),
  (scl [-8,232,-20,-48],[1528,1096,528]),
  (scl [-42,13,-48],[603,856,1475,1471]),
  (scl [232,-48,-20],[1526,992,430,1529,1524,1530,681,1527,1318,1475,254,1314,1474,1486]),
  (scl [-48,-20],[425,1526,1531,1491,1502,1318,1475,253,593,1436]),
  (scl [-232,-17,-20],[1521,1532,254,1508,588,449,430,258,1503,1504,1501,1482,1487,1473,1474,1024,1231,300,1025,1023,1096,444,268,432,477,749,1507,30,682]),
  (scl [-13,-8,-17,-20],[1523,449,1532,590,1533,25,440,439,646,588,1064,484,1075,1034,1096,1418,481,634,268,442,441,303,851,749,1076,499,477,505,502,682,509,513,30,514,1505,1506,28,1277]),
  (scl [-8,226,-20],[449,1532,590,1475,1533,25,426,423,253,1318,1534,1425,1137,1486,1436]),
  (scl [226,-20],[1521,1532,590,449,430,258,1318,1475,253,254,1508,1533,25,423,426,1535,1473,1478,1481,1474,1436,1066]),
  (scl [-20],[1523,449,588,589,590,1532,1536,1489,1490,1491,1493,1492,1494,25,1372,423,426,439,440,653,1120,29,835,1511,324,642,705,1508,662,1436,1122,332,457,847,23,30,462,1049,1181,1182,1180,32]),
  (scl [227],[1537,1476]),
  (scl [-225],[1538,1341]),
  (scl [-235],[1538,1497]),
  (scl [-236],[1538,1498]),
  (scl [-237],[1538,1499]),
  (scl [-224],[1538,1480]),
  (scl [-232],[1538,1496]),
  (scl [-226],[1538,1488]),
  (scl [-230],[1538,1495]),
  (scl [-240],[1538,1500]),
  (scl [-76],[1542,1372]),
  (scl [17],[1545,1475]),
  (scl [-14],[1549,254]),
  (scl [-15],[1549,256]),
  (scl [-11],[1549,527]),
  (scl [-65],[1549,646])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [13],[1550,1539,1551,1474]),
  (scl [-9],[1554,245]),
  (scl [24],[1554,1064]),
  (scl [-64],[1554,484]),
  (scl [-62],[1554,1075]),
  (scl [8],[1555,1543,1552,1521,1473]),
  (scl [-39],[1556,1559,398]),
  (scl [44],[1556,1559,634]),
  (scl [-38],[1556,1559,250]),
  (scl [-2],[1559,1542,1549,1547,1554,1546,1231]),
  (scl [-69],[1559,1554,1034]),
  (scl [-36],[1561,1549,1554,287]),
  (scl [-59],[1561,1563,1559,851]),
  (scl [-70],[1566,1549,1554,505]),
  (scl [-75,-49],[1541,1523,1558,1559,1549,1554,1553,1540,1564,1557,1567,481,441,1028,1076,303,499,502,513,439,440,1277,509,270,745,28]),
  (scl [-74],[1549,1539,1542,1544,1545,535,1331]),
  (scl [-49],[1569,1523,1548,1541,439,440,1568,29]),
  (scl [-34],[1570,1554,308]),
  (scl [35],[1571,1549,1565,1546,1554,1560,1562,1230]),
  (scl [-75],[1572,1554,542]),
  (scl [-73],[1572,1554,727]),
  (scl [-77],[1572,1554,728]),
  ([],[1573,1574,1541,1548,1523,1569,1575,29])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19].flatten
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
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L00000010
namespace FLTrial.K9L00000010
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,4,5,6,7,9,10] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨156,-1⟩,⟨155,-2⟩],
  .ray [0,3,4,5,6,7,8,9,10] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨165,-1⟩,⟨166,-3⟩,⟨167,-1⟩],
  .ray [0,2,3,4,5,6,7,8,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨146,-2⟩,⟨175,-1⟩],
  .ray [0,2,3,4,5,6,7,10,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,3,4,5,6,9,10,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,3,4,5,6,7,8,9,11] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨165,-1⟩,⟨166,-3⟩,⟨181,-1⟩],
  .ray [0,3,4,5,6,7,8,10,11] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨165,-1⟩,⟨182,-1⟩,⟨181,-1⟩],
  .ray [0,3,4,5,6,7,9,10,11] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨181,-1⟩],
  .ray [0,3,4,6,7,8,9,10,11] [⟨161,-1⟩,⟨142,-3⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨181,-1⟩],
  .ray [0,4,5,6,7,8,9,10,11] [⟨187,-1⟩,⟨188,-2⟩,⟨189,-1⟩,⟨190,-4⟩,⟨191,-1⟩,⟨192,-2⟩,⟨193,-1⟩],
  .ray [0,2,3,4,5,6,7,8,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨146,-2⟩,⟨201,-2⟩],
  .ray [0,3,4,5,6,7,8,10,12] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨165,-1⟩,⟨182,-1⟩,⟨206,-3⟩],
  .ray [0,3,4,5,6,7,9,10,12] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨206,-3⟩],
  .ray [0,3,4,6,7,8,9,10,12] [⟨161,-1⟩,⟨142,-3⟩,⟨185,-1⟩,⟨184,-1⟩,⟨183,-3⟩,⟨182,-1⟩,⟨206,-3⟩],
  .ray [0,3,5,6,8,9,10,11,12] [⟨186,-1⟩,⟨142,-3⟩,⟨210,-1⟩,⟨144,-3⟩,⟨208,-1⟩,⟨207,-1⟩,⟨206,-3⟩],
  .ray [0,4,5,6,7,8,9,10,12] [⟨187,-1⟩,⟨188,-2⟩,⟨189,-1⟩,⟨190,-4⟩,⟨191,-1⟩,⟨192,-2⟩,⟨211,-4⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .fresh 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,2,4,5],
  .capacity [0,1,2,5,10],
  .capacity [0,1,3,4,5],
  .capacity [0,1,3,5,10],
  .capacity [0,1,4,5,8],
  .capacity [0,1,4,5,9],
  .capacity [0,1,4,5,10],
  .capacity [0,1,4,5,20],
  .capacity [0,1,5,8,10],
  .capacity [0,1,5,9,10],
  .capacity [0,1,5,10,13],
  .capacity [0,1,5,10,14],
  .capacity [0,1,5,10,17]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,1,5,10,20],
  .capacity [0,2,3,4,5],
  .capacity [0,2,3,5,10],
  .capacity [0,2,4,5,8],
  .capacity [0,2,4,5,9],
  .capacity [0,2,4,5,10],
  .capacity [0,2,5,8,10],
  .capacity [0,2,5,9,10],
  .capacity [0,2,5,10,20],
  .capacity [0,3,4,5,7],
  .capacity [0,3,4,5,8],
  .capacity [0,3,4,5,9],
  .capacity [0,3,4,5,10],
  .capacity [0,3,4,5,11],
  .capacity [0,3,4,5,12],
  .capacity [0,3,4,5,13]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,3,4,5,14],
  .capacity [0,3,4,5,17],
  .capacity [0,3,5,7,10],
  .capacity [0,3,5,8,10],
  .capacity [0,3,5,9,10],
  .capacity [0,3,5,10,13],
  .capacity [0,3,5,10,14],
  .capacity [0,3,5,10,17],
  .capacity [0,3,5,10,20],
  .capacity [0,4,5,7,9],
  .capacity [0,4,5,7,10],
  .capacity [0,4,5,8,10],
  .capacity [0,4,5,8,20],
  .capacity [0,4,5,9,10],
  .capacity [0,4,5,9,17],
  .capacity [0,4,5,10,11]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,4,5,10,12],
  .capacity [0,4,5,10,13],
  .capacity [0,4,5,10,14],
  .capacity [0,4,5,10,17],
  .capacity [0,4,5,10,19],
  .capacity [0,4,5,10,20],
  .capacity [0,4,5,11,14],
  .capacity [0,4,5,12,14],
  .capacity [0,4,5,12,17],
  .capacity [0,4,5,13,14],
  .capacity [0,4,5,14,20],
  .capacity [0,5,7,9,10],
  .capacity [0,5,8,9,10],
  .capacity [0,5,9,10,14],
  .capacity [0,5,9,10,17],
  .capacity [0,5,10,11,14]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,5,10,12,14],
  .capacity [0,5,10,13,14],
  .capacity [0,5,10,13,20],
  .capacity [1,2,3,4,5],
  .capacity [1,2,3,5,10],
  .capacity [1,2,4,5,7],
  .capacity [1,2,4,5,8],
  .capacity [1,2,4,5,9],
  .capacity [1,2,4,5,10],
  .capacity [1,2,4,5,14],
  .capacity [1,2,4,5,20],
  .capacity [1,2,5,7,10],
  .capacity [1,2,5,8,10],
  .capacity [1,2,5,9,10],
  .capacity [1,2,5,10,11],
  .capacity [1,2,5,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [1,2,5,10,17],
  .capacity [1,2,5,10,18],
  .capacity [1,2,5,10,20],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,10],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,20],
  .capacity [1,3,5,7,10],
  .capacity [1,3,5,8,10],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,10,17],
  .capacity [1,4,5,7,10],
  .capacity [1,4,5,7,20],
  .capacity [1,4,5,8,9],
  .capacity [1,4,5,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,4,5,8,11],
  .capacity [1,4,5,8,14],
  .capacity [1,4,5,8,20],
  .capacity [1,4,5,9,10],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,10,13],
  .capacity [1,4,5,10,14],
  .capacity [1,4,5,10,17],
  .capacity [1,4,5,10,20],
  .capacity [1,5,7,9,10],
  .capacity [1,5,8,9,10],
  .capacity [1,5,8,10,13],
  .capacity [1,5,8,10,14],
  .capacity [1,5,8,10,17],
  .capacity [1,5,10,14,20],
  .capacity [2,3,4,5,7]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [2,3,4,5,8],
  .capacity [2,3,4,5,9],
  .capacity [2,3,4,5,10],
  .capacity [2,3,4,5,12],
  .capacity [2,3,4,5,13],
  .capacity [2,3,4,5,14],
  .capacity [2,3,4,5,20],
  .capacity [2,3,5,7,10],
  .capacity [2,3,5,8,10],
  .capacity [2,3,5,9,10],
  .capacity [2,3,5,10,13],
  .capacity [2,3,5,10,14],
  .capacity [2,3,5,10,17],
  .capacity [2,3,5,10,20],
  .capacity [2,4,5,7,10],
  .capacity [2,4,5,8,9]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [2,4,5,8,10],
  .capacity [2,4,5,8,14],
  .capacity [2,4,5,9,10],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,9,20],
  .capacity [2,4,5,10,13],
  .capacity [2,4,5,10,14],
  .capacity [2,4,5,10,17],
  .capacity [2,4,5,10,20],
  .capacity [2,4,5,14,20],
  .capacity [2,5,7,9,10],
  .capacity [2,5,8,9,10],
  .capacity [2,5,8,10,17],
  .capacity [2,5,8,10,20],
  .capacity [2,5,9,10,13],
  .capacity [2,5,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,5,9,10,20],
  .capacity [3,4,5,7,10],
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,8,10],
  .capacity [3,4,5,8,13],
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,20],
  .capacity [3,4,5,9,10],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,20],
  .capacity [3,4,5,10,11],
  .capacity [3,4,5,10,12],
  .capacity [3,4,5,10,13],
  .capacity [3,4,5,10,14],
  .capacity [3,4,5,10,17],
  .capacity [3,4,5,10,19]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [3,4,5,10,20],
  .capacity [3,4,5,12,14],
  .capacity [3,4,5,13,14],
  .capacity [3,4,5,13,20],
  .capacity [3,4,5,14,17],
  .capacity [3,4,5,17,20],
  .capacity [3,5,7,9,10],
  .capacity [3,5,7,10,14],
  .capacity [3,5,7,10,17],
  .capacity [3,5,7,14,20],
  .capacity [3,5,8,10,12],
  .capacity [3,5,8,10,13],
  .capacity [3,5,8,10,14],
  .capacity [3,5,8,10,17],
  .capacity [3,5,8,10,20],
  .capacity [3,5,9,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [3,5,9,10,17],
  .capacity [3,5,9,10,20],
  .capacity [3,5,10,12,17],
  .capacity [3,5,10,14,17],
  .capacity [3,5,10,17,20],
  .capacity [4,5,7,8,10],
  .capacity [4,5,7,9,10],
  .capacity [4,5,7,9,14],
  .capacity [4,5,7,10,11],
  .capacity [4,5,7,10,13],
  .capacity [4,5,7,10,14],
  .capacity [4,5,7,10,17],
  .capacity [4,5,7,10,20],
  .capacity [4,5,8,10,14],
  .capacity [4,5,8,10,17],
  .capacity [4,5,8,14,20]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [4,5,9,10,13],
  .capacity [4,5,9,10,14],
  .capacity [4,5,9,10,16],
  .capacity [4,5,9,10,17],
  .capacity [4,5,9,14,20],
  .capacity [4,5,10,13,14],
  .capacity [4,5,10,14,17],
  .capacity [4,5,10,14,19],
  .capacity [4,5,10,14,20],
  .capacity [4,5,10,17,20]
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
noncomputable def units : List Lit := scl [-1,-7,-12,-19,-16,-21,28,-51]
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

end FLTrial.K9L00000010

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L00000010_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L00000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L00000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L00000010_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L00000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L00000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L00000010_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L00000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L00000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L00000010_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L00000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L00000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L00000010_16 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L00000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 16 = true ↔ a 1 + a 5 = a 6 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L00000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(5,1),(6,-1)] (by decide) ⟨16,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L00000010_21 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L00000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 21 = true ↔ a 1 + a 7 = a 8 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L00000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(7,1),(8,-1)] (by decide) ⟨21,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L00000010_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L00000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L00000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L00000010_51 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9L00000010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 51 = true ↔ a 1 + a 8 = a 2 + a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9L00000010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(7,-1),(8,1)] (by decide) ⟨51,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L00000010 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (a 1 + a 5 = a 6) ∧ ¬ (a 1 + a 7 = a 8) ∧ a 1 + a 4 = a 2 + a 3 ∧ ¬ (a 1 + a 8 = a 2 + a 7))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := hb
  apply FLTrial.K9L00000010.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,false), (19,false), (16,false), (21,false), (28,true), (51,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9L00000010_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9L00000010_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9L00000010_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9L00000010_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9L00000010_16 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c5 ((br_K9L00000010_21 a h0).1 h))
  · exact (br_K9L00000010_28 a h0).2 c6
  · exact Bool.eq_false_iff.2 (fun h => c7 ((br_K9L00000010_51 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1_H3_R1.H3 := FLTrial.Step.S9_K9L00000010
