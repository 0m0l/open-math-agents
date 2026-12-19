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
namespace FLTrial.K9RefinedL00010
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
  scl [-127,-160,-159,-158,-157,-176,-175],
  scl [-127,-160,-159,-158,-157,-176,-201],
  scl [-180,-128,-179,-178,-177,-202,-201],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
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
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [242,116,117,118,119,120]
]
noncomputable def baseTableC1 : List Clause := [
  scl [243,121,122,123,124,125,126],
  scl [-223,-224,-225,-226,-228],
  scl [-223,-224,-225,-226,-229],
  scl [-223,-224,-225,-226,-230],
  scl [-223,-224,-225,-226,-231],
  scl [-223,-224,-225,-226,-232],
  scl [-223,-224,-225,-226,-233],
  scl [-223,-224,-225,-226,-234],
  scl [-223,-224,-225,-226,-235],
  scl [-223,-224,-225,-226,-236],
  scl [-223,-224,-225,-226,-237],
  scl [-223,-224,-225,-226,-240],
  scl [-223,-224,-225,-226,-243],
  scl [-223,-224,-225,-228,-229],
  scl [-223,-224,-225,-228,-230],
  scl [-223,-224,-225,-228,-231],
  scl [-223,-224,-225,-228,-232],
  scl [-223,-224,-225,-228,-233],
  scl [-223,-224,-225,-228,-236],
  scl [-223,-224,-225,-228,-237]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-224,-225,-228,-239],
  scl [-223,-224,-225,-228,-243],
  scl [-223,-224,-225,-229,-237],
  scl [-223,-224,-225,-230,-237],
  scl [-223,-224,-225,-231,-232],
  scl [-223,-224,-225,-232,-233],
  scl [-223,-224,-225,-232,-237],
  scl [-223,-224,-225,-233,-237],
  scl [-223,-224,-225,-237,-240],
  scl [-223,-224,-226,-228,-229],
  scl [-223,-224,-226,-228,-230],
  scl [-223,-224,-226,-228,-231],
  scl [-223,-224,-226,-228,-232],
  scl [-223,-224,-226,-228,-233],
  scl [-223,-224,-226,-228,-234],
  scl [-223,-224,-226,-228,-235],
  scl [-223,-224,-226,-228,-236],
  scl [-223,-224,-226,-228,-237],
  scl [-223,-224,-226,-228,-240],
  scl [-223,-224,-226,-230,-232]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-224,-226,-231,-233],
  scl [-223,-224,-226,-231,-235],
  scl [-223,-224,-226,-231,-236],
  scl [-223,-224,-226,-231,-237],
  scl [-223,-224,-226,-232,-233],
  scl [-223,-225,-226,-228,-229],
  scl [-223,-225,-226,-228,-230],
  scl [-223,-225,-226,-228,-231],
  scl [-223,-225,-226,-228,-232],
  scl [-223,-225,-226,-228,-233],
  scl [-223,-225,-226,-228,-234],
  scl [-223,-225,-226,-228,-235],
  scl [-223,-225,-226,-228,-236],
  scl [-223,-225,-226,-228,-237],
  scl [-223,-225,-226,-228,-240],
  scl [-223,-225,-226,-228,-243],
  scl [-223,-225,-226,-229,-230],
  scl [-223,-225,-226,-229,-231],
  scl [-223,-225,-226,-229,-232],
  scl [-223,-225,-226,-229,-233]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-225,-226,-230,-231],
  scl [-223,-225,-226,-230,-232],
  scl [-223,-225,-226,-230,-233],
  scl [-223,-225,-226,-230,-234],
  scl [-223,-225,-226,-230,-235],
  scl [-223,-225,-226,-230,-236],
  scl [-223,-225,-226,-230,-237],
  scl [-223,-225,-226,-231,-232],
  scl [-223,-225,-226,-231,-233],
  scl [-223,-225,-226,-231,-234],
  scl [-223,-225,-226,-231,-235],
  scl [-223,-225,-226,-231,-236],
  scl [-223,-225,-226,-231,-237],
  scl [-223,-225,-226,-232,-233],
  scl [-223,-225,-226,-233,-234],
  scl [-223,-225,-226,-233,-235],
  scl [-223,-225,-226,-233,-236],
  scl [-223,-225,-226,-233,-237],
  scl [-223,-225,-228,-229,-231],
  scl [-223,-225,-228,-229,-233]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-225,-228,-229,-237],
  scl [-223,-225,-228,-230,-231],
  scl [-223,-225,-228,-230,-232],
  scl [-223,-225,-228,-230,-233],
  scl [-223,-225,-228,-230,-234],
  scl [-223,-225,-228,-230,-235],
  scl [-223,-225,-228,-230,-236],
  scl [-223,-225,-228,-230,-237],
  scl [-223,-225,-228,-230,-240],
  scl [-223,-225,-228,-231,-232],
  scl [-223,-225,-228,-231,-233],
  scl [-223,-225,-228,-231,-243],
  scl [-223,-225,-228,-232,-233],
  scl [-223,-225,-228,-232,-243],
  scl [-223,-225,-228,-233,-236],
  scl [-223,-225,-228,-233,-237],
  scl [-223,-225,-228,-233,-243],
  scl [-223,-225,-228,-237,-243],
  scl [-223,-225,-228,-240,-243],
  scl [-223,-225,-229,-231,-232]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-223,-225,-229,-233,-237],
  scl [-223,-225,-230,-231,-232],
  scl [-223,-225,-230,-232,-233],
  scl [-223,-225,-230,-233,-237],
  scl [-223,-225,-230,-234,-237],
  scl [-223,-225,-230,-235,-237],
  scl [-223,-225,-230,-236,-237],
  scl [-223,-225,-231,-232,-233],
  scl [-223,-225,-232,-233,-236],
  scl [-223,-225,-232,-233,-237],
  scl [-223,-226,-228,-229,-230],
  scl [-223,-226,-228,-229,-231],
  scl [-223,-226,-228,-229,-233],
  scl [-223,-226,-228,-230,-231],
  scl [-223,-226,-228,-230,-232],
  scl [-223,-226,-228,-230,-233],
  scl [-223,-226,-228,-230,-236],
  scl [-223,-226,-228,-230,-237],
  scl [-223,-226,-228,-231,-232],
  scl [-223,-226,-228,-231,-233]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-223,-226,-228,-231,-234],
  scl [-223,-226,-228,-231,-235],
  scl [-223,-226,-228,-231,-236],
  scl [-223,-226,-228,-231,-237],
  scl [-223,-226,-228,-232,-233],
  scl [-223,-226,-228,-233,-234],
  scl [-223,-226,-228,-233,-235],
  scl [-223,-226,-228,-233,-236],
  scl [-223,-226,-228,-233,-237],
  scl [-223,-226,-229,-231,-233],
  scl [-223,-226,-229,-231,-236],
  scl [-223,-226,-229,-231,-237],
  scl [-223,-226,-229,-232,-233],
  scl [-223,-226,-230,-231,-232],
  scl [-223,-226,-230,-232,-233],
  scl [-223,-226,-231,-232,-233],
  scl [-223,-226,-231,-234,-235],
  scl [-223,-226,-231,-234,-236],
  scl [-223,-226,-231,-234,-237],
  scl [-223,-226,-231,-235,-236]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-223,-226,-231,-235,-237],
  scl [-223,-226,-231,-235,-239],
  scl [-223,-226,-231,-236,-237],
  scl [-223,-226,-231,-236,-239],
  scl [-223,-226,-231,-236,-240],
  scl [-224,-225,-226,-228,-229],
  scl [-224,-225,-226,-228,-230],
  scl [-224,-225,-226,-228,-231],
  scl [-224,-225,-226,-228,-232],
  scl [-224,-225,-226,-228,-233],
  scl [-224,-225,-226,-228,-234],
  scl [-224,-225,-226,-228,-235],
  scl [-224,-225,-226,-228,-236],
  scl [-224,-225,-226,-228,-237],
  scl [-224,-225,-226,-228,-240],
  scl [-224,-225,-226,-228,-243],
  scl [-224,-225,-226,-229,-230],
  scl [-224,-225,-226,-229,-231],
  scl [-224,-225,-226,-229,-232],
  scl [-224,-225,-226,-229,-233]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-224,-225,-226,-230,-231],
  scl [-224,-225,-226,-230,-232],
  scl [-224,-225,-226,-230,-233],
  scl [-224,-225,-226,-230,-237],
  scl [-224,-225,-226,-230,-240],
  scl [-224,-225,-226,-231,-232],
  scl [-224,-225,-226,-231,-233],
  scl [-224,-225,-226,-232,-233],
  scl [-224,-225,-226,-232,-236],
  scl [-224,-225,-226,-232,-237],
  scl [-224,-225,-226,-233,-236],
  scl [-224,-225,-226,-233,-237],
  scl [-224,-225,-226,-236,-237],
  scl [-224,-225,-228,-229,-230],
  scl [-224,-225,-228,-229,-231],
  scl [-224,-225,-228,-229,-232],
  scl [-224,-225,-228,-229,-233],
  scl [-224,-225,-228,-229,-237],
  scl [-224,-225,-228,-230,-231],
  scl [-224,-225,-228,-230,-232]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-224,-225,-228,-230,-233],
  scl [-224,-225,-228,-230,-236],
  scl [-224,-225,-228,-230,-237],
  scl [-224,-225,-228,-231,-232],
  scl [-224,-225,-228,-231,-233],
  scl [-224,-225,-228,-231,-236],
  scl [-224,-225,-228,-231,-237],
  scl [-224,-225,-228,-231,-243],
  scl [-224,-225,-228,-232,-233],
  scl [-224,-225,-228,-232,-236],
  scl [-224,-225,-228,-232,-237],
  scl [-224,-225,-228,-232,-243],
  scl [-224,-225,-228,-233,-236],
  scl [-224,-225,-228,-233,-237],
  scl [-224,-225,-228,-233,-243],
  scl [-224,-225,-228,-235,-236],
  scl [-224,-225,-228,-235,-237],
  scl [-224,-225,-228,-237,-243],
  scl [-224,-225,-229,-230,-237],
  scl [-224,-225,-229,-231,-232]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-224,-225,-229,-232,-233],
  scl [-224,-225,-229,-232,-237],
  scl [-224,-225,-229,-233,-237],
  scl [-224,-225,-230,-231,-232],
  scl [-224,-225,-230,-232,-233],
  scl [-224,-225,-230,-233,-237],
  scl [-224,-225,-231,-232,-233],
  scl [-224,-225,-231,-232,-237],
  scl [-224,-225,-232,-233,-237],
  scl [-224,-225,-233,-236,-237],
  scl [-224,-225,-235,-236,-237],
  scl [-224,-226,-228,-229,-230],
  scl [-224,-226,-228,-229,-231],
  scl [-224,-226,-228,-229,-232],
  scl [-224,-226,-228,-229,-233],
  scl [-224,-226,-228,-229,-236],
  scl [-224,-226,-228,-229,-237],
  scl [-224,-226,-228,-230,-231],
  scl [-224,-226,-228,-230,-232],
  scl [-224,-226,-228,-230,-233]
]
noncomputable def baseTableC12 : List Clause := [
  scl [-224,-226,-228,-230,-234],
  scl [-224,-226,-228,-230,-235],
  scl [-224,-226,-228,-230,-236],
  scl [-224,-226,-228,-230,-237],
  scl [-224,-226,-228,-230,-240],
  scl [-224,-226,-228,-231,-233],
  scl [-224,-226,-228,-231,-236],
  scl [-224,-226,-228,-231,-237],
  scl [-224,-226,-228,-232,-233],
  scl [-224,-226,-228,-232,-236],
  scl [-224,-226,-228,-232,-237],
  scl [-224,-226,-228,-233,-236],
  scl [-224,-226,-228,-233,-237],
  scl [-224,-226,-228,-233,-240],
  scl [-224,-226,-228,-236,-240],
  scl [-224,-226,-228,-237,-240],
  scl [-224,-226,-229,-230,-232],
  scl [-224,-226,-229,-231,-233],
  scl [-224,-226,-229,-231,-235],
  scl [-224,-226,-229,-232,-233]
]
noncomputable def baseTableC13 : List Clause := [
  scl [-224,-226,-230,-231,-233],
  scl [-224,-226,-230,-232,-233],
  scl [-224,-226,-230,-232,-237],
  scl [-224,-226,-231,-232,-233],
  scl [-224,-226,-231,-233,-236],
  scl [-224,-226,-231,-233,-237],
  scl [-224,-226,-231,-236,-237],
  scl [-224,-226,-232,-233,-237],
  scl [-224,-226,-233,-236,-237],
  scl [-225,-226,-228,-229,-230],
  scl [-225,-226,-228,-229,-231],
  scl [-225,-226,-228,-229,-232],
  scl [-225,-226,-228,-229,-233],
  scl [-225,-226,-228,-229,-236],
  scl [-225,-226,-228,-229,-237],
  scl [-225,-226,-228,-229,-240],
  scl [-225,-226,-228,-230,-231],
  scl [-225,-226,-228,-230,-232],
  scl [-225,-226,-228,-230,-233],
  scl [-225,-226,-228,-230,-234]
]
noncomputable def baseTableC14 : List Clause := [
  scl [-225,-226,-228,-230,-236],
  scl [-225,-226,-228,-230,-237],
  scl [-225,-226,-228,-230,-243],
  scl [-225,-226,-228,-231,-232],
  scl [-225,-226,-228,-231,-233],
  scl [-225,-226,-228,-231,-234],
  scl [-225,-226,-228,-231,-235],
  scl [-225,-226,-228,-231,-236],
  scl [-225,-226,-228,-231,-237],
  scl [-225,-226,-228,-231,-243],
  scl [-225,-226,-228,-232,-233],
  scl [-225,-226,-228,-232,-236],
  scl [-225,-226,-228,-232,-237],
  scl [-225,-226,-228,-232,-240],
  scl [-225,-226,-228,-232,-243],
  scl [-225,-226,-228,-233,-236],
  scl [-225,-226,-228,-233,-237],
  scl [-225,-226,-228,-233,-240],
  scl [-225,-226,-228,-233,-243],
  scl [-225,-226,-228,-236,-240]
]
noncomputable def baseTableC15 : List Clause := [
  scl [-225,-226,-228,-237,-240],
  scl [-225,-226,-228,-237,-243],
  scl [-225,-226,-229,-230,-233],
  scl [-225,-226,-229,-231,-232],
  scl [-225,-226,-229,-231,-233],
  scl [-225,-226,-229,-232,-233],
  scl [-225,-226,-229,-232,-237],
  scl [-225,-226,-229,-233,-236],
  scl [-225,-226,-229,-233,-237],
  scl [-225,-226,-230,-231,-232],
  scl [-225,-226,-230,-231,-233],
  scl [-225,-226,-230,-231,-236],
  scl [-225,-226,-230,-231,-237],
  scl [-225,-226,-230,-232,-233],
  scl [-225,-226,-230,-232,-236],
  scl [-225,-226,-230,-232,-237],
  scl [-225,-226,-230,-233,-236],
  scl [-225,-226,-230,-233,-237],
  scl [-225,-226,-230,-236,-237],
  scl [-225,-226,-231,-232,-233]
]
noncomputable def baseTableC16 : List Clause := [
  scl [-225,-226,-231,-232,-237],
  scl [-225,-226,-231,-233,-236],
  scl [-225,-226,-231,-233,-237],
  scl [-225,-226,-231,-236,-237],
  scl [-225,-226,-232,-233,-237],
  scl [-225,-226,-232,-236,-237],
  scl [-225,-226,-233,-236,-237],
  scl [-225,-228,-229,-231,-232],
  scl [-225,-228,-229,-231,-233],
  scl [-225,-228,-229,-231,-236],
  scl [-225,-228,-229,-231,-237],
  scl [-225,-228,-229,-232,-233],
  scl [-225,-228,-229,-232,-236],
  scl [-225,-228,-229,-232,-237],
  scl [-225,-228,-229,-233,-236],
  scl [-225,-228,-229,-233,-237],
  scl [-225,-228,-229,-237,-243],
  scl [-225,-228,-230,-231,-232],
  scl [-225,-228,-230,-231,-233],
  scl [-225,-228,-230,-231,-236]
]
noncomputable def baseTableC17 : List Clause := [
  scl [-225,-228,-230,-231,-237],
  scl [-225,-228,-230,-232,-233],
  scl [-225,-228,-230,-232,-236],
  scl [-225,-228,-230,-232,-237],
  scl [-225,-228,-230,-233,-235],
  scl [-225,-228,-230,-233,-236],
  scl [-225,-228,-230,-233,-237],
  scl [-225,-228,-230,-233,-240],
  scl [-225,-228,-230,-233,-243],
  scl [-225,-228,-230,-235,-236],
  scl [-225,-228,-230,-235,-237],
  scl [-225,-228,-230,-236,-237],
  scl [-225,-228,-230,-237,-243],
  scl [-225,-228,-231,-232,-233],
  scl [-225,-228,-231,-232,-243],
  scl [-225,-228,-231,-233,-236],
  scl [-225,-228,-231,-233,-237],
  scl [-225,-228,-231,-233,-243],
  scl [-225,-228,-231,-236,-243],
  scl [-225,-228,-231,-237,-243]
]
noncomputable def baseTableC18 : List Clause := [
  scl [-225,-228,-232,-233,-235],
  scl [-225,-228,-232,-233,-236],
  scl [-225,-228,-232,-233,-237],
  scl [-225,-228,-232,-233,-243],
  scl [-225,-228,-232,-237,-243],
  scl [-225,-228,-233,-236,-243],
  scl [-225,-228,-233,-237,-243],
  scl [-225,-229,-231,-232,-237],
  scl [-225,-229,-232,-233,-237],
  scl [-225,-229,-233,-236,-237],
  scl [-225,-230,-231,-232,-237],
  scl [-225,-230,-232,-233,-237],
  scl [-225,-230,-233,-236,-237],
  scl [-225,-230,-235,-236,-237],
  scl [-225,-231,-232,-233,-237],
  scl [-226,-228,-229,-230,-232],
  scl [-226,-228,-229,-230,-233],
  scl [-226,-228,-229,-230,-237],
  scl [-226,-228,-229,-231,-232],
  scl [-226,-228,-229,-231,-233]
]
noncomputable def baseTableC19 : List Clause := [
  scl [-226,-228,-229,-231,-236],
  scl [-226,-228,-229,-231,-237],
  scl [-226,-228,-229,-232,-233],
  scl [-226,-228,-229,-232,-237],
  scl [-226,-228,-229,-233,-236],
  scl [-226,-228,-229,-233,-237],
  scl [-226,-228,-230,-231,-232],
  scl [-226,-228,-230,-231,-233],
  scl [-226,-228,-230,-231,-236],
  scl [-226,-228,-230,-231,-237],
  scl [-226,-228,-230,-232,-233],
  scl [-226,-228,-230,-232,-236],
  scl [-226,-228,-230,-232,-237],
  scl [-226,-228,-230,-233,-236],
  scl [-226,-228,-230,-233,-237],
  scl [-226,-228,-230,-236,-237],
  scl [-226,-228,-231,-232,-233],
  scl [-226,-228,-231,-233,-235],
  scl [-226,-228,-231,-233,-236],
  scl [-226,-228,-231,-233,-237]
]
noncomputable def baseTableC20 : List Clause := [
  scl [-226,-228,-231,-233,-240],
  scl [-226,-228,-231,-236,-237],
  scl [-226,-228,-232,-233,-236],
  scl [-226,-228,-232,-233,-237],
  scl [-226,-228,-233,-235,-236],
  scl [-226,-228,-233,-235,-237],
  scl [-226,-228,-233,-235,-240],
  scl [-226,-228,-233,-236,-242],
  scl [-226,-229,-230,-232,-237],
  scl [-226,-229,-232,-233,-237],
  scl [-226,-230,-232,-233,-237],
  scl [-226,-231,-232,-233,-237],
  scl [-226,-231,-233,-236,-237],
  scl [-226,-231,-235,-236,-237],
  scl [-1],
  scl [-7],
  scl [-12],
  scl [19],
  scl [-28]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12,baseTableC13,baseTableC14,baseTableC15,baseTableC16,baseTableC17,baseTableC18,baseTableC19,baseTableC20].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [39,34], ⟨0, 0, [(34,1),(39,1)]⟩),
  (scl [44,40], ⟨0, 0, [(40,1),(44,1)]⟩),
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [19,17], ⟨0, 0, [(17,-1),(19,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,29,16], ⟨0, 0, [(16,-1),(29,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [37,25,19,16], ⟨0, 0, [(19,1),(25,-1),(37,-1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [19,14], ⟨0, 0, [(14,-1),(19,1)]⟩),
  (scl [50,48,19], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [23,8], ⟨0, 0, [(8,-1),(23,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [34,24,19,8], ⟨0, 0, [(8,-1),(19,1),(24,1),(34,-1)]⟩),
  (scl [49,37,19,8], ⟨0, 0, [(8,-1),(19,1),(37,-1),(49,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [22,8], ⟨0, 0, [(8,-1),(22,1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [39,25,8], ⟨0, 0, [(8,-1),(25,1),(39,1)]⟩),
  (scl [35,25,21,8], ⟨0, 0, [(8,-1),(21,1),(25,1),(35,-1)]⟩),
  (scl [38,25,19], ⟨0, 0, [(19,1),(25,-1),(38,-1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [39,26,21], ⟨0, 0, [(21,1),(26,-1),(39,-1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩),
  (scl [38,26,21,19], ⟨0, 0, [(19,1),(26,-1),(38,-1)]⟩),
  (scl [39,30,19,8], ⟨0, 0, [(8,-1),(19,1),(30,-1),(39,1)]⟩),
  (scl [35,30,21,19,8], ⟨0, 0, [(8,-1),(19,1),(21,1),(30,-1),(35,-1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [34,30,19], ⟨0, 0, [(19,-1),(30,1),(34,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [35,31,21], ⟨0, 0, [(21,-1),(31,1),(35,1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩),
  (scl [38,24,8], ⟨0, 0, [(8,-1),(24,1),(38,1)]⟩),
  (scl [38,29,16,8], ⟨0, 0, [(8,-1),(16,1),(29,-1),(38,1)]⟩),
  (scl [16,9], ⟨0, 0, [(9,-1),(16,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [48,44,21,16], ⟨0, 0, [(16,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [127,48,21], ⟨0, 0, [(21,1),(48,1),(127,-1)]⟩),
  (scl [47,27,13], ⟨0, 0, [(27,1),(47,1)]⟩),
  (scl [47,26,13], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [51,37,21,8], ⟨0, 0, [(8,-1),(21,1),(37,-1),(51,1)]⟩),
  (scl [49,26,8], ⟨0, 0, [(8,1),(26,-1),(49,-1)]⟩),
  (scl [19,15], ⟨0, 0, [(15,-1),(19,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [19,18], ⟨0, 0, [(18,-1),(19,1)]⟩),
  (scl [127,48,19], ⟨0, 0, [(19,1),(48,1),(127,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [74,81,45,16], ⟨0, 0, [(45,1),(74,1),(81,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [81,-1,48,45,16], ⟨1, 1, [(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [81,139,140,48,16,-45], ⟨45, 1, [(16,-1),(48,1),(81,-1),(139,1),(140,-1)]⟩),
  (scl [21,16,-126], ⟨126, 1, [(16,1),(21,-1)]⟩),
  (scl [74,41,21,16], ⟨0, 0, [(16,1),(21,-1),(41,-1),(74,1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [76,68,16], ⟨0, 0, [(68,1),(76,-1)]⟩),
  (scl [75,42,16], ⟨0, 0, [(16,1),(42,-1),(75,-1)]⟩),
  (scl [80,42,19,16], ⟨0, 0, [(16,1),(42,-1),(80,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [77,140,19], ⟨0, 0, [(19,-2),(77,-2),(140,1)]⟩),
  (scl [78,-71,19,16], ⟨71, 1, [(16,-1),(19,1),(78,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [67,78,50], ⟨0, 0, [(50,1),(67,1),(78,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,127,66,16], ⟨0, 0, [(16,-1),(66,1),(76,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [72,75,51,16], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [51,127,81,-71,16], ⟨71, 1, [(16,-1),(51,-1),(81,1),(127,1)]⟩),
  (scl [74,56,13], ⟨0, 0, [(13,-1),(56,1),(74,1)]⟩),
  (scl [60,77,13], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [72,55,50], ⟨0, 0, [(50,1),(55,-1),(72,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [67,55,13], ⟨0, 0, [(13,-1),(55,1),(67,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [45,26,8], ⟨0, 0, [(8,1),(26,-1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [54,34], ⟨0, 0, [(34,-1),(54,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [52,29], ⟨0, 0, [(29,1),(52,1)]⟩),
  (scl [58,29], ⟨0, 0, [(29,1),(58,-1)]⟩),
  (scl [56,68,29], ⟨0, 0, [(29,1),(56,-1),(68,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [60,72,29], ⟨0, 0, [(29,1),(60,-1),(72,1)]⟩),
  (scl [60,68,50,29,8], ⟨0, 0, [(8,-1),(50,1),(60,-1),(68,1)]⟩),
  (scl [62,64,29,8], ⟨0, 0, [(8,-1),(29,1),(62,1),(64,1)]⟩),
  (scl [68,55,29], ⟨0, 0, [(29,1),(55,1),(68,1)]⟩),
  (scl [72,51,55,8], ⟨0, 0, [(8,-1),(51,1),(55,1),(72,1)]⟩),
  (scl [72,51,56], ⟨0, 0, [(51,-1),(56,1),(72,-1)]⟩),
  (scl [63,51,68,29], ⟨0, 0, [(29,1),(51,-1),(63,-1),(68,1)]⟩),
  (scl [60,51,67,29], ⟨0, 0, [(29,1),(51,-1),(60,-1),(67,1)]⟩),
  (scl [63,51,67], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩),
  (scl [77,63,13], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [51,56,78,13], ⟨0, 0, [(51,-1),(56,1),(78,-1)]⟩),
  (scl [63,78,13], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [61,-2,8], ⟨2, 1, [(8,1),(61,1)]⟩),
  (scl [44,13,8,-28], ⟨28, 1, [(8,-1),(13,1),(44,1)]⟩),
  (scl [61,144,8,-28], ⟨28, 1, [(8,-2),(61,-1),(144,1)]⟩),
  (scl [-85,55,8], ⟨85, 1, [(8,1),(55,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [75,63,51,13], ⟨0, 0, [(51,1),(63,1),(75,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [144,8,-142], ⟨142, 1, [(8,-1),(144,1)]⟩),
  (scl [53,13], ⟨0, 0, [(13,-1),(53,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩),
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [77,25,8], ⟨0, 0, [(8,1),(25,-1),(77,-1)]⟩),
  (scl [22,9], ⟨0, 0, [(9,-1),(22,1)]⟩),
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [23,9], ⟨0, 0, [(9,-1),(23,1)]⟩),
  (scl [51,27,9], ⟨0, 0, [(27,1),(51,-1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [-49,25,9], ⟨49, 1, [(9,1),(25,-1)]⟩),
  (scl [59,9,-163], ⟨163, 1, [(9,1),(59,1)]⟩),
  (scl [24,9], ⟨0, 0, [(9,-1),(24,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [60,78,37], ⟨0, 0, [(37,-1),(60,1),(78,-1)]⟩),
  (scl [67,81,24,8], ⟨0, 0, [(8,-1),(24,1),(67,1),(81,-1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [81,102,37,8], ⟨0, 0, [(8,-1),(81,1),(102,1)]⟩),
  (scl [81,103,37,8], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,57,37,24,8], ⟨0, 0, [(57,1),(75,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [3,8], ⟨0, 0, [(3,-1),(8,1)]⟩),
  (scl [4,8], ⟨0, 0, [(4,-1),(8,1)]⟩),
  (scl [-61,2,8], ⟨61, 1, [(2,1),(8,-1)]⟩),
  (scl [78,-70,24,8], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩),
  (scl [4,9], ⟨0, 0, [(4,-1),(9,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [163,2], ⟨0, 0, [(2,1),(163,-1)]⟩),
  (scl [163,-61,44,9], ⟨61, 1, [(9,-1),(44,-1),(163,1)]⟩),
  (scl [163,3,-37], ⟨37, 1, [(3,-1),(163,1)]⟩),
  (scl [127,142], ⟨0, 0, [(127,1),(142,-1)]⟩),
  (scl [62,3,9], ⟨0, 0, [(3,-1),(9,1),(62,1)]⟩),
  (scl [66,2,26], ⟨0, 0, [(26,-1),(66,1)]⟩),
  (scl [67,2,26], ⟨0, 0, [(2,1),(26,-1),(67,-1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [39,24,8], ⟨0, 0, [(8,-1),(24,1),(39,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [65,2,39,8], ⟨0, 0, [(8,-1),(39,1),(65,1)]⟩),
  (scl [69,2,39,8], ⟨0, 0, [(39,1),(69,-1)]⟩),
  (scl [70,2,39,8], ⟨0, 0, [(39,1),(70,-1)]⟩),
  (scl [51,102,2], ⟨0, 0, [(2,-1),(51,1),(102,1)]⟩),
  (scl [51,103,2], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [2,36,24], ⟨0, 0, [(2,-1),(24,1),(36,1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [77,31,8], ⟨0, 0, [(31,1),(77,-1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [2,22], ⟨0, 0, [(2,-1),(22,1)]⟩),
  (scl [2,37,23], ⟨0, 0, [(2,-1),(23,1),(37,1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [4,22], ⟨0, 0, [(4,-1),(22,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [4,23], ⟨0, 0, [(4,-1),(23,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [42,39,21], ⟨0, 0, [(21,-1),(39,1),(42,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [32,30], ⟨0, 0, [(30,1),(32,1)]⟩),
  (scl [45,35,21], ⟨0, 0, [(21,1),(35,-1),(45,-1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [40,34,19], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [40,35,21,19], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  (scl [44,34,19], ⟨0, 0, [(19,1),(34,-1),(44,-1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [44,19,-41], ⟨41, 1, [(19,1),(44,-1)]⟩),
  (scl [49,44,19,-16], ⟨16, 1, [(19,1),(44,-1),(49,1)]⟩),
  (scl [-44,41,19], ⟨44, 1, [(19,1),(41,-1)]⟩),
  (scl [40,27,21,19], ⟨0, 0, [(27,1),(40,1)]⟩),
  (scl [44,25,19], ⟨0, 0, [(19,1),(25,-1),(44,-1)]⟩),
  (scl [40,26,21,19], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [40,25,19], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [71,56,47,44,33], ⟨0, 0, [(47,1),(56,1),(71,-1)]⟩),
  (scl [56,78,33,21], ⟨0, 0, [(33,1),(56,1),(78,-1)]⟩),
  (scl [47,21,19,-127], ⟨127, 1, [(19,1),(21,1),(47,-1)]⟩),
  (scl [32,23], ⟨0, 0, [(23,-1),(32,1)]⟩),
  (scl [65,44,19], ⟨0, 0, [(19,-1),(44,1),(65,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [66,-1,44,21,19], ⟨1, 1, [(19,1),(21,1),(44,-1),(66,-1)]⟩),
  (scl [64,40], ⟨0, 0, [(40,-1),(64,1)]⟩),
  (scl [62,68,47,37], ⟨0, 0, [(37,1),(47,1),(62,-1),(68,1)]⟩),
  (scl [75,63,40,37,21], ⟨0, 0, [(21,-1),(40,1),(63,1),(75,-1)]⟩),
  (scl [75,59,49,40,37,21,19], ⟨0, 0, [(21,-1),(40,1),(49,1),(59,1),(75,-1)]⟩),
  (scl [75,54,49,40,37,21,19], ⟨0, 0, [(19,1),(21,-1),(40,1),(49,1),(54,-1),(75,-1)]⟩),
  (scl [75,62,49,40,37,21,19], ⟨0, 0, [(21,-1),(40,1),(49,1),(62,1),(75,-1)]⟩),
  (scl [60,75,49,40,37,21,19], ⟨0, 0, [(21,-1),(40,1),(60,1),(75,-1)]⟩),
  (scl [63,78,49,40,37,19], ⟨0, 0, [(40,1),(63,1),(78,-1)]⟩),
  (scl [59,78,49,40,37], ⟨0, 0, [(37,-1),(40,1),(49,1),(59,1),(78,-1)]⟩),
  (scl [54,78,49,40,37,19], ⟨0, 0, [(40,1),(54,-1),(78,-1)]⟩),
  (scl [62,78,49,40,37,19], ⟨0, 0, [(40,1),(49,1),(62,1),(78,-1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [56,78,49,40,37,21,19], ⟨0, 0, [(40,1),(56,1),(78,-1)]⟩),
  (scl [121,53,49,40,37,23,21,19], ⟨0, 0, [(21,-1),(40,1),(121,1)]⟩),
  (scl [53,122,49,40,37,23,21,19], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [53,49,40,37,23,21,19,123], ⟨0, 0, [(21,-1),(40,1),(123,-1)]⟩),
  (scl [124,49,40,23,21,19], ⟨0, 0, [(21,-1),(40,1),(124,-1)]⟩),
  (scl [125,49,40,37,21,19], ⟨0, 0, [(21,-1),(40,1),(125,-1)]⟩),
  (scl [57,65,49,37,21,19], ⟨0, 0, [(57,1),(65,1)]⟩),
  (scl [57,69,49,37,21,19], ⟨0, 0, [(57,1),(69,-1)]⟩),
  (scl [57,66,49,37,19], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [121,61,49,40,37,23,21,19], ⟨0, 0, [(21,-1),(40,1),(121,1)]⟩),
  (scl [61,122,49,40,37,23,21,19], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (scl [61,49,40,37,23,21,19,123], ⟨0, 0, [(21,-1),(40,1),(123,-1)]⟩),
  (scl [78,55,49,40,37,21,19], ⟨0, 0, [(40,1),(55,-1),(78,-1)]⟩),
  (scl [75,55,49,40,37,19], ⟨0, 0, [(40,1),(55,-1),(75,-1)]⟩),
  (scl [67,78,40,21], ⟨0, 0, [(40,1),(67,1),(78,-1)]⟩),
  (scl [53,33], ⟨0, 0, [(33,-1),(53,1)]⟩),
  (scl [65,49,16], ⟨0, 0, [(16,-1),(49,1),(65,1)]⟩),
  (scl [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩),
  (scl [51,38,21,16], ⟨0, 0, [(16,1),(21,-1),(38,1),(51,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [51,-12,33,21,16], ⟨12, 1, [(16,-1),(21,1),(33,1),(51,1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [51,69,21,16], ⟨0, 0, [(16,-1),(21,1),(51,1),(69,-1)]⟩),
  (scl [51,102,22,21], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩),
  (scl [51,103,22,21], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [51,104,22], ⟨0, 0, [(22,1),(51,1),(104,-1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [-12,49,33,19,16], ⟨12, 1, [(16,-1),(19,1),(33,1),(49,1)]⟩),
  (scl [77,44,19,16], ⟨0, 0, [(16,1),(19,-1),(44,1),(77,-1)]⟩),
  (scl [61,51,81,34,19,16], ⟨0, 0, [(16,1),(34,-1),(51,-1),(61,-1),(81,1)]⟩),
  (scl [61,51,81,38,16], ⟨0, 0, [(38,1),(51,-1),(61,-1),(81,1)]⟩),
  (scl [41,19,16,-127], ⟨127, 1, [(16,1),(19,1),(41,-1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [68,81,19,16], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [98,50,22,19], ⟨0, 0, [(22,-1),(50,1),(98,1)]⟩),
  (scl [81,97,41,22,16], ⟨0, 0, [(22,1),(41,-1),(81,1),(97,-1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [51,45,21,19,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(51,-1)]⟩),
  (scl [57,81,19,16], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [52,81,23,21], ⟨0, 0, [(23,-1),(52,1)]⟩),
  (scl [81,102,41,19,16], ⟨0, 0, [(81,1),(102,1)]⟩),
  (scl [81,103,41,19,16], ⟨0, 0, [(81,1),(103,-1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [81,42,21,19,16,-139], ⟨139, 1, [(16,1),(19,1),(21,2),(42,-1),(81,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [42,21,19,16,-140], ⟨140, 1, [(16,1),(19,1),(21,1),(42,-1)]⟩),
  (scl [80,127,21], ⟨0, 0, [(21,-1),(80,-1),(127,1)]⟩),
  (scl [51,37,21,13], ⟨0, 0, [(13,-1),(21,1),(37,-1),(51,1)]⟩),
  (scl [51,44,21,13], ⟨0, 0, [(13,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [59,13,-142], ⟨142, 1, [(13,1),(59,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [24,13,-28], ⟨28, 1, [(13,1),(24,-1)]⟩),
  (scl [142,-59,13], ⟨59, 1, [(13,-1),(142,1)]⟩),
  (scl [61,44,13,-142], ⟨142, 1, [(13,1),(44,1),(61,1)]⟩),
  (scl [61,51,104,37], ⟨0, 0, [(37,-1),(51,1),(61,1),(104,-1)]⟩),
  (scl [51,102,142,44,37,13], ⟨0, 0, [(13,-1),(51,1),(102,1)]⟩),
  (scl [51,104,142,44,37,13], ⟨0, 0, [(13,-1),(37,-1),(44,-1),(51,1),(104,-1),(142,1)]⟩),
  (scl [51,103,142,44,37,13], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [4,13], ⟨0, 0, [(4,-1),(13,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [3,23], ⟨0, 0, [(3,-1),(23,1)]⟩),
  (scl [81,2,21], ⟨0, 0, [(2,-1),(21,1),(81,1)]⟩),
  (scl [71,2,38,13,8,-158], ⟨158, 1, [(2,1),(8,1),(13,3),(38,2),(71,1)]⟩),
  (scl [2,38,13,-157], ⟨157, 1, [(2,1),(13,2),(38,1)]⟩),
  (scl [71,2,38,13,8,-160], ⟨160, 1, [(2,1),(8,-1),(13,3),(38,2),(71,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [3,39,29,13], ⟨0, 0, [(3,-1),(13,1),(29,-1),(39,1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [-44,144,2,13], ⟨44, 1, [(2,-1),(13,-1),(144,1)]⟩),
  (scl [3,37,-163], ⟨163, 1, [(3,1),(37,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (scl [127,159,23,13], ⟨0, 0, [(13,-1),(23,1),(127,2),(159,-1)]⟩),
  (scl [127,-8,29], ⟨8, 1, [(29,-1),(127,1)]⟩),
  (scl [159,2,-127], ⟨127, 1, [(2,-1),(159,1)]⟩),
  (scl [157,13,-159], ⟨159, 1, [(13,-1),(157,1)]⟩),
  (scl [29,8,-127], ⟨127, 1, [(8,1),(29,1)]⟩),
  (scl [127,2,-159], ⟨159, 1, [(2,1),(127,1)]⟩),
  (scl [127,13,-38], ⟨38, 1, [(13,-1),(127,1)]⟩),
  (scl [51,81,2,30,13], ⟨0, 0, [(2,-1),(13,1),(30,1),(51,-1),(81,1)]⟩),
  (scl [127,81,102], ⟨0, 0, [(81,1),(102,1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [60,51,127,68,13], ⟨0, 0, [(13,-2),(51,-1),(60,-1),(68,1),(127,2)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [60,75,51,37], ⟨0, 0, [(37,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [51,105,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(105,-1)]⟩),
  (scl [75,-61,42,13], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩),
  (scl [62,-1,13], ⟨1, 1, [(13,1),(62,1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [71,3,13], ⟨0, 0, [(3,-1),(13,1),(71,1)]⟩),
  (scl [72,54,8], ⟨0, 0, [(8,-1),(54,1),(72,1)]⟩),
  (scl [142,34,19,13], ⟨0, 0, [(13,1),(19,1),(34,-1),(142,-1)]⟩),
  (scl [45,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(45,1)]⟩),
  (scl [54,19,13,-142], ⟨142, 1, [(13,1),(19,1),(54,-1)]⟩),
  (scl [60,51,81,141,13], ⟨0, 0, [(13,1),(51,1),(60,1),(81,-1),(141,-1)]⟩),
  (scl [57,51,81,47,13], ⟨0, 0, [(13,-1),(47,1),(51,1),(57,1),(81,-1)]⟩),
  (scl [77,51,47,8,-144], ⟨144, 1, [(8,1),(47,1),(51,1),(77,1)]⟩),
  (scl [176,19,-157], ⟨157, 1, [(19,-1),(176,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [51,42,19], ⟨0, 0, [(19,1),(42,-1),(51,-1)]⟩),
  (scl [43,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(43,1)]⟩),
  (scl [37,25,19], ⟨0, 0, [(19,1),(25,-1),(37,-1)]⟩),
  (scl [75,142,47], ⟨0, 0, [(47,1),(75,1),(142,-1)]⟩),
  (scl [142,2,-28], ⟨28, 1, [(2,-1),(142,1)]⟩),
  (scl [3,43,25], ⟨0, 0, [(3,-1),(25,1),(43,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [51,68,3,34], ⟨0, 0, [(3,-1),(34,1),(68,1)]⟩),
  (scl [70,3,34], ⟨0, 0, [(3,-1),(34,1),(70,1)]⟩),
  (scl [70,51,-55,44,13], ⟨55, 1, [(13,1),(44,1),(51,-1),(70,-1)]⟩),
  (scl [71,51,104,44,2,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(104,-1)]⟩),
  (scl [3,22], ⟨0, 0, [(3,-1),(22,1)]⟩),
  (scl [51,27,13], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [44,36,21], ⟨0, 0, [(36,1),(44,-1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [43,35,13], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩),
  (scl [43,39,21,13], ⟨0, 0, [(13,-1),(21,1),(39,-1),(43,1)]⟩),
  (scl [48,27,8], ⟨0, 0, [(27,1),(48,-1)]⟩),
  (scl [48,42,13], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [158,8,-160], ⟨160, 1, [(8,-2),(158,1)]⟩),
  (scl [57,127,66], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [127,157,160,-71,8], ⟨71, 1, [(8,1),(127,-1),(157,-1),(160,1)]⟩),
  (scl [127,58,13], ⟨0, 0, [(13,-1),(58,-1),(127,1)]⟩),
  (scl [77,56,13], ⟨0, 0, [(56,1),(77,-1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [66,8,201,-160], ⟨160, 1, [(8,-1),(66,-1),(201,1)]⟩),
  (scl [80,105,160,159], ⟨0, 0, [(80,-3),(105,3),(159,-3),(160,2)]⟩),
  (scl [80,127,104,160,159], ⟨0, 0, [(80,-1),(104,1),(127,2),(159,-1)]⟩),
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [56,96,8], ⟨0, 0, [(56,1),(96,-1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [71,61,127,13,-160], ⟨160, 1, [(13,1),(61,1),(71,1),(127,2)]⟩),
  (scl [75,35,13], ⟨0, 0, [(13,1),(35,-1),(75,-1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [127,81,159,50], ⟨0, 0, [(50,1),(81,1),(127,1),(159,-1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [54,45,13], ⟨0, 0, [(13,-1),(45,1),(54,1)]⟩),
  (scl [52,13], ⟨0, 0, [(13,-1),(52,1)]⟩),
  (scl [60,69,19], ⟨0, 0, [(60,1),(69,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [71,55,47], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [57,78,13], ⟨0, 0, [(57,1),(78,-1)]⟩),
  (scl [68,78,35,25,13,8], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [51,-78,55,13], ⟨78, 1, [(13,1),(51,-1),(55,-1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [75,57,51,34,13], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [60,75,50,13], ⟨0, 0, [(13,-1),(50,1),(60,-1),(75,1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [70,51,127,55], ⟨0, 0, [(51,-1),(55,-1),(70,-1),(127,1)]⟩),
  (scl [71,57,127,50,19], ⟨0, 0, [(50,1),(57,1),(71,-1)]⟩),
  (scl [71,55,50,19], ⟨0, 0, [(50,1),(55,-1),(71,-1)]⟩),
  (scl [69,34,19], ⟨0, 0, [(19,1),(34,-1),(69,-1)]⟩),
  (scl [70,127,55,50], ⟨0, 0, [(50,1),(55,-1),(70,-1)]⟩),
  (scl [127,160,42,8,-175], ⟨175, 1, [(8,2),(42,2),(127,2),(160,1)]⟩),
  (scl [127,160,159,-70,34,8], ⟨70, 1, [(8,1),(34,-1),(127,-1),(159,-1),(160,1)]⟩),
  (scl [127,159,-55,42,8], ⟨55, 1, [(8,1),(42,1),(127,1),(159,-1)]⟩),
  (scl [127,159,34,-176], ⟨176, 1, [(34,1),(127,1),(159,1)]⟩),
  (scl [105,159,42,34,8,-160], ⟨160, 1, [(8,-1),(34,1),(42,-1),(105,-1),(159,2)]⟩),
  (scl [103,159,42,34,8], ⟨0, 0, [(8,-2),(34,1),(42,-1),(103,-1),(159,1)]⟩),
  (scl [79,159,42,34,8], ⟨0, 0, [(8,-3),(34,1),(42,-1),(79,1),(159,1)]⟩),
  (scl [127,104,159,42,34,8], ⟨0, 0, [(8,-1),(34,1),(42,-1),(104,-1),(127,-1),(159,1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [60,127,81,42,34,19], ⟨0, 0, [(19,1),(34,1),(42,-1),(60,1),(81,-1),(127,-1)]⟩),
  (scl [60,80,42,34,19], ⟨0, 0, [(19,1),(42,-1),(80,-1)]⟩),
  (scl [60,79,42,34,19], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩),
  (scl [60,-2,45,8], ⟨2, 1, [(8,1),(45,-1),(60,1)]⟩),
  (scl [78,2,19], ⟨0, 0, [(2,-1),(19,1),(78,1)]⟩),
  (scl [68,2,19,13,8], ⟨0, 0, [(2,-1),(19,1),(68,1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [62,65,49], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  (scl [63,78,49,34], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [100,49,22], ⟨0, 0, [(22,1),(49,1),(100,-1)]⟩),
  (scl [2,38,24], ⟨0, 0, [(2,-1),(24,1),(38,1)]⟩),
  (scl [3,44,33], ⟨0, 0, [(3,-1),(33,1),(44,1)]⟩),
  (scl [4,24], ⟨0, 0, [(4,-1),(24,1)]⟩),
  (scl [3,29,9,-183], ⟨183, 1, [(3,1),(9,1),(29,1)]⟩),
  (scl [3,29,-142], ⟨142, 1, [(3,1),(29,1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [53,142,9], ⟨0, 0, [(9,-1),(53,1)]⟩),
  (scl [43,8,-26], ⟨26, 1, [(8,1),(43,-1)]⟩),
  (scl [127,38,-13], ⟨13, 1, [(38,-1),(127,1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (scl [3,32], ⟨0, 0, [(3,-1),(32,1)]⟩),
  (scl [3,45,34], ⟨0, 0, [(3,-1),(34,1),(45,1)]⟩),
  (scl [3,38,24], ⟨0, 0, [(3,-1),(24,1),(38,1)]⟩),
  (scl [53,24], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [71,53,29], ⟨0, 0, [(29,1),(53,1),(71,1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩),
  (scl [2,39,29,16], ⟨0, 0, [(2,-1),(16,1),(29,-1),(39,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [3,39,25], ⟨0, 0, [(3,-1),(25,1),(39,1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [64,9], ⟨0, 0, [(9,-1),(64,1)]⟩),
  (scl [49,34,9], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [69,142,13], ⟨0, 0, [(13,-1),(69,-1),(142,1)]⟩),
  (scl [4,49,25], ⟨0, 0, [(4,-1),(25,1),(49,1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [32,31], ⟨0, 0, [(31,1),(32,1)]⟩),
  (scl [51,105,2,-142], ⟨142, 1, [(2,1),(51,1),(105,-1)]⟩),
  (scl [144,44,2,-13], ⟨13, 1, [(2,-1),(44,-1),(144,1)]⟩),
  (scl [128,2,13,-30], ⟨30, 1, [(2,-1),(13,-1),(128,1)]⟩),
  (scl [59,2,33], ⟨0, 0, [(2,-1),(33,1),(59,1)]⟩),
  (scl [65,41], ⟨0, 0, [(41,-1),(65,1)]⟩),
  (scl [2,38,29,16], ⟨0, 0, [(2,-1),(16,1),(29,-1),(38,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [67,118,25], ⟨0, 0, [(25,1),(67,1),(118,-1)]⟩),
  (scl [-60,2,25], ⟨60, 1, [(2,1),(25,-1)]⟩),
  (scl [-71,3,9], ⟨71, 1, [(3,1),(9,-1)]⟩),
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [2,34,23,16], ⟨0, 0, [(2,-1),(16,1),(23,1),(34,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [142,-69,16], ⟨69, 1, [(16,-1),(142,1)]⟩),
  (scl [70,176,8,-158], ⟨158, 1, [(8,1),(70,1),(176,1)]⟩),
  (scl [121,127,81,16,8], ⟨0, 0, [(8,-3),(16,1),(81,1),(121,1),(127,1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [4,48,41], ⟨0, 0, [(4,-1),(41,1),(48,1)]⟩),
  (scl [58,45,19,13], ⟨0, 0, [(13,-1),(19,1),(45,1),(58,-1)]⟩),
  (scl [45,2,19,13,-178], ⟨178, 1, [(2,1),(13,1),(19,1),(45,1)]⟩),
  (scl [71,45,2,35,19,13,8,-201], ⟨201, 1, [(2,2),(8,-1),(13,1),(19,2),(35,1),(45,2),(71,-1)]⟩),
  (scl [45,2,19,13,8,-128], ⟨128, 1, [(2,1),(8,-1),(13,1),(19,1),(45,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [71,45,2,19,13,8,-202], ⟨202, 1, [(2,3),(8,-1),(13,3),(19,4),(45,2),(71,-1)]⟩),
  (scl [71,45,2,19,13,8,-179], ⟨179, 1, [(2,3),(8,-1),(13,1),(19,2),(45,2),(71,-1)]⟩),
  (scl [71,45,2,19,13,8,-177], ⟨177, 1, [(2,3),(8,-1),(13,3),(19,2),(45,2),(71,-1)]⟩),
  (scl [71,45,2,19,13,8,-180], ⟨180, 1, [(2,1),(8,-1),(13,1),(19,2),(45,2),(71,-1)]⟩),
  (scl [120,-71,45,2,35,13,8], ⟨71, 1, [(2,1),(8,-1),(13,-1),(35,1),(45,1),(120,1)]⟩),
  (scl [74,35,13], ⟨0, 0, [(35,-1),(74,1)]⟩),
  (scl [76,128,45,2,35,19,178], ⟨0, 0, [(2,-1),(19,1),(76,1)]⟩),
  (scl [116,128,45,2,35,178], ⟨0, 0, [(2,-2),(35,-1),(45,-1),(116,1),(128,1)]⟩),
  (scl [117,45,35,178], ⟨0, 0, [(35,-3),(45,-1),(117,-3),(178,1)]⟩),
  (scl [67,119,45,2,35,8], ⟨0, 0, [(2,-1),(8,1),(45,-1),(67,1),(119,-1)]⟩),
  (scl [57,127,65,21], ⟨0, 0, [(57,1),(65,1)]⟩),
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [74,81,34,13], ⟨0, 0, [(34,-1),(74,1),(81,1)]⟩),
  (scl [-54,41,2,8], ⟨54, 1, [(2,-1),(8,1),(41,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [75,47,2], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  (scl [77,35,13], ⟨0, 0, [(13,1),(35,-1),(77,-1)]⟩),
  (scl [50,26,13], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [71,81,50,44], ⟨0, 0, [(44,1),(50,1),(71,-1),(81,1)]⟩),
  (scl [70,81,50,49,44], ⟨0, 0, [(44,1),(49,1),(50,1),(70,-1),(81,1)]⟩),
  (scl [66,49,3,21,13], ⟨0, 0, [(3,-1),(13,1),(21,1),(49,-1),(66,-1)]⟩),
  (scl [67,49,3,21,13], ⟨0, 0, [(3,-2),(13,1),(21,1),(49,-1),(67,1)]⟩),
  (scl [51,30,21,13], ⟨0, 0, [(13,1),(21,-1),(30,1),(51,-1)]⟩),
  (scl [75,49,2,21], ⟨0, 0, [(2,-1),(21,1),(49,-1),(75,1)]⟩),
  (scl [74,34,21,13], ⟨0, 0, [(13,1),(21,-1),(34,-1),(74,1)]⟩),
  (scl [60,66,21], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [63,68,21,13], ⟨0, 0, [(13,-1),(21,1),(63,-1),(68,1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [71,75,34,21,13], ⟨0, 0, [(13,-2),(21,1),(34,1),(71,-1),(75,1)]⟩),
  (scl [70,75,21,13], ⟨0, 0, [(13,-1),(21,1),(70,-1),(75,1)]⟩),
  (scl [61,67,34,21,13], ⟨0, 0, [(13,-2),(21,1),(34,1),(61,-1),(67,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [63,127,66,21], ⟨0, 0, [(21,-1),(63,1),(66,1)]⟩),
  (scl [58,34,19], ⟨0, 0, [(19,1),(34,-1),(58,-1)]⟩),
  (scl [72,75,34,21,19,13], ⟨0, 0, [(13,1),(19,1),(21,-1),(34,-1),(72,1),(75,-1)]⟩),
  (scl [56,66], ⟨0, 0, [(56,1),(66,1)]⟩),
  (scl [71,78,19,13], ⟨0, 0, [(13,-1),(19,1),(71,-1),(78,1)]⟩),
  (scl [71,56,34,21,13], ⟨0, 0, [(13,-2),(21,1),(34,1),(56,1),(71,-1)]⟩),
  (scl [67,78,34,21,19,8], ⟨0, 0, [(8,-1),(19,-1),(21,1),(34,1),(67,1),(78,-1)]⟩),
  (scl [68,78,21], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [67,78,34,21,19,13], ⟨0, 0, [(13,-1),(19,-1),(21,1),(34,1),(67,1),(78,-1)]⟩),
  (scl [75,61,51,19,13], ⟨0, 0, [(13,-1),(19,1),(51,-1),(61,-1),(75,1)]⟩),
  (scl [61,78,19,13], ⟨0, 0, [(13,-1),(19,1),(61,-1),(78,1)]⟩),
  (scl [97,55,34,19,8], ⟨0, 0, [(8,-1),(19,1),(34,-1),(55,1),(97,1)]⟩),
  (scl [101,19,8], ⟨0, 0, [(8,-1),(19,1),(101,1)]⟩),
  (scl [95,55,13], ⟨0, 0, [(55,-1),(95,1)]⟩),
  (scl [96,55,13], ⟨0, 0, [(13,1),(55,-1),(96,-1)]⟩),
  (scl [51,99,55,34,19,13], ⟨0, 0, [(13,1),(19,1),(34,-1),(51,-1),(55,-1),(99,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [51,94,55,34,19,13], ⟨0, 0, [(19,1),(34,-1),(51,-1),(55,-1),(94,1)]⟩),
  (scl [51,100,55,13], ⟨0, 0, [(13,1),(51,-1),(55,-1),(100,-1)]⟩),
  (scl [60,51,97,34,19,13,8], ⟨0, 0, [(8,-1),(13,1),(19,2),(34,-2),(51,-1),(60,-1),(97,1)]⟩),
  (scl [60,51,95,34,19], ⟨0, 0, [(19,-1),(51,1),(95,1)]⟩),
  (scl [60,51,96,34,19], ⟨0, 0, [(19,-1),(34,1),(51,1),(60,1),(96,-1)]⟩),
  (scl [60,99,13], ⟨0, 0, [(60,1),(99,-1)]⟩),
  (scl [60,94,13], ⟨0, 0, [(13,-1),(60,1),(94,1)]⟩),
  (scl [60,100,34,19], ⟨0, 0, [(19,-1),(34,1),(60,1),(100,-1)]⟩),
  (scl [70,78,34,19], ⟨0, 0, [(19,1),(34,-1),(70,-1),(78,1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [80,66,19], ⟨0, 0, [(19,1),(66,-1),(80,-1)]⟩),
  (scl [75,127,160,159,34,19,-175], ⟨175, 1, [(19,-2),(34,2),(75,-2),(127,2),(159,2),(160,1)]⟩),
  (scl [127,67,159,50,19], ⟨0, 0, [(19,1),(50,1),(67,1),(127,2),(159,-2)]⟩),
  (scl [80,42,2,34,8], ⟨0, 0, [(2,1),(8,-1),(34,1),(42,-1),(80,-1)]⟩),
  (scl [2,34,19,13,-176], ⟨176, 1, [(2,1),(13,2),(19,2),(34,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [68,47,44,2,23,13], ⟨0, 0, [(2,-1),(13,-1),(23,1),(47,1),(68,1)]⟩),
  (scl [77,66,47,44,2,23,19,13], ⟨0, 0, [(2,-1),(13,-1),(19,1),(23,1),(77,1)]⟩),
  (scl [66,47,3,13], ⟨0, 0, [(3,-1),(13,1),(47,1),(66,-1)]⟩),
  (scl [72,3,19,13], ⟨0, 0, [(3,-2),(13,1),(19,1),(72,1)]⟩),
  (scl [44,36,19], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [77,127,19], ⟨0, 0, [(19,-1),(77,-1),(127,1)]⟩),
  (scl [73,19], ⟨0, 0, [(19,-1),(73,1)]⟩),
  (scl [104,47,2,39,13], ⟨0, 0, [(2,-1),(39,1),(47,1),(104,1)]⟩),
  (scl [76,128,47,2], ⟨0, 0, [(2,-3),(47,1),(76,1),(128,1)]⟩),
  (scl [70,159,19,13,8,-158], ⟨158, 1, [(8,1),(13,1),(19,1),(70,1),(159,1)]⟩),
  (scl [127,19,13,-34], ⟨34, 1, [(13,1),(19,1),(127,-1)]⟩),
  (scl [3,39,30,19], ⟨0, 0, [(3,-1),(19,1),(30,-1),(39,1)]⟩),
  (scl [54,65], ⟨0, 0, [(54,-1),(65,1)]⟩),
  (scl [51,25,21,19,13], ⟨0, 0, [(13,1),(19,1),(21,-1),(25,-1),(51,-1)]⟩),
  (scl [51,39,21,19,13], ⟨0, 0, [(19,1),(21,-1),(39,1),(51,-1)]⟩),
  (scl [51,31,21,19,13], ⟨0, 0, [(19,1),(21,-1),(31,1),(51,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [51,142,21], ⟨0, 0, [(21,1),(51,1),(142,-1)]⟩),
  (scl [98,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(98,1)]⟩),
  (scl [56,69,21,19], ⟨0, 0, [(56,1),(69,-1)]⟩),
  (scl [3,35,30,21,19], ⟨0, 0, [(3,-1),(19,1),(21,1),(30,-1),(35,-1)]⟩),
  (scl [48,37,19,8], ⟨0, 0, [(8,-1),(19,1),(37,-1),(48,1)]⟩),
  (scl [19,10], ⟨0, 0, [(10,-1),(19,1)]⟩),
  (scl [127,-49,19], ⟨49, 1, [(19,-1),(127,1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [49,38,19,16], ⟨0, 0, [(16,1),(19,-1),(38,1),(49,-1)]⟩),
  (scl [142,49,19], ⟨0, 0, [(19,1),(49,1),(142,-1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [2,34,24,19], ⟨0, 0, [(2,-1),(19,1),(24,1),(34,-1)]⟩),
  (scl [142,43,21,19,16], ⟨0, 0, [(16,1),(19,1),(21,1),(43,1),(142,-3)]⟩),
  (scl [59,34,19], ⟨0, 0, [(19,1),(34,-1),(59,-1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [101,41,16,-28], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [72,127,19,16,-139], ⟨139, 1, [(16,1),(19,1),(72,1),(127,1)]⟩),
  (scl [62,127,-55,21,19], ⟨55, 1, [(19,1),(21,1),(62,-1),(127,-1)]⟩),
  (scl [59,67,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(59,-1),(67,1)]⟩),
  (scl [70,59,19,8], ⟨0, 0, [(8,-1),(19,1),(59,-1),(70,1)]⟩),
  (scl [4,16], ⟨0, 0, [(4,-1),(16,1)]⟩),
  (scl [49,25,16], ⟨0, 0, [(16,1),(25,-1),(49,-1)]⟩),
  (scl [49,30,19,16], ⟨0, 0, [(16,1),(19,-1),(30,1),(49,-1)]⟩),
  (scl [49,31,16], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [2,38,23,16], ⟨0, 0, [(2,-2),(16,1),(23,1),(38,1)]⟩),
  (scl [74,45,21,16], ⟨0, 0, [(21,-1),(45,1),(74,1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [80,45,21,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(80,-1)]⟩),
  (scl [67,55,8], ⟨0, 0, [(8,-1),(55,1),(67,1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [67,42,2], ⟨0, 0, [(2,-1),(42,1),(67,1)]⟩),
  (scl [61,142,2,-144], ⟨144, 1, [(2,1),(61,-1),(142,1)]⟩),
  (scl [51,30,21,16], ⟨0, 0, [(16,1),(21,-1),(30,1),(51,-1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [44,26,21], ⟨0, 0, [(21,1),(26,-1),(44,-1)]⟩),
  (scl [2,35,24,21], ⟨0, 0, [(2,-1),(21,1),(24,1),(35,-1)]⟩),
  (scl [70,41,2], ⟨0, 0, [(2,-1),(41,1),(70,1)]⟩),
  (scl [80,44,21,16], ⟨0, 0, [(16,1),(21,-1),(44,1),(80,-1)]⟩),
  (scl [67,41,2,21], ⟨0, 0, [(2,-2),(21,1),(41,1),(67,1)]⟩),
  (scl [42,33,21,8], ⟨0, 0, [(8,-1),(21,1),(33,1),(42,-1)]⟩),
  (scl [176,21,-201], ⟨201, 1, [(21,1),(176,1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [51,44,21,9], ⟨0, 0, [(9,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [4,51,40,21], ⟨0, 0, [(4,-2),(21,1),(40,1),(51,1)]⟩),
  (scl [4,51,29,21], ⟨0, 0, [(4,-1),(21,1),(29,-1),(51,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [48,45,21,9], ⟨0, 0, [(9,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [142,48,21], ⟨0, 0, [(21,1),(48,1),(142,-1)]⟩),
  (scl [68,2,21,19], ⟨0, 0, [(2,-2),(19,1),(21,1),(68,1)]⟩),
  (scl [48,31,21,8], ⟨0, 0, [(8,1),(21,-1),(31,1),(48,-1)]⟩),
  (scl [65,55,21], ⟨0, 0, [(55,-1),(65,1)]⟩),
  (scl [69,55,21,19], ⟨0, 0, [(21,1),(55,-1),(69,-1)]⟩),
  (scl [71,127,55,21,19], ⟨0, 0, [(19,1),(21,1),(55,-1),(71,-1),(127,-1)]⟩),
  (scl [57,127,69,21,19], ⟨0, 0, [(57,1),(69,-1)]⟩),
  (scl [53,65,19,8], ⟨0, 0, [(8,-1),(19,1),(53,1),(65,-1)]⟩),
  (scl [53,66,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(53,1),(66,-1)]⟩),
  (scl [72,53,127,19,8], ⟨0, 0, [(8,-3),(19,1),(53,1),(72,1),(127,1)]⟩),
  (scl [53,69,8], ⟨0, 0, [(8,-1),(53,1),(69,1)]⟩),
  (scl [63,127,69,19], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [71,54,127,19,8], ⟨0, 0, [(8,-1),(19,-1),(54,1),(71,1),(127,1)]⟩),
  (scl [54,66,21,8], ⟨0, 0, [(8,-1),(21,1),(54,1),(66,-1)]⟩),
  (scl [70,54,8], ⟨0, 0, [(8,-1),(54,1),(70,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [54,69,19], ⟨0, 0, [(19,1),(54,-1),(69,-1)]⟩),
  (scl [72,127,59,19,8], ⟨0, 0, [(8,-2),(19,1),(59,-1),(72,1),(127,1)]⟩),
  (scl [59,66,21,19,8], ⟨0, 0, [(8,-1),(19,1),(21,1),(59,-1),(66,-1)]⟩),
  (scl [65,59,19], ⟨0, 0, [(19,-1),(59,1),(65,1)]⟩),
  (scl [69,59], ⟨0, 0, [(59,1),(69,-1)]⟩),
  (scl [71,127,59,8], ⟨0, 0, [(8,-1),(59,-1),(71,1),(127,1)]⟩),
  (scl [5,19], ⟨0, 0, [(5,-1),(19,1)]⟩),
  (scl [40,31,19], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [70,78,40], ⟨0, 0, [(40,1),(70,1),(78,-1)]⟩),
  (scl [71,127,78,40,19], ⟨0, 0, [(19,-1),(40,1),(71,1),(78,-1)]⟩),
  (scl [78,3,19], ⟨0, 0, [(3,-1),(19,1),(78,1)]⟩),
  (scl [71,57,21,19], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [3,45,38,19], ⟨0, 0, [(3,-1),(19,1),(38,-1),(45,1)]⟩),
  (scl [42,29,21,19,9], ⟨0, 0, [(9,-1),(19,1),(21,1),(29,-1),(42,-1)]⟩),
  (scl [45,29,19,9], ⟨0, 0, [(9,-1),(19,1),(29,-1),(45,1)]⟩),
  (scl [43,37,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(37,-1),(43,1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [-74,125,2,24,19], ⟨74, 1, [(2,-1),(19,1),(24,1),(125,-1)]⟩),
  (scl [3,44,24], ⟨0, 0, [(3,-1),(24,1),(44,1)]⟩),
  (scl [163,45,19], ⟨0, 0, [(19,1),(45,1),(163,-1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [4,48,29,21,19], ⟨0, 0, [(4,-2),(19,1),(21,1),(29,-1),(48,1)]⟩),
  (scl [48,37,21,19,9], ⟨0, 0, [(9,-2),(19,1),(21,1),(37,-1),(48,1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [49,29,19,9], ⟨0, 0, [(9,-1),(19,1),(29,-1),(49,1)]⟩),
  (scl [49,38,19,9], ⟨0, 0, [(9,-1),(19,1),(38,-1),(49,1)]⟩),
  (scl [49,36,21], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [163,49,19], ⟨0, 0, [(19,1),(49,1),(163,-1)]⟩),
  (scl [57,127,64,21,19], ⟨0, 0, [(57,1),(64,1)]⟩),
  (scl [64,55,21,19], ⟨0, 0, [(55,-1),(64,1)]⟩),
  (scl [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩),
  (scl [60,64,19], ⟨0, 0, [(60,1),(64,1)]⟩),
  (scl [63,127,64,19], ⟨0, 0, [(63,1),(64,1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [54,67,21,8], ⟨0, 0, [(8,-2),(21,1),(54,1),(67,1)]⟩),
  (scl [3,34,24,19], ⟨0, 0, [(3,-1),(19,1),(24,1),(34,-1)]⟩),
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (scl [76,2,21,19], ⟨0, 0, [(2,-2),(19,1),(21,1),(76,1)]⟩),
  (scl [75,66,37,24], ⟨0, 0, [(24,-1),(37,-1),(66,1),(75,1)]⟩),
  (scl [75,85,33,29], ⟨0, 0, [(29,1),(33,1),(75,-1),(85,1)]⟩),
  (scl [37,26,21], ⟨0, 0, [(21,1),(26,-1),(37,-1)]⟩),
  (scl [163,48,21], ⟨0, 0, [(21,1),(48,1),(163,-1)]⟩),
  (scl [32,25], ⟨0, 0, [(25,-1),(32,1)]⟩),
  (scl [48,29,21,9], ⟨0, 0, [(9,-1),(21,1),(29,-1),(48,1)]⟩),
  (scl [74,51,19], ⟨0, 0, [(19,-1),(51,1),(74,1)]⟩),
  (scl [51,126,40], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [142,42,19,16], ⟨0, 0, [(16,1),(19,1),(42,-1),(142,-1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [142,48,19], ⟨0, 0, [(19,1),(48,1),(142,-1)]⟩),
  (scl [127,94,49,22], ⟨0, 0, [(22,1),(49,1),(94,1)]⟩),
  (scl [127,99,49,22], ⟨0, 0, [(22,1),(49,1),(99,-1)]⟩),
  (scl [96,50,49,22], ⟨0, 0, [(22,1),(49,1),(50,-1),(96,-1)]⟩),
  (scl [95,50,49,22], ⟨0, 0, [(22,1),(49,1),(50,-1),(95,1)]⟩),
  (scl [75,79,127,49], ⟨0, 0, [(75,1),(79,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [51,54,47,2,33], ⟨0, 0, [(2,-1),(33,1),(47,1),(51,1),(54,-1)]⟩),
  (scl [66,47,2,33,29], ⟨0, 0, [(2,-1),(29,1),(33,1),(47,1),(66,-1)]⟩),
  (scl [51,47,2,34,29,16], ⟨0, 0, [(2,-1),(16,1),(29,-1),(34,-1),(47,1),(51,1)]⟩),
  (scl [75,51,2,19], ⟨0, 0, [(2,-1),(19,1),(51,-1),(75,1)]⟩),
  (scl [75,24,19,123], ⟨0, 0, [(24,1),(75,1),(123,-1)]⟩),
  (scl [71,104,47,44,2,33,23,19], ⟨0, 0, [(19,1),(44,-1),(47,-1),(71,1),(104,-1)]⟩),
  (scl [38,26,19], ⟨0, 0, [(19,1),(26,-1),(38,-1)]⟩),
  (scl [37,26,19], ⟨0, 0, [(19,1),(26,-1),(37,-1)]⟩),
  (scl [32,26,19], ⟨0, 0, [(26,-1),(32,1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [19,6], ⟨0, 0, [(6,-1),(19,1)]⟩),
  (scl [4,33], ⟨0, 0, [(4,-1),(33,1)]⟩),
  (scl [40,35,19], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [60,2,33,19], ⟨0, 0, [(2,-2),(19,1),(33,1),(60,1)]⟩),
  (scl [57,47,41,2,33,29,19], ⟨0, 0, [(2,-4),(19,2),(29,2),(33,3),(41,-2),(47,1),(57,1)]⟩),
  (scl [62,41,2,33,29,19], ⟨0, 0, [(2,-2),(19,1),(29,1),(33,2),(41,-1),(62,1)]⟩),
  (scl [61,45,2,34], ⟨0, 0, [(2,-1),(34,1),(45,1),(61,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [77,104,47,41,2,37,24], ⟨0, 0, [(2,1),(47,-1),(77,-1),(104,-1)]⟩),
  (scl [77,41,2,37,24,19,-145], ⟨145, 1, [(2,-1),(19,4),(24,3),(37,1),(41,-1),(77,3)]⟩),
  (scl [77,47,41,2,37,24,19,-155], ⟨155, 1, [(2,-1),(19,3),(24,2),(37,1),(41,-1),(47,1),(77,2)]⟩),
  (scl [81,47,41,2,37,-24], ⟨24, 1, [(2,1),(37,-1),(41,1),(47,-1),(81,-1)]⟩),
  (scl [77,68,141,47,41,19], ⟨0, 0, [(68,1),(77,-1)]⟩),
  (scl [71,53,37], ⟨0, 0, [(37,1),(53,1),(71,1)]⟩),
  (scl [40,36,19], ⟨0, 0, [(36,1),(40,1)]⟩),
  (scl [66,104,47,44,2,33,23,19], ⟨0, 0, [(19,1),(44,-1),(66,-1),(104,-1)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [68,47,44,2,33,23], ⟨0, 0, [(2,-1),(47,1),(68,1)]⟩),
  (scl [69,45,19], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩),
  (scl [105,50,29], ⟨0, 0, [(29,1),(50,1),(105,1)]⟩),
  (scl [50,27,19,16], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [62,127,139,16,8], ⟨0, 0, [(8,-1),(16,-1),(62,-1),(127,-1),(139,1)]⟩),
  (scl [127,66,104,19,16], ⟨0, 0, [(16,1),(19,1),(66,-1),(104,-1),(127,-1)]⟩),
  (scl [124,105,66,159,19,16,8], ⟨0, 0, [(8,-1),(16,1),(105,1),(124,-1)]⟩),
  (scl [66,122,19,16,8], ⟨0, 0, [(8,-2),(16,2),(19,1),(66,-1),(122,-1)]⟩),
  (scl [126,105,66,159,19,16], ⟨0, 0, [(16,4),(19,1),(66,-1),(105,2),(126,-3),(159,-2)]⟩),
  (scl [68,2,19,16], ⟨0, 0, [(2,-2),(16,1),(19,1),(68,1)]⟩),
  (scl [51,67,2,19,16], ⟨0, 0, [(2,-2),(16,1),(19,1),(51,-1),(67,1)]⟩),
  (scl [51,66,2,19,16], ⟨0, 0, [(2,-1),(16,1),(19,1),(51,-1),(66,-1)]⟩),
  (scl [72,76,51,45,19], ⟨0, 0, [(45,1),(51,-1),(72,-1),(76,1)]⟩),
  (scl [80,102], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [69,2,9], ⟨0, 0, [(2,1),(9,-1),(69,-1)]⟩),
  (scl [70,75,51,40], ⟨0, 0, [(40,1),(51,1),(70,1),(75,-1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [75,51,81,163,19], ⟨0, 0, [(19,1),(75,1),(163,-1)]⟩),
  (scl [77,163,19], ⟨0, 0, [(19,1),(77,1),(163,-1)]⟩),
  (scl [51,81,44,2,9], ⟨0, 0, [(2,1),(9,-1),(44,-1),(51,1),(81,-1)]⟩),
  (scl [54,142,19,183], ⟨0, 0, [(19,-1),(54,1),(142,2),(183,-1)]⟩),
  (scl [57,51,81,142,44,19], ⟨0, 0, [(19,1),(57,1),(142,-1)]⟩),
  (scl [51,56,142,3,19,183], ⟨0, 0, [(3,-1),(19,1),(51,-1),(56,1)]⟩),
  (scl [60,51,81,142,3,19,183], ⟨0, 0, [(3,-2),(19,1),(51,-1),(60,1),(81,1),(142,-1),(183,1)]⟩),
  (scl [51,26,19], ⟨0, 0, [(19,1),(26,-1),(51,-1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩),
  (scl [54,142,44,19,8,-28], ⟨28, 1, [(8,-1),(19,-1),(44,1),(54,1),(142,1)]⟩),
  (scl [62,66,142,47,44,37], ⟨0, 0, [(47,-1),(62,1),(66,1)]⟩),
  (scl [75,54,47,44,19,8], ⟨0, 0, [(8,-1),(19,-1),(44,1),(47,1),(54,1),(75,1)]⟩),
  (scl [75,63,47,44,37,19], ⟨0, 0, [(19,1),(47,-1),(63,1),(75,-1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [72,75,62,47,44,37,19], ⟨0, 0, [(19,1),(47,-1),(72,1),(75,-1)]⟩),
  (scl [70,62,81,47,44,37,19], ⟨0, 0, [(19,1),(37,-1),(47,-1),(62,1),(81,-1)]⟩),
  (scl [63,78,44,37], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [77,63,44,37], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [72,77,62,44,37,19], ⟨0, 0, [(72,1),(77,-1)]⟩),
  (scl [71,56,47,37], ⟨0, 0, [(37,-1),(56,1),(71,-1)]⟩),
  (scl [77,56,47,44,37,19], ⟨0, 0, [(56,1),(77,-1)]⟩),
  (scl [60,77,44,37], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [54,155,145,47,44,37,19,-28], ⟨28, 1, [(19,1),(37,-2),(44,-2),(47,-5),(54,-1),(145,-3),(155,5)]⟩),
  (scl [19,11], ⟨0, 0, [(11,-1),(19,1)]⟩),
  (scl [70,142,19], ⟨0, 0, [(19,1),(70,1),(142,-1)]⟩),
  (scl [68,142,47], ⟨0, 0, [(47,1),(68,1),(142,-1)]⟩),
  (scl [57,47,3,9], ⟨0, 0, [(3,-1),(47,1),(57,1)]⟩),
  (scl [65,2,38,29,19,9], ⟨0, 0, [(2,1),(9,-1),(19,-1),(29,1),(65,1)]⟩),
  (scl [66,47,2,9], ⟨0, 0, [(2,1),(9,-1),(47,-1),(66,1)]⟩),
  (scl [72,2,19], ⟨0, 0, [(2,-1),(19,1),(72,1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  (scl [61,81,47,29,19], ⟨0, 0, [(19,-1),(29,1),(47,1),(61,-1),(81,1)]⟩),
  (scl [70,77,81,47,29,19,9], ⟨0, 0, [(70,1),(77,-1)]⟩),
  (scl [68,47,2,29,9], ⟨0, 0, [(2,-1),(29,1),(47,1),(68,1)]⟩),
  (scl [67,47,2], ⟨0, 0, [(2,-1),(47,1),(67,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [51,35,19], ⟨0, 0, [(19,1),(35,-1),(51,-1)]⟩),
  (scl [75,50,2,19], ⟨0, 0, [(2,-2),(19,1),(50,1),(75,1)]⟩),
  (scl [74,50,2,19], ⟨0, 0, [(2,-1),(19,1),(50,1),(74,-1)]⟩),
  (scl [49,26,9], ⟨0, 0, [(9,1),(26,-1),(49,-1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [75,-44,51,49,3,9], ⟨44, 1, [(3,1),(9,-1),(49,1),(51,1),(75,-1)]⟩),
  (scl [75,36], ⟨0, 0, [(36,1),(75,-1)]⟩),
  (scl [4,32], ⟨0, 0, [(4,-1),(32,1)]⟩),
  (scl [50,26,16,8], ⟨0, 0, [(8,-1),(16,1),(26,-1),(50,1)]⟩),
  (scl [142,3,-29], ⟨29, 1, [(3,-1),(142,1)]⟩),
  (scl [81,163,21], ⟨0, 0, [(21,1),(81,1),(163,-1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  (scl [59,-2,44,8], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  (scl [47,2,-96], ⟨96, 1, [(2,1),(47,-1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [-71,44,2,37,8], ⟨71, 1, [(2,1),(8,-1),(37,-1),(44,1)]⟩),
  (scl [80,2,21,-28], ⟨28, 1, [(2,-1),(21,1),(80,1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [80,142,-21], ⟨21, 1, [(80,-1),(142,1)]⟩),
  (scl [71,3,-9], ⟨9, 1, [(3,1),(71,-1)]⟩),
  (scl [4,48,26], ⟨0, 0, [(4,-1),(26,1),(48,1)]⟩),
  (scl [32,24], ⟨0, 0, [(24,-1),(32,1)]⟩),
  (scl [50,49,27,16], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [49,26,16], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [49,48], ⟨0, 0, [(48,1),(49,-1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  (scl [48,35,9], ⟨0, 0, [(9,-1),(35,1),(48,1)]⟩),
  (scl [-56,2,26], ⟨56, 1, [(2,1),(26,-1)]⟩),
  (scl [76,2,38,-26], ⟨26, 1, [(2,1),(38,-1),(76,-1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [47,26,9], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [126,-75,3,25], ⟨75, 1, [(3,1),(25,-1),(126,1)]⟩),
  (scl [4,38,-163], ⟨163, 1, [(4,1),(38,1)]⟩),
  (scl [71,-3,9], ⟨3, 1, [(9,1),(71,1)]⟩),
  (scl [40,26,8], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [47,44,26], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [32,27], ⟨0, 0, [(27,1),(32,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [30,9,-127], ⟨127, 1, [(9,1),(30,1)]⟩),
  (scl [142,3,43,21,9], ⟨0, 0, [(21,1),(43,1),(142,-1)]⟩),
  (scl [51,38,21,9], ⟨0, 0, [(9,-1),(21,1),(38,-1),(51,1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩),
  (scl [81,50,45,2,16], ⟨0, 0, [(2,-2),(16,1),(45,1),(50,1),(81,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-17],[418,423]),
  (scl [-46],[418,425]),
  (scl [-37,-25,-16],[418,429]),
  (scl [-14],[418,431]),
  (scl [-50,-48],[418,432]),
  (scl [-34,-24,-8],[418,436]),
  (scl [-49,-37,-8],[418,437]),
  (scl [-38,-25],[418,443]),
  (scl [-38,-26,-21],[418,447]),
  (scl [-39,-30,-8],[418,448]),
  (scl [-35,-30,-21,-8],[418,449]),
  (scl [-34,-30],[418,451]),
  (scl [-15],[418,467]),
  (scl [-18],[418,468]),
  (scl [-127,-48],[418,469]),
  (scl [-81,-48,-45,-16],[415,475]),
  (scl [-80,-42,-16],[418,483]),
  (scl [-77,-140],[418,484]),
  (scl [-78,71,-16],[418,485]),
  (scl [-80,-50],[415,491]),
  (scl [-44,-13,-8],[419,529]),
  (scl [-61,-144,-8],[419,530]),
  (scl [-40,-34],[418,608]),
  (scl [-40,-35,-21],[418,610]),
  (scl [-44,-34],[418,613]),
  (scl [-44,41],[418,615]),
  (scl [-49,-44,16],[418,616]),
  (scl [44,-41],[418,617])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-40,-27,-21],[418,618]),
  (scl [-44,-25],[418,619]),
  (scl [-40,-26,-21],[418,620]),
  (scl [-40,-25],[418,621]),
  (scl [-47,-21,127],[418,625]),
  (scl [-65,-44],[418,627]),
  (scl [-66,-44,-21],[415,418,628]),
  (scl [-75,-59,-49,-40,-37,-21],[418,632]),
  (scl [-75,-54,-49,-40,-37,-21],[418,633]),
  (scl [-75,-62,-49,-40,-37,-21],[418,634]),
  (scl [-60,-75,-49,-40,-37,-21],[418,635]),
  (scl [-63,-78,-49,-40,-37],[418,636]),
  (scl [-54,-78,-49,-40,-37],[418,638]),
  (scl [-62,-78,-49,-40,-37],[418,639]),
  (scl [-56,-78,-49,-40,-37,-21],[418,641]),
  (scl [-121,-53,-49,-40,-37,-23,-21],[418,642]),
  (scl [-53,-122,-49,-40,-37,-23,-21],[418,643]),
  (scl [-53,-49,-40,-37,-23,-21,-123],[418,644]),
  (scl [-124,-49,-40,-23,-21],[418,645]),
  (scl [-125,-49,-40,-37,-21],[418,646]),
  (scl [-57,-65,-49,-37,-21],[418,647]),
  (scl [-57,-69,-49,-37,-21],[418,648]),
  (scl [-57,-66,-49,-37],[418,649]),
  (scl [-121,-61,-49,-40,-37,-23,-21],[418,650]),
  (scl [-61,-122,-49,-40,-37,-23,-21],[418,651]),
  (scl [-61,-49,-40,-37,-23,-21,-123],[418,652]),
  (scl [-78,-55,-49,-40,-37,-21],[418,653]),
  (scl [-75,-55,-49,-40,-37],[418,654])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-51,-33,-21,-16],[417,660]),
  (scl [-49,-33,-16],[417,418,667]),
  (scl [-77,-44,-16],[418,668]),
  (scl [-61,-51,-81,-34,-16],[418,669]),
  (scl [-41,-16,127],[418,671]),
  (scl [-68,-81,-16],[418,673]),
  (scl [-98,-50,-22],[418,674]),
  (scl [-51,-45,-21,-16],[418,676]),
  (scl [-57,-81,-16],[418,677]),
  (scl [-81,-102,-41,-16],[418,680]),
  (scl [-81,-103,-41,-16],[418,681]),
  (scl [-81,-42,-21,-16,139],[418,684]),
  (scl [-42,-21,-16,140],[418,686]),
  (scl [-24,-13],[419,692]),
  (scl [-62,-13],[415,729]),
  (scl [-142,-34,-13],[418,733]),
  (scl [-45,-37,-13],[418,734]),
  (scl [-54,-13,142],[418,735]),
  (scl [-176,157],[418,739]),
  (scl [-51,-42],[418,740]),
  (scl [-43,-37,-13],[418,741]),
  (scl [-37,-25],[418,742]),
  (scl [-142,-2],[419,744]),
  (scl [-60,-69],[418,780]),
  (scl [-71,-57,-127,-50],[418,792]),
  (scl [-71,-55,-50],[418,793]),
  (scl [-69,-34],[418,794]),
  (scl [-60,-127,-81,-42,-34],[418,804])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-60,-80,-42,-34],[418,805]),
  (scl [-60,-79,-42,-34],[418,806]),
  (scl [-78,-2],[418,809]),
  (scl [-68,-2,-13,-8],[418,810]),
  (scl [-58,-45,-13],[418,864]),
  (scl [-45,-2,-13,178],[418,865]),
  (scl [-71,-45,-2,-35,-13,-8,201],[418,866]),
  (scl [-45,-2,-13,-8,128],[418,867]),
  (scl [-71,-45,-2,-13,-8,202],[418,868]),
  (scl [-71,-45,-2,-13,-8,179],[418,869]),
  (scl [-71,-45,-2,-13,-8,177],[418,870]),
  (scl [-71,-45,-2,-13,-8,180],[418,871]),
  (scl [-76,-128,-45,-2,-35,-178],[418,874]),
  (scl [-58,-34],[418,901]),
  (scl [-72,-75,-34,-21,-13],[418,902]),
  (scl [-71,-78,-13],[418,904]),
  (scl [-67,-78,-34,-21,-8],[418,906]),
  (scl [-67,-78,-34,-21,-13],[418,908]),
  (scl [-75,-61,-51,-13],[418,909]),
  (scl [-61,-78,-13],[418,910]),
  (scl [-97,-55,-34,-8],[418,911]),
  (scl [-101,-8],[418,912]),
  (scl [-51,-99,-55,-34,-13],[418,915]),
  (scl [-51,-94,-55,-34,-13],[418,916]),
  (scl [-60,-51,-97,-34,-13,-8],[418,918]),
  (scl [-60,-51,-95,-34],[418,919]),
  (scl [-60,-51,-96,-34],[418,920]),
  (scl [-60,-100,-34],[418,923])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-70,-78,-34],[418,924]),
  (scl [-80,-66],[418,927]),
  (scl [-75,-127,-160,-159,-34,175],[418,928]),
  (scl [-127,-67,-159,-50],[418,929]),
  (scl [-2,-34,-13,176],[418,931]),
  (scl [-77,-66,-47,-44,-2,-23,-13],[418,933]),
  (scl [-72,-3,-13],[418,935]),
  (scl [-44,-36],[418,936]),
  (scl [-77,-127],[418,937]),
  (scl [-73],[418,938]),
  (scl [-70,-159,-13,-8,158],[418,941]),
  (scl [-127,-13,34],[418,942]),
  (scl [-3,-39,-30],[418,943]),
  (scl [-51,-25,-21,-13],[418,945]),
  (scl [-51,-39,-21,-13],[418,946]),
  (scl [-51,-31,-21,-13],[418,947]),
  (scl [-98,-21,-8],[418,949]),
  (scl [-56,-69,-21],[418,950]),
  (scl [-3,-35,-30,-21],[418,951]),
  (scl [-48,-37,-8],[418,952]),
  (scl [-10],[418,953]),
  (scl [-127,49],[418,954]),
  (scl [-49,-38,-16],[418,956]),
  (scl [-142,-49],[418,957]),
  (scl [-2,-34,-24],[418,960]),
  (scl [-142,-43,-21,-16],[418,961]),
  (scl [-59,-34],[418,962]),
  (scl [-101,-41,-16],[419,964])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-71,-16],[415,965]),
  (scl [-72,-127,-16,139],[418,966]),
  (scl [-62,-127,55,-21],[418,967]),
  (scl [-59,-67,-21,-8],[418,968]),
  (scl [-70,-59,-8],[418,969]),
  (scl [-49,-30,-16],[418,972]),
  (scl [-68,-2,-21],[418,998]),
  (scl [-69,-55,-21],[418,1001]),
  (scl [-71,-127,-55,-21],[418,1002]),
  (scl [-57,-127,-69,-21],[418,1003]),
  (scl [-53,-65,-8],[418,1004]),
  (scl [-53,-66,-21,-8],[418,1005]),
  (scl [-72,-53,-127,-8],[418,1006]),
  (scl [-63,-127,-69],[418,1008]),
  (scl [-71,-54,-127,-8],[418,1009]),
  (scl [-54,-69],[418,1012]),
  (scl [-72,-127,-59,-8],[418,1013]),
  (scl [-59,-66,-21,-8],[418,1014]),
  (scl [-65,-59],[418,1015]),
  (scl [-5],[418,1018]),
  (scl [-40,-31],[418,1019]),
  (scl [-71,-127,-78,-40],[418,1021]),
  (scl [-78,-3],[418,1022]),
  (scl [-71,-57,-21],[418,1023]),
  (scl [-3,-45,-38],[418,1024]),
  (scl [-42,-29,-21,-9],[418,1025]),
  (scl [-45,-29,-9],[418,1026]),
  (scl [-43,-37,-21,-8],[418,1027])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [74,-125,-2,-24],[418,1028]),
  (scl [-163,-45],[418,1030]),
  (scl [-4,-48,-29,-21],[418,1032]),
  (scl [-48,-37,-21,-9],[418,1033]),
  (scl [-49,-29,-9],[418,1035]),
  (scl [-49,-38,-9],[418,1036]),
  (scl [-163,-49],[418,1038]),
  (scl [-57,-127,-64,-21],[418,1039]),
  (scl [-64,-55,-21],[418,1040]),
  (scl [-60,-64],[418,1042]),
  (scl [-63,-127,-64],[418,1043]),
  (scl [-3,-34,-24],[418,1045]),
  (scl [-76,-2,-21],[418,1048]),
  (scl [-74,-51],[418,1055]),
  (scl [-142,-42,-16],[418,1059]),
  (scl [-142,-48],[418,1060]),
  (scl [-75,-51,-2],[418,1070]),
  (scl [-75,-24,-123],[418,1071]),
  (scl [-71,-104,-47,-44,-2,-33,-23],[418,1072]),
  (scl [-38,-26],[418,1073]),
  (scl [-37,-26],[418,1074]),
  (scl [-32,-26],[418,1075]),
  (scl [-6],[418,1076]),
  (scl [-40,-35],[418,1078]),
  (scl [-60,-2,-33],[418,1079]),
  (scl [-57,-47,-41,-2,-33,-29],[418,1080]),
  (scl [-62,-41,-2,-33,-29],[418,1081]),
  (scl [-77,-41,-2,-37,-24,145],[418,1085])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-77,-47,-41,-2,-37,-24,155],[418,1086]),
  (scl [-77,-68,-141,-47,-41],[418,1088]),
  (scl [-40,-36],[418,1090]),
  (scl [-66,-104,-47,-44,-2,-33,-23],[418,1091]),
  (scl [-69,-45],[418,1093]),
  (scl [-50,-27,-16],[418,1096]),
  (scl [-127,-66,-104,-16],[418,1098]),
  (scl [-124,-105,-66,-159,-16,-8],[418,1099]),
  (scl [-66,-122,-16,-8],[418,1100]),
  (scl [-126,-105,-66,-159,-16],[418,1101]),
  (scl [-68,-2,-16],[418,1102]),
  (scl [-51,-67,-2,-16],[418,1103]),
  (scl [-51,-66,-2,-16],[418,1104]),
  (scl [-72,-76,-51,-45],[418,1105]),
  (scl [-75,-51,-81,-163],[418,1111]),
  (scl [-77,-163],[418,1112]),
  (scl [-54,-142,-183],[418,1114]),
  (scl [-57,-51,-81,-142,-44],[418,1115]),
  (scl [-51,-56,-142,-3,-183],[418,1116]),
  (scl [-60,-51,-81,-142,-3,-183],[418,1117]),
  (scl [-51,-26],[418,1118]),
  (scl [-54,-142,-44,-8],[418,419,1120]),
  (scl [-75,-54,-47,-44,-8],[418,1122]),
  (scl [-75,-63,-47,-44,-37],[418,1123]),
  (scl [-72,-75,-62,-47,-44,-37],[418,1124]),
  (scl [-70,-62,-81,-47,-44,-37],[418,1125]),
  (scl [-72,-77,-62,-44,-37],[418,1128]),
  (scl [-77,-56,-47,-44,-37],[418,1130])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-54,-155,-145,-47,-44,-37],[418,419,1132]),
  (scl [-11],[418,1133]),
  (scl [-70,-142],[418,1134]),
  (scl [-65,-2,-38,-29,-9],[418,1137]),
  (scl [-72,-2],[418,1139]),
  (scl [-61,-81,-47,-29],[418,1140]),
  (scl [-70,-77,-81,-47,-29,-9],[418,1141]),
  (scl [-51,-35],[418,1145]),
  (scl [-75,-50,-2],[418,1146]),
  (scl [-74,-50,-2],[418,1147]),
  (scl [-80,-2,-21],[419,1160]),
  (scl [-50,232,-2,237,-13],[1191,1194,471,1209,492,12,17,699,1306,1264,718,717,776]),
  (scl [-21,-2,237],[896,703,1424,17]),
  (scl [-48,-79,236,78],[1311,1188,790,811,1171,16]),
  (scl [-79,-8,232,236,-2,231,-13],[1191,1268,1263,883,1210,1276,459,472,1427,12,597,599,699,11,1306,802,1264,718]),
  (scl [-49,-80,-8,-2,231,-13],[1268,1263,883,1210,459,597,599,699,11,930]),
  (scl [-42,49,232,-13],[1191,605,759,12]),
  (scl [-43,49,232],[1191,433,598,12]),
  (scl [-80,-8,232,230,236,-2,231,-13],[1311,1268,1263,883,1210,1276,709,459,438,760,1161,1429,533,1323,707,1430,1431,11,508,1262,1083,10,773,873,16]),
  (scl [49,-81,41,44,232,230,236,78,231,-13],[1311,494,709,459,438,533,1323,1430,1431,707,11,508,1262,879,1083,564,10,16,873]),
  (scl [-8,232,230,240,236,-2,237,231,-13],[1268,1263,1276,459,1210,883,1428,1432,17,1433,597,599,699,11,1306,1264,718,717,801,723,803,19,800,796,797,1,860]),
  (scl [-49,-21,231,40,16],[597,599,611,1216,844,11]),
  (scl [49,48,-21,232],[1191,1323,12,1222]),
  (scl [-51,41,44,-49,231,230,224],[1415,1322,416,835,599,597,1265,1421,1158,11,570,607,1212,858,5,539,1196,10]),
  (scl [-49,233,231,230,224,16],[1415,1322,416,597,599,1216,835,844,1437,13,881,1162,1163,11,570,607,1212,858,5,539,1196,10]),
  (scl [-50,49,232],[1191,1194,471,12]),
  (scl [-33,229,29,22,23,26],[419,426,428,586,587,589,9]),
  (scl [-38,229,29,-8,26],[419,439,435,1197,450,456,540,542,9])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-39,229,29,-8,26],[419,439,435,441,1199,452,506,579,9]),
  (scl [-8,76,-47,-51,127,-228,240,230,223,-225,-226],[1380,1349,415,1311,419,1158,1421,1406,1371,435,439,539,565,566,719,4,1268,1276,567,583,584,846,1374,537,19,738,695,16,274,1440,1441,1442,10,1195,444,1201,454,507,9]),
  (scl [-34,25,30,-9,40,-81,-51,43,-228,231,-225,-226],[419,1311,547,552,546,544,494,1406,1371,1265,454,609,1214,11,1356,1083,1110,564,9,16,274]),
  (scl [44,45,40,42,43,231],[1217,11]),
  (scl [-29,34,-9,40,36,35,42,43,231,230],[830,548,430,1356,1445,553,578,10]),
  (scl [-31,34,33,32,36,35,230],[452,540,594,10]),
  (scl [-3,-37,236,-81,-51],[1311,494,1371,1352,711,1401,1400,16]),
  (scl [-48,236,76,78],[1311,811,1031,1171,16]),
  (scl [232,-228,-2,49,76,51,-16,-243],[417,1193,1202,1191,1311,1323,1250,1215,1330,1208,422,6,424,1431,1439,13,366,358,1449,12,605,614,884,1445,16,1083]),
  (scl [-43,-21,-8,230],[539,541,821,1357,445,446,1198,510,1066,10]),
  (scl [-42,236,-21,76,-16],[1311,1330,1208,482,1258,1058,16,1207]),
  (scl [236,43,-21,44,231,-81,-16],[1311,494,1330,1208,424,1452,1445,975,1083,564,16]),
  (scl [-21,49,-8,231,-223,-81,230,51,-16],[417,1193,1202,1323,1250,1215,422,6,464,13,1451,1453,129,1436,474,1205,1257,1258,476]),
  (scl [-49,-8,230,-16],[539,666,1247,835,1324,992,1196,1217,857,1309,10]),
  (scl [-36,44,231,40],[541,601,879,1445]),
  (scl [37,38,39,35,34,36,32,230,-16],[672,10]),
  (scl [-42,237,81,-16],[479,1206,17]),
  (scl [-81,-140,-139,-48,-16],[476,1205]),
  (scl [-45,38,34,-8,230,36,35,-16],[539,508,807,1457,1192]),
  (scl [-21,75,-2,236,232,74,48,78],[1311,1436,1370,640,16]),
  (scl [-237,223,-16,-228,-225,-243],[1415,1322,416,1380,1349,415,970,458,424,218,365,353,337,367,360,5,1455,565,1323,1431,1439,4,1250,719,13,567,1215,1265,1406,1421,1158,1445,1441,1082,1460]),
  (scl [-45,-2,-81,-51,-16,-228,-225],[1311,1415,1322,416,1374,1398,1397,1418,1251,494,1158,1421,1371,1330,1208,979,458,561,1083,1390,1094,16,15,350,216,5,567,1249,670,1460]),
  (scl [-2,-81,-51,-16,-228,-225,-243],[1415,1322,416,1311,1191,1330,496,1250,992,1215,494,1371,753,1265,470,1208,458,424,1268,1374,1463,1445,208,359,5,16,537,738,355,12]),
  (scl [-51,223,-16,-228,-225,-243],[1380,1349,415,1415,1322,416,1311,1462,1330,1208,970,458,424,486,487,1265,753,1371,1421,1158,17,494,496,1250,1215,1464,4,565,825,5,208,1445,508,1359,1083,564,826,1354,711,16,1457,202]),
  (scl [-3,51,-16,-228,-225,-243],[1415,1322,416,419,458,424,565,702,751,825,5,208,212,215,13,880,881,1391,1162,1163,1439,597,666,1247,835,1324,1325,971,1335,973,1169,1445,661,819,1029,1457,9,194]),
  (scl [-224,223,-16,-228,-225,-243],[415,1349,1380,970,1465,1466,4,1462,212,215,13,1209,492,1439,1422,17,992,682]),
  (scl [-49,223,-16,-228,-225,-243],[415,1349,1380,416,1322,1415,458,1467,5,970,1465,1466,4,1462,992,1455,1250,349,720,13,1209,492,776,17]),
  (scl [-50,45,44,49,40,-228,-225,-243],[880,881,1439,1445,355])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [45,223,-16,-228,-225,-243],[415,1349,1380,1468,1323,1250,1215,970,1465,1466,4,1462,424,1469,13,358,364,1431,1450,1445,494,1458]),
  (scl [-76,237],[494,760,790,17]),
  (scl [223,-16,-228,-225,-243],[1380,1349,415,970,1462,1465,1466,4,1468,1470,1471,1450,364,13,1209,492,1189,17]),
  (scl [-50,-8,240,237,231,232,-223,-16,-228,-225],[979,1330,424,1209,492,880,881,1439,17,597,657,992,1455,1251,1254,678,1255,1256,682,1445,1250,105,106,488,562,1422,549,1119,1156,888,528,685,828,959,513,514,1095,19,1392,15,502,516,1331,14,1097]),
  (scl [-16,-228,-225,-243],[1415,1322,416,1311,424,458,1330,1208,1472,114,42,112,117,118,119,5,1471,539,1473,13,486,487,1265,753,1371,1421,1158,17,496,1250,1215,1445,508,1083,807,564,1192,1197,444,16,1457,107]),
  (scl [-45,-81,-47,-51,76,49,230,223,224,-226,-228,-225],[1311,1415,1322,416,419,1406,1371,1323,713,1083,1175,1110,564,16,300,274,1443,5,544,546,552,1185,550,1356,9]),
  (scl [-9,45,-81,-51,43,49,231,230,223,-226,-228,-225],[419,1380,1349,415,1158,1421,1406,1265,1323,544,546,548,552,569,830,858,1185,547,550,1445,1444,553,578,983,1113,1446,10,9,4,1448,274]),
  (scl [-228,-225,-243],[1311,415,1349,1380,416,1322,1415,1191,1190,1203,1474,7,176,76,283,290,295,299,302,1438,1471,1323,1431,1439,13,470,486,487,1371,12,17,1475,1476,5,565,566,1443,4,300,1268,1276,1374,537,16,738]),
  (scl [-40,33,37,32,230,39,-51],[1158,1421,570,1212,10]),
  (scl [34,29,37,-3,229,230,27,39,-51],[419,1406,702,751,1440,825,1158,1421,1447,10,1197,450,827,9]),
  (scl [-3,229,230,27,163,39,142,-51],[419,1406,702,751,711,819,1479,444,1201,454,1369,9]),
  (scl [-34,25,29,24,23,22,229,27,26],[419,1201,454,9]),
  (scl [229,230,2,-49,223,-51,-21],[1380,1349,415,419,1046,1364,835,948,1158,1421,1406,1480,4,595,596,817,995,1077,1152,1178,843,1481,1447,10,9,585]),
  (scl [-4,224],[1415,1322,416,566,569,5]),
  (scl [230,-231,2,-49,223,-51,-226,-21,-225],[1380,1349,415,1415,1322,416,1364,835,1158,1421,1482,178,1483,4,565,825,711,5,830,1187,10,837]),
  (scl [-2,-21,-49,-51,-8,-226,224,231,-225],[1311,640,1371,1276,1426,1374,1370,16,319,327,1455,1438]),
  (scl [-65,-127,58,52,234,61,-21,-49,-8],[766,812,838,840,944,1000,1340,1348,878,14]),
  (scl [-66,-29,-21,234,61,-8],[719,514,513,781,894,903,1341,1010,1347,900,762,1332,14]),
  (scl [-67,-40,74,-21,76,236,77],[1311,488,655,16]),
  (scl [-68,74,-21,76,236,77],[1311,907,1149,16]),
  (scl [-64,45,43,42,231],[512,629,1445]),
  (scl [-65,-49,26,43,42,2,-21,234,231,224,229],[1415,1322,416,419,1046,597,1223,1445,545,1221,622,858,1350,5,435,439,528,9,513,514,719,1486]),
  (scl [-66,27,45,26,43,42,2,-21,234,231,224,229],[1415,1322,416,419,1224,1445,545,1221,622,858,1350,5,435,439,528,9,1487]),
  (scl [-67,77,45,-81,74,43,42,-21,76,231,236],[558,1488,1445]),
  (scl [-72,-49,-51,2,-21,76,234,231,236,224,229],[1311,1415,1322,416,419,1046,640,1406,1371,502,521,555,774,16,495,1435,545,1221,622,858,1350,5,435,439,528,520,732,9,513,514,719,516,1332,1342,1346,14]),
  (scl [-40,-70,77,-51,76,236],[1311,1371,1020,1109,16]),
  (scl [40,71,-81,-49,-51,-21,231],[597,753,1265,1445,1435,1215,496,1250]),
  (scl [71,-81,-49,-51,2,-21,76,235,234,231,236,224,229],[1415,1322,416,419,1494,1265,753,1371,597,640,1493,1406,1046,1492,1491,1490,1489,1496,545,1221,622,858,1350,1495,5,15,435,439,528,1269,1319,1337,1007,1345,1016,9,513,514,719,1332,1339,1343,14])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-230,-223,-226,-225],[1311,419,416,1322,1415,82,87,67,77,24,86,81,83,84,85,1471,8,464,896,1426,13,470,487,1371,1406,1436,17,640,1046,1497,501,505,1330,1353,1184,1435,545,1221,622,858,1350,5,435,439,528,9,513,514,719,829,1338,1344,1017,1351,14,16,562]),
  (scl [-22,102,-21,240,-51],[658,664,665,19]),
  (scl [-61,-37,-23,-21,243,126,-40,-49],[1237,1236,1243,1241,1242,21]),
  (scl [-55,-37,-21,236,76,74,-40,-49],[1311,640,1244,1245,16]),
  (scl [-56,-37,-21,236,76,74,-40,-49],[1311,640,562,1232,16]),
  (scl [-59,-37,-21,236,76,74,-40,-49],[1311,640,1225,637,16]),
  (scl [-23,-21,234,243,236,237,-51,-40,-49,-71,230],[1311,1353,487,486,17,1471,1056,1371,1388,1381,1212,607,570,1184,835,640,505,501,626,679,10,535,1089,1500,1501,1502,1503,14,1226,1230,16]),
  (scl [-22,-21,240,-51],[663,1499]),
  (scl [-29,-51,-40,39,230],[607,430,455,1478]),
  (scl [-27,33,-51,230],[1158,1421,506,507,542,746,1182,10]),
  (scl [-31,34,33,-51,230],[1158,1421,845,1447]),
  (scl [24,25,22,229,29,23,-51,-223,-226,-225],[419,1415,1322,416,1498,1406,1440,1507,1158,1421,753,1265,1481,1508,9,450,545,585,591,603,10,1199,508,835,1445,1323,25,1185,5]),
  (scl [-39,-24,-51,-223,-226,-225],[1415,1322,416,622,552,753,1265,508,578,579,1445,5,25]),
  (scl [-224,16,40,48,-223,-226,-225],[26,22,25,8,1435,1436]),
  (scl [-56,77,76,236,-8,-24,74],[1311,562,841,16,568]),
  (scl [-57,77,76,236,-37,-8,-24,74],[1311,563,783,16,568]),
  (scl [-60,77,76,236,-37,-44,-51],[1311,1371,554,726,16]),
  (scl [-62,77,-81,76,-47,236,235,-37,-8,-24,74],[1311,557,823,1223,549,512,505,630,1411,568,16,1049,1410,15]),
  (scl [-63,77,76,-47,236,-37,-44,74],[1311,1409,1126,16]),
  (scl [77,61,-81,76,-47,236,235,234,-37,-8,-24,-51],[1311,823,567,1156,1215,678,536,535,828,1371,1512,1513,1514,1515,1516,14,1011,1408,568,16]),
  (scl [61,-81,76,-47,236,235,234,-37,-8,-24,-51],[823,1215,678,557,536,535,1223,549,512,828,567,1156,1517,1127,1413,1131,738,537,1407,1416,1135,1403,14,505,1412,1121,15]),
  (scl [-24,33,229,29,-51,-223,-226,-225],[1415,1322,416,1191,1158,1421,1406,487,486,470,1498,552,622,685,1167,1510,1511,5,823,1441,1216,1195,10,465,8,69,71,72,73,74,75,12,1471,17,559,560,1518,528,1211,981,695,846,19]),
  (scl [22,229,29,23,-51,-223,-226,-225],[1415,1322,416,1158,1421,1406,753,1265,1498,1440,1519,1509,1197,444,1219,1221,1267,1053,10,441,508,835,1445,550,25,5]),
  (scl [-22,-51,-223,-226,-225],[1415,1322,416,439,544,5,22,32,8,1505]),
  (scl [-49,233,231,230,224],[416,1322,1415,1438,458,1455,5]),
  (scl [-229,48,-223,-226,-225],[1498,23,78,79,80,66,8,1436,1522]),
  (scl [-51,-21,236,235,234,237,231,229,-49,224,230],[1426,896,1471,487,17,1497,1330,1216,844,1437]),
  (scl [-40,127,27,26,229,224],[1415,1322,416,419,545,1221,622,858,1350,5,435,439,719,9])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [231,-49,224,-223,-226,-225],[1170,1523,1498,1522,98,70,95,96,97,8,1047,1046,1524,963,1525,1435,992,1250]),
  (scl [-16,-81,-51,-49],[1330,992,496,1250]),
  (scl [-23,224],[1415,1322,416,435,546,5]),
  (scl [34,33,-127,32,37,36,35,-49,230],[835,699,10,822]),
  (scl [-55,-13,69,71,65,66,-127,-8,68,-51,235],[701,500,520,791,15]),
  (scl [-57,64,69,71,65,66,68,235],[730,774,783,15]),
  (scl [-60,64,69,71,65,66,-29,68,-51,235],[516,523,725,15]),
  (scl [-13,56,59,53,69,54,71,65,66,61,-8,-29,68,-51,235,234],[719,514,513,701,1260,1530,1531,1532,14,502,524,1183,15]),
  (scl [-63,69,71,65,66,-127,68,-51,235],[502,524,1368,1183,15]),
  (scl [-64,63,56,59,53,54,61,-8,-29,-21,234],[719,514,513,1366,1367,518,1365,14]),
  (scl [-67,-34,-8,74,-21,76,236,77],[1311,488,1290,16]),
  (scl [55,60,57,63,56,59,53,54,61,-127,58,52,-21,234],[1332,14]),
  (scl [-34,71,65,61,-8,-29,-81,-51,74,-21,76,236,235,234,77],[1487,719,514,513,1489,511,1272,855,1328,862,1534,1535,1531,1532,1536,1537,520,791,15]),
  (scl [-55,72,69,64,71,65,66,-127,-8,68,-51,235],[978,791,15]),
  (scl [-56,72,69,64,71,65,66,68,235],[504,841,15]),
  (scl [-59,72,69,64,71,65,66,-8,68,-21,235],[1333,1334,15]),
  (scl [72,60,69,64,53,71,65,66,61,-127,-8,58,52,68,-51,-21,235,234],[1531,1534,1539,1540,1541,1537,1011,1044,15]),
  (scl [69,64,53,71,65,61,-8,-29,68,-51,-21,235,234],[1487,719,514,513,1534,1531,1532,1542,521,1346,732,520,1537]),
  (scl [71,61,-8,-29,-81,-51,-21,76,236,235,234,-49,230],[514,513,719,1486,455,430,640,958,1489,1037,612,1538,1529,656,1041,1543,1269,1319,1337,1345,1016,1339,1343,1537]),
  (scl [-49,224,-223,-226,-225],[1415,1322,416,1311,1528,1498,640,1170,1523,1526,93,68,89,90,91,92,1471,8,464,896,612,958,1037,1426,13,487,1521,17,1520,430,455,513,514,1362,5,719,528,1544,501,1353,1184,829,1338,1344,1017,1537,562,862,16,1529,624]),
  (scl [-231,50,29,22,23,-223,-226,-225],[78,89,1520,13]),
  (scl [-39,229,-21,29,-8],[445,1442]),
  (scl [-38,229,-21,29,-8],[1198,1441]),
  (scl [-35,24,31,27,229,-21,29,-8,23],[419,439,442,446,1200,9]),
  (scl [-34,27,229,29,-8,23],[439,1195,444,510,1481]),
  (scl [-35,231,43,-21],[602,604,1213,754,1445]),
  (scl [-233,-21,-8,224,-223,-226,-225],[1498,1451,1528,439,1545,1323,719,464,1546,1551,539,80,94,1436,1034,758,1321,1547,1548,1550,10,1066,1440]),
  (scl [-51,29,22,23,-223,-226,-225],[470,1520,1523])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-233,-8,224,-223,-226,-225],[70,1552,8]),
  (scl [-50,49,-223,-226,-225],[464,1439,8,69]),
  (scl [-228,30,25,-9,-29,-51,-223,-226,-225],[858,1158,1421,753,1265,487,486,1498,74,68,17,1446,1444]),
  (scl [-51,224,-223,-226,-225],[1415,1322,416,1545,1323,1528,470,1265,753,1521,1553,719,5,858,550,1356,1185,1556,8,1436,993,88,1445]),
  (scl [-44,36,37,33,32,35,230],[553,578,1214,10]),
  (scl [224,-223,-226,-225],[1415,1322,416,419,1498,1528,1545,1323,1555,1557,13,70,80,89,94,1554,8,1431,5,1436,1551,544,548,552,830,858,550,1185,996,1361,1034,1054,1558,1445,712,824,714,9]),
  (scl [-53,-37,-23,126,-40,-49,-21,243],[1237,1236,1233,1234,1235,21]),
  (scl [-57,-37,71,68,64,-49,-21,235],[1238,1239,1240,1531]),
  (scl [-62,-37,-40,-49,74,76,-21,236],[1311,640,1227,1231,16]),
  (scl [-60,-37,-40,-49,74,76,-21,236],[1311,640,556,1228,16]),
  (scl [-54,-37,-40,-49,74,76,-21,236],[1311,640,1226,1230,16]),
  (scl [-223,-226,-225],[1311,419,1498,1559,33,26,22,31,23,25,27,28,29,30,8,1471,464,896,13,470,487,1265,753,1371,1406,1521,1436,17,597,640,835,1046,1527,1490,1489,1511,545,607,1221,622,1350,1056,1506,9,626,679,1504,1478,535,1500,1501,1502,1503,1560,1561,1562,1563,1564,14,631,1229,16]),
  (scl [-49,4,-51,-224,-37,-21,-226,-225],[1380,1349,415,1311,1371,1565,640,1364,711,4,1276,1426,1374,1370,193,16]),
  (scl [-51,-224,-37,48,-40,-21,-226,-225],[1380,1349,415,896,1565,487,994,1566,1436,190,189,1426,17,1448,4]),
  (scl [-224,-37,48,-40,-21,-226,-225],[1191,1380,1349,415,419,430,1220,1218,1350,622,1221,545,464,1565,1567,963,13,1222,192,188,180,12,1426,1364,711,4,595,596,9]),
  (scl [-37,48,-40,-21,-226,-225],[1415,1322,416,419,1220,1218,1350,858,622,1221,545,464,430,1568,1528,5,439,1196,465,9,1436,13,306]),
  (scl [-32,48,9,-21,-226,-225],[1415,1322,416,1380,1349,415,1311,1565,539,825,1152,5,4,1276,1426,1370,190,193,1436,640,958,892,16]),
  (scl [-224,48,-40,-21,-226,-225],[1380,1349,415,419,1388,607,1569,1212,1381,832,570,858,1570,10,1220,1218,1350,622,1221,545,464,1565,184,182,183,185,177,1426,1436,13,1505,1325,994,4,702,819,9]),
  (scl [48,-40,-21,-226,-225],[1415,1322,416,1380,1349,415,1388,1381,858,832,1212,607,570,464,1565,1569,1570,10,1571,1483,5,565,4,1426,318,313,316,13,1485,1436]),
  (scl [-230,-233,127,26,27,-40,-226,-225],[183,303,1525]),
  (scl [-8,230,-48,36,35,39,34,33,38],[539,1321,10]),
  (scl [-40,-21,-226,-225],[1415,1322,416,1380,1349,415,419,464,1565,545,570,607,1212,1221,622,832,858,1350,1381,1388,1218,1220,1572,461,470,13,1573,1574,5,192,191,180,1471,1426,1449,1352,4,595,596,1360,9]),
  (scl [34,39,27,26,38,32,33,29,24,23,22,35,229,36,230],[419,1447,10,585,1267,9]),
  (scl [-34,27,26,29,24,23,22,229],[444,1481]),
  (scl [-39,44,231,43,40,-21],[508,600,1445]),
  (scl [27,39,26,38,32,33,29,24,23,22,35,229,36,230],[1577,1576]),
  (scl [39,26,230,38,32,33,29,24,23,22,35,229,36],[1579,507,746,10]),
  (scl [-48,-224,230,-21,-226,-225],[1380,1349,415,1575,464,1565,470,598,1034,1052,13,192,191,187,180,1471,1426,1449,1551,1352,4,595,596,817,1360,1077,1152,1178,863,1166,1215,1578,1580])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-32,48,-21,-226,-225],[548,1570]),
  (scl [-233,16,48,-224,-21,-226,-225],[1575,188,187,1436,1435]),
  (scl [237,27,-51,4,229,39,230,-21,223],[1380,1349,415,948,487,896,1426,17,4,1155,1480]),
  (scl [-22,223],[1380,1349,415,592,595,751,4]),
  (scl [-38,26,29,23,229,24,22],[419,1197,450,540,542,9]),
  (scl [-36,-21,-226,-225],[1575,464,755,1034,1037,1158,1456,1436,13,320]),
  (scl [23,38,230,26,39,33,36,35,29,22,24,229],[419,1580,603,845,1053,1182,9]),
  (scl [-23,230,-21,-226,-225],[1380,1349,415,1311,1565,596,702,1528,4,1581,1276,1426,1370,190,193,1436,640,958,892,16]),
  (scl [-48,8,-35,230,-21,-226,-225],[1415,1322,416,1581,1172,5]),
  (scl [26,29,229,39,33,24,230,-21,-226,-225],[1415,1322,416,419,1589,1587,464,1565,1585,1586,1588,440,453,612,1421,1549,1323,13,1590,1436,188,5,550,1185,9]),
  (scl [-26,39,33,230,36,-21],[446,1198,510,1051,1379,10]),
  (scl [-233,-9,4,-232,-21,-225,40,44,-226,-29],[1380,1349,415,1356,1355,1565,325,320,1426,1445,4,1186,819]),
  (scl [44,-9,-232,4,-21,-29],[1190,1203,417,1193,1202,1380,1349,415,434,6,458,7,1565,1356,1355,858,464,1593,13,753,948,1445,819,321,4,1426]),
  (scl [-9,-232,4,-21,-29],[1202,1193,417,1203,1190,464,455,430,434,458,830,6,7,1587,1594,754,993,1558,13,314]),
  (scl [-226,-225,74,-51,77,3,-232,4,-21],[1380,1349,415,1311,1565,4,1276,1426,1370,1374,16,326]),
  (scl [-2,-230,-16,-225,-127,-21],[1311,976,1224,687,896,1330,963,496,17,1208,1323,992,657,662,979,958,1310,1418,1336,1370,1374,1397,987,16,15,374]),
  (scl [-225,-8,-232,4,-21,-29],[1203,1190,1380,1349,415,719,1323,958,687,963,1310,565,896,1596,7,1330,979,1455,662,657,496,955,17,828,1597,4,528,125,126,127,1543,481,1489]),
  (scl [-71,-127,61,234,-49,142,-13,-21],[699,1287,1263,691,779,1260,538,501,1353,1184,1338,905,14]),
  (scl [-49,2,-237,-223,-51,-13,-21],[1190,1203,1415,1322,416,948,1263,691,752,422,7,779,701,538,459,434,699,1435,784,1272,1287,64,159,152,161,1528,5,1550,528,719,1599,1543,503,515,519,895,724,1537]),
  (scl [49,-237,-223,-51,-13,-21],[1190,1203,1415,1322,416,1316,1315,688,689,1158,1421,753,1265,470,422,7,709,459,438,434,1323,533,1436,707,10,263,154,5,1445,807]),
  (scl [-237,-223,-51,-13,-21],[1190,1203,1311,1371,422,7,459,1601,640,1435,1600,163,1276,1370,1374,16]),
  (scl [78,236,-49,-223,-51,-13,-21],[1190,1203,1311,1415,1322,416,640,1602,1471,1371,1489,487,896,17,699,862,925,1287,1272,784,459,422,1435,948,1263,691,7,779,1260,701,538,434,787,16,488,534,788,897,898,1288,1292,15,162,157,62,14,5,1298,1299,1300,921,922,1301,1295,1318,18]),
  (scl [-60,98,-8,239,-34,-51,-13],[1295,1298,1299,1300,921,922,1301,18]),
  (scl [236,-49,-223,-51,-13,-21],[1190,1203,1415,1322,416,487,896,1602,17,699,862,925,1287,1272,784,459,422,1435,640,1471,948,1263,691,1371,7,779,1260,701,538,434,1489,1603,555,1291,1302,813,1289,785,1293,15,162,157,62,5,1295,1318,1604,14,1294,913,914,1296,1297,917,18]),
  (scl [-49,-223,-51,-13,-21],[1190,1203,1415,1322,416,487,896,1602,17,1426,948,1263,691,1315,752,1406,422,7,779,1260,1259,538,459,434,699,1435,784,1272,1287,925,862,1605,63,165,164,158,151,160,1528,5,1505,1481,1318,528,719,1604,1599,1533,503,519,895,14]),
  (scl [-223,-51,-13,-21],[1190,1203,1415,1322,416,1316,1315,688,689,1158,1421,753,1265,470,422,7,709,459,438,434,1606,1323,533,1436,707,10,60,154,5,1445,807]),
  (scl [-224,49,-51,-13,-21],[1190,1203,1380,1349,415,419,1158,1316,1323,707,1421,688,438,709,533,10,470,1436,1607,1585,1317,1315,891,752,948,1406,422,7,700,1259,263,257,1426,4,702,819,9]),
  (scl [49,-51,-13,-21],[1190,1203,1415,1322,416,1380,1349,415,419,1607,1585,1317,1316,1315,891,688,752,1158,1421,1406,470,422,7,709,700,1259,438,434,1323,533,1436,707,10,1608,1528,5,565,719,4,9,1426,409])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [71,-127,235,67,-201,-176,68,72,-8,-34,64],[1264,1272,784,763,761,767,860,15]),
  (scl [-8,-51,-13,-21],[1190,1203,1380,1349,415,1311,459,422,1609,1435,699,640,1607,1371,7,701,700,565,4,1276,1418,1336,1426,1370,1374,1306,567,16,1264,991,899,414,718,717,721,1610,704,706,2]),
  (scl [-34,-2,-224,-13,-226,-21],[1311,1370,1426,1276,459,422,533,893,640,1435,892,267,16]),
  (scl [-2,-224,-13,-226,-21],[464,1276,1426,1370,1612,699,1609,13,269,268,1449,1436]),
  (scl [49,-237,-224,-13,-226,-21],[464,1609,13,266,268,1436,1431,770,1551]),
  (scl [-237,-224,-13,-226,-21],[1380,1349,415,1613,701,700,1259,459,434,422,464,1614,1325,1047,1046,699,1435,784,1272,64,266,1585,4,13,702,748,747,1165,889,890,1308,819,15,1577,259]),
  (scl [-51,-34,-224,-13,-226,-21],[1380,1349,415,459,422,533,1435,1261,1272,784,510,507,1615,1613,701,700,1259,434,896,487,1607,17,1585,4,925,702,748,747,1165,890,1308,819,15,1577,259]),
  (scl [-34,-224,-13,-226,-21],[1380,1349,415,1613,700,1259,459,438,422,464,420,510,533,1261,612,1037,1435,1616,963,13,707,61,261,258,1585,4,702,819,1588]),
  (scl [-231,-233,49,76,2,-224,4,-226,-21],[1380,1349,415,61,264,265,4,1436,1352,1449]),
  (scl [232,231,49,-13,-21],[1436,1431,770,1551]),
  (scl [-35,231,-13,-21],[1551,756]),
  (scl [-43,230,35,49,-13,-21],[1323,707,533,709,438,541,1266,757,10]),
  (scl [39,36,23,22,229,230,35,49,-13,-21],[1323,707,533,709,1259,438,1592,1588,10,430]),
  (scl [-39,43,231,40,-21],[578,1578]),
  (scl [-224,49,-13,-226,-21],[1380,1349,415,464,1609,13,700,459,1613,1615,1471,1618,1619,1620,262,65,260,1585,4,702,1621,1623,1622,755,1456]),
  (scl [-229,-232,3,-233,4,-226,-21],[1380,1349,415,410,153,1426,4]),
  (scl [231,49,-13,-226,-21],[416,1322,1415,1380,1349,415,1323,434,1624,5,719,1210,565,439,1528,464,1609,13,700,459,1619,1620,1456,1625,1547,1622,155,411,4,1426]),
  (scl [-232,-231,3,-233,4,-226,-21],[1380,1349,415,156,412,4,1426]),
  (scl [49,-13,-226,-21],[1415,1322,416,1380,1349,415,700,1259,434,464,1323,1609,13,1624,1528,5,565,719,1626,1627,1436,770,758,999,1549,150,4,1276,1426,1370,1449,413]),
  (scl [-13,-226,-21],[1415,1322,416,1380,1349,415,464,422,434,459,1259,700,1628,1170,1047,958,1046,699,1435,1617,1528,5,439,565,1611,963,13,719,1627,1577,150,4,1276,1426,892,1461,413]),
  (scl [-233,-231,-49,-226,-21],[417,1193,1202,1380,1349,415,1415,1322,416,1047,1325,835,1629,6,1565,1585,323,187,311,305,1426,1483,1528,4,565,819,5,1440,552,1591]),
  (scl [2,-231,-49,-226,-21],[417,1193,1202,1380,1349,415,1415,1322,416,1311,464,1630,13,487,958,640,1629,6,1565,896,1484,313,312,181,1471,17,1483,1527,4,1216,565,1352,5,16,1150]),
  (scl [-231,-49,-226,-21],[417,1193,1202,958,1170,1629,6,1631,1276,1426,892,321,324,1461]),
  (scl [-49,-226,-21],[417,1193,1202,1380,1349,415,1415,1322,416,1629,6,1587,1575,1565,896,597,599,835,1170,611,612,1582,1632,1435,1445,458,1330,970,666,1247,1324,992,661,988,1457,1250,1597,963,496,4,17,565,184,5]),
  (scl [-232,-237,2,231,-226,-21],[417,1193,1202,1380,1349,415,1415,1322,416,1629,6,1565,1585,1575,464,190,325,316,307,1483,1528,13,4,753,1406,948,565,819,1623,5,1440,552,1591]),
  (scl [-237,2,231,-226,-21],[417,1193,1202,1380,1349,415,1415,1322,416,1633,1629,6,1587,1575,1565,464,1634,1436,1431,470,997,1623,13,192,318,309,1483,4,565,819,5,552,830,1591,1592]),
  (scl [-3,39,-48,76,-226,-21],[417,1193,1202,1415,1322,416,464,470,13,997,1629,6,1587,565,1352,819,1449,191,308,317,5,552,830,1591,1592]),
  (scl [-48,2,231,-226,-21],[417,1193,1202,1380,1349,415,1635,1471,1629,6,1575,1565,464,470,598,13,1623,1636,4,1483,183,1581])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-4,48,231,-226,-21],[417,1193,1202,1633,1436,1629,6,1575,464,817,970,1077,1483,1583,182,179,13,753,1406,995,1623,1591]),
  (scl [-224,2,231,-226,-21],[415,417,1193,1202,1349,1380,1629,6,1565,1637,1638,4,702,1633,1436,1635,1585,1575,464,188,182,179,13,753,1406,948,1623,819,1584,1440,1507]),
  (scl [39,230,2,231,-226,-21],[416,415,417,1193,1202,1349,1380,1322,1415,1637,1638,1633,1436,1629,6,1565,4,565,1639,5,1595,830,552,1582,1635,1587,1575,896,464,1592,1591,306,13,487,1265,753,1421,1187,993,17,1445,1155,826,711,10]),
  (scl [-39,2,231,-226,-21],[416,415,417,1193,1202,1349,1380,1322,1415,419,1633,1629,6,1565,1637,1638,4,565,1639,5,550,1323,1185,1436,1595,552,702,1585,1575,464,445,452,506,578,1578,9,753,306,13]),
  (scl [2,231,-226,-21],[417,1193,1202,1380,1349,415,1415,1322,416,1311,1633,1629,6,1575,1565,896,464,1635,1471,1637,1436,1638,4,565,1352,1639,5,1641,1640,314,315,13,487,1265,753,1371,993,17,1445,1083,564,16]),
  (scl [-230,-2,-226,-21],[417,1193,1202,1370,1426,1276,1633,1629,6,316,319,1436,1449]),
  (scl [-48,76,-237,78,-225,-226,50],[470,1449,13,327]),
  (scl [231,-226,-21],[417,1193,1202,1311,1415,1322,416,1633,1629,6,1587,1575,464,1642,1276,1426,1370,1643,1644,1582,1436,190,325,326,13,1265,753,1371,1421,1374,16,1083,1445,993,5,465,1119,1558,428]),
  (scl [-2,-226,-21],[417,1193,1202,1645,1633,1629,6,464,1276,1426,1370,321,1644,1436]),
  (scl [-48,2,-231,-225,-226,50],[1380,1349,415,1565,470,13,323,322,187,1471,1449,1483,1352,4]),
  (scl [-226,-21],[1202,1193,417,1380,1349,415,1415,1322,416,419,464,1629,6,1565,1585,1633,1323,1645,1646,1647,1436,186,320,304,310,1483,1528,13,4,1406,948,565,819,5,1440,552,1185,550,547,1591,9,452]),
  (scl [224,33,38,36,35,26,-231,127,-232,2,-16],[417,1193,1202,1415,1322,416,1380,1349,415,1250,1215,422,6,970,458,1528,5,439,565,719,823,4,120,122,1442,1588]),
  (scl [-51,-231,127,-232,2,-21],[1190,1203,417,1193,1202,1380,1349,415,419,1648,7,422,6,970,1406,1421,1158,948,659,1246,982,1649,228,220,45,224,1585,4,1507,702,819,1584,685,452,833,9]),
  (scl [-231,127,-232,2,-21],[1190,1203,417,1193,1202,1380,1349,415,1415,1322,416,1648,7,422,6,970,458,464,1650,13,128,227,4,5,565]),
  (scl [-8,51,49,-232,2,-21],[417,1193,1202,1190,1203,1380,1349,415,464,13,1323,1651,1648,7,1250,1215,422,6,970,424,896,565,4,130,123,1454,1451,17,1458,11,977]),
  (scl [-45,39,35,-3,230,36,-16],[825,1359,826,1354,711,1457]),
  (scl [43,-3,22,229,230,231,44,-21],[1190,1203,702,1648,7,424,1456,1551,1623,1653,1445,824,1372,819,685,1440,1586,1588]),
  (scl [33,38,35,39,29,23,22,229,230,36,-21],[1190,1203,1648,7,685,1592,1588]),
  (scl [-33,29,23,22,229],[1066,1440]),
  (scl [39,29,25,-3,22,229,230,36,-21],[1190,1203,419,702,1656,1648,7,685,1592,1586,1588,440,453,1320,9]),
  (scl [51,49,-232,2,-21],[417,1193,1202,1190,1203,1415,1322,416,1380,1349,415,419,1648,7,424,1323,1250,1215,1651,1456,422,6,970,458,464,13,1652,5,225,221,46,1585,4,702,1654,745,1327,819,685,1657,445,452,506,1314,9]),
  (scl [49,-232,2,-21],[1190,1203,1648,7,424,1323,1250,1215,1651,1658,1265,753,1253,1445]),
  (scl [3,223,2,4],[415,1349,1380,4]),
  (scl [8,224,9],[416,1322,1415,5]),
  (scl [225,13],[417,1193,1202,6]),
  (scl [226,16],[1190,1203,7]),
  (scl [24,22,30,31,27,229,26,25,29,23],[419,9]),
  (scl [232,48,47,49],[1191,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [236,75,77,78,74,76],[1311,16]),
  (scl [-224,-237,-44,31,30,25,27,26,142,-232,2,-16],[422,1662,970,47,222,1585,1660,702,819,1029,1664]),
  (scl [-232,2,-21],[1648,1663,422,1662,970,1330,458,896,1659,1325,1047,1046,971,1335,973,992,1217,1250,988,963,496,17,1667,1661,1119,1598,685]),
  (scl [-8,-44,2,-21],[1648,1663,988,896,1330,1215,1250,963,496,17,1668,460,1436,478,1248,1223,549,422,1662,979,970,565,1119,1455,528,1660,828,685,127,125,126,1543,481,1489]),
  (scl [-223,-224,29,-237,33,-51,26,35,36,34,39,38,-21],[1648,1663,685,661,422,1662,49,43,44,1505,10,1588,626]),
  (scl [-44,2,-21],[1668,1648,1663,422,1662,970,1330,458,896,553,578,591,1214,1215,1219,1309,983,460,754,985,984,988,1250,1436,963,496,1247,17,661,1669,716,1661,685,1670,1585,1660,702,825,1664,10,219]),
  (scl [-237,29,-224,2,-21],[1648,1663,1668,1671,1217,992,1436,474,600,464,470,13,1034,811,422,1662,477,970,226,48,223,1585,1660,1177,1657]),
  (scl [-81,-48,-21],[1648,1663,474,1258,1257,1459]),
  (scl [-224,2,-21],[1648,1663,1668,1671,1217,992,1436,474,1206,896,1673,17,464,470,13,1373,422,1662,970,48,1672,1660,819]),
  (scl [2,-21],[1648,1663,422,1662,970,458,896,464,1668,1671,1217,976,992,1436,470,1034,474,13,602,824,1206,600,1673,17,1674,1528,1661,439,565,719,823,990,1660,124,121,1588,1441]),
  (scl [-51,29,224,-21],[1648,1663,458,1661,685,1119,1217,992,1528,1675,1426,592,422,1662,424,470,1265,753,1406,1421,1158,1253,659,1246,1436,1445,368,371,1547,1588]),
  (scl [-232,29,224,-21],[464,1676,13,1648,1663,458,1661,685,1119,1528,1675,1426,592,422,1662,424,375,369,372,1456,1548,1547,1656,1451,1655,1551]),
  (scl [29,224,-21],[1648,1663,458,1661,1528,1675,1370,1426,592,1330,1208,422,1662,464,685,1119,1217,992,1676,13,1677,1436,1034,474,1449,602,824,600,990,370,373,1441,1588]),
  (scl [224,-21],[1675,1648,1663,422,1662,458,1661,539,1678,430,719,955,427,457,831,1597,588,986,1195,10]),
  (scl [-51,41,-21],[1648,1663,992,1215,1679,1675,1426,422,1662,424,470,1265,753,1253,1436,11,228]),
  (scl [41,-21],[1679,1675,1370,1426,1648,1663,1330,1208,422,1662,464,992,1680,13,229,230,1436,1449]),
  (scl [-21],[1648,1663,422,1330,979,1662,1208,1675,1418,1336,1426,1370,1679,1681,1217,850,478,683,989,987,549,1248,1224,15,884,1666,231]),
  (scl [228],[1682,8]),
  (scl [-49,22,229,230,-16],[835,1247,1324,992,1169,1455,661,1217,857,1250,716,1309,1558,685,626,1588]),
  (scl [-237,-16,-224,-225],[1683,979,970,1330,424,203,198,217,40,211,214,207,1585,1684,1323,1439,1431,1250,13,1215,1265,1421,1158,11,508,561,1390,1094,1653,1660,1418,1396,1397,1398,15]),
  (scl [-45,-81,-51,223,35,36,39,230,-16,-225],[1683,970,1653,1463,1660]),
  (scl [-3,236,-81,-51,229,35,36,39,230,-16],[825,1448,672,573,1507,1480,859,1272,839,10]),
  (scl [33,25,38,34,-51,22,229,35,36,39,230,-16],[1406,661,1507,1508,10,455,603,626,1167,1664]),
  (scl [-33,-2,22,229,-16],[427,672,1656,593]),
  (scl [34,38,33,-51,22,229,35,36,39,230,-16],[661,1688,10,1053]),
  (scl [-34,27,-2,-47,-51,22,229,-16],[1406,444,1069,1326,856,1481]),
  (scl [232,233,223,22,229,35,36,39,230,49,-16,-224,-225],[1683,1323,1250,1215,1685,970,424,1439,1431,13,470,486,487,1265,1406,1665,17,1686,1445,206,1687,1660,1689,1507,1691,1690,815,851,974,1586]),
  (scl [-51,231,223,35,36,39,230,41,237,-16,-225],[1215,424,486,487,1265,753,17,11,1686])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [233,223,22,229,35,36,39,230,49,-16,-224,-225],[1683,1323,1250,1215,1685,1471,1330,1208,424,1692,210,204,1693,13,1209,492,880,881,17,11,473,1083,564,1666]),
  (scl [223,22,229,35,36,39,230,49,-16,-224,-225],[1683,1323,1250,1215,1685,1471,1330,1208,970,424,1694,213,205,209,1449,1431,1665,605,614,11,1083,1653,1666,1660,884]),
  (scl [-223,49,-16,-224,-225],[1683,1323,1250,1215,1685,1471,1330,1208,424,38,37,36,39,1439,1431,13,486,487,1265,1371,17,11,564,1083,1666]),
  (scl [41,-224,231,232,223,35,36,39,230,-16],[1683,422,1662,1685,1585,992,1693,1695,1439,197,13]),
  (scl [-224,231,232,223,35,36,39,230,-16],[1682,1683,1585,422,1662,970,1685,1697,1217,1250,1323,1057,1247,1684,661,1558,197,825,13,1660,1209,492,1422,17,682]),
  (scl [-45,-2,-8,35,36,230,-16],[567,807,1082,1197,1460]),
  (scl [-229,77,-233,75,74,-16],[1683,1330,1208,422,1662,336,335,1666,1471]),
  (scl [231,232,223,35,36,39,230,-16],[970,458,424,1698,1528,1661,565,1455,1660,1323,1439,1431,1250,719,1215,1699,1445,605,712,1265,824,1058,482,1665,13,1171,1321,672,1700,1550,1441,1574]),
  (scl [-231,-48,-233,-16],[1683,1330,1208,422,1662,357,356,1471,1449]),
  (scl [-236,223,230,-48,229,-42,-16],[1683,881,1265,13,1702,1204,824,602,601,422,1662,458,362,213,1701,1661,1442,719]),
  (scl [223,230,-48,229,-42,-16],[1683,881,1265,13,1702,1204,824,602,601,1330,1208,422,1662,458,1703,1449,1471,214,363,1661,1701,719,1442]),
  (scl [-223,-48,-233,-16],[1683,1330,1208,422,1662,116,115,1471,1449]),
  (scl [-48,229,-42,-16],[1683,881,1265,13,1330,1208,422,1662,1705,1704,347,346,1471,1449]),
  (scl [-42,76,236,48,-233,-16],[1683,1330,1208,422,1662,458,601,602,605,824,1058,482,1666,640,834,1310,1248,1665,113,209,342,332,1585,1528,1661,719,823,1656,1441,1588]),
  (scl [-26,39,37,33,32,35,36,230],[510,1377,10]),
  (scl [39,37,24,29,-8,23,35,36,22,230,229],[1656,539,1708,1441,1588]),
  (scl [224,35,36,223,230,229,48,-233,-16],[1683,1585,1684,1323,1250,1215,422,1662,979,970,1330,458,1528,1661,565,719,823,1660,1656,1418,1396,661,1709,1442,580,581,582,576,577,1173,15,771,361,1157,1665]),
  (scl [35,36,223,230,229,42,48,-233,-16],[1683,1585,1684,1323,1250,1215,422,1662,424,1710,205,209,1695,1431,508,11]),
  (scl [-35,49,223,76,236,48,-233,-16],[1683,1323,1250,1215,1707,1330,1208,422,1662,979,970,458,424,446,606,777,1665,209,361,354,1661,565,821,1660,11,1418,1396,561,1083,1390,1094,15,488,490,1666]),
  (scl [223,230,229,76,236,48,-233,-16],[1683,1707,422,1662,424,1585,1684,1323,1250,1215,1712,1711,1144,1456,1665,354]),
  (scl [230,229,76,236,48,-233,-16],[1683,1707,422,1662,458,424,1713,38,111,113,1528,1661,439,1455,1323,1665,1431,1250,719,606,1144,1215,685,1656,11,661,508,1709]),
  (scl [-233,44,223,-230,-16],[1683,1217,992,1330,1208,422,1662,970,458,424,347,339,342,346,201,1471,1431,1661,1449,1707,11,565,1665,1083,1660,614,884,1666]),
  (scl [-45,76,236,74,79,-51,223,-230,-16],[1683,487,1330,1208,422,1662,970,458,1083,1666,564,1374,17,1660,203,565,1661]),
  (scl [76,236,-51,-47,43,44,223,-230,-16],[1683,614,605,472,1330,1208,422,1662,970,458,424,1716,1445,199,1661,565,1660,1268,884,537,1666,738]),
  (scl [-76,-51,-47,43,44,223,-230,-16],[1683,605,1217,422,1662,979,970,1330,458,424,1471,481,203,341,351,1661,11,565,561,1390,1094,1399,1660,1143,1398,15]),
  (scl [232,48,44,223,-230,-16],[1683,1715,1217,992,422,1662,970,458,424,1439,1431,1665,13,472,605,487,1718,1717,352,202,340,17,1661,11,1463,565,1660]),
  (scl [-50,-45,-2,237,-16],[1209,492,1189,17]),
  (scl [-45,-2,237,76,236,233,223,-230,-16],[1720,13,486,1371,1716])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-43,233],[753,880,13]),
  (scl [-42,233],[1265,881,13]),
  (scl [44,223,-230,-16],[1683,422,1662,970,458,424,1715,1722,1723,474,1719,200,344,338,1661,1471,1445,565,1660,343,1721]),
  (scl [-2,-50,-44,-230,-16],[1683,492,1209,1215,1250,1248,1223,549,1330,1208,422,1662,979,1418,1396,987,720,1422,1423,1305,776,17,351,352,15,1666,493]),
  (scl [-50,223,-230,-16],[1683,1724,1215,1250,1323,1169,549,859,983,1219,591,1585,422,1662,970,458,1168,1725,1660,565,702,1029,819,1661,1664,194]),
  (scl [74,79,-2,-24,-8,240,235,236,237,77,65,-41,69,-16],[1683,1250,720,987,1396,1418,1471,422,1662,1477,1330,1208,979,1666,1358,488,1375,15,1303,1392,1394,17,723,1256,861,19,1393,1395,21]),
  (scl [-74,70,68,72,235,65,69,-16],[979,1330,490,926,15]),
  (scl [223,-230,-16],[1682,1683,1330,1208,422,1662,970,458,1724,549,1215,1223,1248,1250,1323,1057,1726,13,347,346,201,345,348,1471,1661,565,1119,1660,1418,1396,987,1728,1666,1727,1065]),
  (scl [-230,-16],[1683,1682,1330,1208,422,1662,458,424,1729,108,35,103,104,107,102,109,1471,1661,1722,1723,1473,13,486,487,1371,1057,17,1250,1215,1445,1083,564,1666]),
  (scl [-51,-223,-75,79,237,-8,233,44,-16],[1683,1151,976,719,823,439,435,1723,1722,1730,422,1662,424,487,1406,1421,17,564,1445,99,1656,1586,1442,1588]),
  (scl [-223,-75,79,237,-8,233,44,-16],[1683,1723,1722,1217,992,422,1662,424,1731,13,1209,1439,17,110,564,11]),
  (scl [-75,79,237,-8,233,44,-16],[565,970,1732,1660,1422,1374,13]),
  (scl [-50,-231,31,25,39,29,24,-8,49,-16],[1683,439,435,1730,422,1662,1162,1163,1439,1391,1153,328,1664,1709,585]),
  (scl [38,229,35,230,22,39,29,36,23,26,24],[1588,1656]),
  (scl [-2,-81,-51,-231,-77,29,24,-8,48,49,-16],[1683,1158,1421,1406,834,439,435,1730,422,1662,1268,567,537,738,1665,670,328,1735]),
  (scl [-77,79,237,-8,233,44,-16],[1683,976,719,823,565,439,435,1723,474,1722,1217,992,1730,422,1662,970,424,834,1083,543,590,1445,1734,13,487,1406,1421,1158,17,1736,1660,99,1586,1735]),
  (scl [79,236,237,-8,233,44,-16],[1683,1471,565,1723,474,1722,1217,992,1330,1208,422,1662,970,424,1733,1737,1666,614,1371,1665,13,1209,1423,17,1660,473,110,1445]),
  (scl [-79,233],[486,492,13]),
  (scl [229,26,36,35,29,24,-8,230],[439,435,1586,1442,1735]),
  (scl [233,51,-8,44,-16],[1683,976,719,823,1217,992,1730,422,1662,1739,13,1162,1163,1439,1153,1740,334,333,1738]),
  (scl [-35,-232,-8,44,-16],[1683,1217,992,422,1662,602,1421,474,1741,363,113,362,1712,1471]),
  (scl [-36,-232,-8,44,-16],[1683,422,1662,424,1158,1456,1741,354]),
  (scl [229,-232,-8,44,-16],[1683,1743,1742,976,719,823,1730,422,1662,1740,824,1406,474,1741,113,1711]),
  (scl [-232,-8,44,-16],[1683,422,1662,1744,332,334,333,1739,1738]),
  (scl [-237,233,-229,232,44,-16],[1683,1217,992,1439,13,1158,1421,1723,1431,1730,422,1662,424,331,101,1701,1445,508]),
  (scl [233,-229,-8,44,-16],[1683,1217,992,1745,1439,1431,539,1730,422,1662,424,1723,1739,13,1421,1158,1746,1738,330,1445,508,807,1197,444,1267,1457]),
  (scl [-229,-8,44,-16],[1683,1217,992,1745,1431,565,1730,1330,1208,422,1662,970,424,1747,100,329,336,335,1660,1456,1471,1449,1707,1712,1445,1699]),
  (scl [76,236,-233,229,-16],[1730,1330,1208,1449,1714])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-48,229,-16],[474,1706]),
  (scl [-8,44,-16],[1683,1217,992,976,1730,422,1662,424,823,719,1745,1431,1748,1750,1665,605,606,1144,1740,1406,509,11,1741,111,1711]),
  (scl [-233,229,-224,-16],[1683,422,1662,1685,1471,213,1749]),
  (scl [232,36,236,229,44,-16],[458,1751,1661,1752,1750,422,1662,1217,992,1696,1585,1685,1471,1730,1330,1208,970,1439,1665,13,606,614,1406,1695,452,506,834,1666,1374,743,1660,702,819,833,1314,685,1664]),
  (scl [-35,233],[1421,1162,13]),
  (scl [36,236,229,44,-16],[1683,458,1751,1661,1752,1754,1723,1722,422,1662,1217,992,1696,1585,1730,424,1753,1695,204,508,1445]),
  (scl [-36,233],[1158,1163,13]),
  (scl [229,44,-16],[1683,422,1662,1217,992,458,1751,1661,1696,1585,1730,424,1752,1722,1723,1754,1756,1695,1755,508,206,11]),
  (scl [44,-16],[1683,1730,422,1662,458,424,1217,992,1751,1661,1696,1757,196,195,197,1431,1456,1723,1754,1445,1701,508]),
  (scl [-229,-16],[1683,458,1730,1758,1215,1250,1323,1455,1661,857,1309,578,422,1662,196,195,34,1701]),
  (scl [-16],[1682,1683,422,458,1662,1730,1758,1215,1250,1329,1323,1057,1455,1661,1685,1759,1752,1684,1739,13,1585,1063,1064,1252,814,1061,1062,1209,41,18,17,675]),
  (scl [226],[1760,1663]),
  (scl [-23,24,-81,-47,-51,-44,35,240,235,230,223,36],[558,1223,1215,549,512,596,626,702,1660,1268,1418,987,1087,583,584,846,1558,19,1389,1376,1092,15]),
  (scl [-71,57,62,54,60,59,-33,61,58,52,55,-47,-44,234],[656,501,623,14]),
  (scl [-29,-81,-47,-51,-44,35,234,235,230,223,36],[558,1215,678,1223,549,512,430,455,513,514,1419,1558,656,1077,816,1660,1418,987,1068,849,1382,1067,1384,1383,1763,15,515,522,14]),
  (scl [-33,29,-81,-47,-51,-44,35,240,235,230,223,36,229],[1406,1585,428,1440,1762]),
  (scl [-32,29,26,38,39,35,22,230,36,229],[626,1167,1735]),
  (scl [-2,-37,-81,-47,-51,-41,76,240,236],[1371,1268,1276,884,583,584,846,1666,19,1084,1087]),
  (scl [-44,39,240,236,234,235,233,232,230,237,223,36,229],[1760,1754,1739,1471,1585,553,1215,1216,1439,13,470,487,1406,1665,17,1764,1765,1766,1558,1767,1448,1660,596,817,1735]),
  (scl [-23,3,-37,223],[596,593,1660]),
  (scl [-45,-81,-51,76,236],[1371,1083,1110,564,1666]),
  (scl [-51,44,39,35,79,42,43,236,231,230,237,223,36,229],[1471,1585,487,1406,17,1770,1445,545,570,607,1221,622,1350,1506,1507,1664,1766,702,1478,1769]),
  (scl [-37,31,24,25,30,163,223,229],[1585,430,746,1378,711,1664,1769]),
  (scl [39,240,236,234,235,233,232,231,230,237,223,36,229],[1754,1739,1723,1722,1585,1768,1771,13,1439,597,1364,1445,545,570,607,1212,1221,622,1350,1772,10,455,1379,1766]),
  (scl [-225,36,-224,229],[1761,1683,22,174,167,168,169,170,172,171,173,175,1722,1723,1773,508,578,832,1445]),
  (scl [-78,223,4],[1276,1352,1660]),
  (scl [-75,48,-2,236,22,-13,-224,229],[1761,1683,1259,562,1422,1374,884,1173,13,249,246,253,254,240,1665,1434,699,1306,1264,718,717,721,716,715,1586]),
  (scl [-74,48,-2,40,-224],[1683,1761,1760,614,1371,1058,1423,13,249,246,1665,597,599,1216,1445])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [230,25,38,34,35,39,163,223,32,24,33,36,229],[10,1447,585,1772]),
  (scl [-44,57,-104,-51,-47,235,234,-77,55,-2,22,-13,229],[1143,462,765,1173,498,853,525,1268,1263,691,1418,779,1260,701,1259,538,549,591,1223,983,694,749,14,514,1664,1307,932,750,15]),
  (scl [76,-2,236,223,36,-224,229],[1683,1761,1268,571,1774,1662,700,1775,1585,709,1259,459,438,1449,1776,532,1777,1666,640,834,1310,1083,885,498,533,707,853,1778,240,239,244,241,242,245,1722,1723,1739,1439,1665,13,487,583,584,846,17,19,737,1779,238,1445]),
  (scl [-77,35,230,-2,223,-13,36,229],[571,709,1259,438,640,834,1310,498,533,707,853,1778]),
  (scl [49,232,230,240,233,-2,223,-13,36,229],[1754,770,1268,571,709,1259,438,1323,533,1439,1665,707,13,583,584,846,19,939,10,1778,1267]),
  (scl [-2,236,223,36,-224,229],[1761,1683,1760,1774,1662,459,1780,1471,253,248,256,244,251,1722,1723,1782,597,1216,1445]),
  (scl [-49,-3,22,-13,229],[702,1259,1325,699,819,507,510,1577]),
  (scl [230,27,26,29,35,38,34,-3,22,32,24,33,36,229],[702,1447,1735,833,1314,1664]),
  (scl [27,26,29,233,-3,236,22,36,-224,229],[1683,1761,1754,1739,1723,1722,1774,1662,1784,1323,707,533,702,709,1259,459,438,1785,239,244,238,1439,1471,13,487,17,1770,1445,591,1219,983,1664]),
  (scl [26,29,233,-3,236,22,36,-224,229],[1761,1683,1774,1662,1754,770,1784,1323,707,702,1259,1786,506,462,1735,1665,239]),
  (scl [-26,233,-13],[1406,886,13]),
  (scl [233,-3,236,22,36,-224,229],[1682,1683,1761,1774,1662,1784,1323,707,533,731,1308,709,701,459,438,1722,1723,1739,1754,770,1788,1787,430,708,819,10,1416,693,842,1164,239,244,238,242,1348,17,1439,1665,1471,13,934,1135,1770,15,1445,558]),
  (scl [236,223,36,-224,229],[1761,1683,1774,1662,700,1775,1585,709,1259,438,1783,1660,1784,1323,533,707,1789,249,253,240,1471,1449,1665,606,463,462,1785,430,708,10]),
  (scl [-3,26,35,232,230,22,-13,36,229],[770,709,1259,438,1784,1323,533,1665,707,462,1785,430,708,10]),
  (scl [223,36,-224,229],[1683,1761,1760,1774,1662,700,459,1585,1790,243,250,247,252,255,1722,1723,1754,1788,1791,1660,1782,597,1216,1445]),
  (scl [-49,42,43,231,40],[1760,597,1216,1445]),
  (scl [-71,61,54,59,60,55,-37,57,-47,234,52,62,53],[535,501,1129,14]),
  (scl [-72,61,54,59,60,58,55,57,-51,234,52,62,53],[502,521,14]),
  (scl [-68,78,-141,-41,-47,76,236],[614,1149,1387,1666]),
  (scl [-66,61,54,59,60,58,55,57,-47,234,52,62,53],[903,775,14]),
  (scl [142,60,55,67,-37,-44,57,-51,-47,76,235,234,236,-13],[749,690,535,1223,1215,549,614,779,1260,701,538,691,1263,694,1794,1795,1797,15,1387,1796,1516,526,14]),
  (scl [36,-224,229],[1761,1683,1774,1662,438,459,1259,709,1792,54,58,51,52,57,55,53,59,56,1722,1723,1739,1754,1788,1471,770,1793,1323,1439,1665,707,13,487,17,1770,737,1445,578,1215,1558,558,678,430,690,736,1798,696,698,697,19,658,727,1735]),
  (scl [-224,229],[1761,1683,1799,1309,1388,1456,1756,246]),
  (scl [-36,-233,44,4],[1761,1683,1034,1388,1144,1151,1161,1456,400,399,285,140,397,1471,1662,1775,1665,640,699,1666,1188,882,17]),
  (scl [160,67,66,-127,-176,69,65,68,-61,72,-8,-13,235],[701,761,772,860,15]),
  (scl [-160,-80,-159,-127,240],[1107,1106,768,769,19]),
  (scl [-67,77,78,76,236],[488,490,1666]),
  (scl [-79,-127,-49,78,76,236],[640,1188,1065,1666])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-80,67,-159,-127,-176,69,65,68,-61,72,-8,-13,240,235],[1303,1803,1802]),
  (scl [-49,-2,78,22,-13,240,235,236,237,229],[1800,434,1661,1277,567,1418,1259,1471,1528,640,699,466,507,784,1272,1577,1306,719,1264,720,1804,1805,1806,17,882,925,1666,1802,1304,797,1,1312]),
  (scl [-231,36,-233,229],[1683,1761,1800,1483,388,400,399,285,140,397,398,401,1471,1662,1585,1775,1449,434,1259,1661,565,1660,1807,1323,1665,719,606,463,1740]),
  (scl [-47,-2,40,78,236,76,231,44],[1217,433,605,614,884,11,1666,1083]),
  (scl [-56,77,-13,78,236,76],[562,497,1666]),
  (scl [77,230,-2,-13,78,236,76,29,24,-8,36,229],[1810,1173,1740,773,873,1666]),
  (scl [-2,-13,78,236,76,-8,127,-233,44,229],[1761,1683,459,1449,719,823,1800,1483,1801,1808,717,718,1264,1306,699,1809,1665,391,1811,145,885,1781]),
  (scl [-47,230,-13,29,24,-8,36,229],[606,463,1740]),
  (scl [-13,78,236,76,-8,127,-233,44,229],[1761,1683,1449,719,823,565,439,1800,1483,1801,1528,1812,1660,145,136,1813,1665,699,466,507,1577]),
  (scl [-49,230,29,24,-8,231,36,229],[599,466,1740,602,1381,1793]),
  (scl [78,236,76,-8,127,-233,44,229],[1683,1761,719,823,565,1800,1483,1801,1808,1449,1814,1662,1565,279,291,1660,1815,1665,606,1809,1740,1180]),
  (scl [-78,29,-8,-233,44,229],[1761,1683,823,1800,1483,1801,1808,1217,555,1276,1775,528,1565,145,147,136,146,1662,1813,1815,459,538,701,1260,779,1289,527,785,1431,1430,1665,11,811,1373,770,1390,1094,778,1278,807,808,532,691,777,786,14,1540]),
  (scl [71,-35,-45,-13,-2,235,242,-8],[1279,1281,875,876,777,807,1094,1390,561,701,1277,1418,872,15,877,852,20]),
  (scl [-236,29,-8,-233,44,229],[1683,1761,823,565,1800,1483,1801,1808,1217,148,296,394,408,403,405,1660,1662,1813,1815,459,1431,1430,1665,11,770,1279,1281,1818,1280,1282,1283,1284,1285,3]),
  (scl [-8,127,-233,44,229],[1683,1761,1800,1483,1801,1808,1217,565,823,719,1817,1819,1816,1471,297,404,149,395,1662,1660,1813,1815,459,1431,1430,1665,11,770,1279,1281,1286]),
  (scl [-35,48,232,40,231],[602,606,1665,599,1793]),
  (scl [43,42,48,232,30,-9,231,44,229],[858,552,544,1217,1800,1528,1793,11,1665,550,713,1175,1356,1176,1664]),
  (scl [-43,232],[599,1431]),
  (scl [127,-233,44,229],[1683,1761,1800,1483,1801,1808,1528,1820,1661,434,544,552,858,1185,1662,1565,279,291,297,296,1775,1471,1449,1821,1823,1822,605,824,1665,835,1362,1363,1735]),
  (scl [-9,-42,22,230,-49,36,229],[824,602,835,1800,1528,552,1362,1363,1735]),
  (scl [-42,-225,-233,44,229],[1761,1683,296,297,1471,1824,1323,1800,1483,1565,1775,1805,1585,298,279,1310,1801,1808,602,1058,1666,1825,1661,539,565,823,1196,1815,1660,720,798,531,1050,1529,930,799,801,803,17,1264,723,19,800,797,796,860,1]),
  (scl [-225,-233,44,229],[1761,1683,1824,1323,1364,835,599,1800,1483,1801,1808,1565,279,1826,1793,570,607,1212,1221,622,858,1381,1778,1661,539]),
  (scl [-158,-176,-157,-159,-42,-8,-127],[761,1,796]),
  (scl [-2,-42,-8,-13,-127,-233],[1683,1761,480,1313,784,721,839,701,1418,1277,980,720,705,1306,930,802,801,803,1828,860,704,797,15,800,407,19,406,723,17]),
  (scl [-56,71,72,235,66,65,-29,69,64],[515,1540]),
  (scl [-233,44,229],[1761,1683,1800,1483,1801,1808,1824,574,1310,1323,599,1827,1662,434,459,538,701,1260,779,764,721,1313,691,1263,1661,1793,839,1377,1441,784,565,480,1058,1829,1660,528,149,147,148,146,728,1471,532,1666,555,1289,527,785,1830,14,1273,1275,17,1274]),
  (scl [-78,72,71,56,66,61,234,235,-13,-50,-29,-34,-8],[1260,701,513,1328,1287,855,1272,784,511,527,785,1302,489,15,517,519,14]),
  (scl [72,71,56,66,74,61,76,236,234,235,-13,-50,-29,-34,-8],[1260,701,719,1310,513,1328,1287,855,1272,784,511,1832,1666,1804,1149,789,15,1531,1183,795,14])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-72,56,61,234,62,-50,-29,59,58,53,54],[513,502,774,499,516,14]),
  (scl [-223,-13,-50,-231,-29,-34,-8,79],[1761,1683,1260,1209,719,1323,513,1328,1287,855,511,142,139,141,143,144,1471,1425,17,528,882,925,862,1834,1833,501,1184,1270,1271,14]),
  (scl [-38,-50,-231,-29,-34,-8,79,4],[1683,1761,1209,719,1310,510,565,822,1835,1775,1660,720,1174,1422,1423,776,1666,17,402]),
  (scl [-34,-8,44,229],[1682,1761,1683,823,565,439,1831,1739,1723,1722,1217,1800,1528,1483,444,507,510,1212,1577,807,719,11,1057,13,1209,1836,721,1662,68,289,1660,17,720,776]),
  (scl [-127,-2,-225,233,224],[1682,1761,1683,1739,1323,1057,720,13,776,1209,17,282,289,1522]),
  (scl [-50,81,231,-225,233,224],[1761,1683,1739,1209,17,282,293,1522,1439]),
  (scl [81,231,-225,24,-8,233,229],[1761,1683,1800,1483,565,1565,1660,1838,719,1756,1754,1739,1839,13,487,1406,17,1740,282]),
  (scl [-51,76,-225,24,-8,233,229],[1683,1761,1800,1483,565,1565,1660,1838,719,1268,537,1775,1756,1754,470,1371,1406,1374,1740,278,281,1666,640,738,1665]),
  (scl [-230,74,75,-50,76,78,-225],[1683,1761,278,281,1439,1666,640]),
  (scl [231,-225,-8,44,229],[1761,1800,1831,1483,565,1565,1660,1838,719,1775,823,1756,1754,1723,1722,1217,1840,494,1841,13,1422,1423,1842,1740,1180,509,11]),
  (scl [-225,-8,44,229],[1683,1761,823,565,1831,1756,1754,1800,1483,1565,1660,1838,719,1843,277,284,1740,1406,466,13,1439]),
  (scl [-50,-230,49,40,3,42,43,44,4],[1683,1761,1217,1439,135,392,393,387,1775,1660,1471,11,1422,1423,1083,1666]),
  (scl [-45,-2,-51,-230,48,49,-13,-8,79],[1683,1761,1374,1276,1371,487,1083,1281,848,722,17,396,393,1666,1665,940]),
  (scl [-2,-51,-230,48,49,-13,-8,79,42,43,44],[1683,1761,1371,459,1276,710,1374,1846,1445,387,390,389,1665,1471,738,1666]),
  (scl [-8,44,229],[1761,1683,1831,1756,1754,1739,1723,1722,1217,1800,1483,565,823,1837,1844,1662,459,1313,699,1788,770,719,1740,1845,13,487,1847,1660,134,138,137,11,1471,17,1770]),
  (scl [-230,-51,44,229],[1682,1761,1683,1800,1848,1661,1057,1185,470,434,1662,1831,1723,1722,278,277,1822]),
  (scl [231,-51,44,229],[1682,1761,1683,1849,1800,1848,1661,1057,1185,470,434,1662,1565,858,1831,1756,1754,1739,1723,1722,1217,1822,11,292,293,508,1771]),
  (scl [-3,39,-81,234,236,232,230,-51,-9,229],[547,470,854,575,1448,501,573,551,1480,1325,820,1154,1665,513,514,818,1419,1136,782,1402,1404,1405,14]),
  (scl [-29,-47,-77,-2,71,39,-81,235,230,-9,36,35],[1138,1143,1108,1418,836,830,548,430,1142,1420,15,784,1417,10]),
  (scl [39,-51,44,229],[1683,1761,1831,1739,487,1800,1848,1661,434,1662,1850,289,17,1471,286,287,288,284,1849,1406,1371,470,1483,1565,1775,552,544,1756,1754,1528,1851,1179,1660,1374,1666,640,1665,1852,1586,1735]),
  (scl [-51,44,229],[1682,1683,1761,1800,1483,1848,1661,434,1662,1565,1775,552,544,1528,470,1371,1406,1057,547,1185,1850,289,284,288,1471,1853,452,834,835,1666,550,1665,1374,1664,743,1660,819]),
  (scl [-49,44,229],[1761,1683,1800,1848,1661,434,1662,858,552,544,1831,1756,1754,1723,1722,1528,835,1362,1793,1363,1148,277,1735]),
  (scl [44,229],[1683,1761,1800,1528,1217,1831,1722,1723,1754,1756,1848,1661,434,544,548,552,830,858,1662,1565,1854,13,1194,471,1855,1323,550,1665,1185,278,284,11,508,713,1359,1175,1356,1772,1664,1708]),
  (scl [-9,-232,229],[1683,1761,1856,1215,857,983,1309,1219,1214,591,421,1800,1528,434,544,548,552,830,1662,291,278,284,1722,1723,1558,1446,746,1378,1664]),
  (scl [-50,-232,229],[1683,1761,1800,1857,1661,1856,1483,565,1210,1662,1565,1660,1309,539,1119,428,1215,857,278,1558,1159,284,291,887,1839]),
  (scl [-232,229],[1683,1761,1856,1215,857,1309,1800,1483,1857,1661,539,565,1210,1119,1662,428,1565,291,278,294,1660,1558,1268,567,1858,13,583,584,846,695,19]),
  (scl [-240,77,75,74,78,-225],[1761,1683,300,301,1666,1471]),
  (scl [-8,-51,-225,229],[1760,1683,1761,1856,1216,1859,470,1665,1371,1800,1483,1565,1775,1215,857,1309,539,565,1210,1119,1660,428,1268,847,567,1374,583,584,846,738,1860,19,695,1558,282,281,1471,1666])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [233,-225,229],[1760,1683,1761,1565,1585,1856,1216,1859,1439,1215,857,983,1309,1219,591,1800,1528,1483,1739,13,470,487,1406,1665,1861,1661,548,552,830,547,1664,430,513,514,1558,282,280,17,1113,678,1419,1660,572,854,575,1136,819,818,551,501,829,1402,1404,1405,14]),
  (scl [-9,-225,229],[1683,1761,1760,1856,1216,1859,1800,1483,1565,1775,1862,296,297,1471,1449,1665,1181,605,279,1309,1808,1585,1823,1215,857,1214,578,553,421,1528,552,1446,1735]),
  (scl [-225,229],[1760,1683,1761,1859,1856,1215,857,1216,1309,1800,1483,1565,1775,1862,279,297,296,1471,1449,1665,614,1863,1661,539,565,1119,1660,428,883,884,1558,1666,1386,1385,1414]),
  (scl [229],[1800,1856,1864,1662,434,1210,1661]),
  (scl [-224,-13],[1683,1865,1761,709,700,1259,459,438,234,237,236,232,233,235,50,1823,1471,1723,1739,1754,1756,1775,1449,1793,1665,1439,13,487,17,1770,1445,1215,1558,1087,1448,1660]),
  (scl [-51,-47,237,223,-13],[1683,1761,1865,700,434,1866,1661,565,1660,884,614,605,472,433,1471,1210,710,1775,1217,459,487,738,17,1666,722,381,848,11,1281]),
  (scl [-47,237,223,-13],[1761,1683,1865,1471,700,434,1866,1661,565,1660,1775,1210,459,471,1867,13,385,380,1809]),
  (scl [49,47,35,36,230,-13],[1865,1683,1761,770,434,1866,1661,1210,1217,709,459,438,1323,533,707,1665,383,379,1722,1723,11,508,1262,10]),
  (scl [233,-49,237,-2,230,-13],[1682,1865,1683,1761,699,1306,1264,718,717,1057,1866,1522,13,379,1425]),
  (scl [237,223,35,36,230,-13],[1761,1683,1865,700,434,1866,1661,565,1660,1210,1217,459,1868,1869,597,599,699,1306,1264,718,717,1870,380,1829,11]),
  (scl [-237,35,36,230,-13],[1683,1761,1865,434,1866,1661,1210,709,459,438,384,386,382,1823,1723,1522,1445,1323,533,508,1262,707,10]),
  (scl [35,36,230,-13],[1761,1865,1683,434,1866,1661,1210,709,459,438,1872,1871,133,132,1722,1723,1522,1445,1323,533,508,1262,707,10]),
  (scl [-35,-13],[1761,1683,1865,700,459,1754,383,386,385,133,380,1821,1471,1775,1449]),
  (scl [-36,-13],[434,1866,1661,1210,700,1756,1801]),
  (scl [-13],[1683,1761,1865,434,459,700,1866,1661,565,1874,770,1875,1873,378,376,377,131,1471,1823,1723,1775,1660,1868,1425,1665,13,640,1793,1371,1374,381,1666]),
  (scl [225],[1876,1662]),
  (scl [-223],[1877,1761,1565]),
  (scl [-230],[1877,1865,1761,1683,270]),
  (scl [-224],[1877,1683,1761,1865,166]),
  (scl [-233],[1877,1865,1683,1761,273]),
  (scl [-231],[1877,1865,1683,1761,271]),
  (scl [-237],[1877,1865,1761,1683,275]),
  (scl [-236],[1877,1865,1761,1683,274]),
  (scl [-240],[1877,1865,1761,1683,276]),
  (scl [-232],[1877,1865,1761,1683,272]),
  (scl [-4],[1880,1483]),
  (scl [-43],[1881,1722]),
  (scl [-79],[1881,1739])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-49],[1882,1879,1881,1880,1522]),
  (scl [-76],[1883,1471]),
  (scl [-78],[1887,1878,1775]),
  (scl [-127],[1890,1323]),
  (scl [-50],[1890,1886,1439]),
  (scl [-48],[1891,1884,1892,1449]),
  (scl [51],[1894,1881,13]),
  (scl [47],[1895,1890,1886,1665]),
  (scl [-80],[1896,487]),
  (scl [-8],[1896,1893,1877,1761,1683,1879,1891,1878,1885,1897,1443]),
  (scl [81],[1898,1883,1889,17]),
  (scl [9],[1899,1880,1661]),
  (scl [-45],[1900,1891,1884,1896,1770]),
  ([],[1900,1901,1890,1902,1888,1882,1896,1879,1878,1761,1683,1877,1476])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24,traceTableC25].flatten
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL00010
namespace FLTrial.K9RefinedL00010
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,4,5,6,7,8,10,11] [⟨127,-2⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,4,5,6,7,8,10,12] [⟨127,-2⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨157,-2⟩,⟨176,-2⟩,⟨201,-2⟩],
  .ray [0,2,5,6,7,8,9,11,12] [⟨180,-1⟩,⟨128,-2⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨202,-1⟩,⟨201,-2⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,2,3,5],
  .capacity [0,1,2,3,6],
  .capacity [0,1,2,3,7],
  .capacity [0,1,2,3,8],
  .capacity [0,1,2,3,9],
  .capacity [0,1,2,3,10],
  .capacity [0,1,2,3,11],
  .capacity [0,1,2,3,12],
  .capacity [0,1,2,3,13],
  .capacity [0,1,2,3,14],
  .capacity [0,1,2,3,17]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,2,3,20],
  .capacity [0,1,2,5,6],
  .capacity [0,1,2,5,7],
  .capacity [0,1,2,5,8],
  .capacity [0,1,2,5,9],
  .capacity [0,1,2,5,10],
  .capacity [0,1,2,5,13],
  .capacity [0,1,2,5,14],
  .capacity [0,1,2,5,16],
  .capacity [0,1,2,5,20],
  .capacity [0,1,2,6,14],
  .capacity [0,1,2,7,14],
  .capacity [0,1,2,8,9],
  .capacity [0,1,2,9,10],
  .capacity [0,1,2,9,14],
  .capacity [0,1,2,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,1,2,14,17],
  .capacity [0,1,3,5,6],
  .capacity [0,1,3,5,7],
  .capacity [0,1,3,5,8],
  .capacity [0,1,3,5,9],
  .capacity [0,1,3,5,10],
  .capacity [0,1,3,5,11],
  .capacity [0,1,3,5,12],
  .capacity [0,1,3,5,13],
  .capacity [0,1,3,5,14],
  .capacity [0,1,3,5,17],
  .capacity [0,1,3,7,9],
  .capacity [0,1,3,8,10],
  .capacity [0,1,3,8,12],
  .capacity [0,1,3,8,13],
  .capacity [0,1,3,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,1,3,9,10],
  .capacity [0,2,3,5,6],
  .capacity [0,2,3,5,7],
  .capacity [0,2,3,5,8],
  .capacity [0,2,3,5,9],
  .capacity [0,2,3,5,10],
  .capacity [0,2,3,5,11],
  .capacity [0,2,3,5,12],
  .capacity [0,2,3,5,13],
  .capacity [0,2,3,5,14],
  .capacity [0,2,3,5,17],
  .capacity [0,2,3,5,20],
  .capacity [0,2,3,6,7],
  .capacity [0,2,3,6,8],
  .capacity [0,2,3,6,9],
  .capacity [0,2,3,6,10]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,2,3,7,8],
  .capacity [0,2,3,7,9],
  .capacity [0,2,3,7,10],
  .capacity [0,2,3,7,11],
  .capacity [0,2,3,7,12],
  .capacity [0,2,3,7,13],
  .capacity [0,2,3,7,14],
  .capacity [0,2,3,8,9],
  .capacity [0,2,3,8,10],
  .capacity [0,2,3,8,11],
  .capacity [0,2,3,8,12],
  .capacity [0,2,3,8,13],
  .capacity [0,2,3,8,14],
  .capacity [0,2,3,9,10],
  .capacity [0,2,3,10,11],
  .capacity [0,2,3,10,12]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,2,3,10,13],
  .capacity [0,2,3,10,14],
  .capacity [0,2,5,6,8],
  .capacity [0,2,5,6,10],
  .capacity [0,2,5,6,14],
  .capacity [0,2,5,7,8],
  .capacity [0,2,5,7,9],
  .capacity [0,2,5,7,10],
  .capacity [0,2,5,7,11],
  .capacity [0,2,5,7,12],
  .capacity [0,2,5,7,13],
  .capacity [0,2,5,7,14],
  .capacity [0,2,5,7,17],
  .capacity [0,2,5,8,9],
  .capacity [0,2,5,8,10],
  .capacity [0,2,5,8,20]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [0,2,5,9,10],
  .capacity [0,2,5,9,20],
  .capacity [0,2,5,10,13],
  .capacity [0,2,5,10,14],
  .capacity [0,2,5,10,20],
  .capacity [0,2,5,14,20],
  .capacity [0,2,5,17,20],
  .capacity [0,2,6,8,9],
  .capacity [0,2,6,10,14],
  .capacity [0,2,7,8,9],
  .capacity [0,2,7,9,10],
  .capacity [0,2,7,10,14],
  .capacity [0,2,7,11,14],
  .capacity [0,2,7,12,14],
  .capacity [0,2,7,13,14],
  .capacity [0,2,8,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [0,2,9,10,13],
  .capacity [0,2,9,10,14],
  .capacity [0,3,5,6,7],
  .capacity [0,3,5,6,8],
  .capacity [0,3,5,6,10],
  .capacity [0,3,5,7,8],
  .capacity [0,3,5,7,9],
  .capacity [0,3,5,7,10],
  .capacity [0,3,5,7,13],
  .capacity [0,3,5,7,14],
  .capacity [0,3,5,8,9],
  .capacity [0,3,5,8,10],
  .capacity [0,3,5,8,11],
  .capacity [0,3,5,8,12],
  .capacity [0,3,5,8,13],
  .capacity [0,3,5,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [0,3,5,9,10],
  .capacity [0,3,5,10,11],
  .capacity [0,3,5,10,12],
  .capacity [0,3,5,10,13],
  .capacity [0,3,5,10,14],
  .capacity [0,3,6,8,10],
  .capacity [0,3,6,8,13],
  .capacity [0,3,6,8,14],
  .capacity [0,3,6,9,10],
  .capacity [0,3,7,8,9],
  .capacity [0,3,7,9,10],
  .capacity [0,3,8,9,10],
  .capacity [0,3,8,11,12],
  .capacity [0,3,8,11,13],
  .capacity [0,3,8,11,14],
  .capacity [0,3,8,12,13]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [0,3,8,12,14],
  .capacity [0,3,8,12,16],
  .capacity [0,3,8,13,14],
  .capacity [0,3,8,13,16],
  .capacity [0,3,8,13,17],
  .capacity [1,2,3,5,6],
  .capacity [1,2,3,5,7],
  .capacity [1,2,3,5,8],
  .capacity [1,2,3,5,9],
  .capacity [1,2,3,5,10],
  .capacity [1,2,3,5,11],
  .capacity [1,2,3,5,12],
  .capacity [1,2,3,5,13],
  .capacity [1,2,3,5,14],
  .capacity [1,2,3,5,17],
  .capacity [1,2,3,5,20]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [1,2,3,6,7],
  .capacity [1,2,3,6,8],
  .capacity [1,2,3,6,9],
  .capacity [1,2,3,6,10],
  .capacity [1,2,3,7,8],
  .capacity [1,2,3,7,9],
  .capacity [1,2,3,7,10],
  .capacity [1,2,3,7,14],
  .capacity [1,2,3,7,17],
  .capacity [1,2,3,8,9],
  .capacity [1,2,3,8,10],
  .capacity [1,2,3,9,10],
  .capacity [1,2,3,9,13],
  .capacity [1,2,3,9,14],
  .capacity [1,2,3,10,13],
  .capacity [1,2,3,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [1,2,3,13,14],
  .capacity [1,2,5,6,7],
  .capacity [1,2,5,6,8],
  .capacity [1,2,5,6,9],
  .capacity [1,2,5,6,10],
  .capacity [1,2,5,6,14],
  .capacity [1,2,5,7,8],
  .capacity [1,2,5,7,9],
  .capacity [1,2,5,7,10],
  .capacity [1,2,5,7,13],
  .capacity [1,2,5,7,14],
  .capacity [1,2,5,8,9],
  .capacity [1,2,5,8,10],
  .capacity [1,2,5,8,13],
  .capacity [1,2,5,8,14],
  .capacity [1,2,5,8,20]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [1,2,5,9,10],
  .capacity [1,2,5,9,13],
  .capacity [1,2,5,9,14],
  .capacity [1,2,5,9,20],
  .capacity [1,2,5,10,13],
  .capacity [1,2,5,10,14],
  .capacity [1,2,5,10,20],
  .capacity [1,2,5,12,13],
  .capacity [1,2,5,12,14],
  .capacity [1,2,5,14,20],
  .capacity [1,2,6,7,14],
  .capacity [1,2,6,8,9],
  .capacity [1,2,6,9,10],
  .capacity [1,2,6,9,14],
  .capacity [1,2,6,10,14],
  .capacity [1,2,7,8,9]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [1,2,7,9,10],
  .capacity [1,2,7,10,14],
  .capacity [1,2,8,9,10],
  .capacity [1,2,8,9,14],
  .capacity [1,2,9,10,14],
  .capacity [1,2,10,13,14],
  .capacity [1,2,12,13,14],
  .capacity [1,3,5,6,7],
  .capacity [1,3,5,6,8],
  .capacity [1,3,5,6,9],
  .capacity [1,3,5,6,10],
  .capacity [1,3,5,6,13],
  .capacity [1,3,5,6,14],
  .capacity [1,3,5,7,8],
  .capacity [1,3,5,7,9],
  .capacity [1,3,5,7,10]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [1,3,5,7,11],
  .capacity [1,3,5,7,12],
  .capacity [1,3,5,7,13],
  .capacity [1,3,5,7,14],
  .capacity [1,3,5,7,17],
  .capacity [1,3,5,8,10],
  .capacity [1,3,5,8,13],
  .capacity [1,3,5,8,14],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,9,13],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,10,13],
  .capacity [1,3,5,10,14],
  .capacity [1,3,5,10,17],
  .capacity [1,3,5,13,17],
  .capacity [1,3,5,14,17]
]
set_option maxHeartbeats 0 in
theorem oksource15 : source15.all checkSource = true := by decide +kernel
noncomputable def source16 : List Source := [
  .capacity [1,3,6,7,9],
  .capacity [1,3,6,8,10],
  .capacity [1,3,6,8,12],
  .capacity [1,3,6,9,10],
  .capacity [1,3,7,8,10],
  .capacity [1,3,7,9,10],
  .capacity [1,3,7,9,14],
  .capacity [1,3,8,9,10],
  .capacity [1,3,8,10,13],
  .capacity [1,3,8,10,14],
  .capacity [1,3,8,13,14],
  .capacity [1,3,9,10,14],
  .capacity [1,3,10,13,14],
  .capacity [2,3,5,6,7],
  .capacity [2,3,5,6,8],
  .capacity [2,3,5,6,9]
]
set_option maxHeartbeats 0 in
theorem oksource16 : source16.all checkSource = true := by decide +kernel
noncomputable def source17 : List Source := [
  .capacity [2,3,5,6,10],
  .capacity [2,3,5,6,13],
  .capacity [2,3,5,6,14],
  .capacity [2,3,5,6,17],
  .capacity [2,3,5,7,8],
  .capacity [2,3,5,7,9],
  .capacity [2,3,5,7,10],
  .capacity [2,3,5,7,11],
  .capacity [2,3,5,7,13],
  .capacity [2,3,5,7,14],
  .capacity [2,3,5,7,20],
  .capacity [2,3,5,8,9],
  .capacity [2,3,5,8,10],
  .capacity [2,3,5,8,11],
  .capacity [2,3,5,8,12],
  .capacity [2,3,5,8,13]
]
set_option maxHeartbeats 0 in
theorem oksource17 : source17.all checkSource = true := by decide +kernel
noncomputable def source18 : List Source := [
  .capacity [2,3,5,8,14],
  .capacity [2,3,5,8,20],
  .capacity [2,3,5,9,10],
  .capacity [2,3,5,9,13],
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,9,17],
  .capacity [2,3,5,9,20],
  .capacity [2,3,5,10,13],
  .capacity [2,3,5,10,14],
  .capacity [2,3,5,10,17],
  .capacity [2,3,5,10,20],
  .capacity [2,3,5,13,17],
  .capacity [2,3,5,14,17],
  .capacity [2,3,5,14,20],
  .capacity [2,3,6,7,10],
  .capacity [2,3,6,8,9]
]
set_option maxHeartbeats 0 in
theorem oksource18 : source18.all checkSource = true := by decide +kernel
noncomputable def source19 : List Source := [
  .capacity [2,3,6,8,10],
  .capacity [2,3,6,9,10],
  .capacity [2,3,6,9,14],
  .capacity [2,3,6,10,13],
  .capacity [2,3,6,10,14],
  .capacity [2,3,7,8,9],
  .capacity [2,3,7,8,10],
  .capacity [2,3,7,8,13],
  .capacity [2,3,7,8,14],
  .capacity [2,3,7,9,10],
  .capacity [2,3,7,9,13],
  .capacity [2,3,7,9,14],
  .capacity [2,3,7,10,13],
  .capacity [2,3,7,10,14],
  .capacity [2,3,7,13,14],
  .capacity [2,3,8,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource19 : source19.all checkSource = true := by decide +kernel
noncomputable def source20 : List Source := [
  .capacity [2,3,8,9,14],
  .capacity [2,3,8,10,13],
  .capacity [2,3,8,10,14],
  .capacity [2,3,8,13,14],
  .capacity [2,3,9,10,14],
  .capacity [2,3,9,13,14],
  .capacity [2,3,10,13,14],
  .capacity [2,5,6,8,9],
  .capacity [2,5,6,8,10],
  .capacity [2,5,6,8,13],
  .capacity [2,5,6,8,14],
  .capacity [2,5,6,9,10],
  .capacity [2,5,6,9,13],
  .capacity [2,5,6,9,14],
  .capacity [2,5,6,10,13],
  .capacity [2,5,6,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource20 : source20.all checkSource = true := by decide +kernel
noncomputable def source21 : List Source := [
  .capacity [2,5,6,14,20],
  .capacity [2,5,7,8,9],
  .capacity [2,5,7,8,10],
  .capacity [2,5,7,8,13],
  .capacity [2,5,7,8,14],
  .capacity [2,5,7,9,10],
  .capacity [2,5,7,9,13],
  .capacity [2,5,7,9,14],
  .capacity [2,5,7,10,12],
  .capacity [2,5,7,10,13],
  .capacity [2,5,7,10,14],
  .capacity [2,5,7,10,17],
  .capacity [2,5,7,10,20],
  .capacity [2,5,7,12,13],
  .capacity [2,5,7,12,14],
  .capacity [2,5,7,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource21 : source21.all checkSource = true := by decide +kernel
noncomputable def source22 : List Source := [
  .capacity [2,5,7,14,20],
  .capacity [2,5,8,9,10],
  .capacity [2,5,8,9,20],
  .capacity [2,5,8,10,13],
  .capacity [2,5,8,10,14],
  .capacity [2,5,8,10,20],
  .capacity [2,5,8,13,20],
  .capacity [2,5,8,14,20],
  .capacity [2,5,9,10,12],
  .capacity [2,5,9,10,13],
  .capacity [2,5,9,10,14],
  .capacity [2,5,9,10,20],
  .capacity [2,5,9,14,20],
  .capacity [2,5,10,13,20],
  .capacity [2,5,10,14,20],
  .capacity [2,6,8,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource22 : source22.all checkSource = true := by decide +kernel
noncomputable def source23 : List Source := [
  .capacity [2,6,9,10,14],
  .capacity [2,6,10,13,14],
  .capacity [2,7,8,9,14],
  .capacity [2,7,9,10,14],
  .capacity [2,7,10,13,14],
  .capacity [2,7,12,13,14],
  .capacity [2,8,9,10,14],
  .capacity [3,5,6,7,9],
  .capacity [3,5,6,7,10],
  .capacity [3,5,6,7,14],
  .capacity [3,5,6,8,9],
  .capacity [3,5,6,8,10],
  .capacity [3,5,6,8,13],
  .capacity [3,5,6,8,14],
  .capacity [3,5,6,9,10],
  .capacity [3,5,6,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource23 : source23.all checkSource = true := by decide +kernel
noncomputable def source24 : List Source := [
  .capacity [3,5,6,10,13],
  .capacity [3,5,6,10,14],
  .capacity [3,5,7,8,9],
  .capacity [3,5,7,8,10],
  .capacity [3,5,7,8,13],
  .capacity [3,5,7,8,14],
  .capacity [3,5,7,9,10],
  .capacity [3,5,7,9,13],
  .capacity [3,5,7,9,14],
  .capacity [3,5,7,10,13],
  .capacity [3,5,7,10,14],
  .capacity [3,5,7,13,14],
  .capacity [3,5,8,9,10],
  .capacity [3,5,8,10,12],
  .capacity [3,5,8,10,13],
  .capacity [3,5,8,10,14]
]
set_option maxHeartbeats 0 in
theorem oksource24 : source24.all checkSource = true := by decide +kernel
noncomputable def source25 : List Source := [
  .capacity [3,5,8,10,17],
  .capacity [3,5,8,13,14],
  .capacity [3,5,9,10,13],
  .capacity [3,5,9,10,14],
  .capacity [3,5,10,12,13],
  .capacity [3,5,10,12,14],
  .capacity [3,5,10,12,17],
  .capacity [3,5,10,13,19],
  .capacity [3,6,7,9,14],
  .capacity [3,6,9,10,14],
  .capacity [3,7,9,10,14],
  .capacity [3,8,9,10,14],
  .capacity [3,8,10,13,14],
  .capacity [3,8,12,13,14]
]
set_option maxHeartbeats 0 in
theorem oksource25 : source25.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14,source15,source16,source17,source18,source19,source20,source21,source22,source23,source24,source25].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact of_decide_eq_true (List.all_eq_true.mp oksource25 s hm)
noncomputable def units : List Lit := scl [-1,-7,-12,19,-28]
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

end FLTrial.K9RefinedL00010

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL00010_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00010_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00010_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00010_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00010_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00010.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00010.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL00010 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7 ∧ ¬ (a 1 + a 4 = a 2 + a 3))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hb
  apply FLTrial.K9RefinedL00010.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,false), (19,true), (28,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL00010_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL00010_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL00010_12 a h0).1 h))
  · exact (br_K9RefinedL00010_19 a h0).2 c3
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL00010_28 a h0).1 h))

end FLTrial.Step

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H4_R1_H3_R1.H4 := FLTrial.Step.S9_K9RefinedL00010
