import OMAStatements.S_mo_231319
import Mathlib
open OMA.S_mo_231319

namespace Mo231319

def codes : List Nat := [11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 131, 133, 134, 137, 138, 140, 145, 146, 148, 152, 161, 162, 164, 168, 176, 193, 194, 196, 200, 208, 224]

def special (k : Bool) : List (Nat × Nat) :=
  if k then [(176, 72), (208, 40), (224, 24)] else [(200, 48), (208, 40), (224, 24)]

def domain (d a : Nat) : Nat := (d >>> (8 * a)) &&& 255

def removeMask (d a p : Nat) : Nat :=
  d ^^^ (d &&& ((p &&& 255) <<< (8 * a)))

def clearLow (m : Nat) : Nat := m &&& (m - 1)

def outlets (a m : Nat) : List (Nat × Nat) :=
  let r := 255 ^^^ (a ||| m)
  let s := clearLow m
  if m &&& a != 0 then []
  else if s == 0 then
    if m == 0 then []
    else
      let r₁ := clearLow r
      let r₂ := clearLow r₁
      let r₃ := clearLow r₂
      [(r₁, m ||| (r ^^^ r₁)),
       (r ^^^ (r₁ ^^^ r₂), m ||| (r₁ ^^^ r₂)),
       (r ^^^ (r₂ ^^^ r₃), m ||| (r₂ ^^^ r₃)),
       (r ^^^ r₃, m ||| r₃)]
  else if clearLow s == 0 then [(r, m)] else []

def revise (d : Nat) : List (Nat × Nat) → List Nat → Nat × List Nat
  | [], q => (d, q)
  | (b, p) :: es, q =>
    if domain d b &&& p != 0 then
      revise (removeMask d b p) es (b :: q)
    else revise d es q

def propagate : Nat → Nat → List Nat → Option Nat
  | 0, d, _ => some d
  | _ + 1, d, [] => some d
  | n + 1, d, a :: q =>
    let m := domain d a
    if m == 0 then none
    else
      let z := revise d ((outlets a m).filter fun z => z.1 != 7) q
      propagate n z.1 z.2

def rankDomain (m : Nat) : Nat :=
  let m₁ := m &&& (m - 1)
  let m₂ := m₁ &&& (m₁ - 1)
  let m₃ := m₂ &&& (m₂ - 1)
  let m₄ := m₃ &&& (m₃ - 1)
  if m₁ == 0 then 6 else if m₂ == 0 then 2 else if m₃ == 0 then 3
  else if m₄ == 0 then 4 else 5

def pickFrom (d : Nat) : List Nat → Nat → Nat → Nat
  | [], b, _ => b
  | a :: as, b, best =>
    let r := rankDomain (domain d a)
    if r == 2 then a
    else if r < best then pickFrom d as a r else pickFrom d as b best

def order : List Nat := [56, 88, 104, 112, 152, 168, 176, 200, 208, 224, 25, 26, 28, 41, 42, 44, 49, 50, 52, 73, 74, 76, 81, 82, 84, 97, 98, 100, 137, 138, 140, 145, 146, 148, 161, 162, 164, 193, 194, 196, 11, 13, 14, 19, 21, 22, 35, 37, 38, 67, 69, 70, 131, 133, 134] 

def pickRow (d : Nat) : Nat := pickFrom d order 11 6

def branches (t : Nat) : Nat × Nat × Nat :=
  let a := pickRow t
  let m := domain t a
  let p := m ^^^ (m &&& (m - 1))
  (a, removeMask t a p, removeMask t a (255 ^^^ p))

def search : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | n + 1, d, q =>
    match propagate 300 d q with
    | none => true
    | some t =>
      let (a, x, y) := branches t
      search n x [a] && search n y [a]

def initial (k : Bool) : Nat :=
  let d := codes.foldl (fun d a => d ||| ((255 ^^^ a) <<< (8 * a))) 0
  (special k).foldl (fun u (a, p) => removeMask u a p) d


def descend : Nat → Nat → Nat → List Nat → Option (Nat × List Nat)
  | 0, _, d, q => some (d, q)
  | n + 1, i, d, q =>
    match propagate 300 d q with
    | none => none
    | some t =>
      let (a, x, y) := branches t
      descend n (i / 2) (if i % 2 == 0 then x else y) [a]

def checkLeaf (k : Bool) (i : Nat) : Bool :=
  match descend 6 i (initial k) codes with
  | none => true
  | some (d, q) => search 24 d q

def place (x : BitVec 3) (m : Nat) : Bool := m.testBit x.toNat

def fulfills (f : Nat → BitVec 3) (d : Nat) : Prop :=
  ∀ a ∈ codes, place (f a) (domain d a) = true

def allowedEdges (a m : Nat) : List (Nat × Nat) :=
  (outlets a m).filter fun z => z.1 != 7

def compatible (f : Nat → BitVec 3) : Prop :=
  ∀ a ∈ codes, ∀ m < 256, ∀ b p, (b, p) ∈ allowedEdges a m →
    place (f a) p = true → place (f b) p = false

lemma domain_lt (d a : Nat) : domain d a < 256 :=
  Nat.and_le_right.trans_lt (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma outletsCheck :
    (codes.all fun a => (List.range 256).all fun m =>
      (allowedEdges a m).all fun (b, p) =>
        codes.contains b && (m &&& p == m)) = true := by
  decide +kernel

lemma outletRule {a m b p : Nat} (ha : a ∈ codes) (hm : m < 256)
    (hb : (b, p) ∈ allowedEdges a m) : b ∈ codes ∧ m &&& p = m := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp outletsCheck a ha) m (List.mem_range.mpr hm)) (b, p) hb
  simpa using hh

lemma has255 (x : BitVec 3) : place x 255 = true := by
  revert x
  decide

lemma domain_bit (d a : Nat) (x : BitVec 3) :
    place x (domain d a) = d.testBit (8 * a + x.toNat) := by
  have hx := has255 x
  unfold place at hx ⊢
  simp [domain, Nat.testBit_and, Nat.testBit_shiftRight, hx, Nat.add_comm]

lemma remove_bit (d a p b : Nat) (x : BitVec 3) :
    place x (domain (removeMask d a p) b) =
      (place x (domain d b) && !(if b = a then place x p else false)) := by
  have hx := has255 x
  have hlt : x.toNat < 8 := x.isLt
  have hmask : ((p &&& 255) <<< (8 * a)).testBit (8 * b + x.toNat) =
      if b = a then place x p else false := by
    by_cases h : b = a
    · subst b
      have hh : 8 * a + x.toNat - 8 * a = x.toNat := by omega
      unfold place at hx ⊢
      simp [Nat.testBit_shiftLeft, Nat.testBit_and, hh, hx, show 8 * a ≤ 8 * a + x.toNat by omega]
    · by_cases hh : b < a
      · have hb : ¬ 8 * a ≤ 8 * b + x.toNat := by omega
        simp [Nat.testBit_shiftLeft, h, hb]
      · have hb : 8 * a ≤ 8 * b + x.toNat := by omega
        have hc : ¬ 8 * b + x.toNat - 8 * a < 8 := by omega
        have ht : (255 : Nat).testBit (8 * b + x.toNat - 8 * a) = false := by
          rw [show (255 : Nat) = 2 ^ (8 : Nat) - 1 by rfl, Nat.testBit_two_pow_sub_one]
          simp [hc]
        simp [Nat.testBit_shiftLeft, h, hb, Nat.testBit_and, ht]
  simp only [domain_bit, removeMask, Nat.testBit_xor, Nat.testBit_and, hmask]
  cases d.testBit (8 * b + x.toNat) <;> cases (if b = a then place x p else false) <;> rfl

lemma remove_ok {f : Nat → BitVec 3} {d a p : Nat} (h : fulfills f d)
    (hp : place (f a) p = false) : fulfills f (removeMask d a p) := by
  intro b hb
  rw [remove_bit, h b hb]
  by_cases hh : b = a
  · subst b
    simp [hp]
  · simp [hh]

lemma remove_other (x : BitVec 3) (p : Nat) (hp : place x p = true) :
    place x (255 ^^^ p) = false := by
  have hx := has255 x
  unfold place at *
  simp [Nat.testBit_xor, hp, hx]

lemma revise_good {f : Nat → BitVec 3} {a m : Nat} (hc : compatible f)
    (ha : a ∈ codes) (hm : place (f a) m = true) (hml : m < 256)
    (es : List (Nat × Nat)) (hes : ∀ z ∈ es, z ∈ allowedEdges a m)
    (d : Nat) (q : List Nat) (h : fulfills f d) (hq : ∀ b ∈ q, b ∈ codes) :
    fulfills f (revise d es q).1 ∧ ∀ b ∈ (revise d es q).2, b ∈ codes := by
  induction es generalizing d q with
  | nil => exact ⟨h, hq⟩
  | cons z es ih =>
    obtain ⟨b, p⟩ := z
    have htail : ∀ z ∈ es, z ∈ allowedEdges a m :=
      fun z hz => hes z (List.mem_cons_of_mem _ hz)
    unfold revise
    split
    · have hbp := hes (b, p) (by simp)
      obtain ⟨hbc, he⟩ := outletRule ha hml hbp
      have H := congrArg (place (f a)) he
      unfold place at H hm
      have hp : place (f a) p = true := by
        simpa [place, Nat.testBit_and, hm] using H
      refine ih htail _ _ (remove_ok h (hc a ha m hml b p hbp hp)) ?_
      intro c hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hbc
      · exact hq c hz
    · exact ih htail d q h hq

lemma propagate_good {f : Nat → BitVec 3} (hc : compatible f) (n d : Nat)
    (q : List Nat) (h : fulfills f d) (hq : ∀ b ∈ q, b ∈ codes) :
    ∃ t, propagate n d q = some t ∧ fulfills f t := by
  induction n generalizing d q with
  | zero => exact ⟨d, rfl, h⟩
  | succ n ih =>
    cases q with
    | nil => exact ⟨d, rfl, h⟩
    | cons a q =>
      have ha : a ∈ codes := hq a (by simp)
      unfold propagate
      dsimp only
      split
      next hz =>
        have he : domain d a = 0 := by simpa using hz
        have hh := h a ha
        simp [he, place] at hh
      · have hh := revise_good hc ha (h a ha) (domain_lt d a)
          (allowedEdges a (domain d a)) (fun _ hz => hz) d q h
          (fun b hb => hq b (List.mem_cons_of_mem _ hb))
        exact ih _ _ hh.1 hh.2

lemma pickFrom_mem (d : Nat) (as : List Nat) (b best : Nat) (hb : b ∈ codes)
    (ha : ∀ a ∈ as, a ∈ codes) : pickFrom d as b best ∈ codes := by
  induction as generalizing b best with
  | nil => exact hb
  | cons a as ih =>
    unfold pickFrom
    dsimp only
    have haa := ha a (by simp)
    have ht : ∀ a ∈ as, a ∈ codes := fun a hm => ha a (List.mem_cons_of_mem _ hm)
    split
    · exact haa
    · split
      · exact ih _ _ haa ht
      · exact ih _ _ hb ht

lemma orderCheck : (order.all fun a => codes.contains a) = true := by decide

lemma pickRow_mem (d : Nat) : pickRow d ∈ codes :=
  pickFrom_mem d order 11 6 (by decide) (fun a ha => by
    simpa using List.all_eq_true.mp orderCheck a ha)

lemma search_good {f : Nat → BitVec 3} (hc : compatible f)
    (n d : Nat) (q : List Nat) (h : fulfills f d) (hq : ∀ b ∈ q, b ∈ codes) :
    search n d q = false := by
  induction n generalizing d q with
  | zero => rfl
  | succ n ih =>
    obtain ⟨t, ht, hgood⟩ := propagate_good hc 300 d q h hq
    unfold search
    rw [ht]
    simp only [branches]
    have hmem : ∀ b ∈ [pickRow t], b ∈ codes := by
      intro b hb
      rcases List.mem_singleton.mp hb with rfl
      exact pickRow_mem t
    cases hp : place (f (pickRow t)) (domain t (pickRow t) ^^^
          (domain t (pickRow t) &&& (domain t (pickRow t) - 1)))
    · rw [ih _ _ (remove_ok hgood hp) hmem, Bool.false_and]
    · rw [ih _ _ (remove_ok hgood (remove_other _ _ hp)) hmem, Bool.and_false]

def initialCondition (k : Bool) (a i : Nat) : Bool :=
  if a.testBit i || (special k).any (fun (b, p) => (a == b) && p.testBit i)
  then true else (domain (initial k) a).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma initial_check (k : Bool) :
    (codes.all fun a => (List.range 8).all (initialCondition k a)) = true := by
  cases k <;> decide +kernel

lemma initial_good (f : Nat → BitVec 3) (k : Bool)
    (ha : ∀ a ∈ codes, place (f a) a = false)
    (hs : ∀ a p, (a, p) ∈ special k → place (f a) p = false) :
    fulfills f (initial k) := by
  intro a hm
  let i := (f a).toNat
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (initial_check k) a hm)
    i (List.mem_range.mpr (f a).isLt)
  have he : (special k).any (fun (b, p) => (a == b) && p.testBit i) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨⟨b, p⟩, hbp, hh⟩ := List.any_eq_true.mp ht
    have hh' : (a == b) = true ∧ p.testBit i = true := by simpa only [Bool.and_eq_true] using hh
    have hab : a = b := by simpa using hh'.1
    subst b
    exact Bool.noConfusion ((hs a p hbp).symm.trans hh'.2)
  have hf := ha a hm
  change a.testBit i = false at hf
  simpa only [initialCondition, hf, he, Bool.false_or, Bool.false_eq_true, if_false, place, i] using hc

lemma descend_good {f : Nat → BitVec 3} (hc : compatible f)
    (n d : Nat) (q : List Nat) (h : fulfills f d) (hq : ∀ b ∈ q, b ∈ codes) :
    ∃ i < 2 ^ n, ∃ d' q', descend n i d q = some (d', q') ∧
      fulfills f d' ∧ ∀ b ∈ q', b ∈ codes := by
  induction n generalizing d q with
  | zero => exact ⟨0, by decide, d, q, rfl, h, hq⟩
  | succ n ih =>
    obtain ⟨t, ht, hgood⟩ := propagate_good hc 300 d q h hq
    have hmem : ∀ b ∈ [pickRow t], b ∈ codes := by
      intro b hb
      rcases List.mem_singleton.mp hb with rfl
      exact pickRow_mem t
    let p := domain t (pickRow t) ^^^ (domain t (pickRow t) &&& (domain t (pickRow t) - 1))
    cases hp : place (f (pickRow t)) p
    · obtain ⟨i, hi, d', q', hd, hf, hq'⟩ := ih _ _ (remove_ok hgood hp) hmem
      refine ⟨2 * i, ?_, d', q', ?_, hf, hq'⟩
      · rw [Nat.pow_succ]
        omega
      · unfold descend
        rw [ht]
        simp only [branches]
        have hm : 2 * i % 2 = 0 := by omega
        have hdiv : 2 * i / 2 = i := by omega
        simpa only [beq_iff_eq, hm, if_true, hdiv, p] using hd
    · obtain ⟨i, hi, d', q', hd, hf, hq'⟩ :=
        ih _ _ (remove_ok hgood (remove_other _ _ hp)) hmem
      refine ⟨2 * i + 1, ?_, d', q', ?_, hf, hq'⟩
      · rw [Nat.pow_succ]
        omega
      · unfold descend
        rw [ht]
        simp only [branches]
        have hm : ¬ (2 * i + 1) % 2 = 0 := by omega
        have hdiv : (2 * i + 1) / 2 = i := by omega
        simpa only [beq_iff_eq, hm, if_false, hdiv, p] using hd
lemma satCheck (checkAll : ∀ k i, i < 64 → checkLeaf k i = true)
    (f : Nat → BitVec 3) (k : Bool)
    (ha : ∀ a ∈ codes, place (f a) a = false) (hc : compatible f)
    (hs : ∀ a p, (a, p) ∈ special k → place (f a) p = false) : False := by
  obtain ⟨i, hi, d, q, hd, hf, hq⟩ :=
    descend_good hc 6 _ codes (initial_good f k ha hs) (fun _ hb => hb)
  have hh := checkAll k i hi
  rw [checkLeaf, hd] at hh
  change search 24 d q = true at hh
  rw [search_good hc 24 d q hf hq] at hh
  exact Bool.noConfusion hh

def bits (m : Nat) : Finset (Fin 8) :=
  Finset.univ.filter fun i => place (BitVec.ofNat 3 i.val) m

lemma mem_bits (i : Fin 8) (m : Nat) :
    i ∈ bits m ↔ place (BitVec.ofNat 3 i.val) m = true := by
  simp [bits]

def allRows : Finset (Finset (Fin 8)) :=
  Finset.univ.powersetCard 3

def pairs (a : Finset (Fin 8)) : Finset (Finset (Fin 8)) :=
  (Finset.univ \ a).powersetCard 2

def patterns (k : Bool) : Finset (Finset (Fin 8)) :=
  (special k).toFinset.image fun z => bits z.2

def move (a b : List (Fin 8)) : Equiv.Perm (Fin 8) :=
  (a.zip b).foldl (fun e (i, j) => e.trans (Equiv.swap (e i) j)) (Equiv.refl _)

def rowMoves : List (Equiv.Perm (Fin 8)) :=
  (7 :: codes).map fun r =>
    move [0, 1, 2] ([0, 1, 2, 3, 4, 5, 6, 7].filter fun i => r.testBit i.val)

def patternMoves : List (Bool × Equiv.Perm (Fin 8)) :=
  let rel := move [3, 4, 5, 6, 7]
  [(true, rel [3, 5, 6, 7, 4]),
   (true, rel [3, 4, 6, 7, 5]),
   (true, rel [3, 4, 5, 7, 6]),
   (true, rel [3, 4, 5, 6, 7]),
   (true, rel [4, 5, 6, 7, 3]),
   (true, rel [4, 3, 6, 7, 5]),
   (true, rel [4, 3, 5, 7, 6]),
   (true, rel [4, 3, 5, 6, 7]),
   (true, rel [5, 4, 6, 7, 3]),
   (true, rel [5, 3, 6, 7, 4]),
   (true, rel [5, 3, 4, 7, 6]),
   (true, rel [5, 3, 4, 6, 7]),
   (true, rel [6, 4, 5, 7, 3]),
   (true, rel [6, 3, 5, 7, 4]),
   (true, rel [6, 3, 4, 7, 5]),
   (true, rel [6, 3, 4, 5, 7]),
   (true, rel [7, 4, 5, 6, 3]),
   (true, rel [7, 3, 5, 6, 4]),
   (true, rel [7, 3, 4, 6, 5]),
   (true, rel [7, 3, 4, 5, 6]),
   (false, rel [3, 4, 5]),
   (false, rel [3, 4, 6]),
   (false, rel [3, 5, 6]),
   (false, rel [4, 5, 6]),
   (false, rel [3, 4, 7]),
   (false, rel [3, 5, 7]),
   (false, rel [4, 5, 7]),
   (false, rel [3, 6, 7]),
   (false, rel [4, 6, 7]),
   (false, rel [5, 6, 7])]

def moveSet (e : Equiv.Perm (Fin 8)) : Finset (Fin 8) ↪ Finset (Fin 8) :=
  (Finset.mapEmbedding e.toEmbedding).toEmbedding

def patternOrbit : Finset (Finset (Finset (Fin 8))) :=
  (patternMoves.map fun (k, e) => (patterns k).map (moveSet e)).toFinset

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma rowOrbit : allRows = (rowMoves.map fun e => moveSet e (bits 7)).toFinset := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma patternFixCheck :
    (patternMoves.all fun z => decide (moveSet z.2 (bits 7) = bits 7)) = true := by
  decide +kernel

lemma patternFix (k : Bool) (e : Equiv.Perm (Fin 8)) (he : (k, e) ∈ patternMoves) :
    moveSet e (bits 7) = bits 7 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp patternFixCheck (k, e) he

def sublistsOf {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => sublistsOf xs ++ (sublistsOf xs).map (List.cons x)

lemma sublistsOf_cover {α : Type} [DecidableEq α] (l : List α) (F : Finset α)
    (hF : F ⊆ l.toFinset) : ∃ t ∈ sublistsOf l, t.toFinset = F := by
  induction l generalizing F with
  | nil =>
    have he : F = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
      simpa using hF ha
    exact ⟨[], by simp [sublistsOf], by simp [he]⟩
  | cons a l ih =>
    by_cases ha : a ∈ F
    · have hsub : F.erase a ⊆ l.toFinset := by
        intro b hb
        obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
        simpa [hne] using hF hb
      obtain ⟨t, ht, he⟩ := ih _ hsub
      exact ⟨a :: t, by simp [sublistsOf, ht], by simp [he, ha]⟩
    · have hsub : F ⊆ l.toFinset := by
        intro b hb
        have hne : b ≠ a := fun e => ha (e ▸ hb)
        simpa [hne] using hF hb
      obtain ⟨t, ht, he⟩ := ih F hsub
      exact ⟨t, by simp [sublistsOf, ht], he⟩

def basePairs : List (Finset (Fin 8)) :=
  [bits 24, bits 40, bits 48, bits 72, bits 80, bits 96, bits 136, bits 144, bits 160, bits 192]

lemma basePairs_eq : basePairs.toFinset = pairs (bits 7) := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma localBoundCheck :
    ((sublistsOf basePairs).all fun l =>
      let F := l.toFinset
      if l.all (fun b => l.all (fun c => decide (b = c ∨ ¬ Disjoint b c)))
      then decide (F.card ≤ 4 ∧
        (F.card = 4 → ∃ i : Fin 8, i ∉ bits 7 ∧
          F = (pairs (bits 7)).filter (i ∈ ·)) ∧
        (F.card = 3 → F ∈ patternOrbit))
      else true) = true := by
  decide +kernel

lemma localBound (F : Finset (Finset (Fin 8))) (hF : F ⊆ pairs (bits 7))
    (h : ∀ b c : ↑F, b.val ≠ c.val → ¬ Disjoint b.val c.val) :
    F.card ≤ 4 ∧
    (F.card = 4 → ∃ i : Fin 8, i ∉ bits 7 ∧
      F = (pairs (bits 7)).filter (i ∈ ·)) ∧
    (F.card = 3 → F ∈ patternOrbit) := by
  rw [← basePairs_eq] at hF
  obtain ⟨l, hl, rfl⟩ := sublistsOf_cover basePairs F hF
  have hc := List.all_eq_true.mp localBoundCheck l hl
  have hi :
      (l.all fun b => l.all fun c => decide (b = c ∨ ¬ Disjoint b c)) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    apply List.all_eq_true.mpr
    intro c hc
    apply decide_eq_true
    by_cases he : b = c
    · exact Or.inl he
    · exact Or.inr (h ⟨b, List.mem_toFinset.mpr hb⟩ ⟨c, List.mem_toFinset.mpr hc⟩ he)
  simpa only [hi, if_true, decide_eq_true_eq] using hc

lemma rows_card : allRows.card = 56 := by decide

lemma baseRow : bits 7 ∈ allRows := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma codeRowsCheck :
    (codes.all fun a => decide (bits a ∈ allRows ∧ bits a ≠ bits 7)) = true := by
  decide +kernel

lemma codeRows (a : Nat) (ha : a ∈ codes) : bits a ∈ allRows ∧ bits a ≠ bits 7 := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp codeRowsCheck a ha

def edgeFact (a b p : Nat) : Prop :=
  b ∈ codes ∧ Disjoint (bits a) (bits b) ∧ bits a ≠ bits b ∧
    bits p ∈ pairs (bits a) ∧ bits p ∈ pairs (bits b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma edgeFactsCheck :
    (codes.all fun a => (List.range 256).all fun m =>
      (allowedEdges a m).all fun (b, p) =>
        decide (b ∈ codes ∧ Disjoint (bits a) (bits b) ∧ bits a ≠ bits b ∧
          bits p ∈ pairs (bits a) ∧ bits p ∈ pairs (bits b))) = true := by
  decide +kernel

lemma edgeFacts (a m b p : Nat) (ha : a ∈ codes) (hm : m < 256)
    (hb : (b, p) ∈ allowedEdges a m) : edgeFact a b p := by
  simpa only [edgeFact, decide_eq_true_eq] using
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp edgeFactsCheck a ha)
      m (List.mem_range.mpr hm)) (b, p) hb

lemma extraFactsCheck (k : Bool) :
    ((special k).all fun (a, p) => decide (a ∈ codes ∧ Disjoint (bits a) (bits 7) ∧
      bits p ∈ pairs (bits a) ∧ bits p ∈ patterns k)) = true := by
  cases k <;> decide

lemma extraFacts (k : Bool) (a p : Nat) (h : (a, p) ∈ special k) :
    a ∈ codes ∧ Disjoint (bits a) (bits 7) ∧
    bits p ∈ pairs (bits a) ∧ bits p ∈ patterns k := by
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp (extraFactsCheck k) (a, p) h

lemma mem_pairs {a b : Finset (Fin 8)} :
    b ∈ pairs a ↔ b.card = 2 ∧ Disjoint a b := by
  rw [pairs, Finset.mem_powersetCard, Finset.disjoint_left]
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨hc, fun _ hi hj => (Finset.mem_sdiff.mp (hs hj)).2 hi⟩
  · rintro ⟨hc, hd⟩
    exact ⟨fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hd h hi⟩, hc⟩

lemma mem_allRows {a : Finset (Fin 8)} : a ∈ allRows ↔ a.card = 3 := by
  simp [allRows, Finset.mem_powersetCard]

def row (S : Finset Vertex) (a : Finset (Fin 8)) : Finset (Finset (Fin 8)) :=
  (S.filter fun v => v.1 = a).image Prod.snd

lemma mem_row {S : Finset Vertex} {a b : Finset (Fin 8)} :
    b ∈ row S a ↔ (a, b) ∈ S := by
  simp only [row, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a', b'⟩, ⟨h, rfl⟩, rfl⟩
    exact h
  · intro h
    exact ⟨(a, b), ⟨h, rfl⟩, rfl⟩

lemma row_subset {S : Finset Vertex} (hS : independent S) (a : Finset (Fin 8)) :
    row S a ⊆ pairs a := by
  intro b hb
  exact mem_pairs.mpr (hS.1 (a, b) (mem_row.mp hb)).2

lemma row_intersects {S : Finset Vertex} (hS : independent S)
    (a : Finset (Fin 8)) (b c : ↑(row S a)) (h : b.val ≠ c.val) :
    ¬ Disjoint b.val c.val := by
  intro hd
  exact hS.2 (mem_row.mp b.property) (mem_row.mp c.property)
    (fun he => h (congrArg Prod.snd he)) (Or.inl ⟨rfl, hd⟩)

lemma row_sum {S : Finset Vertex} (hS : independent S) :
    S.card = ∑ a ∈ allRows, (row S a).card := by
  let parts := fun a => (row S a).image (Prod.mk a)
  have he : allRows.biUnion parts = S := by
    ext v
    rcases v with ⟨a, b⟩
    simp only [parts, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨a', _, b', hb', rfl, rfl⟩
      exact mem_row.mp hb'
    · intro h
      exact ⟨a, mem_allRows.mpr (hS.1 (a, b) h).1, b, mem_row.mpr h, rfl, rfl⟩
  have hd : (↑allRows : Set (Finset (Fin 8))).PairwiseDisjoint parts := by
    intro a ha b hb hab
    change Disjoint (parts a) (parts b)
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨d, _, hh⟩ := Finset.mem_image.mp hw
    exact hab (congrArg Prod.fst hh).symm
  nth_rw 1 [← he]
  rw [Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro a ha
  have hi : Function.Injective (Prod.mk a : Finset (Fin 8) → Vertex) := by
    intro b c h
    exact congrArg Prod.snd h
  exact Finset.card_image_of_injective _ hi

@[simp] lemma moveSet_mem (e : Equiv.Perm (Fin 8)) (a : Finset (Fin 8)) (i : Fin 8) :
    e i ∈ moveSet e a ↔ i ∈ a := by
  change e.toEmbedding i ∈ a.map e.toEmbedding ↔ _
  exact Finset.mem_map' e.toEmbedding

lemma moveSet_mem_inv (e : Equiv.Perm (Fin 8)) (a : Finset (Fin 8)) (i : Fin 8) :
    i ∈ moveSet e a ↔ e.symm i ∈ a := by
  simpa only [Equiv.apply_symm_apply] using moveSet_mem e a (e.symm i)

@[simp] lemma moveSet_inv (e : Equiv.Perm (Fin 8)) (a : Finset (Fin 8)) :
    moveSet e.symm (moveSet e a) = a := by
  ext i
  rw [moveSet_mem_inv, Equiv.symm_symm, moveSet_mem]

@[simp] lemma moveSet_card (e : Equiv.Perm (Fin 8)) (a : Finset (Fin 8)) :
    (moveSet e a).card = a.card :=
  Finset.card_map _

@[simp] lemma moveSet_disjoint (e : Equiv.Perm (Fin 8)) (a b : Finset (Fin 8)) :
    Disjoint (moveSet e a) (moveSet e b) ↔ Disjoint a b := by
  simp only [Finset.disjoint_left, moveSet_mem_inv]
  constructor
  · intro h i hi hj
    exact h (a := e i) (by simpa only [Equiv.symm_apply_apply]) (by simpa only [Equiv.symm_apply_apply])
  · intro h i
    exact @h (e.symm i)

def moveVertex (e : Equiv.Perm (Fin 8)) : Vertex ↪ Vertex :=
  ⟨fun v => (moveSet e v.1, moveSet e v.2), by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    exact Prod.ext ((moveSet e).injective (congrArg Prod.fst h))
      ((moveSet e).injective (congrArg Prod.snd h))⟩

@[simp] lemma moveVertex_fst (e : Equiv.Perm (Fin 8)) (v : Vertex) :
    (moveVertex e v).1 = moveSet e v.1 := rfl

@[simp] lemma moveVertex_snd (e : Equiv.Perm (Fin 8)) (v : Vertex) :
    (moveVertex e v).2 = moveSet e v.2 := rfl

lemma independent_move (e : Equiv.Perm (Fin 8)) {S : Finset Vertex} (hS : independent S) :
    independent (S.map (moveVertex e)) := by
  constructor
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    simpa [valid] using hS.1 w hw
  · intro v hv w hw hne
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    have hn : v' ≠ w' := fun h => hne (congrArg (moveVertex e) h)
    simpa [adjacent, (moveSet e).injective.eq_iff] using hS.2 hv' hw' hn

lemma row_move (e : Equiv.Perm (Fin 8)) (S : Finset Vertex) (a : Finset (Fin 8)) :
    row (S.map (moveVertex e)) (moveSet e a) = (row S a).map (moveSet e) := by
  ext b
  let c := moveSet e.symm b
  have hb : moveSet e c = b := by
    simpa only [Equiv.symm_symm] using moveSet_inv e.symm b
  rw [← hb, mem_row]
  change moveVertex e (a, c) ∈ S.map (moveVertex e) ↔ _
  rw [Finset.mem_map', Finset.mem_map', mem_row]

lemma baseClass {S : Finset Vertex} (hS : independent S) :
    (row S (bits 7)).card ≤ 4 ∧
    ((row S (bits 7)).card = 4 → ∃ i : Fin 8, i ∉ bits 7 ∧
      row S (bits 7) = (pairs (bits 7)).filter (i ∈ ·)) ∧
    ((row S (bits 7)).card = 3 → row S (bits 7) ∈ patternOrbit) :=
  localBound _ (row_subset hS _) (row_intersects hS _)

lemma rowClass {S : Finset Vertex} (hS : independent S) {a : Finset (Fin 8)}
    (ha : a ∈ allRows) :
    (row S a).card ≤ 4 ∧ ((row S a).card = 4 → ∃ i : Fin 8, i ∉ a ∧
      row S a = (pairs a).filter (i ∈ ·)) := by
  rw [rowOrbit, List.mem_toFinset, List.mem_map] at ha
  obtain ⟨e, _, rfl⟩ := ha
  have hr := baseClass (independent_move e.symm hS)
  have hrow : row (S.map (moveVertex e.symm)) (bits 7) =
      (row S (moveSet e (bits 7))).map (moveSet e.symm) := by
    simpa only [moveSet_inv] using row_move e.symm S (moveSet e (bits 7))
  rw [hrow, Finset.card_map] at hr
  refine ⟨hr.1, fun h => ?_⟩
  obtain ⟨i, hi, he⟩ := hr.2.1 h
  refine ⟨e i, fun hm => hi ((moveSet_mem e (bits 7) i).mp hm), ?_⟩
  ext b
  have hm : moveSet e.symm b ∈ (row S (moveSet e (bits 7))).map (moveSet e.symm) ↔
      b ∈ row S (moveSet e (bits 7)) := Finset.mem_map' (moveSet e.symm)
  have hp (a : Finset (Fin 8)) :
      moveSet e.symm b ∈ pairs (moveSet e.symm a) ↔ b ∈ pairs a := by
    simp only [mem_pairs, moveSet_card, moveSet_disjoint]
  have hp' := hp (moveSet e (bits 7))
  rw [moveSet_inv] at hp'
  rw [← hm, he, Finset.mem_filter, Finset.mem_filter, hp', moveSet_mem_inv, Equiv.symm_symm]

lemma exceptionalRow {S : Finset Vertex} (hS : independent S) (hlarge : 223 ≤ S.card) :
    ∃ a ∈ allRows, 3 ≤ (row S a).card ∧
      ∀ b ∈ allRows, b ≠ a → (row S b).card = 4 := by
  let d := fun a => 4 - (row S a).card
  have hb (a) (ha : a ∈ allRows) := (rowClass hS ha).1
  have hs : (∑ a ∈ allRows, d a) + S.card = 224 := by
    rw [row_sum hS, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _a ∈ allRows, 4 :=
        Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hb a ha)
      _ = 224 := by simp [rows_card]
  have hsle : (∑ a ∈ allRows, d a) ≤ 1 := by omega
  have hdle (a) (ha : a ∈ allRows) : d a ≤ 1 :=
    (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) ha).trans hsle
  by_cases hex : ∃ a ∈ allRows, d a ≠ 0
  · obtain ⟨a, ha, hda⟩ := hex
    have hl := hdle a ha
    refine ⟨a, ha, by dsimp [d] at hl; omega, fun b hb' hne => ?_⟩
    have hsum : (∑ x ∈ allRows.erase a, d x) + d a = ∑ x ∈ allRows, d x :=
      Finset.sum_erase_add _ _ ha
    have hble : d b ≤ ∑ x ∈ allRows.erase a, d x :=
      Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hb'⟩)
    have hdb : d b = 0 := by omega
    have hbr := hb b hb'
    dsimp [d] at hdb
    omega
  · push Not at hex
    refine ⟨bits 7, baseRow, ?_, fun b hb' _ => ?_⟩
    · have h := hdle (bits 7) baseRow
      dsimp [d] at h
      omega
    · have h := hex b hb'
      have hbr := hb b hb'
      dsimp [d] at h
      omega

lemma rowClash {S : Finset Vertex} (hS : independent S) {a b p : Finset (Fin 8)}
    (hne : a ≠ b) (hd : Disjoint a b) (hpa : p ∈ row S a) (hpb : p ∈ row S b) :
    False :=
  hS.2 (mem_row.mp hpa) (mem_row.mp hpb) (fun h => hne (congrArg Prod.fst h))
    (Or.inr ⟨rfl, hd⟩)

set_option maxHeartbeats 0 in
lemma normalizedImpossible (checkAll : ∀ k i, i < 64 → checkLeaf k i = true)
    {S : Finset Vertex} (hS : independent S) (k : Bool)
    (hfull : ∀ a ∈ allRows, a ≠ bits 7 → (row S a).card = 4)
    (hspecial : patterns k ⊆ row S (bits 7)) : False := by
  classical
  have hex (a : Nat) (ha : a ∈ codes) : ∃ i : Fin 8, i ∉ bits a ∧
      row S (bits a) = (pairs (bits a)).filter (i ∈ ·) := by
    have hz := codeRows a ha
    exact (rowClass hS hz.1).2 (hfull _ hz.1 hz.2)
  let center (a : Nat) : Fin 8 :=
    if h : a ∈ codes then Classical.choose (hex a h) else 0
  have hc (a : Nat) (ha : a ∈ codes) : center a ∉ bits a ∧
      row S (bits a) = (pairs (bits a)).filter (center a ∈ ·) := by
    simpa only [center, dif_pos ha] using Classical.choose_spec (hex a ha)
  let f (a : Nat) : BitVec 3 := BitVec.ofNat 3 (center a).val
  have selected (a p : Nat) (ha : a ∈ codes) (hp : bits p ∈ pairs (bits a))
      (hf : place (f a) p = true) : bits p ∈ row S (bits a) := by
    rw [(hc a ha).2, Finset.mem_filter]
    exact ⟨hp, (mem_bits (center a) p).mpr hf⟩
  apply satCheck checkAll f k
  · intro a ha
    cases hp : place (f a) a
    · rfl
    · exact ((hc a ha).1 ((mem_bits (center a) a).mpr hp)).elim
  · intro a ha m hm b p hb hpa
    obtain ⟨hb', hd, hne, hpa', hpb⟩ := edgeFacts a m b p ha hm hb
    cases hpb' : place (f b) p
    · rfl
    · exact (rowClash hS hne hd (selected a p ha hpa' hpa) (selected b p hb' hpb hpb')).elim
  · intro a p hz
    obtain ⟨ha, hd, hpa, hpb⟩ := extraFacts k a p hz
    have hne := (codeRows a ha).2
    cases h : place (f a) p
    · rfl
    · exact (rowClash hS hne hd (selected a p ha hpa h) (hspecial hpb)).elim

lemma moveFull (e : Equiv.Perm (Fin 8)) (S : Finset Vertex) {a : Finset (Fin 8)}
    (hfull : ∀ b ∈ allRows, b ≠ a → (row S b).card = 4) :
    ∀ b ∈ allRows, b ≠ moveSet e a → (row (S.map (moveVertex e)) b).card = 4 := by
  intro b hb hne
  let c := moveSet e.symm b
  have hbc : moveSet e c = b := by
    simpa only [Equiv.symm_symm] using moveSet_inv e.symm b
  rw [← hbc, row_move, Finset.card_map]
  apply hfull
  · exact mem_allRows.mpr (by simpa only [c, moveSet_card] using mem_allRows.mp hb)
  · intro h
    exact hne (hbc.symm.trans (congrArg (moveSet e) h))

lemma exceptionalImpossible (checkAll : ∀ k i, i < 64 → checkLeaf k i = true)
    {S : Finset Vertex} (hS : independent S)
    (hthree : 3 ≤ (row S (bits 7)).card)
    (hfull : ∀ b ∈ allRows, b ≠ bits 7 → (row S b).card = 4) : False := by
  obtain ⟨F, hF, hcard⟩ := Finset.exists_subset_card_eq hthree
  have hsub : F ⊆ pairs (bits 7) := hF.trans (row_subset hS (bits 7))
  have hi (b c : ↑F) (hne : b.val ≠ c.val) : ¬ Disjoint b.val c.val :=
    row_intersects hS (bits 7) ⟨b.val, hF b.property⟩ ⟨c.val, hF c.property⟩ hne
  have hp := (localBound F hsub hi).2.2 hcard
  rw [patternOrbit, List.mem_toFinset, List.mem_map] at hp
  obtain ⟨⟨k, e⟩, he, hp⟩ := hp
  have hfix := patternFix k e he
  have hfix' : moveSet e.symm (bits 7) = bits 7 := by
    calc
      _ = moveSet e.symm (moveSet e (bits 7)) := congrArg (moveSet e.symm) hfix.symm
      _ = _ := moveSet_inv e _
  refine normalizedImpossible checkAll (independent_move e.symm hS) k ?_ ?_
  · simpa only [hfix'] using moveFull e.symm S hfull
  · intro p hp'
    have hm : moveSet e p ∈ row S (bits 7) := hF (by
      change (patterns k).map (moveSet e) = F at hp
      rw [← hp]
      exact (Finset.mem_map' (moveSet e)).mpr hp')
    have hm' := (Finset.mem_map' (moveSet e.symm)).mpr hm
    rw [moveSet_inv, ← row_move, hfix'] at hm'
    exact hm'

lemma card_bound (checkAll : ∀ k i, i < 64 → checkLeaf k i = true)
    {S : Finset Vertex} (hS : independent S) : S.card ≤ 222 := by
  by_contra! h
  obtain ⟨a, ha, hthree, hfull⟩ := exceptionalRow hS (by omega)
  rw [rowOrbit, List.mem_toFinset, List.mem_map] at ha
  obtain ⟨e, _, he⟩ := ha
  have hm : moveSet e.symm a = bits 7 := by rw [← he, moveSet_inv]
  apply exceptionalImpossible checkAll (independent_move e.symm hS)
  · rw [← hm, row_move, Finset.card_map]
    exact hthree
  · simpa only [hm] using moveFull e.symm S hfull

def witnessCenters : List Nat :=
  [16, 16, 16, 64, 64, 64, 2, 4, 1, 128, 128, 128, 16, 16, 16, 128, 128, 128, 1, 32, 32, 32, 32, 32, 32, 2, 4, 1, 32, 2, 4, 1, 1, 128, 8, 8, 8, 2, 4, 1, 64, 64, 64, 64, 2, 4, 1, 16, 1, 8, 8, 8, 1, 1, 8]

def witnessPairs : List (Nat × Nat) :=
  [(7, 40), (7, 72)] ++ (codes.zip witnessCenters).flatMap fun (a, c) =>
    ([1, 2, 4, 8, 16, 32, 64, 128].filter fun d => (a + c) &&& d == 0).map fun d =>
      (a, c + d)

def wCodes : List (BitVec 8 × BitVec 8) :=
  witnessPairs.map fun (a, b) => (BitVec.ofNat 8 a, BitVec.ofNat 8 b)

def wBits (x : BitVec 8) : Finset (Fin 8) :=
  Finset.univ.filter fun i => x.getLsbD i.val

lemma wBits_injective : Function.Injective wBits := by
  intro x y he
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hh := Finset.ext_iff.mp he (⟨i, hi⟩ : Fin 8)
  apply Bool.eq_iff_iff.mpr
  simpa only [wBits, Finset.mem_filter, Finset.mem_univ, true_and] using hh

lemma wBits_disjoint (x y : BitVec 8) :
    Disjoint (wBits x) (wBits y) ↔ x &&& y = 0 := by
  have hAnd : wBits (x &&& y) = wBits x ∩ wBits y := by
    ext i
    simp [wBits]
  have hZero : wBits (0 : BitVec 8) = ∅ := by decide
  rw [Finset.disjoint_iff_inter_eq_empty, ← hAnd, ← hZero, wBits_injective.eq_iff]

def wVertex : (BitVec 8 × BitVec 8) ↪ Vertex :=
  (⟨wBits, wBits_injective⟩ : BitVec 8 ↪ Finset (Fin 8)).prodMap ⟨wBits, wBits_injective⟩

def witness : Finset Vertex :=
  wCodes.toFinset.map wVertex

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma witnessSize : witness.card = 222 := by
  rw [witness, Finset.card_map]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma witnessValidCheck :
    (wCodes.all fun (a, b) => decide ((wBits a).card = 3 ∧ (wBits b).card = 2 ∧ a &&& b = 0)) =
      true := by
  decide +kernel

def clashFree (x y : BitVec 8 × BitVec 8) : Bool :=
  (x == y) || ((! (x.1 == y.1) || ! ((x.2 &&& y.2) == 0)) &&
    (! (x.2 == y.2) || ! ((x.1 &&& y.1) == 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma witnessPairCheck :
    (wCodes.all fun x => wCodes.all fun y => clashFree x y) = true := by
  decide +kernel

lemma witnessIndependent : independent witness := by
  constructor
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    have hc := List.all_eq_true.mp witnessValidCheck x (List.mem_toFinset.mp hx)
    change (wBits x.1).card = 3 ∧ (wBits x.2).card = 2 ∧ Disjoint (wBits x.1) (wBits x.2)
    simpa only [wBits_disjoint, decide_eq_true_eq] using hc
  · intro v hv w hw hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
    have hxy : x ≠ y := fun h => hne (congrArg wVertex h)
    have hh := List.all_eq_true.mp (List.all_eq_true.mp witnessPairCheck x
      (List.mem_toFinset.mp hx)) y (List.mem_toFinset.mp hy)
    have hc : (x.1 ≠ y.1 ∨ x.2 &&& y.2 ≠ 0) ∧ (x.2 ≠ y.2 ∨ x.1 &&& y.1 ≠ 0) := by
      simpa [clashFree, hxy] using hh
    intro h
    change (wBits x.1 = wBits y.1 ∧ Disjoint (wBits x.2) (wBits y.2)) ∨
      (wBits x.2 = wBits y.2 ∧ Disjoint (wBits x.1) (wBits y.1)) at h
    rcases h with h | h
    · exact hc.1.elim (fun hn => hn (wBits_injective h.1)) (fun hn => hn ((wBits_disjoint _ _).mp h.2))
    · exact hc.2.elim (fun hn => hn (wBits_injective h.1)) (fun hn => hn ((wBits_disjoint _ _).mp h.2))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma checkAll (k : Bool) (i : Nat) (hi : i < 64) : checkLeaf k i = true := by
  cases k <;> interval_cases i <;> decide +kernel

end Mo231319

theorem OMA.solution : type_of% @OMA.S_mo_231319.main := by
  refine ⟨⟨Mo231319.witness, Mo231319.witnessIndependent, Mo231319.witnessSize⟩, ?_⟩
  intro n hn
  obtain ⟨S, hS, rfl⟩ := hn
  exact Mo231319.card_bound Mo231319.checkAll hS
