import OMAReductions.R_oeis_a186189_R1

/-!
# Proof of oeis-a186189.R1.H1

Certifies `OMA.R_oeis_a186189_R1.H1` for all `1 ≤ n ≤ 3000`:
1. Proves `kolakoskiPrefix n` has length at least `n + 3`, has entries `≥ 1`, and agrees with
   `kolakoskiPrefix M` on its first `n` entries for every `n ≤ M`.
2. Models `kolakoskiPrefix` via a linear-time two-list queue `runQueue` and proves its exact
   equivalence to `kolakoskiPrefix`.
3. Builds a balanced binary tree `ctTree 3000` caching `countTwos n` for all `0 ≤ n ≤ 3000`, and
   verifies `checkAll_true` in the Lean kernel (`decide +kernel`), deriving `IsLeast` and
   `k = Nat.log 2 n ∨ k = Nat.log 2 n + 1` for every `1 ≤ n ≤ 3000`.
-/

namespace OMA.A186189_H1

open OMA.S_oeis_a186189

private lemma getD_ge_one (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) (i : ℕ) : 1 ≤ l.getD i 1 := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simpa using hl a (by simp)
    | succ j => simpa using ih (fun x hx => hl x (by simp [hx])) j

private lemma kolakoskiPrefix_ge_one (n : ℕ) : ∀ x ∈ kolakoskiPrefix n, 1 ≤ x := by
  induction n with
  | zero =>
    intro x hx
    simp [kolakoskiPrefix] at hx
    omega
  | succ n ih =>
    intro x hx
    dsimp [kolakoskiPrefix] at hx
    rcases List.mem_append.mp hx with h | h
    · exact ih x h
    · have hrep := List.eq_of_mem_replicate h
      split_ifs at hrep <;> omega

private lemma kolakoskiPrefix_length (n : ℕ) : n + 3 ≤ (kolakoskiPrefix n).length := by
  induction n with
  | zero => simp [kolakoskiPrefix]
  | succ n ih =>
    simp only [kolakoskiPrefix, List.length_append, List.length_replicate]
    have hrl : 1 ≤ (kolakoskiPrefix n).getD (n + 2) 1 :=
      getD_ge_one _ (kolakoskiPrefix_ge_one n) (n + 2)
    omega

private lemma kolakoskiPrefix_add (n d : ℕ) :
    ∃ rest : List ℕ, kolakoskiPrefix (n + d) = kolakoskiPrefix n ++ rest := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨rest, hr⟩ := ih
    refine ⟨rest ++ List.replicate ((kolakoskiPrefix (n + d)).getD (n + d + 2) 1)
      (if (n + d) % 2 = 0 then 1 else 2), ?_⟩
    rw [← Nat.add_assoc, kolakoskiPrefix, hr, List.append_assoc]

private lemma countTwos_eq_prefix (n m : ℕ) (hnm : n ≤ m) :
    countTwos n = ((kolakoskiPrefix m).take n).count 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  obtain ⟨rest, hrest⟩ := kolakoskiPrefix_add n d
  rw [countTwos, hrest, List.take_append_of_le_length (by have := kolakoskiPrefix_length n; omega)]

private lemma list_getD_append_len {α : Type*} (a b : List α) (d x : α) :
    (a ++ x :: b).getD a.length d = x := by
  induction a with
  | nil => simp
  | cons h t ih =>
    simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
    exact ih

def stepQueue (n : ℕ) (st : List ℕ × List ℕ × List ℕ) : List ℕ × List ℕ × List ℕ :=
  let (doneRev, front, backRev) := st
  let (rl, rest, back') :=
    match front with
    | rl :: rest => (rl, rest, backRev)
    | [] =>
      match backRev.reverse with
      | rl :: rest => (rl, rest, [])
      | [] => (1, [], [])
  let sym := if n % 2 = 0 then 1 else 2
  (rl :: doneRev, rest, List.replicate rl sym ++ back')

def runQueue : ℕ → List ℕ × List ℕ × List ℕ
  | 0 => ([2, 1], [2], [])
  | n + 1 => stepQueue n (runQueue n)

private lemma runQueue_spec (n : ℕ) :
    (runQueue n).1.length = n + 2 ∧
      (runQueue n).1.reverse ++ (runQueue n).2.1 ++ (runQueue n).2.2.reverse =
        kolakoskiPrefix n := by
  induction n with
  | zero => simp [runQueue, kolakoskiPrefix]
  | succ n ih =>
    rcases ih with ⟨hlen, heq⟩
    dsimp [runQueue, stepQueue]
    cases hf : (runQueue n).2.1 with
    | cons rl rest =>
      have hpre : (runQueue n).1.reverse ++ rl :: (rest ++ (runQueue n).2.2.reverse) =
          kolakoskiPrefix n := by
        simpa [hf, List.append_assoc] using heq
      have hrl : (kolakoskiPrefix n).getD (n + 2) 1 = rl := by
        rw [← hpre, ← hlen, ← List.length_reverse (as := (runQueue n).1)]
        exact list_getD_append_len _ _ 1 rl
      refine ⟨by simp [hlen], ?_⟩
      have hgoal : (rl :: (runQueue n).1).reverse ++ rest ++
          (List.replicate rl (if n % 2 = 0 then 1 else 2) ++ (runQueue n).2.2).reverse =
          ((runQueue n).1.reverse ++ (runQueue n).2.1 ++ (runQueue n).2.2.reverse) ++
            List.replicate rl (if n % 2 = 0 then 1 else 2) := by
        rw [hf]
        simp [List.reverse_replicate]
      rw [hgoal, heq, ← hrl]
      rfl
    | nil =>
      cases hb : (runQueue n).2.2.reverse with
      | nil =>
        have hlen_le : (kolakoskiPrefix n).length = n + 2 := by
          have : (runQueue n).1.reverse = kolakoskiPrefix n := by simpa [hf, hb] using heq
          rw [← this, List.length_reverse, hlen]
        have hge := kolakoskiPrefix_length n
        omega
      | cons rl rest =>
        have hpre : (runQueue n).1.reverse ++ rl :: rest = kolakoskiPrefix n := by
          simpa [hf, hb] using heq
        have hrl : (kolakoskiPrefix n).getD (n + 2) 1 = rl := by
          rw [← hpre, ← hlen, ← List.length_reverse (as := (runQueue n).1)]
          exact list_getD_append_len _ _ 1 rl
        refine ⟨by simp [hlen], ?_⟩
        have hgoal : (rl :: (runQueue n).1).reverse ++ rest ++
            (List.replicate rl (if n % 2 = 0 then 1 else 2) ++ []).reverse =
            ((runQueue n).1.reverse ++ (runQueue n).2.1 ++ (runQueue n).2.2.reverse) ++
              List.replicate rl (if n % 2 = 0 then 1 else 2) := by
          rw [hf, hb]
          simp [List.reverse_replicate]
        rw [hgoal, heq, ← hrl]
        rfl

private lemma kolaPrefix_eq (M : ℕ) :
    ((runQueue M).1.reverse).take M = (kolakoskiPrefix M).take M := by
  have hspec := runQueue_spec M
  have hk : kolakoskiPrefix M =
      (runQueue M).1.reverse ++ ((runQueue M).2.1 ++ (runQueue M).2.2.reverse) := by
    simpa [List.append_assoc] using hspec.2.symm
  rw [hk, List.take_append_of_le_length (by rw [List.length_reverse, hspec.1]; omega)]

def scanTwoCounts : List ℕ → ℕ → List ℕ
  | [], acc => [acc]
  | x :: xs, acc => acc :: scanTwoCounts xs (if x = 2 then acc + 1 else acc)

def prefixTwoCountsAux : List ℕ → ℕ → List ℕ → List ℕ
  | [], acc, revOut => (acc :: revOut).reverse
  | x :: xs, acc, revOut =>
    prefixTwoCountsAux xs (if x = 2 then acc + 1 else acc) (acc :: revOut)

private lemma prefixTwoCountsAux_eq (xs : List ℕ) (acc : ℕ) (revOut : List ℕ) :
    prefixTwoCountsAux xs acc revOut = revOut.reverse ++ scanTwoCounts xs acc := by
  induction xs generalizing acc revOut with
  | nil => simp [prefixTwoCountsAux, scanTwoCounts]
  | cons x xs ih =>
    simp only [prefixTwoCountsAux, scanTwoCounts, ih, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]

private lemma scanTwoCounts_getD (xs : List ℕ) (acc k : ℕ) (hk : k ≤ xs.length) :
    (scanTwoCounts xs acc).getD k 0 = acc + (xs.take k).count 2 := by
  induction xs generalizing acc k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst this
    simp [scanTwoCounts]
  | cons x xs ih =>
    cases k with
    | zero => simp [scanTwoCounts]
    | succ k =>
      simp only [scanTwoCounts, List.getD_cons_succ, List.take_succ_cons, List.count_cons]
      rw [ih _ k (Nat.le_of_succ_le_succ hk)]
      by_cases hx : x = 2
      · simp [hx]
        omega
      · simp [hx]

private lemma scanTwoCounts_length (xs : List ℕ) (acc : ℕ) :
    (scanTwoCounts xs acc).length = xs.length + 1 := by
  induction xs generalizing acc with
  | nil => simp [scanTwoCounts]
  | cons x xs ih => simp [scanTwoCounts, ih]

inductive BTree where
  | empty
  | leaf (v : ℕ)
  | node (szL : ℕ) (l r : BTree)

def BTree.toList : BTree → List ℕ
  | .empty => []
  | .leaf v => [v]
  | .node _ l r => l.toList ++ r.toList

def BTree.Valid : BTree → Prop
  | .empty => True
  | .leaf _ => True
  | .node szL l r => szL = l.toList.length ∧ l.Valid ∧ r.Valid

def BTree.getD : BTree → ℕ → ℕ
  | .empty, _ => 0
  | .leaf v, i => if i = 0 then v else 0
  | .node szL l r, i => if i < szL then l.getD i else r.getD (i - szL)

private lemma BTree.getD_eq (t : BTree) (hv : t.Valid) (i : ℕ) :
    t.getD i = t.toList.getD i 0 := by
  induction t generalizing i with
  | empty => simp [BTree.getD, BTree.toList]
  | leaf v =>
    cases i with
    | zero => simp [BTree.getD, BTree.toList]
    | succ k => simp [BTree.getD, BTree.toList]
  | node szL l r ihl ihr =>
    rcases hv with ⟨hsz, hl, hr⟩
    simp only [BTree.getD, BTree.toList]
    split_ifs with hi
    · rw [ihl hl i, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have hi' : i < l.toList.length := hsz ▸ hi
      rw [List.getElem?_append_left hi']
    · rw [ihr hr (i - szL), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have hi' : l.toList.length ≤ i := hsz ▸ Nat.le_of_not_lt hi
      rw [List.getElem?_append_right hi', hsz]

def mergePairs : List BTree → List BTree
  | [] => []
  | [t] => [t]
  | l :: r :: ts => BTree.node l.toList.length l r :: mergePairs ts

private lemma mergePairs_length (ts : List BTree) :
    (mergePairs ts).length ≤ (ts.length + 1) / 2 := by
  match ts with
  | [] => simp [mergePairs]
  | [t] => simp [mergePairs]
  | l :: r :: rest =>
    have := mergePairs_length rest
    simp only [mergePairs, List.length_cons]
    omega

private lemma mergePairs_flat (ts : List BTree) :
    (mergePairs ts).flatMap BTree.toList = ts.flatMap BTree.toList := by
  match ts with
  | [] => rfl
  | [t] => simp [mergePairs]
  | l :: r :: rest =>
    simp only [mergePairs, List.flatMap_cons, BTree.toList, List.append_assoc, mergePairs_flat rest]

private lemma mergePairs_valid (ts : List BTree) (hv : ∀ t ∈ ts, t.Valid) :
    ∀ t ∈ mergePairs ts, t.Valid := by
  match ts with
  | [] => simp [mergePairs]
  | [t] => simpa [mergePairs] using hv
  | l :: r :: rest =>
    intro t ht
    simp only [mergePairs, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨rfl, hv l (by simp), hv r (by simp)⟩
    · exact mergePairs_valid rest (fun x hx => hv x (by simp [hx])) t ht

private lemma flatMap_leaf (xs : List ℕ) :
    (xs.map BTree.leaf).flatMap BTree.toList = xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, BTree.toList, List.singleton_append]
    exact congrArg (x :: ·) ih

def foldTreeAux : ℕ → List BTree → BTree
  | _, [] => .empty
  | _, [t] => t
  | 0, t :: _ => t
  | fuel + 1, ts => foldTreeAux fuel (mergePairs ts)

def buildTree (xs : List ℕ) : BTree :=
  foldTreeAux 14 (xs.map BTree.leaf)

private lemma buildTree_getD (xs : List ℕ) (hlen : xs.length ≤ 16384) (i : ℕ) :
    (buildTree xs).getD i = xs.getD i 0 := by
  have hfold : ∀ fuel ts, (∀ t ∈ ts, t.Valid) → ts.length ≤ 2 ^ fuel →
      (foldTreeAux fuel ts).Valid ∧ (foldTreeAux fuel ts).toList = ts.flatMap BTree.toList := by
    intro fuel
    induction fuel with
    | zero =>
      intro ts hv hl
      match ts with
      | [] => exact ⟨trivial, rfl⟩
      | [t] => exact ⟨hv t (by simp), by simp [foldTreeAux]⟩
      | _ :: _ :: _ => simp at hl
    | succ fuel ih =>
      intro ts hv hl
      match ts with
      | [] => exact ⟨trivial, rfl⟩
      | [t] => exact ⟨hv t (by simp), by simp [foldTreeAux]⟩
      | a :: b :: rest =>
        have hl' : (mergePairs (a :: b :: rest)).length ≤ 2 ^ fuel := by
          have := mergePairs_length (a :: b :: rest)
          rw [pow_succ'] at hl
          omega
        have hv' := mergePairs_valid (a :: b :: rest) hv
        have ⟨hvres, hflat⟩ := ih (mergePairs (a :: b :: rest)) hv' hl'
        exact ⟨hvres, hflat.trans (mergePairs_flat _)⟩
  have hv0 : ∀ t ∈ xs.map BTree.leaf, t.Valid := by
    intro t ht
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
    trivial
  have hl0 : (xs.map BTree.leaf).length ≤ 2 ^ 14 := by
    rw [List.length_map]
    omega
  obtain ⟨hv, hflat⟩ := hfold 14 (xs.map BTree.leaf) hv0 hl0
  rw [buildTree, BTree.getD_eq _ hv i, hflat, flatMap_leaf]

def findStopAux (t : BTree) (fuel step cur : ℕ) : Option ℕ :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let nxt := t.getD cur
    if nxt ≤ 1 then some step
    else findStopAux t fuel (step + 1) nxt

def checkOne (t : BTree) (n : ℕ) : Bool :=
  match findStopAux t 14 1 n with
  | none => false
  | some k => decide (1 ≤ k ∧ 2 ^ (k - 1) ≤ n ∧ n < 2 ^ (k + 1))

def checkTree (t : BTree) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else checkOne t lo
  | fuel + 1, lo, len =>
    if len ≤ 1 then
      if len = 0 then true else checkOne t lo
    else
      let h := len / 2
      checkTree t fuel lo h && checkTree t fuel (lo + h) (len - h)

private lemma checkTree_sound (t : BTree) (fuel lo len x : ℕ)
    (hlen : len ≤ 2 ^ fuel)
    (hchk : checkTree t fuel lo len = true) (hlo : lo ≤ x) (hhi : x < lo + len) :
    checkOne t x = true := by
  induction fuel generalizing lo len with
  | zero =>
    have h1 : len = 1 := by simp at hlen; omega
    subst h1
    have hx : x = lo := by omega
    subst hx
    simpa [checkTree] using hchk
  | succ fuel ih =>
    dsimp only [checkTree] at hchk
    split_ifs at hchk with hle hzero
    · omega
    · have h1 : len = 1 := by omega
      have hx : x = lo := by omega
      subst hx
      exact hchk
    · rw [Bool.and_eq_true] at hchk
      let h := len / 2
      have h2pow : len ≤ 2 * 2 ^ fuel := by rwa [pow_succ'] at hlen
      by_cases hx : x < lo + h
      · exact ih lo h (by omega) hchk.1 hlo hx
      · exact ih (lo + h) (len - h) (by omega) hchk.2 (by omega) (by omega)

def ctTree (M : ℕ) : BTree :=
  let kola := ((runQueue M).1.reverse).take M
  buildTree (prefixTwoCountsAux kola 0 [])

def ctTree3000 : BTree := ctTree 3000

set_option maxRecDepth 16384 in
private lemma checkAll_true : checkTree ctTree3000 14 1 3000 = true := by
  decide +kernel

private lemma countTwos_le (n : ℕ) : countTwos n ≤ n := by
  rw [countTwos]
  exact le_trans (List.count_le_length) (List.length_take_le _ _)

private lemma ctTree_getD_eq (M : ℕ) (hM : M ≤ 16383) (n : ℕ) (hn : n ≤ M) :
    (ctTree M).getD n = countTwos n := by
  have hk_len : (((runQueue M).1.reverse).take M).length = M := by
    have hspec := runQueue_spec M
    rw [List.length_take, List.length_reverse, hspec.1]
    omega
  dsimp [ctTree]
  rw [buildTree_getD]
  · rw [prefixTwoCountsAux_eq, List.reverse_nil, List.nil_append, scanTwoCounts_getD]
    · simp only [Nat.zero_add, kolaPrefix_eq, List.take_take, Nat.min_eq_left hn]
      exact (countTwos_eq_prefix n M hn).symm
    · rw [hk_len]
      exact hn
  · rw [prefixTwoCountsAux_eq, List.reverse_nil, List.nil_append, scanTwoCounts_length, hk_len]
    omega

private lemma ctTree3000_getD_eq (n : ℕ) (hn : n ≤ 3000) :
    ctTree3000.getD n = countTwos n :=
  ctTree_getD_eq 3000 (by omega) n hn

private lemma findStopAux_sound (t : BTree)
    (ht : ∀ m ≤ 3000, t.getD m = countTwos m)
    (fuel step cur k : ℕ) (hcur : cur ≤ 3000)
    (hres : findStopAux t fuel step cur = some k) :
    (∀ j : ℕ, j < k - step → (countTwos^[j + 1]) cur > 1) ∧
      (countTwos^[k - step + 1]) cur ≤ 1 ∧
      step ≤ k := by
  induction fuel generalizing step cur with
  | zero => simp [findStopAux] at hres
  | succ fuel ih =>
    dsimp [findStopAux] at hres
    split_ifs at hres with hle
    · injection hres with hsk
      subst hsk
      refine ⟨fun j hj => by omega, ?_, le_rfl⟩
      simpa [ht cur hcur] using hle
    · have hlt : 1 < countTwos cur := by rw [← ht cur hcur]; omega
      have hnxt_le : countTwos cur ≤ 3000 := le_trans (countTwos_le cur) hcur
      have ⟨hprev, hdone, hstep⟩ := ih (step + 1) (t.getD cur) (by rwa [ht cur hcur]) hres
      rw [ht cur hcur] at hprev hdone
      refine ⟨?_, ?_, by omega⟩
      · intro j hj
        cases j with
        | zero => simpa using hlt
        | succ j =>
          rw [Function.iterate_succ_apply]
          exact hprev j (by omega)
      · have heq : k - step + 1 = (k - (step + 1) + 1) + 1 := by omega
        rw [heq, Function.iterate_succ_apply]
        exact hdone

theorem main_proof : OMA.R_oeis_a186189_R1.H1 := by
  intro n hn0 hn3000
  have hchk := checkTree_sound ctTree3000 14 1 3000 n (by omega) checkAll_true hn0 (by omega)
  dsimp [checkOne] at hchk
  cases hfind : findStopAux ctTree3000 14 1 n with
  | none => simp [hfind] at hchk
  | some k =>
    simp only [hfind, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hk1, hpow_lo, hpow_hi⟩
    have ⟨hprev, hdone, _⟩ :=
      findStopAux_sound ctTree3000 ctTree3000_getD_eq 14 1 n k hn3000 hfind
    have hdone' : (countTwos^[k]) n ≤ 1 := by simpa [show k - 1 + 1 = k by omega] using hdone
    refine ⟨k, ⟨⟨hk1, hdone'⟩, ?_⟩, ?_⟩
    · intro j ⟨hj0, hjle⟩
      by_contra hlt
      have hlt' : j < k := Nat.lt_of_not_le hlt
      have hgt := hprev (j - 1) (by omega)
      have hj1 : j - 1 + 1 = j := by omega
      rw [hj1] at hgt
      omega
    · by_cases hmid : 2 ^ k ≤ n
      · left
        exact ((Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨hmid, hpow_hi⟩).symm
      · right
        have hlt_pow : n < 2 ^ k := Nat.lt_of_not_le hmid
        have hlog : Nat.log 2 n = k - 1 :=
          (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨hpow_lo, by
            simpa [show k - 1 + 1 = k by omega] using hlt_pow⟩
        omega

end OMA.A186189_H1

theorem OMA.solution : OMA.R_oeis_a186189_R1.H1 :=
  OMA.A186189_H1.main_proof
