import OMAStatements.S_oeis_a377903

/-!
A377903. Separate the self-referential decimal rule from the record
problem. After eleven terms, a queue suffices. Read a complete sum
from the queue before appending any new digits. In each eligible
digit-sum class only the least unused number need be considered.
The repunit with as many ones as the value of the queue bounds
the search and prevents any lookahead into the proposed term.
-/
namespace OMA.R_oeis_a377903_R1
open OMA.S_oeis_a377903

private lemma nextTerm (n x : ℕ) (xs : List ℕ) (e : firstTerms n = xs)
    (ok : canAppend xs x = true)
    (sm : (List.range x).any (canAppend xs) = false) :
    firstTerms (n+1) = xs ++ [x] := by
  rw [firstTerms,e]
  have h : x ∈ {y | canAppend xs y = true} := ok
  have a := Nat.sInf_le h
  have b := Nat.sInf_mem (Set.nonempty_of_mem h)
  have c : sInf {y | canAppend xs y = true} = x := by
    by_contra ne
    have d := List.any_eq_true.mpr ⟨_,List.mem_range.mpr (lt_of_le_of_ne a ne),b⟩
    rw [sm] at d
    contradiction
  rw [c]

private lemma seed : firstTerms 11 = [1,2,3,4,5,6,7,8,9,109,18] := by
  have h0 : firstTerms 0 = [] := rfl
  have h1 := nextTerm 0 1 _ h0 (by decide +kernel) (by decide +kernel)
  have h2 := nextTerm 1 2 _ h1 (by decide +kernel) (by decide +kernel)
  have h3 := nextTerm 2 3 _ h2 (by decide +kernel) (by decide +kernel)
  have h4 := nextTerm 3 4 _ h3 (by decide +kernel) (by decide +kernel)
  have h5 := nextTerm 4 5 _ h4 (by decide +kernel) (by decide +kernel)
  have h6 := nextTerm 5 6 _ h5 (by decide +kernel) (by decide +kernel)
  have h7 := nextTerm 6 7 _ h6 (by decide +kernel) (by decide +kernel)
  have h8 := nextTerm 7 8 _ h7 (by decide +kernel) (by decide +kernel)
  have h9 := nextTerm 8 9 _ h8 (by decide +kernel) (by decide +kernel)
  have h10 := nextTerm 9 109 _ h9 (by decide +kernel) (by decide +kernel)
  have h11 := nextTerm 10 18 _ h10 (by decide +kernel) (by decide +kernel)
  exact h11

def H1 : Prop :=
  let ds := fun x => (decimal x).sum
  let good := fun (xs p : List ℕ) =>
    xs.flatMap decimal = xs.flatMap (fun x => decimal (ds x)) ++ p ∧
    2 ≤ p.length ∧ p.head? ≠ some 0 ∧ (∀ d ∈ p, d < 10) ∧
    ∀ y ∈ xs, (decimal y).length < 10^(p.length-1)
  let eligible := fun (xs p : List ℕ) (x : ℕ) =>
    0 < x ∧ x ∉ xs ∧ (∃ r, p = decimal (ds x) ++ r ∧ r.head? ≠ some 0) ∧
    ∀ y : ℕ, 0 < y → y < x → ds y = ds x → y ∈ xs
  ∀ xs p, good xs p →
    let x := sInf {y | canAppend xs y = true}
    IsLeast {y | eligible xs p y} x ∧
    (decimal x).length ≤ Nat.ofDigits 10 p.reverse ∧
    good (xs ++ [x]) (p.drop (decimal (ds x)).length ++ decimal x)

def H2 : Prop :=
  let ds := fun x => (decimal x).sum
  let eligible := fun (xs p : List ℕ) (x : ℕ) =>
    0 < x ∧ x ∉ xs ∧ (∃ r, p = decimal (ds x) ++ r ∧ r.head? ≠ some 0) ∧
    ∀ y : ℕ, 0 < y → y < x → ds y = ds x → y ∈ xs
  ∀ a : ℕ → List ℕ, (∀ n ≤ 11, a n = firstTerms n) →
    (∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (ds y)) ++ p ∧
      IsLeast {y | eligible (a n) p y} x ∧ a (n+1) = a n ++ [x]) →
    let value := fun i => (a i).getLastD 0
    let record := fun i => 0 < i ∧ ∀ j, 0 < j → j < i → value j < value i
    ∀ n : ℕ, 11 ≤ n → ∃ i : ℕ, record i ∧
      {j : ℕ | j ≤ i ∧ record j}.ncard = n ∧ value i = spike (n-9)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377903.main := by
  intro step records
  let ds := fun x => (decimal x).sum
  let good := fun (xs p : List ℕ) =>
    xs.flatMap decimal = xs.flatMap (fun x => decimal (ds x)) ++ p ∧
    2 ≤ p.length ∧ p.head? ≠ some 0 ∧ (∀ d ∈ p, d < 10) ∧
    ∀ y ∈ xs, (decimal y).length < 10^(p.length-1)
  have inv (n : ℕ) (hn : 11 ≤ n) : ∃ p, good (firstTerms n) p := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [seed]
      refine ⟨[1,8],?_⟩
      unfold good ds
      decide +kernel
    | succ n _ ih =>
      obtain ⟨p,hp⟩ := ih
      rw [firstTerms]
      exact ⟨_,(step _ p hp).2.2⟩
  apply records firstTerms (fun _ _ => rfl)
  intro n hn
  obtain ⟨p,hp⟩ := inv n hn
  exact ⟨p,_,hp.1,(step _ p hp).1,firstTerms.eq_2 n⟩

end OMA.R_oeis_a377903_R1
