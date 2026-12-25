import OMAReductions.R_oeis_a358151_R2
import Mathlib

-- Reduction oeis-a358151.R2.H2.R1 of step oeis-a358151.R2.H2
-- Credit: @a458312
-- Source: https://oeis.org/A358151
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/356781

namespace OMA.R_oeis_a358151_R2_H2_R1

open OMA.S_oeis_a358151

/-!
A sufficient sparse gap condition for coverage in finite optimal tables.

With w=2k+1 and n=w², the first new value A=t[n] can be changed to z
unless z=A+t[q]-t[p] in one of two families:
 (i) p=n+3j, 0≤3j<w and q<n;
 (ii) when 3 divides w, p=n+w and q=p+3j, 0<3j≤w.
This uses 3-periodicity of increments along a new side and an injective
completion fixing the first new site. There are at most B comparisons.
Consequently priority(A)-1≤B, and the nontrivial pairs separated by
more than B cannot exclude a label earlier than A. This is the geometric
step H1. The comparisons with p=n are deliberately omitted in spaced.

H2 asks only for many separated rings. It makes no reference to which
small integers have appeared. The spacing condition is sufficient, not
asserted necessary. It holds numerically for k=16 through 352, which
does not establish the needed unboundedness.

The proof below uses counting on one finite table. A missing z would
put the priorities at all these first sites in the same short interval.
-/

/-- A separated ring in an optimal table starts with the earliest unused label. -/
def H1 : Prop := ∀ r : ℕ,
  let read : (Fin ((2*r+3)^2) → ℤ) → ℕ → ℤ :=
    fun t i => if h : i < (2*r+3)^2 then t ⟨i,h⟩ else 0
  let ok : (Fin ((2*r+3)^2) → ℤ) → Prop := fun t =>
    Function.Injective t ∧ ∀ i < (2*r+1)^2, read t i =
      ∑ j ∈ (Finset.range ((2*r+3)^2)).filter (fun j =>
        spiralCell j ≠ spiralCell i ∧
        |(spiralCell j).1 - (spiralCell i).1| ≤ 1 ∧
        |(spiralCell j).2 - (spiralCell i).2| ≤ 1), read t j
  let best := fun t => ∀ u, ok u → ∀ n < (2*r+1)^2, (∀ i < n, read t i = read u i) →
    priority (read t n) ≤ priority (read u n)
  let spaced := fun (t : Fin ((2*r+3)^2) → ℤ) (k : ℕ) =>
    let w := 2*k+1
    let n := w^2
    let B : ℤ := (((w+2)/3)*(n + if w%3=0 then 1 else 0) : ℕ)
    (∀ j : ℕ, 0<j → 3*j<w → ∀ i<n, B < |read t (n+3*j)-read t i|) ∧
    (w%3=0 → ∀ j : ℕ, 0<j → 3*j≤w → B < |read t (n+w)-read t (n+w+3*j)|)
  ∀ t, ok t → best t → ∀ k < r, spaced t k →
    ∀ z : ℤ, priority z < priority (read t ((2*k+1)^2)) →
      ∃ i < (2*k+1)^2, read t i = z

/-- Arbitrarily many rings passing the finite difference test. -/
def H2 : Prop := ∀ M : ℕ, ∃ r : ℕ, M ≤ r ∧
  let read : (Fin ((2*r+3)^2) → ℤ) → ℕ → ℤ :=
    fun t i => if h : i < (2*r+3)^2 then t ⟨i,h⟩ else 0
  let ok : (Fin ((2*r+3)^2) → ℤ) → Prop := fun t =>
    Function.Injective t ∧ ∀ i < (2*r+1)^2, read t i =
      ∑ j ∈ (Finset.range ((2*r+3)^2)).filter (fun j =>
        spiralCell j ≠ spiralCell i ∧
        |(spiralCell j).1 - (spiralCell i).1| ≤ 1 ∧
        |(spiralCell j).2 - (spiralCell i).2| ≤ 1), read t j
  let best := fun t => ∀ u, ok u → ∀ n < (2*r+1)^2, (∀ i < n, read t i = read u i) →
    priority (read t n) ≤ priority (read u n)
  let spaced := fun (t : Fin ((2*r+3)^2) → ℤ) (k : ℕ) =>
    let w := 2*k+1
    let n := w^2
    let B : ℤ := (((w+2)/3)*(n + if w%3=0 then 1 else 0) : ℕ)
    (∀ j : ℕ, 0<j → 3*j<w → ∀ i<n, B < |read t (n+3*j)-read t i|) ∧
    (w%3=0 → ∀ j : ℕ, 0<j → 3*j≤w → B < |read t (n+w)-read t (n+w+3*j)|)
  ∃ t, ok t ∧ best t ∧ ∃ S : Finset ℕ, M < S.card ∧
    ∀ k ∈ S, k < r ∧ spaced t k

theorem main : H1 → H2 → OMA.R_oeis_a358151_R2.H2 := by
  intro consequence many b
  obtain ⟨r,hr,t,ht,best,S,large,good⟩ := many (2*b+2)
  refine ⟨r,by omega,t,ht,?_,best⟩
  intro z hz
  let read (i : ℕ) := if h : i < (2*r+3)^2 then t ⟨i,h⟩ else 0
  let idx (k : ℕ) := (2*k+1)^2
  let rank (k : ℕ) := priority (read (idx k))
  have size (k : ℕ) (h : k ∈ S) : idx k < (2*r+1)^2 := by
    have := (good k h).1
    unfold idx
    nlinarith
  by_contra miss
  have early (k : ℕ) (h : k ∈ S) : rank k ≤ priority z := by
    by_contra! lower
    obtain ⟨i,hi,e⟩ := consequence r t ht best k (good k h).1 (good k h).2 z lower
    exact miss ⟨i,hi.trans (size k h),e⟩
  have small : S.image rank ⊆ Finset.range (2*b+2) := by
    intro x h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_range.mpr
    apply (early k hk).trans_lt
    unfold priority
    split_ifs <;> omega
  have distinct : Set.InjOn rank S := by
    intro i hi j hj eq
    have a : read (idx i) = read (idx j) := OMA.R_oeis_a358151_R2.priority_inj eq
    have pad : (2*r+1)^2 ≤ (2*r+3)^2 := Nat.pow_le_pow_left (by omega) 2
    simp only [read,dif_pos ((size i hi).trans_le pad),dif_pos ((size j hj).trans_le pad)] at a
    have e : idx i = idx j := congrArg Fin.val (ht.1 a)
    unfold idx at e
    rcases lt_trichotomy i j with l|u|g
    · nlinarith
    · exact u
    · nlinarith
  have upper := Finset.card_le_card small
  rw [Finset.card_image_of_injOn distinct,Finset.card_range] at upper
  exact large.not_ge upper

end OMA.R_oeis_a358151_R2_H2_R1
