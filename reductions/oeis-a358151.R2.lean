import OMAStatements.S_oeis_a358151
import Mathlib

-- Reduction oeis-a358151.R2
-- Credit: @a458312
-- Source: https://oeis.org/A358151
-- Source: https://oeis.org/A358151/a358151_2.txt

namespace OMA.R_oeis_a358151_R2
open OMA.S_oeis_a358151

/-!
A one-ring extension test for the eight-neighbor spiral.

A table has (2r+3)² pairwise distinct entries. Impose the sum equation
at all (2r+1)² interior sites. No edge equations are imposed. The entire
outside ring may change in a completion.

H1 is the exact projection theorem for these finite tables. The hard
direction is sufficiency. A possible proof uses the corner recurrence
to complete the equation without injectivity, and perturbations zero on
one half-plane to separate pairs beyond the padding.

H2 concerns finite integer arrays only. For each k find a radius where
a lexicographically minimal interior already contains [-k,k]. At fixed
k and r the test is a finite integer linear arithmetic sentence.

The proof takes compatible finite optima to a limit. Conversely,
given H1 the original conjecture implies H2. Thus no quantitative
hypothesis about the speed of coverage or the size of the entries is
needed. The distinct existence / coverage split in PR 226060 is not a
dependency of this reduction.
-/

/-- A single extra ring suffices to decide extendibility of the interior. -/
def H1 : Prop := ∀ r : ℕ,
  let read : (Fin ((2*r+3)^2) → ℤ) → ℕ → ℤ :=
    fun t i => if h : i < (2*r+3)^2 then t ⟨i,h⟩ else 0
  let ok : (Fin ((2*r+3)^2) → ℤ) → Prop := fun t =>
    Function.Injective t ∧ ∀ i < (2*r+1)^2, read t i =
      ∑ j ∈ (Finset.range ((2*r+3)^2)).filter (fun j =>
        spiralCell j ≠ spiralCell i ∧
        |(spiralCell j).1 - (spiralCell i).1| ≤ 1 ∧
        |(spiralCell j).2 - (spiralCell i).2| ≤ 1), read t j
  (∀ b : ℕ → ℤ, IsSumSpiral b → ok (fun i => b i.val)) ∧
  ∀ t, ok t → ∃ b : ℕ → ℤ, IsSumSpiral b ∧ ∀ i < (2*r+1)^2, b i = read t i

/-- Finite optimization. Minimize only the interior, leaving the padding free. -/
def H2 : Prop := ∀ k : ℕ, ∃ r : ℕ, k ≤ r ∧
  let read : (Fin ((2*r+3)^2) → ℤ) → ℕ → ℤ :=
    fun t i => if h : i < (2*r+3)^2 then t ⟨i,h⟩ else 0
  let ok : (Fin ((2*r+3)^2) → ℤ) → Prop := fun t =>
    Function.Injective t ∧ ∀ i < (2*r+1)^2, read t i =
      ∑ j ∈ (Finset.range ((2*r+3)^2)).filter (fun j =>
        spiralCell j ≠ spiralCell i ∧
        |(spiralCell j).1 - (spiralCell i).1| ≤ 1 ∧
        |(spiralCell j).2 - (spiralCell i).2| ≤ 1), read t j
  ∃ t, ok t ∧
    (∀ z : ℤ, z.natAbs ≤ k → ∃ i < (2*r+1)^2, read t i = z) ∧
    ∀ u, ok u → ∀ n < (2*r+1)^2, (∀ i < n, read t i = read u i) →
      priority (read t n) ≤ priority (read u n)

lemma read_back (r : ℕ) (b : ℕ → ℤ) (i : ℕ) (hi : i < (2*r+1)^2) :
    (if h : i < (2*r+3)^2 then (fun j : Fin ((2*r+3)^2) => b j.val) ⟨i,h⟩ else 0) = b i := by
  rw [dif_pos (hi.trans_le (Nat.pow_le_pow_left (by omega) 2) : i < (2*r+3)^2)]

lemma priority_inj : Function.Injective priority := by
  intro x y he
  unfold priority at he
  split_ifs at he <;> omega

/-- The extension lemma makes the finite assertion necessary as well. -/
theorem finite_of_onto (h : H1) (a : ℕ → ℤ) (ha : IsSumSpiral a)
    (best : ∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
      (∀ i < n, a i = b i) → priority (a n) ≤ priority (b n))
    (onto : ∀ z : ℤ, z ∈ Set.range a) : H2 := by
  choose pos hpos using onto
  intro k
  let I := Finset.Icc (-(k : ℤ)) (k : ℤ)
  let r := k + I.sup pos
  obtain ⟨toT, fromT⟩ := h r
  refine ⟨r, Nat.le_add_right _ _, fun i => a i.val, toT _ ha, ?_, ?_⟩
  · intro z hz
    have mem : z ∈ I := Finset.mem_Icc.mpr (by omega)
    have hle : pos z ≤ I.sup pos := Finset.le_sup mem
    have hi : pos z < (2*r+1)^2 := by dsimp [r]; nlinarith
    exact ⟨pos z, hi, (read_back r a _ hi).trans (hpos z)⟩
  · intro u hu n hn he
    obtain ⟨b, hb, eb⟩ := fromT u hu
    rw [← eb n hn]
    refine (congrArg priority (read_back r a n hn)).le.trans ?_
    exact best b hb n fun i hi =>
      ((read_back r a i (hi.trans hn)).symm.trans (he i hi)).trans (eb i (hi.trans hn)).symm

lemma optima (h : H1) (t : H2) (k : ℕ) :
    ∃ (m : ℕ) (u : ℕ → ℤ), k < m ∧ IsSumSpiral u ∧
      (∀ z : ℤ, z.natAbs ≤ k → ∃ i < m, u i = z) ∧
      ∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n < m, (∀ i < n, u i = b i) →
        priority (u n) ≤ priority (b n) := by
  obtain ⟨r, hr, v, hv, hc, hm⟩ := t k
  obtain ⟨toT, fromT⟩ := h r
  obtain ⟨u, hu, he⟩ := fromT v hv
  refine ⟨(2*r+1)^2, u, by nlinarith, hu, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, e⟩ := hc z hz
    exact ⟨i, hi, (he i hi).trans e⟩
  · intro b hb n hn e
    rw [he n hn, ← read_back r b n hn]
    exact hm _ (toT _ hb) n hn fun i hi =>
      ((he i (hi.trans hn)).symm.trans (e i hi)).trans (read_back r b i (hi.trans hn)).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358151.main := by
  intro h t
  choose m u hm hu hc best using optima h t
  have agree (k l i : ℕ) (hk : i < m k) (hl : i < m l) : u k i = u l i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have p (j : ℕ) (hj : j < i) := ih j hj (hj.trans hk) (hj.trans hl)
      exact priority_inj (le_antisymm (best k _ (hu l) i hk p)
        (best l _ (hu k) i hl fun j hj => (p j hj).symm))
  let a : ℕ → ℤ := fun i => u i i
  have same (k i : ℕ) (hi : i < m k) : a i = u k i := agree i k i (hm i) hi
  refine ⟨a, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j e
    rw [same (i+j) i (by have := hm (i+j); omega),
        same (i+j) j (by have := hm (i+j); omega)] at e
    exact (hu _).1 e
  · intro i
    obtain ⟨s, hs, _⟩ := (hu i).2 i
    let k := i + s.sup id
    obtain ⟨v, hv, ev⟩ := (hu k).2 i
    have es : s = v := Finset.ext fun j => (hs j).trans (hv j).symm
    subst v
    refine ⟨s, hs, ?_⟩
    rw [same k i (lt_of_le_of_lt (Nat.le_add_right _ _) (hm k)), ev]
    refine Finset.sum_congr rfl fun j hj => (same k j ?_).symm
    exact lt_of_le_of_lt (le_trans (Finset.le_sup (f := id) hj) (Nat.le_add_left _ _)) (hm k)
  · intro b hb n e
    exact best n b hb n (hm n) fun i hi => (same n i (hi.trans (hm n))).symm.trans (e i hi)
  · intro z
    obtain ⟨i, hi, hz⟩ := hc z.natAbs z le_rfl
    exact ⟨i, (same _ i hi).trans hz⟩

end OMA.R_oeis_a358151_R2
