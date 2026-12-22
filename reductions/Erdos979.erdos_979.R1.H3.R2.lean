import OMAReductions.R_Erdos979_erdos_979_R1
import Mathlib

/-!
# Waring-family / Green–Tao–Ziegler reduction of the `k ≥ 4` core

`OMA.R_Erdos979_erdos_979_R1.H3` asks that for every `k ≥ 4` the number of representations of an
integer as a sum of `k` prime `k`-th powers be unbounded along a sequence.

We isolate the two inputs of the Waring-family route to this statement.

* `UnboundedWaringFamily`: for every `k ≥ 4` and every `r` there is a binary form `Q` with `r`
  equal-coefficient decompositions `Q = ∑_{i=1}^k L_{j,i}^k` into integral linear forms that are
  pairwise non-proportional, locally admissible modulo every prime, and positive on a chamber.
  This is a purely algebraic statement about binary forms.
* `GTZPrimeValues`: the Green–Tao–Ziegler consequence that for every such `r`-fold family and every
  `N` there is an integral point `(x,y)` in the positive chamber with `Q(x,y) ≥ N`, all `rk` linear
  forms prime, and the `r` resulting multisets of `k` primes pairwise distinct (collisions happen
  only on finitely many lines and are avoided by the prime tuple theorem).

The proof below then extracts, for every `M,N`, a finset of `M` distinct elements of
`solutionSet n k` with `n ≥ N`, and closes the `limsup` by the standard `ℕ∞` argument.

This development closely extends the binary-Waring/Green–Tao–Ziegler strategy of Yukai Wang and Xu Zhang, *Many Representations as Sums of Three Prime Cubes*, arXiv:2608.19262, §6, generalizing it to all `k ≥ 4` and arbitrarily many decompositions.

Reduction Erdos979.erdos_979.R1.H3.R2 of step Erdos979.erdos_979.R1.H3. Credit: @MBimrose.
-/

namespace OMA.R_Erdos979_erdos_979_R1_H3_R2

open Erdos979

/-- Evaluation of an integral linear form `a x + b y`. -/
private def lin (L : ℤ × ℤ) (x y : ℤ) : ℤ := L.1 * x + L.2 * y

/-- Determinant of two coefficient vectors. -/
private def det2 (L M : ℤ × ℤ) : ℤ := L.1 * M.2 - L.2 * M.1

/-- Pairwise non-proportionality of all forms in an `r × k` family. -/
private def PairwiseNonProp {k r : ℕ} (forms : Fin r → Fin k → ℤ × ℤ) : Prop :=
  ∀ (j : Fin r) (i : Fin k) (j' : Fin r) (i' : Fin k),
    (j ≠ j' ∨ i ≠ i') → det2 (forms j i) (forms j' i') ≠ 0

/-- Local admissibility: modulo every prime `p` there is a point where no form vanishes. -/
private def LocallyAdmissible {k r : ℕ} (forms : Fin r → Fin k → ℤ × ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ x y : ZMod p,
    ∀ (j : Fin r) (i : Fin k),
      (forms j i).1 * x + (forms j i).2 * y ≠ 0

/-- Positivity on a common chamber (an integral point where all forms are positive). -/
private def PosChamber {k r : ℕ} (forms : Fin r → Fin k → ℤ × ℤ) : Prop :=
  ∃ x0 y0 : ℤ, ∀ (j : Fin r) (i : Fin k), 0 < lin (forms j i) x0 y0

/-- An `r`-fold equal-coefficient Waring family of binary `k`-ic forms over `ℤ`. -/
private structure WaringFamily (k r : ℕ) where
  Q : ℤ → ℤ → ℤ
  forms : Fin r → Fin k → ℤ × ℤ
  decomp : ∀ (j : Fin r) (x y : ℤ), Q x y = ∑ i : Fin k, (lin (forms j i) x y) ^ k
  nonprop : PairwiseNonProp forms
  admissible : LocallyAdmissible forms
  positive : PosChamber forms

/-- The `j`-th multiset of prime values of a family at a point `(x,y)`. -/
private def primeMultiset {k r : ℕ} (F : WaringFamily k r) (x y : ℤ) (j : Fin r) : Multiset ℕ :=
  Finset.univ.val.map (fun i : Fin k => (lin (F.forms j i) x y).toNat)

/-- The algebraic input: arbitrarily large admissible Waring families exist in every degree `k ≥ 4`. -/
def H1 : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ r : ℕ, 0 < r → Nonempty (WaringFamily k r)

/-- The prime-value input (Green–Tao–Ziegler): every admissible family attains prime values
cofinally, with pairwise distinct prime multisets. -/
def H2 : Prop :=
  ∀ (k r N : ℕ), 4 ≤ k → 0 < r → ∀ F : WaringFamily k r,
    ∃ x y : ℤ,
      N ≤ F.Q x y ∧
      (∀ (j : Fin r) (i : Fin k), Nat.Prime (lin (F.forms j i) x y).toNat) ∧
      Function.Injective (fun j : Fin r => primeMultiset F x y j)

theorem main : H1 → H2 → OMA.R_Erdos979_erdos_979_R1.H3 := by
  intro hW hGTZ k hk
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  refine iInf_eq_top.mpr (fun N => ?_)
  have key : ∀ M : ℕ, (M : ℕ∞) ≤ ⨆ i ≥ N, (solutionSet i k).encard := by
    intro M
    by_cases hM : M = 0
    · subst M
      simp
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
      obtain ⟨F⟩ := hW k hk M hMpos
      obtain ⟨x, y, hN, hprime, hinj⟩ := hGTZ k M N hk hMpos F
      let T : Finset (Multiset ℕ) :=
        Finset.univ.image (fun j : Fin M => primeMultiset F x y j)
      have hcard : T.card = M := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hmem : ∀ P ∈ T, P ∈ solutionSet (F.Q x y).toNat k := by
        intro P hP
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hP
        have hpos : ∀ i : Fin k, 0 ≤ lin (F.forms j i) x y := by
          intro i
          have hp := hprime j i
          have hlt : 0 < lin (F.forms j i) x y := by
            by_contra h
            have hnonpos : lin (F.forms j i) x y ≤ 0 := by omega
            have : (lin (F.forms j i) x y).toNat = 0 := Int.toNat_of_nonpos hnonpos
            rw [this] at hp
            exact hp.ne_zero rfl
          omega
        refine ⟨?_, ?_, ?_⟩
        · simp [primeMultiset]
        · intro p hp
          simp only [primeMultiset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
            true_and] at hp
          obtain ⟨i, rfl⟩ := hp
          exact hprime j i
        · have hQcast : F.Q x y = ((∑ i : Fin k, ((lin (F.forms j i) x y).toNat) ^ k : ℕ) : ℤ) := by
            rw [F.decomp j x y]
            push_cast
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Int.toNat_of_nonneg (hpos i)]
          have hQnat : (F.Q x y).toNat = ∑ i : Fin k, ((lin (F.forms j i) x y).toNat) ^ k := by
            rw [hQcast, Int.toNat_natCast]
          rw [hQnat]
          simp only [primeMultiset, Multiset.map_map, Function.comp_def]
          rfl
      have hsub : (T : Set (Multiset ℕ)) ⊆ solutionSet (F.Q x y).toNat k :=
        fun P hP => hmem P hP
      have hN' : N ≤ (F.Q x y).toNat := by omega
      calc (M : ℕ∞) = (T.card : ℕ∞) := by rw [hcard]
        _ = (T : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
        _ ≤ (solutionSet (F.Q x y).toNat k).encard := Set.encard_le_encard hsub
        _ ≤ ⨆ i ≥ N, (solutionSet i k).encard :=
          le_iSup₂ (f := fun i (_ : i ≥ N) => (solutionSet i k).encard) (F.Q x y).toNat hN'
  generalize (⨆ i ≥ N, (solutionSet i k).encard) = z at key ⊢
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a : ℕ, z = a := ⟨z.toNat, (ENat.natCast_toNat hne).symm⟩
  have h := key (a + 1)
  rw [ha] at h
  have h' := Nat.cast_le.mp h
  omega

end OMA.R_Erdos979_erdos_979_R1_H3_R2
