import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R1
import Mathlib

/-!
# Two lower bounds for `r k N` (step `H2`)

* `h1_zmod`: a subset `E` of `ZMod p` without nontrivial `k`-term progressions has `|E| ≤ r k p`. The set
  `{x.val + 1 : x ∈ E} ⊆ [1, p]` has `|E|` elements, and a progression `a + i d` in it (`d > 0`) has `d < p`, so
  its residues are a nontrivial progression in `E`.
* `h1_behrend`: `N exp(-4 sqrt(log N)) ≤ r 3 N` for all `N`. Mathlib's `Behrend.roth_lower_bound` gives this for
  `rothNumberNat N`, the largest three-term-progression-free subset of `range N`; shifting by `1` gives a subset
  of `[1, N]` (`roth_le_r`).

The lemmas `apFree_iff`, `exists_maximizer`, `card_le_r` are taken from the merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1` (credit: @DPS0340).
-/

namespace E142RLower

open Erdos142

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem h1_zmod : ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ Erdos142.r k p := by
  intro k p hk hp E hfree
  have : NeZero p := ⟨by omega⟩
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = E.image (fun x : ZMod p => x.val + 1) := ⟨_, rfl⟩
  have hcard : S.card = E.card := by
    rw [hSdef]
    apply Finset.card_image_of_injective
    intro x y hxy
    have hxy' : x.val + 1 = y.val + 1 := hxy
    exact ZMod.val_injective p (by omega)
  have hmem : ∀ n, n ∈ S ↔ ∃ x ∈ E, x.val + 1 = n := by
    intro n
    rw [hSdef, Finset.mem_image]
  have hsub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := (hmem n).mp hn
    have hx := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega)]
    rintro ⟨a, d, hd, hterms⟩
    have h0 := hterms 0 (by omega)
    have h1 := hterms 1 (by omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    have h0' := Finset.mem_Icc.mp (hsub (Finset.mem_coe.mp h0))
    have h1' := Finset.mem_Icc.mp (hsub (Finset.mem_coe.mp h1))
    apply hfree
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro hd0
      have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hd0
      have hle := Nat.le_of_dvd hd hdvd
      omega
    · intro i hi
      obtain ⟨x, hxE, hx⟩ := (hmem _).mp (Finset.mem_coe.mp (hterms i hi))
      have hval : x.val = a - 1 + i * d := by omega
      have hxeq : x = ((a - 1 + i * d : ℕ) : ZMod p) := by
        rw [← hval, ZMod.natCast_zmod_val]
      have he : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = x := by
        rw [hxeq]
        push_cast
        ring
      rw [he]
      exact hxE
  rw [← hcard]
  exact card_le_r hsub hSfree

end E142RLower

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R1.H2 :=
  E142RLower.h1_zmod
