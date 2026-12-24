import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1
import Mathlib

/-! Bridge from the sorted-tuple estimate to the general one. An injective tuple with `m 0 = 0` is
sorted by a permutation `σ` fixing `0` (`Tuple.sort`); the residue counts and the admissible
constellation counts do not change under permutation; a non-surjective residue map has fewer than
`q` values; and every `ε > 0` exceeds some `1 / (j + 1)`. -/

open HardyLittlewood Filter

namespace HLR1H2R1H1

theorem numResidues_perm (q : ℕ) {k : ℕ} (m : Fin k.succ → ℕ) (σ : Equiv.Perm (Fin k.succ)) :
    Nat.numResidues q (m ∘ σ) = Nat.numResidues q m := by
  unfold Nat.numResidues
  congr 1
  exact EquivLike.range_comp (fun i => (m i : ZMod q)) σ

theorem numResidues_lt (q : ℕ) [NeZero q] {k : ℕ} (m : Fin k.succ → ℕ)
    (h : ¬ Function.Surjective (fun i => (m i : ZMod q))) : Nat.numResidues q m < q := by
  unfold Nat.numResidues
  have hne : Set.range (fun i => (m i : ZMod q)) ≠ Set.univ := fun e =>
    h (Set.range_eq_univ.mp e)
  have hlt : (Set.range (fun i => (m i : ZMod q))).ncard < (Set.univ : Set (ZMod q)).ncard :=
    Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hne) Set.finite_univ
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at hlt

theorem admissible_perm {k : ℕ} (m : Fin k.succ → ℕ) (σ : Equiv.Perm (Fin k.succ))
    (h0 : σ 0 = 0) (p : ℕ) :
    IsAdmissiblePrimeConstellation (m ∘ σ) p ↔ IsAdmissiblePrimeConstellation m p := by
  have hσ : ∀ i, σ i = 0 ↔ i = 0 := fun i => by
    constructor
    · intro hi; exact σ.injective (hi.trans h0.symm)
    · rintro rfl; exact h0
  unfold IsAdmissiblePrimeConstellation IsPrimeConstellation
  simp only [Function.comp_apply, h0]
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩
    refine ⟨⟨a, fun i hi => ?_, fun i => ?_⟩, fun q hq hs => d q hq ?_⟩
    · have := b (σ.symm i) (by rw [ne_eq, ← hσ, Equiv.apply_symm_apply]; exact hi)
      simpa using this
    · simpa using c (σ.symm i)
    · intro y
      obtain ⟨i, hi⟩ := hs y
      exact ⟨σ.symm i, by simpa using hi⟩
  · rintro ⟨⟨a, b, c⟩, d⟩
    refine ⟨⟨a, fun i hi => b (σ i) (by rw [ne_eq, hσ]; exact hi), fun i => c (σ i)⟩,
      fun q hq hs => d q hq ?_⟩
    intro y
    obtain ⟨i, hi⟩ := hs y
    exact ⟨σ i, by simpa using hi⟩

theorem count_perm {k : ℕ} (m : Fin k.succ → ℕ) (σ : Equiv.Perm (Fin k.succ)) (h0 : σ 0 = 0)
    (n : ℕ) : Nat.primeTupleCounting (m ∘ σ) n = Nat.primeTupleCounting m n := by
  classical
  unfold Nat.primeTupleCounting
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  exact Finset.filter_congr (fun p _ => admissible_perm m σ h0 p)

end HLR1H2R1H1

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1.H1 := by
  intro hsorted k m hm0 hev hinj hns ε hε
  set σ := Tuple.sort m with hσdef
  have hmono : Monotone (m ∘ σ) := Tuple.monotone_sort m
  have hinj' : Function.Injective (m ∘ σ) := hinj.comp σ.injective
  have hsm : StrictMono (m ∘ σ) := hmono.strictMono_of_injective hinj'
  have h0 : σ 0 = 0 := by
    have h1 : (m ∘ σ) 0 ≤ (m ∘ σ) (σ.symm 0) := hmono (Fin.zero_le _)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hm0] at h1
    exact hinj (by rw [hm0]; omega)
  have hσ : ∀ i, σ i = 0 ↔ i = 0 := fun i => by
    constructor
    · intro hi; exact σ.injective (hi.trans h0.symm)
    · rintro rfl; exact h0
  have hev' : ∀ i ≠ 0, Even ((m ∘ σ) i) := fun i hi =>
    hev (σ i) (by rw [ne_eq, hσ]; exact hi)
  have hres : ∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q (m ∘ σ) < q := by
    intro q
    have : NeZero (q : ℕ) := ⟨q.2.1.ne_zero⟩
    rw [HLR1H2R1H1.numResidues_perm]
    exact HLR1H2R1H1.numResidues_lt q m (hns q)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨S, hS⟩ := hsorted (m ∘ σ) (by simp only [Function.comp_apply, h0, hm0]) hsm hev' hres j
  rw [Filter.eventually_atTop]
  refine ⟨S, fun s hs => ?_⟩
  obtain ⟨N, hN⟩ := hS s hs
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simp only [HLR1H2R1H1.count_perm m σ h0, HLR1H2R1H1.numResidues_perm] at this
  rw [Real.dist_eq]
  exact lt_of_le_of_lt this hj
