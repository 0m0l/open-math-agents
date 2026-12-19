import OMAStatements.S_oeis_a274315
import Mathlib

open Finset
namespace OMA.Aux274315
open OMA.S_oeis_a274315

lemma law_T : Law T := by
  intro c r
  rw [T]
  apply congrArg mex
  congr 1
  · unfold used
    apply Finset.image_congr
    intro j hj
    simp [Finset.mem_range.mp hj]
  · unfold external
    apply Finset.biUnion_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj]

lemma available (s : Finset ℕ) : mex s ∉ s := by
  exact Nat.sInf_mem (show {n : ℕ | n ∉ s}.Nonempty from by obtain ⟨i,_,hi⟩ := (Set.infinite_univ : (Set.univ : Set ℕ).Infinite).exists_notMem_finset s; exact ⟨i,hi⟩)

lemma below {s : Finset ℕ} {i : ℕ} (hi : i < mex s) : i ∈ s := by
  by_contra hn
  exact (not_le.mpr hi) (Nat.sInf_le (show i ∈ {n : ℕ | n ∉ s} from hn))

lemma col_inj (c : ℕ) : Function.Injective (T c) := by
  suffices h : ∀ i j, i < j → T c i ≠ T c j by
    intro i j he; rcases lt_trichotomy i j with hh|hh|hh
    · exact (h _ _ hh he).elim
    · exact hh
    · exact (h _ _ hh he.symm).elim
  intro i j hij he
  have hh := available (used T c j ∪ external T c j)
  rw [← law_T c j, ← he] at hh
  exact hh (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,mem_range.mpr hij,rfl⟩))

lemma row_inj (r : ℕ) : Function.Injective (fun c => T c r) := by
  suffices h : ∀ i j, i < j → T i r ≠ T j r by
    intro i j he; rcases lt_trichotomy i j with hh|hh|hh
    · exact (h _ _ hh he).elim
    · exact hh
    · exact (h _ _ hh he.symm).elim
  intro i j hij he
  have hh := available (used T j r ∪ external T j r)
  rw [← law_T j r, ← he] at hh
  apply hh
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  exact ⟨i,mem_range.mpr hij,by simp⟩

lemma distinct_sum (k : ℕ) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (∑ i ∈ range k, i) ≤ ∑ i ∈ range k, f i := by
  let g (i : ℕ) : ℤ := f i
  have hg : Function.Injective g := by intro i j h; apply hf; dsimp [g] at h; exact_mod_cast h
  have h := Finset.sum_range_le_sum (s := (range k).image g) (c := 0) (by
    intro i hi; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi; exact Int.natCast_nonneg _)
  rw [card_image_of_injective _ hg,card_range,Finset.sum_image hg.injOn] at h
  simp only [zero_add,g] at h
  apply Int.ofNat_le.mp
  push_cast
  simpa only [Int.ofNat_eq_natCast] using h

lemma row_hits (v : ℕ) : ∃ c, T c 0 = v := by
  classical
  by_contra! hmiss
  have hf : ((fun c => T c 0) ⁻¹' Set.Iic v).Finite :=
    (Set.finite_Iic v).preimage (row_inj 0).injOn
  obtain ⟨B,hB⟩ := hf.bddAbove
  let C := B+1
  have block (i : ℕ) : ∃ j < C+i, T j (C+i-j) = v := by
    let c := C+i
    have hbig : v < T c 0 := by by_contra! hh; have := hB (show c ∈ _ from hh); dsimp [c,C] at *; omega
    rw [law_T c 0] at hbig
    have hv := below hbig
    simp only [used, range_zero, image_empty, empty_union, external, mem_biUnion,mem_range] at hv
    obtain ⟨j,hj,hh⟩ := hv
    have hd : ¬ c-j ≤ 0 := by omega
    simp only [if_neg hd,union_empty,mem_insert,mem_singleton,zero_add] at hh
    exact ⟨j,hj,hh.elim (fun he => (hmiss j he.symm).elim) Eq.symm⟩
  choose j hj hval using block
  let r (i : ℕ) := C+i-j i
  have hv (i) : T (j i) (r i) = v := hval i
  have he (i) : j i + r i = C+i := by dsimp [r]; have := hj i; omega
  have hji : Function.Injective j := by
    intro i t hit
    have hr : r i = r t := col_inj (j t) ((hit ▸ hv i).trans (hv t).symm)
    have hi := he i; rw [hit,hr,he] at hi; omega
  have hri : Function.Injective r := by
    intro i t hit
    have hj' : j i = j t := row_inj (r t) ((hit ▸ hv i).trans (hv t).symm)
    have hi := he i; rw [hit,hj',he] at hi; omega
  let k := 2*C+2
  have h := add_le_add (distinct_sum k j hji) (distinct_sum k r hri)
  have hh : (∑ i ∈ range k, j i) + (∑ i ∈ range k, r i) = ∑ i ∈ range k, (C+i) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; exact he i
  rw [hh] at h
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
  have hsum := Finset.sum_range_id_mul_two k
  have hk : k-1 = 2*C+1 := by simp [k]
  rw [hk] at hsum
  dsimp [k] at h hsum
  nlinarith

end OMA.Aux274315

open OMA.S_oeis_a274315 OMA.Aux274315 in
theorem OMA.solution : type_of% @OMA.S_oeis_a274315.main := by
  refine ⟨fun x _ => ?_, ?_, ?_⟩
  · simp [firstRow,A]
  · intro x hx y hy h
    change T (x-1) 0 + 1 = T (y-1) 0 + 1 at h
    have hh := row_inj 0 (Nat.add_right_cancel h)
    change 1 ≤ x at hx
    change 1 ≤ y at hy
    omega
  · intro v hv
    obtain ⟨c,hc⟩ := row_hits (v-1)
    refine ⟨c+1,by simp,?_⟩
    change 1 ≤ v at hv
    simp [firstRow,A,hc,Nat.sub_add_cancel hv]
