import FormalConjectures.ErdosProblems.«319»
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Log

/-! An exact coefficient formula for the extremal cardinality. -/

open scoped BigOperators

def OMA.weight (N n : ℕ) : ℕ := N.factorial / n

def OMA.mass (N : ℕ) (A : Finset ℕ) : ℕ := ∑ n ∈ A, OMA.weight N n

noncomputable def OMA.middle (N : ℕ) (A : Finset ℕ) : ℕ :=
  (∏ n ∈ A, (Polynomial.X ^ (2 * OMA.weight N n) + (1 : Polynomial ℕ))).coeff (OMA.mass N A)

noncomputable def OMA.answer (N : ℕ) : ℕ :=
  let S := (Finset.Icc 1 N).powerset
  let b := S.card + 2
  Nat.log b (1 + ∑ A ∈ S, if OMA.middle N A = 2 then b ^ A.card else 0)

namespace OMA

open Finset Polynomial

def balanced (N : ℕ) (A : Finset ℕ) : Finset (Finset ℕ) :=
  A.powerset.filter (fun B => 2 * mass N B = mass N A)

lemma mem_balanced {N : ℕ} {A B : Finset ℕ} :
    B ∈ balanced N A ↔ B ⊆ A ∧ 2 * mass N B = mass N A := by
  simp [balanced]

lemma middle_eq (N : ℕ) (A : Finset ℕ) : middle N A = (balanced N A).card := by
  unfold middle balanced
  rw [Finset.prod_add (fun n => (X : Polynomial ℕ) ^ (2 * weight N n)) (fun _ => 1),
    Polynomial.finsetSum_coeff]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum,
    ← Finset.mul_sum, Polynomial.coeff_X_pow, mass, eq_comm, Finset.sum_boole, Nat.cast_id]

lemma scale (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    (N.factorial : ℚ) / (n : ℚ) = (weight N n : ℚ) := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hn
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  apply (div_eq_iff hn0).2
  exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_factorial (by omega) h₂)).symm

def sgn (P : Finset ℕ) (n : ℕ) : ℤˣ := if n ∈ P then 1 else -1

def recip (δ : ℕ → ℤˣ) (B : Finset ℕ) : ℚ := ∑ n ∈ B, (δ n : ℚ) / n

lemma scaled_recip {N : ℕ} {P B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 N) :
    (N.factorial : ℚ) * recip (sgn P) B = (mass N (B ∩ P) : ℚ) - (mass N (B \ P) : ℚ) := by
  unfold recip
  rw [Finset.mul_sum]
  trans ∑ n ∈ B, if n ∈ P then (weight N n : ℚ) else -(weight N n : ℚ)
  · apply Finset.sum_congr rfl
    intro n hn
    rw [← mul_div_assoc, mul_comm (N.factorial : ℚ), mul_div_assoc, scale N n (hB hn)]
    by_cases h : n ∈ P <;> simp [sgn, h]
  · rw [Finset.sum_ite, Finset.sum_neg_distrib]
    have h₁ : B.filter (fun n => n ∈ P) = B ∩ P := by ext n; simp
    have h₂ : B.filter (fun n => n ∉ P) = B \ P := by ext n; simp
    rw [h₁, h₂, sub_eq_add_neg]
    simp [mass]

lemma mass_sdiff {N : ℕ} {P A : Finset ℕ} (hP : P ⊆ A) :
    mass N (A \ P) + mass N P = mass N A := Finset.sum_sdiff hP

lemma comp_balanced {N : ℕ} {P A : Finset ℕ} (hP : P ∈ balanced N A) :
    A \ P ∈ balanced N A := by
  obtain ⟨hs, he⟩ := mem_balanced.mp hP
  have := mass_sdiff (N := N) hs
  exact mem_balanced.mpr ⟨sdiff_subset, by omega⟩

lemma vanish_iff_flip {N : ℕ} {P B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 N) :
    recip (sgn P) B = 0 ↔ mass N (symmDiff P B) = mass N P := by
  have h₁ : mass N P = mass N (P \ B) + mass N (B ∩ P) := by
    have hh : P \ (B ∩ P) = P \ B := by ext n; simp
    simpa only [hh] using (mass_sdiff (N := N) (inter_subset_right (s₁ := B) (s₂ := P))).symm
  have h₂ : mass N (symmDiff P B) = mass N (P \ B) + mass N (B \ P) := by
    rw [Finset.symmDiff_def]
    exact Finset.sum_union (Finset.disjoint_left.mpr (by
      intro n hn hm
      exact (mem_sdiff.mp hn).2 (mem_sdiff.mp hm).1))
  have hf : (N.factorial : ℚ) ≠ 0 := by positivity
  rw [← mul_eq_zero_iff_left hf, scaled_recip hB, sub_eq_zero]
  exact_mod_cast (show mass N (B ∩ P) = mass N (B \ P) ↔ _ by omega)

lemma sign_filter {A : Finset ℕ} (δ : ℕ → ℤˣ) {B : Finset ℕ} (hB : B ⊆ A) :
    recip (sgn (A.filter (fun n => δ n = 1))) B = recip δ B := by
  apply Finset.sum_congr rfl
  intro n hn
  have ha := hB hn
  rcases Int.isUnit_eq_one_or (δ n).isUnit with he | he
  · have hu : δ n = 1 := Units.ext he
    simp [sgn, ha, hu]
  · have hu : δ n = -1 := Units.ext he
    simp [sgn, ha, hu]

lemma flip_twice (P B : Finset ℕ) : symmDiff P (symmDiff P B) = B := by
  ext n
  simp only [mem_symmDiff]
  tauto

lemma flip_full {P A : Finset ℕ} (hP : P ⊆ A) : symmDiff P A = A \ P := by
  ext n
  simp only [mem_symmDiff, mem_sdiff]
  have hn : n ∈ P → n ∈ A := fun h => hP h
  tauto

lemma full_zero_iff {N : ℕ} {P A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hP : P ⊆ A) :
    recip (sgn P) A = 0 ↔ P ∈ balanced N A := by
  rw [vanish_iff_flip hA, flip_full hP, mem_balanced]
  have := mass_sdiff (N := N) hP
  exact ⟨fun h => ⟨hP, by omega⟩, fun h => by obtain ⟨_, h⟩ := h; omega⟩

lemma flip_mem_iff {N : ℕ} {P A B : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hP : P ∈ balanced N A) (hB : B ⊆ A) :
    symmDiff P B ∈ balanced N A ↔ recip (sgn P) B = 0 := by
  obtain ⟨hs, he⟩ := mem_balanced.mp hP
  have ht : symmDiff P B ⊆ A := symmDiff_subset_union.trans (union_subset hs hB)
  rw [mem_balanced, vanish_iff_flip (hB.trans hA)]
  exact ⟨fun h => by obtain ⟨_, h⟩ := h; omega, fun h => ⟨ht, by omega⟩⟩

def good (δ : ℕ → ℤˣ) (A : Finset ℕ) : Prop :=
  recip δ A = 0 ∧ ∀ B ⊂ A, B.Nonempty → recip δ B ≠ 0

lemma pair_balanced {N : ℕ} {P A : Finset ℕ} (hP : P ∈ balanced N A) (hne : A.Nonempty) :
    ({P, A \ P} : Finset (Finset ℕ)) ⊆ balanced N A ∧
    ({P, A \ P} : Finset (Finset ℕ)).card = 2 := by
  have hPd : P ≠ A \ P := by
    intro he
    obtain ⟨n, hn⟩ := hne
    by_cases hp : n ∈ P
    · have hh := mem_sdiff.mp (show n ∈ A \ P by rwa [← he])
      exact hh.2 hp
    · exact hp (he ▸ mem_sdiff.mpr ⟨hn, hp⟩)
  refine ⟨?_, by simp [hPd]⟩
  intro Q hQ
  simp only [mem_insert, mem_singleton] at hQ
  rcases hQ with rfl | rfl
  · exact hP
  · exact comp_balanced hP

lemma good_iff_middle {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hne : A.Nonempty) :
    (∃ δ, good δ A) ↔ middle N A = 2 := by
  rw [middle_eq]
  constructor
  · rintro ⟨δ, hδ, hm⟩
    let P := A.filter (fun n => δ n = 1)
    have hP : P ⊆ A := filter_subset _ _
    have hPb : P ∈ balanced N A := (full_zero_iff hA hP).mp ((sign_filter δ Subset.rfl).trans hδ)
    obtain ⟨hle, hc⟩ := pair_balanced hPb hne
    suffices he : balanced N A = {P, A \ P} by rw [he, hc]
    apply Subset.antisymm _ hle
    intro Q hQ
    have hQB : symmDiff P Q ⊆ A := symmDiff_subset_union.trans
      (union_subset hP (mem_balanced.mp hQ).1)
    have heq : symmDiff P (symmDiff P Q) = Q := flip_twice P Q
    have hz := (flip_mem_iff hA hPb hQB).mp (by rwa [heq])
    have hz' := (sign_filter δ hQB).symm.trans hz
    by_cases h0 : (symmDiff P Q).Nonempty
    · have ht : symmDiff P Q = A := by
        by_contra hh
        exact hm _ (ssubset_of_subset_of_ne hQB hh) h0 hz'
      rw [ht, flip_full hP] at heq
      simp [← heq]
    · have ht : symmDiff P Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
      have he0 : symmDiff P (∅ : Finset ℕ) = P := by ext n; simp [mem_symmDiff]
      rw [ht, he0] at heq
      simp [← heq]
  · intro hc
    obtain ⟨P, hP⟩ : (balanced N A).Nonempty := card_pos.mp (by omega)
    have hs := (mem_balanced.mp hP).1
    obtain ⟨hle, hc'⟩ := pair_balanced hP hne
    have he : ({P, A \ P} : Finset (Finset ℕ)) = balanced N A :=
      eq_of_subset_of_card_le hle (by omega)
    refine ⟨sgn P, (full_zero_iff hA hs).mpr hP, ?_⟩
    intro B hB hBn hz
    have hflip := (flip_mem_iff hA hP (le_of_lt hB)).mpr hz
    rw [← he, mem_insert, mem_singleton] at hflip
    rcases hflip with hh | hh
    · have ht := flip_twice P B
      rw [hh, Finset.symmDiff_eq_empty.mpr rfl] at ht
      exact hBn.ne_empty ht.symm
    · have ht := flip_twice P B
      rw [hh, ← flip_full hs, flip_twice] at ht
      exact (ne_of_lt hB) ht.symm

lemma middle_nonempty {N : ℕ} {A : Finset ℕ} (h : middle N A = 2) : A.Nonempty := by
  by_contra hh
  have he := Finset.not_nonempty_iff_eq_empty.mp hh
  subst A
  simp [middle, mass] at h

lemma digit_bound {α : Type*} (S : Finset α) (f : α → ℕ) (p : α → Prop) [DecidablePred p]
    (m : ℕ) (hm : ∀ a ∈ S, p a → f a ≤ m) :
    1 + (∑ a ∈ S, if p a then (S.card + 2) ^ f a else 0) < (S.card + 2) ^ (m + 1) := by
  have hs : (∑ a ∈ S, if p a then (S.card + 2) ^ f a else 0) ≤ S.card * (S.card + 2) ^ m := by
    calc
      _ ≤ ∑ _a ∈ S, (S.card + 2) ^ m := by
        apply Finset.sum_le_sum
        intro a ha
        split_ifs with hp
        · exact Nat.pow_le_pow_right (by omega) (hm a ha hp)
        · exact Nat.zero_le _
      _ = _ := by simp
  have hp : 0 < (S.card + 2) ^ m := by positivity
  rw [pow_succ, Nat.mul_comm ((S.card + 2) ^ m), Nat.add_mul]
  omega

lemma card_le_answer {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hm : middle N A = 2) :
    A.card ≤ answer N := by
  let S := (Icc 1 N).powerset
  let b := S.card + 2
  have ha : A ∈ S := mem_powerset.mpr hA
  change A.card ≤ Nat.log b (1 + ∑ B ∈ S, if middle N B = 2 then b ^ B.card else 0)
  apply Nat.le_log_of_pow_le (by dsimp [b]; omega)
  have hs := Finset.single_le_sum (f := fun B : Finset ℕ => if middle N B = 2 then b ^ B.card else 0)
    (fun B _ => Nat.zero_le _) ha
  simp only [hm, if_true] at hs
  omega

lemma answer_attained {N : ℕ} (hn : answer N ≠ 0) :
    ∃ A ⊆ Icc 1 N, middle N A = 2 ∧ A.card = answer N := by
  by_contra! h
  have h₁ := digit_bound (Icc 1 N).powerset Finset.card (fun A => middle N A = 2)
    (answer N - 1) (by
      intro A hA hm
      have ha := mem_powerset.mp hA
      have hl := card_le_answer ha hm
      have hne := h A ha hm
      omega)
  have hk : answer N - 1 + 1 = answer N := by omega
  rw [hk] at h₁
  have hx : 1 + (∑ A ∈ (Icc 1 N).powerset,
      if middle N A = 2 then ((Icc 1 N).powerset.card + 2) ^ A.card else 0) ≠ 0 := by omega
  exact (not_lt_of_ge (Nat.pow_log_le_self _ hx)) h₁

end OMA

open OMA in
theorem OMA.solution : Erdos319.erdos_319.answer = OMA.answer → type_of% @Erdos319.erdos_319 := by
  intro h
  rw [h]
  intro N
  constructor
  · by_cases hz : OMA.answer N = 0
    · refine ⟨∅, Finset.empty_subset _, ⟨fun _ => 1, by simp, ?_⟩, by simpa using hz.symm⟩
      intro B hB hBn
      exact ((Finset.not_nonempty_iff_eq_empty.mpr (Finset.subset_empty.mp (le_of_lt hB))) hBn).elim
    · obtain ⟨A, hA, hm, hc⟩ := answer_attained hz
      exact ⟨A, hA, (good_iff_middle hA (middle_nonempty hm)).mpr hm, hc⟩
  · rintro x ⟨A, hA, hg, rfl⟩
    by_cases hne : A.Nonempty
    · exact card_le_answer hA ((good_iff_middle hA hne).mp hg)
    · simp [(Finset.not_nonempty_iff_eq_empty.mp hne)]