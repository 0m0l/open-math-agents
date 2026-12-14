import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R2
import Mathlib

/-!
# Functional Representation, Support Compression, and Piecewise Eigenspace-Shearer Reduction

Reduces `OMA.R_aist_arithmetic_kakeya_conjecture_R2.H2` from general joint
distributions `(x, y)` to deterministic functions `y = f ∘ d` of a single real
random variable `d` with strictly positive weights and injective support,
ruling out all mixtures of piecewise-`ℚ`-linear / low-entropy grain-linear
approximations, in average-over-slopes form.
-/
namespace OMA.R_aist_arithmetic_kakeya_conjecture_R2_H2_R1

open scoped BigOperators Classical
open OMA.S_aist_arithmetic_kakeya_conjecture

private lemma H_congr_fibers {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Fin n → ℝ) (f : Fin n → α) (g : Fin n → β)
    (hfg : ∀ i j : Fin n, f i = f j ↔ g i = g j) :
    (-∑ z ∈ Finset.univ.image f,
      (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i)) =
    (-∑ z ∈ Finset.univ.image g,
      (∑ i ∈ Finset.univ.filter (fun i => g i = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = z), w i)) := by
  congr 1
  refine Finset.sum_bij
    (fun z hz => g (Classical.choose (Finset.mem_image.mp hz)))
    ?_ ?_ ?_ ?_
  · intro z hz
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  · intro z₁ hz₁ z₂ hz₂ hEq
    have h1 := (Classical.choose_spec (Finset.mem_image.mp hz₁)).2
    have h2 := (Classical.choose_spec (Finset.mem_image.mp hz₂)).2
    rw [← h1, ← h2]
    exact (hfg _ _).mpr hEq
  · intro u hu
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
    refine ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), ?_⟩
    have hc := (Classical.choose_spec (Finset.mem_image.mp
      (Finset.mem_image_of_mem f (Finset.mem_univ i)))).2
    rw [← hi]
    exact (hfg _ _).mp hc
  · intro z hz
    have hc := (Classical.choose_spec (Finset.mem_image.mp hz)).2
    generalize Classical.choose (Finset.mem_image.mp hz) = c at hc ⊢
    have hfilt :
        Finset.univ.filter (fun i => f i = z) =
        Finset.univ.filter (fun i => g i = g c) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hc]
      exact hfg i c
    simp only [hfilt]

private lemma H_const {n : ℕ} (w : Fin n → ℝ) (hm : ∑ a, w a = 1) :
    (-∑ z ∈ Finset.univ.image (fun _ : Fin n => ()),
      (∑ _i ∈ Finset.univ.filter (fun _ : Fin n => () = z), w _i) *
        Real.log (∑ _i ∈ Finset.univ.filter (fun _ : Fin n => () = z), w _i)) = 0 := by
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hm
    simp at hm
  have _ : Nonempty (Fin n) := ⟨hn.choose⟩
  have himg : Finset.univ.image (fun _ : Fin n => ()) = {()} := by
    ext x
    simp
  rw [himg, Finset.sum_singleton]
  have hfilt : Finset.univ.filter (fun _ : Fin n => () = ()) = Finset.univ := by
    ext i
    simp
  rw [hfilt, hm, Real.log_one, mul_zero, neg_zero]

private lemma H_le_of_factor {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (f : Fin n → α) (g : Fin n → β)
    (hfg : ∀ i j : Fin n, g i = g j → f i = f j) :
    (-∑ z ∈ Finset.univ.image f,
      (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i)) ≤
    (-∑ z ∈ Finset.univ.image g,
      (∑ i ∈ Finset.univ.filter (fun i => g i = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = z), w i)) := by
  rw [neg_le_neg_iff]
  have hpart : ∀ z ∈ Finset.univ.image f,
      ∑ u ∈ (Finset.univ.filter (fun i => f i = z)).image g,
        (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) ≤
      (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) := by
    intro z _
    set Fz := Finset.univ.filter (fun i => f i = z) with hFz
    set M := ∑ i ∈ Fz, w i
    have hsub : ∀ u ∈ Fz.image g,
        Finset.univ.filter (fun i => g i = u) ⊆ Fz := by
      intro u hu i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      simp only [hFz, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
      rw [← hj]
      exact hfg i j hi
    have hsum_eq :
        ∑ u ∈ Fz.image g, ∑ i ∈ Finset.univ.filter (fun i => g i = u), w i = M := by
      have h1 : ∀ u ∈ Fz.image g,
          Finset.univ.filter (fun i => g i = u) = Fz.filter (fun i => g i = u) := by
        intro u hu
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨hsub u hu (by simp [h]), h⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl (fun u hu => by rw [h1 u hu])]
      exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi) w
    calc
      ∑ u ∈ Fz.image g,
          (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i)
        ≤ ∑ u ∈ Fz.image g,
            (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) * Real.log M := by
          refine Finset.sum_le_sum fun u hu => ?_
          set mu := ∑ i ∈ Finset.univ.filter (fun i => g i = u), w i
          have hmu0 : 0 ≤ mu := Finset.sum_nonneg fun i _ => hw i
          have hmuM : mu ≤ M :=
            Finset.sum_le_sum_of_subset_of_nonneg (hsub u hu) (fun i _ _ => hw i)
          rcases eq_or_lt_of_le hmu0 with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hmuM) hmu0
      _ = (∑ u ∈ Fz.image g, ∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) * Real.log M := by
          rw [Finset.sum_mul]
      _ = M * Real.log M := by rw [hsum_eq]
  have hsum_le := Finset.sum_le_sum hpart
  have hbi :
      ∑ z ∈ Finset.univ.image f,
        ∑ u ∈ (Finset.univ.filter (fun i => f i = z)).image g,
          (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) =
      ∑ u ∈ Finset.univ.image g,
        (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = u), w i) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, _, i, _, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨f i, ⟨i, rfl⟩, i, rfl, rfl⟩
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨i₂, hi₂, hEq⟩ := Finset.mem_image.mp hu₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (by rw [← hi₁, ← hi₂, hfg i₁ i₂ hEq.symm])
  linarith

private lemma H_submodular {n : ℕ} {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a)
    (f : Fin n → α) (g : Fin n → β) (h : Fin n → γ) :
    (-∑ z ∈ Finset.univ.image (fun i => (f i, g i, h i)),
      (∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = z), w i)) +
    (-∑ z ∈ Finset.univ.image h,
      (∑ i ∈ Finset.univ.filter (fun i => h i = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => h i = z), w i)) ≤
    (-∑ z ∈ Finset.univ.image (fun i => (f i, h i)),
      (∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = z), w i)) +
    (-∑ z ∈ Finset.univ.image (fun i => (g i, h i)),
      (∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = z), w i)) := by
  suffices hmain :
      (∑ z ∈ Finset.univ.image (fun i => (f i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = z), w i)) +
      (∑ z ∈ Finset.univ.image (fun i => (g i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = z), w i)) ≤
      (∑ z ∈ Finset.univ.image (fun i => (f i, g i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = z), w i)) +
      (∑ z ∈ Finset.univ.image h,
        (∑ i ∈ Finset.univ.filter (fun i => h i = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => h i = z), w i)) by
    linarith
  set A := Finset.univ.image f
  set B := Finset.univ.image g
  set C := Finset.univ.image h
  let pABC (a : α) (b : β) (c : γ) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = (a, b, c)), w i
  let pAC (a : α) (c : γ) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = (a, c)), w i
  let pBC (b : β) (c : γ) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = (b, c)), w i
  let pC (c : γ) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => h i = c), w i
  have hpABC_nn : ∀ a b c, 0 ≤ pABC a b c := fun a b c => Finset.sum_nonneg fun i _ => hw i
  have hpAC_nn : ∀ a c, 0 ≤ pAC a c := fun a c => Finset.sum_nonneg fun i _ => hw i
  have hpBC_nn : ∀ b c, 0 ≤ pBC b c := fun b c => Finset.sum_nonneg fun i _ => hw i
  have hpC_nn : ∀ c, 0 ≤ pC c := fun c => Finset.sum_nonneg fun i _ => hw i
  have hsumB : ∀ a c, ∑ b ∈ B, pABC a b c = pAC a c := by
    intro a c
    have h1 : ∀ b ∈ B,
        Finset.univ.filter (fun i => (f i, g i, h i) = (a, b, c)) =
        (Finset.univ.filter (fun i => (f i, h i) = (a, c))).filter (fun i => g i = b) := by
      intro b _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      tauto
    dsimp only [pABC, pAC]
    rw [Finset.sum_congr rfl (fun b hb => by rw [h1 b hb])]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem g (Finset.mem_univ i)) w
  have hsumA : ∀ b c, ∑ a ∈ A, pABC a b c = pBC b c := by
    intro b c
    have h1 : ∀ a ∈ A,
        Finset.univ.filter (fun i => (f i, g i, h i) = (a, b, c)) =
        (Finset.univ.filter (fun i => (g i, h i) = (b, c))).filter (fun i => f i = a) := by
      intro a _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      tauto
    dsimp only [pABC, pBC]
    rw [Finset.sum_congr rfl (fun a ha => by rw [h1 a ha])]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i)) w
  have hsumAC : ∀ c, ∑ a ∈ A, pAC a c = pC c := by
    intro c
    have h1 : ∀ a ∈ A,
        Finset.univ.filter (fun i => (f i, h i) = (a, c)) =
        (Finset.univ.filter (fun i => h i = c)).filter (fun i => f i = a) := by
      intro a _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      tauto
    dsimp only [pAC, pC]
    rw [Finset.sum_congr rfl (fun a ha => by rw [h1 a ha])]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i)) w
  have hsumBC : ∀ c, ∑ b ∈ B, pBC b c = pC c := by
    intro c
    have h1 : ∀ b ∈ B,
        Finset.univ.filter (fun i => (g i, h i) = (b, c)) =
        (Finset.univ.filter (fun i => h i = c)).filter (fun i => g i = b) := by
      intro b _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      tauto
    dsimp only [pBC, pC]
    rw [Finset.sum_congr rfl (fun b hb => by rw [h1 b hb])]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem g (Finset.mem_univ i)) w
  have h_eq_ABC :
      ∑ z ∈ Finset.univ.image (fun i => (f i, g i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, g i, h i) = z), w i) =
      ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pABC a b c) := by
    have hsub : Finset.univ.image (fun i => (f i, g i, h i)) ⊆ A ×ˢ (B ×ˢ C) := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i),
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem g (Finset.mem_univ i),
          Finset.mem_image_of_mem h (Finset.mem_univ i)⟩⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
      exact Finset.sum_comm
    · intro z _ hnot
      have hempty : Finset.univ.filter (fun i => (f i, g i, h i) = z) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
      simp only [hempty, Finset.sum_empty, zero_mul]
  have h_eq_AC :
      ∑ z ∈ Finset.univ.image (fun i => (f i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, h i) = z), w i) =
      ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pAC a c) := by
    have hsub : Finset.univ.image (fun i => (f i, h i)) ⊆ A ×ˢ C := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i),
        Finset.mem_image_of_mem h (Finset.mem_univ i)⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, hsumB a c]
    · intro z _ hnot
      have hempty : Finset.univ.filter (fun i => (f i, h i) = z) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
      simp only [hempty, Finset.sum_empty, zero_mul]
  have h_eq_BC :
      ∑ z ∈ Finset.univ.image (fun i => (g i, h i)),
        (∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (g i, h i) = z), w i) =
      ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pBC b c) := by
    have hsub : Finset.univ.image (fun i => (g i, h i)) ⊆ B ×ˢ C := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem g (Finset.mem_univ i),
        Finset.mem_image_of_mem h (Finset.mem_univ i)⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul, hsumA b c]
    · intro z _ hnot
      have hempty : Finset.univ.filter (fun i => (g i, h i) = z) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
      simp only [hempty, Finset.sum_empty, zero_mul]
  have h_eq_C :
      ∑ z ∈ Finset.univ.image h,
        (∑ i ∈ Finset.univ.filter (fun i => h i = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => h i = z), w i) =
      ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pC c) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    change pC c * Real.log (pC c) = ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pC c)
    have htot : ∑ a ∈ A, ∑ b ∈ B, pABC a b c = pC c := by
      simp_rw [hsumB]
      exact hsumAC c
    calc
      pC c * Real.log (pC c)
        = (∑ a ∈ A, ∑ b ∈ B, pABC a b c) * Real.log (pC c) := by rw [htot]
      _ = ∑ a ∈ A, (∑ b ∈ B, pABC a b c) * Real.log (pC c) := Finset.sum_mul _ _ _
      _ = ∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pC c) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
  rw [h_eq_ABC, h_eq_AC, h_eq_BC, h_eq_C]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rcases eq_or_lt_of_le (hpC_nn c) with hc0 | hcpos
  · have hall0 : ∀ a ∈ A, ∀ b ∈ B, pABC a b c = 0 := by
      intro a ha b hb
      have hle : pABC a b c ≤ pC c := by
        calc
          pABC a b c ≤ ∑ b' ∈ B, pABC a b' c :=
            Finset.single_le_sum (fun b' _ => hpABC_nn a b' c) hb
          _ = pAC a c := hsumB a c
          _ ≤ ∑ a' ∈ A, pAC a' c :=
            Finset.single_le_sum (fun a' _ => hpAC_nn a' c) ha
          _ = pC c := hsumAC c
      linarith [hpABC_nn a b c]
    have hzero : ∀ (φ : α → β → ℝ), ∑ a ∈ A, ∑ b ∈ B, pABC a b c * φ a b = 0 := by
      intro φ
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      rw [hall0 a ha b hb, zero_mul]
    rw [hzero, hzero, hzero, hzero]
  · have hpt : ∀ a ∈ A, ∀ b ∈ B,
        pABC a b c * Real.log (pAC a c) + pABC a b c * Real.log (pBC b c) -
          (pABC a b c * Real.log (pABC a b c) + pABC a b c * Real.log (pC c)) ≤
        pAC a c * pBC b c / pC c - pABC a b c := by
      intro a ha b hb
      rcases eq_or_lt_of_le (hpABC_nn a b c) with hp0 | hppos
      · rw [← hp0]
        simp only [zero_mul, add_zero, sub_zero]
        exact div_nonneg (mul_nonneg (hpAC_nn a c) (hpBC_nn b c)) (le_of_lt hcpos)
      · have hac_pos : 0 < pAC a c := by
          have : pABC a b c ≤ pAC a c := by
            rw [← hsumB a c]
            exact Finset.single_le_sum (fun b' _ => hpABC_nn a b' c) hb
          linarith
        have hbc_pos : 0 < pBC b c := by
          have : pABC a b c ≤ pBC b c := by
            rw [← hsumA b c]
            exact Finset.single_le_sum (fun a' _ => hpABC_nn a' b c) ha
          linarith
        set q := (pAC a c * pBC b c) / (pABC a b c * pC c)
        have hqpos : 0 < q := div_pos (mul_pos hac_pos hbc_pos) (mul_pos hppos hcpos)
        have hlogq : Real.log q =
            Real.log (pAC a c) + Real.log (pBC b c) - Real.log (pABC a b c) - Real.log (pC c) := by
          dsimp only [q]
          rw [Real.log_div (ne_of_gt (mul_pos hac_pos hbc_pos)) (ne_of_gt (mul_pos hppos hcpos)),
              Real.log_mul (ne_of_gt hac_pos) (ne_of_gt hbc_pos),
              Real.log_mul (ne_of_gt hppos) (ne_of_gt hcpos)]
          ring
        have hlogle := Real.log_le_sub_one_of_pos hqpos
        have hmul := mul_le_mul_of_nonneg_left hlogle (le_of_lt hppos)
        have hqmul : pABC a b c * (q - 1) = pAC a c * pBC b c / pC c - pABC a b c := by
          dsimp only [q]
          field_simp [ne_of_gt hppos, ne_of_gt hcpos]
        rw [hqmul] at hmul
        have hlogeq :
            pABC a b c * Real.log (pAC a c) + pABC a b c * Real.log (pBC b c) -
              (pABC a b c * Real.log (pABC a b c) + pABC a b c * Real.log (pC c)) =
            pABC a b c * Real.log q := by
          rw [hlogq]
          ring
        linarith
    have hsum_ineq :
        ∑ a ∈ A, ∑ b ∈ B,
          (pABC a b c * Real.log (pAC a c) + pABC a b c * Real.log (pBC b c) -
            (pABC a b c * Real.log (pABC a b c) + pABC a b c * Real.log (pC c))) ≤
        ∑ a ∈ A, ∑ b ∈ B, (pAC a c * pBC b c / pC c - pABC a b c) :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpt a ha b hb
    have hrhs_zero : ∑ a ∈ A, ∑ b ∈ B, (pAC a c * pBC b c / pC c - pABC a b c) = 0 := by
      have h1 : ∑ a ∈ A, ∑ b ∈ B, pAC a c * pBC b c / pC c = pC c := by
        calc
          ∑ a ∈ A, ∑ b ∈ B, pAC a c * pBC b c / pC c
            = ∑ a ∈ A, pAC a c * (∑ b ∈ B, pBC b c) / pC c := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← Finset.sum_div, ← Finset.mul_sum]
          _ = ∑ a ∈ A, pAC a c * pC c / pC c := by simp_rw [hsumBC c]
          _ = ∑ a ∈ A, pAC a c :=
                Finset.sum_congr rfl fun a _ => mul_div_cancel_right₀ _ (ne_of_gt hcpos)
          _ = pC c := hsumAC c
      have h2 : ∑ a ∈ A, ∑ b ∈ B, pABC a b c = pC c := by
        simp_rw [hsumB]
        exact hsumAC c
      simp_rw [Finset.sum_sub_distrib]
      linarith
    have hlhs_expand :
        ∑ a ∈ A, ∑ b ∈ B,
          (pABC a b c * Real.log (pAC a c) + pABC a b c * Real.log (pBC b c) -
            (pABC a b c * Real.log (pABC a b c) + pABC a b c * Real.log (pC c))) =
        ((∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pAC a c)) +
          (∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pBC b c))) -
        ((∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pABC a b c)) +
          (∑ a ∈ A, ∑ b ∈ B, pABC a b c * Real.log (pC c))) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith

private lemma eigenspace_sum_zero {k : ℕ} (T : ℝ →ₗ[ℚ] ℝ) (c : Fin k → ℚ)
    (hc : Function.Injective c) :
    ∀ (s : Finset (Fin k)) (v : Fin k → ℝ),
      (∀ i ∈ s, T (v i) + (c i) • v i = 0) →
      (∑ i ∈ s, v i = 0) →
      ∀ i ∈ s, v i = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _ i hi
    exact absurd hi (Finset.notMem_empty i)
  | @insert j s hj ih =>
    intro v hv hsum
    have hT : ∀ i ∈ insert j s, T (v i) = -(c i) • v i := by
      intro i hi
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left (hv i hi)
    have hkill : ∑ i ∈ s, (c j - c i) • v i = 0 := by
      have h1 : T (∑ i ∈ insert j s, v i) + (c j) • (∑ i ∈ insert j s, v i) = 0 := by
        rw [hsum, map_zero, smul_zero, add_zero]
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.sum_insert hj] at h1
      rw [hv j (Finset.mem_insert_self j s), zero_add] at h1
      have hterm : ∀ i ∈ s, T (v i) + (c j) • v i = (c j - c i) • v i := by
        intro i hi
        rw [hT i (Finset.mem_insert_of_mem hi), sub_smul, neg_smul]
        abel
      rw [← Finset.sum_congr rfl hterm]
      exact h1
    have hvs : ∀ i ∈ s, v i = 0 := by
      let v' : Fin k → ℝ := fun i => (c j - c i) • v i
      have hv' : ∀ i ∈ s, T (v' i) + (c i) • v' i = 0 := by
        intro i hi
        dsimp only [v']
        rw [map_smul, smul_comm, ← smul_add, hv i (Finset.mem_insert_of_mem hi), smul_zero]
      have hzero' := ih v' hv' hkill
      intro i hi
      have hne : c j - c i ≠ 0 := by
        intro heq
        exact hj (by rw [hc (sub_eq_zero.mp heq)]; exact hi)
      exact (smul_eq_zero.mp (hzero' i hi)).resolve_left hne
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · rw [Finset.sum_insert hj, Finset.sum_eq_zero hvs, add_zero] at hsum
      exact hsum
    · exact hvs i his

private theorem eigenspaceShearer {n k : ℕ} (hk : 0 < k)
    (r : Fin k → ℚ) (hr : Function.Injective r) (hs : ∀ i, r i ≠ -1)
    (w x y : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (T : ℝ →ₗ[ℚ] ℝ) :
    ((k : ℝ) - 1) *
      (entropy w (fun j => x j - y j) - entropy w (fun j => y j - T (x j - y j))) ≤
      ∑ i : Fin k, entropy w (fun j => x j + (r i : ℝ) * y j) := by
  let c : Fin k → ℚ := fun i => (1 + r i)⁻¹
  have hc_inj : Function.Injective c := fun i j hij => hr (add_left_cancel (inv_injective hij))
  let A : Fin k → ℝ →ₗ[ℚ] ℝ := fun i => T + (c i) • LinearMap.id
  let K : Fin k → Submodule ℚ ℝ := fun i => LinearMap.ker (A i)
  let S : Submodule ℚ ℝ := ⨆ i : Fin k, K i
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  have hmemS : ∀ s ∈ S, ∃ v : Fin k → ℝ, (∀ i, v i ∈ K i) ∧ s = ∑ i : Fin k, v i := by
    let S' : Submodule ℚ ℝ :=
      { carrier := {s | ∃ v : Fin k → ℝ, (∀ i, v i ∈ K i) ∧ s = ∑ i : Fin k, v i}
        zero_mem' := ⟨fun _ => 0, fun i => (K i).zero_mem, by simp⟩
        add_mem' := by
          rintro a b ⟨va, hva, rfl⟩ ⟨vb, hvb, rfl⟩
          exact ⟨fun i => va i + vb i, fun i => (K i).add_mem (hva i) (hvb i),
            (Finset.sum_add_distrib).symm⟩
        smul_mem' := by
          rintro q a ⟨va, hva, rfl⟩
          exact ⟨fun i => q • va i, fun i => (K i).smul_mem q (hva i), by rw [Finset.smul_sum]⟩ }
    have hle : S ≤ S' := by
      refine iSup_le fun i u hu => ?_
      refine ⟨fun j => if j = i then u else 0, ?_, by simp⟩
      intro j
      dsimp only
      split_ifs with hji
      · subst hji
        exact hu
      · exact (K j).zero_mem
    exact fun s hs => hle hs
  have hdecomp : ∀ u : ℝ, ∃ wv : ℝ × (Fin k → ℝ),
      wv.1 ∈ W ∧ (∀ i, wv.2 i ∈ K i) ∧ u = wv.1 + ∑ i : Fin k, wv.2 i := by
    intro u
    have htop : u ∈ S ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨s, hs, w0, hw0, hsuw⟩ := Submodule.mem_sup.mp htop
    obtain ⟨v, hv, rfl⟩ := hmemS s hs
    exact ⟨(w0, v), hw0, hv, by rw [← hsuw, add_comm]⟩
  let DW : ℝ → ℝ := fun u => (Classical.choose (hdecomp u)).1
  let DK : Fin k → ℝ → ℝ := fun i u => (Classical.choose (hdecomp u)).2 i
  have hDW_mem : ∀ u, DW u ∈ W := fun u => (Classical.choose_spec (hdecomp u)).1
  have hDK_mem : ∀ u i, DK i u ∈ K i := fun u i => (Classical.choose_spec (hdecomp u)).2.1 i
  have hsum_eq : ∀ u, u = DW u + ∑ i : Fin k, DK i u :=
    fun u => (Classical.choose_spec (hdecomp u)).2.2
  have hK_eq : ∀ i u, u ∈ K i ↔ T u + (c i) • u = 0 := fun i u => by simp [K, A]
  have hAi : ∀ (i : Fin k) (u v : ℝ),
      T u + (c i) • u = T v + (c i) • v ↔
        DW u = DW v ∧ ∀ j : Fin k, j ≠ i → DK j u = DK j v := by
    intro i u v
    constructor
    · intro hEq
      have hdiff_K : u - v ∈ K i := by
        rw [hK_eq, map_sub, smul_sub]
        have : T u + (c i) • u - (T v + (c i) • v) = 0 := sub_eq_zero.mpr hEq
        linarith
      have hdiff_decomp : u - v = (DW u - DW v) + ∑ j : Fin k, (DK j u - DK j v) := by
        rw [Finset.sum_sub_distrib]
        linarith [hsum_eq u, hsum_eq v]
      have hDW_sub_S : DW u - DW v ∈ S := by
        have : DW u - DW v = (u - v) - ∑ j : Fin k, (DK j u - DK j v) := by linarith
        rw [this]
        exact S.sub_mem (Submodule.mem_iSup_of_mem i hdiff_K)
          (Submodule.sum_mem S fun j _ =>
            Submodule.mem_iSup_of_mem j ((K j).sub_mem (hDK_mem u j) (hDK_mem v j)))
      have hDW_eq : DW u = DW v := by
        have hinf : DW u - DW v ∈ S ⊓ W := ⟨hDW_sub_S, W.sub_mem (hDW_mem u) (hDW_mem v)⟩
        rw [hW.inf_eq_bot] at hinf
        exact sub_eq_zero.mp hinf
      refine ⟨hDW_eq, ?_⟩
      let d : Fin k → ℝ := fun j =>
        if j = i then (DK i u - DK i v) - (u - v) else DK j u - DK j v
      have hd_mem : ∀ j ∈ (Finset.univ : Finset (Fin k)), T (d j) + (c j) • d j = 0 := by
        intro j _
        rw [← hK_eq]
        dsimp only [d]
        split_ifs with hji
        · subst hji
          exact (K j).sub_mem ((K j).sub_mem (hDK_mem u j) (hDK_mem v j)) hdiff_K
        · exact (K j).sub_mem (hDK_mem u j) (hDK_mem v j)
      have hd_sum : ∑ j : Fin k, d j = 0 := by
        have h1 : ∑ j : Fin k, d j = (∑ j : Fin k, (DK j u - DK j v)) - (u - v) := by
          have hite : ∀ j : Fin k, d j = (DK j u - DK j v) - (if j = i then u - v else 0) := by
            intro j
            dsimp only [d]
            split_ifs with hji
            · subst hji; ring
            · ring
          simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        linarith
      have hd_zero := eigenspace_sum_zero T c hc_inj Finset.univ d hd_mem hd_sum
      intro j hji
      have hj0 := hd_zero j (Finset.mem_univ j)
      dsimp only [d] at hj0
      rw [if_neg hji] at hj0
      exact sub_eq_zero.mp hj0
    · rintro ⟨hDW_eq, hDK_eq⟩
      have hdiff_eq : u - v = DK i u - DK i v := by
        have hsum_diff : (∑ j : Fin k, DK j u) - (∑ j : Fin k, DK j v) = DK i u - DK i v := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · intro j _ hji; exact sub_eq_zero.mpr (hDK_eq j hji)
          · intro hi; exact absurd (Finset.mem_univ i) hi
        linarith [hsum_eq u, hsum_eq v]
      have hK_diff : u - v ∈ K i := by
        rw [hdiff_eq]
        exact (K i).sub_mem (hDK_mem u i) (hDK_mem v i)
      rw [hK_eq, map_sub, smul_sub] at hK_diff
      linarith
  let D : Fin n → ℝ := fun a => x a - y a
  let E : Fin n → ℝ := fun a => y a - T (D a)
  let fW : Fin n → ℝ := fun a => DW (D a)
  let fK : Fin k → Fin n → ℝ := fun i a => DK i (D a)
  let proj (s : Finset (Fin k)) (a : Fin n) : (Fin k → ℝ) × ℝ × ℝ :=
    (fun j => if j ∈ s then fK j a else 0, fW a, E a)
  let Hmap {α : Type} [DecidableEq α] (g : Fin n → α) : ℝ :=
    -∑ z ∈ Finset.univ.image g,
      (∑ i ∈ Finset.univ.filter (fun i => g i = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = z), w i)
  have hsubmod_step : ∀ (s t : Finset (Fin k)) (m : Fin k), s ⊆ t →
      Hmap (proj (insert m t)) - Hmap (proj t) ≤ Hmap (proj (insert m s)) - Hmap (proj s) := by
    intro s t m hst
    have hsm := H_submodular w hw (fK m) (proj t) (proj s)
    have h1 : Hmap (fun a => (fK m a, proj t a, proj s a)) = Hmap (proj (insert m t)) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      simp only [proj, Prod.mk.injEq, funext_iff]
      constructor
      · rintro ⟨hm_eq, ⟨ht_eq, hW_eq, hE_eq⟩, _⟩
        refine ⟨fun j => ?_, hW_eq, hE_eq⟩
        by_cases hjm : j = m
        · subst hjm; simp [hm_eq]
        · by_cases hjt : j ∈ t
          · have := ht_eq j
            simp only [Finset.mem_insert, hjm, false_or, hjt, if_true] at this ⊢
            exact this
          · simp [Finset.mem_insert, hjm, hjt]
      · rintro ⟨hmt_eq, hW_eq, hE_eq⟩
        refine ⟨?_, ⟨fun j => ?_, hW_eq, hE_eq⟩, ⟨fun j => ?_, hW_eq, hE_eq⟩⟩
        · have := hmt_eq m; simp at this; exact this
        · by_cases hjt : j ∈ t
          · have := hmt_eq j; simp [Finset.mem_insert, hjt] at this ⊢; exact this
          · simp [hjt]
        · by_cases hjs : j ∈ s
          · have := hmt_eq j; simp [Finset.mem_insert, hjs, hst hjs] at this ⊢; exact this
          · simp [hjs]
    have h2 : Hmap (fun a => (proj t a, proj s a)) = Hmap (proj t) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      simp only [proj, Prod.mk.injEq, funext_iff]
      constructor
      · intro h; exact h.1
      · rintro ⟨ht_eq, hW_eq, hE_eq⟩
        refine ⟨⟨ht_eq, hW_eq, hE_eq⟩, ⟨fun j => ?_, hW_eq, hE_eq⟩⟩
        by_cases hjs : j ∈ s
        · have := ht_eq j; simp [hjs, hst hjs] at this ⊢; exact this
        · simp [hjs]
    have h3 : Hmap (fun a => (fK m a, proj s a)) = Hmap (proj (insert m s)) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      simp only [proj, Prod.mk.injEq, funext_iff]
      constructor
      · rintro ⟨hm_eq, hs_eq, hW_eq, hE_eq⟩
        refine ⟨fun j => ?_, hW_eq, hE_eq⟩
        by_cases hjm : j = m
        · subst hjm; simp [hm_eq]
        · by_cases hjs : j ∈ s
          · have := hs_eq j
            simp only [Finset.mem_insert, hjm, false_or, hjs, if_true] at this ⊢
            exact this
          · simp [Finset.mem_insert, hjm, hjs]
      · rintro ⟨hms_eq, hW_eq, hE_eq⟩
        refine ⟨?_, fun j => ?_, hW_eq, hE_eq⟩
        · have := hms_eq m; simp at this; exact this
        · by_cases hjs : j ∈ s
          · have := hms_eq j; simp [Finset.mem_insert, hjs] at this ⊢; exact this
          · simp [hjs]
    linarith
  let P (m : ℕ) : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.1 < m)
  have hP0 : P 0 = ∅ := by ext j; simp [P]
  have hPk : P k = Finset.univ := by ext j; simp [P]
  have hP_succ : ∀ (m : ℕ) (hm : m < k), P (m + 1) = insert ⟨m, hm⟩ (P m) := by
    intro m hm; ext j
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have htele_full :
      Hmap (proj Finset.univ) - Hmap (proj ∅) =
      ∑ m : Fin k, (Hmap (proj (P (m.1 + 1))) - Hmap (proj (P m.1))) := by
    have haux : ∀ t : ℕ, t ≤ k →
        Hmap (proj (P t)) - Hmap (proj (P 0)) =
        ∑ m ∈ Finset.univ.filter (fun j : Fin k => j.1 < t),
          (Hmap (proj (P (m.1 + 1))) - Hmap (proj (P m.1))) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have htk : t < k := Nat.lt_of_succ_le ht
        have hsplit :
            Finset.univ.filter (fun j : Fin k => j.1 < t + 1) =
            insert ⟨t, htk⟩ (Finset.univ.filter (fun j : Fin k => j.1 < t)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hsplit, Finset.sum_insert (by simp), ← ih (Nat.le_of_lt htk)]
        ring
    have hk_eq := haux k (le_refl k)
    rw [hP0, hPk] at hk_eq
    have hfilt_univ : Finset.univ.filter (fun j : Fin k => j.1 < k) = Finset.univ := by
      ext j; simp
    rw [hfilt_univ] at hk_eq
    exact hk_eq
  have hleave_one :
      ∑ i : Fin k, (Hmap (proj Finset.univ) - Hmap (proj (Finset.univ.erase i))) ≤
      Hmap (proj Finset.univ) - Hmap (proj ∅) := by
    rw [htele_full]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub : P i.1 ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_erase.mpr ⟨by intro h; subst h; omega, Finset.mem_univ j⟩
    have hstep := hsubmod_step (P i.1) (Finset.univ.erase i) i hsub
    have hins1 : insert i (Finset.univ.erase i) = Finset.univ :=
      Finset.insert_erase (Finset.mem_univ i)
    have hins2 : insert i (P i.1) = P (i.1 + 1) := (hP_succ i.1 i.2).symm
    rw [hins1, hins2] at hstep
    exact hstep
  have hZi_bound : ∀ i : Fin k,
      Hmap (proj (Finset.univ.erase i)) ≤ Hmap (fun a => x a + (r i : ℝ) * y a) + Hmap E := by
    intro i
    have hne : (1 + (r i : ℝ)) ≠ 0 := by
      have : (1 + r i : ℚ) ≠ 0 := fun h0 => hs i (by linarith)
      exact_mod_cast this
    have hfib : Hmap (proj (Finset.univ.erase i)) =
        Hmap (fun a => (x a + (r i : ℝ) * y a, E a)) := by
      refine H_congr_fibers w _ _ fun a b => ?_
      have hlin : ∀ u : Fin n,
          x u + (r i : ℝ) * y u = (1 + (r i : ℝ)) * (E u + (T (D u) + (c i) • D u)) := by
        intro u
        rw [Rat.smul_def]
        have hcval : ((c i : ℚ) : ℝ) = (1 + (r i : ℝ))⁻¹ := by dsimp only [c]; push_cast; rfl
        rw [hcval]
        dsimp only [D, E]
        field_simp [hne]
        ring
      constructor
      · intro hproj
        simp only [proj, Prod.mk.injEq, funext_iff] at hproj
        rcases hproj with ⟨hK_eq, hW_eq, hE_eq⟩
        have hAeq : T (D a) + (c i) • D a = T (D b) + (c i) • D b :=
          (hAi i (D a) (D b)).mpr ⟨hW_eq, fun j hji => by have := hK_eq j; simp [hji] at this; exact this⟩
        exact Prod.ext (by rw [hlin a, hlin b, hE_eq, hAeq]) hE_eq
      · intro hZE
        simp only [Prod.mk.injEq] at hZE
        rcases hZE with ⟨hZ_eq, hE_eq⟩
        rw [hlin a, hlin b, hE_eq] at hZ_eq
        have hAeq : T (D a) + (c i) • D a = T (D b) + (c i) • D b := by
          have := mul_left_cancel₀ hne hZ_eq; linarith
        obtain ⟨hW_eq, hK_ne⟩ := (hAi i (D a) (D b)).mp hAeq
        simp only [proj, Prod.mk.injEq, funext_iff]
        refine ⟨fun j => ?_, hW_eq, hE_eq⟩
        by_cases hji : j = i
        · simp [hji]
        · simp [hji, fK, hK_ne j hji]
    rw [hfib]
    have hsm := H_submodular w hw (fun a => x a + (r i : ℝ) * y a) E (fun _ => ())
    have hc0 := H_const w hm
    have h1 : Hmap (fun a => (x a + (r i : ℝ) * y a, E a, ())) =
        Hmap (fun a => (x a + (r i : ℝ) * y a, E a)) := H_congr_fibers w _ _ (fun _ _ => by simp)
    have h2 : Hmap (fun a => (x a + (r i : ℝ) * y a, ())) =
        Hmap (fun a => x a + (r i : ℝ) * y a) := H_congr_fibers w _ _ (fun _ _ => by simp)
    have h3 : Hmap (fun a => (E a, ())) = Hmap E := H_congr_fibers w _ _ (fun _ _ => by simp)
    linarith
  have hD_le : Hmap D ≤ Hmap (proj Finset.univ) := by
    refine H_le_of_factor w hw D (proj Finset.univ) fun a b hab => ?_
    simp only [proj, Prod.mk.injEq, funext_iff, Finset.mem_univ, if_true] at hab
    dsimp only [fW, fK] at hab
    rw [hsum_eq (D a), hsum_eq (D b), hab.2.1]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hab.1 j
  have hE_le : Hmap E ≤ Hmap (proj ∅) := by
    refine H_le_of_factor w hw E (proj ∅) fun a b hab => ?_
    simp only [proj, Prod.mk.injEq] at hab
    exact hab.2.2
  have hsum_Zi :
      ∑ i : Fin k, Hmap (proj (Finset.univ.erase i)) ≤
        (∑ i : Fin k, Hmap (fun a => x a + (r i : ℝ) * y a)) + (k : ℝ) * Hmap E := by
    calc
      ∑ i : Fin k, Hmap (proj (Finset.univ.erase i))
        ≤ ∑ i : Fin k, (Hmap (fun a => x a + (r i : ℝ) * y a) + Hmap E) :=
          Finset.sum_le_sum fun i _ => hZi_bound i
      _ = (∑ i : Fin k, Hmap (fun a => x a + (r i : ℝ) * y a)) + (k : ℝ) * Hmap E := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hleave_one
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hmul_D : ((k : ℝ) - 1) * Hmap D ≤ ((k : ℝ) - 1) * Hmap (proj Finset.univ) :=
    mul_le_mul_of_nonneg_left hD_le hk1_nn
  have hfinal :
      ((k : ℝ) - 1) * (Hmap D - Hmap E) ≤
        ∑ i : Fin k, Hmap (fun a => x a + (r i : ℝ) * y a) := by
    linarith
  exact hfinal

private lemma condEntropy_sum {n : ℕ} (w Z g : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) :
    let p (m : ℝ) := ∑ j ∈ Finset.univ.filter (fun j => g j = m), w j
    ∑ m ∈ (Finset.univ.image g).filter (fun m => 0 < p m),
      p m * entropy (fun j => if g j = m then w j / p m else 0) Z =
    (-∑ v ∈ Finset.univ.image (fun j => (Z j, g j)),
      (∑ j ∈ Finset.univ.filter (fun j => (Z j, g j) = v), w j) *
        Real.log (∑ j ∈ Finset.univ.filter (fun j => (Z j, g j) = v), w j)) -
    entropy w g := by
  intro p
  set Gpos := (Finset.univ.image g).filter (fun m => 0 < p m)
  set A := Finset.univ.image Z
  set G := Finset.univ.image g
  let q (z m : ℝ) : ℝ := ∑ j ∈ Finset.univ.filter (fun j => (Z j, g j) = (z, m)), w j
  have hq_nn : ∀ z m, 0 ≤ q z m := fun z m => Finset.sum_nonneg fun j _ => hw j
  have hq_sum : ∀ m, ∑ z ∈ A, q z m = p m := by
    intro m
    have h1 : ∀ z ∈ A,
        Finset.univ.filter (fun j => (Z j, g j) = (z, m)) =
        (Finset.univ.filter (fun j => g j = m)).filter (fun j => Z j = z) := by
      intro z _
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      tauto
    dsimp only [q, p]
    rw [Finset.sum_congr rfl (fun z hz => by rw [h1 z hz])]
    exact Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_image_of_mem Z (Finset.mem_univ j)) w
  have hterm : ∀ m ∈ Gpos,
      p m * entropy (fun j => if g j = m then w j / p m else 0) Z =
      (-∑ z ∈ A, q z m * Real.log (q z m)) + p m * Real.log (p m) := by
    intro m hm
    have hpm : 0 < p m := (Finset.mem_filter.mp hm).2
    unfold entropy
    have hmass : ∀ z ∈ A,
        ∑ j ∈ Finset.univ.filter (fun j => Z j = z), (if g j = m then w j / p m else 0) =
        q z m / p m := by
      intro z _
      rw [← Finset.sum_filter, Finset.sum_div]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    have hsum_eq :
        p m * (-∑ z ∈ A,
          (∑ j ∈ Finset.univ.filter (fun j => Z j = z), (if g j = m then w j / p m else 0)) *
            Real.log (∑ j ∈ Finset.univ.filter (fun j => Z j = z),
              (if g j = m then w j / p m else 0))) =
        -∑ z ∈ A, (q z m * Real.log (q z m) - q z m * Real.log (p m)) := by
      rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [hmass z hz]
      rcases eq_or_lt_of_le (hq_nn z m) with h0 | hpos
      · rw [← h0]; simp
      · rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hpm)]
        field_simp [ne_of_gt hpm]
    rw [hsum_eq, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum m]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hG_eq : ∑ m ∈ Gpos, p m * Real.log (p m) = -entropy w g := by
    unfold entropy
    rw [neg_neg]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
    have hp_nn : 0 ≤ p m := Finset.sum_nonneg fun j _ => hw j
    have hp0 : p m = 0 := by
      have : ¬ 0 < p m := fun hpos => hnot (Finset.mem_filter.mpr ⟨hm, hpos⟩)
      linarith
    simp only [hp0, zero_mul]
  have hJoint_eq :
      ∑ m ∈ Gpos, (-∑ z ∈ A, q z m * Real.log (q z m)) =
      -∑ v ∈ Finset.univ.image (fun j => (Z j, g j)),
        (∑ j ∈ Finset.univ.filter (fun j => (Z j, g j) = v), w j) *
          Real.log (∑ j ∈ Finset.univ.filter (fun j => (Z j, g j) = v), w j) := by
    rw [Finset.sum_neg_distrib]
    congr 1
    have hG_all :
        ∑ m ∈ Gpos, ∑ z ∈ A, q z m * Real.log (q z m) =
        ∑ m ∈ G, ∑ z ∈ A, q z m * Real.log (q z m) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
      have hp_nn : 0 ≤ p m := Finset.sum_nonneg fun j _ => hw j
      have hp0 : p m = 0 := by
        have : ¬ 0 < p m := fun hpos => hnot (Finset.mem_filter.mpr ⟨hm, hpos⟩)
        linarith
      refine Finset.sum_eq_zero fun z hz => ?_
      have hq0 : q z m = 0 := by
        have hle : q z m ≤ ∑ z' ∈ A, q z' m := Finset.single_le_sum (fun z' _ => hq_nn z' m) hz
        linarith [hq_nn z m, hq_sum m]
      rw [hq0, zero_mul]
    rw [hG_all, Finset.sum_comm]
    have hsub : Finset.univ.image (fun j => (Z j, g j)) ⊆ A ×ˢ G := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem Z (Finset.mem_univ j), Finset.mem_image_of_mem g (Finset.mem_univ j)⟩
    symm
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_product]
    · intro v _ hnot
      have hempty : Finset.univ.filter (fun j => (Z j, g j) = v) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq
        exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)
      simp only [hempty, Finset.sum_empty, zero_mul]
  rw [hJoint_eq, hG_eq]
  ring

private theorem piecewiseEigenspaceShearer {n k : ℕ} (hk : 0 < k)
    (r : Fin k → ℚ) (hr : Function.Injective r) (hs : ∀ i, r i ≠ -1)
    (w x y g : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (T : ℝ → (ℝ →ₗ[ℚ] ℝ)) :
    ((k : ℝ) - 1) *
      (entropy w (fun j => x j - y j) -
        (entropy w g + entropy w (fun j => y j - T (g j) (x j - y j)))) ≤
      ∑ i : Fin k, entropy w (fun j => x j + (r i : ℝ) * y j) := by
  let p (m : ℝ) : ℝ := ∑ j ∈ Finset.univ.filter (fun j => g j = m), w j
  let Gpos : Finset ℝ := (Finset.univ.image g).filter (fun m => 0 < p m)
  let D : Fin n → ℝ := fun j => x j - y j
  let E : Fin n → ℝ := fun j => y j - T (g j) (D j)
  let Hpair (Z : Fin n → ℝ) : ℝ :=
    -∑ v ∈ Finset.univ.image (fun j => (Z j, g j)),
      (∑ j ∈ Finset.univ.filter (fun j => (Z j, g j) = v), w j) *
        Real.log (∑ j ∈ Finset.univ.filter (fun j => (Z j, g j) = v), w j)
  have hfiber : ∀ m ∈ Gpos,
      let wm : Fin n → ℝ := fun j => if g j = m then w j / p m else 0
      p m * (((k : ℝ) - 1) * (entropy wm D - entropy wm E)) ≤
      p m * ∑ i : Fin k, entropy wm (fun j => x j + (r i : ℝ) * y j) := by
    intro m hm_mem
    have hpm : 0 < p m := (Finset.mem_filter.mp hm_mem).2
    let wm : Fin n → ℝ := fun j => if g j = m then w j / p m else 0
    have hwm_nn : ∀ a, 0 ≤ wm a := by
      intro a; dsimp only [wm]; split_ifs
      · exact div_nonneg (hw a) (le_of_lt hpm)
      · exact le_refl 0
    have hwm_sum : ∑ a, wm a = 1 := by
      dsimp only [wm]
      rw [← Finset.sum_filter, ← Finset.sum_div]
      exact div_self (ne_of_gt hpm)
    have hsh := eigenspaceShearer hk r hr hs wm x y hwm_nn hwm_sum (T m)
    have hEm : entropy wm (fun j => y j - T m (D j)) = entropy wm E := by
      unfold entropy
      congr 1
      have hmass_eq : ∀ z : ℝ,
          ∑ j ∈ Finset.univ.filter (fun j => y j - T m (D j) = z), wm j =
          ∑ j ∈ Finset.univ.filter (fun j => E j = z), wm j := by
        intro z
        rw [← Finset.sum_filter_ne_zero (s := Finset.univ.filter (fun j => y j - T m (D j) = z))]
        rw [← Finset.sum_filter_ne_zero (s := Finset.univ.filter (fun j => E j = z))]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hz, hne⟩
          have hgm : g j = m := by by_contra h; exact hne (by simp [wm, h])
          exact ⟨by dsimp only [E]; rw [hgm]; exact hz, hne⟩
        · rintro ⟨hz, hne⟩
          have hgm : g j = m := by by_contra h; exact hne (by simp [wm, h])
          exact ⟨by dsimp only [E] at hz; rw [← hgm]; exact hz, hne⟩
      have hsub1 : Finset.univ.image (fun j => y j - T m (D j)) ⊆
          Finset.univ.image (fun j => y j - T m (D j)) ∪ Finset.univ.image E :=
        Finset.subset_union_left
      have hsub2 : Finset.univ.image E ⊆
          Finset.univ.image (fun j => y j - T m (D j)) ∪ Finset.univ.image E :=
        Finset.subset_union_right
      calc
        ∑ z ∈ Finset.univ.image (fun j => y j - T m (D j)),
            (∑ j ∈ Finset.univ.filter (fun j => y j - T m (D j) = z), wm j) *
              Real.log (∑ j ∈ Finset.univ.filter (fun j => y j - T m (D j) = z), wm j)
          = ∑ z ∈ Finset.univ.image (fun j => y j - T m (D j)) ∪ Finset.univ.image E,
              (∑ j ∈ Finset.univ.filter (fun j => y j - T m (D j) = z), wm j) *
                Real.log (∑ j ∈ Finset.univ.filter (fun j => y j - T m (D j) = z), wm j) := by
            refine Finset.sum_subset hsub1 fun z _ hnot => ?_
            have hempty : Finset.univ.filter (fun j => y j - T m (D j) = z) = ∅ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              intro heq; exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)
            simp only [hempty, Finset.sum_empty, zero_mul]
        _ = ∑ z ∈ Finset.univ.image (fun j => y j - T m (D j)) ∪ Finset.univ.image E,
              (∑ j ∈ Finset.univ.filter (fun j => E j = z), wm j) *
                Real.log (∑ j ∈ Finset.univ.filter (fun j => E j = z), wm j) :=
            Finset.sum_congr rfl fun z _ => by rw [hmass_eq z]
        _ = ∑ z ∈ Finset.univ.image E,
              (∑ j ∈ Finset.univ.filter (fun j => E j = z), wm j) *
                Real.log (∑ j ∈ Finset.univ.filter (fun j => E j = z), wm j) := by
            refine (Finset.sum_subset hsub2 fun z _ hnot => ?_).symm
            have hempty : Finset.univ.filter (fun j => E j = z) = ∅ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              intro heq; exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)
            simp only [hempty, Finset.sum_empty, zero_mul]
    rw [hEm] at hsh
    exact mul_le_mul_of_nonneg_left hsh (le_of_lt hpm)
  have hsum := Finset.sum_le_sum hfiber
  have hL :
      ∑ m ∈ Gpos, p m * (((k : ℝ) - 1) *
        (entropy (fun j => if g j = m then w j / p m else 0) D -
          entropy (fun j => if g j = m then w j / p m else 0) E)) =
      ((k : ℝ) - 1) * (Hpair D - Hpair E) := by
    have h1 : ∀ m ∈ Gpos,
        p m * (((k : ℝ) - 1) *
          (entropy (fun j => if g j = m then w j / p m else 0) D -
            entropy (fun j => if g j = m then w j / p m else 0) E)) =
        ((k : ℝ) - 1) * (p m * entropy (fun j => if g j = m then w j / p m else 0) D -
          p m * entropy (fun j => if g j = m then w j / p m else 0) E) := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib,
      condEntropy_sum w D g hw, condEntropy_sum w E g hw]
    ring
  have hR :
      ∑ m ∈ Gpos, p m * ∑ i : Fin k,
        entropy (fun j => if g j = m then w j / p m else 0) (fun j => x j + (r i : ℝ) * y j) =
      ∑ i : Fin k, (Hpair (fun j => x j + (r i : ℝ) * y j) - entropy w g) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact condEntropy_sum w (fun j => x j + (r i : ℝ) * y j) g hw
  have hpair_sub : ∀ Z : Fin n → ℝ, Hpair Z ≤ entropy w Z + entropy w g := by
    intro Z
    have hsm := H_submodular w hw Z g (fun _ => ())
    have hc0 := H_const w hm
    have h1 : (-∑ v ∈ Finset.univ.image (fun j => (Z j, g j, ())),
        (∑ j ∈ Finset.univ.filter (fun j => (Z j, g j, ()) = v), w j) *
          Real.log (∑ j ∈ Finset.univ.filter (fun j => (Z j, g j, ()) = v), w j)) = Hpair Z :=
      H_congr_fibers w _ _ (fun _ _ => by simp)
    have h2 : (-∑ v ∈ Finset.univ.image (fun j => (Z j, ())),
        (∑ j ∈ Finset.univ.filter (fun j => (Z j, ()) = v), w j) *
          Real.log (∑ j ∈ Finset.univ.filter (fun j => (Z j, ()) = v), w j)) = entropy w Z :=
      H_congr_fibers w _ _ (fun _ _ => by simp)
    have h3 : (-∑ v ∈ Finset.univ.image (fun j => (g j, ())),
        (∑ j ∈ Finset.univ.filter (fun j => (g j, ()) = v), w j) *
          Real.log (∑ j ∈ Finset.univ.filter (fun j => (g j, ()) = v), w j)) = entropy w g :=
      H_congr_fibers w _ _ (fun _ _ => by simp)
    linarith
  have hD_le : entropy w D ≤ Hpair D :=
    H_le_of_factor w hw D (fun j => (D j, g j)) fun _ _ h => (Prod.mk.inj h).1
  have hE_le : Hpair E ≤ entropy w E + entropy w g := hpair_sub E
  have hR_le : ∑ i : Fin k, (Hpair (fun j => x j + (r i : ℝ) * y j) - entropy w g) ≤
      ∑ i : Fin k, entropy w (fun j => x j + (r i : ℝ) * y j) := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [hpair_sub (fun j => x j + (r i : ℝ) * y j)]
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hmul_DE :
      ((k : ℝ) - 1) * (entropy w D - (entropy w g + entropy w E)) ≤
      ((k : ℝ) - 1) * (Hpair D - Hpair E) :=
    mul_le_mul_of_nonneg_left (by linarith) hk1_nn
  linarith

private lemma compressSupport {n : ℕ} (w d : Fin n → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1) :
    ∃ (n' : ℕ) (w' d' : Fin n' → ℝ),
      (∀ a, 0 < w' a) ∧ (∑ a, w' a = 1) ∧ Function.Injective d' ∧
      ∀ g : ℝ → ℝ, entropy w (fun j => g (d j)) = entropy w' (fun a => g (d' a)) := by
  let mass (z : ℝ) : ℝ := ∑ j ∈ Finset.univ.filter (fun j => d j = z), w j
  let S : Finset ℝ := (Finset.univ.image d).filter (fun z => 0 < mass z)
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let d' : Fin S.card → ℝ := fun a => (e a).1
  let w' : Fin S.card → ℝ := fun a => mass (d' a)
  have hw'_pos : ∀ a, 0 < w' a := fun a => (Finset.mem_filter.mp (e a).2).2
  have hd'_inj : Function.Injective d' := fun a b hab => e.injective (Subtype.ext hab)
  have hmass_zero : ∀ z ∈ Finset.univ.image d, z ∉ S → mass z = 0 := by
    intro z hz hnot
    have hnn : 0 ≤ mass z := Finset.sum_nonneg fun j _ => hw j
    have hnotpos : ¬ 0 < mass z := fun hpos => hnot (Finset.mem_filter.mpr ⟨hz, hpos⟩)
    linarith
  have hw'_sum : ∑ a : Fin S.card, w' a = 1 := by
    calc
      ∑ a : Fin S.card, w' a
        = ∑ z : S, mass z.1 := Fintype.sum_equiv e _ (fun z : S => mass z.1) (fun _ => rfl)
      _ = ∑ z ∈ S, mass z := Finset.sum_coe_sort S mass
      _ = ∑ z ∈ Finset.univ.image d, mass z := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hnot => ?_
            exact hmass_zero z hz hnot
      _ = ∑ j : Fin n, w j :=
            Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_image_of_mem d (Finset.mem_univ j)) w
      _ = 1 := hm
  refine ⟨S.card, w', d', hw'_pos, hw'_sum, hd'_inj, ?_⟩
  intro g
  unfold entropy
  congr 1
  have hmass_g : ∀ v : ℝ,
      ∑ j ∈ Finset.univ.filter (fun j => g (d j) = v), w j =
      ∑ a ∈ Finset.univ.filter (fun a => g (d' a) = v), w' a := by
    intro v
    have hL :
        ∑ j ∈ Finset.univ.filter (fun j => g (d j) = v), w j =
        ∑ z ∈ (Finset.univ.image d).filter (fun z => g z = v), mass z := by
      have h1 : ∀ z ∈ (Finset.univ.image d).filter (fun z => g z = v),
          Finset.univ.filter (fun j => d j = z) =
          (Finset.univ.filter (fun j => g (d j) = v)).filter (fun j => d j = z) := by
        intro z hz
        have hgz : g z = v := (Finset.mem_filter.mp hz).2
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨by rw [h, hgz], h⟩, fun h => h.2⟩
      dsimp only [mass]
      calc
        ∑ j ∈ Finset.univ.filter (fun j => g (d j) = v), w j
          = ∑ z ∈ (Finset.univ.image d).filter (fun z => g z = v),
              ∑ j ∈ (Finset.univ.filter (fun j => g (d j) = v)).filter (fun j => d j = z), w j :=
            (Finset.sum_fiberwise_of_maps_to
              (s := Finset.univ.filter (fun j => g (d j) = v))
              (t := (Finset.univ.image d).filter (fun z => g z = v))
              (g := d)
              (fun j hj => Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem d (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩) w).symm
        _ = ∑ z ∈ (Finset.univ.image d).filter (fun z => g z = v),
              ∑ j ∈ Finset.univ.filter (fun j => d j = z), w j :=
            Finset.sum_congr rfl fun z hz => by rw [← h1 z hz]
    have hM :
        ∑ z ∈ (Finset.univ.image d).filter (fun z => g z = v), mass z =
        ∑ z ∈ S.filter (fun z => g z = v), mass z := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨(Finset.mem_filter.mp hz.1).1, hz.2⟩
      · intro z hz hnot
        simp only [Finset.mem_filter] at hz hnot
        exact hmass_zero z hz.1 (fun hS => hnot ⟨hS, hz.2⟩)
    have hR :
        ∑ a ∈ Finset.univ.filter (fun a => g (d' a) = v), w' a =
        ∑ z ∈ S.filter (fun z => g z = v), mass z := by
      refine Finset.sum_bij (fun a _ => d' a) ?_ ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_filter.mpr ⟨(e a).2, (Finset.mem_filter.mp ha).2⟩
      · intro a₁ _ a₂ _ hEq
        exact hd'_inj hEq
      · intro z hz
        obtain ⟨hzS, hgz⟩ := Finset.mem_filter.mp hz
        refine ⟨e.symm ⟨z, hzS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [d']; simpa using hgz
        · dsimp only [d']; simp
      · intro a _; rfl
    rw [hL, hM, ← hR]
  have himg_sub : Finset.univ.image (fun a => g (d' a)) ⊆ Finset.univ.image (fun j => g (d j)) := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (e a).2).1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by dsimp only [d']; rw [hj]⟩
  refine (Finset.sum_subset himg_sub ?_).symm.trans ?_
  · intro v _ hnot
    have hempty : Finset.univ.filter (fun a => g (d' a) = v) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hga
      exact hnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hga⟩)
    have h0 : ∑ j ∈ Finset.univ.filter (fun j => g (d j) = v), w j = 0 := by
      rw [hmass_g v, hempty, Finset.sum_empty]
    simp only [h0, zero_mul]
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp only [hmass_g v]

/-- Finite functional representation entropy concavity bound: any finite
weighted joint distribution `(x, y)` is bounded in slope-entropy from below by
a convex combination of deterministic functions `f u` of `x - y`. -/
def H1 : Prop :=
  ∀ {n : ℕ} (w x y : Fin n → ℝ),
    (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
    ∃ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → ℝ → ℝ),
      (∀ u, 0 ≤ c u) ∧ (∑ u, c u) = 1 ∧
      ∀ r : ℚ,
        ∑ u : Fin m, c u *
          entropy w (fun j => (x j - y j) + (1 + (r : ℝ)) * f u (x j - y j)) ≤
        entropy w (fun j => x j + (r : ℝ) * y j)

/-- Purely functional, strictly-positive-injective-support, high piecewise
nonlinearity average arithmetic Kakeya bound. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (k : ℕ) (r : Fin k → ℚ), 0 < k ∧ 2 ≤ ε * ((k : ℝ) - 1) ∧
      Function.Injective r ∧ (∀ i, r i ≠ -1) ∧
      ∀ (n : ℕ) (w d : Fin n → ℝ) (f : ℝ → ℝ),
        (∀ a, 0 < w a) → (∑ a, w a) = 1 → Function.Injective d →
        (∀ (g : ℝ → ℝ) (T : ℝ → (ℝ →ₗ[ℚ] ℝ)),
          (ε * ((k : ℝ) - 1) - 1) * entropy w d <
            (1 + ε) * ((k : ℝ) - 1) *
              (entropy w (fun j => g (d j)) +
                entropy w (fun j => f (d j) - T (g (d j)) (d j)))) →
        (k : ℝ) * entropy w d ≤
          (1 + ε) * ∑ i : Fin k, entropy w (fun j => d j + (1 + (r i : ℝ)) * f (d j))

theorem main : H1 → H2 → OMA.R_aist_arithmetic_kakeya_conjecture_R2.H2 := by
  intro h1 h2 ε hε
  obtain ⟨k, r, hk, h2k, hr, hs, hfunc⟩ := h2 ε hε
  refine ⟨k, r, hk, h2k, hr, hs, ?_⟩
  intro n w x y hw hm _
  obtain ⟨m, c, f, hc_nn, hc_sum, hconc⟩ := h1 w x y hw hm
  let D : Fin n → ℝ := fun j => x j - y j
  have hOne : (0 : ℝ) ≤ 1 + ε := by linarith
  have hfiber : ∀ u : Fin m,
      (k : ℝ) * entropy w D ≤
        (1 + ε) * ∑ i : Fin k, entropy w (fun j => D j + (1 + (r i : ℝ)) * f u (D j)) := by
    intro u
    by_cases hlow : ∃ (g : ℝ → ℝ) (T : ℝ → (ℝ →ₗ[ℚ] ℝ)),
        (1 + ε) * ((k : ℝ) - 1) *
          (entropy w (fun j => g (D j)) +
            entropy w (fun j => f u (D j) - T (g (D j)) (D j))) ≤
          (ε * ((k : ℝ) - 1) - 1) * entropy w D
    · obtain ⟨g, T, hT⟩ := hlow
      have hsh := piecewiseEigenspaceShearer hk r hr hs w
        (fun j => D j + f u (D j)) (fun j => f u (D j)) (fun j => g (D j)) hw hm T
      have hD_eq : (fun j => (D j + f u (D j)) - f u (D j)) = D := by ext j; ring
      have hE_eq : (fun j => f u (D j) - T (g (D j)) (D j + f u (D j) - f u (D j))) =
          (fun j => f u (D j) - T (g (D j)) (D j)) := by ext j; simp
      have hZ_eq : ∀ i : Fin k,
          (fun j => (D j + f u (D j)) + (r i : ℝ) * f u (D j)) =
          (fun j => D j + (1 + (r i : ℝ)) * f u (D j)) := by intro i; ext j; ring
      rw [hD_eq, hE_eq] at hsh
      simp_rw [hZ_eq] at hsh
      have hmul := mul_le_mul_of_nonneg_left hsh hOne
      nlinarith only [hT, hmul]
    · obtain ⟨n', w', d', hw'_pos, hw'_sum, hd'_inj, hent_eq⟩ := compressSupport w D hw hm
      have hhigh : ∀ (g : ℝ → ℝ) (T : ℝ → (ℝ →ₗ[ℚ] ℝ)),
          (ε * ((k : ℝ) - 1) - 1) * entropy w' d' <
            (1 + ε) * ((k : ℝ) - 1) *
              (entropy w' (fun a => g (d' a)) +
                entropy w' (fun a => f u (d' a) - T (g (d' a)) (d' a))) := by
        intro g T
        have hnot : ¬ (1 + ε) * ((k : ℝ) - 1) *
            (entropy w (fun j => g (D j)) +
              entropy w (fun j => f u (D j) - T (g (D j)) (D j))) ≤
            (ε * ((k : ℝ) - 1) - 1) * entropy w D := fun h => hlow ⟨g, T, h⟩
        have hlt := lt_of_not_ge hnot
        have h1' : entropy w D = entropy w' d' := hent_eq id
        have h2' : entropy w (fun j => g (D j)) = entropy w' (fun a => g (d' a)) := hent_eq g
        have h3' : entropy w (fun j => f u (D j) - T (g (D j)) (D j)) =
            entropy w' (fun a => f u (d' a) - T (g (d' a)) (d' a)) :=
          hent_eq (fun z => f u z - T (g z) z)
        rw [← h1', ← h2', ← h3']
        exact hlt
      have hres := hfunc n' w' d' (f u) hw'_pos hw'_sum hd'_inj hhigh
      have h1' : entropy w D = entropy w' d' := hent_eq id
      have h3' : ∀ i : Fin k,
          entropy w (fun j => D j + (1 + (r i : ℝ)) * f u (D j)) =
          entropy w' (fun a => d' a + (1 + (r i : ℝ)) * f u (d' a)) :=
        fun i => hent_eq (fun z => z + (1 + (r i : ℝ)) * f u z)
      rw [h1']
      simp_rw [h3']
      exact hres
  have havg : (k : ℝ) * entropy w D ≤
      (1 + ε) * ∑ i : Fin k, entropy w (fun j => x j + (r i : ℝ) * y j) := by
    have hsum_u :
        ∑ u : Fin m, c u * ((k : ℝ) * entropy w D) ≤
        ∑ u : Fin m, c u *
          ((1 + ε) * ∑ i : Fin k, entropy w (fun j => D j + (1 + (r i : ℝ)) * f u (D j))) :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hfiber u) (hc_nn u)
    have hlhs : ∑ u : Fin m, c u * ((k : ℝ) * entropy w D) = (k : ℝ) * entropy w D := by
      rw [← Finset.sum_mul, hc_sum, one_mul]
    have hrhs_swap :
        ∑ u : Fin m, c u *
          ((1 + ε) * ∑ i : Fin k, entropy w (fun j => D j + (1 + (r i : ℝ)) * f u (D j))) =
        (1 + ε) * ∑ i : Fin k, ∑ u : Fin m, c u *
          entropy w (fun j => D j + (1 + (r i : ℝ)) * f u (D j)) := by
      have h1 : ∀ u : Fin m,
          c u * ((1 + ε) * ∑ i : Fin k, entropy w (fun j => D j + (1 + (r i : ℝ)) * f u (D j))) =
          (1 + ε) * ∑ i : Fin k, c u * entropy w (fun j => D j + (1 + (r i : ℝ)) * f u (D j)) := by
        intro u
        rw [← mul_assoc, mul_comm (c u) (1 + ε), mul_assoc, Finset.mul_sum]
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hconc_sum :
        ∑ i : Fin k, ∑ u : Fin m, c u *
          entropy w (fun j => D j + (1 + (r i : ℝ)) * f u (D j)) ≤
        ∑ i : Fin k, entropy w (fun j => x j + (r i : ℝ) * y j) :=
      Finset.sum_le_sum fun i _ => hconc (r i)
    have hmul_conc := mul_le_mul_of_nonneg_left hconc_sum hOne
    linarith
  let H (i : Fin k) := entropy w (fun j => x j + (r i : ℝ) * y j)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ H hne
  refine ⟨i, ?_⟩
  have hsum : ∑ j : Fin k, H j ≤ (k : ℝ) * H i := by
    calc
      ∑ j : Fin k, H j ≤ ∑ _ : Fin k, H i := Finset.sum_le_sum hi
      _ = (k : ℝ) * H i := by simp
  have hmul : (k : ℝ) * entropy w D ≤ (k : ℝ) * ((1 + ε) * H i) := by
    calc
      (k : ℝ) * entropy w D ≤ (1 + ε) * ∑ j : Fin k, H j := havg
      _ ≤ (1 + ε) * ((k : ℝ) * H i) := mul_le_mul_of_nonneg_left hsum hOne
      _ = (k : ℝ) * ((1 + ε) * H i) := by ring
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mp hmul

end OMA.R_aist_arithmetic_kakeya_conjecture_R2_H2_R1
