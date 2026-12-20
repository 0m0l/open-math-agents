import OMAStatements.S_mo_249660
import Mathlib

open Finset

theorem Ysearch {A : Type} [Fintype A] (q : A → Bool) :
    OMA.S_mo_249660.search q = true ↔ ∃ a, q a = true := by
  unfold OMA.S_mo_249660.search
  simp [Finset.Nonempty]

theorem Yp1 {n m : ℕ} (E : OMA.S_mo_249660.Edges n m) (f : OMA.S_mo_249660.Label n m) (k : Fin (m+1)) :
    OMA.S_mo_249660.alpha E f k ↔ Function.Injective f ∧ OMA.S_mo_249660.separated E f k ∧
      univ.image (OMA.S_mo_249660.diff E f) = Icc 1 m := by
  unfold OMA.S_mo_249660.alpha
  constructor
  · rintro ⟨hf, hs, hd⟩
    refine ⟨hf, hs, ?_⟩
    have hsub : univ.image (OMA.S_mo_249660.diff E f) ⊆ Icc 1 m := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.1 hy
      have h := hs i
      simp only at h
      unfold OMA.S_mo_249660.diff
      rw [mem_Icc]
      have h1 := (f (E i).1).isLt
      have h2 := (f (E i).2).isLt
      have hne : (f (E i).1).val ≠ (f (E i).2).val := by
        intro he
        have : f (E i).1 = f (E i).2 := Fin.ext he
        rw [this, min_self, max_self] at h
        exact absurd (lt_of_le_of_lt h.1 h.2) (lt_irrefl _)
      constructor
      · rcases Nat.lt_or_gt_of_ne hne with hl | hl
        · rw [Nat.dist_eq_sub_of_le hl.le]; omega
        · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hl.le]; omega
      · rcases le_total (f (E i).1).val (f (E i).2).val with hl | hl
        · rw [Nat.dist_eq_sub_of_le hl]; omega
        · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hl]; omega
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ hd]
    simp
  · rintro ⟨hf, hs, hd⟩
    refine ⟨hf, hs, ?_⟩
    have hc : (univ.image (OMA.S_mo_249660.diff E f)).card = (univ : Finset (Fin m)).card := by
      rw [hd]; simp
    intro a b hab
    exact (Finset.card_image_iff.1 hc) (mem_univ a) (mem_univ b) hab

theorem OMA.solution : type_of% @OMA.S_mo_249660.main := by
  refine ⟨fun E f k => Yp1 E f k, fun {n m} _ E D => ?_⟩
  unfold OMA.S_mo_249660.test
  simp only [Ysearch, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨f, k, ⟨⟨hf, hs⟩, hd⟩, p, hp, hD⟩
    have hbij : Function.Bijective p := hp.bijective_of_finite
    refine ⟨f, k, Equiv.ofBijective p hbij, (Yp1 E f k).2 ⟨hf, hs, hd⟩, fun B => ?_⟩
    rw [← hD, mem_image]
    simp
  · rintro ⟨f, k, p, hα, hD⟩
    obtain ⟨hf, hs, hd⟩ := (Yp1 E f k).1 hα
    refine ⟨f, k, ⟨⟨hf, hs⟩, hd⟩, p, p.injective, ?_⟩
    ext B
    rw [hD B, mem_image]
    simp
