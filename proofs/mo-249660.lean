import OMAStatements.S_mo_249660
open OMA.S_mo_249660

open Finset

lemma mo249660_difference {n m : ℕ} (E : Edges n m) (f : Label n m)
    (k : Fin (m + 1)) (hs : separated E f k) :
    Function.Injective (diff E f) ↔ univ.image (diff E f) = Icc 1 m := by
  classical
  have hsub : univ.image (diff E f) ⊆ Icc 1 m := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    apply Finset.mem_Icc.mpr
    have hi : min (f (E i).1) (f (E i).2) ≤ k ∧
        k < max (f (E i).1) (f (E i).2) := hs i
    have hne : (f (E i).1).val ≠ (f (E i).2).val := by
      intro he
      have hf : f (E i).1 = f (E i).2 := Fin.ext he
      rw [hf, min_self, max_self] at hi
      exact (not_lt_of_ge hi.1) hi.2
    have ha := (f (E i).1).isLt
    have hb := (f (E i).2).isLt
    unfold diff Nat.dist
    omega
  have hcard : (Icc 1 m).card = m := by
    rw [Nat.card_Icc]
    omega
  constructor
  · intro hinj
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ hinj, hcard]
    simp
  · intro heq
    have hc : (univ.image (diff E f)).card = (univ : Finset (Fin m)).card := by
      rw [heq, hcard]
      simp
    have hinj := Finset.card_image_iff.mp hc
    intro i j hij
    exact hinj (Finset.mem_univ i) (Finset.mem_univ j) hij

lemma mo249660_alpha {n m : ℕ} (E : Edges n m) (f : Label n m) (k : Fin (m + 1)) :
    alpha E f k ↔
      Function.Injective f ∧ separated E f k ∧ univ.image (diff E f) = Icc 1 m := by
  constructor
  · rintro ⟨hf, hs, hd⟩
    exact ⟨hf, hs, (mo249660_difference E f k hs).mp hd⟩
  · rintro ⟨hf, hs, hd⟩
    exact ⟨hf, hs, (mo249660_difference E f k hs).mpr hd⟩

lemma mo249660_search {A : Type} [Fintype A] (q : A → Bool) :
    search q = true ↔ ∃ a, q a = true := by
  unfold search
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_249660.main := by
  constructor
  · intro n m E f k
    exact mo249660_alpha E f k
  · intro n m hm E D
    unfold test
    simp only [mo249660_search, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    constructor
    · rintro ⟨f, k, hf, hs, hd, p, hp, hD⟩
      let e : Equiv.Perm (Host m) := Equiv.ofBijective p ⟨hp, (Finite.injective_iff_surjective).mp hp⟩
      refine ⟨f, k, e, (mo249660_alpha E f k).mpr ⟨hf, hs, hd⟩, ?_⟩
      intro B
      change B ∈ D ↔ ∃ t, translated E f p t = B
      rw [← hD]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
    · rintro ⟨f, k, p, hf, hD⟩
      obtain ⟨hi, hs, hd⟩ := (mo249660_alpha E f k).mp hf
      refine ⟨f, k, hi, hs, hd, p, p.injective, ?_⟩
      ext B
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using (hD B).symm
