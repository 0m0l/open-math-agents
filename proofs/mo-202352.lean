import OMAStatements.S_mo_202352
import Mathlib

open Finset

namespace OMA.P202352

open OMA.S_mo_202352

lemma card_lt_fin {k : ℕ} (i : Fin k) : (univ.filter (fun i' : Fin k => i' < i)).card = i := by
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]

lemma rank_lt' (s : Finset ℕ) {x y : ℕ} (hx : x ∈ s) (hxy : x < y) :
    lineRank s x < lineRank s y := by
  unfold lineRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp [hx, hxy], by simp⟩
  · intro z hz
    simp only [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩

lemma rank_inj (s : Finset ℕ) {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s)
    (h : lineRank s x = lineRank s y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (rank_lt' s hx hxy).ne
  · exact hxy
  · exact absurd h (rank_lt' s hy hxy).ne'

lemma rank_image {k : ℕ} (r : Fin k → ℕ) (hr : StrictMono r) (i : Fin k) :
    lineRank (univ.image r) (r i) = i := by
  unfold lineRank
  have : (univ.image r).filter (fun j => j < r i) =
      (univ.filter (fun i' : Fin k => i' < i)).image r := by
    ext z
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩
      exact ⟨a, hr.lt_iff_lt.mp h, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, hr ha⟩
  rw [this, card_image_of_injective _ hr.injective, card_lt_fin]

lemma le_strictMono {k : ℕ} (r : Fin k → ℕ) (hr : StrictMono r) (i : Fin k) : (i : ℕ) ≤ r i := by
  have h : (univ.filter (fun i' : Fin k => i' < i)).image r ⊆ range (r i) := by
    intro z hz
    simp only [mem_image, mem_filter, mem_univ, true_and] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact mem_range.mpr (hr ha)
  have := card_le_card h
  rwa [card_image_of_injective _ hr.injective, card_range, card_lt_fin] at this

end OMA.P202352

open OMA.P202352 OMA.S_mo_202352 in
theorem OMA.solution : type_of% @OMA.S_mo_202352.main := by
  intro D k l P hP
  refine ⟨⟨?_, ?_⟩, fun hY => ⟨?_, ?_⟩⟩
  · rintro ⟨S, hSD, hcomp⟩
    have hmem : ∀ i j, (i, j) ∈ P → ∃ p ∈ S,
        lineRank (S.image Prod.fst) p.1 = i ∧ lineRank (S.image Prod.snd) p.2 = j := by
      intro i j hij
      have h1 : ((i : ℕ), (j : ℕ)) ∈ compress S := by
        rw [hcomp]; exact mem_image.mpr ⟨(i, j), hij, rfl⟩
      obtain ⟨p, hpS, hp⟩ := mem_image.mp h1
      exact ⟨p, hpS, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩
    have hrow : ∀ i : Fin k, ∃ x ∈ S.image Prod.fst, lineRank (S.image Prod.fst) x = i := by
      intro i
      obtain ⟨j, hij⟩ := hP.1 i
      obtain ⟨p, hpS, h1, _⟩ := hmem i j hij
      exact ⟨p.1, mem_image_of_mem _ hpS, h1⟩
    have hcol : ∀ j : Fin l, ∃ y ∈ S.image Prod.snd, lineRank (S.image Prod.snd) y = j := by
      intro j
      obtain ⟨i, hij⟩ := hP.2 j
      obtain ⟨p, hpS, _, h2⟩ := hmem i j hij
      exact ⟨p.2, mem_image_of_mem _ hpS, h2⟩
    choose r hrR hrk using hrow
    choose c hcC hck using hcol
    have smono : ∀ {m : ℕ} (s : Finset ℕ) (f : Fin m → ℕ), (∀ a, f a ∈ s) →
        (∀ a, lineRank s (f a) = a) → StrictMono f := by
      intro m s f hfs hfk a b hab
      rcases lt_trichotomy (f a) (f b) with h | h | h
      · exact h
      · have := congrArg Fin.val (Fin.ext_iff.mpr ((hfk a).symm.trans (h ▸ hfk b)))
        exact absurd (Fin.ext this) hab.ne
      · have := rank_lt' s (hfs b) h
        rw [hfk a, hfk b] at this
        exact absurd hab (not_lt.mpr (le_of_lt (by exact_mod_cast this)))
    refine ⟨r, c, smono _ r hrR hrk, smono _ c hcC hck, fun i j hij => ?_⟩
    obtain ⟨p, hpS, h1, h2⟩ := hmem i j hij
    have e1 : p.1 = r i := rank_inj _ (mem_image_of_mem _ hpS) (hrR i) (h1.trans (hrk i).symm)
    have e2 : p.2 = c j := rank_inj _ (mem_image_of_mem _ hpS) (hcC j) (h2.trans (hck j).symm)
    rw [← e1, ← e2]
    exact hSD hpS
  · rintro ⟨r, c, hr, hc, hrc⟩
    refine ⟨P.image (fun p => (r p.1, c p.2)), ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hx
      exact hrc i j hij
    · have hR : (P.image (fun p => (r p.1, c p.2))).image Prod.fst = univ.image r := by
        ext x
        simp only [mem_image, mem_univ, true_and, Prod.exists]
        constructor
        · rintro ⟨a, b, ⟨i, j, hij, h⟩, rfl⟩
          exact ⟨i, (Prod.mk.inj h).1⟩
        · rintro ⟨i, rfl⟩
          obtain ⟨j, hij⟩ := hP.1 i
          exact ⟨r i, c j, ⟨i, j, hij, rfl⟩, rfl⟩
      have hC : (P.image (fun p => (r p.1, c p.2))).image Prod.snd = univ.image c := by
        ext x
        simp only [mem_image, mem_univ, true_and, Prod.exists]
        constructor
        · rintro ⟨a, b, ⟨i, j, hij, h⟩, rfl⟩
          exact ⟨j, (Prod.mk.inj h).2⟩
        · rintro ⟨j, rfl⟩
          obtain ⟨i, hij⟩ := hP.2 j
          exact ⟨r i, c j, ⟨i, j, hij, rfl⟩, rfl⟩
      unfold compress toCells
      rw [hR, hC, image_image]
      refine image_congr fun p _ => ?_
      simp only [Function.comp_apply]
      rw [rank_image r hr, rank_image c hc]
  · rintro ⟨r, c, hr, hc, hrc⟩ x hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hx
    exact hY (hrc i j hij) (le_strictMono r hr i) (le_strictMono c hc j)
  · intro hsub
    refine ⟨fun i => i.val, fun j => j.val, Fin.val_strictMono, Fin.val_strictMono,
      fun i j hij => hsub (mem_image.mpr ⟨(i, j), hij, rfl⟩)⟩
