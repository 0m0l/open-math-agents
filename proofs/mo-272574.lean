import OMAStatements.S_mo_272574
import Mathlib

namespace W270A
open OMA.S_mo_272574

lemma exists_list {G : Type} [Group G] (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hc : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g := by
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hc]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l1, h1, p1⟩ := hx
    obtain ⟨l2, h2, p2⟩ := hy
    refine ⟨l1 ++ l2, ?_, by simp [p1, p2]⟩
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · exact h1 s h
    · exact h2 s h
  | inv x _ hx =>
    obtain ⟨l, h, p⟩ := hx
    refine ⟨(l.map (fun t => t⁻¹)).reverse, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_reverse, List.mem_map] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      exact hS t (h t ht)
    · rw [← p, List.prod_inv_reverse]

lemma wordLen_spec {G : Type} [Group G] (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hc : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ l : List G, l.length = wordLen S g ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g := by
  obtain ⟨l, h1, h2⟩ := exists_list S hS hc g
  have hne : {r : ℕ | ∃ l : List G, l.length = r ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g}.Nonempty :=
    ⟨l.length, l, rfl, h1, h2⟩
  exact Nat.sInf_mem hne

lemma wordLen_le {G : Type} [Group G] (S : Finset G) (g : G) (l : List G)
    (h1 : ∀ s ∈ l, s ∈ S) (h2 : l.prod = g) : wordLen S g ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, h1, h2⟩

lemma ball_finite {G : Type} [Group G] (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hc : Subgroup.closure (S : Set G) = ⊤) (k : ℕ) : (wordBall S k).Finite := by
  refine ((List.finite_length_le S k).image
    (fun l : List S => (l.map Subtype.val).prod)).subset ?_
  intro h hh
  obtain ⟨l, hl, h1, h2⟩ := wordLen_spec S hS hc h
  refine ⟨l.pmap Subtype.mk h1, ?_, ?_⟩
  · show (l.pmap Subtype.mk h1).length ≤ k
    rw [List.length_pmap, hl]; exact hh
  · simp only
    rw [List.map_pmap]
    simp [h2]

lemma decomp {G : Type} [Group G] (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hc : Subgroup.closure (S : Set G) = ⊤) (m : ℕ) (hm : 0 < m) (h : G) :
    ∃ a b : G, wordLen S a = m * (wordLen S h / m) ∧ wordLen S b ≤ m - 1 ∧ a * b = h := by
  obtain ⟨l, hl, h1, h2⟩ := wordLen_spec S hS hc h
  set r := wordLen S h
  set q := m * (r / m) with hq
  have hqr : q ≤ r := Nat.mul_div_le r m
  have hrq : r - q ≤ m - 1 := by
    have := Nat.mod_lt r hm
    have h3 : r - q = r % m := by
      have := Nat.mod_add_div r m
      omega
    omega
  refine ⟨(l.take q).prod, (l.drop q).prod, ?_, ?_, ?_⟩
  · apply le_antisymm
    · calc wordLen S (l.take q).prod ≤ (l.take q).length :=
            wordLen_le S _ _ (fun s hs => h1 s (List.mem_of_mem_take hs)) rfl
        _ = q := by rw [List.length_take]; omega
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨la, hla, ha1, ha2⟩ := wordLen_spec S hS hc (l.take q).prod
      have := wordLen_le S h (la ++ l.drop q)
        (by
          intro s hs
          rcases List.mem_append.1 hs with hh | hh
          · exact ha1 s hh
          · exact h1 s (List.mem_of_mem_drop hh))
        (by rw [List.prod_append, ha2, List.prod_take_mul_prod_drop, h2])
      rw [List.length_append, List.length_drop, hla] at this
      omega
  · calc wordLen S (l.drop q).prod ≤ (l.drop q).length :=
          wordLen_le S _ _ (fun s hs => h1 s (List.mem_of_mem_drop hs)) rfl
      _ = r - q := by rw [List.length_drop, hl]
      _ ≤ m - 1 := hrq
  · rw [List.prod_take_mul_prod_drop, h2]

end W270A

open OMA.S_mo_272574 W270A in
theorem OMA.solution : type_of% @OMA.S_mo_272574.main := by
  intro G _ S hS hc _ m hm
  have hm0 : 0 < m := by omega
  set B := wordBall S (m - 1)
  have hBf : B.Finite := ball_finite S hS hc _
  have h1 : ∀ k, (1 : G) ∈ wordBall S k := by
    intro k
    show wordLen S 1 ≤ k
    have := wordLen_le S (1 : G) [] (by simp) (by simp)
    simp at this
    omega
  have hBpos : 0 < B.ncard := Set.ncard_pos hBf |>.2 ⟨1, h1 _⟩
  refine ⟨(B.ncard : ℝ), by exact_mod_cast hBpos, ?_⟩
  intro g k
  set Bk := wordBall S k
  set A := sphereUnion S m
  have hBkf : Bk.Finite := ball_finite S hS hc k
  have hT : (Bk ∩ A).Finite := hBkf.subset Set.inter_subset_left
  have hNpos : 0 < Bk.ncard := Set.ncard_pos hBkf |>.2 ⟨1, h1 _⟩
  have hsub : Bk ⊆ (fun p : G × G => p.1 * p.2) '' ((Bk ∩ A) ×ˢ B) := by
    intro h hh
    obtain ⟨a, b, ha, hb, hab⟩ := decomp S hS hc m hm0 h
    refine ⟨(a, b), ⟨⟨?_, ⟨wordLen S h / m, ha⟩⟩, hb⟩, hab⟩
    show wordLen S a ≤ k
    rw [ha]
    exact le_trans (Nat.mul_div_le _ _) hh
  have hNle : Bk.ncard ≤ (Bk ∩ A).ncard * B.ncard := by
    calc Bk.ncard ≤ ((fun p : G × G => p.1 * p.2) '' ((Bk ∩ A) ×ˢ B)).ncard :=
          Set.ncard_le_ncard hsub ((hT.prod hBf).image _)
      _ ≤ ((Bk ∩ A) ×ˢ B).ncard := Set.ncard_image_le (hT.prod hBf)
      _ = (Bk ∩ A).ncard * B.ncard := Set.ncard_prod
  have hXle : ((fun h => g * h) '' Bk ∩ A).ncard ≤ Bk.ncard := by
    calc ((fun h => g * h) '' Bk ∩ A).ncard ≤ ((fun h => g * h) '' Bk).ncard :=
          Set.ncard_le_ncard Set.inter_subset_left (hBkf.image _)
      _ = Bk.ncard := Set.ncard_image_of_injective _ (mul_right_injective g)
  have hN : (0 : ℝ) < Bk.ncard := by exact_mod_cast hNpos
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hN]
  have : (((fun h => g * h) '' Bk ∩ A).ncard : ℝ) ≤ Bk.ncard := by exact_mod_cast hXle
  have h2 : (Bk.ncard : ℝ) ≤ (Bk ∩ A).ncard * B.ncard := by exact_mod_cast hNle
  linarith
