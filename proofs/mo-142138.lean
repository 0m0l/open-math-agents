import OMAStatements.S_mo_142138

namespace OMA.S_mo_142138

lemma sq_sub_sq_eq_one {a b : ℤ} (h : a ^ 2 - b ^ 2 = 1) : b = 0 ∧ (a = 1 ∨ a = -1) := by
  have h' : (a - b) * (a + b) = 1 := by linear_combination h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma decomp (g : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) (v : ℤ × ℤ) :
    g v = v.1 • g (1, 0) + v.2 • g (0, 1) := by
  calc g v = g (v.1 • ((1 : ℤ), (0 : ℤ)) + v.2 • ((0 : ℤ), (1 : ℤ))) := by
        congr 1; ext <;> simp
    _ = v.1 • g (1, 0) + v.2 • g (0, 1) := by rw [map_add, map_smul, map_smul]

lemma part1 (g : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) : PreservesQ g ↔
      ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        ∀ v, g v = (s * v.1, t * v.2) := by
  constructor
  · intro h
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp only [q] at h1 h2
    obtain ⟨hc, ha⟩ := sq_sub_sq_eq_one (a := (g (1, 0)).1) (b := (g (1, 0)).2)
      (by linear_combination h1)
    obtain ⟨hb, hd⟩ := sq_sub_sq_eq_one (a := (g (0, 1)).2) (b := (g (0, 1)).1)
      (by linear_combination -h2)
    refine ⟨(g (1, 0)).1, (g (0, 1)).2, ha, hd, fun v => ?_⟩
    rw [decomp g v]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hb]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hc]; ring
  · rintro ⟨s, t, hs, ht, hg⟩ v
    rw [hg v]
    simp only [q]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> ring

lemma part2 (V : Finset (ℤ × ℤ)) (g : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) :
    (PreservesQ g ∧ ∀ v, v ∈ V ↔ g v ∈ V) ↔
      ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        (∀ v, g v = (s * v.1, t * v.2)) ∧
        (∀ v ∈ V, (s * v.1, t * v.2) ∈ V) := by
  constructor
  · rintro ⟨hP, hV⟩
    obtain ⟨s, t, hs, ht, hg⟩ := (part1 g).1 hP
    refine ⟨s, t, hs, ht, hg, fun v hv => ?_⟩
    rw [← hg v]
    exact (hV v).1 hv
  · rintro ⟨s, t, hs, ht, hg, hV⟩
    refine ⟨(part1 g).2 ⟨s, t, hs, ht, hg⟩, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
    · rw [hg v]; exact hV v hv
    · rw [hg v] at hv
      have h := hV _ hv
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have ht2 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
      have e : ((s * (s * v.1), t * (t * v.2)) : ℤ × ℤ) = v := by
        ext
        · simp only; rw [← mul_assoc, hs2, one_mul]
        · simp only; rw [← mul_assoc, ht2, one_mul]
      simpa only [e] using h

end OMA.S_mo_142138

theorem OMA.solution : type_of% @OMA.S_mo_142138.main := by
  exact ⟨OMA.S_mo_142138.part1, OMA.S_mo_142138.part2⟩
