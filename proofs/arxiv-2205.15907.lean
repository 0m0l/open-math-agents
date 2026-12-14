import OMAStatements.S_arxiv_2205_15907

-- Lemma 2.6 of arXiv:2205.15907. Every x in L is a + b s with a, b in K, and
-- x^2 = a^2 + b^2 δ + 2 a b s. If this lies in K then either 2 a b = 0, giving a = 0 or b = 0,
-- or s itself lies in K and then x does too.
-- Shortened: after the a + b s representation, algebraMap is generalized to an injective ring hom f,
-- and in the case a b ≠ 0 the element s is replaced by f c (subst), so x = f (a + b c).

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_15907.main := by
  intro K L _ _ _ h2 δ s hδ hs hgen
  have hi := (algebraMap K L).injective
  have hrep (x : L) : ∃ a b : K, x = algebraMap K L a + algebraMap K L b * s := by
    refine Algebra.adjoin_induction (fun x hx => ⟨0, 1, by simp_all⟩) (fun r => ⟨r, 0, by simp⟩) ?_ ?_
      (hgen ▸ ⟨⟩ : x ∈ Algebra.adjoin K {s}) <;>
    rintro _ _ - - ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exacts [⟨a + c, b + d, by simp; ring⟩, ⟨a * c + b * d * δ, a * d + b * c, by simp [← hs]; ring⟩]
  generalize algebraMap K L = f at *
  ext y
  constructor
  · rintro ⟨hy, x, -, hx⟩
    obtain ⟨a, b, rfl⟩ := hrep x
    by_cases hab : a * b = 0
    · rcases mul_eq_zero.1 hab with rfl | rfl
      · exact .inr ⟨b, fun h => hy (hi (by simp [← hx, h])), hi (by simp [← hx, mul_pow, hs, mul_comm])⟩
      · exact .inl ⟨a, fun h => hy (hi (by simp [← hx, h])), hi (by simp [← hx])⟩
    · obtain ⟨c, rfl⟩ : ∃ c, f c = s := ⟨_, (map_div₀ _ _ _).trans (eq_div_of_mul_eq (by simpa [h2] using hab)
        (by simp [map_ofNat]; linear_combination hx - f b ^ 2 * hs : s * f (2 * a * b) = f (y - a ^ 2 - b ^ 2 * δ))).symm⟩
      have he : y = (a + b * c) ^ 2 := hi (by simp [← hx])
      exact .inl ⟨_, fun h => hy (by simp [he, h]), he⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨by simpa, f a, by simpa, by simp⟩
    · exact ⟨by simp [*], f a * s, mul_ne_zero (by simpa) fun h => hδ (hi (by simp [← hs, h])),
        by simp [mul_pow, hs, mul_comm]⟩
