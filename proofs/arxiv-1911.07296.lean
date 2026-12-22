import OMAStatements.S_arxiv_1911_07296

open OMA.S_arxiv_1911_07296

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_07296.main := by
  have key {W : Type _} [Monoid W] (p q : W) (k : ℕ) : p * (q * p) ^ k * q = (p * q) ^ (k + 1) := by
    rw [((show SemiconjBy p (q * p) (p * q) from (mul_assoc p q p).symm).pow_right k).eq, pow_succ, mul_assoc]
  intro S _ n hn hS a b c ⟨a1, a2, ha, hb⟩ ⟨b1, b2, hb', hc⟩
  have pn (p q : WithOne S) : p * q ≠ q * p → p * q = (p * q) ^ n :=
    WithOne.cases_on p (by simp) fun x => WithOne.cases_on q (by simp) fun y hpq =>
      (hS x y).resolve_left fun h => hpq (by simp [← WithOne.coe_mul, h])
  by_cases h1 : a1 * a2 = a2 * a1
  · exact ⟨b1, b2, by rw [ha, h1, ← hb, hb'], hc⟩
  by_cases h2 : b1 * b2 = b2 * b1
  · exact ⟨a1, a2, ha, by rw [hc, ← h2, ← hb', hb]⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have heq : a2 * a1 = b1 * b2 := hb.symm.trans hb'
  exact ⟨a1 * b1, b2 * (b1 * b2) ^ m * a2,
    by rw [ha, pn a1 a2 h1, ← key a1 a2 (m + 1), heq, pow_succ']; simp [mul_assoc],
    by rw [hc, pn b2 b1 (Ne.symm h2), ← key b2 b1 (m + 1), ← heq, pow_succ]; simp [mul_assoc]⟩
