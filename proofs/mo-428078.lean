import OMAStatements.S_mo_428078

namespace OMA.P_mo_428078

open OMA.S_mo_428078

/-- From `p ^ i ≤ N` with `2 ≤ i` get the real inequality `p ≤ √N`. -/
theorem le_sqrt_of_pow (p i N : ℕ) (hi : 2 ≤ i) (hp : 0 < p) (h : p ^ i ≤ N) :
    (p : ℝ) ≤ Real.sqrt N := by
  have h2 : p ^ 2 ≤ N := (Nat.pow_le_pow_right hp hi).trans h
  have h3 : (p : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast h2
  exact (le_abs_self _).trans (Real.abs_le_sqrt h3)

/-- If `n` has no primality radius, every Galois radius is the image of a pair counted by `f`
(through `(p, i) ↦ n - p ^ i`) or of a pair counted by `g` (through `(q, j) ↦ q ^ j - n`). -/
theorem NGal_le (n : ℕ) (h : ∀ r : ℕ, ¬ IsPrimalityRadius n r) : NGal n ≤ f n + g n := by
  have hsub : {r : ℕ | IsGaloisRadius n r} ⊆
      (fun x : ℕ × ℕ => n - x.1 ^ x.2) ''
        {(p, i) : ℕ × ℕ | p.Prime ∧ 1 ≤ i ∧ p ^ i ≤ n ∧ (p : ℝ) ≤ Real.sqrt n} ∪
      (fun x : ℕ × ℕ => x.1 ^ x.2 - n) ''
        {(p, i) : ℕ × ℕ |
          p.Prime ∧ 1 ≤ i ∧ n ≤ p ^ i ∧ p ^ i ≤ 2 * n ∧ (p : ℝ) ≤ Real.sqrt (2 * n)} := by
    rintro r ⟨a, b, ha, hb, hr, p, q, hp, hq, h1, h2⟩
    have hpa : 2 ≤ p ^ a := hp.two_le.trans (Nat.le_self_pow ha.ne' p)
    have e1 : n = r + p ^ a := by
      have : (n : ℤ) = r + (p : ℤ) ^ a := by linarith
      exact_mod_cast this
    have e2 : n + r = q ^ b := by exact_mod_cast h2
    by_cases ha2 : 2 ≤ a
    · left
      refine ⟨(p, a), ⟨hp, ha, by omega, le_sqrt_of_pow p a n ha2 hp.pos (by omega)⟩, ?_⟩
      show n - p ^ a = r
      omega
    · have ha1 : a = 1 := by omega
      subst ha1
      by_cases hb1 : b = 1
      · subst hb1
        exact absurd (by unfold IsPrimalityRadius IsGaloisRadiusWith
                         exact ⟨hr, p, q, hp, hq, h1, h2⟩) (h r)
      · have hb2 : 2 ≤ b := by omega
        rw [pow_one] at e1
        right
        have hs := le_sqrt_of_pow q b (2 * n) hb2 hq.pos (by omega)
        push_cast at hs
        refine ⟨(q, b), ⟨hq, hb, by omega, by omega, hs⟩, ?_⟩
        show q ^ b - n = r
        omega
  calc NGal n = {r : ℕ | IsGaloisRadius n r}.encard := rfl
    _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ f n + g n := add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _)

end OMA.P_mo_428078

theorem OMA.solution : type_of% @OMA.S_mo_428078.main := by
  intro n hn
  by_contra hno
  have hno' : ∀ r : ℕ, ¬ OMA.S_mo_428078.IsPrimalityRadius n r := fun r hr => hno ⟨r, hr⟩
  exact absurd (OMA.P_mo_428078.NGal_le n hno') (not_le.mpr hn)
