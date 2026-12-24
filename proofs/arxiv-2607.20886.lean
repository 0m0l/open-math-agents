import OMAStatements.S_arxiv_2607_20886
import Mathlib

universe u

theorem OMA.arxiv_2607_20886_helper (G : Type u) [Group G]
    (hG : ∀ H : Subgroup G, IsEmpty (H ≃* Multiplicative (ℤ × ℤ)))
    (φ : Multiplicative (ℤ × ℤ) →* G) :
    ∃ a b : ℤ, Int.gcd a b = 1 ∧ ∃ d : ℕ, 0 < d ∧
      φ (Multiplicative.ofAdd ((d : ℤ) * a, (d : ℤ) * b)) = 1 ∧
      IsOfFinOrder (φ (Multiplicative.ofAdd (a, b))) ∧
      orderOf (φ (Multiplicative.ofAdd (a, b))) ∣ d := by
  have hni : ¬ Function.Injective φ := by
    intro hinj
    exact (hG φ.range).false (MonoidHom.ofInjective hinj).symm
  obtain ⟨v, hv1, hv⟩ : ∃ v, φ v = 1 ∧ v ≠ 1 := by
    by_contra h
    apply hni
    rw [injective_iff_map_eq_one]
    intro v hv
    by_contra hne
    exact h ⟨v, hv, hne⟩
  set x := (Multiplicative.toAdd v).1
  set y := (Multiplicative.toAdd v).2
  have hxy : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨hx, hy⟩
    apply hv
    apply Multiplicative.toAdd.injective
    ext <;> simp [x, y, hx, hy] at *
  have hd : 0 < Int.gcd x y := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    exact hxy (Int.gcd_eq_zero_iff.mp h)
  refine ⟨x / Int.gcd x y, y / Int.gcd x y, Int.gcd_div_gcd_div_gcd hd, Int.gcd x y, hd, ?_⟩
  have hv' : Multiplicative.ofAdd (((Int.gcd x y : ℕ) : ℤ) * (x / Int.gcd x y),
      ((Int.gcd x y : ℕ) : ℤ) * (y / Int.gcd x y)) = v := by
    rw [Int.mul_ediv_cancel' (Int.gcd_dvd_left x y), Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)]
    rfl
  have hpow : (φ (Multiplicative.ofAdd (x / Int.gcd x y, y / Int.gcd x y))) ^ (Int.gcd x y) = 1 := by
    rw [← map_pow, ← hv1, ← hv']
    congr 1
  refine ⟨by rw [hv']; exact hv1, isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hd, hpow⟩,
    orderOf_dvd_of_pow_eq_one hpow⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_20886.main :=
  fun G _ hG φ => OMA.arxiv_2607_20886_helper G hG φ
