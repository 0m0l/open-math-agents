import OMAStatements.S_mo_422667
import Mathlib
namespace Clear
lemma one (q : ℚ) (hq : 0 < q) : ∃ n d : ℕ, 0 < n ∧ 0 < d ∧ q * d = n := by
  refine ⟨q.num.toNat, q.den, ?_, q.den_pos, ?_⟩
  · have : 0 < q.num := Rat.num_pos.mpr hq
    omega
  · have hn : 0 ≤ q.num := le_of_lt (Rat.num_pos.mpr hq)
    rw [Rat.mul_den_eq_num]
    have hc : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hn
    exact_mod_cast hc.symm
lemma scale {I : Type} (s : Finset I) (f : I → ℚ) (hf : ∀ i, 0 < f i) :
    ∃ D : ℚ, 0 < D ∧ ∀ i ∈ s, ∃ n : ℕ, 0 < n ∧ D * f i = n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨D, hD, h⟩ := ih
    obtain ⟨n, d, hn, hd, he⟩ := one (D * f a) (mul_pos hD (hf a))
    refine ⟨D * d, mul_pos hD (by exact_mod_cast hd), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨n, hn, by nlinarith [he]⟩
    · obtain ⟨m, hm, hem⟩ := h i hi
      refine ⟨m * d, Nat.mul_pos hm hd, ?_⟩
      push_cast
      rw [← hem]
      ring
end Clear

theorem OMA.solution : type_of% @OMA.S_mo_422667.main := by
  classical
  constructor
  · intro E L R _ _ a b
    constructor
    · rintro ⟨x, y, hx, hy, h⟩
      obtain ⟨D, hD, hN⟩ := Clear.scale Finset.univ (Sum.elim x y) (by
        intro i
        cases i with
        | inl i => exact hx i
        | inr j => exact hy j)
      have hN' : ∀ i : L ⊕ R, ∃ n : ℕ, 0 < n ∧ D * Sum.elim x y i = n :=
        fun i => hN i (Finset.mem_univ i)
      choose n hn he using hN'
      refine ⟨fun i => n (.inl i), fun j => n (.inr j), (fun i => hn _), (fun j => hn _), ?_⟩
      intro e
      apply Nat.cast_injective (R := ℚ)
      push_cast
      simp only [← he]
      simp only [Sum.elim_inl, Sum.elim_inr]
      calc
        (∑ i, (a e i : ℚ) * (D * x i)) = D * ∑ i, (a e i : ℚ) * x i := by rw [Finset.mul_sum]; congr 1; ext i; ring
        _ = D * ∑ j, (b e j : ℚ) * y j := by rw [h e]
        _ = ∑ j, (b e j : ℚ) * (D * y j) := by rw [Finset.mul_sum]; congr 1; ext j; ring
    · rintro ⟨x, y, hx, hy, h⟩
      refine ⟨fun i => (x i : ℚ), fun j => (y j : ℚ), ?_, ?_, ?_⟩
      · intro i; dsimp; exact_mod_cast hx i
      · intro j; dsimp; exact_mod_cast hy j
      · intro e; dsimp; exact_mod_cast h e
  · intro p q r s
    constructor
    · rintro ⟨hp, hq, hr, hs, hpr, hps, hqrs⟩
      refine ⟨r / 2, ?_⟩
      omega
    · rintro ⟨k, hk, rfl, rfl, rfl, rfl⟩
      omega
