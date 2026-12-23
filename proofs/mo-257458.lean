import OMAStatements.S_mo_257458
import Mathlib
-- Credit: @pankajarm
open LaurentPolynomial

namespace OMA.X206w8

open OMA.S_mo_257458

theorem coeff_degTrunc (i j : ℤ) (p : ℤ[T;T⁻¹]) (n : ℤ) :
    (degTrunc i j p).coeff n = if i ≤ n ∧ n ≤ j then p.coeff n else 0 := by
  classical
  unfold degTrunc
  simp only [AddMonoidAlgebra.coeff_sum, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  by_cases h : i ≤ n ∧ n ≤ j
  · by_cases h0 : p.coeff n = 0
    · simp [h0]
    · simp [h, h0]
  · simp [h]

theorem mul_supp (x y : ℤ[T;T⁻¹]) (m : ℤ) (h : (x * y).coeff m ≠ 0) :
    ∃ a b, x.coeff a ≠ 0 ∧ y.coeff b ≠ 0 ∧ a + b = m := by
  classical
  rw [AddMonoidAlgebra.coeff_mul] at h
  obtain ⟨a, ha, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, hb, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine ⟨a, b, Finsupp.mem_support_iff.mp ha, Finsupp.mem_support_iff.mp hb, ?_⟩
  by_contra hc
  exact h2 (if_neg hc)


theorem degTrunc_mul_trunc (i j : ℤ) (x c : ℤ[T;T⁻¹])
    (H : ∀ a b, x.coeff a ≠ 0 → c.coeff b ≠ 0 → ¬(i ≤ a ∧ a ≤ j) → ¬(i ≤ a + b ∧ a + b ≤ j)) :
    degTrunc i j (degTrunc i j x * c) = degTrunc i j (x * c) := by
  apply LaurentPolynomial.ext
  intro n
  rw [coeff_degTrunc, coeff_degTrunc]
  split_ifs with hn
  · have hz : ((x - degTrunc i j x) * c).coeff n = 0 := by
      by_contra hne
      obtain ⟨a, b, ha, hb, hab⟩ := mul_supp _ _ _ hne
      have ha' : (x - degTrunc i j x).coeff a = x.coeff a - (degTrunc i j x).coeff a := rfl
      rw [ha', coeff_degTrunc] at ha
      by_cases hr : i ≤ a ∧ a ≤ j
      · simp [hr] at ha
      · rw [if_neg hr, sub_zero] at ha
        exact H a b ha hb hr (hab ▸ hn)
    have e : (x - degTrunc i j x) * c = x * c - degTrunc i j x * c := sub_mul _ _ _
    rw [e] at hz
    have hz' : (x * c - degTrunc i j x * c).coeff n = (x * c).coeff n - (degTrunc i j x * c).coeff n := rfl
    rw [hz'] at hz
    exact (sub_eq_zero.mp hz).symm
  · rfl

theorem degTrunc_T (i j n : ℤ) :
    degTrunc i j (T n) = if i ≤ n ∧ n ≤ j then T n else 0 := by
  apply LaurentPolynomial.ext
  intro m
  rw [coeff_degTrunc]
  by_cases h : i ≤ n ∧ n ≤ j
  · rw [if_pos h]
    by_cases hm : i ≤ m ∧ m ≤ j
    · rw [if_pos hm]
    · rw [if_neg hm, T_apply, if_neg]
      rintro rfl
      exact hm h
  · rw [if_neg h]
    by_cases hm : i ≤ m ∧ m ≤ j
    · rw [if_pos hm, T_apply, if_neg]
      · rfl
      · rintro rfl
        exact h hm
    · rw [if_neg hm]
      rfl

theorem degTrunc_zero (i j : ℤ) : degTrunc i j 0 = 0 := by
  apply LaurentPolynomial.ext
  intro m
  rw [coeff_degTrunc]
  split_ifs <;> rfl

theorem degTrunc_of_inRange (i j : ℤ) (a : ℤ[T;T⁻¹]) (ha : InRange i j a) :
    degTrunc i j a = a := by
  apply LaurentPolynomial.ext
  intro m
  rw [coeff_degTrunc]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (ha m (Ne.symm hne))

theorem inRange_mul_nonneg (j : ℤ) (a b : ℤ[T;T⁻¹]) (ha : InRange 0 j a) (hb : InRange 0 j b)
    (m : ℤ) (hm : (a * b).coeff m ≠ 0) : 0 ≤ m := by
  obtain ⟨x, y, hx, hy, rfl⟩ := mul_supp _ _ _ hm
  have := (ha x hx).1
  have := (hb y hy).1
  omega

theorem inRange_mul_nonpos (i : ℤ) (a b : ℤ[T;T⁻¹]) (ha : InRange i 0 a) (hb : InRange i 0 b)
    (m : ℤ) (hm : (a * b).coeff m ≠ 0) : m ≤ 0 := by
  obtain ⟨x, y, hx, hy, rfl⟩ := mul_supp _ _ _ hm
  have := (ha x hx).2
  have := (hb y hy).2
  omega

theorem assoc_of (i j : ℤ)
    (H : ∀ a b : ℤ[T;T⁻¹], InRange i j a → InRange i j b → ∀ c : ℤ[T;T⁻¹], InRange i j c →
      ∀ x y, (a * b).coeff x ≠ 0 → c.coeff y ≠ 0 → ¬(i ≤ x ∧ x ≤ j) → ¬(i ≤ x + y ∧ x + y ≤ j))
    (a b c : ℤ[T;T⁻¹]) (ha : InRange i j a) (hb : InRange i j b) (hc : InRange i j c) :
    truncMul i j (truncMul i j a b) c = truncMul i j a (truncMul i j b c) := by
  unfold truncMul
  rw [degTrunc_mul_trunc i j _ _ (H a b ha hb c hc), mul_comm a (degTrunc i j (b * c)),
    degTrunc_mul_trunc i j _ _ (H b c hb hc a ha)]
  congr 1
  ring

theorem good_case (i j : ℤ) (hij : (i = 0 ∧ 0 ≤ j) ∨ (i ≤ 0 ∧ j = 0)) :
    (∀ a b c : ℤ[T;T⁻¹], InRange i j a → InRange i j b → InRange i j c →
          truncMul i j (truncMul i j a b) c = truncMul i j a (truncMul i j b c)) ∧
        ∃ u : ℤ[T;T⁻¹], InRange i j u ∧ ∀ a : ℤ[T;T⁻¹], InRange i j a → truncMul i j u a = a := by
  refine ⟨fun a b c ha hb hc => assoc_of i j ?_ a b c ha hb hc, ⟨1, ?_, ?_⟩⟩
  · intro a b ha hb c hc x y hx hy hr
    rcases hij with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · have h1 := inRange_mul_nonneg j a b ha hb x hx
      have h2 := (hc y hy).1
      omega
    · have h1 := inRange_mul_nonpos i a b ha hb x hx
      have h2 := (hc y hy).2
      omega
  · intro n hn
    rw [← T_zero, T_apply] at hn
    split_ifs at hn with h
    · subst h; omega
    · exact absurd rfl hn
  · intro a ha
    unfold truncMul
    rw [one_mul, degTrunc_of_inRange i j a ha]

theorem inRange_T (i j n : ℤ) (h : i ≤ n ∧ n ≤ j) : InRange i j (T n) := by
  intro m hm
  rw [T_apply] at hm
  split_ifs at hm with e
  · exact e ▸ h
  · exact absurd rfl hm

theorem no_unit (i j : ℤ) (hij : i ≤ j) (h0 : ¬(i ≤ 0 ∧ 0 ≤ j)) (u : ℤ[T;T⁻¹])
    (hu : InRange i j u) (H : ∀ a : ℤ[T;T⁻¹], InRange i j a → truncMul i j u a = a) : False := by
  have e := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i) (H (T i) (inRange_T i j i ⟨le_rfl, hij⟩))
  simp only [truncMul] at e
  rw [coeff_degTrunc, if_pos ⟨le_rfl, hij⟩, T_apply, if_pos rfl] at e
  have e2 : (u * T i).coeff (0 + i) = u.coeff 0 * 1 := AddMonoidAlgebra.coeff_mul_single_add _ _ _ _
  rw [zero_add] at e2
  rw [e2] at e
  have hu0 : u.coeff 0 = 0 := by
    by_contra hne
    exact h0 (hu 0 hne)
  rw [hu0] at e
  simp at e

theorem not_assoc (i j : ℤ) (hi : i < 0) (hj : 0 < j)
    (H : ∀ a b c : ℤ[T;T⁻¹], InRange i j a → InRange i j b → InRange i j c →
          truncMul i j (truncMul i j a b) c = truncMul i j a (truncMul i j b c)) : False := by
  have e := H (T (-1)) (T 1) (T j) (inRange_T i j _ ⟨by omega, by omega⟩)
    (inRange_T i j _ ⟨by omega, by omega⟩) (inRange_T i j _ ⟨by omega, by omega⟩)
  simp only [truncMul] at e
  rw [← T_add, ← T_add, degTrunc_T, if_pos ⟨by omega, by omega⟩, ← T_add, degTrunc_T,
    if_pos ⟨by omega, by omega⟩, degTrunc_T, if_neg (by omega), mul_zero, degTrunc_zero] at e
  have e2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff j) e
  simp only [T_apply] at e2
  norm_num at e2

end OMA.X206w8

theorem OMA.solution : type_of% @OMA.S_mo_257458.main := by
  intro i j hij
  constructor
  · rintro ⟨hA, u, hu, hU⟩
    by_contra hc
    push Not at hc
    by_cases h0 : i ≤ 0 ∧ 0 ≤ j
    · apply OMA.X206w8.not_assoc i j _ _ hA
      · rcases lt_or_eq_of_le h0.1 with h | h
        · exact h
        · exact absurd (hc.1 h) (by omega)
      · rcases lt_or_eq_of_le h0.2 with h | h
        · exact h
        · exact absurd (hc.2 h0.1) (by omega)
    · exact OMA.X206w8.no_unit i j hij h0 u hu hU
  · exact OMA.X206w8.good_case i j
