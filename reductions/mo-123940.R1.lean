import OMAStatements.S_mo_123940
import Mathlib

namespace OMA.R_mo_123940_R1

-- Credit: @bigdegenenergy.

section Hypotheses

/-- For a bijection supported on the subspace where the first two coordinates vanish,
identity agreement has density at least the additivity-test density. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)),
    Function.Bijective f →
    (∀ x, (∃ i : Fin 2, x (Fin.castLEEmb hn i) ≠ 0) → f x = x) →
    (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
      f p.1 + f p.2 = f (p.1 + p.2)).card ≤
      (Finset.univ.filter fun x => f x = x).card * 2 ^ n

/-- The remaining class consists of bijections moving a point outside that subspace. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
    ∀ f : (Fin n → ZMod 2) → (Fin n → ZMod 2), Function.Bijective f →
      (∃ (x : Fin n → ZMod 2) (i : Fin 2), x (Fin.castLEEmb hn i) ≠ 0 ∧ f x ≠ x) →
      (((Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
        f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ) / (2 : ℝ) ^ (2 * n) ≥ ε) →
      ∃ M : Matrix (Fin n) (Fin n) (ZMod 2),
        (((Finset.univ.filter fun x : Fin n → ZMod 2 => f x = M.mulVec x).card : ℝ) /
          (2 : ℝ) ^ n ≥ ε ^ k)

end Hypotheses

private lemma card_vectors (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp [ZMod.card]

private lemma card_pairs (n : ℕ) :
    Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) = 2 ^ (2 * n) := by
  rw [Fintype.card_prod, card_vectors, two_mul, pow_add]

/-- In fact one coordinate suffices: every moved `x` has coordinate zero, so any `y`
with coordinate one is fixed, as is `x + y`. Both orders of the pair fail the test.
Use translation by a vector with coordinate one to encode the two halves of the
space into the two orders, giving one distinct failure per `(moved x, arbitrary y)`. -/
private lemma count_of_fixed_off_hyperplane (n : ℕ) (i : Fin n)
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hfix : ∀ x, x i ≠ 0 → f x = x) :
    (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
      f p.1 + f p.2 = f (p.1 + p.2)).card ≤
      (Finset.univ.filter fun x => f x = x).card * 2 ^ n := by
  let V := Fin n → ZMod 2
  let test (p : V × V) := f p.1 + f p.2 = f (p.1 + p.2)
  let A := Finset.univ.filter (fun x : V => f x = x)
  let B := Finset.univ.filter (fun x : V => f x ≠ x)
  let C := Finset.univ.filter test
  let D := Finset.univ.filter (fun p => ¬test p)
  let e : V := fun _ => 1
  let encode (p : V × V) : V × V :=
    if p.2 i = 0 then (p.2 + e, p.1) else (p.1, p.2)
  have shifted {y : V} (hy : y i = 0) : (y + e) i ≠ 0 := by
    change y i + (1 : ZMod 2) ≠ 0
    rw [hy, zero_add]
    exact one_ne_zero
  have fails {x y : V} (hx : f x ≠ x) (hy : y i ≠ 0) : ¬test (x, y) := by
    have hx0 : x i = 0 := by
      by_contra h
      exact hx (hfix x h)
    have hxy : (x + y) i ≠ 0 := by
      change x i + y i ≠ 0
      rwa [hx0, zero_add]
    intro h
    change f x + f y = f (x + y) at h
    rw [hfix y hy, hfix (x + y) hxy] at h
    exact hx (add_right_cancel h)
  have moved {p : V × V} (hp : p ∈ B.product Finset.univ) : f p.1 ≠ p.1 :=
    (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
  have hinj : (B.product (Finset.univ : Finset V)).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn encode
    · intro p hp
      change encode p ∈ D
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases h : p.2 i = 0
      · rw [show encode p = (p.2 + e, p.1) from if_pos h]
        simpa only [test, add_comm] using fails (moved hp) (shifted h)
      · rw [show encode p = (p.1, p.2) from if_neg h]
        exact fails (moved hp) h
    · intro p hp q hq he
      by_cases hp0 : p.2 i = 0 <;> by_cases hq0 : q.2 i = 0 <;>
        simp only [encode, hp0, hq0, if_true, if_false] at he
      · exact Prod.ext (congrArg Prod.snd he) (add_right_cancel (congrArg Prod.fst he))
      · have h : p.2 + e = q.1 := congrArg Prod.fst he
        apply False.elim
        apply moved hq
        rw [← h]
        exact hfix (p.2 + e) (shifted hp0)
      · have h : p.1 = q.2 + e := congrArg Prod.fst he
        apply False.elim
        apply moved hp
        rw [h]
        exact hfix (q.2 + e) (shifted hq0)
      · exact he
  have hprod : (B.product (Finset.univ : Finset V)).card =
      B.card * (Finset.univ : Finset V).card :=
    Finset.card_product B (Finset.univ : Finset V)
  rw [hprod, Finset.card_univ, card_vectors n] at hinj
  have hAB : A.card + B.card = 2 ^ n := calc
    A.card + B.card = (Finset.univ : Finset V).card :=
      Finset.card_filter_add_card_filter_not (fun x => f x = x)
    _ = 2 ^ n := Finset.card_univ.trans (card_vectors n)
  have hCD : C.card + D.card = 2 ^ (2 * n) := calc
    C.card + D.card = (Finset.univ : Finset (V × V)).card :=
      Finset.card_filter_add_card_filter_not test
    _ = 2 ^ (2 * n) := Finset.card_univ.trans (card_pairs n)
  have ht := congrArg (fun m : ℕ => m * 2 ^ n) hAB
  simp only [add_mul] at ht
  rw [two_mul, pow_add] at hCD
  change C.card ≤ A.card * 2 ^ n
  omega

/-- The special case is proved without using the complementary hypothesis. -/
theorem special_case : H1 := by
  intro n hn f _ hf
  let i : Fin 2 := 0
  exact count_of_fixed_off_hyperplane n (Fin.castLEEmb hn i) f
    (fun x hx => hf x ⟨i, hx⟩)

theorem main : H1 → H2 → type_of% @OMA.S_mo_123940.main := by
  intro h₁ h₂
  obtain ⟨k, hk, hrem⟩ := h₂
  refine ⟨k, hk, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hrem ε hε
  refine ⟨max N 2, ?_⟩
  intro n hn f hf htest
  have hn₂ : 2 ≤ n := (le_max_right N 2).trans hn
  by_cases hfix : ∀ x : Fin n → ZMod 2,
      (∃ i : Fin 2, x (Fin.castLEEmb hn₂ i) ≠ 0) → f x = x
  · have hcount := h₁ n hn₂ f hf hfix
    have hpos : 0 < (2 : ℝ) ^ n := by positivity
    have htest_le_one :
        ((Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          f p.1 + f p.2 = f (p.1 + p.2)).card : ℝ) / (2 : ℝ) ^ (2 * n) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      rw [one_mul]
      exact_mod_cast (show (Finset.univ.filter fun p :
          (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          f p.1 + f p.2 = f (p.1 + p.2)).card ≤ 2 ^ (2 * n) by
        simpa only [Finset.card_univ, card_pairs] using
          (Finset.card_filter_le (s := Finset.univ)
            (p := fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
              f p.1 + f p.2 = f (p.1 + p.2))))
    have hpow : ε ^ k ≤ ε := by
      have h := Real.rpow_le_self_of_le_one hε.le (htest.trans htest_le_one)
        (show 1 ≤ (k : ℝ) by exact_mod_cast (Nat.succ_le_of_lt hk))
      simpa only [Real.rpow_natCast] using h
    refine ⟨1, hpow.trans (htest.trans ?_)⟩
    simp only [Matrix.one_mulVec]
    rw [two_mul, pow_add, ← div_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact (div_le_iff₀ hpos).2 (by exact_mod_cast hcount)
  · have hmove : ∃ (x : Fin n → ZMod 2) (i : Fin 2),
        x (Fin.castLEEmb hn₂ i) ≠ 0 ∧ f x ≠ x := by
      by_contra h
      apply hfix
      rintro x ⟨i, hi⟩
      by_contra hx
      exact h ⟨x, i, hi, hx⟩
    exact hN n hn₂ ((le_max_left N 2).trans hn) f hf hmove htest

end OMA.R_mo_123940_R1
