import OMAStatements.S_mo_413074

open OMA.S_mo_413074

namespace OMA.P_mo_413074

variable {p : ℕ} [Fact p.Prime]

lemma ac_eq (k : ZMod p) : addChar k = ZMod.stdAddChar k := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]; rfl

lemma ac_add (a b : ZMod p) : addChar (a + b) = addChar a * addChar b := by
  simp only [ac_eq, AddChar.map_add_eq_mul]

lemma ac_star_mul (k m : ZMod p) : star (addChar k) * addChar m = addChar (m - k) := by
  simp [ac_eq, sub_eq_neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

lemma ac_sum (b : ZMod p) : ∑ x : ZMod p, addChar (x * b) = if b = 0 then (p : ℂ) else 0 := by
  simp [ac_eq, AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p)]

lemma conv_sum {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f g : Heis p → ℂ) (φ : Heis p → M) :
    ∑ x, conv f g x • φ x = ∑ u, ∑ v, (f u * g v) • φ (hMul u v) := by
  simp only [conv, Finset.sum_smul]
  rw [Finset.sum_comm]
  congr! 1
  rw [Finset.sum_comm]
  simp [ite_smul]

lemma char1D_mul (a b : ZMod p) (u v : Heis p) :
    char1D a b (hMul u v) = char1D a b u * char1D a b v := by
  simp only [char1D, hMul]
  rw [← ac_add]; congr 1; ring

lemma part1 (f g : Heis p → ℂ) (a b : ZMod p) :
    fourier1D (conv f g) a b = fourier1D f a b * fourier1D g a b := by
  simpa only [fourier1D, smul_eq_mul, char1D_mul, Finset.sum_mul_sum, mul_mul_mul_comm]
    using conv_sum f g (char1D a b)

lemma schrod_mul (l : ZMod p) (u v : Heis p) :
    schrod l (hMul u v) = schrod l u * schrod l v := by
  ext i k
  simp only [schrod, hMul, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_eq_single (i + u.1) fun j hj => by rw [if_neg hj, zero_mul], if_pos rfl]
  simp only [add_assoc, mul_ite, mul_zero, ← ac_add]
  congr 2; ring

lemma part2 (f g : Heis p → ℂ) (l : ZMod p) :
    fourierSchrod (conv f g) l = fourierSchrod f l * fourierSchrod g l := by
  simp only [fourierSchrod, conv_sum f g (schrod l), schrod_mul, Finset.sum_mul_sum,
    smul_mul_smul_comm]

lemma part4 (R : Type) [CommRing R] (Φ : (Heis p → ℂ) → R)
    (hΦ : Function.Injective Φ) : ¬ (∀ f g, Φ (conv f g) = Φ f * Φ g) := by
  intro h
  have key : ∀ s t : Heis p, conv (Pi.single s 1) (Pi.single t 1) = Pi.single (hMul s t) 1 := by
    intro s t
    ext x
    rw [conv, Fintype.sum_eq_single s, Fintype.sum_eq_single t] <;>
      simp +contextual [Pi.single_apply, eq_comm]
  have hc : ∀ f g : Heis p → ℂ, conv f g = conv g f := fun f g => hΦ (by rw [h, h, mul_comm])
  have := congrFun (hc (Pi.single (1, 0, 0) 1) (Pi.single (0, 1, 0) 1)) (1, 1, 1)
  simp [key, hMul] at this

lemma swap3 {α : Type*} (s : Finset α) (F : α → Heis p → Heis p → ℂ) :
    ∑ a ∈ s, ∑ x, ∑ y, F a x y = ∑ x, ∑ y, ∑ a ∈ s, F a x y := by
  rw [Finset.sum_comm]
  congr! 1
  exact Finset.sum_comm

lemma exp1 (f g : Heis p → ℂ) :
    ∑ a : ZMod p, ∑ b : ZMod p, star (fourier1D f a b) * fourier1D g a b =
      ∑ x, ∑ y, star (f x) * g y *
        (∑ a : ZMod p, ∑ b : ZMod p, star (char1D a b x) * char1D a b y) := by
  have h : ∀ a b : ZMod p, star (fourier1D f a b) * fourier1D g a b =
      ∑ x, ∑ y, star (f x) * g y * (star (char1D a b x) * char1D a b y) := by
    intro a b
    simp only [fourier1D, star_sum, star_mul', Finset.sum_mul_sum, mul_mul_mul_comm]
  simp only [h, swap3, Finset.mul_sum]

lemma exp2 (f g : Heis p → ℂ) (l : ZMod p) :
    Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l) =
      ∑ x, ∑ y, star (f x) * g y * Matrix.trace ((schrod l x).conjTranspose * schrod l y) := by
  simp only [fourierSchrod, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul_sum,
    smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

lemma k1 (x y : Heis p) :
    ∑ a : ZMod p, ∑ b : ZMod p, star (char1D a b x) * char1D a b y =
      if y.1 = x.1 ∧ y.2.1 = x.2.1 then (p : ℂ) ^ 2 else 0 := by
  have h : ∀ a b : ZMod p, star (char1D a b x) * char1D a b y =
      addChar (a * (y.1 - x.1)) * addChar (b * (y.2.1 - x.2.1)) := by
    intro a b
    simp only [char1D]
    rw [ac_star_mul, ← ac_add]; congr 1; ring
  simp only [h, ← Finset.sum_mul_sum, ac_sum, sub_eq_zero]
  split_ifs <;> simp_all [sq]

lemma tr_schrod (l : ZMod p) (x y : Heis p) :
    Matrix.trace ((schrod l x).conjTranspose * schrod l y) =
      if y.1 = x.1 then addChar (l * (y.2.2 - x.2.2)) *
        ∑ j : ZMod p, addChar (j * (l * (y.2.1 - x.2.1))) else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, schrod,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, add_right_inj, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.mul_sum, ac_star_mul, ← ac_add]
  congr! 3
  ring

lemma k2 (x y : Heis p) :
    ∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      Matrix.trace ((schrod l x).conjTranspose * schrod l y) =
      if y.1 = x.1 ∧ y.2.1 = x.2.1 then
        (p : ℂ) * ((if y.2.2 = x.2.2 then (p : ℂ) else 0) - 1) else 0 := by
  have h : ∀ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      Matrix.trace ((schrod l x).conjTranspose * schrod l y) =
      if y.1 = x.1 ∧ y.2.1 = x.2.1 then (p : ℂ) * addChar (l * (y.2.2 - x.2.2)) else 0 := by
    intro l hl
    have hl0 : l ≠ 0 := (Finset.mem_filter.1 hl).2
    rw [tr_schrod, ac_sum]
    by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2.1 = x.2.1 <;>
      simp [h1, h2, hl0, sub_eq_zero, mul_comm]
  rw [Finset.sum_congr rfl h]
  by_cases hc : y.1 = x.1 ∧ y.2.1 = x.2.1
  · simp only [if_pos hc]
    rw [← Finset.mul_sum, Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _), ac_sum,
      zero_mul, ac_eq 0, AddChar.map_zero_eq_one]
    simp only [sub_eq_zero]
  · simp only [if_neg hc, Finset.sum_const_zero]

lemma part3 (f g : Heis p → ℂ) :
    ∑ x : Heis p, star (f x) * g x =
      (1 / (p : ℂ) ^ 3) * (∑ a : ZMod p, ∑ b : ZMod p,
        star (fourier1D f a b) * fourier1D g a b) +
      (1 / (p : ℂ) ^ 2) * (∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h : ∀ x y : Heis p, (1 / (p : ℂ) ^ 3) *
      (∑ a : ZMod p, ∑ b : ZMod p, star (char1D a b x) * char1D a b y) +
      (1 / (p : ℂ) ^ 2) * (∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        Matrix.trace ((schrod l x).conjTranspose * schrod l y)) = if y = x then 1 else 0 := by
    intro x y
    simp only [k1, k2, Prod.ext_iff, ← and_assoc, ite_and]
    split_ifs <;> field_simp <;> ring
  trans ∑ x, ∑ y, star (f x) * g y * (if y = x then 1 else 0)
  · simp
  simp only [← h, exp1, exp2, mul_add, mul_left_comm (star (f _) * g _), Finset.sum_add_distrib,
    Finset.mul_sum, swap3]

end OMA.P_mo_413074

theorem OMA.solution : type_of% @OMA.S_mo_413074.main := by
  intro p _
  exact ⟨OMA.P_mo_413074.part1, OMA.P_mo_413074.part2, OMA.P_mo_413074.part3,
    OMA.P_mo_413074.part4⟩
