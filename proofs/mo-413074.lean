import OMAStatements.S_mo_413074

open OMA.S_mo_413074

namespace OMA.P_mo_413074

variable {p : ℕ}

lemma ac_eq [Fact p.Prime] (k : ZMod p) : addChar k = ZMod.stdAddChar k := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]; rfl

lemma ac_add [Fact p.Prime] (a b : ZMod p) : addChar (a + b) = addChar a * addChar b := by
  simp only [ac_eq, AddChar.map_add_eq_mul]

lemma ac_zero [Fact p.Prime] : addChar (0 : ZMod p) = 1 := by
  simp only [ac_eq, AddChar.map_zero_eq_one]

lemma ac_star_mul [Fact p.Prime] (k m : ZMod p) :
    star (addChar k) * addChar m = addChar (m - k) := by
  have h : star (addChar k) = addChar (-k) := by
    rw [ac_eq, ac_eq, AddChar.map_neg_eq_conj]; rfl
  rw [h, ← ac_add]; congr 1; ring

lemma ac_sum [Fact p.Prime] (b : ZMod p) :
    ∑ x : ZMod p, addChar (x * b) = if b = 0 then (p : ℂ) else 0 := by
  simp only [ac_eq]
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

lemma conv_sum [Fact p.Prime] {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f g : Heis p → ℂ) (φ : Heis p → M) :
    ∑ x, conv f g x • φ x = ∑ u, ∑ v, (f u * g v) • φ (hMul u v) := by
  simp only [conv, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [ite_smul]

lemma char1D_mul [Fact p.Prime] (a b : ZMod p) (u v : Heis p) :
    char1D a b (hMul u v) = char1D a b u * char1D a b v := by
  simp only [char1D, hMul]
  rw [← ac_add]; congr 1; ring

lemma part1 [Fact p.Prime] (f g : Heis p → ℂ) (a b : ZMod p) :
    fourier1D (conv f g) a b = fourier1D f a b * fourier1D g a b := by
  have := conv_sum f g (char1D a b)
  simp only [smul_eq_mul] at this
  simp only [fourier1D, this, char1D_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

lemma schrod_mul [Fact p.Prime] (l : ZMod p) (u v : Heis p) :
    schrod l (hMul u v) = schrod l u * schrod l v := by
  ext i k
  simp only [schrod, hMul, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_eq_single (i + u.1)]
  · rw [if_pos rfl]
    have hk2 : k = i + (u.1 + v.1) ↔ k = i + u.1 + v.1 := by rw [add_assoc]
    by_cases hk : k = i + u.1 + v.1
    · simp only [hk2, if_pos hk, ← ac_add]; congr 1; ring
    · simp only [hk2, if_neg hk, mul_zero]
  · intro j hj; rw [if_neg hj, zero_mul]

lemma part2 [Fact p.Prime] (f g : Heis p → ℂ) (l : ZMod p) :
    fourierSchrod (conv f g) l = fourierSchrod f l * fourierSchrod g l := by
  simp only [fourierSchrod, conv_sum f g (schrod l), schrod_mul, Finset.sum_mul_sum,
    smul_mul_smul_comm]

lemma part4 [Fact p.Prime] (R : Type) [CommRing R] (Φ : (Heis p → ℂ) → R)
    (hΦ : Function.Injective Φ) : ¬ (∀ f g, Φ (conv f g) = Φ f * Φ g) := by
  intro h
  have hc : ∀ f g : Heis p → ℂ, conv f g = conv g f := fun f g => hΦ (by rw [h, h, mul_comm])
  have key : ∀ (s t x : Heis p), conv (fun y => if y = s then (1 : ℂ) else 0)
      (fun y => if y = t then (1 : ℂ) else 0) x = if hMul s t = x then 1 else 0 := by
    intro s t x
    unfold conv
    rw [Fintype.sum_eq_single s]
    · rw [Fintype.sum_eq_single t]
      · simp
      · intro v hv; simp [hv]
    · intro u hu; apply Finset.sum_eq_zero; intro v _; simp [hu]
  have := congrFun (hc (fun y => if y = ((1, 0, 0) : Heis p) then (1 : ℂ) else 0)
    (fun y => if y = ((0, 1, 0) : Heis p) then (1 : ℂ) else 0)) (1, 1, 1)
  rw [key, key] at this
  simp [hMul] at this

lemma swap3 {α : Type*} (s : Finset α) (F : α → Heis p → Heis p → ℂ) [Fact p.Prime] :
    ∑ a ∈ s, ∑ x, ∑ y, F a x y = ∑ x, ∑ y, ∑ a ∈ s, F a x y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

lemma exp1 [Fact p.Prime] (f g : Heis p → ℂ) :
    ∑ a : ZMod p, ∑ b : ZMod p, star (fourier1D f a b) * fourier1D g a b =
      ∑ x, ∑ y, star (f x) * g y *
        (∑ a : ZMod p, ∑ b : ZMod p, star (char1D a b x) * char1D a b y) := by
  have h : ∀ a b : ZMod p, star (fourier1D f a b) * fourier1D g a b =
      ∑ x, ∑ y, star (f x) * g y * (star (char1D a b x) * char1D a b y) := by
    intro a b
    simp only [fourier1D, star_sum, star_mul', Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  simp only [h]
  have h1 : ∀ a : ZMod p, ∑ b : ZMod p, ∑ x, ∑ y,
      star (f x) * g y * (star (char1D a b x) * char1D a b y) =
      ∑ x, ∑ y, ∑ b : ZMod p, star (f x) * g y * (star (char1D a b x) * char1D a b y) :=
    fun a => swap3 _ _
  rw [Finset.sum_congr rfl (fun a _ => h1 a), swap3]
  simp only [Finset.mul_sum]

lemma exp2 [Fact p.Prime] (f g : Heis p → ℂ) (l : ZMod p) :
    Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l) =
      ∑ x, ∑ y, star (f x) * g y * Matrix.trace ((schrod l x).conjTranspose * schrod l y) := by
  simp only [fourierSchrod, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul_sum,
    smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

lemma k1 [Fact p.Prime] (x y : Heis p) :
    ∑ a : ZMod p, ∑ b : ZMod p, star (char1D a b x) * char1D a b y =
      if y.1 = x.1 ∧ y.2.1 = x.2.1 then (p : ℂ) ^ 2 else 0 := by
  have h : ∀ a b : ZMod p, star (char1D a b x) * char1D a b y =
      addChar (a * (y.1 - x.1)) * addChar (b * (y.2.1 - x.2.1)) := by
    intro a b
    simp only [char1D]
    rw [ac_star_mul, ← ac_add]; congr 1; ring
  simp only [h]
  rw [← Finset.sum_mul_sum, ac_sum, ac_sum]
  by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2.1 = x.2.1 <;> simp [h1, h2, sq, sub_eq_zero]

lemma tr_schrod [Fact p.Prime] (l : ZMod p) (x y : Heis p) :
    Matrix.trace ((schrod l x).conjTranspose * schrod l y) =
      if x.1 = y.1 then addChar (l * (y.2.2 - x.2.2)) *
        ∑ j : ZMod p, addChar (j * (l * (y.2.1 - x.2.1))) else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, schrod,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, add_right_inj]
  by_cases hxy : x.1 = y.1
  · simp only [hxy, if_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ac_star_mul, ← ac_add]; congr 1; ring
  · have hyx : ¬ y.1 = x.1 := fun h => hxy h.symm
    simp [hxy, hyx]

lemma k2 [Fact p.Prime] (x y : Heis p) :
    ∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      Matrix.trace ((schrod l x).conjTranspose * schrod l y) =
      if y.1 = x.1 ∧ y.2.1 = x.2.1 then
        (p : ℂ) * ((if y.2.2 - x.2.2 = 0 then (p : ℂ) else 0) - 1) else 0 := by
  have h : ∀ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      Matrix.trace ((schrod l x).conjTranspose * schrod l y) =
      if y.1 = x.1 ∧ y.2.1 = x.2.1 then (p : ℂ) * addChar (l * (y.2.2 - x.2.2)) else 0 := by
    intro l hl
    have hl0 : l ≠ 0 := (Finset.mem_filter.1 hl).2
    rw [tr_schrod, ac_sum]
    by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2.1 = x.2.1
    · simp [h1, h2, mul_comm]
    · have : y.2.1 - x.2.1 ≠ 0 := sub_ne_zero.2 h2
      simp [h1, h2, hl0, this]
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]
  rw [Finset.sum_congr rfl h]
  by_cases hc : y.1 = x.1 ∧ y.2.1 = x.2.1
  · simp only [if_pos hc]
    rw [← Finset.mul_sum, Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _), ac_sum,
      zero_mul, ac_zero]
  · simp only [if_neg hc, Finset.sum_const_zero]

lemma part3 [Fact p.Prime] (f g : Heis p → ℂ) :
    ∑ x : Heis p, star (f x) * g x =
      (1 / (p : ℂ) ^ 3) * (∑ a : ZMod p, ∑ b : ZMod p,
        star (fourier1D f a b) * fourier1D g a b) +
      (1 / (p : ℂ) ^ 2) * (∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [exp1, Finset.sum_congr rfl (fun l _ => exp2 f g l), swap3]
  simp only [k1, ← Finset.mul_sum, k2]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single x]
  · simp
    field_simp
    ring
  · intro y _ hy
    by_cases hc : y.1 = x.1 ∧ y.2.1 = x.2.1
    · have h3 : y.2.2 - x.2.2 ≠ 0 := by
        intro h3
        exact hy (Prod.ext hc.1 (Prod.ext hc.2 (sub_eq_zero.1 h3)))
      simp only [hc, and_self, if_true, h3, if_false]
      field_simp
      ring
    · simp [hc]
  · simp

end OMA.P_mo_413074

theorem OMA.solution : type_of% @OMA.S_mo_413074.main := by
  intro p _
  exact ⟨OMA.P_mo_413074.part1, OMA.P_mo_413074.part2, OMA.P_mo_413074.part3,
    OMA.P_mo_413074.part4⟩
