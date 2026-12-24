import FormalConjectures.GreensOpenProblems.«55»

namespace Green55
open scoped BigOperators
open Complex

open scoped BigOperators
open Complex


/- ### Section 1: Finite Averages, Box Norms, Sampling, and Step Functions -/

section BasicAverages

/-- Normalized average of a complex-valued function on a finite type. -/
public noncomputable def avg {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  (Fintype.card α : ℂ)⁻¹ * ∑ x : α, f x

/-- Normalized average of a real-valued function on a finite type. -/
public noncomputable def ravg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x

public lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa [RCLike.star_def] using Complex.mul_conj' z

public lemma ravg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ravg f := by
  unfold ravg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ => hf x)

public lemma ravg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    ravg f ≤ ravg g := by
  unfold ravg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

public lemma ravg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    ravg (fun _ : α => c) = c := by
  unfold ravg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

public lemma avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) :
    avg (fun _ : α => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

public lemma ravg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    ravg (fun x => f x + g x) = ravg f + ravg g := by
  simp [ravg, Finset.sum_add_distrib, mul_add]

public lemma ravg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    ravg (fun x => f x - g x) = ravg f - ravg g := by
  simp [ravg, Finset.sum_sub_distrib, mul_sub]

public lemma ravg_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    ravg (fun x => c * f x) = c * ravg f := by
  simp only [ravg, ← Finset.mul_sum]; ring

public lemma ravg_mul_const {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    ravg (fun x => f x * c) = ravg f * c := by
  simp only [ravg, ← Finset.sum_mul]; ring

public lemma avg_add {α : Type*} [Fintype α] (f g : α → ℂ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, mul_add]

public lemma avg_sub {α : Type*} [Fintype α] (f g : α → ℂ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, mul_sub]

public lemma avg_const_mul {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← Finset.mul_sum]; ring

public lemma avg_mul_const {α : Type*} [Fintype α] (f : α → ℂ) (c : ℂ) :
    avg (fun x => f x * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul]; ring

public lemma avg_star {α : Type*} [Fintype α] (f : α → ℂ) :
    avg (fun x => star (f x)) = star (avg f) := by
  simp [avg]

public lemma avg_re {α : Type*} [Fintype α] (f : α → ℂ) :
    (avg f).re = ravg (fun x => (f x).re) := by
  simp [avg, ravg, Complex.re_sum]

public lemma norm_avg_le {α : Type*} [Fintype α] (f : α → ℂ) :
    ‖avg f‖ ≤ ravg (fun x => ‖f x‖) := by
  unfold avg ravg
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

public lemma avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  unfold avg
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  ring

public lemma ravg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    ravg f = ravg (fun a => ravg (fun b => f (a, b))) := by
  unfold ravg
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  ring

public lemma avg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℂ) :
    avg (fun a => avg (fun b => f a b)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

public lemma ravg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    ravg (fun a => ravg (fun b => f a b)) = ravg (fun b => ravg (fun a => f a b)) := by
  unfold ravg
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

public lemma avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℂ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

public lemma ravg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    ravg (fun a => f (e a)) = ravg f := by
  unfold ravg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

public lemma avg_add_right {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (f : G → ℂ) :
    avg (fun x => f (x + a)) = avg f :=
  avg_equiv (Equiv.addRight a) f

public lemma ravg_add_right {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (f : G → ℝ) :
    ravg (fun x => f (x + a)) = ravg f :=
  ravg_equiv (Equiv.addRight a) f

public lemma exists_of_ravg_le {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : ravg f ≤ c) : ∃ x : α, f x ≤ c := by
  by_contra hall
  push Not at hall
  have hlt : c < ravg f := by
    rw [← ravg_const (α := α) c]
    unfold ravg
    apply mul_lt_mul_of_pos_left
    · exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hall x)
    · exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  linarith

public lemma exists_of_ravg_ge {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : c ≤ ravg f) : ∃ x : α, c ≤ f x := by
  have h' : ravg (fun x => -f x) ≤ -c := by
    have : ravg (fun x => -f x) = -ravg f := by
      simp [ravg, Finset.sum_neg_distrib]
    linarith
  obtain ⟨x, hx⟩ := exists_of_ravg_le h'
  exact ⟨x, by linarith⟩

public lemma exists_of_ravg_lt {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : ravg f < c) : ∃ x : α, f x < c := by
  by_contra hall
  push Not at hall
  have hle : c ≤ ravg f := by
    rw [← ravg_const (α := α) c]
    exact ravg_mono hall
  linarith

public lemma ravg_cauchy_schwarz {α : Type*} [Fintype α] (f g : α → ℝ) :
    (ravg (fun x => f x * g x)) ^ 2 ≤ ravg (fun x => (f x) ^ 2) * ravg (fun x => (g x) ^ 2) := by
  unfold ravg
  rw [mul_pow, show ((Fintype.card α : ℝ)⁻¹ * ∑ x, f x ^ 2) *
      ((Fintype.card α : ℝ)⁻¹ * ∑ x, g x ^ 2) =
      ((Fintype.card α : ℝ)⁻¹) ^ 2 * ((∑ x, f x ^ 2) * (∑ x, g x ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g) (sq_nonneg _)

public lemma ravg_sq_le_ravg_sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (ravg f) ^ 2 ≤ ravg (fun x => (f x) ^ 2) := by
  have h := ravg_cauchy_schwarz f (fun _ => (1 : ℝ))
  simp [ravg_const] at h
  exact h

public lemma avg_cauchy_schwarz {α : Type*} [Fintype α] (f g : α → ℂ) :
    ‖avg (fun x => f x * g x)‖ ^ 2 ≤
      ravg (fun x => ‖f x‖ ^ 2) * ravg (fun x => ‖g x‖ ^ 2) := by
  calc ‖avg (fun x => f x * g x)‖ ^ 2
      ≤ (ravg (fun x => ‖f x * g x‖)) ^ 2 := by
        gcongr; exact norm_avg_le _
    _ = (ravg (fun x => ‖f x‖ * ‖g x‖)) ^ 2 := by
        simp_rw [norm_mul]
    _ ≤ ravg (fun x => ‖f x‖ ^ 2) * ravg (fun x => ‖g x‖ ^ 2) :=
        ravg_cauchy_schwarz _ _

public lemma norm_avg_sq_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    ‖avg f‖ ^ 2 ≤ ravg (fun x => ‖f x‖ ^ 2) := by
  have h := avg_cauchy_schwarz f (fun _ => (1 : ℂ))
  simp [ravg_const] at h
  exact h

public lemma ravg_indicator_le_div {α : Type*} [Fintype α] {f : α → ℝ} {t : ℝ}
    (hf : ∀ x, 0 ≤ f x) (ht : 0 < t) :
    ravg (fun x => if t ≤ f x then (1 : ℝ) else 0) ≤ ravg f / t := by
  rw [le_div_iff₀ ht, ← ravg_mul_const]
  apply ravg_mono
  intro x
  split_ifs with hx
  · linarith
  · linarith [hf x]

/-- General rectangular box norm fourth power on a product `A × B` of finite types. -/
public noncomputable def boxNorm4' {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) : ℝ :=
  (avg (fun w : A × A × B × B =>
    g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2)) *
    star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2))).re

public lemma boxNorm4_eq_boxNorm4' {G : Type*} [Fintype G] (g : G × G → ℂ) :
    boxNorm4 g = boxNorm4' g := by
  unfold boxNorm4 boxNorm4' avg
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.sum_prod_type]
  rw [Complex.mul_re]
  have hcast : ((Fintype.card G * (Fintype.card G * (Fintype.card G * Fintype.card G)) : ℕ) : ℂ)⁻¹ =
      (((Fintype.card G : ℝ) ^ 4)⁻¹ : ℝ) := by
    push_cast; ring_nf
  rw [hcast, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_div]

public lemma boxNorm4'_eq_ravg_sq {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) :
    boxNorm4' g = ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) := by
  unfold boxNorm4'
  have hsum : avg (fun w : A × A × B × B =>
      g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2)) *
      star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2)) =
      avg (fun p : B × B =>
        (avg (fun a : A => g (a, p.1) * star (g (a, p.2)))) *
        star (avg (fun a : A => g (a, p.1) * star (g (a, p.2))))) := by
    unfold avg
    simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
      star_mul', star_inv₀, star_natCast, star_sum, star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b₁
      rw [Finset.sum_comm]
      arg 2; ext a₁
      rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b₁; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b₁; arg 2; ext b₂; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
      Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    ring
  rw [hsum, avg_re]
  congr 1; ext p
  rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]

public lemma boxNorm4'_nonneg {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) :
    0 ≤ boxNorm4' g := by
  rw [boxNorm4'_eq_ravg_sq]
  exact ravg_nonneg fun _ => sq_nonneg _

public lemma boxNorm4'_le_one {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {g : A × B → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) : boxNorm4' g ≤ 1 := by
  rw [boxNorm4'_eq_ravg_sq]
  rw [← ravg_const (α := B × B) (1 : ℝ)]
  apply ravg_mono
  intro p
  have h1 : ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ≤ 1 := by
    calc ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖
        ≤ ravg (fun a : A => ‖g (a, p.1) * star (g (a, p.2))‖) := norm_avg_le _
      _ ≤ ravg (fun _ : A => (1 : ℝ)) := by
          apply ravg_mono; intro a
          rw [norm_mul, norm_star]
          exact mul_le_one₀ (hg _) (norm_nonneg _) (hg _)
      _ = 1 := ravg_const 1
  nlinarith [norm_nonneg (avg (fun a : A => g (a, p.1) * star (g (a, p.2))))]

public lemma rect_cs_factor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f₁ : X × Z → ℂ) (f₂ : Y × Z → ℂ) :
    (ravg (fun p : X × Y => ‖avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))‖ ^ 2)) ^ 2 ≤
      boxNorm4' f₁ * boxNorm4' f₂ := by
  have heq : ravg (fun p : X × Y => ‖avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))‖ ^ 2) =
      (avg (fun q : Z × Z =>
        (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
        star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re := by
    have hre_lhs : ravg (fun p : X × Y => ‖avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))‖ ^ 2) =
        (avg (fun p : X × Y =>
          (avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))) *
          star (avg (fun z : Z => f₁ (p.1, z) * star (f₂ (p.2, z)))))).re := by
      rw [avg_re]
      congr 1; ext p
      rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hre_lhs]
    congr 1
    unfold avg
    simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
      star_mul', star_inv₀, star_natCast, star_sum, star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext y
      rw [Finset.sum_comm]
      arg 2; ext z₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext z₁
      rw [Finset.sum_comm]
      arg 2; ext z₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext z₁; arg 2; ext z₂; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [heq]
  calc ((avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re) ^ 2
      ≤ ‖avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))‖ ^ 2 := by
        have := Complex.abs_re_le_norm (avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2))))))
        nlinarith [abs_nonneg (avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re,
          sq_abs (avg (fun q : Z × Z =>
          (avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))) *
          star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2)))))).re]
    _ ≤ ravg (fun q : Z × Z => ‖avg (fun x : X => f₁ (x, q.1) * star (f₁ (x, q.2)))‖ ^ 2) *
        ravg (fun q : Z × Z => ‖star (avg (fun y : Y => f₂ (y, q.1) * star (f₂ (y, q.2))))‖ ^ 2) :=
        avg_cauchy_schwarz _ _
    _ = boxNorm4' f₁ * boxNorm4' f₂ := by
        simp_rw [norm_star, ← boxNorm4'_eq_ravg_sq]

/-- Lemma 2.1 (Rectangular Cauchy–Schwarz, mixed four-function form). -/
public lemma rect_cauchy_schwarz {A₀ A₁ B₀ B₁ : Type*}
    [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁]
    (g₀₀ : A₀ × B₀ → ℂ) (g₀₁ : A₀ × B₁ → ℂ) (g₁₀ : A₁ × B₀ → ℂ) (g₁₁ : A₁ × B₁ → ℂ) :
    ‖avg (fun w : A₀ × A₁ × B₀ × B₁ =>
      g₀₀ (w.1, w.2.2.1) * star (g₀₁ (w.1, w.2.2.2)) *
      star (g₁₀ (w.2.1, w.2.2.1)) * g₁₁ (w.2.1, w.2.2.2))‖ ^ 4 ≤
      boxNorm4' g₀₀ * boxNorm4' g₀₁ * boxNorm4' g₁₀ * boxNorm4' g₁₁ := by
  have h1 : avg (fun w : A₀ × A₁ × B₀ × B₁ =>
      g₀₀ (w.1, w.2.2.1) * star (g₀₁ (w.1, w.2.2.2)) *
      star (g₁₀ (w.2.1, w.2.2.1)) * g₁₁ (w.2.1, w.2.2.2)) =
      avg (fun a : A₀ × A₁ =>
        (avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀)))) *
        (avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))) := by
    unfold avg
    simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    conv_lhs => arg 2; ext a₀; arg 2; ext a₁; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun a₁ _ =>
      Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₀ _ => ?_
    ring
  rw [h1]
  have hcs1 := avg_cauchy_schwarz
    (fun a : A₀ × A₁ => avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))))
    (fun a : A₀ × A₁ => avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))
  have hR0 := rect_cs_factor g₀₀ g₁₀
  have hR1 : (ravg (fun a : A₀ × A₁ =>
      ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ ^ 2)) ^ 2 ≤
      boxNorm4' g₀₁ * boxNorm4' g₁₁ := by
    have heq2 : ∀ a : A₀ × A₁,
        ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ =
        ‖avg (fun b₁ : B₁ => g₀₁ (a.1, b₁) * star (g₁₁ (a.2, b₁)))‖ := by
      intro a
      rw [← norm_star, ← avg_star]
      congr 2; ext b₁; simp [mul_comm]
    simp_rw [heq2]
    exact rect_cs_factor g₀₁ g₁₁
  have hsq : (‖avg (fun a : A₀ × A₁ =>
      avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))) *
      avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))‖ ^ 2) ^ 2 ≤
      (ravg (fun a : A₀ × A₁ => ‖avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀)))‖ ^ 2) *
       ravg (fun a : A₀ × A₁ => ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ ^ 2)) ^ 2 := by
    gcongr
  calc ‖avg (fun a : A₀ × A₁ =>
          avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))) *
          avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))‖ ^ 4
      = (‖avg (fun a : A₀ × A₁ =>
          avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀))) *
          avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁)))‖ ^ 2) ^ 2 := by ring
    _ ≤ (ravg (fun a : A₀ × A₁ => ‖avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀)))‖ ^ 2)) ^ 2 *
        (ravg (fun a : A₀ × A₁ => ‖avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))‖ ^ 2)) ^ 2 := by
        rw [← mul_pow]; exact hsq
    _ ≤ (boxNorm4' g₀₀ * boxNorm4' g₁₀) * (boxNorm4' g₀₁ * boxNorm4' g₁₁) :=
        mul_le_mul hR0 hR1 (sq_nonneg _) (mul_nonneg (boxNorm4'_nonneg _) (boxNorm4'_nonneg _))
    _ = boxNorm4' g₀₀ * boxNorm4' g₀₁ * boxNorm4' g₁₀ * boxNorm4' g₁₁ := by ring

/-- Lemma 2.1 (second part): correlation with a rank-1 product is bounded by the box norm. -/
public lemma norm_avg_mul_prod_pow_four_le_boxNorm4' {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (g : A × B → ℂ) {u : A → ℂ} {v : B → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ b, ‖v b‖ ≤ 1) :
    ‖avg (fun z : A × B => g z * u z.1 * v z.2)‖ ^ 4 ≤ boxNorm4' g := by
  rw [avg_prod]
  have h1 : ‖avg (fun a : A => avg (fun b : B => g (a, b) * u a * v b))‖ ^ 2 ≤
      ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) := by
    have heq : ∀ a : A, avg (fun b : B => g (a, b) * u a * v b) =
        u a * avg (fun b : B => g (a, b) * v b) := by
      intro a; rw [← avg_const_mul]; congr 1; ext b; ring
    simp_rw [heq]
    have hu_sq : ravg (fun a : A => ‖u a‖ ^ 2) ≤ 1 := by
      rw [← ravg_const (α := A) (1 : ℝ)]
      exact ravg_mono fun a => by nlinarith [hu a, norm_nonneg (u a)]
    calc ‖avg (fun a : A => u a * avg (fun b : B => g (a, b) * v b))‖ ^ 2
        ≤ ravg (fun a : A => ‖u a‖ ^ 2) *
          ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) :=
          avg_cauchy_schwarz _ _
      _ ≤ 1 * ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hu_sq (ravg_nonneg fun _ => sq_nonneg _)
      _ = ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) := one_mul _
  have h2 : (ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2)) ^ 2 ≤ boxNorm4' g := by
    have heq : ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) =
        (avg (fun p : B × B => (v p.1 * star (v p.2)) *
          avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re := by
      have hre_lhs : ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2) =
          (avg (fun a : A => (avg (fun b : B => g (a, b) * v b)) *
            star (avg (fun b : B => g (a, b) * v b)))).re := by
        rw [avg_re]; congr 1; ext a; rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
      rw [hre_lhs]; congr 1
      unfold avg
      simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
        star_mul', star_inv₀, star_natCast, star_sum,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
        Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [heq, boxNorm4'_eq_ravg_sq]
    have hv_sq : ravg (fun p : B × B => ‖v p.1 * star (v p.2)‖ ^ 2) ≤ 1 := by
      rw [← ravg_const (α := B × B) (1 : ℝ)]
      apply ravg_mono; intro p
      rw [norm_mul, norm_star]
      have hm := mul_le_one₀ (hv p.1) (norm_nonneg _) (hv p.2)
      have h0 : 0 ≤ ‖v p.1‖ * ‖v p.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    calc ((avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re) ^ 2
        ≤ ‖avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))‖ ^ 2 := by
          have := Complex.abs_re_le_norm (avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2)))))
          nlinarith [sq_abs (avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re,
            abs_nonneg (avg (fun p : B × B => (v p.1 * star (v p.2)) *
            avg (fun a : A => g (a, p.1) * star (g (a, p.2))))).re]
      _ ≤ ravg (fun p : B × B => ‖v p.1 * star (v p.2)‖ ^ 2) *
          ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) :=
          avg_cauchy_schwarz _ _
      _ ≤ 1 * ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hv_sq (ravg_nonneg fun _ => sq_nonneg _)
      _ = ravg (fun p : B × B => ‖avg (fun a : A => g (a, p.1) * star (g (a, p.2)))‖ ^ 2) :=
          one_mul _
  calc ‖avg (fun a : A => avg (fun b : B => g (a, b) * u a * v b))‖ ^ 4
      = (‖avg (fun a : A => avg (fun b : B => g (a, b) * u a * v b))‖ ^ 2) ^ 2 := by ring
    _ ≤ (ravg (fun a : A => ‖avg (fun b : B => g (a, b) * v b)‖ ^ 2)) ^ 2 := by gcongr
    _ ≤ boxNorm4' g := h2

/-- Rectangle product $\square g(a_0, a_1, b_0, b_1)$. -/
public noncomputable def rectProd {G : Type*} (g : G × G → ℂ) (w : G × G × G × G) : ℂ :=
  g (w.1, w.2.2.1) * star (g (w.1, w.2.2.2)) * star (g (w.2.1, w.2.2.1)) * g (w.2.1, w.2.2.2)

/-- Simultaneous shift average $I_G F(w) = \mathbb{E}_h F(w + (h,h,h,h))$. -/
public noncomputable def avgShift4 {G : Type*} [AddCommGroup G] [Fintype G]
    (F : G × G × G × G → ℂ) (w : G × G × G × G) : ℂ :=
  avg (fun h : G => F (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h))

/-- Directional cube average $\beta(g) = \mathbb{E}_h \|\Delta_{(h,h)} g\|_\square^4$. -/
public noncomputable def cubeAvg {G : Type*} [AddCommGroup G] [Fintype G] (g : G × G → ℂ) : ℝ :=
  ravg (fun h : G => boxNorm4 (multiplicativeDerivative (h, h) g))

/-- Rectangle identity (3): $\beta(g) = \mathbb{E}_w |I_G (\square g)(w)|^2$. -/
public lemma cubeAvg_eq_ravg_avgShift4_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (g : G × G → ℂ) :
    cubeAvg g = ravg (fun w : G × G × G × G => ‖avgShift4 (rectProd g) w‖ ^ 2) := by
  unfold cubeAvg
  simp_rw [boxNorm4_eq_boxNorm4', boxNorm4']
  have h1 : avg (fun h : G => avg (fun w : G × G × G × G =>
      rectProd (multiplicativeDerivative (h, h) g) w)) =
      avg (fun w : G × G × G × G =>
        rectProd g w * star (avgShift4 (rectProd g) w)) := by
    rw [avg_comm]
    congr 1; ext w
    unfold avgShift4
    rw [← avg_star, ← avg_const_mul]
    congr 1; ext h
    simp only [rectProd, multiplicativeDerivative, Prod.mk_add_mk, star_mul', star_star]
    ring
  have h2 : avg (fun w : G × G × G × G => rectProd g w * star (avgShift4 (rectProd g) w)) =
      avg (fun w : G × G × G × G =>
        avgShift4 (rectProd g) w * star (avgShift4 (rectProd g) w)) := by
    have hinv : ∀ k : G, avg (fun w : G × G × G × G =>
        rectProd g w * star (avgShift4 (rectProd g) w)) =
        avg (fun w : G × G × G × G =>
          rectProd g (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k) *
          star (avgShift4 (rectProd g) w)) := by
      intro k
      let e : (G × G × G × G) ≃ (G × G × G × G) :=
        { toFun := fun w => (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k)
          invFun := fun w => (w.1 - k, w.2.1 - k, w.2.2.1 - k, w.2.2.2 - k)
          left_inv := fun w => by ext <;> simp
          right_inv := fun w => by ext <;> simp }
      rw [← avg_equiv e]
      congr 1; ext w
      congr 2
      unfold avgShift4
      have hsh : avg (fun h : G => rectProd g (w.1 + k + h, w.2.1 + k + h, w.2.2.1 + k + h, w.2.2.2 + k + h)) =
          avg (fun h : G => rectProd g (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h)) := by
        rw [← avg_add_right k (fun h => rectProd g (w.1 + h, w.2.1 + h, w.2.2.1 + h, w.2.2.2 + h))]
        congr 1; ext h; congr 1
        exact Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (by ac_rfl)))
      exact hsh
    have hne : Nonempty G := ⟨0⟩
    calc avg (fun w : G × G × G × G => rectProd g w * star (avgShift4 (rectProd g) w))
        = avg (fun k : G => avg (fun w : G × G × G × G =>
            rectProd g w * star (avgShift4 (rectProd g) w))) := (avg_const _).symm
      _ = avg (fun k : G => avg (fun w : G × G × G × G =>
            rectProd g (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k) *
            star (avgShift4 (rectProd g) w))) := by congr 1; ext k; exact hinv k
      _ = avg (fun w : G × G × G × G =>
            avg (fun k : G => rectProd g (w.1 + k, w.2.1 + k, w.2.2.1 + k, w.2.2.2 + k) *
            star (avgShift4 (rectProd g) w))) := avg_comm _
      _ = avg (fun w : G × G × G × G =>
            avgShift4 (rectProd g) w * star (avgShift4 (rectProd g) w)) := by
          congr 1; ext w; rw [avg_mul_const]; rfl
  have hlhs : ravg (fun h : G =>
      (avg (fun w : G × G × G × G =>
        multiplicativeDerivative (h, h) g (w.1, w.2.2.1) *
        star (multiplicativeDerivative (h, h) g (w.1, w.2.2.2)) *
        star (multiplicativeDerivative (h, h) g (w.2.1, w.2.2.1)) *
        multiplicativeDerivative (h, h) g (w.2.1, w.2.2.2))).re) =
      (avg (fun h : G =>
        avg (fun w : G × G × G × G => rectProd (multiplicativeDerivative (h, h) g) w))).re := by
    rw [avg_re]; rfl
  rw [hlhs, h1, h2, avg_re]
  congr 1; ext w
  rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]

/-- Lemma 2.2 (Sampling a Hilbert-space average) for finite-dimensional vector fields. -/
public lemma hilbert_sample {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Nonempty ι]
    (X : Ω → ι → ℂ) (hX : ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) ≤ 1)
    {q : ℕ} (hq : 0 < q) :
    ∃ s : Fin q → Ω,
      ravg (fun i : ι =>
        ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) i) - avg (fun ω => X ω i)‖ ^ 2) ≤ (q : ℝ)⁻¹ := by
  let Y : Ω → ι → ℂ := fun ω i => X ω i - avg (fun ω' => X ω' i)
  have hY0 : ∀ i : ι, avg (fun ω => Y ω i) = 0 := by
    intro i; simp [Y, avg_sub, avg_const]
  have hYnorm : ravg (fun ω => ravg (fun i => ‖Y ω i‖ ^ 2)) ≤ 1 := by
    have h1 : ∀ i : ι, ravg (fun ω => ‖Y ω i‖ ^ 2) =
        ravg (fun ω => ‖X ω i‖ ^ 2) - ‖avg (fun ω => X ω i)‖ ^ 2 := by
      intro i
      have hre : ∀ ω : Ω, ‖Y ω i‖ ^ 2 =
          ‖X ω i‖ ^ 2 - 2 * (X ω i * star (avg (fun ω' => X ω' i))).re +
          ‖avg (fun ω' => X ω' i)‖ ^ 2 := by
        intro ω
        have hsub : ‖X ω i - avg (fun ω' => X ω' i)‖ ^ 2 =
            (X ω i - avg (fun ω' => X ω' i)).re ^ 2 +
            (X ω i - avg (fun ω' => X ω' i)).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hx : ‖X ω i‖ ^ 2 = (X ω i).re ^ 2 + (X ω i).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have ha : ‖avg (fun ω' => X ω' i)‖ ^ 2 =
            (avg (fun ω' => X ω' i)).re ^ 2 + (avg (fun ω' => X ω' i)).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hmul : (X ω i * star (avg (fun ω' => X ω' i))).re =
            (X ω i).re * (avg (fun ω' => X ω' i)).re +
            (X ω i).im * (avg (fun ω' => X ω' i)).im := by
          simp [Complex.mul_re]
        dsimp only [Y]
        rw [hsub, hx, ha, hmul, Complex.sub_re, Complex.sub_im]
        ring
      simp_rw [hre, ravg_add, ravg_sub, ravg_const_mul, ravg_const, ← avg_re, avg_mul_const]
      rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
      ring
    rw [ravg_comm]
    calc ravg (fun i => ravg (fun ω => ‖Y ω i‖ ^ 2))
        = ravg (fun i => ravg (fun ω => ‖X ω i‖ ^ 2) - ‖avg (fun ω => X ω i)‖ ^ 2) := by
          congr 1; ext i; exact h1 i
      _ ≤ ravg (fun i => ravg (fun ω => ‖X ω i‖ ^ 2)) :=
          ravg_mono fun i => by linarith [sq_nonneg ‖avg (fun ω => X ω i)‖]
      _ = ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) := ravg_comm _
      _ ≤ 1 := hX
  have havg_sample : ravg (fun s : Fin q → Ω =>
      ravg (fun i : ι => ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2)) =
      (q : ℝ)⁻¹ * ravg (fun ω => ravg (fun i => ‖Y ω i‖ ^ 2)) := by
    rw [ravg_comm]
    have hpt : ∀ i : ι,
        ravg (fun s : Fin q → Ω => ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2) =
        (q : ℝ)⁻¹ * ravg (fun ω => ‖Y ω i‖ ^ 2) := by
      intro i
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hexp : ∀ s : Fin q → Ω,
          ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2 =
          ((q : ℝ)⁻¹ ^ 2) * (∑ j₁ : Fin q, ∑ j₂ : Fin q, Y (s j₁) i * star (Y (s j₂) i)).re := by
        intro s
        rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
        congr 1
        have hsq : ‖∑ j : Fin q, Y (s j) i‖ ^ 2 =
            ((∑ j : Fin q, Y (s j) i) * star (∑ j : Fin q, Y (s j) i)).re := by
          rw [mul_star_self_eq_norm_sq, Complex.ofReal_re]
        rw [hsq, star_sum, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun j₁ _ => ?_; rw [Finset.mul_sum]
      simp_rw [hexp, ravg_const_mul, ← avg_re]
      have hsum_avg : avg (fun s : Fin q → Ω => ∑ j₁ : Fin q, ∑ j₂ : Fin q, Y (s j₁) i * star (Y (s j₂) i)) =
          ∑ j₁ : Fin q, ∑ j₂ : Fin q, avg (fun s : Fin q → Ω => Y (s j₁) i * star (Y (s j₂) i)) := by
        simp [avg, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
      rw [hsum_avg]
      have hterm : ∀ j₁ j₂ : Fin q,
          avg (fun s : Fin q → Ω => Y (s j₁) i * star (Y (s j₂) i)) =
          if j₁ = j₂ then (ravg (fun ω => ‖Y ω i‖ ^ 2) : ℂ) else 0 := by
        intro j₁ j₂
        by_cases hj : j₁ = j₂
        · subst hj
          simp only [↓reduceIte]
          let e : (Fin q → Ω) ≃ Ω × ({j : Fin q // j ≠ j₁} → Ω) :=
            { toFun := fun s => (s j₁, fun j => s j.1)
              invFun := fun p j => if h : j = j₁ then p.1 else p.2 ⟨j, h⟩
              left_inv := fun s => by ext j; dsimp; split_ifs with h <;> simp [h]
              right_inv := fun p => by
                rcases p with ⟨a, f⟩
                apply Prod.ext
                · simp
                · ext ⟨j, hj⟩; simp [hj] }
          rw [← avg_equiv e.symm]
          have hsimp : ∀ p : Ω × ({j : Fin q // j ≠ j₁} → Ω),
              Y (e.symm p j₁) i * star (Y (e.symm p j₁) i) = ((‖Y p.1 i‖ ^ 2 : ℝ) : ℂ) := by
            intro p
            have hp : e.symm p j₁ = p.1 := by simp [e]
            rw [hp, mul_star_self_eq_norm_sq]
          simp_rw [hsimp]
          rw [avg_prod]
          simp_rw [avg_const]
          simp [avg, ravg]
        · simp only [hj, ↓reduceIte]
          let e : (Fin q → Ω) ≃ Ω × Ω × ({j : Fin q // j ≠ j₁ ∧ j ≠ j₂} → Ω) :=
            { toFun := fun s => (s j₁, s j₂, fun j => s j.1)
              invFun := fun p j =>
                if h1 : j = j₁ then p.1
                else if h2 : j = j₂ then p.2.1
                else p.2.2 ⟨j, h1, h2⟩
              left_inv := fun s => by ext j; dsimp; split_ifs <;> simp_all
              right_inv := fun p => by
                rcases p with ⟨a, b, f⟩
                apply Prod.ext
                · simp
                · apply Prod.ext
                  · simp [Ne.symm hj]
                  · ext ⟨j, h1, h2⟩; simp [h1, h2] }
          rw [← avg_equiv e.symm]
          have hsimp : ∀ p : Ω × Ω × ({j : Fin q // j ≠ j₁ ∧ j ≠ j₂} → Ω),
              Y (e.symm p j₁) i * star (Y (e.symm p j₂) i) = Y p.1 i * star (Y p.2.1 i) := by
            intro p; simp [e, Ne.symm hj]
          simp_rw [hsimp]
          rw [avg_prod]
          have hinner : ∀ a : Ω, avg (fun b : Ω × ({j : Fin q // j ≠ j₁ ∧ j ≠ j₂} → Ω) =>
              Y a i * star (Y b.1 i)) = 0 := by
            intro a
            rw [avg_prod]
            simp_rw [avg_const]
            rw [avg_const_mul, avg_star, hY0 i, star_zero, mul_zero]
          simp_rw [hinner]
          exact avg_const 0
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp
    simp_rw [hpt]
    rw [ravg_const_mul, ravg_comm]
  have hle : ravg (fun s : Fin q → Ω =>
      ravg (fun i : ι => ‖(q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i‖ ^ 2)) ≤ (q : ℝ)⁻¹ := by
    rw [havg_sample]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) hYnorm
  obtain ⟨s, hs⟩ := exists_of_ravg_le hle
  refine ⟨s, ?_⟩
  have heq : ∀ i : ι,
      (q : ℂ)⁻¹ * ∑ j : Fin q, Y (s j) i =
      (q : ℂ)⁻¹ * ∑ j : Fin q, X (s j) i - avg (fun ω => X ω i) := by
    intro i
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    congr 1; field_simp
  simp_rw [heq] at hs
  exact hs

/-- An `L`-step function on `G × G` is constant on a product of two partitions of size at most `L`. -/
public def IsStep {G α : Type*} (L : ℕ) (h : G × G → α) : Prop :=
  ∃ (p q : G → Fin L) (tbl : Fin L → Fin L → α), ∀ a b, h (a, b) = tbl (p a) (q b)

public lemma isStep_mono {G α : Type*} [Nonempty G] {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {h : G × G → α}
    (hs : IsStep L₁ h) : IsStep L₂ h := by
  rcases hs with ⟨p, q, tbl, htbl⟩
  have hpos : 0 < L₁ := Fin.pos (p (Classical.arbitrary G))
  let zero : Fin L₁ := ⟨0, hpos⟩
  refine ⟨fun a => Fin.castLE hL (p a), fun b => Fin.castLE hL (q b),
    fun i j => tbl (if hi : i.1 < L₁ then ⟨i.1, hi⟩ else zero)
                   (if hj : j.1 < L₁ then ⟨j.1, hj⟩ else zero), ?_⟩
  intro a b
  simp [htbl a b]

public lemma isStep_translate {G α : Type*} [AddCommGroup G] {L : ℕ} {h : G × G → α}
    (hs : IsStep L h) (t : G) :
    IsStep L (fun z => h (z.1 + t, z.2 + t)) := by
  rcases hs with ⟨p, q, tbl, htbl⟩
  exact ⟨fun a => p (a + t), fun b => q (b + t), tbl, fun a b => htbl (a + t) (b + t)⟩

public lemma isStep_map {G α β : Type*} {L : ℕ} {h : G × G → α}
    (hs : IsStep L h) (φ : α → β) : IsStep L (fun z => φ (h z)) := by
  rcases hs with ⟨p, q, tbl, htbl⟩
  exact ⟨p, q, fun i j => φ (tbl i j), fun a b => by dsimp only; rw [htbl a b]⟩

public lemma isStep_pair {G α β : Type*} {L₁ L₂ : ℕ} {h₁ : G × G → α} {h₂ : G × G → β}
    (hs₁ : IsStep L₁ h₁) (hs₂ : IsStep L₂ h₂) :
    IsStep (L₁ * L₂) (fun z => (h₁ z, h₂ z)) := by
  rcases hs₁ with ⟨p₁, q₁, tbl₁, htbl₁⟩
  rcases hs₂ with ⟨p₂, q₂, tbl₂, htbl₂⟩
  let e : Fin L₁ × Fin L₂ ≃ Fin (L₁ * L₂) := finProdFinEquiv
  refine ⟨fun a => e (p₁ a, p₂ a), fun b => e (q₁ b, q₂ b),
    fun i j => (tbl₁ (e.symm i).1 (e.symm j).1, tbl₂ (e.symm i).2 (e.symm j).2), ?_⟩
  intro a b
  simp [htbl₁ a b, htbl₂ a b]

/-- Rounding a complex number in the closed unit disk to a finite grid of `(2M+1)^2` points
with error at most `4 / M`. -/
public noncomputable def roundDisk (M : ℕ) (z : ℂ) : ℂ :=
  let clamp : ℝ → ℤ := fun x => max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋)
  let w : ℂ := ⟨(clamp z.re : ℝ) / (M : ℝ), (clamp z.im : ℝ) / (M : ℝ)⟩
  if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ)

public lemma norm_roundDisk_le_one (M : ℕ) (z : ℂ) : ‖roundDisk M z‖ ≤ 1 := by
  let clamp : ℝ → ℤ := fun x => max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋)
  let w : ℂ := ⟨(clamp z.re : ℝ) / (M : ℝ), (clamp z.im : ℝ) / (M : ℝ)⟩
  change ‖if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ)‖ ≤ 1
  split_ifs with hw
  · exact hw
  · have hpos : (0 : ℝ) < ‖w‖ := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']

public lemma norm_sub_roundDisk_le {M : ℕ} (hM : 0 < M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z - roundDisk M z‖ ≤ 4 / (M : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hinv_pos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  let clamp : ℝ → ℤ := fun x => max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋)
  let w : ℂ := ⟨(clamp z.re : ℝ) / (M : ℝ), (clamp z.im : ℝ) / (M : ℝ)⟩
  have hcoord : ∀ x : ℝ, |x| ≤ 1 → |x - (clamp x : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
    intro x hx
    have hx1 : -1 ≤ x := neg_le_of_abs_le hx
    have hx2 : x ≤ 1 := le_of_abs_le hx
    have hfl : (⌊x * (M : ℝ)⌋ : ℝ) ≤ x * (M : ℝ) := Int.floor_le _
    have hfl2 : x * (M : ℝ) - 1 < (⌊x * (M : ℝ)⌋ : ℝ) := by linarith [Int.lt_floor_add_one (x * (M : ℝ))]
    have hlb : -(M : ℤ) ≤ ⌊x * (M : ℝ)⌋ := by
      rw [Int.le_floor]; push_cast; nlinarith
    have hub : ⌊x * (M : ℝ)⌋ ≤ (M : ℤ) := by
      have : (⌊x * (M : ℝ)⌋ : ℝ) ≤ (M : ℝ) := by nlinarith
      exact_mod_cast this
    have hcl : clamp x = ⌊x * (M : ℝ)⌋ := by
      simp [clamp, min_eq_right hub, max_eq_right hlb]
    rw [hcl, abs_le]
    have h1 : (⌊x * (M : ℝ)⌋ : ℝ) / (M : ℝ) ≤ x := (div_le_iff₀ hMR).mpr hfl
    have h2 : x - 1 / (M : ℝ) ≤ (⌊x * (M : ℝ)⌋ : ℝ) / (M : ℝ) := by
      have : (x * (M : ℝ) - 1) / (M : ℝ) ≤ (⌊x * (M : ℝ)⌋ : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right hfl2.le hMR.le
      have hrew : (x * (M : ℝ) - 1) / (M : ℝ) = x - 1 / (M : ℝ) := by
        rw [sub_div, mul_div_cancel_right₀ _ hMR.ne']
      linarith
    constructor <;> linarith
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
  have him : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
  have hzw : ‖z - w‖ ≤ 2 / (M : ℝ) := by
    have h1 : ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im (z - w)
    have hr := hcoord z.re hre
    have hi := hcoord z.im him
    have hre_eq : (z - w).re = z.re - (clamp z.re : ℝ) / (M : ℝ) := rfl
    have him_eq : (z - w).im = z.im - (clamp z.im : ℝ) / (M : ℝ) := rfl
    rw [hre_eq, him_eq] at h1
    have h2m : 1 / (M : ℝ) + 1 / (M : ℝ) = 2 / (M : ℝ) := by ring
    linarith
  have h2le4 : 2 / (M : ℝ) ≤ 4 / (M : ℝ) := by
    have : 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
    have : 4 / (M : ℝ) = 4 * (1 / (M : ℝ)) := by ring
    linarith
  change ‖z - (if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ))‖ ≤ 4 / (M : ℝ)
  split_ifs with hw
  · linarith
  · have hwpos : (0 : ℝ) < ‖w‖ := by linarith
    have hww : ‖w - w / (‖w‖ : ℂ)‖ ≤ ‖w‖ - 1 := by
      have heq : w - w / (‖w‖ : ℂ) = (((‖w‖ - 1) / ‖w‖ : ℝ) : ℂ) * w := by
        have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwpos.ne'
        push_cast; field_simp
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hwpos.le),
        div_mul_cancel₀ _ hwpos.ne']
    have hw_le : ‖w‖ - 1 ≤ ‖z - w‖ := by
      have : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
      rw [norm_sub_rev] at this
      linarith
    have h4m : 2 * (2 / (M : ℝ)) = 4 / (M : ℝ) := by ring
    calc ‖z - w / (‖w‖ : ℂ)‖
        = ‖(z - w) + (w - w / (‖w‖ : ℂ))‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - w / (‖w‖ : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖z - w‖ + (‖w‖ - 1) := by linarith
      _ ≤ 2 * ‖z - w‖ := by linarith
      _ ≤ 4 / (M : ℝ) := by linarith

public noncomputable def roundDiskIdx (M : ℕ) (z : ℂ) : Fin ((2 * M + 1) * (2 * M + 1)) :=
  let clampNat : ℝ → Fin (2 * M + 1) := fun x =>
    let k : ℤ := max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) + (M : ℤ)
    ⟨k.toNat, by
      have h1 : -(M : ℤ) ≤ max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) := le_max_left _ _
      have h2 : min (M : ℤ) ⌊x * (M : ℝ)⌋ ≤ (M : ℤ) := min_le_left _ _
      have h3 : max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) ≤ (M : ℤ) :=
        max_le (by omega) h2
      have hk0 : 0 ≤ k := by dsimp only [k]; omega
      have hk1 : k ≤ 2 * (M : ℤ) := by dsimp only [k]; omega
      omega⟩
  finProdFinEquiv (clampNat z.re, clampNat z.im)

/-- Lemma 2.3 (Approximating product averages by step functions). -/
public lemma approx_prod_avg {G Ω : Type*} [Fintype G] [Nonempty G] [Fintype Ω] [Nonempty Ω]
    (u v : Ω → G → ℂ) (hu : ∀ ω a, ‖u ω a‖ ≤ 1) (hv : ∀ ω b, ‖v ω b‖ ≤ 1)
    {e : ℝ} (he : 0 < e) :
    let q := Nat.ceil (4 / e ^ 2)
    let M := Nat.ceil (32 / e)
    let L := ((2 * M + 1) * (2 * M + 1)) ^ q
    ∃ he_fn : G × G → ℂ, (∀ z, ‖he_fn z‖ ≤ 1) ∧ IsStep L he_fn ∧
      ravg (fun z : G × G => ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ^ 2) ≤ e ^ 2 := by
  intro q M L
  have hq_pos : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hqR : 4 / e ^ 2 ≤ (q : ℝ) := Nat.le_ceil _
  have hMR : 32 / e ≤ (M : ℝ) := Nat.le_ceil _
  have hX : ravg (fun ω : Ω => ravg (fun z : G × G => ‖u ω z.1 * v ω z.2‖ ^ 2)) ≤ 1 := by
    rw [← ravg_const (α := Ω) (1 : ℝ)]
    apply ravg_mono; intro ω
    rw [← ravg_const (α := G × G) (1 : ℝ)]
    apply ravg_mono; intro z
    rw [norm_mul]
    have h1 := mul_le_one₀ (hu ω z.1) (norm_nonneg _) (hv ω z.2)
    have h0 : 0 ≤ ‖u ω z.1‖ * ‖v ω z.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  obtain ⟨s, hs⟩ := hilbert_sample (fun ω (z : G × G) => u ω z.1 * v ω z.2) hX hq_pos
  let he_fn : G × G → ℂ := fun z =>
    (q : ℂ)⁻¹ * ∑ j : Fin q, roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)
  refine ⟨he_fn, ?_, ?_, ?_⟩
  · intro z
    have hqC : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    calc ‖he_fn z‖
        = (q : ℝ)⁻¹ * ‖∑ j : Fin q, roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)‖ := by
          simp [he_fn, norm_inv]
      _ ≤ (q : ℝ)⁻¹ * ∑ j : Fin q, ‖roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (q : ℝ)⁻¹ * ∑ _j : Fin q, (1 : ℝ) := by
          gcongr with j
          rw [norm_mul]
          exact mul_le_one₀ (norm_roundDisk_le_one M _) (norm_nonneg _) (norm_roundDisk_le_one M _)
      _ = 1 := by simp [hqC.ne']
  · let B := (2 * M + 1) * (2 * M + 1)
    let eFin : (Fin q → Fin B) ≃ Fin L :=
      (Fintype.equivFinOfCardEq (by simp [L, B]))
    let p : G → Fin L := fun a => eFin (fun j => roundDiskIdx M (u (s j) a))
    let qf : G → Fin L := fun b => eFin (fun j => roundDiskIdx M (v (s j) b))
    let decode : Fin B → ℂ := fun idx =>
      let pair := finProdFinEquiv.symm idx
      let re_i : ℤ := (pair.1.1 : ℤ) - (M : ℤ)
      let im_i : ℤ := (pair.2.1 : ℤ) - (M : ℤ)
      let w : ℂ := ⟨(re_i : ℝ) / (M : ℝ), (im_i : ℝ) / (M : ℝ)⟩
      if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ)
    have hdec : ∀ z : ℂ, decode (roundDiskIdx M z) = roundDisk M z := by
      intro z
      simp only [decode, roundDiskIdx, Equiv.symm_apply_apply, roundDisk]
      have hre_k : ((max (-(M : ℤ)) (min (M : ℤ) ⌊z.re * (M : ℝ)⌋) + (M : ℤ)).toNat : ℤ) - (M : ℤ) =
          max (-(M : ℤ)) (min (M : ℤ) ⌊z.re * (M : ℝ)⌋) := by
        have h0 : 0 ≤ max (-(M : ℤ)) (min (M : ℤ) ⌊z.re * (M : ℝ)⌋) + (M : ℤ) := by omega
        omega
      have him_k : ((max (-(M : ℤ)) (min (M : ℤ) ⌊z.im * (M : ℝ)⌋) + (M : ℤ)).toNat : ℤ) - (M : ℤ) =
          max (-(M : ℤ)) (min (M : ℤ) ⌊z.im * (M : ℝ)⌋) := by
        have h0 : 0 ≤ max (-(M : ℤ)) (min (M : ℤ) ⌊z.im * (M : ℝ)⌋) + (M : ℤ) := by omega
        omega
      simp only [hre_k, him_k]
    refine ⟨p, qf, fun i j => (q : ℂ)⁻¹ * ∑ k : Fin q, decode (eFin.symm i k) * decode (eFin.symm j k), ?_⟩
    intro a b
    simp only [he_fn, p, qf, Equiv.symm_apply_apply, hdec]
  · have hq_inv : (q : ℝ)⁻¹ ≤ e ^ 2 / 4 := by
      rw [inv_le_comm₀ (Nat.cast_pos.mpr hq_pos) (by positivity)]
      have hinv : (e ^ 2 / 4)⁻¹ = 4 / e ^ 2 := by field_simp
      linarith
    have hround_err : ∀ z : G × G,
        ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z‖ ≤ e / 4 := by
      intro z
      have hqR' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hsub : (q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z =
          (q : ℂ)⁻¹ * ∑ j : Fin q,
            (u (s j) z.1 * v (s j) z.2 - roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)) := by
        simp [he_fn, Finset.sum_sub_distrib, mul_sub]
      rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
      calc (q : ℝ)⁻¹ * ‖∑ j : Fin q, (u (s j) z.1 * v (s j) z.2 -
              roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2))‖
          ≤ (q : ℝ)⁻¹ * ∑ j : Fin q, ‖u (s j) z.1 * v (s j) z.2 -
              roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2)‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ (q : ℝ)⁻¹ * ∑ _j : Fin q, (e / 4) := by
            gcongr with j
            have htel : u (s j) z.1 * v (s j) z.2 -
                roundDisk M (u (s j) z.1) * roundDisk M (v (s j) z.2) =
                (u (s j) z.1 - roundDisk M (u (s j) z.1)) * v (s j) z.2 +
                roundDisk M (u (s j) z.1) * (v (s j) z.2 - roundDisk M (v (s j) z.2)) := by ring
            rw [htel]
            have h4M : 4 / (M : ℝ) ≤ e / 8 := by
              rw [div_le_div_iff₀ (Nat.cast_pos.mpr hM_pos) (by positivity)]
              have : 32 ≤ (M : ℝ) * e := (div_le_iff₀ he).mp hMR
              linarith
            calc ‖(u (s j) z.1 - roundDisk M (u (s j) z.1)) * v (s j) z.2 +
                    roundDisk M (u (s j) z.1) * (v (s j) z.2 - roundDisk M (v (s j) z.2))‖
                ≤ ‖u (s j) z.1 - roundDisk M (u (s j) z.1)‖ * ‖v (s j) z.2‖ +
                  ‖roundDisk M (u (s j) z.1)‖ * ‖v (s j) z.2 - roundDisk M (v (s j) z.2)‖ := by
                  simpa [norm_mul] using norm_add_le
                    ((u (s j) z.1 - roundDisk M (u (s j) z.1)) * v (s j) z.2)
                    (roundDisk M (u (s j) z.1) * (v (s j) z.2 - roundDisk M (v (s j) z.2)))
              _ ≤ (4 / (M : ℝ)) * 1 + 1 * (4 / (M : ℝ)) := by
                  gcongr
                  · exact norm_sub_roundDisk_le hM_pos (hu _ _)
                  · exact hv _ _
                  · exact norm_roundDisk_le_one M _
                  · exact norm_sub_roundDisk_le hM_pos (hv _ _)
              _ ≤ e / 4 := by linarith
        _ = e / 4 := by simp [hqR'.ne']
    have hpt : ∀ z : G × G,
        ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ^ 2 ≤
        2 * ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
             avg (fun ω => u ω z.1 * v ω z.2)‖ ^ 2 +
        2 * (e / 4) ^ 2 := by
      intro z
      have htri : ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ≤
          ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
            avg (fun ω => u ω z.1 * v ω z.2)‖ +
          ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z‖ := by
        calc ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖
            = ‖(avg (fun ω => u ω z.1 * v ω z.2) -
                (q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2)) +
               ((q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z)‖ := by ring_nf
          _ ≤ ‖avg (fun ω => u ω z.1 * v ω z.2) -
                (q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2)‖ +
              ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) - he_fn z‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev]
      have h1 := hround_err z
      nlinarith [sq_nonneg (‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
          avg (fun ω => u ω z.1 * v ω z.2)‖ - e / 4),
        norm_nonneg (avg (fun ω => u ω z.1 * v ω z.2) - he_fn z),
        norm_nonneg ((q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
          avg (fun ω => u ω z.1 * v ω z.2))]
    calc ravg (fun z : G × G => ‖avg (fun ω => u ω z.1 * v ω z.2) - he_fn z‖ ^ 2)
        ≤ ravg (fun z : G × G =>
            2 * ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
                 avg (fun ω => u ω z.1 * v ω z.2)‖ ^ 2 +
            2 * (e / 4) ^ 2) := ravg_mono hpt
      _ = 2 * ravg (fun z : G × G =>
            ‖(q : ℂ)⁻¹ * (∑ j : Fin q, u (s j) z.1 * v (s j) z.2) -
             avg (fun ω => u ω z.1 * v ω z.2)‖ ^ 2) + 2 * (e / 4) ^ 2 := by
          rw [ravg_add, ravg_const_mul, ravg_const]
      _ ≤ 2 * (q : ℝ)⁻¹ + 2 * (e / 4) ^ 2 := by linarith
      _ ≤ 2 * (e ^ 2 / 4) + 2 * (e / 4) ^ 2 := by linarith
      _ ≤ e ^ 2 := by nlinarith

end BasicAverages

/- ### Section 2: Hermitian Matrix Toolbox

Frobenius norm, Euclidean operator norm, Hermitian trace norm, HS-Lipschitz functional calculus,
Powers–Størmer and unitary factor alignment (Appendix C), Weyl's inequality, and rank-1
eigenprojection perturbation (Lemma 5.2). -/

section HermitianMatrixToolbox

open Matrix
open scoped ComplexOrder

/-- Squared Frobenius (Hilbert–Schmidt) norm $\sum_{i,j} |A_{ij}|^2$. -/
public noncomputable def frobSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

/-- Frobenius norm $\|A\|_F = \sqrt{\|A\|_F^2}$. -/
public noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (frobSq A)

public lemma frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

public lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

public lemma frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

public lemma frobSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobSq (0 : Matrix m n ℂ) = 0 := by
  simp [frobSq]

public lemma frobSq_eq_trace_re {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobSq A = (Aᴴ * A).trace.re := by
  unfold frobSq
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]

public lemma frobSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobSq Aᴴ = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

public lemma frobSq_eq_trace_mul_conjTranspose_re {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : frobSq A = (A * Aᴴ).trace.re := by
  rw [← frobSq_conjTranspose A, frobSq_eq_trace_re, conjTranspose_conjTranspose]

public lemma frobSq_mul_unitary_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    frobSq ((U : Matrix m m ℂ) * A) = frobSq A := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U : Matrix m m ℂ)ᴴ, ← star_eq_conjTranspose, Unitary.coe_star_mul_self,
    Matrix.one_mul]

public lemma frobSq_mul_unitary_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    frobSq (A * (U : Matrix n n ℂ)) = frobSq A := by
  rw [← frobSq_conjTranspose, conjTranspose_mul]
  have h : (U : Matrix n n ℂ)ᴴ = ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    simp [star_eq_conjTranspose]
  rw [h, frobSq_mul_unitary_left, frobSq_conjTranspose]

public lemma frobSq_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    frobSq ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) = frobSq A := by
  have h : (U : Matrix n n ℂ)ᴴ = ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    simp [star_eq_conjTranspose]
  rw [h, frobSq_mul_unitary_right, frobSq_mul_unitary_left]

public lemma frobSq_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    frobSq (Matrix.diagonal d) = ∑ i : n, ‖d i‖ ^ 2 := by
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

public lemma frobSq_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    frobSq A = ∑ i : n, (hA.eigenvalues i) ^ 2 := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  have hstar : (star hA.eigenvectorUnitary : Matrix n n ℂ) = (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    rfl
  rw [hstar, frobSq_conj_unitary, frobSq_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq_abs]

public lemma frobSq_sub_expand {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobSq (A - B) = frobSq A + frobSq B - 2 * (Aᴴ * B).trace.re := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re, frobSq_eq_trace_re]
  have h1 : (A - B)ᴴ * (A - B) = Aᴴ * A + Bᴴ * B - Aᴴ * B - Bᴴ * A := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h1, trace_sub, trace_sub, trace_add, Complex.sub_re, Complex.sub_re, Complex.add_re]
  have hsym : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
    have : (Bᴴ * A)ᴴ = Aᴴ * B := by simp [conjTranspose_mul]
    rw [← this, trace_conjTranspose, Complex.star_def, Complex.conj_re]
  linarith

public lemma norm_trace_mul_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : ‖(Aᴴ * B).trace‖ ≤ frobNorm A * frobNorm B := by
  have hsq : ‖(Aᴴ * B).trace‖ ^ 2 ≤ frobSq A * frobSq B := by
    have htr : (Aᴴ * B).trace = ∑ p : m × n, star (A p.1 p.2) * B p.1 p.2 := by
      rw [Matrix.trace, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [htr]
    calc ‖∑ p : m × n, star (A p.1 p.2) * B p.1 p.2‖ ^ 2
        ≤ (∑ p : m × n, ‖star (A p.1 p.2) * B p.1 p.2‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ = (∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
      _ ≤ (∑ p : m × n, ‖A p.1 p.2‖ ^ 2) * (∑ p : m × n, ‖B p.1 p.2‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = frobSq A * frobSq B := by
          simp only [frobSq, Fintype.sum_prod_type]
  have hnn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow, frobNorm_sq, frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

public lemma frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hexp : frobSq (A + B) = frobSq A + frobSq B + 2 * (Aᴴ * B).trace.re := by
      have := frobSq_sub_expand A (-B)
      simp only [sub_neg_eq_add, Matrix.mul_neg, trace_neg, Complex.neg_re,
        frobSq, Matrix.neg_apply, norm_neg] at this ⊢
      linarith
    have hcs : (Aᴴ * B).trace.re ≤ frobNorm A * frobNorm B :=
      (Complex.re_le_norm _).trans (norm_trace_mul_le_frobNorm A B)
    rw [hexp, add_sq, frobNorm_sq, frobNorm_sq]
    linarith
  rw [frobNorm, ← Real.sqrt_sq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))]
  exact Real.sqrt_le_sqrt hsq

public lemma frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm (-A) = frobNorm A := by
  simp [frobNorm, frobSq]

public lemma frobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg, ← frobNorm_neg B]
  exact frobNorm_add_le A (-B)

public lemma frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobNorm (c • A) = ‖c‖ * frobNorm A := by
  unfold frobNorm frobSq
  have : (∑ i : m, ∑ j : n, ‖(c • A) i j‖ ^ 2) = ‖c‖ ^ 2 * ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

public lemma norm_entry_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ frobNorm A := by
  have h1 : ‖A i j‖ ^ 2 ≤ frobSq A := by
    calc ‖A i j‖ ^ 2 ≤ ∑ j' : n, ‖A i j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' : n => ‖A i j'‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : m, ∑ j' : n, ‖A i' j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' : m => ∑ j' : n, ‖A i' j'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [frobNorm, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt h1

public lemma frobNorm_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobSq (A * B) ≤ frobSq A * frobSq B := by
    unfold frobSq
    calc ∑ i : m, ∑ j : n, ‖(A * B) i j‖ ^ 2
        ≤ ∑ i : m, ∑ j : n, (∑ t : k, ‖A i t‖ ^ 2) * (∑ t : k, ‖B t j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [Matrix.mul_apply]
          calc ‖∑ t : k, A i t * B t j‖ ^ 2
              ≤ (∑ t : k, ‖A i t * B t j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
            _ = (∑ t : k, ‖A i t‖ * ‖B t j‖) ^ 2 := by
                congr 1; refine Finset.sum_congr rfl fun t _ => norm_mul _ _
            _ ≤ (∑ t : k, ‖A i t‖ ^ 2) * (∑ t : k, ‖B t j‖ ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i : m, ∑ t : k, ‖A i t‖ ^ 2) * (∑ t : k, ∑ j : n, ‖B t j‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
  rw [frobNorm, frobNorm, frobNorm, ← Real.sqrt_mul (frobSq_nonneg A)]
  exact Real.sqrt_le_sqrt hsq

public lemma frobSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hle := norm_entry_le_frobNorm A i j
    rw [frobNorm, h, Real.sqrt_zero] at hle
    exact norm_le_zero_iff.mp hle
  · intro h; subst h; exact frobSq_zero

/-- Euclidean ($\ell^2 \to \ell^2$) operator norm of a complex matrix. -/
public noncomputable def opNormM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 A)‖

public lemma opNormM_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : 0 ≤ opNormM A :=
  norm_nonneg _

public lemma opNormM_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    opNormM (0 : Matrix m n ℂ) = 0 := by
  simp [opNormM]

public lemma opNormM_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNormM (A + B) ≤ opNormM A + opNormM B := by
  unfold opNormM
  rw [map_add, map_add]
  exact norm_add_le _ _

public lemma opNormM_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNormM (-A) = opNormM A := by
  unfold opNormM
  rw [map_neg, map_neg, norm_neg]

public lemma opNormM_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) : opNormM (A - B) ≤ opNormM A + opNormM B := by
  rw [sub_eq_add_neg, ← opNormM_neg B]
  exact opNormM_add_le A (-B)

public lemma opNormM_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℂ) (A : Matrix m n ℂ) : opNormM (c • A) = ‖c‖ * opNormM A := by
  unfold opNormM
  rw [map_smul, map_smul, norm_smul]

public lemma norm_toLp_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ opNormM A * ‖v‖ := by
  have h := ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 A)) v
  simpa [opNormM, Matrix.toLpLin_apply] using h

public lemma opNormM_le_of_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℂ n, ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ C * ‖v‖) :
    opNormM A ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  simpa [Matrix.toLpLin_apply] using h v

public lemma opNormM_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    opNormM (A * B) ≤ opNormM A * opNormM B := by
  apply opNormM_le_of_bound (mul_nonneg (opNormM_nonneg A) (opNormM_nonneg B))
  intro v
  calc ‖WithLp.toLp 2 ((A * B) *ᵥ v.ofLp)‖
      = ‖WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (B *ᵥ v.ofLp)).ofLp)‖ := by
        rw [Matrix.mulVec_mulVec]
    _ ≤ opNormM A * ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ := norm_toLp_mulVec_le A _
    _ ≤ opNormM A * (opNormM B * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le B v) (opNormM_nonneg A)
    _ = opNormM A * opNormM B * ‖v‖ := by ring

public lemma opNormM_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    opNormM (1 : Matrix n n ℂ) ≤ 1 := by
  apply opNormM_le_of_bound zero_le_one
  intro v
  simp [Matrix.one_mulVec]

public lemma opNormM_unitary_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : opNormM (U : Matrix n n ℂ) ≤ 1 := by
  apply opNormM_le_of_bound zero_le_one
  intro v
  rw [one_mul]
  have hsq : ‖WithLp.toLp 2 ((U : Matrix n n ℂ) *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have htr : ∀ w : n → ℂ, (∑ i : n, ‖w i‖ ^ 2) = (star w ⬝ᵥ w).re := by
      intro w
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    change (∑ i : n, ‖((U : Matrix n n ℂ) *ᵥ v.ofLp) i‖ ^ 2) = ∑ i : n, ‖v.ofLp i‖ ^ 2
    rw [htr, htr, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
      Unitary.coe_star_mul_self, Matrix.vecMul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 ((U : Matrix n n ℂ) *ᵥ v.ofLp)), norm_nonneg v]

public lemma opNormM_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : opNormM A ≤ frobNorm A := by
  apply opNormM_le_of_bound (frobNorm_nonneg A)
  intro v
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤ frobSq A * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ i : m, ‖(A *ᵥ v.ofLp) i‖ ^ 2) ≤ (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖v.ofLp j‖ ^ 2)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec, dotProduct]
    calc ‖∑ j : n, A i j * v.ofLp j‖ ^ 2
        ≤ (∑ j : n, ‖A i j * v.ofLp j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ = (∑ j : n, ‖A i j‖ * ‖v.ofLp j‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖v.ofLp j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hnn := mul_nonneg (frobNorm_nonneg A) (norm_nonneg v)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow, frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

public lemma opNormM_conjTranspose_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℂ) : opNormM Mᴴ ≤ opNormM M := by
  apply opNormM_le_of_bound (opNormM_nonneg M)
  intro v
  set w : EuclideanSpace ℂ n := WithLp.toLp 2 (Mᴴ *ᵥ v.ofLp)
  by_cases hw : ‖w‖ = 0
  · rw [hw]; exact mul_nonneg (opNormM_nonneg M) (norm_nonneg v)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hinner : (‖w‖ ^ 2 : ℝ) = (inner ℂ (WithLp.toLp 2 (M *ᵥ w.ofLp)) v).re := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have h1 : star v.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = star (Mᴴ *ᵥ v.ofLp) ⬝ᵥ w.ofLp := by
        rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
      have h2 : (star (Mᴴ *ᵥ v.ofLp) ⬝ᵥ w.ofLp).re = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (star ((Mᴴ *ᵥ v.ofLp) j) * (Mᴴ *ᵥ v.ofLp) j).re = ‖(Mᴴ *ᵥ v.ofLp) j‖ ^ 2
        rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
      have hconj : (v.ofLp ⬝ᵥ star (M *ᵥ w.ofLp)).re = (star v.ofLp ⬝ᵥ (M *ᵥ w.ofLp)).re := by
        have : star (star v.ofLp ⬝ᵥ (M *ᵥ w.ofLp)) = v.ofLp ⬝ᵥ star (M *ᵥ w.ofLp) := by
          rw [star_dotProduct, star_star, dotProduct_comm]
        rw [← this, Complex.star_def, Complex.conj_re]
      change ‖w‖ ^ 2 = (v.ofLp ⬝ᵥ star (M *ᵥ w.ofLp)).re
      rw [hconj, h1, h2]
    have hcs : ‖w‖ ^ 2 ≤ opNormM M * ‖w‖ * ‖v‖ := by
      calc ‖w‖ ^ 2 = (inner ℂ (WithLp.toLp 2 (M *ᵥ w.ofLp)) v).re := hinner
        _ ≤ ‖inner ℂ (WithLp.toLp 2 (M *ᵥ w.ofLp)) v‖ := Complex.re_le_norm _
        _ ≤ ‖WithLp.toLp 2 (M *ᵥ w.ofLp)‖ * ‖v‖ := norm_inner_le_norm _ _
        _ ≤ (opNormM M * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_toLp_mulVec_le M w) (norm_nonneg v)
    nlinarith

public lemma opNormM_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) : opNormM Aᴴ = opNormM A := by
  have h2 := opNormM_conjTranspose_le Aᴴ
  rw [conjTranspose_conjTranspose] at h2
  exact le_antisymm (opNormM_conjTranspose_le A) h2

public lemma frobNorm_mul_le_opNormM {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobNorm (A * B) ≤ opNormM A * frobNorm B := by
  have hsq : frobSq (A * B) ≤ opNormM A ^ 2 * frobSq B := by
    unfold frobSq
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    let v : EuclideanSpace ℂ k := WithLp.toLp 2 (fun t => B t j)
    have hv : ‖v‖ ^ 2 = ∑ t : k, ‖B t j‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
    have hAv : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 = ∑ i : m, ‖(A * B) i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
    have hle := norm_toLp_mulVec_le A v
    rw [← hAv, ← hv]
    have h0 := norm_nonneg (WithLp.toLp 2 (A *ᵥ v.ofLp))
    nlinarith [mul_nonneg (opNormM_nonneg A) (norm_nonneg v)]
  have hnn := mul_nonneg (opNormM_nonneg A) (frobNorm_nonneg B)
  rw [frobNorm, ← Real.sqrt_sq hnn, mul_pow, frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

public lemma frobNorm_mul_le_frobNorm_opNormM {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    frobNorm (A * B) ≤ frobNorm A * opNormM B := by
  have h1 : frobNorm (A * B) = frobNorm (Bᴴ * Aᴴ) := by
    simp only [frobNorm, ← conjTranspose_mul, frobSq_conjTranspose]
  rw [h1, mul_comm, ← opNormM_conjTranspose B]
  have h2 : frobNorm Aᴴ = frobNorm A := by simp only [frobNorm, frobSq_conjTranspose]
  rw [← h2]
  exact frobNorm_mul_le_opNormM Bᴴ Aᴴ

public lemma norm_entry_le_opNormM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ opNormM A := by
  let ej : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single (M := fun _ => ℂ) j (1 : ℂ))
  have hej : ‖ej‖ = 1 := by
    have : ‖ej‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ t : n, ‖Pi.single (M := fun _ => ℂ) j (1 : ℂ) t‖ ^ 2 = 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro t _ ht; simp [Pi.single_eq_of_ne ht]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    nlinarith [norm_nonneg ej]
  have h1 : ‖A i j‖ ≤ ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ := by
    have hle : ‖A i j‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcol : (A *ᵥ ej.ofLp) i = A i j := by simp [ej]
      change ‖A i j‖ ^ 2 ≤ ∑ k : m, ‖(A *ᵥ ej.ofLp) k‖ ^ 2
      rw [← hcol]
      exact Finset.single_le_sum (f := fun k : m => ‖(A *ᵥ ej.ofLp) k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (A i j), norm_nonneg (WithLp.toLp 2 (A *ᵥ ej.ofLp))]
  calc ‖A i j‖ ≤ ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ := h1
    _ ≤ opNormM A * ‖ej‖ := norm_toLp_mulVec_le A ej
    _ = opNormM A := by rw [hej, mul_one]

public lemma abs_eigenvalue_le_opNormM {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    |hA.eigenvalues i| ≤ opNormM A := by
  have hv := hA.eigenvectorBasis.orthonormal.1 i
  have hmul := hA.mulVec_eigenvectorBasis i
  have hnorm : ‖WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp)‖ = |hA.eigenvalues i| := by
    have : WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp) =
        (hA.eigenvalues i) • (hA.eigenvectorBasis i) := by
      ext k; exact congr_fun hmul k
    rw [this, norm_smul, Real.norm_eq_abs, hv, mul_one]
  calc |hA.eigenvalues i| = ‖WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis i).ofLp)‖ := hnorm.symm
    _ ≤ opNormM A * ‖hA.eigenvectorBasis i‖ := norm_toLp_mulVec_le A _
    _ = opNormM A := by rw [hv, mul_one]

public lemma opNormM_hermitian_le_of_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : n, |hA.eigenvalues i| ≤ C) : opNormM A ≤ C := by
  apply opNormM_le_of_bound hC
  intro v
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
    let b := hA.eigenvectorBasis
    have hv_sum : v = ∑ i : n, b.repr v i • b i := (b.sum_repr v).symm
    have hAv : WithLp.toLp 2 (A *ᵥ v.ofLp) =
        ∑ i : n, ((hA.eigenvalues i : ℂ) * b.repr v i) • b i := by
      have h1 : A *ᵥ v.ofLp = ∑ i : n, ((hA.eigenvalues i : ℂ) * b.repr v i) • (b i).ofLp := by
        conv_lhs => rw [hv_sum]
        have hlin : (∑ i : n, b.repr v i • b i).ofLp = ∑ i : n, b.repr v i • (b i).ofLp := by
          ext k; simp
        rw [hlin, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i]
        ext k; simp [b, Complex.real_smul]; ring
      ext k
      have hk := congr_fun h1 k
      simpa using hk
    have hnorm_Av : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 =
        ∑ i : n, (hA.eigenvalues i) ^ 2 * ‖b.repr v i‖ ^ 2 := by
      rw [← b.repr.norm_map (WithLp.toLp 2 (A *ᵥ v.ofLp)), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hAv, b.repr_apply_apply, inner_sum]
      have hterm : ∀ j : n, inner ℂ (b i) (((hA.eigenvalues j : ℂ) * b.repr v j) • b j) =
          if i = j then (hA.eigenvalues j : ℂ) * b.repr v j else 0 := by
        intro j
        rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
        split_ifs <;> simp
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_v : ‖v‖ ^ 2 = ∑ i : n, ‖b.repr v i‖ ^ 2 := by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    rw [hnorm_Av, hnorm_v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := h i
    have hsqi : (hA.eigenvalues i) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (hA.eigenvalues i)]
    exact mul_le_mul_of_nonneg_right hsqi (sq_nonneg _)
  have hnn := mul_nonneg hC (norm_nonneg v)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow]
  exact Real.sqrt_le_sqrt hsq

/- #### Functional calculus helpers & HS-Lipschitz inequality (109) -/

public lemma isHermitian_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (q : ℝ → ℝ) :
    (hA.cfc q).IsHermitian := by
  unfold Matrix.IsHermitian.cfc
  rw [Matrix.IsHermitian, ← star_eq_conjTranspose, Unitary.conjStarAlgAut_apply,
    star_mul, star_mul, star_star, mul_assoc]
  congr 2
  rw [star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  ext i j
  simp [Matrix.diagonal_apply]

public lemma cfc_mul_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  unfold Matrix.IsHermitian.cfc
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1; ext i j
  by_cases h : i = j <;> simp [h]

public lemma cfc_add_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f + hA.cfc g = hA.cfc (fun x => f x + g x) := by
  unfold Matrix.IsHermitian.cfc
  rw [← map_add, Matrix.diagonal_add]
  congr 1; ext i j
  by_cases h : i = j <;> simp [h]

public lemma cfc_id {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : hA.cfc id = A := by
  unfold Matrix.IsHermitian.cfc
  exact hA.spectral_theorem.symm

public lemma cfc_const_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : hA.cfc (fun _ => 1) = 1 := by
  unfold Matrix.IsHermitian.cfc
  have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => (1 : ℝ)) ∘ hA.eigenvalues) = (1 : Matrix n n ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this, map_one]

public lemma cfc_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {q : ℝ → ℝ}
    (hq : ∀ i : n, 0 ≤ q (hA.eigenvalues i)) : (hA.cfc q).PosSemidef := by
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ q ∘ hA.eigenvalues) : Matrix n n ℂ).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; simp [hq i]
  have hstar : (star hA.eigenvectorUnitary : Matrix n n ℂ) = (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    rfl
  rw [hstar]
  exact hdiag.mul_mul_conjTranspose_same _

public lemma opNormM_cfc_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (q : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ i : n, |q (hA.eigenvalues i)| ≤ C) : opNormM (hA.cfc q) ≤ C := by
  have hcfc : hA.cfc q = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ)) *
      ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := rfl
  rw [hcfc]
  have hdiag : opNormM (Matrix.diagonal (fun i : n => (q (hA.eigenvalues i) : ℂ))) ≤ C := by
    apply opNormM_le_of_bound hC
    intro v
    have hsq : ‖WithLp.toLp 2 (Matrix.diagonal (fun i : n => (q (hA.eigenvalues i) : ℂ)) *ᵥ v.ofLp)‖ ^ 2 ≤
        C ^ 2 * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖(Matrix.diagonal (fun i : n => (q (hA.eigenvalues i) : ℂ)) *ᵥ v.ofLp) i‖ ^ 2 ≤
        C ^ 2 * ‖v.ofLp i‖ ^ 2
      simp only [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hqi : |q (hA.eigenvalues i)| ^ 2 ≤ C ^ 2 := by
        nlinarith [hq i, abs_nonneg (q (hA.eigenvalues i))]
      exact mul_le_mul_of_nonneg_right hqi (sq_nonneg _)
    have hnn := mul_nonneg hC (norm_nonneg v)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn, mul_pow]
    exact Real.sqrt_le_sqrt hsq
  calc opNormM ((hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ)) *
          ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ))
      ≤ opNormM ((hA.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ))) *
        opNormM ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) :=
        opNormM_mul_le _ _
    _ ≤ (opNormM (hA.eigenvectorUnitary : Matrix n n ℂ) *
          opNormM (Matrix.diagonal (fun i => (q (hA.eigenvalues i) : ℂ)))) * 1 :=
        mul_le_mul (opNormM_mul_le _ _) (opNormM_unitary_le_one _)
          (opNormM_nonneg _) (mul_nonneg (opNormM_nonneg _) (opNormM_nonneg _))
    _ ≤ (1 * C) * 1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (opNormM_unitary_le_one _) hdiag (opNormM_nonneg _) zero_le_one)
          zero_le_one
    _ = C := by ring

/-- HS-Lipschitz inequality (Equation (109)): for any `L`-Lipschitz scalar function `q`,
$\|q(A) - q(B)\|_F^2 \le L^2 \|A - B\|_F^2$. -/
public lemma frobSq_cfc_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hq : ∀ x y, |q x - q y| ≤ L * |x - y|) :
    frobSq (hA.cfc q - hB.cfc q) ≤ L ^ 2 * frobSq (A - B) := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let W : Matrix n n ℂ := ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (V : Matrix n n ℂ)
  have hconj : ∀ (f g : ℝ → ℝ),
      frobSq (hA.cfc f - hB.cfc g) =
      ∑ i : n, ∑ j : n, (f (hA.eigenvalues i) - g (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2 := by
    intro f g
    have h1 : frobSq (hA.cfc f - hB.cfc g) =
        frobSq (((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (hA.cfc f - hB.cfc g) * (V : Matrix n n ℂ)) := by
      rw [frobSq_mul_unitary_right, frobSq_mul_unitary_left]
    rw [h1]
    have hmat : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (hA.cfc f - hB.cfc g) *
        (V : Matrix n n ℂ) =
        Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * W -
        W * Matrix.diagonal (fun j => (g (hB.eigenvalues j) : ℂ)) := by
      have hU : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
        Unitary.coe_star_mul_self U
      have hV : (star V : Matrix n n ℂ) * (V : Matrix n n ℂ) = 1 :=
        Unitary.coe_star_mul_self V
      have hleft : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (hA.cfc f * (V : Matrix n n ℂ)) =
          Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * W := by
        unfold Matrix.IsHermitian.cfc
        rw [Unitary.conjStarAlgAut_apply]
        change ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *
            (star U : Matrix n n ℂ)) * (V : Matrix n n ℂ)) = _
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
          Matrix.mul_assoc]
        rfl
      have hright : ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (hB.cfc g * (V : Matrix n n ℂ)) =
          W * Matrix.diagonal (fun j => (g (hB.eigenvalues j) : ℂ)) := by
        unfold Matrix.IsHermitian.cfc
        rw [Unitary.conjStarAlgAut_apply]
        change ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (((V : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ g ∘ hB.eigenvalues) *
            (star V : Matrix n n ℂ)) * (V : Matrix n n ℂ)) = _
        rw [Matrix.mul_assoc ((V : Matrix n n ℂ) * _), hV, Matrix.mul_one, ← Matrix.mul_assoc]
        rfl
      rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, hleft, hright]
    rw [hmat]
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [mul_comm (W i j), ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hid : frobSq (A - B) =
      ∑ i : n, ∑ j : n, (id (hA.eigenvalues i) - id (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2 := by
    have := hconj id id
    rwa [cfc_id hA, cfc_id hB] at this
  rw [hconj q q, hid, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hij := hq (hA.eigenvalues i) (hB.eigenvalues j)
  have hsq : (q (hA.eigenvalues i) - q (hB.eigenvalues j)) ^ 2 ≤
      L ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2 := by
    rw [← sq_abs (q _ - q _), ← sq_abs (hA.eigenvalues i - hB.eigenvalues j)]
    have h0 := abs_nonneg (q (hA.eigenvalues i) - q (hB.eigenvalues j))
    have h1 := mul_nonneg hL (abs_nonneg (hA.eigenvalues i - hB.eigenvalues j))
    nlinarith
  calc (q (hA.eigenvalues i) - q (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2
      ≤ L ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2 * ‖W i j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = L ^ 2 * ((id (hA.eigenvalues i) - id (hB.eigenvalues j)) ^ 2 * ‖W i j‖ ^ 2) := by
        simp [mul_assoc]

/- #### Hermitian Trace Norm & Appendix C (Lemmas C.1 and C.2) -/

/-- Trace norm of a Hermitian matrix: $\sum_i |\lambda_i(A)|$. -/
public noncomputable def traceNormH {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  ∑ i : n, |hA.eigenvalues i|

public lemma traceNormH_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : 0 ≤ traceNormH hA :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

public lemma traceNormH_le_sqrt_mul_frobNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    traceNormH hA ≤ Real.sqrt (Fintype.card n : ℝ) * frobNorm A := by
  have hsq : traceNormH hA ^ 2 ≤ (Fintype.card n : ℝ) * frobSq A := by
    unfold traceNormH
    rw [frobSq_isHermitian hA]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : n => (1 : ℝ)) (fun i : n => |hA.eigenvalues i|)
    simpa [sq_abs] using h1
  have hnn := mul_nonneg (Real.sqrt_nonneg (Fintype.card n : ℝ)) (frobNorm_nonneg A)
  rw [← Real.sqrt_sq (traceNormH_nonneg hA), ← Real.sqrt_sq hnn, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), frobNorm_sq]
  exact Real.sqrt_le_sqrt hsq

/-- Dual bound: for any contraction $W$ ($\|W\|_{\mathrm{op}} \le 1$) and Hermitian $A$,
$|\mathrm{Tr}(W A)| \le \|A\|_1$. -/
public lemma norm_trace_mul_le_traceNormH {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {W : Matrix n n ℂ} (hW : opNormM W ≤ 1) :
    ‖(W * A).trace‖ ≤ traceNormH hA := by
  let U := hA.eigenvectorUnitary
  let M : Matrix n n ℂ := ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * W * (U : Matrix n n ℂ)
  have htr : (W * A).trace = ∑ i : n, M i i * (hA.eigenvalues i : ℂ) := by
    have h1 : (W * A).trace = (M * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).trace := by
      conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
      have ha : W * ((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          (star U : Matrix n n ℂ)) =
          (W * (U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) *
          (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
      have hb : (star U : Matrix n n ℂ) *
          (W * (U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) =
          M * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
        simp only [M, Unitary.coe_star, Matrix.mul_assoc]
      change (W * ((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          (star U : Matrix n n ℂ))).trace = _
      rw [ha, Matrix.trace_mul_comm, hb]
    rw [h1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.mul_diagonal]
  have hM_op : opNormM M ≤ 1 := by
    calc opNormM M ≤ opNormM (((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * W) *
            opNormM (U : Matrix n n ℂ) := opNormM_mul_le _ _
      _ ≤ (opNormM ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * opNormM W) * 1 :=
          mul_le_mul (opNormM_mul_le _ _) (opNormM_unitary_le_one U)
            (opNormM_nonneg _) (mul_nonneg (opNormM_nonneg _) (opNormM_nonneg _))
      _ ≤ (1 * 1) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (opNormM_unitary_le_one (star U)) hW (opNormM_nonneg _) zero_le_one)
            zero_le_one
      _ = 1 := by ring
  rw [htr]
  calc ‖∑ i : n, M i i * (hA.eigenvalues i : ℂ)‖
      ≤ ∑ i : n, ‖M i i * (hA.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, |hA.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hdiag : ‖M i i‖ ≤ 1 := (norm_entry_le_opNormM M i i).trans hM_op
        exact mul_le_of_le_one_left (abs_nonneg _) hdiag

public lemma traceNormH_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceNormH (hA.add hB) ≤ traceNormH hA + traceNormH hB := by
  let sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
  let W := (hA.add hB).cfc sgn
  have hW_op : opNormM W ≤ 1 := by
    apply opNormM_cfc_le (hA.add hB) sgn zero_le_one
    intro i; dsimp only [sgn]; split_ifs <;> norm_num
  have htr : traceNormH (hA.add hB) = (W * (A + B)).trace.re := by
    have hprod : W * (A + B) = (hA.add hB).cfc (fun x => sgn x * x) := by
      conv_lhs => rw [← cfc_id (hA.add hB)]
      exact cfc_mul_cfc (hA.add hB) sgn id
    rw [hprod]
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    unfold traceNormH
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, sgn]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]; exact (Complex.ofReal_re _).symm
    · push Not at h; rw [neg_one_mul, abs_of_neg h]; exact (Complex.ofReal_re _).symm
  rw [htr, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  calc (W * A).trace.re + (W * B).trace.re
      ≤ ‖(W * A).trace‖ + ‖(W * B).trace‖ := add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
    _ ≤ traceNormH hA + traceNormH hB :=
        add_le_add (norm_trace_mul_le_traceNormH hA hW_op) (norm_trace_mul_le_traceNormH hB hW_op)

/-- Lemma C.1 (Powers–Størmer square-root inequality): for PSD matrices `M, N`,
$\|M^{1/2} - N^{1/2}\|_F^2 \le \|M - N\|_1$. -/
public lemma powers_stormer_frobSq {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    frobSq (hM.1.cfc Real.sqrt - hN.1.cfc Real.sqrt) ≤ traceNormH (hM.1.sub hN.1) := by
  let A := hM.1.cfc Real.sqrt
  let B := hN.1.cfc Real.sqrt
  let S := A - B
  have hA_herm : A.IsHermitian := isHermitian_cfc hM.1 Real.sqrt
  have hB_herm : B.IsHermitian := isHermitian_cfc hN.1 Real.sqrt
  have hS : S.IsHermitian := hA_herm.sub hB_herm
  have hA_psd : A.PosSemidef := cfc_posSemidef hM.1 (fun _ => Real.sqrt_nonneg _)
  have hB_psd : B.PosSemidef := cfc_posSemidef hN.1 (fun _ => Real.sqrt_nonneg _)
  have hA2 : A * A = M := by
    rw [cfc_mul_cfc]
    have hdiag : hM.1.cfc (fun x => Real.sqrt x * Real.sqrt x) = hM.1.cfc id := by
      unfold Matrix.IsHermitian.cfc
      congr 1; ext i j; by_cases h : i = j
      · subst h; simp [Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
      · simp [h]
    rw [hdiag, cfc_id]
  have hB2 : B * B = N := by
    rw [cfc_mul_cfc]
    have hdiag : hN.1.cfc (fun x => Real.sqrt x * Real.sqrt x) = hN.1.cfc id := by
      unfold Matrix.IsHermitian.cfc
      congr 1; ext i j; by_cases h : i = j
      · subst h; simp [Real.mul_self_sqrt (hN.eigenvalues_nonneg i)]
      · simp [h]
    rw [hdiag, cfc_id]
  let sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
  let W := hS.cfc sgn
  have hW_op : opNormM W ≤ 1 := by
    apply opNormM_cfc_le hS sgn zero_le_one
    intro i; dsimp only [sgn]; split_ifs <;> norm_num
  have hWS : W * S = hS.cfc abs := by
    conv_lhs => rw [← cfc_id hS]
    rw [cfc_mul_cfc]
    unfold Matrix.IsHermitian.cfc
    congr 1; ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · push Not at h0; rw [neg_one_mul, abs_of_neg h0]
    · simp [h]
  have hSW : S * W = hS.cfc abs := by
    conv_lhs => rw [← cfc_id hS]
    rw [cfc_mul_cfc]
    unfold Matrix.IsHermitian.cfc
    congr 1; ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
      split_ifs with h0
      · rw [mul_one, abs_of_nonneg h0]
      · push Not at h0; rw [mul_neg_one, abs_of_neg h0]
    · simp [h]
  have htr_eq : (W * (M - N)).trace = (hS.cfc abs * (A + B)).trace := by
    have hMN : M - N = A * S + S * B := by
      simp only [S, Matrix.mul_sub, Matrix.sub_mul, hA2, hB2]; abel
    rw [hMN, Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
    have h1 : (W * (A * S)).trace = (hS.cfc abs * A).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSW]
    have h2 : (W * (S * B)).trace = (hS.cfc abs * B).trace := by
      rw [← Matrix.mul_assoc, hWS]
    rw [h1, h2]
  have hdiag_le : frobSq S ≤ (hS.cfc abs * (A + B)).trace.re := by
    rw [frobSq_isHermitian hS]
    let U := hS.eigenvectorUnitary
    have htr_abs : (hS.cfc abs * (A + B)).trace.re =
        ∑ i : n, |hS.eigenvalues i| *
          (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re := by
      have h1 : (hS.cfc abs * (A + B)).trace =
          (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
            ((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ))).trace := by
        unfold Matrix.IsHermitian.cfc
        rw [Unitary.conjStarAlgAut_apply]
        change (((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
            (star U : Matrix n n ℂ)) * (A + B)).trace = _
        have ha : ((U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
            (star U : Matrix n n ℂ)) * (A + B) =
            (U : Matrix n n ℂ) * (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hS.eigenvalues) *
              ((star U : Matrix n n ℂ) * (A + B))) := by simp only [Matrix.mul_assoc]
        rw [ha, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.diag_apply, Matrix.diagonal_mul]
    rw [htr_abs]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiag_quad : ∀ (X : Matrix n n ℂ),
        (((star U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)) i i) =
        star (hS.eigenvectorBasis i).ofLp ⬝ᵥ (X *ᵥ (hS.eigenvectorBasis i).ofLp) := by
      intro X
      simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, U, star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply, Complex.star_def]
      rw [Finset.sum_comm]
    have hAii : 0 ≤ (((star U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) i i).re := by
      rw [hdiag_quad A]; exact hA_psd.re_dotProduct_nonneg _
    have hBii : 0 ≤ (((star U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)) i i).re := by
      rw [hdiag_quad B]; exact hB_psd.re_dotProduct_nonneg _
    have hSii : (((star U : Matrix n n ℂ) * S * (U : Matrix n n ℂ)) i i).re = hS.eigenvalues i := by
      have hconj := hS.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at hconj
      have := congr_fun (congr_fun hconj i) i
      simpa [U] using congr_arg Complex.re this
    have hadd : (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re =
        (((star U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) i i).re +
        (((star U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)) i i).re := by
      simp [Matrix.mul_add, Matrix.add_mul]
    have hsub : (((star U : Matrix n n ℂ) * S * (U : Matrix n n ℂ)) i i).re =
        (((star U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) i i).re -
        (((star U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)) i i).re := by
      simp [S, Matrix.mul_sub, Matrix.sub_mul]
    have habs_le : |hS.eigenvalues i| ≤
        (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re := by
      rw [hadd, ← hSii, hsub, abs_le]
      constructor <;> linarith
    calc (hS.eigenvalues i) ^ 2 = |hS.eigenvalues i| * |hS.eigenvalues i| := by
          rw [← sq_abs, sq]
      _ ≤ |hS.eigenvalues i| * (((star U : Matrix n n ℂ) * (A + B) * (U : Matrix n n ℂ)) i i).re :=
          mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
  calc frobSq S ≤ (hS.cfc abs * (A + B)).trace.re := hdiag_le
    _ = (W * (M - N)).trace.re := by rw [htr_eq]
    _ ≤ ‖(W * (M - N)).trace‖ := Complex.re_le_norm _
    _ ≤ traceNormH (hM.1.sub hN.1) := norm_trace_mul_le_traceNormH (hM.1.sub hN.1) hW_op

/-- Polar unitary maximization: for any square complex matrix `A`, there is a unitary `D`
whose trace pairing $\mathrm{Re}\,\mathrm{Tr}(A D)$ dominates $\mathrm{Re}\,\mathrm{Tr}(A C)$
for every contraction `C` ($\|C\|_{\mathrm{op}} \le 1$). -/
public lemma exists_unitary_max_re_trace {r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix r r ℂ) :
    ∃ D : Matrix.unitaryGroup r ℂ, ∀ C : Matrix r r ℂ, opNormM C ≤ 1 →
      (A * C).trace.re ≤ (A * (D : Matrix r r ℂ)).trace.re := by
  let H := Aᴴ * A
  have hH_psd : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH := hH_psd.1
  let Q := hH.eigenvectorUnitary
  let σ : r → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i => Real.sqrt_nonneg _
  have hAq_inner : ∀ i j : r,
      inner ℂ (WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis i).ofLp))
              (WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp)) =
      if i = j then ((hH.eigenvalues i : ℝ) : ℂ) else 0 := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (A *ᵥ (hH.eigenvectorBasis i).ofLp) ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis j).ofLp) = _
    rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hmul : (Aᴴ * A) *ᵥ (hH.eigenvectorBasis j).ofLp =
        (hH.eigenvalues j : ℂ) • (hH.eigenvectorBasis j).ofLp := by
      simpa [H, Complex.real_smul] using hH.mulVec_eigenvectorBasis j
    rw [hmul, dotProduct_smul, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j]
    split_ifs with h1
    · subst h1; simp
    · simp
  let s : Set r := {i : r | 0 < σ i}
  let v : r → EuclideanSpace ℂ r := fun i =>
    ((σ i)⁻¹ : ℂ) • WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis i).ofLp)
  have horth : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, v, inner_smul_left, inner_smul_right, hAq_inner,
      RCLike.conj_inv, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < σ i := hi
      have hsq : (hH.eigenvalues i : ℝ) = σ i ^ 2 := (Real.sq_sqrt (hH_psd.eigenvalues_nonneg i)).symm
      simp only [↓reduceIte, hsq, Complex.ofReal_pow]
      have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (congr_arg Subtype.val h)
      simp [hij, hne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ r) = Fintype.card r := finrank_euclideanSpace
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  let UL : Matrix.unitaryGroup r ℂ :=
    ⟨(EuclideanSpace.basisFun r ℂ).toBasis.toMatrix b.toBasis,
     (EuclideanSpace.basisFun r ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  let D : Matrix.unitaryGroup r ℂ := Q * star UL
  refine ⟨D, fun C hC => ?_⟩
  have hAQ : A * (Q : Matrix r r ℂ) = (UL : Matrix r r ℂ) * Matrix.diagonal (fun i => (σ i : ℂ)) := by
    ext k j
    have hcol : (A * (Q : Matrix r r ℂ)) k j = (A *ᵥ (hH.eigenvectorBasis j).ofLp) k := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
    have hULcol : ∀ i, (UL : Matrix r r ℂ) k i = (b i).ofLp k := fun i => rfl
    rw [hcol, Matrix.mul_diagonal, hULcol]
    by_cases hpos : 0 < σ j
    · have hbj : b j = v j := hb j hpos
      rw [hbj]
      change (A *ᵥ (hH.eigenvectorBasis j).ofLp) k =
        ((σ j)⁻¹ : ℂ) * (A *ᵥ (hH.eigenvectorBasis j).ofLp) k * (σ j : ℂ)
      have hne : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp
    · have hσ0 : σ j = 0 := le_antisymm (not_lt.mp hpos) (hσ_nonneg j)
      have hlam0 : hH.eigenvalues j = 0 := by
        have := Real.sq_sqrt (hH_psd.eigenvalues_nonneg j)
        nlinarith [show σ j = 0 from hσ0]
      have hnorm0 : ‖WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp)‖ ^ 2 = 0 := by
        have := hAq_inner j j
        rw [if_pos rfl, hlam0, Complex.ofReal_zero, inner_self_eq_norm_sq_to_K] at this
        change ((‖WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp)‖ : ℂ) ^ 2) = 0 at this
        rw [← Complex.ofReal_pow, Complex.ofReal_eq_zero] at this
        exact this
      have hvec0 : WithLp.toLp 2 (A *ᵥ (hH.eigenvectorBasis j).ofLp) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      have hk0 : (A *ᵥ (hH.eigenvectorBasis j).ofLp) k = 0 := congr_fun (congr_arg WithLp.ofLp hvec0) k
      rw [hk0, hσ0, Complex.ofReal_zero, mul_zero]
  have hAD : A * (D : Matrix r r ℂ) =
      (UL : Matrix r r ℂ) * Matrix.diagonal (fun i => (σ i : ℂ)) * (star UL : Matrix r r ℂ) := by
    change A * ((Q : Matrix r r ℂ) * (star UL : Matrix r r ℂ)) = _
    rw [← Matrix.mul_assoc, hAQ]
  have htrD : (A * (D : Matrix r r ℂ)).trace.re = ∑ i : r, σ i := by
    rw [hAD, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    simp
  let M : Matrix r r ℂ :=
    ((star UL : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) *
    ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C * (UL : Matrix r r ℂ)
  have htrC : (A * C).trace = ∑ i : r, (σ i : ℂ) * M i i := by
    have hAC : A * C = (A * (D : Matrix r r ℂ)) * (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D : Matrix r r ℂ), Unitary.coe_mul_star_self,
        Matrix.one_mul]
    have htr1 : (A * C).trace = (Matrix.diagonal (fun i => (σ i : ℂ)) * M).trace := by
      rw [hAC, hAD]
      have ha : ((UL : Matrix r r ℂ) * Matrix.diagonal (fun i => (σ i : ℂ)) *
          (star UL : Matrix r r ℂ)) * (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C) =
          (UL : Matrix r r ℂ) * (Matrix.diagonal (fun i => (σ i : ℂ)) *
            ((star UL : Matrix r r ℂ) * (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C))) := by
        simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
      congr 1
      simp only [M, Unitary.coe_star, Matrix.mul_assoc]
    rw [htr1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.diagonal_mul]
  have hM_op : opNormM M ≤ 1 := by
    have h1 : opNormM (((star UL : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) *
        ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ)) ≤ 1 :=
      (opNormM_mul_le _ _).trans <|
        (mul_le_mul (opNormM_unitary_le_one (star UL)) (opNormM_unitary_le_one (star D))
          (opNormM_nonneg _) zero_le_one).trans (by norm_num)
    have h2 : opNormM (((star UL : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) *
        ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ) * C) ≤ 1 :=
      (opNormM_mul_le _ _).trans <|
        (mul_le_mul h1 hC (opNormM_nonneg _) zero_le_one).trans (by norm_num)
    exact (opNormM_mul_le _ _).trans <|
      (mul_le_mul h2 (opNormM_unitary_le_one UL) (opNormM_nonneg _) zero_le_one).trans (by norm_num)
  rw [htrD, htrC, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ((σ i : ℂ) * M i i).re ≤ ‖(σ i : ℂ) * M i i‖ := Complex.re_le_norm _
    _ = σ i * ‖M i i‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ_nonneg i)]
    _ ≤ σ i * 1 := mul_le_mul_of_nonneg_left ((norm_entry_le_opNormM M i i).trans hM_op) (hσ_nonneg i)
    _ = σ i := mul_one _

/-- Lemma C.2 (Transferring a symmetry to a factor): for `Z : Matrix m r ℂ`, `ρ = Z * Zᴴ`,
and unitary `U`, some unitary `D` satisfies $\|U Z - Z D\|_F^2 \le \|U \rho U^* - \rho\|_1$. -/
public lemma exists_unitary_factor_align {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r]
    (Z : Matrix m r ℂ) (U : Matrix.unitaryGroup m ℂ) :
    let ρ := Z * Zᴴ
    let ρ' := (U : Matrix m m ℂ) * ρ * (U : Matrix m m ℂ)ᴴ
    have hρ : ρ.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Z
    have hρ' : ρ'.IsHermitian := by
      show ((U : Matrix m m ℂ) * (Z * Zᴴ) * (U : Matrix m m ℂ)ᴴ).IsHermitian
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hρ.eq]
      simp only [ρ, Matrix.mul_assoc]
    ∃ D : Matrix.unitaryGroup r ℂ,
      frobSq ((U : Matrix m m ℂ) * Z - Z * (D : Matrix r r ℂ)) ≤ traceNormH (hρ'.sub hρ) := by
  intro ρ ρ' hρ hρ'
  have hρ_psd : ρ.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Z
  have hρ'_psd : ρ'.PosSemidef := hρ_psd.mul_mul_conjTranspose_same (U : Matrix m m ℂ)
  let Q := hρ.eigenvectorUnitary
  let invSqrt : ℝ → ℝ := fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0
  let V : Matrix m r ℂ := hρ.cfc invSqrt * Z
  have hVV : V * Vᴴ = hρ.cfc (fun x => if 0 < x then 1 else 0) := by
    have hV_star : Vᴴ = Zᴴ * hρ.cfc invSqrt := by
      rw [conjTranspose_mul, (isHermitian_cfc hρ invSqrt).eq]
    have hmid : hρ.cfc invSqrt * (ρ * hρ.cfc invSqrt) =
        hρ.cfc invSqrt * (hρ.cfc id * hρ.cfc invSqrt) := by
      rw [cfc_id hρ]
    rw [hV_star, Matrix.mul_assoc, ← Matrix.mul_assoc Z, show Z * Zᴴ = ρ from rfl, hmid,
      cfc_mul_cfc, cfc_mul_cfc]
    unfold Matrix.IsHermitian.cfc
    congr 1; ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, invSqrt]
      split_ifs with hpos
      · have hne : Real.sqrt (hρ.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hsq : Real.sqrt (hρ.eigenvalues i) ^ 2 = hρ.eigenvalues i :=
          Real.sq_sqrt hpos.le
        field_simp
        rw [hsq, div_self hpos.ne']
      · simp
    · simp [hij]
  have hsqrtV : hρ.cfc Real.sqrt * V = Z := by
    have hprojZ : hρ.cfc (fun x => if 0 < x then 1 else 0) * Z = Z := by
      have hker : frobSq ((1 - hρ.cfc (fun x => if 0 < x then 1 else 0)) * Z) = 0 := by
        rw [frobSq_eq_trace_mul_conjTranspose_re]
        have hP : (hρ.cfc (fun x => if 0 < x then 1 else 0)).IsHermitian :=
          isHermitian_cfc hρ _
        have h1P : (1 - hρ.cfc (fun x => if 0 < x then 1 else 0)).IsHermitian :=
          Matrix.isHermitian_one.sub hP
        rw [conjTranspose_mul, h1P.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Z,
          show Z * Zᴴ = ρ from rfl]
        have hzero : (1 - hρ.cfc (fun x => if 0 < x then 1 else 0)) * ρ = 0 := by
          have h1 : (1 - hρ.cfc (fun x => if 0 < x then 1 else 0)) * ρ =
              (hρ.cfc (fun _ => 1) - hρ.cfc (fun x => if 0 < x then 1 else 0)) * hρ.cfc id := by
            rw [cfc_const_one hρ, cfc_id hρ]
          rw [h1, Matrix.sub_mul, cfc_mul_cfc, cfc_mul_cfc, sub_eq_zero]
          unfold Matrix.IsHermitian.cfc; congr 1; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq]
            split_ifs with hpos
            · simp
            · have h0 := hρ_psd.eigenvalues_nonneg i
              have heq : hρ.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) h0
              simp [heq]
          · simp [hij]
        rw [← Matrix.mul_assoc, hzero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
      have hzero := (frobSq_eq_zero_iff _).mp hker
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hzero
      exact hzero.symm
    have hmul : hρ.cfc Real.sqrt * hρ.cfc invSqrt = hρ.cfc (fun x => if 0 < x then 1 else 0) := by
      rw [cfc_mul_cfc]
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, invSqrt]
        split_ifs with hpos
        · simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
        · simp
      · simp [hij]
    rw [← Matrix.mul_assoc, hmul, hprojZ]
  have hV_op : opNormM V ≤ 1 := by
    rw [← opNormM_conjTranspose V]
    apply opNormM_le_of_bound zero_le_one
    intro v
    rw [one_mul]
    have hsq : ‖WithLp.toLp 2 (Vᴴ *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : ‖WithLp.toLp 2 (Vᴴ *ᵥ v.ofLp)‖ ^ 2 = (star v.ofLp ⬝ᵥ ((V * Vᴴ) *ᵥ v.ofLp)).re := by
        rw [EuclideanSpace.norm_sq_eq]
        have hdot : (star (Vᴴ *ᵥ v.ofLp) ⬝ᵥ (Vᴴ *ᵥ v.ofLp)).re = ∑ j : r, ‖(Vᴴ *ᵥ v.ofLp) j‖ ^ 2 := by
          rw [dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
        change (∑ j : r, ‖(Vᴴ *ᵥ v.ofLp) j‖ ^ 2) = _
        rw [← hdot, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
          Matrix.mulVec_mulVec]
      rw [h1, hVV]
      have hle : (star v.ofLp ⬝ᵥ (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)).re ≤
          ‖v‖ ^ 2 := by
        have hcs : (star v.ofLp ⬝ᵥ (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)).re ≤
            ‖WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)‖ * ‖v‖ := by
          have := norm_inner_le_norm (𝕜 := ℂ) v (WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp))
          rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm] at this
          have hre := Complex.re_le_norm (star v.ofLp ⬝ᵥ (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp))
          linarith [mul_comm ‖v‖ ‖WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp)‖]
        have hop : opNormM (hρ.cfc (fun x => if 0 < x then 1 else 0)) ≤ 1 := by
          apply opNormM_cfc_le hρ _ zero_le_one
          intro i; split_ifs <;> norm_num
        have hmv := norm_toLp_mulVec_le (hρ.cfc (fun x => if 0 < x then 1 else 0)) v
        nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 (hρ.cfc (fun x => if 0 < x then 1 else 0) *ᵥ v.ofLp))]
      exact hle
    nlinarith [norm_nonneg (WithLp.toLp 2 (Vᴴ *ᵥ v.ofLp)), norm_nonneg v]
  let C : Matrix r r ℂ := Vᴴ * (U : Matrix m m ℂ)ᴴ * V
  have hC_op : opNormM C ≤ 1 := by
    have hUh : opNormM (U : Matrix m m ℂ)ᴴ ≤ 1 := by
      rw [opNormM_conjTranspose]; exact opNormM_unitary_le_one U
    have hVh : opNormM Vᴴ ≤ 1 := by rw [opNormM_conjTranspose]; exact hV_op
    calc opNormM C ≤ opNormM (Vᴴ * (U : Matrix m m ℂ)ᴴ) * opNormM V := opNormM_mul_le _ _
      _ ≤ (opNormM Vᴴ * opNormM (U : Matrix m m ℂ)ᴴ) * 1 :=
          mul_le_mul (opNormM_mul_le _ _) hV_op
            (opNormM_nonneg _) (mul_nonneg (opNormM_nonneg _) (opNormM_nonneg _))
      _ ≤ (1 * 1) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hVh hUh (opNormM_nonneg _) zero_le_one) zero_le_one
      _ = 1 := by ring
  obtain ⟨D, hD⟩ := exists_unitary_max_re_trace (Zᴴ * (U : Matrix m m ℂ) * Z)
  refine ⟨star D, ?_⟩
  have htr_C : (Zᴴ * (U : Matrix m m ℂ) * Z * C).trace =
      (hρ.cfc Real.sqrt * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace := by
    have hV_star_sqrt : Zᴴ = Vᴴ * hρ.cfc Real.sqrt := by
      rw [← hsqrtV, conjTranspose_mul, (isHermitian_cfc hρ Real.sqrt).eq]
    have hPsqrt : hρ.cfc (fun x => if 0 < x then 1 else 0) * hρ.cfc Real.sqrt = hρ.cfc Real.sqrt := by
      rw [cfc_mul_cfc]
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
        split_ifs with hpos
        · simp
        · have heq : hρ.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hρ_psd.eigenvalues_nonneg i)
          simp [heq]
      · simp [hij]
    have hsqrtP : hρ.cfc Real.sqrt * hρ.cfc (fun x => if 0 < x then 1 else 0) = hρ.cfc Real.sqrt := by
      rw [cfc_mul_cfc]
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
        split_ifs with hpos
        · simp
        · have heq : hρ.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hρ_psd.eigenvalues_nonneg i)
          simp [heq]
      · simp [hij]
    have hcyc : (Zᴴ * (U : Matrix m m ℂ) * Z * C).trace =
        ((V * Vᴴ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * (V * Vᴴ)) *
          (U : Matrix m m ℂ)ᴴ).trace := by
      rw [hV_star_sqrt, ← hsqrtV, show C = Vᴴ * (U : Matrix m m ℂ)ᴴ * V from rfl]
      have ha : Vᴴ * hρ.cfc Real.sqrt * (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * V) *
          (Vᴴ * (U : Matrix m m ℂ)ᴴ * V) =
          (Vᴴ * hρ.cfc Real.sqrt * (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * V) *
            Vᴴ * (U : Matrix m m ℂ)ᴴ) * V := by simp only [Matrix.mul_assoc]
      rw [ha, Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    rw [hcyc, hVV, hPsqrt, hsqrtP]
    simp only [Matrix.mul_assoc]
  have hsqrt_sq : hρ.cfc Real.sqrt * hρ.cfc Real.sqrt = ρ := by
    rw [cfc_mul_cfc]
    have : hρ.cfc (fun x => Real.sqrt x * Real.sqrt x) = hρ.cfc id := by
      unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq]
        rw [Real.mul_self_sqrt (hρ_psd.eigenvalues_nonneg i)]
      · simp [hij]
    rw [this, cfc_id]
  have hsqrt_ρ' : hρ'.cfc Real.sqrt = (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ := by
    have hS_herm : ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        (isHermitian_cfc hρ Real.sqrt).eq]
      simp only [Matrix.mul_assoc]
    have hS_psd : ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ).PosSemidef :=
      (cfc_posSemidef hρ (fun _ => Real.sqrt_nonneg _)).mul_mul_conjTranspose_same _
    have hsq_eq : ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
        ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) = ρ' := by
      have hU1 : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := Unitary.coe_star_mul_self U
      calc ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
            ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)
          = (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * ((U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ)) *
            hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix m m ℂ) * (hρ.cfc Real.sqrt * hρ.cfc Real.sqrt) * (U : Matrix m m ℂ)ᴴ := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ρ' := by rw [hsqrt_sq]
    have huniq : frobSq (hρ'.cfc Real.sqrt - (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) = 0 := by
      have hcomm : hρ'.cfc Real.sqrt * hρ'.cfc Real.sqrt = ρ' := by
        rw [cfc_mul_cfc]
        have : hρ'.cfc (fun x => Real.sqrt x * Real.sqrt x) = hρ'.cfc id := by
          unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq]
            rw [Real.mul_self_sqrt (hρ'_psd.eigenvalues_nonneg i)]
          · simp [hij]
        rw [this, cfc_id]
      let T := hρ'.cfc Real.sqrt - (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ
      have hT : T.IsHermitian := (isHermitian_cfc hρ' Real.sqrt).sub hS_herm
      let sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
      let W := hT.cfc sgn
      have hWT : W * T = hT.cfc abs := by
        conv_lhs => rw [← cfc_id hT]
        rw [cfc_mul_cfc]; unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
          split_ifs with h0
          · rw [one_mul, abs_of_nonneg h0]
          · push Not at h0; rw [neg_one_mul, abs_of_neg h0]
        · simp [hij]
      have hTW : T * W = hT.cfc abs := by
        conv_lhs => rw [← cfc_id hT]
        rw [cfc_mul_cfc]; unfold Matrix.IsHermitian.cfc; congr 1; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply, id_eq, sgn]
          split_ifs with h0
          · rw [mul_one, abs_of_nonneg h0]
          · push Not at h0; rw [mul_neg_one, abs_of_neg h0]
        · simp [hij]
      have htr0 : (hT.cfc abs * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace = 0 := by
        have hzero : hρ'.cfc Real.sqrt * T + T * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) = 0 := by
          simp only [T, Matrix.mul_sub, Matrix.sub_mul, hcomm, hsq_eq]; abel
        have h1 : (W * (hρ'.cfc Real.sqrt * T + T * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ))).trace =
            (hT.cfc abs * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace := by
          rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
          have ha : (W * (hρ'.cfc Real.sqrt * T)).trace = (hT.cfc abs * hρ'.cfc Real.sqrt).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hTW]
          have hb : (W * (T * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ))).trace =
              (hT.cfc abs * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace := by
            rw [← Matrix.mul_assoc, hWT]
          rw [ha, hb]
        rw [← h1, hzero, Matrix.mul_zero, Matrix.trace_zero]
      have hle0 : frobSq T ≤ 0 := by
        rw [frobSq_isHermitian hT]
        let Ut := hT.eigenvectorUnitary
        have htr_re : (hT.cfc abs * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ)).trace.re =
            ∑ i : m, |hT.eigenvalues i| *
              (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
                (Ut : Matrix m m ℂ)) i i).re := by
          let Msum := hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ
          have h1 : (hT.cfc abs * Msum).trace =
              (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                ((star Ut : Matrix m m ℂ) * Msum * (Ut : Matrix m m ℂ))).trace := by
            unfold Matrix.IsHermitian.cfc
            rw [Unitary.conjStarAlgAut_apply]
            change (((Ut : Matrix m m ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                (star Ut : Matrix m m ℂ)) * Msum).trace = _
            have ha : ((Ut : Matrix m m ℂ) * Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                (star Ut : Matrix m m ℂ)) * Msum =
                (Ut : Matrix m m ℂ) * (Matrix.diagonal (RCLike.ofReal ∘ abs ∘ hT.eigenvalues) *
                  ((star Ut : Matrix m m ℂ) * Msum)) := by simp only [Matrix.mul_assoc]
            rw [ha, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
          change (hT.cfc abs * Msum).trace.re = _
          rw [h1, Matrix.trace, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.diag_apply, Matrix.diagonal_mul, Msum]
        have hsum0 : (∑ i : m, |hT.eigenvalues i| *
            (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) *
              (Ut : Matrix m m ℂ)) i i).re) = 0 := by
          rw [← htr_re, htr0, Complex.zero_re]
        rw [← hsum0]
        refine Finset.sum_le_sum fun i _ => ?_
        have hdiag_quad : ∀ (X : Matrix m m ℂ),
            (((star Ut : Matrix m m ℂ) * X * (Ut : Matrix m m ℂ)) i i) =
            star (hT.eigenvectorBasis i).ofLp ⬝ᵥ (X *ᵥ (hT.eigenvectorBasis i).ofLp) := by
          intro X
          simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Ut, star_eq_conjTranspose,
            Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc,
            Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply, Complex.star_def]
          rw [Finset.sum_comm]
        have hA_psd : (hρ'.cfc Real.sqrt).PosSemidef := cfc_posSemidef hρ' (fun _ => Real.sqrt_nonneg _)
        have hAii : 0 ≤ (((star Ut : Matrix m m ℂ) * hρ'.cfc Real.sqrt * (Ut : Matrix m m ℂ)) i i).re := by
          rw [hdiag_quad _]; exact hA_psd.re_dotProduct_nonneg _
        have hBii : 0 ≤ (((star Ut : Matrix m m ℂ) * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          rw [hdiag_quad _]; exact hS_psd.re_dotProduct_nonneg _
        have hTii : (((star Ut : Matrix m m ℂ) * T * (Ut : Matrix m m ℂ)) i i).re = hT.eigenvalues i := by
          have hconj := hT.conjStarAlgAut_star_eigenvectorUnitary
          rw [Unitary.conjStarAlgAut_star_apply] at hconj
          simpa [Ut] using congr_arg Complex.re (congr_fun (congr_fun hconj i) i)
        have hadd : (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re =
            (((star Ut : Matrix m m ℂ) * hρ'.cfc Real.sqrt * (Ut : Matrix m m ℂ)) i i).re +
            (((star Ut : Matrix m m ℂ) * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          simp [Matrix.mul_add, Matrix.add_mul]
        have hsub : (((star Ut : Matrix m m ℂ) * T * (Ut : Matrix m m ℂ)) i i).re =
            (((star Ut : Matrix m m ℂ) * hρ'.cfc Real.sqrt * (Ut : Matrix m m ℂ)) i i).re -
            (((star Ut : Matrix m m ℂ) * ((U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          simp [T, Matrix.mul_sub, Matrix.sub_mul]
        have habs_le : |hT.eigenvalues i| ≤
            (((star Ut : Matrix m m ℂ) * (hρ'.cfc Real.sqrt + (U : Matrix m m ℂ) * hρ.cfc Real.sqrt * (U : Matrix m m ℂ)ᴴ) * (Ut : Matrix m m ℂ)) i i).re := by
          rw [hadd, ← hTii, hsub, abs_le]; constructor <;> linarith
        calc (hT.eigenvalues i) ^ 2 = |hT.eigenvalues i| * |hT.eigenvalues i| := by rw [← sq_abs, sq]
          _ ≤ _ := mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
      exact le_antisymm hle0 (frobSq_nonneg T)
    exact sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp huniq)
  have htr_ρ : frobSq (hρ.cfc Real.sqrt) = ρ.trace.re := by
    rw [frobSq_eq_trace_re, (isHermitian_cfc hρ Real.sqrt).eq, hsqrt_sq]
  have htr_ρ' : frobSq (hρ'.cfc Real.sqrt) = ρ.trace.re := by
    rw [hsqrt_ρ', frobSq_conj_unitary, htr_ρ]
  have hUZ_frob : frobSq ((U : Matrix m m ℂ) * Z) = ρ.trace.re := by
    rw [frobSq_mul_unitary_left, frobSq_eq_trace_mul_conjTranspose_re]
  have hZD_frob : frobSq (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ)) = ρ.trace.re := by
    rw [frobSq_mul_unitary_right, frobSq_eq_trace_mul_conjTranspose_re]
  have hcross : (((U : Matrix m m ℂ) * Z)ᴴ * (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))).trace.re =
      (Zᴴ * (U : Matrix m m ℂ) * Z * (D : Matrix r r ℂ)).trace.re := by
    have hconj : (((U : Matrix m m ℂ) * Z)ᴴ * (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))).trace.re =
        (((Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))ᴴ) * ((U : Matrix m m ℂ) * Z)).trace.re := by
      have : (((U : Matrix m m ℂ) * Z)ᴴ * (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ)))ᴴ =
          (Z * ((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))ᴴ * ((U : Matrix m m ℂ) * Z) := by
        simp [conjTranspose_mul]
      rw [← this, trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [hconj, conjTranspose_mul]
    have hDstar : (((star D : Matrix.unitaryGroup r ℂ) : Matrix r r ℂ))ᴴ = (D : Matrix r r ℂ) := by
      rw [← star_eq_conjTranspose, Unitary.coe_star, star_star]
    rw [hDstar, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hps := powers_stormer_frobSq hρ'_psd hρ_psd
  have hps_expand : frobSq (hρ'.cfc Real.sqrt - hρ.cfc Real.sqrt) =
      2 * ρ.trace.re - 2 * (hρ.cfc Real.sqrt * hρ'.cfc Real.sqrt).trace.re := by
    rw [frobSq_sub_expand, htr_ρ', htr_ρ, (isHermitian_cfc hρ' Real.sqrt).eq,
      Matrix.trace_mul_comm (hρ'.cfc Real.sqrt)]
    ring
  rw [frobSq_sub_expand, hUZ_frob, hZD_frob, hcross]
  have hDC := hD C hC_op
  rw [htr_C, ← hsqrt_ρ'] at hDC
  linarith

/- #### Weyl's Inequality and Rank-1 Eigenprojection Perturbation (Lemma 5.2) -/

/-- Ordered orthonormal eigenvector basis matching `hA.eigenvalues₀`. -/
public noncomputable def eigenvec₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n) :=
  hA.eigenvectorBasis.reindex (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

public lemma mulVec_eigenvec₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    A *ᵥ (eigenvec₀ hA j).ofLp = (hA.eigenvalues₀ j) • (eigenvec₀ hA j).ofLp := by
  have h := hA.mulVec_eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) j)
  simpa [eigenvec₀, Matrix.IsHermitian.eigenvalues] using h

/-- Weyl's inequality: for Hermitian matrices `H, H'`, the `j`-th sorted eigenvalues differ
by at most $\|H - H'\|_{\mathrm{op}}$. -/
public lemma weyl_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (j : Fin (Fintype.card n)) :
    |hH.eigenvalues₀ j - hH'.eigenvalues₀ j| ≤ opNormM (H - H') := by
  have hone_side : ∀ {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      hA.eigenvalues₀ j - hB.eigenvalues₀ j ≤ opNormM (A - B) := by
    intro A B hA hB
    let v := eigenvec₀ hA
    let w := eigenvec₀ hB
    let E : Submodule ℂ (EuclideanSpace ℂ n) :=
      Submodule.span ℂ ((fun i : {i : Fin (Fintype.card n) // i ≤ j} => v i.1) '' Set.univ)
    let F : Submodule ℂ (EuclideanSpace ℂ n) :=
      Submodule.span ℂ ((fun i : {i : Fin (Fintype.card n) // j ≤ i} => w i.1) '' Set.univ)
    have hE_dim : Module.finrank ℂ E = j.1 + 1 := by
      have hind : LinearIndependent ℂ (fun i : {i : Fin (Fintype.card n) // i ≤ j} => v i.1) :=
        v.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [show E = Submodule.span ℂ (Set.range (fun i : {i : Fin (Fintype.card n) // i ≤ j} => v i.1)) by
        simp [E]]
      rw [finrank_span_eq_card hind]
      have hcard : Fintype.card {i : Fin (Fintype.card n) // i ≤ j} = j.1 + 1 := by
        rw [Fintype.card_subtype]
        have : Finset.univ.filter (fun i : Fin (Fintype.card n) => i ≤ j) = Finset.Iic j := by
          ext i; simp
        rw [this, Fin.card_Iic]
      exact hcard
    have hF_dim : Module.finrank ℂ F = Fintype.card n - j.1 := by
      have hind : LinearIndependent ℂ (fun i : {i : Fin (Fintype.card n) // j ≤ i} => w i.1) :=
        w.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [show F = Submodule.span ℂ (Set.range (fun i : {i : Fin (Fintype.card n) // j ≤ i} => w i.1)) by
        simp [F]]
      rw [finrank_span_eq_card hind]
      have hcard : Fintype.card {i : Fin (Fintype.card n) // j ≤ i} = Fintype.card n - j.1 := by
        rw [Fintype.card_subtype]
        have : Finset.univ.filter (fun i : Fin (Fintype.card n) => j ≤ i) = Finset.Ici j := by
          ext i; simp
        rw [this, Fin.card_Ici]
      exact hcard
    have hsup_le : Module.finrank ℂ (E ⊔ F : Submodule ℂ (EuclideanSpace ℂ n)) ≤ Fintype.card n := by
      calc Module.finrank ℂ (E ⊔ F : Submodule ℂ (EuclideanSpace ℂ n))
          ≤ Module.finrank ℂ (EuclideanSpace ℂ n) := Submodule.finrank_le _
        _ = Fintype.card n := finrank_euclideanSpace
    have hinf_pos : 0 < Module.finrank ℂ (E ⊓ F : Submodule ℂ (EuclideanSpace ℂ n)) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq E F
      omega
    obtain ⟨⟨x, hxE, hxF⟩, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
    have hx_ne : x ≠ 0 := fun h => hx0 (Subtype.ext h)
    let u : EuclideanSpace ℂ n := (‖x‖⁻¹ : ℂ) • x
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
    have huE : u ∈ E := E.smul_mem _ hxE
    have huF : u ∈ F := F.smul_mem _ hxF
    have hquad_A : hA.eigenvalues₀ j ≤ (inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp))).re := by
      have hu_rep : u = ∑ i : Fin (Fintype.card n), v.repr u i • v i := (v.sum_repr u).symm
      have hzero : ∀ i : Fin (Fintype.card n), ¬(i ≤ j) → v.repr u i = 0 := by
        intro i hi
        rw [v.repr_apply_apply]
        have horth_E : ∀ y ∈ E, inner ℂ (v i) y = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
            (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hy
          rintro _ ⟨⟨k, hk⟩, -, rfl⟩
          rw [orthonormal_iff_ite.mp v.orthonormal i k, if_neg]
          intro heq; subst heq; exact hi hk
        exact horth_E u huE
      have hAu : WithLp.toLp 2 (A *ᵥ u.ofLp) =
          ∑ i : Fin (Fintype.card n), ((hA.eigenvalues₀ i : ℂ) * v.repr u i) • v i := by
        have h1 : A *ᵥ u.ofLp =
            ∑ i : Fin (Fintype.card n), ((hA.eigenvalues₀ i : ℂ) * v.repr u i) • (v i).ofLp := by
          conv_lhs => rw [hu_rep]
          have hlin : (∑ i : Fin (Fintype.card n), v.repr u i • v i).ofLp =
              ∑ i : Fin (Fintype.card n), v.repr u i • (v i).ofLp := by ext k; simp
          rw [hlin, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec_smul, mulVec_eigenvec₀ hA i]
          ext k; simp [v, Complex.real_smul]; ring
        ext k; simpa using congr_fun h1 k
      have hinner : (inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp))).re =
          ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖v.repr u i‖ ^ 2 := by
        have h1 : inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp)) =
            inner ℂ (∑ i : Fin (Fintype.card n), v.repr u i • v i)
              (∑ i : Fin (Fintype.card n), ((hA.eigenvalues₀ i : ℂ) * v.repr u i) • v i) := by
          rw [← hu_rep, ← hAu]
        rw [h1, sum_inner, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        have hterm : ∀ k, inner ℂ (v.repr u i • v i) (((hA.eigenvalues₀ k : ℂ) * v.repr u k) • v k) =
            if i = k then (hA.eigenvalues₀ k : ℂ) * (star (v.repr u i) * v.repr u k) else 0 := by
          intro k
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp v.orthonormal i k]
          split_ifs
          · simp only [Complex.star_def]; ring
          · simp
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [mul_comm (star (v.repr u i)), mul_star_self_eq_norm_sq, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hsum1 : ∑ i : Fin (Fintype.card n), ‖v.repr u i‖ ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq (v.repr u)
        rw [v.repr.norm_map u, hu_norm, one_pow] at this
        exact this.symm
      rw [hinner]
      calc hA.eigenvalues₀ j = ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ j * ‖v.repr u i‖ ^ 2 := by
            rw [← Finset.mul_sum, hsum1, mul_one]
        _ ≤ ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖v.repr u i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : i ≤ j
            · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hi) (sq_nonneg _)
            · simp [hzero i hi]
    have hquad_B : (inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp))).re ≤ hB.eigenvalues₀ j := by
      have hu_rep : u = ∑ i : Fin (Fintype.card n), w.repr u i • w i := (w.sum_repr u).symm
      have hzero : ∀ i : Fin (Fintype.card n), ¬(j ≤ i) → w.repr u i = 0 := by
        intro i hi
        rw [w.repr_apply_apply]
        have horth_F : ∀ y ∈ F, inner ℂ (w i) y = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
            (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hy
          rintro _ ⟨⟨k, hk⟩, -, rfl⟩
          rw [orthonormal_iff_ite.mp w.orthonormal i k, if_neg]
          intro heq; subst heq; exact hi hk
        exact horth_F u huF
      have hBu : WithLp.toLp 2 (B *ᵥ u.ofLp) =
          ∑ i : Fin (Fintype.card n), ((hB.eigenvalues₀ i : ℂ) * w.repr u i) • w i := by
        have h1 : B *ᵥ u.ofLp =
            ∑ i : Fin (Fintype.card n), ((hB.eigenvalues₀ i : ℂ) * w.repr u i) • (w i).ofLp := by
          conv_lhs => rw [hu_rep]
          have hlin : (∑ i : Fin (Fintype.card n), w.repr u i • w i).ofLp =
              ∑ i : Fin (Fintype.card n), w.repr u i • (w i).ofLp := by ext k; simp
          rw [hlin, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec_smul, mulVec_eigenvec₀ hB i]
          ext k; simp [w, Complex.real_smul]; ring
        ext k; simpa using congr_fun h1 k
      have hinner : (inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp))).re =
          ∑ i : Fin (Fintype.card n), hB.eigenvalues₀ i * ‖w.repr u i‖ ^ 2 := by
        have h1 : inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp)) =
            inner ℂ (∑ i : Fin (Fintype.card n), w.repr u i • w i)
              (∑ i : Fin (Fintype.card n), ((hB.eigenvalues₀ i : ℂ) * w.repr u i) • w i) := by
          rw [← hu_rep, ← hBu]
        rw [h1, sum_inner, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        have hterm : ∀ k, inner ℂ (w.repr u i • w i) (((hB.eigenvalues₀ k : ℂ) * w.repr u k) • w k) =
            if i = k then (hB.eigenvalues₀ k : ℂ) * (star (w.repr u i) * w.repr u k) else 0 := by
          intro k
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp w.orthonormal i k]
          split_ifs
          · simp only [Complex.star_def]; ring
          · simp
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [mul_comm (star (w.repr u i)), mul_star_self_eq_norm_sq, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      have hsum1 : ∑ i : Fin (Fintype.card n), ‖w.repr u i‖ ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq (w.repr u)
        rw [w.repr.norm_map u, hu_norm, one_pow] at this
        exact this.symm
      rw [hinner]
      calc ∑ i : Fin (Fintype.card n), hB.eigenvalues₀ i * ‖w.repr u i‖ ^ 2
          ≤ ∑ i : Fin (Fintype.card n), hB.eigenvalues₀ j * ‖w.repr u i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : j ≤ i
            · exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hi) (sq_nonneg _)
            · simp [hzero i hi]
        _ = hB.eigenvalues₀ j := by rw [← Finset.mul_sum, hsum1, mul_one]
    have hdiff : (inner ℂ u (WithLp.toLp 2 (A *ᵥ u.ofLp))).re -
        (inner ℂ u (WithLp.toLp 2 (B *ᵥ u.ofLp))).re =
        (inner ℂ u (WithLp.toLp 2 ((A - B) *ᵥ u.ofLp))).re := by
      rw [← Complex.sub_re, ← inner_sub_right]
      congr 2; ext k; simp [Matrix.sub_mulVec]
    calc hA.eigenvalues₀ j - hB.eigenvalues₀ j
        ≤ (inner ℂ u (WithLp.toLp 2 ((A - B) *ᵥ u.ofLp))).re := by linarith
      _ ≤ ‖inner ℂ u (WithLp.toLp 2 ((A - B) *ᵥ u.ofLp))‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖WithLp.toLp 2 ((A - B) *ᵥ u.ofLp)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (opNormM (A - B) * 1) := by
          rw [hu_norm, one_mul, one_mul]
          simpa [hu_norm] using norm_toLp_mulVec_le (A - B) u
      _ = opNormM (A - B) := by ring
  rw [abs_le]
  constructor
  · have := hone_side hH' hH
    rw [← opNormM_neg (H' - H), neg_sub] at this
    linarith
  · exact hone_side hH hH'

/-- Rank-1 orthogonal projection $v v^*$ onto a unit vector $v$. -/
public def rankOneProj {n : Type*} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i k => v i * star (v k)

/-- Rank-1 eigenprojection onto the `j`-th sorted eigenvector of `H`. -/
public noncomputable def eigenproj₀ {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : Fin (Fintype.card n)) : Matrix n n ℂ :=
  rankOneProj (eigenvec₀ hH j).ofLp

public lemma eigenproj₀_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : Fin (Fintype.card n)) :
    (eigenproj₀ hH j).IsHermitian := by
  ext i k; simp [eigenproj₀, rankOneProj, mul_comm]

public lemma eigenproj₀_opNormM_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (j : Fin (Fintype.card n)) :
    opNormM (eigenproj₀ hH j) ≤ 1 := by
  apply opNormM_le_of_bound zero_le_one
  intro x
  let v := eigenvec₀ hH j
  have hv : ‖v‖ = 1 := (eigenvec₀ hH).orthonormal.1 j
  have hmul : WithLp.toLp 2 (eigenproj₀ hH j *ᵥ x.ofLp) = (inner ℂ v x) • v := by
    ext k
    simp only [Matrix.mulVec, dotProduct, eigenproj₀, rankOneProj,
      Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [v, Pi.star_apply, Complex.star_def]; ring
  rw [hmul, norm_smul, hv, mul_one, one_mul]
  calc ‖inner ℂ v x‖ ≤ ‖v‖ * ‖x‖ := norm_inner_le_norm _ _
    _ = ‖x‖ := by rw [hv, one_mul]

/-- Lemma 5.2 (Davis–Kahan rank-1 eigenprojection perturbation): if eigenvalue `j` of `H`
is separated from all other eigenvalues of `H` by at least `γ > 0`, then
$\|P_j(H) - P_j(H')\|_{\mathrm{op}} \le \frac{8}{\gamma} \|H - H'\|_{\mathrm{op}}$. -/
public lemma eigenproj₀_perturbation {n : Type*} [Fintype n] [DecidableEq n]
    {H H' : Matrix n n ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (j : Fin (Fintype.card n)) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ k : Fin (Fintype.card n), k ≠ j → γ ≤ |hH.eigenvalues₀ k - hH.eigenvalues₀ j|) :
    opNormM (eigenproj₀ hH j - eigenproj₀ hH' j) ≤ 8 * opNormM (H - H') / γ := by
  let P := eigenproj₀ hH j
  let P' := eigenproj₀ hH' j
  by_cases hbig : γ / 4 ≤ opNormM (H - H')
  · have h2 : opNormM (P - P') ≤ 2 := by
      calc opNormM (P - P') ≤ opNormM P + opNormM P' := opNormM_sub_le P P'
        _ ≤ 1 + 1 := add_le_add (eigenproj₀_opNormM_le_one hH j) (eigenproj₀_opNormM_le_one hH' j)
        _ = 2 := by norm_num
    have h8 : 2 ≤ 8 * opNormM (H - H') / γ := by
      rw [le_div_iff₀ hγ]; linarith
    exact h2.trans h8
  · push Not at hbig
    -- Helper: bound `opNormM ((1 - P_B) * P_A)` when `|μ_k - λ_j| ≥ 3γ/4` for all `k ≠ j`.
    have hcross : ∀ {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
        (∀ k : Fin (Fintype.card n), k ≠ j → 3 * γ / 4 ≤ |hB.eigenvalues₀ k - hA.eigenvalues₀ j|) →
        opNormM ((1 - eigenproj₀ hB j) * eigenproj₀ hA j) ≤ 4 / (3 * γ) * opNormM (A - B) := by
      intro A B hA hB hsep
      let PA := eigenproj₀ hA j
      let QB := 1 - eigenproj₀ hB j
      let lam := hA.eigenvalues₀ j
      apply opNormM_le_of_bound (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (opNormM_nonneg _))
      intro x
      set y : EuclideanSpace ℂ n := WithLp.toLp 2 ((QB * PA) *ᵥ x.ofLp)
      let w := eigenvec₀ hB
      -- `y` is orthogonal to `w j`:
      have hy_j : w.repr y j = 0 := by
        rw [w.repr_apply_apply]
        have hQB : WithLp.toLp 2 (QB *ᵥ (WithLp.toLp 2 (PA *ᵥ x.ofLp)).ofLp) =
            WithLp.toLp 2 (PA *ᵥ x.ofLp) - (inner ℂ (w j) (WithLp.toLp 2 (PA *ᵥ x.ofLp))) • w j := by
          ext k
          simp only [QB, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
          change (PA *ᵥ x.ofLp) k - (eigenproj₀ hB j *ᵥ (PA *ᵥ x.ofLp)) k =
            (PA *ᵥ x.ofLp) k - ((PA *ᵥ x.ofLp) ⬝ᵥ star (w j).ofLp) * (w j).ofLp k
          congr 1
          simp only [eigenproj₀, rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [w, Pi.star_apply, Complex.star_def]; ring
        have hy_eq : y = WithLp.toLp 2 (QB *ᵥ (WithLp.toLp 2 (PA *ᵥ x.ofLp)).ofLp) := by
          ext k; simp [y, Matrix.mulVec_mulVec]
        rw [hy_eq, hQB, inner_sub_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, w.orthonormal.1 j]
        simp
      -- Lower bound `‖(B - lam • 1) y‖ ≥ (3γ/4) ‖y‖`:
      have hlow : (3 * γ / 4) * ‖y‖ ≤ ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ := by
        have hsq : (3 * γ / 4) ^ 2 * ‖y‖ ^ 2 ≤ ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ ^ 2 := by
          have hy_rep : y = ∑ k : Fin (Fintype.card n), w.repr y k • w k := (w.sum_repr y).symm
          have hBy : WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp) =
              ∑ k : Fin (Fintype.card n), (((hB.eigenvalues₀ k - lam : ℝ) : ℂ) * w.repr y k) • w k := by
            have h1 : (B - (lam : ℂ) • 1) *ᵥ y.ofLp =
                ∑ k : Fin (Fintype.card n), (((hB.eigenvalues₀ k - lam : ℝ) : ℂ) * w.repr y k) • (w k).ofLp := by
              conv_lhs => rw [hy_rep]
              have hlin : (∑ k : Fin (Fintype.card n), w.repr y k • w k).ofLp =
                  ∑ k : Fin (Fintype.card n), w.repr y k • (w k).ofLp := by ext i; simp
              rw [hlin, Matrix.mulVec_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                mulVec_eigenvec₀ hB k]
              ext i; simp [Complex.real_smul]; ring
            ext i; simpa using congr_fun h1 i
          have hnorm_By : ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ ^ 2 =
              ∑ k : Fin (Fintype.card n), (hB.eigenvalues₀ k - lam) ^ 2 * ‖w.repr y k‖ ^ 2 := by
            rw [← w.repr.norm_map (WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)), EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hBy, w.repr_apply_apply, inner_sum]
            have ht : ∀ t, inner ℂ (w k) ((((hB.eigenvalues₀ t - lam : ℝ) : ℂ) * w.repr y t) • w t) =
                if k = t then (((hB.eigenvalues₀ t - lam : ℝ) : ℂ) * w.repr y t) else 0 := by
              intro t; rw [inner_smul_right, orthonormal_iff_ite.mp w.orthonormal k t]
              split_ifs <;> simp
            simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          have hny : ‖y‖ ^ 2 = ∑ k : Fin (Fintype.card n), ‖w.repr y k‖ ^ 2 := by
            rw [← w.repr.norm_map y, EuclideanSpace.norm_sq_eq]
          rw [hnorm_By, hny, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hkj : k = j
          · subst hkj; simp [hy_j]
          · have hsk := hsep k hkj
            have hsqk : (3 * γ / 4) ^ 2 ≤ (hB.eigenvalues₀ k - lam) ^ 2 := by
              dsimp only [lam]
              rw [← sq_abs (hB.eigenvalues₀ k - hA.eigenvalues₀ j)]
              nlinarith [abs_nonneg (hB.eigenvalues₀ k - hA.eigenvalues₀ j)]
            exact mul_le_mul_of_nonneg_right hsqk (sq_nonneg _)
        nlinarith [norm_nonneg y, norm_nonneg (WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)),
          show 0 ≤ 3 * γ / 4 by linarith]
      -- Commutator identity: `(B - lam • 1) * QB * PA = QB * (B - A) * PA`!
      have hid : (B - (lam : ℂ) • 1) * (QB * PA) = QB * (B - A) * PA := by
        have hB_comm : (B - (lam : ℂ) • 1) * QB = QB * (B - (lam : ℂ) • 1) := by
          have hBP : B * eigenproj₀ hB j = eigenproj₀ hB j * B := by
            have h1 : B * eigenproj₀ hB j = (hB.eigenvalues₀ j : ℂ) • eigenproj₀ hB j := by
              ext i k
              have hcol := congr_fun (mulVec_eigenvec₀ hB j) i
              simp only [Matrix.mul_apply, eigenproj₀, rankOneProj, Matrix.of_apply,
                Matrix.smul_apply, smul_eq_mul]
              calc ∑ t : n, B i t * (w j t * star (w j k))
                  = (∑ t : n, B i t * w j t) * star (w j k) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
                _ = (hB.eigenvalues₀ j : ℂ) * w j i * star (w j k) := by
                    simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using congr_arg (· * star (w j k)) hcol
                _ = _ := by ring
            have h2 : eigenproj₀ hB j * B = (hB.eigenvalues₀ j : ℂ) • eigenproj₀ hB j := by
              have := congr_arg Matrix.conjTranspose h1
              rw [conjTranspose_mul, hB.eq, conjTranspose_smul, (eigenproj₀_isHermitian hB j).eq,
                Complex.star_def, Complex.conj_ofReal] at this
              exact this
            rw [h1, h2]
          simp only [QB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.smul_mul, Matrix.mul_smul, hBP, smul_sub]
          abel
        have hAPA : (A - (lam : ℂ) • 1) * PA = 0 := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
          ext i k
          have hcol := congr_fun (mulVec_eigenvec₀ hA j) i
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.zero_apply, PA, eigenproj₀, rankOneProj, Matrix.of_apply]
          have hsum : ∑ t : n, A i t * ((eigenvec₀ hA j).ofLp t * star ((eigenvec₀ hA j).ofLp k)) =
              (lam : ℂ) * ((eigenvec₀ hA j).ofLp i * star ((eigenvec₀ hA j).ofLp k)) := by
            calc ∑ t : n, A i t * ((eigenvec₀ hA j).ofLp t * star ((eigenvec₀ hA j).ofLp k))
                = (∑ t : n, A i t * (eigenvec₀ hA j).ofLp t) * star ((eigenvec₀ hA j).ofLp k) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
              _ = (lam : ℂ) * (eigenvec₀ hA j).ofLp i * star ((eigenvec₀ hA j).ofLp k) := by
                  simpa [Matrix.mulVec, dotProduct, Complex.real_smul, lam] using
                    congr_arg (· * star ((eigenvec₀ hA j).ofLp k)) hcol
              _ = _ := by ring
          rw [hsum, sub_self]
        calc (B - (lam : ℂ) • 1) * (QB * PA)
            = ((B - (lam : ℂ) • 1) * QB) * PA := by rw [Matrix.mul_assoc]
          _ = QB * ((B - (lam : ℂ) • 1) * PA) := by rw [hB_comm, Matrix.mul_assoc]
          _ = QB * ((B - A) * PA + (A - (lam : ℂ) • 1) * PA) := by
              congr 1; rw [← Matrix.add_mul]; congr 1; abel
          _ = QB * (B - A) * PA := by rw [hAPA, add_zero, Matrix.mul_assoc]
      have hQB_op : opNormM QB ≤ 1 := by
        apply opNormM_le_of_bound zero_le_one
        intro z
        rw [one_mul]
        have hQz : WithLp.toLp 2 (QB *ᵥ z.ofLp) = z - (inner ℂ (w j) z) • w j := by
          have hsub : QB *ᵥ z.ofLp = z.ofLp - eigenproj₀ hB j *ᵥ z.ofLp := by
            rw [show QB = 1 - eigenproj₀ hB j from rfl, Matrix.sub_mulVec, Matrix.one_mulVec]
          rw [hsub]
          ext k
          simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            eigenproj₀, rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply,
            EuclideanSpace.inner_eq_star_dotProduct]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [w, Pi.star_apply, Complex.star_def]; ring
        have hsq : ‖WithLp.toLp 2 (QB *ᵥ z.ofLp)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [hQz, norm_sub_sq (𝕜 := ℂ)]
          have hnorm_w : ‖(inner ℂ (w j) z) • w j‖ ^ 2 = ‖inner ℂ (w j) z‖ ^ 2 := by
            rw [norm_smul, w.orthonormal.1 j, mul_one]
          have hre_in : RCLike.re (inner ℂ z ((inner ℂ (w j) z) • w j)) = ‖inner ℂ (w j) z‖ ^ 2 := by
            rw [inner_smul_right, ← inner_conj_symm (w j) z]
            change (star (inner ℂ z (w j)) * inner ℂ z (w j)).re = ‖star (inner ℂ z (w j))‖ ^ 2
            rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re, norm_star]
          rw [hnorm_w, hre_in]
          nlinarith [sq_nonneg ‖inner ℂ (w j) z‖]
        nlinarith [norm_nonneg (WithLp.toLp 2 (QB *ᵥ z.ofLp)), norm_nonneg z]
      have hup : ‖WithLp.toLp 2 ((B - (lam : ℂ) • 1) *ᵥ y.ofLp)‖ ≤ opNormM (A - B) * ‖x‖ := by
        have hy_eq : (B - (lam : ℂ) • 1) *ᵥ y.ofLp = (QB * (B - A) * PA) *ᵥ x.ofLp := by
          change (B - (lam : ℂ) • 1) *ᵥ ((QB * PA) *ᵥ x.ofLp) = _
          rw [Matrix.mulVec_mulVec, hid]
        rw [hy_eq]
        have hop_prod : opNormM (QB * (B - A) * PA) ≤ opNormM (A - B) := by
          have h1 : opNormM (QB * (B - A)) ≤ opNormM (B - A) := by
            calc opNormM (QB * (B - A)) ≤ opNormM QB * opNormM (B - A) := opNormM_mul_le _ _
              _ ≤ 1 * opNormM (B - A) := mul_le_mul_of_nonneg_right hQB_op (opNormM_nonneg _)
              _ = opNormM (B - A) := one_mul _
          calc opNormM (QB * (B - A) * PA)
              ≤ opNormM (QB * (B - A)) * opNormM PA := opNormM_mul_le _ _
            _ ≤ opNormM (B - A) * 1 :=
                mul_le_mul h1 (eigenproj₀_opNormM_le_one hA j) (opNormM_nonneg _) (opNormM_nonneg _)
            _ = opNormM (A - B) := by rw [mul_one, ← opNormM_neg (B - A), neg_sub]
        exact (norm_toLp_mulVec_le _ x).trans (mul_le_mul_of_nonneg_right hop_prod (norm_nonneg x))
      have h3 : (3 * γ / 4) * ‖y‖ ≤ opNormM (A - B) * ‖x‖ := hlow.trans hup
      have hdiv : ‖y‖ ≤ 4 / (3 * γ) * opNormM (A - B) * ‖x‖ := by
        have hpos3 : 0 < 3 * γ / 4 := by linarith
        have := (le_div_iff₀ hpos3).mpr (by linarith : ‖y‖ * (3 * γ / 4) ≤ opNormM (A - B) * ‖x‖)
        calc ‖y‖ ≤ opNormM (A - B) * ‖x‖ / (3 * γ / 4) := this
          _ = 4 / (3 * γ) * opNormM (A - B) * ‖x‖ := by field_simp
      exact hdiv
    have hsep1 : ∀ k, k ≠ j → 3 * γ / 4 ≤ |hH'.eigenvalues₀ k - hH.eigenvalues₀ j| := by
      intro k hkj
      have hw := weyl_eigenvalues₀ hH' hH k
      rw [← opNormM_neg (H' - H), neg_sub] at hw
      have hg := hgap k hkj
      have htri : |hH.eigenvalues₀ k - hH.eigenvalues₀ j| ≤
          |hH'.eigenvalues₀ k - hH.eigenvalues₀ j| + |hH'.eigenvalues₀ k - hH.eigenvalues₀ k| := by
        have : hH.eigenvalues₀ k - hH.eigenvalues₀ j =
            (hH'.eigenvalues₀ k - hH.eigenvalues₀ j) - (hH'.eigenvalues₀ k - hH.eigenvalues₀ k) := by ring
        rw [this]; exact abs_sub _ _
      linarith
    have hsep2 : ∀ k, k ≠ j → 3 * γ / 4 ≤ |hH.eigenvalues₀ k - hH'.eigenvalues₀ j| := by
      intro k hkj
      have hw := weyl_eigenvalues₀ hH hH' j
      have hg := hgap k hkj
      have htri : |hH.eigenvalues₀ k - hH.eigenvalues₀ j| ≤
          |hH.eigenvalues₀ k - hH'.eigenvalues₀ j| + |hH.eigenvalues₀ j - hH'.eigenvalues₀ j| := by
        have : hH.eigenvalues₀ k - hH.eigenvalues₀ j =
            (hH.eigenvalues₀ k - hH'.eigenvalues₀ j) - (hH.eigenvalues₀ j - hH'.eigenvalues₀ j) := by ring
        rw [this]; exact abs_sub _ _
      linarith
    have h1 := hcross hH hH' hsep1
    have h2 := hcross hH' hH hsep2
    rw [← opNormM_neg (H' - H), neg_sub] at h2
    have hdiff_id : P - P' = P * (1 - P') - (1 - P) * P' := by
      simp [Matrix.mul_sub, Matrix.sub_mul]
    have hP1 : opNormM (P * (1 - P')) = opNormM ((1 - P') * P) := by
      rw [← opNormM_conjTranspose (P * (1 - P')), conjTranspose_mul,
        conjTranspose_sub, conjTranspose_one, (eigenproj₀_isHermitian hH j).eq,
        (eigenproj₀_isHermitian hH' j).eq]
    calc opNormM (P - P')
        = opNormM (P * (1 - P') - (1 - P) * P') := by rw [hdiff_id]
      _ ≤ opNormM (P * (1 - P')) + opNormM ((1 - P) * P') := opNormM_sub_le _ _
      _ = opNormM ((1 - P') * P) + opNormM ((1 - P) * P') := by rw [hP1]
      _ ≤ 4 / (3 * γ) * opNormM (H - H') + 4 / (3 * γ) * opNormM (H - H') := add_le_add h1 h2
      _ ≤ 8 * opNormM (H - H') / γ := by
          have hnn := opNormM_nonneg (H - H')
          have heq : 4 / (3 * γ) * opNormM (H - H') + 4 / (3 * γ) * opNormM (H - H') =
              (8 / 3) * (opNormM (H - H') / γ) := by field_simp; ring
          have heq2 : 8 * opNormM (H - H') / γ = 8 * (opNormM (H - H') / γ) := by ring
          rw [heq, heq2]
          exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hnn hγ.le)

end HermitianMatrixToolbox

/- ### Section 3: Near-Equality Stability (Appendix A)

We establish Wrigley's Appendix A stability theorem directly in reflected coordinates:
if a 1-bounded function `f : 𝔽 p n × 𝔽 p n → ℂ` (for an odd prime `p ≠ 2`) has directional
cube average `cubeAvg f` close to `1`, then `f` is close in `L²` to a structured test phase
`u x * v y * w (x - y) * ZMod.stdAddChar (B x y)`.
We also prove the coset-product restriction (Corollary A.4) for any subspace `H ≤ 𝔽 p n`. -/
section NearEqualityStability

open scoped BigOperators Matrix ComplexOrder

/- #### Character and Phase Helpers -/

public lemma norm_stdAddChar {p : ℕ} [NeZero p] (a : ZMod p) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have h : (2 * ↑Real.pi * Complex.I * ↑a.val / ↑p : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

public lemma star_stdAddChar {p : ℕ} [NeZero p] (a : ZMod p) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv]
  have h1 : ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
    rw [mul_star_self_eq_norm_sq, norm_stdAddChar]; simp
  have hne : ZMod.stdAddChar a ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (by rw [h1, mul_inv_cancel₀ hne])

public lemma stdAddChar_injective {p : ℕ} [NeZero p] :
    Function.Injective (ZMod.stdAddChar (N := p)) := by
  intro a b hab
  have hsub : ZMod.stdAddChar (a - b) = 1 := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hab]
    have hne : ZMod.stdAddChar b ≠ 0 := by
      intro h0; have := norm_stdAddChar b; rw [h0, norm_zero] at this; norm_num at this
    exact mul_inv_cancel₀ hne
  have h0 := (ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p (a - b) |>.mp hsub
  exact sub_eq_zero.mp h0

public lemma exists_stdAddChar_of_pow_eq_one {p : ℕ} [NeZero p] {z : ℂ} (hz : z ^ p = 1) :
    ∃! a : ZMod p, ZMod.stdAddChar a = z := by
  have hp : p ≠ 0 := NeZero.ne p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have hnorm : ‖z‖ = 1 := by
    have hpow : ‖z‖ ^ p = 1 := by rw [← norm_pow, hz, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖z‖ ^ p < 1 ^ p := pow_lt_pow_left₀ hlt (norm_nonneg z) hp
      rw [one_pow] at this; linarith
    · have : 1 ^ p < ‖z‖ ^ p := pow_lt_pow_left₀ hgt zero_le_one hp
      rw [one_pow] at this; linarith
  have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    simpa [hnorm] using this
  have hexp_p : Complex.exp (((p : ℂ) * (z.arg : ℂ)) * Complex.I) = 1 := by
    rw [mul_assoc, Complex.exp_nat_mul, hexp, hz]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_p
  have harg : (z.arg : ℂ) * Complex.I = 2 * ↑Real.pi * Complex.I * ↑k / ↑p := by
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    apply mul_left_cancel₀ hpC
    calc (p : ℂ) * ((z.arg : ℂ) * Complex.I)
        = ((p : ℂ) * (z.arg : ℂ)) * Complex.I := by ring
      _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
      _ = (p : ℂ) * (2 * ↑Real.pi * Complex.I * ↑k / ↑p) := by field_simp
  refine ⟨(k : ZMod p), ?_, fun a ha => stdAddChar_injective (ha.trans ?_.symm)⟩
  · dsimp only; rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ← harg, hexp]
  · rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ← harg, hexp]

/-- Elementary chord-to-arc bound on the unit circle: `|z.arg| ≤ 2 * ‖1 - z‖` whenever `‖z‖ = 1`. -/
public lemma abs_arg_le_two_mul_norm_one_sub {z : ℂ} (hz : ‖z‖ = 1) :
    |z.arg| ≤ 2 * ‖1 - z‖ := by
  set θ := z.arg
  have hexp : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    simpa [hz, θ] using this.symm
  have hθ_le : |θ| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have hchord : ‖1 - z‖ = 2 * |Real.sin (θ / 2)| := by
    have hsq : ‖1 - z‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [hexp, Complex.exp_mul_I]
      have hre : (1 - (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I)).re = 1 - Real.cos θ := by
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      have him : (1 - (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I)).im = -Real.sin θ := by
        simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rwa [h2] at this
      have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hcos, hsin, mul_pow, sq_abs]
      nlinarith
    have h0 : 0 ≤ ‖1 - z‖ := norm_nonneg _
    have h1 : 0 ≤ 2 * |Real.sin (θ / 2)| := mul_nonneg (by norm_num) (abs_nonneg _)
    nlinarith
  have hsin_lb : (2 / Real.pi) * (|θ| / 2) ≤ |Real.sin (θ / 2)| := by
    have h1 : 0 ≤ |θ| / 2 := by positivity
    have h2 : |θ| / 2 ≤ Real.pi / 2 := by linarith
    have hml := Real.mul_le_sin h1 h2
    have habs_sin : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
      have hθ_bd := abs_le.mp hθ_le
      have hpi_pos := Real.pi_pos
      rcases le_total 0 θ with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      · rw [abs_of_nonpos hneg, show -θ / 2 = -(θ / 2) by ring, Real.sin_neg]
        have hle0 : Real.sin (θ / 2) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(θ / 2)) (by linarith) (by linarith)
          rw [Real.sin_neg] at this; linarith
        rw [abs_of_nonpos hle0]
    rw [habs_sin]
    exact hml
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h3 : (2 / Real.pi) * |θ| ≤ ‖1 - z‖ := by
    rw [hchord]
    have : (2 / Real.pi) * |θ| = 2 * ((2 / Real.pi) * (|θ| / 2)) := by ring
    linarith
  have h4 : |θ| ≤ (Real.pi / 2) * ‖1 - z‖ := by
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.pi / 2 by positivity)
    have hcancel : Real.pi / 2 * (2 / Real.pi * |θ|) = |θ| := by field_simp
    linarith
  have h5 : (Real.pi / 2) * ‖1 - z‖ ≤ 2 * ‖1 - z‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

public lemma norm_one_sub_exp_mul_I_le (x : ℝ) :
    ‖1 - Complex.exp ((x : ℂ) * Complex.I)‖ ≤ |x| := by
  have hchord : ‖1 - Complex.exp ((x : ℂ) * Complex.I)‖ = 2 * |Real.sin (x / 2)| := by
    have hsq : ‖1 - Complex.exp ((x : ℂ) * Complex.I)‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
      rw [Complex.exp_mul_I]
      have hre : (1 - (Complex.cos ↑x + Complex.sin ↑x * Complex.I)).re = 1 - Real.cos x := by
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      have him : (1 - (Complex.cos ↑x + Complex.sin ↑x * Complex.I)).im = -Real.sin x := by
        simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        have := Real.cos_two_mul' (x / 2)
        have h2 : 2 * (x / 2) = x := by ring
        rw [h2] at this
        linarith [Real.sin_sq_add_cos_sq (x / 2)]
      have hsin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
        have := Real.sin_two_mul (x / 2)
        have h2 : 2 * (x / 2) = x := by ring
        rwa [h2] at this
      rw [hcos, hsin, mul_pow, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
    nlinarith [norm_nonneg (1 - Complex.exp ((x : ℂ) * Complex.I)), abs_nonneg (Real.sin (x / 2))]
  rw [hchord]
  have habs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
  linarith

/- #### Lemma A.2: Correcting an Approximate Scalar 2-Cocycle -/

/-- Multiplicative 2-cocycle defect $(\partial F)(a,b,c) = F(b,c) F(a, b+c) \overline{F(a+b,c) F(a,b)}$. -/
public def cocycleDefect {G : Type*} [AddCommGroup G] (F : G → G → ℂ) (a b c : G) : ℂ :=
  F b c * F a (b + c) * star (F (a + b) c) * star (F a b)

/-- Normalized Hilbert–Schmidt squared norm $N^{-1} \|A\|_F^2$ on `Matrix G G ℂ`. -/
public noncomputable def nFrobSq {G : Type*} [Fintype G] (A : Matrix G G ℂ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * frobSq A

/-- Normalized Hilbert–Schmidt norm $\sqrt{N^{-1} \|A\|_F^2}$ on `Matrix G G ℂ`. -/
public noncomputable def nFrobNorm {G : Type*} [Fintype G] (A : Matrix G G ℂ) : ℝ :=
  Real.sqrt (nFrobSq A)

public lemma nFrobSq_nonneg {G : Type*} [Fintype G] (A : Matrix G G ℂ) : 0 ≤ nFrobSq A :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobSq_nonneg A)

public lemma nFrobNorm_nonneg {G : Type*} [Fintype G] (A : Matrix G G ℂ) : 0 ≤ nFrobNorm A :=
  Real.sqrt_nonneg _

public lemma nFrobNorm_sq {G : Type*} [Fintype G] (A : Matrix G G ℂ) :
    nFrobNorm A ^ 2 = nFrobSq A :=
  Real.sq_sqrt (nFrobSq_nonneg A)

public lemma nFrobNorm_add_le {G : Type*} [Fintype G] (A B : Matrix G G ℂ) :
    nFrobNorm (A + B) ≤ nFrobNorm A + nFrobNorm B := by
  unfold nFrobNorm nFrobSq
  have h := frobNorm_add_le A B
  rw [Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), ← mul_add]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

public lemma nFrobNorm_sub_le {G : Type*} [Fintype G] (A B C : Matrix G G ℂ) :
    nFrobNorm (A - C) ≤ nFrobNorm (A - B) + nFrobNorm (B - C) := by
  have : A - C = (A - B) + (B - C) := by abel
  rw [this]; exact nFrobNorm_add_le _ _

public lemma nFrobSq_smul {G : Type*} [Fintype G] (c : ℂ) (A : Matrix G G ℂ) :
    nFrobSq (c • A) = ‖c‖ ^ 2 * nFrobSq A := by
  unfold nFrobSq frobSq
  have h : ∑ i : G, ∑ j : G, ‖(c • A) i j‖ ^ 2 = ‖c‖ ^ 2 * ∑ i : G, ∑ j : G, ‖A i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_pow]
  rw [h]; ring

public lemma nFrobNorm_smul {G : Type*} [Fintype G] (c : ℂ) (A : Matrix G G ℂ) :
    nFrobNorm (c • A) = ‖c‖ * nFrobNorm A := by
  unfold nFrobNorm
  rw [nFrobSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

public lemma nFrobSq_mul_unitary_left {G : Type*} [Fintype G] [DecidableEq G]
    (U : Matrix.unitaryGroup G ℂ) (A : Matrix G G ℂ) :
    nFrobSq ((U : Matrix G G ℂ) * A) = nFrobSq A := by
  unfold nFrobSq; rw [frobSq_mul_unitary_left]

public lemma nFrobSq_mul_unitary_right {G : Type*} [Fintype G] [DecidableEq G]
    (A : Matrix G G ℂ) (U : Matrix.unitaryGroup G ℂ) :
    nFrobSq (A * (U : Matrix G G ℂ)) = nFrobSq A := by
  unfold nFrobSq; rw [frobSq_mul_unitary_right]

public lemma nFrobNorm_mul_unitary_left {G : Type*} [Fintype G] [DecidableEq G]
    (U : Matrix.unitaryGroup G ℂ) (A : Matrix G G ℂ) :
    nFrobNorm ((U : Matrix G G ℂ) * A) = nFrobNorm A := by
  unfold nFrobNorm; rw [nFrobSq_mul_unitary_left]

public lemma nFrobNorm_mul_unitary_right {G : Type*} [Fintype G] [DecidableEq G]
    (A : Matrix G G ℂ) (U : Matrix.unitaryGroup G ℂ) :
    nFrobNorm (A * (U : Matrix G G ℂ)) = nFrobNorm A := by
  unfold nFrobNorm; rw [nFrobSq_mul_unitary_right]

public lemma nFrobSq_unitary {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (U : Matrix.unitaryGroup G ℂ) : nFrobSq (U : Matrix G G ℂ) = 1 := by
  unfold nFrobSq
  rw [frobSq_eq_trace_re, show (U : Matrix G G ℂ)ᴴ * (U : Matrix G G ℂ) = 1 from Unitary.coe_star_mul_self U]
  simp [Matrix.trace, Fintype.card_ne_zero]

public lemma nFrobNorm_unitary {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (U : Matrix.unitaryGroup G ℂ) : nFrobNorm (U : Matrix G G ℂ) = 1 := by
  unfold nFrobNorm; rw [nFrobSq_unitary, Real.sqrt_one]

/-- Optimal unit-modulus phase minimizing `‖A - ζ • B‖_nHS` for unitaries `A, B`. -/
public noncomputable def optPhase {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : ℂ :=
  let t := ((A : Matrix G G ℂ)ᴴ * (B : Matrix G G ℂ)).trace
  if t = 0 then 1 else star (t / (‖t‖ : ℂ))

public lemma norm_optPhase {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : ‖optPhase A B‖ = 1 := by
  unfold optPhase
  dsimp only
  split_ifs with ht
  · simp
  · rw [norm_star, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr ht)]

/-- Projective normalized Hilbert–Schmidt distance `d(A, B) = min_{ζ ∈ T} ‖A - ζ B‖_nHS`. -/
public noncomputable def projDist {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : ℝ :=
  nFrobNorm ((A : Matrix G G ℂ) - optPhase A B • (B : Matrix G G ℂ))

public lemma projDist_nonneg {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : 0 ≤ projDist A B :=
  nFrobNorm_nonneg _

public lemma projDist_le_nFrobNorm {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    projDist A B ≤ nFrobNorm ((A : Matrix G G ℂ) - ζ • (B : Matrix G G ℂ)) := by
  unfold projDist nFrobNorm
  apply Real.sqrt_le_sqrt
  unfold nFrobSq
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [frobSq_sub_expand, frobSq_sub_expand]
  have hsmul1 : frobSq (optPhase A B • (B : Matrix G G ℂ)) = frobSq (B : Matrix G G ℂ) := by
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [norm_optPhase]
  have hsmul2 : frobSq (ζ • (B : Matrix G G ℂ)) = frobSq (B : Matrix G G ℂ) := by
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [hζ]
  rw [hsmul1, hsmul2]
  have htr : ∀ c : ℂ, ((A : Matrix G G ℂ)ᴴ * (c • (B : Matrix G G ℂ))).trace.re =
      (c * ((A : Matrix G G ℂ)ᴴ * (B : Matrix G G ℂ)).trace).re := by
    intro c; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [htr, htr]
  set t := ((A : Matrix G G ℂ)ᴴ * (B : Matrix G G ℂ)).trace
  have hmax : (ζ * t).re ≤ (optPhase A B * t).re := by
    have hopt : (optPhase A B * t).re = ‖t‖ := by
      unfold optPhase; dsimp only
      split_ifs with ht
      · have ht' : t = 0 := ht
        simp [ht']
      · have hmul : star (t / (‖t‖ : ℂ)) * t = (‖t‖ : ℂ) := by
          rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
            mul_comm (starRingEnd ℂ t), ← Complex.star_def, mul_star_self_eq_norm_sq,
            Complex.ofReal_pow, sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht))]
        rw [hmul, Complex.ofReal_re]
    rw [hopt]
    calc (ζ * t).re ≤ ‖ζ * t‖ := Complex.re_le_norm _
      _ = ‖ζ‖ * ‖t‖ := norm_mul _ _
      _ = ‖t‖ := by rw [hζ, one_mul]
  linarith

public lemma projDist_symm {G : Type*} [Fintype G] [DecidableEq G]
    (A B : Matrix.unitaryGroup G ℂ) : projDist A B = projDist B A := by
  have hle : ∀ X Y : Matrix.unitaryGroup G ℂ, projDist X Y ≤ projDist Y X := by
    intro X Y
    have hstar : ‖star (optPhase Y X)‖ = 1 := by rw [norm_star, norm_optPhase]
    calc projDist X Y
        ≤ nFrobNorm ((X : Matrix G G ℂ) - star (optPhase Y X) • (Y : Matrix G G ℂ)) :=
          projDist_le_nFrobNorm X Y hstar
      _ = nFrobNorm ((-(optPhase Y X)) • ((X : Matrix G G ℂ) - star (optPhase Y X) • (Y : Matrix G G ℂ))) := by
          rw [nFrobNorm_smul, norm_neg, norm_optPhase, one_mul]
      _ = nFrobNorm ((Y : Matrix G G ℂ) - optPhase Y X • (X : Matrix G G ℂ)) := by
          congr 1
          rw [smul_sub, smul_smul, neg_mul, mul_star_self_eq_norm_sq, norm_optPhase]
          simp [sub_eq_add_neg, add_comm]
  exact le_antisymm (hle A B) (hle B A)

public lemma projDist_triangle {G : Type*} [Fintype G] [DecidableEq G]
    (A B C : Matrix.unitaryGroup G ℂ) : projDist A C ≤ projDist A B + projDist B C := by
  have hnorm : ‖optPhase A B * optPhase B C‖ = 1 := by
    rw [norm_mul, norm_optPhase, norm_optPhase, mul_one]
  calc projDist A C
      ≤ nFrobNorm ((A : Matrix G G ℂ) - (optPhase A B * optPhase B C) • (C : Matrix G G ℂ)) :=
        projDist_le_nFrobNorm A C hnorm
    _ ≤ nFrobNorm ((A : Matrix G G ℂ) - optPhase A B • (B : Matrix G G ℂ)) +
        nFrobNorm (optPhase A B • (B : Matrix G G ℂ) - (optPhase A B * optPhase B C) • (C : Matrix G G ℂ)) :=
        nFrobNorm_sub_le _ _ _
    _ = projDist A B + projDist B C := by
        congr 1
        have heq : optPhase A B • (B : Matrix G G ℂ) - (optPhase A B * optPhase B C) • (C : Matrix G G ℂ) =
            optPhase A B • ((B : Matrix G G ℂ) - optPhase B C • (C : Matrix G G ℂ)) := by
          rw [smul_sub, smul_smul]
        rw [heq, nFrobNorm_smul, norm_optPhase, one_mul]; rfl

public lemma projDist_mul_left {G : Type*} [Fintype G] [DecidableEq G]
    (U A B : Matrix.unitaryGroup G ℂ) : projDist (U * A) (U * B) = projDist A B := by
  have h1 : ∀ X Y : Matrix.unitaryGroup G ℂ, projDist (U * X) (U * Y) ≤ projDist X Y := by
    intro X Y
    calc projDist (U * X) (U * Y)
        ≤ nFrobNorm (((U * X : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
            optPhase X Y • ((U * Y : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ)) :=
          projDist_le_nFrobNorm _ _ (norm_optPhase X Y)
      _ = nFrobNorm ((U : Matrix G G ℂ) * ((X : Matrix G G ℂ) - optPhase X Y • (Y : Matrix G G ℂ))) := by
          congr 1; simp only [Submonoid.coe_mul, Matrix.mul_sub, Matrix.mul_smul]
      _ = projDist X Y := nFrobNorm_mul_unitary_left U _
  refine le_antisymm (h1 A B) ?_
  calc projDist A B = projDist (star U * (U * A)) (star U * (U * B)) := by
        simp [← mul_assoc]
    _ ≤ projDist (U * A) (U * B) := by
        calc projDist (star U * (U * A)) (star U * (U * B))
            ≤ nFrobNorm (((star U * (U * A) : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
                optPhase (U * A) (U * B) • ((star U * (U * B) : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ)) :=
              projDist_le_nFrobNorm _ _ (norm_optPhase _ _)
          _ = nFrobNorm (((star U : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) *
                (((U * A : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
                  optPhase (U * A) (U * B) • ((U * B : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ))) := by
              congr 1; simp only [Submonoid.coe_mul, Matrix.mul_sub, Matrix.mul_smul]
          _ = projDist (U * A) (U * B) := nFrobNorm_mul_unitary_left (star U) _

public lemma projDist_mul_right {G : Type*} [Fintype G] [DecidableEq G]
    (A B U : Matrix.unitaryGroup G ℂ) : projDist (A * U) (B * U) = projDist A B := by
  have hle : ∀ X Y W : Matrix.unitaryGroup G ℂ, projDist (X * W) (Y * W) ≤ projDist X Y := by
    intro X Y W
    calc projDist (X * W) (Y * W)
        ≤ nFrobNorm (((X * W : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
            optPhase X Y • ((Y * W : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ)) :=
          projDist_le_nFrobNorm _ _ (norm_optPhase X Y)
      _ = nFrobNorm (((X : Matrix G G ℂ) - optPhase X Y • (Y : Matrix G G ℂ)) * (W : Matrix G G ℂ)) := by
          congr 1; simp only [Submonoid.coe_mul, Matrix.sub_mul, Matrix.smul_mul]
      _ = projDist X Y := nFrobNorm_mul_unitary_right _ W
  exact le_antisymm (hle A B U) (by simpa [mul_assoc] using hle (A * U) (B * U) (star U))

/-- Weighted translation matrix `(U_a v)(x) = F(x, a) v(x + a)`. -/
public def weightedShiftMat {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : G → G → ℂ) (a : G) : Matrix G G ℂ :=
  Matrix.of fun x y => if y = x + a then F x a else 0

public lemma weightedShiftMat_mem_unitary {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {F : G → G → ℂ} (hF : ∀ x y, ‖F x y‖ = 1) (a : G) :
    weightedShiftMat F a ∈ Matrix.unitaryGroup G ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    weightedShiftMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (x + a)]
  · simp only [↓reduceIte, add_right_cancel_iff]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, mul_star_self_eq_norm_sq, hF]; simp
    · simp [hxy]
  · intro t _ ht; simp [ht]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Weighted translation unitary in `Matrix.unitaryGroup G ℂ`. -/
public def weightedShiftU {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {F : G → G → ℂ} (hF : ∀ x y, ‖F x y‖ = 1) (a : G) : Matrix.unitaryGroup G ℂ :=
  ⟨weightedShiftMat F a, weightedShiftMat_mem_unitary hF a⟩

public lemma nFrobSq_weightedShift_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {F : G → G → ℂ} (hF : ∀ x y, ‖F x y‖ = 1) (a b : G) :
    nFrobSq (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b)) =
    ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2) := by
  unfold nFrobSq frobSq ravg
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmul : ∀ y : G, (weightedShiftMat F a * weightedShiftMat F b) x y =
      if y = x + a + b then F x a * F (x + a) b else 0 := by
    intro y
    simp only [Matrix.mul_apply, weightedShiftMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (x + a)]
    · simp only [↓reduceIte]; split_ifs <;> simp
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (x + (a + b))]
  · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
    simp only [weightedShiftMat, Matrix.of_apply, add_assoc, ↓reduceIte]
    have hunit : ‖F x a * F (x + a) b‖ = 1 := by rw [norm_mul, hF, hF, mul_one]
    have hfactor : F x a * F (x + a) b - F a b * F x (a + b) =
        (F x a * F (x + a) b) * (1 - cocycleDefect F x a b) := by
      unfold cocycleDefect
      have h1 : F x a * star (F x a) = 1 := by rw [mul_star_self_eq_norm_sq, hF]; simp
      have h2 : F (x + a) b * star (F (x + a) b) = 1 := by rw [mul_star_self_eq_norm_sq, hF]; simp
      calc F x a * F (x + a) b - F a b * F x (a + b)
          = F x a * F (x + a) b - F a b * F x (a + b) * (F x a * star (F x a)) *
              (F (x + a) b * star (F (x + a) b)) := by rw [h1, h2, mul_one, mul_one]
        _ = (F x a * F (x + a) b) *
              (1 - F a b * F x (a + b) * star (F (x + a) b) * star (F x a)) := by ring
    rw [hfactor, norm_mul, hunit, one_mul]
  · intro y _ hy
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
    simp only [weightedShiftMat, Matrix.of_apply, add_assoc, if_neg hy, mul_zero, sub_zero, norm_zero]
    norm_num
  · intro h; exact absurd (Finset.mem_univ _) h

public lemma ravg_congr {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x = g x) :
    ravg f = ravg g := by
  congr 1; funext x; exact h x

public lemma avg_congr {α : Type*} [Fintype α] {f g : α → ℂ} (h : ∀ x, f x = g x) :
    avg f = avg g := by
  congr 1; funext x; exact h x

public lemma ravg_zero {α : Type*} [Fintype α] : ravg (fun _ : α => (0 : ℝ)) = 0 := by
  simp [ravg]

public lemma ravg_neg {α : Type*} [Fintype α] (f : α → ℝ) :
    ravg (fun x => -f x) = -ravg f := by
  simp [ravg, Finset.sum_neg_distrib]

public lemma ravg_add_left {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (f : G → ℝ) :
    ravg (fun x => f (a + x)) = ravg f := by
  simpa [add_comm] using ravg_add_right a f

public lemma exists_le_ravg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ x : α, f x ≤ ravg f :=
  exists_of_ravg_le le_rfl

/-- L² triangle inequality for finite averages:
`(ravg (fun x => (f x + g x)^2))^(1/2) ≤ (ravg (f^2))^(1/2) + (ravg (g^2))^(1/2)`. -/
public lemma ravg_add_sq_le {α : Type*} [Fintype α] [Nonempty α]
    {f g : α → ℝ} {A B : ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfA : ravg (fun x => f x ^ 2) ≤ A ^ 2) (hgB : ravg (fun x => g x ^ 2) ≤ B ^ 2) :
    ravg (fun x => (f x + g x) ^ 2) ≤ (A + B) ^ 2 := by
  have hcross : ravg (fun x => f x * g x) ≤ A * B := by
    have hcs := ravg_cauchy_schwarz f g
    have hprod : ravg (fun x => f x ^ 2) * ravg (fun x => g x ^ 2) ≤ (A * B) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul hfA hgB (ravg_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    have hnn : 0 ≤ ravg (fun x => f x * g x) := ravg_nonneg fun x => mul_nonneg (hf x) (hg x)
    nlinarith [mul_nonneg hA hB]
  have hexp : ravg (fun x => (f x + g x) ^ 2) =
      ravg (fun x => f x ^ 2) + 2 * ravg (fun x => f x * g x) + ravg (fun x => g x ^ 2) := by
    have h1 : (fun x => (f x + g x) ^ 2) = fun x => f x ^ 2 + (2 * (f x * g x) + g x ^ 2) := by
      ext x; ring
    rw [h1, ravg_add, ravg_add, ravg_const_mul]; ring
  rw [hexp]; nlinarith

/-- Lemma A.2 (Cocycle correction): if `F : G → G → ℂ` is a phase with mean-square
cocycle defect `≤ q²` where `0 ≤ q ≤ 1/64`, there exists an exact phase cocycle `F0`
with `E_{a,b} |F(a,b) - F0(a,b)|² ≤ (64 q)²`. -/
public lemma cocycle_correction {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (F : G → G → ℂ) (hF : ∀ a b, ‖F a b‖ = 1) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 64)
    (hdef : ravg (fun a : G => ravg (fun b : G => ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2))) ≤ q ^ 2) :
    ∃ F0 : G → G → ℂ, (∀ a b, ‖F0 a b‖ = 1) ∧
      (∀ a b c, F0 a b * F0 (a + b) c = F0 b c * F0 a (b + c)) ∧
      ravg (fun a : G => ravg (fun b : G => ‖F a b - F0 a b‖ ^ 2)) ≤ (64 * q) ^ 2 := by
  let U : G → Matrix.unitaryGroup G ℂ := weightedShiftU hF
  have hUq : ravg (fun a : G => ravg (fun b : G => projDist (U a * U b) (U (a + b)) ^ 2)) ≤ q ^ 2 := by
    calc ravg (fun a : G => ravg (fun b : G => projDist (U a * U b) (U (a + b)) ^ 2))
        ≤ ravg (fun a : G => ravg (fun b : G =>
            nFrobSq (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b)))) := by
          refine ravg_mono fun a => ravg_mono fun b => ?_
          rw [← nFrobNorm_sq]
          have hle : projDist (U a * U b) (U (a + b)) ≤
              nFrobNorm (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b)) :=
            projDist_le_nFrobNorm (U a * U b) (U (a + b)) (hF a b)
          nlinarith [projDist_nonneg (U a * U b) (U (a + b)), nFrobNorm_nonneg
            (weightedShiftMat F a * weightedShiftMat F b - F a b • weightedShiftMat F (a + b))]
      _ = ravg (fun a : G => ravg (fun b : G => ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2))) := by
          simp_rw [nFrobSq_weightedShift_mul hF]
      _ ≤ q ^ 2 := hdef
  -- Translated quotients `L a t = U (a + t) * (U t)⁻¹`.
  let L : G → G → Matrix.unitaryGroup G ℂ := fun a t => U (a + t) * star (U t)
  have hL_pair : ∀ a : G,
      ravg (fun s : G => ravg (fun t : G => projDist (L a s) (L a t) ^ 2)) ≤ (2 * q) ^ 2 := by
    intro a
    have htri : ∀ s t : G, projDist (L a s) (L a t) ≤
        projDist (U (a + s) * U (t - s)) (U (a + t)) + projDist (U s * U (t - s)) (U t) := by
      intro s t
      have h1 : projDist (L a s) (L a t) = projDist (U (a + s) * U (t - s) * star (U t))
          (U (a + t) * star (U t)) ∨ True := Or.inr trivial
      -- Insert `U (t - s)` on the right of both factors inside `L a s = U (a + s) * star (U s)`.
      let M : Matrix.unitaryGroup G ℂ := U (a + s) * U (t - s) * star (U t)
      calc projDist (L a s) (L a t)
          ≤ projDist (L a s) M + projDist M (L a t) := projDist_triangle _ _ _
        _ = projDist (U s * U (t - s)) (U t) + projDist (U (a + s) * U (t - s)) (U (a + t)) := by
            congr 1
            · -- `projDist (U (a+s) * star (U s)) (U (a+s) * U (t-s) * star (U t))`
              have hA : M = U (a + s) * (U (t - s) * star (U t)) := by simp [M, mul_assoc]
              rw [hA, show L a s = U (a + s) * star (U s) from rfl, projDist_mul_left]
              rw [← projDist_mul_right (star (U s)) (U (t - s) * star (U t)) (U t)]
              rw [mul_assoc, Unitary.star_mul_self, mul_one]
              rw [← projDist_mul_left (U s) (star (U s) * U t) (U (t - s))]
              rw [← mul_assoc, Unitary.mul_star_self, one_mul, projDist_symm]
            · -- `projDist (U (a+s) * U (t-s) * star (U t)) (U (a+t) * star (U t))`
              exact projDist_mul_right _ _ (star (U t))
        _ = _ := add_comm _ _
    have hsq_le : ravg (fun p : G × G => projDist (L a p.1) (L a p.2) ^ 2) ≤
        ravg (fun p : G × G =>
          (projDist (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)) +
            projDist (U p.1 * U (p.2 - p.1)) (U p.2)) ^ 2) := by
      refine ravg_mono fun p => ?_
      have h0 := htri p.1 p.2
      nlinarith [projDist_nonneg (L a p.1) (L a p.2),
        projDist_nonneg (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)),
        projDist_nonneg (U p.1 * U (p.2 - p.1)) (U p.2)]
    rw [← ravg_prod (f := fun p : G × G => projDist (L a p.1) (L a p.2) ^ 2)]
    refine hsq_le.trans ?_
    have hterm1 : ravg (fun p : G × G => projDist (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)) ^ 2) ≤ q ^ 2 := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (a + p.1, p.2 - p.1)
          invFun := fun p => (p.1 - a, p.2 + (p.1 - a))
          left_inv := fun ⟨s, t⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩
          right_inv := fun ⟨u, v⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩ }
      have heq : ravg (fun p : G × G => projDist (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)) ^ 2) =
          ravg (fun p : G × G => projDist (U p.1 * U p.2) (U (p.1 + p.2)) ^ 2) := by
        conv_rhs => rw [← ravg_equiv e]
        refine ravg_congr fun ⟨s, t⟩ => ?_
        have hadd : (a + s) + (t - s) = a + t := by abel
        simp only [e, Equiv.coe_fn_mk, hadd]
      rw [heq, ravg_prod]; exact hUq
    have hterm2 : ravg (fun p : G × G => projDist (U p.1 * U (p.2 - p.1)) (U p.2) ^ 2) ≤ q ^ 2 := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (p.1, p.2 - p.1)
          invFun := fun p => (p.1, p.2 + p.1)
          left_inv := fun ⟨s, t⟩ => by simp only [Prod.mk.injEq]; exact ⟨trivial, by abel⟩
          right_inv := fun ⟨u, v⟩ => by simp only [Prod.mk.injEq]; exact ⟨trivial, by abel⟩ }
      have heq : ravg (fun p : G × G => projDist (U p.1 * U (p.2 - p.1)) (U p.2) ^ 2) =
          ravg (fun p : G × G => projDist (U p.1 * U p.2) (U (p.1 + p.2)) ^ 2) := by
        conv_rhs => rw [← ravg_equiv e]
        refine ravg_congr fun ⟨s, t⟩ => ?_
        have hadd : s + (t - s) = t := by abel
        simp only [e, Equiv.coe_fn_mk, hadd]
      rw [heq, ravg_prod]; exact hUq
    have hadd_sq := ravg_add_sq_le
      (fun p : G × G => projDist_nonneg (U (a + p.1) * U (p.2 - p.1)) (U (a + p.2)))
      (fun p : G × G => projDist_nonneg (U p.1 * U (p.2 - p.1)) (U p.2))
      hq0 hq0 hterm1 hterm2
    linarith [show (q + q) ^ 2 = (2 * q) ^ 2 by ring]
  -- Choose `s_a` for each `a` with `E_t d(L_a(s_a), L_a(t))^2 ≤ (2q)^2`.
  have hs_ex : ∀ a : G, ∃ s : G, ravg (fun t : G => projDist (L a s) (L a t) ^ 2) ≤ (2 * q) ^ 2 := by
    intro a
    obtain ⟨s, hs⟩ := exists_le_ravg (fun s : G => ravg (fun t : G => projDist (L a s) (L a t) ^ 2))
    exact ⟨s, hs.trans (hL_pair a)⟩
  choose s_a hs_a using hs_ex
  -- Align `L a (s_a)` with `U a` via a scalar unitary `optPhase`.
  let V : G → Matrix.unitaryGroup G ℂ := fun a =>
    ⟨optPhase (U a) (L a (s_a a)) • (L a (s_a a) : Matrix G G ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, mul_comm (star _), mul_star_self_eq_norm_sq, norm_optPhase]
      have hL1 : (L a (s_a a) : Matrix G G ℂ) * (L a (s_a a) : Matrix G G ℂ)ᴴ = 1 :=
        Unitary.coe_mul_star_self (L a (s_a a))
      rw [hL1]; simp⟩
  have hVU_dist : ∀ a : G, nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) =
      projDist (U a) (L a (s_a a)) := by
    intro a
    have hneg : (V a : Matrix G G ℂ) - (U a : Matrix G G ℂ) =
        (-1 : ℂ) • ((U a : Matrix G G ℂ) - optPhase (U a) (L a (s_a a)) • (L a (s_a a) : Matrix G G ℂ)) := by
      simp [V]
    rw [hneg, nFrobNorm_smul, norm_neg, norm_one, one_mul]; rfl
  have hVL_dist : ∀ a t : G, projDist (V a) (L a t) = projDist (L a (s_a a)) (L a t) := by
    intro a t
    have h1 : ∀ X : Matrix.unitaryGroup G ℂ, projDist (V a) X ≤ projDist (L a (s_a a)) X := by
      intro X
      have hnorm : ‖optPhase (U a) (L a (s_a a)) * optPhase (L a (s_a a)) X‖ = 1 := by
        rw [norm_mul, norm_optPhase, norm_optPhase, mul_one]
      calc projDist (V a) X
          ≤ nFrobNorm ((V a : Matrix G G ℂ) -
              (optPhase (U a) (L a (s_a a)) * optPhase (L a (s_a a)) X) • (X : Matrix G G ℂ)) :=
            projDist_le_nFrobNorm (V a) X hnorm
        _ = nFrobNorm (optPhase (U a) (L a (s_a a)) •
              ((L a (s_a a) : Matrix G G ℂ) - optPhase (L a (s_a a)) X • (X : Matrix G G ℂ))) := by
            congr 1; simp [V, smul_sub, smul_smul]
        _ = projDist (L a (s_a a)) X := by rw [nFrobNorm_smul, norm_optPhase, one_mul]; rfl
    have h2 : ∀ X : Matrix.unitaryGroup G ℂ, projDist (L a (s_a a)) X ≤ projDist (V a) X := by
      intro X
      have hnorm : ‖star (optPhase (U a) (L a (s_a a))) * optPhase (V a) X‖ = 1 := by
        rw [norm_mul, norm_star, norm_optPhase, norm_optPhase, mul_one]
      calc projDist (L a (s_a a)) X
          ≤ nFrobNorm ((L a (s_a a) : Matrix G G ℂ) -
              (star (optPhase (U a) (L a (s_a a))) * optPhase (V a) X) • (X : Matrix G G ℂ)) :=
            projDist_le_nFrobNorm _ _ hnorm
        _ = nFrobNorm (star (optPhase (U a) (L a (s_a a))) •
              ((V a : Matrix G G ℂ) - optPhase (V a) X • (X : Matrix G G ℂ))) := by
            congr 1
            have hc : star (optPhase (U a) (L a (s_a a))) * optPhase (U a) (L a (s_a a)) = 1 := by
              rw [mul_comm, mul_star_self_eq_norm_sq, norm_optPhase]; simp
            have hV : (V a : Matrix G G ℂ) = optPhase (U a) (L a (s_a a)) • (L a (s_a a) : Matrix G G ℂ) := rfl
            rw [hV, smul_sub, smul_smul, smul_smul, hc, one_smul]
        _ = projDist (V a) X := by rw [nFrobNorm_smul, norm_star, norm_optPhase, one_mul]; rfl
    exact le_antisymm (h1 (L a t)) (h2 (L a t))
  have hVU_sq : ravg (fun a : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2) ≤
      (3 * q) ^ 2 := by
    have hpt : ∀ a t : G, nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ≤
        projDist (L a (s_a a)) (L a t) + projDist (U a * U t) (U (a + t)) := by
      intro a t
      rw [hVU_dist a, projDist_symm]
      calc projDist (L a (s_a a)) (U a)
          ≤ projDist (L a (s_a a)) (L a t) + projDist (L a t) (U a) := projDist_triangle _ _ _
        _ = projDist (L a (s_a a)) (L a t) + projDist (U a * U t) (U (a + t)) := by
            congr 1
            rw [← projDist_mul_right (L a t) (U a) (U t), show L a t * U t = U (a + t) by
              simp [L, mul_assoc], projDist_symm]
    have havg : ravg (fun a : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2) =
        ravg (fun p : G × G => nFrobNorm ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)) ^ 2) := by
      rw [ravg_prod]
      exact ravg_congr fun a => (ravg_const _).symm
    rw [havg]
    have hle : ravg (fun p : G × G => nFrobNorm ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)) ^ 2) ≤
        ravg (fun p : G × G =>
          (projDist (L p.1 (s_a p.1)) (L p.1 p.2) + projDist (U p.1 * U p.2) (U (p.1 + p.2))) ^ 2) := by
      refine ravg_mono fun p => ?_
      have h0 := hpt p.1 p.2
      nlinarith [nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)),
        projDist_nonneg (L p.1 (s_a p.1)) (L p.1 p.2),
        projDist_nonneg (U p.1 * U p.2) (U (p.1 + p.2))]
    refine hle.trans ?_
    have h1 : ravg (fun p : G × G => projDist (L p.1 (s_a p.1)) (L p.1 p.2) ^ 2) ≤ (2 * q) ^ 2 := by
      rw [ravg_prod]
      calc ravg (fun a : G => ravg (fun t : G => projDist (L a (s_a a)) (L a t) ^ 2))
          ≤ ravg (fun _ : G => (2 * q) ^ 2) := ravg_mono hs_a
        _ = (2 * q) ^ 2 := ravg_const _
    have h2 : ravg (fun p : G × G => projDist (U p.1 * U p.2) (U (p.1 + p.2)) ^ 2) ≤ q ^ 2 := by
      rw [ravg_prod]; exact hUq
    have hsum := ravg_add_sq_le
      (fun p : G × G => projDist_nonneg (L p.1 (s_a p.1)) (L p.1 p.2))
      (fun p : G × G => projDist_nonneg (U p.1 * U p.2) (U (p.1 + p.2)))
      (by linarith) hq0 h1 h2
    linarith [show (2 * q + q) ^ 2 = (3 * q) ^ 2 by ring]
  -- Exact identity `L a (b + t) * L b t = L (a + b) t` gives uniform bound `d(V a * V b, V (a+b)) ≤ 6q`.
  have hVV_unif : ∀ a b : G, projDist (V a * V b) (V (a + b)) ≤ 6 * q := by
    intro a b
    have hpt : ∀ t : G, projDist (V a * V b) (V (a + b)) ≤
        projDist (L a (s_a a)) (L a (b + t)) + projDist (L b (s_a b)) (L b t) +
        projDist (L (a + b) (s_a (a + b))) (L (a + b) t) := by
      intro t
      have hLid : L a (b + t) * L b t = L (a + b) t := by
        simp only [L, mul_assoc]
        have hmid : star (U (b + t)) * (U (b + t) * star (U t)) = star (U t) := by
          rw [← mul_assoc, Unitary.star_mul_self, one_mul]
        rw [hmid, add_assoc]
      calc projDist (V a * V b) (V (a + b))
          ≤ projDist (V a * V b) (L a (b + t) * V b) + projDist (L a (b + t) * V b) (V (a + b)) :=
            projDist_triangle _ _ _
        _ ≤ projDist (V a * V b) (L a (b + t) * V b) +
            (projDist (L a (b + t) * V b) (L a (b + t) * L b t) +
              projDist (L a (b + t) * L b t) (V (a + b))) := by
            linarith [projDist_triangle (L a (b + t) * V b) (L a (b + t) * L b t) (V (a + b))]
        _ = projDist (L a (s_a a)) (L a (b + t)) +
            (projDist (L b (s_a b)) (L b t) + projDist (L (a + b) (s_a (a + b))) (L (a + b) t)) := by
            rw [projDist_mul_right, hVL_dist, projDist_mul_left, hVL_dist, hLid,
              projDist_symm (L (a + b) t) (V (a + b)), hVL_dist]
        _ = _ := by ring
    have havg : projDist (V a * V b) (V (a + b)) ≤
        ravg (fun t : G => projDist (L a (s_a a)) (L a (b + t))) +
        ravg (fun t : G => projDist (L b (s_a b)) (L b t)) +
        ravg (fun t : G => projDist (L (a + b) (s_a (a + b))) (L (a + b) t)) := by
      rw [← ravg_const (α := G) (projDist (V a * V b) (V (a + b))), ← ravg_add, ← ravg_add]
      exact ravg_mono hpt
    have hmean : ∀ c : G, ravg (fun t : G => projDist (L c (s_a c)) (L c t)) ≤ 2 * q := by
      intro c
      have hcs := ravg_sq_le_ravg_sq (fun t : G => projDist (L c (s_a c)) (L c t))
      have hnn : 0 ≤ ravg (fun t : G => projDist (L c (s_a c)) (L c t)) :=
        ravg_nonneg fun t => projDist_nonneg _ _
      nlinarith [hs_a c]
    have hshift : ravg (fun t : G => projDist (L a (s_a a)) (L a (b + t))) =
        ravg (fun t : G => projDist (L a (s_a a)) (L a t)) :=
      ravg_add_left b (fun t => projDist (L a (s_a a)) (L a t))
    linarith [havg, hshift, hmean a, hmean b, hmean (a + b)]
  -- Set `lam a b = optPhase (V a * V b) (V (a + b))`.
  let lam : G → G → ℂ := fun a b => optPhase (V a * V b) (V (a + b))
  have hlam_norm : ∀ a b, ‖lam a b‖ = 1 := fun a b => norm_optPhase _ _
  have hVV_lam : ∀ a b : G,
      nFrobNorm (((V a * V b : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
        lam a b • (V (a + b) : Matrix G G ℂ)) ≤ 6 * q :=
    fun a b => hVV_unif a b
  -- Bound `‖lam - F‖_2 ≤ 16 q`.
  have hlam_F : ravg (fun a : G => ravg (fun b : G => ‖lam a b - F a b‖ ^ 2)) ≤ (16 * q) ^ 2 := by
    have hpt : ∀ a b : G, ‖lam a b - F a b‖ ≤
        (nFrobNorm ((V a : Matrix G G ℂ) * (V b : Matrix G G ℂ) - lam a b • (V (a + b) : Matrix G G ℂ)) +
         nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ))) +
        (nFrobNorm ((V b : Matrix G G ℂ) - (U b : Matrix G G ℂ)) +
         (nFrobNorm ((U a : Matrix G G ℂ) * (U b : Matrix G G ℂ) - F a b • (U (a + b) : Matrix G G ℂ)) +
          nFrobNorm ((V (a + b) : Matrix G G ℂ) - (U (a + b) : Matrix G G ℂ)))) := by
      intro a b
      have hnorm_eq : ‖lam a b - F a b‖ =
          nFrobNorm (lam a b • (V (a + b) : Matrix G G ℂ) - F a b • (V (a + b) : Matrix G G ℂ)) := by
        rw [← sub_smul, nFrobNorm_smul, nFrobNorm_unitary, mul_one]
      rw [hnorm_eq]
      let M0 := lam a b • (V (a + b) : Matrix G G ℂ)
      let M1 := (V a : Matrix G G ℂ) * (V b : Matrix G G ℂ)
      let M2 := (U a : Matrix G G ℂ) * (V b : Matrix G G ℂ)
      let M3 := (U a : Matrix G G ℂ) * (U b : Matrix G G ℂ)
      let M4 := F a b • (U (a + b) : Matrix G G ℂ)
      let M5 := F a b • (V (a + b) : Matrix G G ℂ)
      have h01 : nFrobNorm (M0 - M1) = nFrobNorm (M1 - M0) := by
        have : M0 - M1 = (-1 : ℂ) • (M1 - M0) := by simp [M0, M1]
        rw [this, nFrobNorm_smul]; simp
      have h12 : nFrobNorm (M1 - M2) = nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) := by
        have : M1 - M2 = ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) * (V b : Matrix G G ℂ) := by
          simp [M1, M2, Matrix.sub_mul]
        rw [this, nFrobNorm_mul_unitary_right]
      have h23 : nFrobNorm (M2 - M3) = nFrobNorm ((V b : Matrix G G ℂ) - (U b : Matrix G G ℂ)) := by
        have : M2 - M3 = (U a : Matrix G G ℂ) * ((V b : Matrix G G ℂ) - (U b : Matrix G G ℂ)) := by
          simp [M2, M3, Matrix.mul_sub]
        rw [this, nFrobNorm_mul_unitary_left]
      have h45 : nFrobNorm (M4 - M5) = nFrobNorm ((V (a + b) : Matrix G G ℂ) - (U (a + b) : Matrix G G ℂ)) := by
        have : M4 - M5 = (-F a b) • ((V (a + b) : Matrix G G ℂ) - (U (a + b) : Matrix G G ℂ)) := by
          simp only [M4, M5]; rw [neg_smul, smul_sub, neg_sub]
        rw [this, nFrobNorm_smul, norm_neg, hF, one_mul]
      have t1 := nFrobNorm_sub_le M0 M1 M5
      have t2 := nFrobNorm_sub_le M1 M2 M5
      have t3 := nFrobNorm_sub_le M2 M3 M5
      have t4 := nFrobNorm_sub_le M3 M4 M5
      linarith
    rw [← ravg_prod (f := fun p : G × G => ‖lam p.1 p.2 - F p.1 p.2‖ ^ 2)]
    let d1 : G × G → ℝ := fun p =>
      nFrobNorm ((V p.1 : Matrix G G ℂ) * (V p.2 : Matrix G G ℂ) - lam p.1 p.2 • (V (p.1 + p.2) : Matrix G G ℂ))
    let d2 : G × G → ℝ := fun p => nFrobNorm ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ))
    let d3 : G × G → ℝ := fun p => nFrobNorm ((V p.2 : Matrix G G ℂ) - (U p.2 : Matrix G G ℂ))
    let d4 : G × G → ℝ := fun p =>
      nFrobNorm ((U p.1 : Matrix G G ℂ) * (U p.2 : Matrix G G ℂ) - F p.1 p.2 • (U (p.1 + p.2) : Matrix G G ℂ))
    let d5 : G × G → ℝ := fun p => nFrobNorm ((V (p.1 + p.2) : Matrix G G ℂ) - (U (p.1 + p.2) : Matrix G G ℂ))
    have hle_pt : ravg (fun p : G × G => ‖lam p.1 p.2 - F p.1 p.2‖ ^ 2) ≤
        ravg (fun p : G × G => ((d1 p + d2 p) + (d3 p + (d4 p + d5 p))) ^ 2) := by
      refine ravg_mono fun p => ?_
      have h0 := hpt p.1 p.2
      have hnn : 0 ≤ (d1 p + d2 p) + (d3 p + (d4 p + d5 p)) := by
        dsimp only [d1, d2, d3, d4, d5]
        linarith [nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) * (V p.2 : Matrix G G ℂ) - lam p.1 p.2 • (V (p.1 + p.2) : Matrix G G ℂ)),
          nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) - (U p.1 : Matrix G G ℂ)),
          nFrobNorm_nonneg ((V p.2 : Matrix G G ℂ) - (U p.2 : Matrix G G ℂ)),
          nFrobNorm_nonneg ((U p.1 : Matrix G G ℂ) * (U p.2 : Matrix G G ℂ) - F p.1 p.2 • (U (p.1 + p.2) : Matrix G G ℂ)),
          nFrobNorm_nonneg ((V (p.1 + p.2) : Matrix G G ℂ) - (U (p.1 + p.2) : Matrix G G ℂ))]
      nlinarith [norm_nonneg (lam p.1 p.2 - F p.1 p.2)]
    have hd1 : ravg (fun p : G × G => d1 p ^ 2) ≤ (6 * q) ^ 2 := by
      calc ravg (fun p : G × G => d1 p ^ 2)
          ≤ ravg (fun _ : G × G => (6 * q) ^ 2) := ravg_mono fun p => by
            have h := hVV_lam p.1 p.2
            rw [Submonoid.coe_mul] at h
            nlinarith [nFrobNorm_nonneg ((V p.1 : Matrix G G ℂ) * (V p.2 : Matrix G G ℂ) - lam p.1 p.2 • (V (p.1 + p.2) : Matrix G G ℂ))]
        _ = (6 * q) ^ 2 := ravg_const _
    have hd2 : ravg (fun p : G × G => d2 p ^ 2) ≤ (3 * q) ^ 2 := by
      rw [ravg_prod]
      have : (fun a : G => ravg (fun _ : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2)) =
          (fun a : G => nFrobNorm ((V a : Matrix G G ℂ) - (U a : Matrix G G ℂ)) ^ 2) := by
        ext a; exact ravg_const _
      rw [this]; exact hVU_sq
    have hd3 : ravg (fun p : G × G => d3 p ^ 2) ≤ (3 * q) ^ 2 := by
      rw [ravg_prod]; dsimp only [d3]; rw [ravg_const]; exact hVU_sq
    have hd4 : ravg (fun p : G × G => d4 p ^ 2) ≤ q ^ 2 := by
      rw [ravg_prod]
      have : ∀ a b : G, d4 (a, b) ^ 2 = ravg (fun x : G => ‖1 - cocycleDefect F x a b‖ ^ 2) := by
        intro a b
        dsimp only [d4]; rw [nFrobNorm_sq]; exact nFrobSq_weightedShift_mul hF a b
      simp_rw [this]; exact hdef
    have hd5 : ravg (fun p : G × G => d5 p ^ 2) ≤ (3 * q) ^ 2 := by
      rw [ravg_prod]
      have hsh : ∀ a : G, ravg (fun b : G => d5 (a, b) ^ 2) =
          ravg (fun c : G => nFrobNorm ((V c : Matrix G G ℂ) - (U c : Matrix G G ℂ)) ^ 2) :=
        fun a => ravg_add_left a (fun c => nFrobNorm ((V c : Matrix G G ℂ) - (U c : Matrix G G ℂ)) ^ 2)
      simp_rw [hsh, ravg_const]; exact hVU_sq
    have h45 := ravg_add_sq_le (fun p => nFrobNorm_nonneg _) (fun p => nFrobNorm_nonneg _) hq0 (by linarith) hd4 hd5
    have h345 := ravg_add_sq_le (fun p => nFrobNorm_nonneg _)
      (fun p => add_nonneg (nFrobNorm_nonneg _) (nFrobNorm_nonneg _)) (by linarith) (by linarith) hd3 h45
    have h12 := ravg_add_sq_le (fun p => nFrobNorm_nonneg _) (fun p => nFrobNorm_nonneg _) (by linarith) (by linarith) hd1 hd2
    have hall := ravg_add_sq_le
      (fun p => add_nonneg (nFrobNorm_nonneg _) (nFrobNorm_nonneg _))
      (fun p => add_nonneg (nFrobNorm_nonneg _) (add_nonneg (nFrobNorm_nonneg _) (nFrobNorm_nonneg _)))
      (by linarith) (by linarith) h12 h345
    refine hle_pt.trans ?_
    linarith [show (6 * q + 3 * q + (3 * q + (q + 3 * q))) ^ 2 = (16 * q) ^ 2 by ring]
  -- Pointwise cocycle defect bound: `‖1 - cocycleDefect lam a b c‖ ≤ 24 q`.
  have hdef_lam : ∀ a b c : G, ‖1 - cocycleDefect lam a b c‖ ≤ 24 * q := by
    intro a b c
    have hdiff_norm : ‖1 - cocycleDefect lam a b c‖ =
        ‖lam a b * lam (a + b) c - lam b c * lam a (b + c)‖ := by
      have h1 : ‖lam a b * lam (a + b) c‖ = 1 := by rw [norm_mul, hlam_norm, hlam_norm, mul_one]
      have hfac : lam a b * lam (a + b) c - lam b c * lam a (b + c) =
          (lam a b * lam (a + b) c) * (1 - cocycleDefect lam a b c) := by
        unfold cocycleDefect
        have ha : lam a b * star (lam a b) = 1 := by rw [mul_star_self_eq_norm_sq, hlam_norm]; simp
        have hb : lam (a + b) c * star (lam (a + b) c) = 1 := by rw [mul_star_self_eq_norm_sq, hlam_norm]; simp
        calc lam a b * lam (a + b) c - lam b c * lam a (b + c)
            = lam a b * lam (a + b) c - lam b c * lam a (b + c) *
                (lam a b * star (lam a b)) * (lam (a + b) c * star (lam (a + b) c)) := by
              rw [ha, hb, mul_one, mul_one]
          _ = (lam a b * lam (a + b) c) *
                (1 - lam b c * lam a (b + c) * star (lam (a + b) c) * star (lam a b)) := by ring
      rw [hfac, norm_mul, h1, one_mul]
    rw [hdiff_norm]
    have heq_nF : ‖lam a b * lam (a + b) c - lam b c * lam a (b + c)‖ =
        nFrobNorm ((lam a b * lam (a + b) c) • (V (a + b + c) : Matrix G G ℂ) -
          (lam b c * lam a (b + c)) • (V (a + b + c) : Matrix G G ℂ)) := by
      rw [← sub_smul, nFrobNorm_smul, nFrobNorm_unitary, mul_one]
    rw [heq_nF]
    let W0 := (lam a b * lam (a + b) c) • (V (a + b + c) : Matrix G G ℂ)
    let W1 := lam a b • ((V (a + b) : Matrix G G ℂ) * (V c : Matrix G G ℂ))
    let W2 := (V a : Matrix G G ℂ) * (V b : Matrix G G ℂ) * (V c : Matrix G G ℂ)
    let W3 := lam b c • ((V a : Matrix G G ℂ) * (V (b + c) : Matrix G G ℂ))
    let W4 := (lam b c * lam a (b + c)) • (V (a + b + c) : Matrix G G ℂ)
    have h01 : nFrobNorm (W0 - W1) ≤ 6 * q := by
      have : W0 - W1 = (-lam a b) • (((V (a + b) * V c : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam (a + b) c • (V ((a + b) + c) : Matrix G G ℂ)) := by
        dsimp only [W0, W1]
        conv_rhs => rw [Submonoid.coe_mul, neg_smul, smul_sub, neg_sub, smul_smul]
      rw [this, nFrobNorm_smul, norm_neg, hlam_norm, one_mul]
      exact hVV_lam (a + b) c
    have h12 : nFrobNorm (W1 - W2) ≤ 6 * q := by
      have : W1 - W2 = (-1 : ℂ) • ((((V a * V b : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam a b • (V (a + b) : Matrix G G ℂ)) * (V c : Matrix G G ℂ)) := by
        dsimp only [W1, W2]; rw [Submonoid.coe_mul]
        generalize (V a : Matrix G G ℂ) = Va
        generalize (V b : Matrix G G ℂ) = Vb
        generalize (V c : Matrix G G ℂ) = Vc
        generalize (V (a + b) : Matrix G G ℂ) = Vab
        simp [Matrix.sub_mul]
      rw [this, nFrobNorm_smul, norm_neg, norm_one, one_mul, nFrobNorm_mul_unitary_right]
      exact hVV_lam a b
    have h23 : nFrobNorm (W2 - W3) ≤ 6 * q := by
      have : W2 - W3 = (V a : Matrix G G ℂ) * (((V b * V c : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam b c • (V (b + c) : Matrix G G ℂ)) := by
        dsimp only [W2, W3]; rw [Submonoid.coe_mul]
        generalize (V a : Matrix G G ℂ) = Va
        generalize (V b : Matrix G G ℂ) = Vb
        generalize (V c : Matrix G G ℂ) = Vc
        generalize (V (b + c) : Matrix G G ℂ) = Vbc
        simp [Matrix.mul_sub, Matrix.mul_assoc]
      rw [this, nFrobNorm_mul_unitary_left]
      exact hVV_lam b c
    have h34 : nFrobNorm (W3 - W4) ≤ 6 * q := by
      have : W3 - W4 = lam b c • (((V a * V (b + c) : Matrix.unitaryGroup G ℂ) : Matrix G G ℂ) -
          lam a (b + c) • (V (a + (b + c)) : Matrix G G ℂ)) := by
        simp [W3, W4, smul_sub, smul_smul, add_assoc]
      rw [this, nFrobNorm_smul, hlam_norm, one_mul]
      exact hVV_lam a (b + c)
    linarith [nFrobNorm_sub_le W0 W1 W4, nFrobNorm_sub_le W1 W2 W4, nFrobNorm_sub_le W2 W3 W4]
  -- Kill the small scalar cocycle defect via `Complex.arg` and averaging.
  let r : G → G → G → ℝ := fun a b c => (cocycleDefect lam a b c).arg
  have hdef_norm : ∀ a b c, ‖cocycleDefect lam a b c‖ = 1 := by
    intro a b c
    simp [cocycleDefect, hlam_norm]
  have hr_bd : ∀ a b c, |r a b c| ≤ 48 * q := by
    intro a b c
    calc |r a b c| ≤ 2 * ‖1 - cocycleDefect lam a b c‖ :=
          abs_arg_le_two_mul_norm_one_sub (hdef_norm a b c)
      _ ≤ 2 * (24 * q) := mul_le_mul_of_nonneg_left (hdef_lam a b c) (by norm_num)
      _ = 48 * q := by ring
  have hR_zero : ∀ a b c t : G,
      r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t) + r a b c = 0 := by
    intro a b c t
    set R := r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t) + r a b c
    have hexp_r : ∀ x y z : G, Complex.exp ((r x y z : ℂ) * Complex.I) = cocycleDefect lam x y z := by
      intro x y z
      have := Complex.norm_mul_exp_arg_mul_I (cocycleDefect lam x y z)
      simpa [r, hdef_norm x y z] using this
    have hR_exp : Complex.exp ((R : ℂ) * Complex.I) = 1 := by
      have h1 : (R : ℂ) * Complex.I =
          (r b c t : ℂ) * Complex.I + -((r (a + b) c t : ℂ) * Complex.I) +
          (r a (b + c) t : ℂ) * Complex.I + -((r a b (c + t) : ℂ) * Complex.I) +
          (r a b c : ℂ) * Complex.I := by
        dsimp only [R]; push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        Complex.exp_neg, Complex.exp_neg, hexp_r, hexp_r, hexp_r, hexp_r, hexp_r]
      have hinv : ∀ z : ℂ, ‖z‖ = 1 → z⁻¹ = star z := by
        intro z hz
        have hmul : z * star z = 1 := by rw [mul_star_self_eq_norm_sq, hz]; simp
        have hne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
        exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])
      rw [hinv _ (hdef_norm _ _ _), hinv _ (hdef_norm _ _ _)]
      have hss : ∀ x y : G, lam x y * star (lam x y) = 1 := by
        intro x y; rw [mul_star_self_eq_norm_sq, hlam_norm]; simp
      simp only [cocycleDefect, star_mul', star_star, add_assoc]
      calc lam c t * lam b (c + t) * star (lam (b + c) t) * star (lam b c) *
            (star (lam c t) * star (lam (a + b) (c + t)) * lam (a + (b + c)) t * lam (a + b) c) *
            (lam (b + c) t * lam a (b + (c + t)) * star (lam (a + (b + c)) t) * star (lam a (b + c))) *
            (star (lam b (c + t)) * star (lam a (b + (c + t))) * lam (a + b) (c + t) * lam a b) *
            (lam b c * lam a (b + c) * star (lam (a + b) c) * star (lam a b))
          = (lam c t * star (lam c t)) * (lam b (c + t) * star (lam b (c + t))) *
            (lam (b + c) t * star (lam (b + c) t)) * (lam b c * star (lam b c)) *
            (lam (a + (b + c)) t * star (lam (a + (b + c)) t)) *
            (lam (a + b) (c + t) * star (lam (a + b) (c + t))) *
            (lam a (b + (c + t)) * star (lam a (b + (c + t)))) *
            (lam a (b + c) * star (lam a (b + c))) *
            (lam a b * star (lam a b)) *
            (lam (a + b) c * star (lam (a + b) c)) := by ring
        _ = 1 := by simp only [hss, mul_one]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hR_exp
    have hRk : R = (k : ℝ) * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simpa using him
    have hR_small : |R| < 2 * Real.pi := by
      have h1 : |R| ≤ |r b c t| + |r (a + b) c t| + |r a (b + c) t| + |r a b (c + t)| + |r a b c| := by
        dsimp only [R]
        have t1 := abs_add_le (r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t)) (r a b c)
        have t2 := abs_sub (r b c t - r (a + b) c t + r a (b + c) t) (r a b (c + t))
        have t3 := abs_add_le (r b c t - r (a + b) c t) (r a (b + c) t)
        have t4 := abs_sub (r b c t) (r (a + b) c t)
        linarith
      have h2 : |R| ≤ 240 * q := by linarith [hr_bd b c t, hr_bd (a + b) c t, hr_bd a (b + c) t, hr_bd a b (c + t), hr_bd a b c]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
        exact_mod_cast this
      rw [hRk, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hR_small
      nlinarith [Real.pi_pos]
    rw [hRk, hk0]; simp
  -- Define `w a b = - E_t r a b t` and `F0 a b = lam a b * exp (- w a b * I)`.
  let w : G → G → ℝ := fun a b => - ravg (fun t : G => r a b t)
  have hw_bd : ∀ a b : G, |w a b| ≤ 48 * q := by
    intro a b
    dsimp only [w]
    rw [abs_neg]
    calc |ravg (fun t : G => r a b t)|
        ≤ ravg (fun t : G => |r a b t|) := by
          rw [abs_le]
          exact ⟨by rw [← ravg_neg]; exact ravg_mono fun t => neg_abs_le _,
                 ravg_mono fun t => le_abs_self _⟩
      _ ≤ ravg (fun _ : G => 48 * q) := ravg_mono fun t => hr_bd a b t
      _ = 48 * q := ravg_const _
  have hw_cobdry : ∀ a b c : G, r a b c = w b c - w (a + b) c + w a (b + c) - w a b := by
    intro a b c
    have havg := ravg_congr (α := G) (fun t => hR_zero a b c t)
    have hshift : ravg (fun t : G => r a b (c + t)) = ravg (fun t : G => r a b t) :=
      ravg_add_left c (fun t => r a b t)
    simp only [ravg_add, ravg_sub, ravg_const] at havg
    dsimp only [w]
    linarith [havg, hshift]
  let F0 : G → G → ℂ := fun a b => lam a b * Complex.exp (-(w a b : ℂ) * Complex.I)
  refine ⟨F0, ?_, ?_, ?_⟩
  · intro a b
    simp only [F0, norm_mul, hlam_norm, one_mul]
    have : -(w a b : ℂ) * Complex.I = (((-w a b : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  · intro a b c
    have hdef1 : cocycleDefect F0 a b c = 1 := by
      have hstar_exp : ∀ x : ℝ, star (Complex.exp (-(x : ℂ) * Complex.I)) = Complex.exp ((x : ℂ) * Complex.I) := by
        intro x
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; simp
      have hexp_r : Complex.exp ((r a b c : ℂ) * Complex.I) = cocycleDefect lam a b c := by
        have := Complex.norm_mul_exp_arg_mul_I (cocycleDefect lam a b c)
        simpa [r, hdef_norm a b c] using this
      simp only [cocycleDefect, F0, star_mul', hstar_exp]
      have hrearr : lam b c * Complex.exp (-(w b c : ℂ) * Complex.I) *
          (lam a (b + c) * Complex.exp (-(w a (b + c) : ℂ) * Complex.I)) *
          (star (lam (a + b) c) * Complex.exp ((w (a + b) c : ℂ) * Complex.I)) *
          (star (lam a b) * Complex.exp ((w a b : ℂ) * Complex.I)) =
          cocycleDefect lam a b c *
          Complex.exp ((-(w b c - w (a + b) c + w a (b + c) - w a b : ℝ) : ℂ) * Complex.I) := by
        unfold cocycleDefect
        have hex : Complex.exp ((-(w b c - w (a + b) c + w a (b + c) - w a b : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-(w b c : ℂ) * Complex.I) * Complex.exp (-(w a (b + c) : ℂ) * Complex.I) *
            Complex.exp ((w (a + b) c : ℂ) * Complex.I) * Complex.exp ((w a b : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hex]; ring
      rw [hrearr, ← hw_cobdry a b c, ← hexp_r, ← Complex.exp_add]
      have : (r a b c : ℂ) * Complex.I + -(r a b c : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    have hunit : ∀ x y, F0 x y * star (F0 x y) = 1 := by
      intro x y
      have hn : ‖F0 x y‖ = 1 := by
        simp only [F0, norm_mul, hlam_norm, one_mul]
        have : -(w x y : ℂ) * Complex.I = (((-w x y : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [mul_star_self_eq_norm_sq, hn]; simp
    calc F0 a b * F0 (a + b) c
        = F0 a b * F0 (a + b) c * 1 := (mul_one _).symm
      _ = F0 a b * F0 (a + b) c * cocycleDefect F0 a b c := by rw [hdef1]
      _ = F0 b c * F0 a (b + c) * (F0 (a + b) c * star (F0 (a + b) c)) *
          (F0 a b * star (F0 a b)) := by unfold cocycleDefect; ring
      _ = F0 b c * F0 a (b + c) := by rw [hunit, hunit, mul_one, mul_one]
  · -- Bound `E_{a,b} ‖F a b - F0 a b‖^2 ≤ (16q + 48q)^2 = (64q)^2`.
    have hpt : ∀ a b : G, ‖F a b - F0 a b‖ ≤ ‖F a b - lam a b‖ + ‖lam a b - F0 a b‖ := by
      intro a b
      have : F a b - F0 a b = (F a b - lam a b) + (lam a b - F0 a b) := by ring
      rw [this]; exact norm_add_le _ _
    have hlam_F0 : ∀ a b : G, ‖lam a b - F0 a b‖ ≤ 48 * q := by
      intro a b
      have hfac : lam a b - F0 a b = lam a b * (1 - Complex.exp (((-w a b : ℝ) : ℂ) * Complex.I)) := by
        simp only [F0]; push_cast; ring
      rw [hfac, norm_mul, hlam_norm, one_mul]
      calc ‖1 - Complex.exp (((-w a b : ℝ) : ℂ) * Complex.I)‖
          ≤ |-w a b| := norm_one_sub_exp_mul_I_le (-w a b)
        _ = |w a b| := abs_neg _
        _ ≤ 48 * q := hw_bd a b
    rw [← ravg_prod (f := fun p : G × G => ‖F p.1 p.2 - F0 p.1 p.2‖ ^ 2)]
    have hle : ravg (fun p : G × G => ‖F p.1 p.2 - F0 p.1 p.2‖ ^ 2) ≤
        ravg (fun p : G × G => (‖F p.1 p.2 - lam p.1 p.2‖ + ‖lam p.1 p.2 - F0 p.1 p.2‖) ^ 2) := by
      refine ravg_mono fun p => ?_
      have := hpt p.1 p.2
      nlinarith [norm_nonneg (F p.1 p.2 - F0 p.1 p.2),
        norm_nonneg (F p.1 p.2 - lam p.1 p.2), norm_nonneg (lam p.1 p.2 - F0 p.1 p.2)]
    refine hle.trans ?_
    have h1 : ravg (fun p : G × G => ‖F p.1 p.2 - lam p.1 p.2‖ ^ 2) ≤ (16 * q) ^ 2 := by
      rw [ravg_prod]
      have : ∀ a b : G, ‖F a b - lam a b‖ ^ 2 = ‖lam a b - F a b‖ ^ 2 := fun a b => by
        rw [norm_sub_rev]
      simp_rw [this]; exact hlam_F
    have h2 : ravg (fun p : G × G => ‖lam p.1 p.2 - F0 p.1 p.2‖ ^ 2) ≤ (48 * q) ^ 2 := by
      calc ravg (fun p : G × G => ‖lam p.1 p.2 - F0 p.1 p.2‖ ^ 2)
          ≤ ravg (fun _ : G × G => (48 * q) ^ 2) := ravg_mono fun p => by
            nlinarith [hlam_F0 p.1 p.2, norm_nonneg (lam p.1 p.2 - F0 p.1 p.2)]
        _ = (48 * q) ^ 2 := ravg_const _
    have hsum := ravg_add_sq_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (by linarith) (by linarith) h1 h2
    linarith [show (16 * q + 48 * q) ^ 2 = (64 * q) ^ 2 by ring]

/- #### Lemma A.3: Structure of Exact Scalar 2-Cocycles on `𝔽 p n` (`p ≠ 2`) -/

/-- Lemma A.3 (Exact scalar 2-cocycles on `𝔽 p n` for odd prime `p`): every phase 2-cocycle `F0`
on `Fin n → ZMod p` has the form `c * ZMod.stdAddChar (B a b) * v (a + b) * star (v a) * star (v b)`. -/
public lemma exact_cocycle_structure {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (F0 : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ)
    (hF0_norm : ∀ a b, ‖F0 a b‖ = 1)
    (hF0_coc : ∀ a b c, F0 a b * F0 (a + b) c = F0 b c * F0 a (b + c)) :
    ∃ (c : ℂ) (v : (Fin n → ZMod p) → ℂ)
      (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      ‖c‖ = 1 ∧ (∀ x, ‖v x‖ = 1) ∧
      ∀ a b, F0 a b = c * ZMod.stdAddChar (B a b) * v (a + b) * star (v a) * star (v b) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hne : ∀ x y, F0 x y ≠ 0 := fun x y h => by
    have := hF0_norm x y; rw [h, norm_zero] at this; norm_num at this
  let c0 : ℂ := F0 0 0
  have hc0_norm : ‖c0‖ = 1 := hF0_norm 0 0
  have hF0_zero_right : ∀ a, F0 a 0 = c0 := by
    intro a
    have h := hF0_coc a 0 0
    rw [add_zero, zero_add] at h
    exact mul_right_cancel₀ (hne a 0) h
  have hF0_zero_left : ∀ b, F0 0 b = c0 := by
    intro b
    have h := hF0_coc 0 0 b
    rw [zero_add, zero_add] at h
    exact mul_right_cancel₀ (hne 0 b) h.symm
  -- Normalize `σ a b = F0 a b * star c0`.
  let σ : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun a b => F0 a b * star c0
  have hσ_norm : ∀ a b, ‖σ a b‖ = 1 := fun a b => by
    simp [σ, hF0_norm, hc0_norm]
  have hσ_ne : ∀ a b, σ a b ≠ 0 := fun a b h => by
    have := hσ_norm a b; rw [h, norm_zero] at this; norm_num at this
  have hσ_zero_r : ∀ a, σ a 0 = 1 := fun a => by
    dsimp only [σ]; rw [hF0_zero_right a, mul_star_self_eq_norm_sq, hc0_norm]; simp
  have hσ_zero_l : ∀ b, σ 0 b = 1 := fun b => by
    dsimp only [σ]; rw [hF0_zero_left b, mul_star_self_eq_norm_sq, hc0_norm]; simp
  have hσ_coc : ∀ a b c, σ a b * σ (a + b) c = σ b c * σ a (b + c) := by
    intro a b c
    have h := hF0_coc a b c
    calc σ a b * σ (a + b) c = (F0 a b * F0 (a + b) c) * (star c0 * star c0) := by
          simp only [σ]; ring
      _ = (F0 b c * F0 a (b + c)) * (star c0 * star c0) := by rw [h]
      _ = σ b c * σ a (b + c) := by simp only [σ]; ring
  -- Commutator `κ a b = σ a b * star (σ b a)` is bi-additive and alternating!
  let κ : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun a b => σ a b * star (σ b a)
  have hσ_unit : ∀ x y, σ x y * star (σ x y) = 1 := fun x y => by
    rw [mul_star_self_eq_norm_sq, hσ_norm]; simp
  have hκ_add_left : ∀ a b c, κ (a + b) c = κ a c * κ b c := by
    intro a b c
    have h1 := hσ_coc a b c
    have h2 := hσ_coc a c b
    have h3 := hσ_coc c a b
    have hprod : (σ a b * σ (a + b) c) * (σ c a * σ (c + a) b) * (σ c b * σ a (c + b)) =
        (σ b c * σ a (b + c)) * (σ a b * σ c (a + b)) * (σ a c * σ (a + c) b) := by
      rw [h1, h3, ← h2]
    rw [add_comm c a, add_comm c b] at hprod
    have hcancel : σ (a + b) c * σ c a * σ c b = σ b c * σ c (a + b) * σ a c := by
      have hne3 : σ a b * σ (a + c) b * σ a (b + c) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hσ_ne _ _) (hσ_ne _ _)) (hσ_ne _ _)
      apply mul_left_cancel₀ hne3
      calc (σ a b * σ (a + c) b * σ a (b + c)) * (σ (a + b) c * σ c a * σ c b)
          = (σ a b * σ (a + b) c) * (σ c a * σ (a + c) b) * (σ c b * σ a (b + c)) := by ring
        _ = (σ b c * σ a (b + c)) * (σ a b * σ c (a + b)) * (σ a c * σ (a + c) b) := hprod
        _ = (σ a b * σ (a + c) b * σ a (b + c)) * (σ b c * σ c (a + b) * σ a c) := by ring
    calc κ (a + b) c = σ (a + b) c * star (σ c (a + b)) *
            (σ c a * star (σ c a)) * (σ c b * star (σ c b)) := by
          rw [hσ_unit, hσ_unit, mul_one, mul_one]
      _ = (σ (a + b) c * σ c a * σ c b) * star (σ c (a + b)) * star (σ c a) * star (σ c b) := by ring
      _ = (σ b c * σ c (a + b) * σ a c) * star (σ c (a + b)) * star (σ c a) * star (σ c b) := by
          rw [hcancel]
      _ = (σ c (a + b) * star (σ c (a + b))) * (σ a c * star (σ c a)) * (σ b c * star (σ c b)) := by ring
      _ = κ a c * κ b c := by rw [hσ_unit, one_mul]
  have hκ_skew : ∀ a b, κ b a = star (κ a b) := fun a b => by
    simp only [κ, star_mul', star_star, mul_comm]
  have hκ_add_right : ∀ a b c, κ a (b + c) = κ a b * κ a c := by
    intro a b c
    rw [← star_star (κ a (b + c)), ← hκ_skew, hκ_add_left, star_mul', ← hκ_skew, ← hκ_skew,
      mul_comm]
  have hκ_zero_l : ∀ b, κ 0 b = 1 := fun b => by simp [κ, hσ_zero_l, hσ_zero_r]
  have hκ_nsmul_l : ∀ (k : ℕ) a b, κ (k • a) b = κ a b ^ k := by
    intro k a b; induction k with
    | zero => simp [hκ_zero_l]
    | succ k ih => rw [succ_nsmul, hκ_add_left, ih, pow_succ]
  have hκ_pow_p : ∀ a b, κ a b ^ p = 1 := by
    intro a b
    rw [← hκ_nsmul_l p a b]
    have hp0 : p • a = 0 := by
      ext i; simp
    rw [hp0, hκ_zero_l]
  -- Extract unique `A a b : ZMod p` with `ZMod.stdAddChar (A a b) = κ a b`.
  have hA_ex : ∀ a b, ∃! t : ZMod p, ZMod.stdAddChar t = κ a b :=
    fun a b => exists_stdAddChar_of_pow_eq_one (hκ_pow_p a b)
  choose A hA _ using hA_ex
  have hA_add_l : ∀ a b c, A (a + b) c = A a c + A b c := fun a b c =>
    stdAddChar_injective (by rw [AddChar.map_add_eq_mul, hA, hA, hA, hκ_add_left])
  have hA_add_r : ∀ a b c, A a (b + c) = A a b + A a c := fun a b c =>
    stdAddChar_injective (by rw [AddChar.map_add_eq_mul, hA, hA, hA, hκ_add_right])
  have hA_skew : ∀ a b, A b a = -A a b := fun a b =>
    stdAddChar_injective (by rw [← star_stdAddChar, hA, hA, hκ_skew])
  have hA_smul_l : ∀ (s : ZMod p) a b, A (s • a) b = s * A a b := by
    intro s a b
    have hnat : ∀ k : ℕ, A (k • a) b = (k : ZMod p) * A a b := by
      intro k; induction k with
      | zero =>
        have hA0 : A 0 b = 0 :=
          stdAddChar_injective (by rw [hA, AddChar.map_zero_eq_one, hκ_zero_l])
        simp [hA0]
      | succ k ih => rw [succ_nsmul, hA_add_l, ih]; push_cast; ring
    have hs : s • a = s.val • a := by
      ext i; simp
    rw [hs, hnat s.val, ZMod.natCast_zmod_val]
  have hA_smul_r : ∀ (s : ZMod p) a b, A a (s • b) = s * A a b := by
    intro s a b
    rw [← neg_neg (A a (s • b)), ← hA_skew, hA_smul_l, hA_skew]; ring
  -- Divide `A` by `2` (valid since `p` is an odd prime!).
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hprime : p.Prime := Fact.out
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hprime.two_le
    exact hp2 (le_antisymm hle hge)
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  let B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun a =>
        { toFun := fun b => inv2 * A a b
          map_add' := fun b c => by rw [hA_add_r, mul_add]
          map_smul' := fun s b => by simp [hA_smul_r]; ring }
      map_add' := fun a b => by ext c; simp [hA_add_l, mul_add]
      map_smul' := fun s a => by ext c; simp [hA_smul_l]; ring }
  -- Form symmetric normalized cocycle `σ1 a b = σ a b * star (ZMod.stdAddChar (B a b))`.
  let σ1 : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ :=
    fun a b => σ a b * star (ZMod.stdAddChar (B a b))
  have hσ1_norm : ∀ a b, ‖σ1 a b‖ = 1 := fun a b => by
    simp [σ1, hσ_norm]
  have hσ1_zero_r : ∀ a, σ1 a 0 = 1 := fun a => by
    simp [σ1, hσ_zero_r]
  have hσ1_coc : ∀ a b c, σ1 a b * σ1 (a + b) c = σ1 b c * σ1 a (b + c) := by
    intro a b c
    have hB : B a b + B (a + b) c = B b c + B a (b + c) := by
      simp only [map_add, LinearMap.add_apply]; ring
    have hchi : star (ZMod.stdAddChar (B a b)) * star (ZMod.stdAddChar (B (a + b) c)) =
        star (ZMod.stdAddChar (B b c)) * star (ZMod.stdAddChar (B a (b + c))) := by
      rw [← star_mul', ← star_mul', ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hB]
    calc σ1 a b * σ1 (a + b) c
        = (σ a b * σ (a + b) c) * (star (ZMod.stdAddChar (B a b)) * star (ZMod.stdAddChar (B (a + b) c))) := by
          simp only [σ1]; ring
      _ = (σ b c * σ a (b + c)) * (star (ZMod.stdAddChar (B b c)) * star (ZMod.stdAddChar (B a (b + c)))) := by
          rw [hσ_coc, hchi]
      _ = σ1 b c * σ1 a (b + c) := by simp only [σ1]; ring
  have hσ1_symm : ∀ a b, σ1 a b = σ1 b a := by
    intro a b
    have hBdiff : B a b - B b a = A a b := by
      change inv2 * A a b - inv2 * A b a = A a b
      rw [hA_skew a b]
      have : inv2 * A a b - inv2 * -A a b = (2 : ZMod p) * inv2 * A a b := by ring
      rw [this, mul_inv_cancel₀ h2_ne, one_mul]
    have hchi_eq : ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B b a)) = κ a b := by
      rw [star_stdAddChar, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, hBdiff, hA]
    have hch1 : ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b)) = 1 := by
      rw [mul_star_self_eq_norm_sq, norm_stdAddChar]; simp
    calc σ1 a b = σ a b * star (ZMod.stdAddChar (B a b)) * (σ b a * star (σ b a)) := by
          rw [hσ_unit, mul_one]
      _ = κ a b * σ b a * star (ZMod.stdAddChar (B a b)) := by dsimp only [κ]; ring
      _ = (ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B b a))) * σ b a *
          star (ZMod.stdAddChar (B a b)) := by rw [hchi_eq]
      _ = (ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b))) *
          (σ b a * star (ZMod.stdAddChar (B b a))) := by ring
      _ = σ1 b a := by rw [hch1, one_mul]
  -- Split symmetric normalized cocycle `σ1` along standard basis vectors `e_i = Pi.single i 1`.
  let e : Fin n → (Fin n → ZMod p) := fun i => Pi.single i (1 : ZMod p)
  have h1d : ∀ i : Fin n, ∃ f : ZMod p → ℂ, (∀ s, ‖f s‖ = 1) ∧
      ∀ s t : ZMod p, f (s + t) = f s * f t * σ1 (s • e i) (t • e i) := by
    intro i
    let P : ℕ → ℂ := Nat.rec 1 (fun k acc => acc * σ1 ((k : ZMod p) • e i) (e i))
    have hP_norm : ∀ k, ‖P k‖ = 1 := by
      intro k; induction k with
      | zero => simp [P]
      | succ k ih => simp [P, ih, hσ1_norm]
    let z : ℂ := P p
    have hz_norm : ‖z‖ = 1 := hP_norm p
    let u : ℂ := Complex.exp (-(z.arg / (p : ℝ) : ℝ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := by
      have : -(z.arg / (p : ℝ) : ℝ) * Complex.I = (((-(z.arg / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      dsimp only [u]; rw [this, Complex.norm_exp_ofReal_mul_I]
    have hu_pow : u ^ p * z = 1 := by
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      have hz_exp : z = Complex.exp ((z.arg : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I z; simpa [hz_norm] using this.symm
      dsimp only [u]
      rw [← Complex.exp_nat_mul]
      conv_lhs => arg 2; rw [hz_exp]
      rw [← Complex.exp_add]
      have h0 : (p : ℂ) * (-(z.arg / (p : ℝ) : ℝ) * Complex.I) + (z.arg : ℂ) * Complex.I = 0 := by
        push_cast; field_simp; ring
      rw [h0, Complex.exp_zero]
    let g : ℕ → ℂ := fun k => u ^ k * P k
    have hg_norm : ∀ k, ‖g k‖ = 1 := fun k => by
      simp [g, norm_pow, hu_norm, hP_norm]
    have hg_add : ∀ a b : ℕ, g (a + b) = g a * g b * σ1 ((a : ZMod p) • e i) ((b : ZMod p) • e i) := by
      intro a b; induction b with
      | zero => simp [g, P, hσ1_zero_r]
      | succ b ih =>
        have hstep : g (a + (b + 1)) = g (a + b) * u * σ1 (((a + b : ℕ) : ZMod p) • e i) (e i) := by
          simp only [g, ← add_assoc, P, pow_succ]; ring
        have hstep_b : g (b + 1) = g b * u * σ1 ((b : ZMod p) • e i) (e i) := by
          simp only [g, P, pow_succ]; ring
        rw [hstep, ih, hstep_b]
        have hcoc := hσ1_coc ((a : ZMod p) • e i) ((b : ZMod p) • e i) (e i)
        have hadd1 : ((a : ZMod p) • e i) + ((b : ZMod p) • e i) = (((a + b : ℕ) : ZMod p) • e i) := by
          rw [← add_smul]; push_cast; rfl
        have hadd2 : ((b : ZMod p) • e i) + (e i) = (((b + 1 : ℕ) : ZMod p) • e i) := by
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        rw [hadd1, hadd2] at hcoc
        calc g a * g b * σ1 ((a : ZMod p) • e i) ((b : ZMod p) • e i) * u *
              σ1 (((a + b : ℕ) : ZMod p) • e i) (e i)
            = g a * g b * u * (σ1 ((a : ZMod p) • e i) ((b : ZMod p) • e i) *
              σ1 (((a + b : ℕ) : ZMod p) • e i) (e i)) := by ring
          _ = g a * g b * u * (σ1 ((b : ZMod p) • e i) (e i) *
              σ1 ((a : ZMod p) • e i) (((b + 1 : ℕ) : ZMod p) • e i)) := by rw [hcoc]
          _ = g a * (g b * u * σ1 ((b : ZMod p) • e i) (e i)) *
              σ1 ((a : ZMod p) • e i) (((b + 1 : ℕ) : ZMod p) • e i) := by ring
    have hg_mod : ∀ k : ℕ, g (k % p) = g k := by
      have hper : ∀ m : ℕ, g (m + p) = g m := by
        intro m
        rw [hg_add, show g p = 1 from hu_pow, ZMod.natCast_self, zero_smul, hσ1_zero_r, mul_one, mul_one]
      intro k
      have hdiv : k = k % p + p * (k / p) := (Nat.mod_add_div k p).symm
      conv_rhs => rw [hdiv]
      induction (k / p) with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
    refine ⟨fun s => g s.val, fun s => hg_norm s.val, fun s t => ?_⟩
    dsimp only
    rw [ZMod.val_add, hg_mod, hg_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  choose fi hfi_norm hfi_add using h1d
  -- Fold along coordinates `0, 1, ..., n-1` to split `σ1` on all of `𝔽 p n`.
  let trunc : ∀ k : ℕ, (Fin n → ZMod p) → (Fin n → ZMod p) :=
    fun k x j => if j.val < k then x j else 0
  have htrunc_add : ∀ k x y, trunc k (x + y) = trunc k x + trunc k y := by
    intro k x y; ext j; simp only [trunc, Pi.add_apply]; split_ifs <;> simp
  have htrunc_zero : ∀ x, trunc 0 x = 0 := fun x => by ext j; simp [trunc]
  have htrunc_n : ∀ x, trunc n x = x := fun x => by ext j; simp [trunc, j.isLt]
  have htrunc_succ : ∀ (k : ℕ) (hk : k < n) (x : Fin n → ZMod p),
      trunc (k + 1) x = trunc k x + x ⟨k, hk⟩ • e ⟨k, hk⟩ := by
    intro k hk x; ext j
    simp only [trunc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
    by_cases hlt : j.val < k
    · have hne : j ≠ ⟨k, hk⟩ := fun h => by subst h; exact lt_irrefl _ hlt
      have hlt1 : j.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hne]
    · by_cases heq : j.val = k
      · have hj : j = ⟨k, hk⟩ := Fin.ext heq
        subst hj; simp
      · have hne : j ≠ ⟨k, hk⟩ := fun h => heq (congr_arg Fin.val h)
        have hlt1 : ¬(j.val < k + 1) := by omega
        simp [hlt, hlt1, hne]
  have h4coc : ∀ X X' Y Y' : Fin n → ZMod p,
      σ1 X Y * σ1 X' Y' * σ1 (X + Y) (X' + Y') =
      σ1 X X' * σ1 Y Y' * σ1 (X + X') (Y + Y') := by
    intro X X' Y Y'
    have h1 := hσ1_coc X Y (X' + Y')
    have h2 := hσ1_coc X X' (Y + Y')
    have h3 := hσ1_coc Y X' Y'
    have h4 := hσ1_coc X' Y Y'
    have h34 : σ1 X' Y' * σ1 Y (X' + Y') = σ1 Y Y' * σ1 X' (Y + Y') := by
      rw [← h3, ← h4, hσ1_symm Y X', add_comm Y X']
    have hsum_eq : Y + (X' + Y') = X' + (Y + Y') := by abel
    calc σ1 X Y * σ1 X' Y' * σ1 (X + Y) (X' + Y')
        = σ1 X' Y' * (σ1 X Y * σ1 (X + Y) (X' + Y')) := by ring
      _ = σ1 X' Y' * (σ1 Y (X' + Y') * σ1 X (Y + (X' + Y'))) := by rw [h1]
      _ = (σ1 X' Y' * σ1 Y (X' + Y')) * σ1 X (X' + (Y + Y')) := by rw [hsum_eq]; ring
      _ = (σ1 Y Y' * σ1 X' (Y + Y')) * σ1 X (X' + (Y + Y')) := by rw [h34]
      _ = σ1 Y Y' * (σ1 X' (Y + Y') * σ1 X (X' + (Y + Y'))) := by ring
      _ = σ1 Y Y' * (σ1 X X' * σ1 (X + X') (Y + Y')) := by rw [← h2]
      _ = σ1 X X' * σ1 Y Y' * σ1 (X + X') (Y + Y') := by ring
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ vk : (Fin n → ZMod p) → ℂ, (∀ x, ‖vk x‖ = 1) ∧
        ∀ x y, vk (x + y) = vk x * vk y * σ1 (trunc k x) (trunc k y) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 1, fun _ => norm_one, fun x y => by simp [htrunc_zero, hσ1_zero_r]⟩
    | succ k ih =>
      intro hk
      obtain ⟨vk, hvk_norm, hvk_add⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k, hk⟩
      let vk1 : (Fin n → ZMod p) → ℂ := fun x => vk x * fi i (x i) * σ1 (trunc k x) (x i • e i)
      refine ⟨vk1, fun x => by simp [vk1, hvk_norm, hfi_norm, hσ1_norm], fun x y => ?_⟩
      dsimp only [vk1]
      rw [hvk_add x y, Pi.add_apply, hfi_add i (x i) (y i), htrunc_add k x y, add_smul,
        htrunc_succ k hk x, htrunc_succ k hk y]
      have h4 := h4coc (trunc k x) (x i • e i) (trunc k y) (y i • e i)
      calc vk x * vk y * σ1 (trunc k x) (trunc k y) *
            (fi i (x i) * fi i (y i) * σ1 (x i • e i) (y i • e i)) *
            σ1 (trunc k x + trunc k y) (x i • e i + y i • e i)
          = vk x * fi i (x i) * (vk y * fi i (y i)) *
            (σ1 (trunc k x) (trunc k y) * σ1 (x i • e i) (y i • e i) *
              σ1 (trunc k x + trunc k y) (x i • e i + y i • e i)) := by ring
        _ = vk x * fi i (x i) * (vk y * fi i (y i)) *
            (σ1 (trunc k x) (x i • e i) * σ1 (trunc k y) (y i • e i) *
              σ1 (trunc k x + x i • e i) (trunc k y + y i • e i)) := by rw [h4]
        _ = vk x * fi i (x i) * σ1 (trunc k x) (x i • e i) *
            (vk y * fi i (y i) * σ1 (trunc k y) (y i • e i)) *
            σ1 (trunc k x + x i • e i) (trunc k y + y i • e i) := by ring
  obtain ⟨v, hv_norm, hv_add⟩ := hind n le_rfl
  refine ⟨c0, v, B, hc0_norm, hv_norm, fun a b => ?_⟩
  have hv_ab : v (a + b) = v a * v b * σ1 a b := by
    simpa [htrunc_n] using hv_add a b
  have hvs : ∀ x, v x * star (v x) = 1 := fun x => by rw [mul_star_self_eq_norm_sq, hv_norm]; simp
  have hcs : c0 * star c0 = 1 := by rw [mul_star_self_eq_norm_sq, hc0_norm]; simp
  have hBs : ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b)) = 1 := by
    rw [mul_star_self_eq_norm_sq, norm_stdAddChar]; simp
  calc F0 a b = F0 a b * (c0 * star c0) * (ZMod.stdAddChar (B a b) * star (ZMod.stdAddChar (B a b))) *
          (v a * star (v a)) * (v b * star (v b)) := by
        rw [hcs, hBs, hvs, hvs]; ring
    _ = c0 * ZMod.stdAddChar (B a b) * (v a * v b * (F0 a b * star c0 * star (ZMod.stdAddChar (B a b)))) *
        star (v a) * star (v b) := by ring
    _ = c0 * ZMod.stdAddChar (B a b) * v (a + b) * star (v a) * star (v b) := by
        rw [← hv_ab]

/- #### Theorem A.1 and Corollary A.4: Near-Equality Stability -/

/-- Theorem A.1 (Near-equality stability in reflected coordinates): for any 1-bounded
`f : 𝔽 p n × 𝔽 p n → ℂ` (odd prime `p ≠ 2`), there exists a global test phase
`s(x, y) = a x * b y * c (x - y) * ZMod.stdAddChar (B x y)` (with `‖a‖ = ‖b‖ = ‖c‖ = 1`)
such that `E_{x,y} ‖f (x, y) - s (x, y)‖² ≤ 32768 * (1 - cubeAvg f)`. -/
public lemma near_equality_stability {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ∃ (a b c : (Fin n → ZMod p) → ℂ)
      (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      (∀ x, ‖a x‖ = 1) ∧ (∀ y, ‖b y‖ = 1) ∧ (∀ d, ‖c d‖ = 1) ∧
      ravg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        ‖f z - a z.1 * b z.2 * c (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2)‖ ^ 2) ≤
      32768 * (1 - cubeAvg f) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set ε : ℝ := 1 - cubeAvg f
  have hε0 : 0 ≤ ε := by
    have hle : cubeAvg f ≤ 1 := by
      unfold cubeAvg
      simp_rw [boxNorm4_eq_boxNorm4']
      calc ravg (fun h => boxNorm4' (multiplicativeDerivative (h, h) f))
          ≤ ravg (fun _ => (1 : ℝ)) := ravg_mono fun h => boxNorm4'_le_one fun z => by
            simp only [multiplicativeDerivative, norm_mul, norm_star]
            exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
        _ = 1 := ravg_const _
    linarith
  by_cases hbig : (1 : ℝ) / 16384 ≤ ε
  · -- Trivial case `ε ≥ 1/16384`: choose constant phase `u0` with `Re E f * star u0 ≥ 0`.
    let μ : ℂ := avg f
    let u0 : ℂ := if μ = 0 then 1 else μ / (‖μ‖ : ℂ)
    have hu0 : ‖u0‖ = 1 := by
      dsimp only [u0]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hre_nn : 0 ≤ (avg (fun z => f z * star u0)).re := by
      have : avg (fun z => f z * star u0) = μ * star u0 := by
        unfold avg μ; dsimp only; rw [← Finset.sum_mul, ← mul_assoc]; rfl
      rw [this]; dsimp only [u0]; split_ifs with h0
      · simp [h0]
      · have hprod : μ * star (μ / (‖μ‖ : ℂ)) = (‖μ‖ : ℂ) := by
          rw [star_div₀, Complex.star_def, Complex.conj_ofReal, mul_div_assoc',
            ← Complex.star_def, mul_star_self_eq_norm_sq, Complex.ofReal_pow, sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
        rw [hprod, Complex.ofReal_re]; exact norm_nonneg _
    refine ⟨fun _ => u0, fun _ => 1, fun _ => 1, 0,
      fun _ => hu0, fun _ => norm_one, fun _ => norm_one, ?_⟩
    have hbd : ravg (fun z => ‖f z - u0 * 1 * 1 * ZMod.stdAddChar ((0 : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) z.1 z.2)‖ ^ 2) ≤ 2 := by
      have h1 : ∀ z, ‖f z - u0 * 1 * 1 * ZMod.stdAddChar ((0 : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) z.1 z.2)‖ ^ 2 =
          ‖f z‖ ^ 2 + 1 - 2 * (f z * star u0).re := by
        intro z
        simp only [LinearMap.zero_apply, AddChar.map_zero_eq_one, mul_one]
        rw [norm_sub_sq (𝕜 := ℂ), hu0, one_pow]
        have hin : RCLike.re (inner ℂ (f z) u0) = (f z * star u0).re := by
          change (u0 * star (f z)).re = (f z * star u0).re
          have hconj : star (f z * star u0) = u0 * star (f z) := by
            rw [star_mul, star_star, mul_comm]
          rw [← hconj, Complex.star_def, Complex.conj_re]
        rw [hin]; ring
      simp_rw [h1, ravg_sub, ravg_add, ravg_const, ravg_const_mul]
      have hf2 : ravg (fun z => ‖f z‖ ^ 2) ≤ 1 :=
        (ravg_mono fun z => by nlinarith [hf z, norm_nonneg (f z)]).trans (ravg_const 1).le
      have havg_re : ravg (fun z => (f z * star u0).re) = (avg (fun z => f z * star u0)).re :=
        (avg_re _).symm
      linarith
    linarith
  · -- Main case `ε < 1/16384`.
    push Not at hbig
    -- Polar decomposition `f z = ‖f z‖ * g z` with `‖g z‖ = 1`.
    let g : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ := fun z =>
      if f z = 0 then 1 else f z / (‖f z‖ : ℂ)
    have hg_norm : ∀ z, ‖g z‖ = 1 := fun z => by
      dsimp only [g]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hfg : ∀ z, f z = (‖f z‖ : ℂ) * g z := fun z => by
      dsimp only [g]; split_ifs with h0
      · simp [h0]
      · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
    -- Relate `cubeAvg f` to the cube product of `m = |f|` and `C = cube(g)`.
    let Ccube : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) →
        (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ :=
      fun X Y a b c =>
        rectProd (multiplicativeDerivative (b, b) g) (X, X + a, Y - b, Y - b - c)
    let mcube : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) →
        (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ :=
      fun X Y a b c =>
        ‖f (X, Y - b)‖ * ‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
        ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖
    have hcube_eq : cubeAvg f =
        ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
          mcube X Y a b c * (Ccube X Y a b c).re))))) := by
      -- Rewrite `cubeAvg f` by shifting `(x0, x1, y0, y1) = (X, X+a, Y-b, Y-b-c)`.
      have hinner : ∀ b : Fin n → ZMod p,
          boxNorm4' (multiplicativeDerivative (b, b) f) =
          ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun c =>
            mcube X Y a b c * (Ccube X Y a b c).re)))) := by
        intro b
        have hre : boxNorm4' (multiplicativeDerivative (b, b) f) =
            (avg (fun w : (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) =>
              rectProd (multiplicativeDerivative (b, b) f) w)).re := rfl
        rw [hre]
        let e : ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) ≃
            ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) :=
          { toFun := fun ⟨X, Y, a, c⟩ => (X, X + a, Y - b, Y - b - c)
            invFun := fun ⟨x0, x1, y0, y1⟩ => (x0, y0 + b, x1 - x0, y0 - y1)
            left_inv := fun ⟨X, Y, a, c⟩ => by
              simp only [Prod.mk.injEq]; exact ⟨trivial, by abel, by abel, by abel⟩
            right_inv := fun ⟨x0, x1, y0, y1⟩ => by
              simp only [Prod.mk.injEq]; exact ⟨trivial, by abel, by abel, by abel⟩ }
        rw [← avg_equiv e, avg_re, ravg_prod]
        refine ravg_congr fun X => ?_
        rw [ravg_prod]
        refine ravg_congr fun Y => ?_
        rw [ravg_prod]
        refine ravg_congr fun a => ravg_congr fun c => ?_
        have hfac : rectProd (multiplicativeDerivative (b, b) f) (e (X, Y, a, c)) =
            (mcube X Y a b c : ℂ) * Ccube X Y a b c := by
          have h1 : Y - b + b = Y := by abel
          have h2 : Y - b - c + b = Y - c := by abel
          have hmd : ∀ z, multiplicativeDerivative (b, b) f z =
              ((‖f z‖ * ‖f (z + (b, b))‖ : ℝ) : ℂ) * multiplicativeDerivative (b, b) g z := by
            intro z
            simp only [multiplicativeDerivative]
            conv_lhs => arg 1; rw [hfg z]
            conv_lhs => arg 2; rw [hfg (z + (b, b))]
            simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
            push_cast; ring
          simp only [e, Equiv.coe_fn_mk, rectProd, Ccube, mcube, hmd, Prod.mk_add_mk, h1, h2,
            star_mul', Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        rw [hfac, Complex.re_ofReal_mul]
      unfold cubeAvg
      simp_rw [boxNorm4_eq_boxNorm4', hinner]
      rw [ravg_comm (f := fun b X => _)]
      refine ravg_congr fun X => ?_
      rw [ravg_comm (f := fun b Y => _)]
      refine ravg_congr fun Y => ?_
      exact ravg_comm (f := fun b a => _)
    have hm_le1 : ∀ X Y a b c, 0 ≤ mcube X Y a b c ∧ mcube X Y a b c ≤ 1 := by
      intro X Y a b c
      dsimp only [mcube]
      constructor
      · positivity
      · exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀
          (mul_le_one₀ (hf _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _))
          (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _))
          (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)
    have hC_re_le1 : ∀ X Y a b c, (Ccube X Y a b c).re ≤ 1 := by
      intro X Y a b c
      have hn : ‖Ccube X Y a b c‖ = 1 := by
        simp [Ccube, rectProd, multiplicativeDerivative, hg_norm]
      exact (Complex.re_le_norm _).trans hn.le
    have h1m_le_eps : ravg (fun z => 1 - ‖f z‖) ≤ ε := by
      have hm_le_f : ∀ X Y a b c, mcube X Y a b c ≤ ‖f (X, Y - b)‖ := by
        intro X Y a b c
        dsimp only [mcube]
        have h7 : ‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
            ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖ ≤ 1 :=
          mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀
            (hf _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _))
            (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)
        calc ‖f (X, Y - b)‖ * ‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
              ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖
            = ‖f (X, Y - b)‖ * (‖f (X + b, Y)‖ * ‖f (X + a, Y - b - c)‖ * ‖f (X + a + b, Y - c)‖ *
              ‖f (X + a, Y - b)‖ * ‖f (X + a + b, Y)‖ * ‖f (X, Y - b - c)‖ * ‖f (X + b, Y - c)‖) := by ring
          _ ≤ ‖f (X, Y - b)‖ * 1 := mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
          _ = ‖f (X, Y - b)‖ := mul_one _
      have havg_f : ravg (fun z => ‖f z‖) =
          ravg (fun X : Fin n → ZMod p => ravg (fun Y : Fin n → ZMod p =>
            ravg (fun _ : Fin n → ZMod p => ravg (fun b : Fin n → ZMod p =>
              ravg (fun _ : Fin n → ZMod p => ‖f (X, Y - b)‖))))) := by
        rw [ravg_prod]
        refine ravg_congr fun X => ?_
        have h1 : ∀ Y b : Fin n → ZMod p, ravg (fun _ : Fin n → ZMod p => ‖f (X, Y - b)‖) = ‖f (X, Y - b)‖ :=
          fun Y b => ravg_const _
        simp_rw [h1, ravg_const]
        rw [ravg_comm]
        have hsh : ∀ b : Fin n → ZMod p, ravg (fun Y => ‖f (X, Y - b)‖) = ravg (fun Y => ‖f (X, Y)‖) := by
          intro b
          have := ravg_add_right (-b) (fun Y => ‖f (X, Y)‖)
          simpa [sub_eq_add_neg] using this
        simp_rw [hsh, ravg_const]
      have hcube_le_m : cubeAvg f ≤
          ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))) := by
        rw [hcube_eq]
        refine ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => ?_
        calc mcube X Y a b c * (Ccube X Y a b c).re
            ≤ mcube X Y a b c * 1 := mul_le_mul_of_nonneg_left (hC_re_le1 X Y a b c) (hm_le1 X Y a b c).1
          _ = mcube X Y a b c := mul_one _
      have hm_le_avg : ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))) ≤
          ravg (fun z => ‖f z‖) := by
        rw [havg_f]
        exact ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => hm_le_f X Y a b c
      rw [ravg_sub, ravg_const]
      linarith
    have h1C_le_2eps :
        ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
          ‖1 - Ccube X Y a b c‖ ^ 2))))) ≤ 4 * ε := by
      have hpt : ∀ X Y a b c, ‖1 - Ccube X Y a b c‖ ^ 2 ≤
          2 * ((1 - mcube X Y a b c * (Ccube X Y a b c).re) + (1 - mcube X Y a b c)) := by
        intro X Y a b c
        have hn : ‖Ccube X Y a b c‖ = 1 := by
          simp [Ccube, rectProd, multiplicativeDerivative, hg_norm]
        have hsq : ‖1 - Ccube X Y a b c‖ ^ 2 = 2 * (1 - (Ccube X Y a b c).re) := by
          rw [norm_sub_sq (𝕜 := ℂ), norm_one, hn, one_pow]
          have hin : RCLike.re (inner ℂ (1 : ℂ) (Ccube X Y a b c)) = (Ccube X Y a b c).re := by
            simp [inner]
          rw [hin]; ring
        rw [hsq]
        have hC_ge : -1 ≤ (Ccube X Y a b c).re := by
          have := neg_abs_le (Ccube X Y a b c).re
          have habs : |(Ccube X Y a b c).re| ≤ 1 :=
            (Complex.abs_re_le_norm _).trans hn.le
          linarith
        nlinarith [(hm_le1 X Y a b c).1, (hm_le1 X Y a b c).2, hC_re_le1 X Y a b c]
      calc ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
              ‖1 - Ccube X Y a b c‖ ^ 2)))))
          ≤ ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c =>
              2 * ((1 - mcube X Y a b c * (Ccube X Y a b c).re) + (1 - mcube X Y a b c))))))) :=
            ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => hpt X Y a b c
        _ = 2 * ((1 - cubeAvg f) +
            (1 - ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))))) := by
            simp only [ravg_const_mul, ravg_add, ravg_sub, ravg_const, ← hcube_eq]
        _ ≤ 4 * ε := by
            have hle : cubeAvg f ≤ ravg (fun X => ravg (fun Y => ravg (fun a => ravg (fun b => ravg (fun c => mcube X Y a b c))))) := by
              rw [hcube_eq]
              refine ravg_mono fun X => ravg_mono fun Y => ravg_mono fun a => ravg_mono fun b => ravg_mono fun c => ?_
              have := mul_le_mul_of_nonneg_left (hC_re_le1 X Y a b c) (hm_le1 X Y a b c).1
              linarith
            linarith
    -- Pick `(X, Y)` where the `(a, b, c)` defect average is `≤ 4 * ε`.
    have hXY_ex : ∃ XY : (Fin n → ZMod p) × (Fin n → ZMod p),
        ravg (fun a => ravg (fun b => ravg (fun c => ‖1 - Ccube XY.1 XY.2 a b c‖ ^ 2))) ≤ 4 * ε := by
      obtain ⟨XY, hXY⟩ := exists_le_ravg (fun XY : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        ravg (fun a => ravg (fun b => ravg (fun c => ‖1 - Ccube XY.1 XY.2 a b c‖ ^ 2))))
      rw [ravg_prod] at hXY
      exact ⟨XY, hXY.trans h1C_le_2eps⟩
    obtain ⟨⟨X, Y⟩, hXY⟩ := hXY_ex
    -- Define rectangle phase `F a b = g(X+a, Y-b) g(X, Y) star g(X+a, Y) star g(X, Y-b)`.
    let F : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun a b =>
      g (X + a, Y - b) * g (X, Y) * star (g (X + a, Y)) * star (g (X, Y - b))
    have hF_norm : ∀ a b, ‖F a b‖ = 1 := fun a b => by
      simp [F, hg_norm]
    have hdef_eq : ∀ a b c, cocycleDefect F a b c = Ccube X Y a b c := by
      intro a b c
      have hgu : ∀ z, g z * star (g z) = 1 := fun z => by rw [mul_star_self_eq_norm_sq, hg_norm]; simp
      simp only [cocycleDefect, F, Ccube, rectProd, multiplicativeDerivative, Prod.mk_add_mk,
        star_mul', star_star]
      have h1 : Y - b + b = Y := by abel
      have h2 : Y - b - c + b = Y - c := by abel
      have h3 : Y - (b + c) = Y - b - c := by abel
      rw [h1, h2, h3, ← add_assoc X a b]
      calc g (X + b, Y - c) * g (X, Y) * star (g (X + b, Y)) * star (g (X, Y - c)) *
            (g (X + a, Y - b - c) * g (X, Y) * star (g (X + a, Y)) * star (g (X, Y - b - c))) *
            (star (g (X + a + b, Y - c)) * star (g (X, Y)) * g (X + a + b, Y) * g (X, Y - c)) *
            (star (g (X + a, Y - b)) * star (g (X, Y)) * g (X + a, Y) * g (X, Y - b))
          = (g (X, Y) * star (g (X, Y))) * (g (X, Y) * star (g (X, Y))) *
            (g (X, Y - c) * star (g (X, Y - c))) * (g (X + a, Y) * star (g (X + a, Y))) *
            (g (X, Y - b) * star (g (X + b, Y)) * (star (g (X, Y - b - c)) * g (X + b, Y - c)) *
            (star (g (X + a, Y - b)) * g (X + a + b, Y)) *
            (g (X + a, Y - b - c) * star (g (X + a + b, Y - c)))) := by ring
        _ = g (X, Y - b) * star (g (X + b, Y)) * (star (g (X, Y - b - c)) * g (X + b, Y - c)) *
            (star (g (X + a, Y - b)) * g (X + a + b, Y)) *
            (g (X + a, Y - b - c) * star (g (X + a + b, Y - c))) := by
              simp only [hgu, one_mul]
    -- Apply Lemma A.2 with `q = √(4 * ε) < 1/64`!
    set q : ℝ := Real.sqrt (4 * ε)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq_sq : q ^ 2 = 4 * ε := Real.sq_sqrt (by linarith)
    have hq_le : q ≤ 1 / 64 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 64)]
      apply Real.sqrt_le_sqrt
      linarith
    have hdef_F : ravg (fun a => ravg (fun b => ravg (fun x => ‖1 - cocycleDefect F x a b‖ ^ 2))) ≤ q ^ 2 := by
      rw [hq_sq]
      -- Permute `(a, b, x)` to `(x, a, b)` using `ravg_comm`.
      have hperm : ravg (fun a => ravg (fun b => ravg (fun x => ‖1 - cocycleDefect F x a b‖ ^ 2))) =
          ravg (fun x => ravg (fun a => ravg (fun b => ‖1 - Ccube X Y x a b‖ ^ 2))) := by
        simp_rw [hdef_eq]
        calc ravg (fun a => ravg (fun b => ravg (fun x => ‖1 - Ccube X Y x a b‖ ^ 2)))
            = ravg (fun a => ravg (fun x => ravg (fun b => ‖1 - Ccube X Y x a b‖ ^ 2))) :=
              ravg_congr fun a => ravg_comm _
          _ = ravg (fun x => ravg (fun a => ravg (fun b => ‖1 - Ccube X Y x a b‖ ^ 2))) :=
              ravg_comm _
      rw [hperm]; exact hXY
    obtain ⟨F0, hF0_norm, hF0_coc, hF_F0⟩ := cocycle_correction F hF_norm hq0 hq_le hdef_F
    -- Apply Lemma A.3 to `F0`.
    obtain ⟨c0, v0, B0, hc0_norm, hv0_norm, hF0_form⟩ := exact_cocycle_structure hp2 F0 hF0_norm hF0_coc
    -- Reconstruct the global reflected test phase `s(x, y)`.
    let a_fn : (Fin n → ZMod p) → ℂ := fun x =>
      c0 * g (x, Y) * star (g (X, Y)) * star (v0 (x - X)) *
      ZMod.stdAddChar (B0 x Y - B0 X Y)
    let b_fn : (Fin n → ZMod p) → ℂ := fun y =>
      g (X, y) * star (v0 (Y - y)) * ZMod.stdAddChar (B0 X y)
    let c_fn : (Fin n → ZMod p) → ℂ := fun d => v0 (d + (Y - X))
    let B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := -B0
    have ha_norm : ∀ x, ‖a_fn x‖ = 1 := fun x => by
      simp [a_fn, hc0_norm, hg_norm, hv0_norm]
    have hb_norm : ∀ y, ‖b_fn y‖ = 1 := fun y => by
      simp [b_fn, hg_norm, hv0_norm]
    have hc_norm : ∀ d, ‖c_fn d‖ = 1 := fun d => hv0_norm _
    refine ⟨a_fn, b_fn, c_fn, B, ha_norm, hb_norm, hc_norm, ?_⟩
    let s : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ :=
      fun z => a_fn z.1 * b_fn z.2 * c_fn (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2)
    have hs_norm : ∀ z, ‖s z‖ = 1 := fun z => by
      simp [s, ha_norm, hb_norm, hc_norm]
    have hgs_eq : ∀ a b : Fin n → ZMod p,
        ‖g (X + a, Y - b) - s (X + a, Y - b)‖ = ‖F a b - F0 a b‖ := by
      intro a b
      have hs_val : s (X + a, Y - b) =
          F0 a b * g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) := by
        simp only [s, a_fn, b_fn, c_fn, B, hF0_form a b, LinearMap.neg_apply]
        have h1 : X + a - X = a := by abel
        have h2 : Y - (Y - b) = b := by abel
        have h3 : (X + a) - (Y - b) + (Y - X) = a + b := by abel
        rw [h1, h2, h3]
        have hB_id : B0 a b = (B0 (X + a) Y - B0 X Y) + B0 X (Y - b) + -B0 (X + a) (Y - b) := by
          simp only [map_add, map_sub, LinearMap.add_apply]; ring
        have hchi : ZMod.stdAddChar (B0 a b) =
            ZMod.stdAddChar (B0 (X + a) Y - B0 X Y) * ZMod.stdAddChar (B0 X (Y - b)) *
            ZMod.stdAddChar (-B0 (X + a) (Y - b)) := by
          rw [hB_id, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        rw [hchi]; ring
      have hgu : ∀ z, g z * star (g z) = 1 := fun z => by rw [mul_star_self_eq_norm_sq, hg_norm]; simp
      have hfac : g (X + a, Y - b) - s (X + a, Y - b) =
          (g (X + a, Y) * g (X, Y - b) * star (g (X, Y))) * (F a b - F0 a b) := by
        rw [hs_val]; dsimp only [F]
        calc g (X + a, Y - b) - F0 a b * g (X + a, Y) * g (X, Y - b) * star (g (X, Y))
            = g (X + a, Y - b) * (g (X, Y) * star (g (X, Y))) *
                (g (X + a, Y) * star (g (X + a, Y))) * (g (X, Y - b) * star (g (X, Y - b))) -
              F0 a b * g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) := by
                rw [hgu, hgu, hgu]; ring
          _ = _ := by ring
      rw [hfac, norm_mul]
      have hunit : ‖g (X + a, Y) * g (X, Y - b) * star (g (X, Y))‖ = 1 := by
        simp [hg_norm]
      rw [hunit, one_mul]
    have hgs_L2 : ravg (fun z => ‖g z - s z‖ ^ 2) ≤ (64 * q) ^ 2 := by
      let e : ((Fin n → ZMod p) × (Fin n → ZMod p)) ≃ ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
        { toFun := fun ⟨a, b⟩ => (X + a, Y - b)
          invFun := fun ⟨x, y⟩ => (x - X, Y - y)
          left_inv := fun ⟨a, b⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩
          right_inv := fun ⟨x, y⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩ }
      rw [← ravg_equiv e, ravg_prod]
      have : ∀ a b, ‖g (e (a, b)) - s (e (a, b))‖ ^ 2 = ‖F a b - F0 a b‖ ^ 2 := fun a b => by
        simp only [e, Equiv.coe_fn_mk]; rw [hgs_eq]
      simp_rw [this]; exact hF_F0
    -- Pass from `‖g - s‖_2²` to `‖f - s‖_2²` using `E |f - g| = E (1 - |f|) ≤ ε`.
    have hfg_dist : ∀ z, ‖f z - g z‖ = 1 - ‖f z‖ := by
      intro z
      have : f z - g z = (((‖f z‖ - 1 : ℝ) : ℂ)) * g z := by
        conv_lhs => rw [hfg z]
        push_cast; ring
      rw [this, norm_mul, hg_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [hf z])]
      ring
    have hre_gs : 1 - (1 / 2 : ℝ) * (64 * q) ^ 2 ≤ ravg (fun z => (g z * star (s z)).re) := by
      have hexp : ∀ z, ‖g z - s z‖ ^ 2 = 2 - 2 * (g z * star (s z)).re := by
        intro z
        rw [norm_sub_sq (𝕜 := ℂ), hg_norm, hs_norm, one_pow]
        have hin : RCLike.re (inner ℂ (g z) (s z)) = (g z * star (s z)).re := by
          change (s z * star (g z)).re = (g z * star (s z)).re
          have hconj : star (g z * star (s z)) = s z * star (g z) := by
            rw [star_mul, star_star, mul_comm]
          rw [← hconj, Complex.star_def, Complex.conj_re]
        rw [hin]; ring
      simp_rw [hexp, ravg_sub, ravg_const, ravg_const_mul] at hgs_L2
      linarith
    have hre_fs : 1 - 16384 * ε ≤ ravg (fun z => (f z * star (s z)).re) := by
      have hdiff : ravg (fun z => (g z * star (s z)).re) - ravg (fun z => (f z * star (s z)).re) ≤ ε := by
        rw [← ravg_sub]
        calc ravg (fun z => (g z * star (s z)).re - (f z * star (s z)).re)
            ≤ ravg (fun z => 1 - ‖f z‖) := ravg_mono fun z => by
              rw [← Complex.sub_re, ← sub_mul]
              calc ((g z - f z) * star (s z)).re ≤ ‖(g z - f z) * star (s z)‖ := Complex.re_le_norm _
                _ = ‖f z - g z‖ * ‖s z‖ := by rw [norm_mul, norm_star, norm_sub_rev]
                _ = 1 - ‖f z‖ := by rw [hfg_dist, hs_norm, mul_one]
          _ ≤ ε := h1m_le_eps
      linarith [hq_sq]
    have hfs_L2 : ravg (fun z => ‖f z - s z‖ ^ 2) ≤ 2 * (1 - ravg (fun z => (f z * star (s z)).re)) := by
      have hexp : ∀ z, ‖f z - s z‖ ^ 2 = ‖f z‖ ^ 2 + 1 - 2 * (f z * star (s z)).re := by
        intro z
        rw [norm_sub_sq (𝕜 := ℂ), hs_norm, one_pow]
        have hin : RCLike.re (inner ℂ (f z) (s z)) = (f z * star (s z)).re := by
          change (s z * star (f z)).re = (f z * star (s z)).re
          have hconj : star (f z * star (s z)) = s z * star (f z) := by
            rw [star_mul, star_star, mul_comm]
          rw [← hconj, Complex.star_def, Complex.conj_re]
        rw [hin]; ring
      simp_rw [hexp, ravg_sub, ravg_add, ravg_const, ravg_const_mul]
      have hf2 : ravg (fun z => ‖f z‖ ^ 2) ≤ 1 :=
        (ravg_mono fun z => by nlinarith [hf z, norm_nonneg (f z)]).trans (ravg_const 1).le
      linarith
    linarith

/-- Corollary A.4 (Near-equality stability restricted to a product of cosets `C = (a0 + H) × (b0 + H)`):
given a subspace `H ≤ 𝔽 p n` and 1-bounded `g : H × H → ℂ` representing a function on `C`,
there exists a GLOBAL test phase `s(a, b) = u a * v b * w (a - b) * ZMod.stdAddChar (B a b)`
on `𝔽 p n × 𝔽 p n` whose restriction to `(a0 + H) × (b0 + H)` approximates `g` with squared `L²` error
at most `32768 * (1 - cubeAvg g)`. -/
public lemma near_equality_coset_prod {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (H : Submodule (ZMod p) (Fin n → ZMod p)) [Fintype ↥H]
    (a0 b0 : Fin n → ZMod p)
    (g : ↥H × ↥H → ℂ) (hg : ∀ z, ‖g z‖ ≤ 1) :
    ∃ (u v w : (Fin n → ZMod p) → ℂ)
      (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ (∀ d, ‖w d‖ = 1) ∧
      ravg (fun z : ↥H × ↥H =>
        ‖g z - u (a0 + z.1.1) * v (b0 + z.2.1) * w ((a0 + z.1.1) - (b0 + z.2.1)) *
          ZMod.stdAddChar (B (a0 + z.1.1) (b0 + z.2.1))‖ ^ 2) ≤
      32768 * (1 - cubeAvg g) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let d := Module.finrank (ZMod p) H
  let eH : (Fin d → ZMod p) ≃ₗ[ZMod p] ↥H := (Module.finBasis (ZMod p) H).equivFun.symm
  -- Pull `g` back to `(Fin d → ZMod p) × (Fin d → ZMod p)`.
  let g' : (Fin d → ZMod p) × (Fin d → ZMod p) → ℂ := fun z => g (eH z.1, eH z.2)
  have hcube_eq : cubeAvg g' = cubeAvg g := by
    unfold cubeAvg
    simp_rw [boxNorm4_eq_boxNorm4']
    rw [← ravg_equiv eH.toEquiv]
    refine ravg_congr fun h => ?_
    unfold boxNorm4'
    let e4 : ((Fin d → ZMod p) × (Fin d → ZMod p) × (Fin d → ZMod p) × (Fin d → ZMod p)) ≃
        (↥H × ↥H × ↥H × ↥H) :=
      Equiv.prodCongr eH.toEquiv (Equiv.prodCongr eH.toEquiv (Equiv.prodCongr eH.toEquiv eH.toEquiv))
    rw [← avg_equiv e4]
    congr 1; refine avg_congr fun ⟨x0, x1, y0, y1⟩ => ?_
    simp [e4, multiplicativeDerivative, g', map_add]
  obtain ⟨aH, bH, cH, BH, haH, hbH, hcH, hbound⟩ :=
    near_equality_stability hp2 g' (fun z => hg (eH z.1, eH z.2))
  -- Extend `BH` to a global bilinear form on `𝔽 p n` via a complement `Q` of `H`.
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl H
  let π : (Fin n → ZMod p) →ₗ[ZMod p] ↥H := H.projectionOnto Q hQ
  have hπ_mem : ∀ x : ↥H, π x.1 = x := H.projectionOnto_apply_left hQ
  let B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun x =>
        { toFun := fun y => BH (eH.symm (π x)) (eH.symm (π y))
          map_add' := fun y1 y2 => by simp [map_add]
          map_smul' := fun s y => by simp [map_smul] }
      map_add' := fun x1 x2 => by ext y; simp [map_add]
      map_smul' := fun s x => by ext y; simp [map_smul] }
  let u : (Fin n → ZMod p) → ℂ := fun x =>
    if hx : x - a0 ∈ H then
      aH (eH.symm ⟨x - a0, hx⟩) * ZMod.stdAddChar (-B x b0 + B a0 b0)
    else 1
  let v : (Fin n → ZMod p) → ℂ := fun y =>
    if hy : y - b0 ∈ H then
      bH (eH.symm ⟨y - b0, hy⟩) * ZMod.stdAddChar (-B a0 y)
    else 1
  let w : (Fin n → ZMod p) → ℂ := fun d_vec =>
    if hd : d_vec - (a0 - b0) ∈ H then
      cH (eH.symm ⟨d_vec - (a0 - b0), hd⟩)
    else 1
  have hu_norm : ∀ x, ‖u x‖ = 1 := fun x => by
    dsimp only [u]; split_ifs
    · simp [haH]
    · exact norm_one
  have hv_norm : ∀ y, ‖v y‖ = 1 := fun y => by
    dsimp only [v]; split_ifs
    · simp [hbH]
    · exact norm_one
  have hw_norm : ∀ d_vec, ‖w d_vec‖ = 1 := fun d_vec => by
    dsimp only [w]; split_ifs
    · exact hcH _
    · exact norm_one
  refine ⟨u, v, w, B, hu_norm, hv_norm, hw_norm, ?_⟩
  let e2 : ((Fin d → ZMod p) × (Fin d → ZMod p)) ≃ (↥H × ↥H) :=
    Equiv.prodCongr eH.toEquiv eH.toEquiv
  rw [← hcube_eq, ← ravg_equiv e2]
  refine (le_of_eq ?_).trans hbound
  refine ravg_congr fun ⟨x, y⟩ => ?_
  have hxH : (a0 + (eH x).1) - a0 = (eH x).1 := by abel
  have hyH : (b0 + (eH y).1) - b0 = (eH y).1 := by abel
  have hdH : ((a0 + (eH x).1) - (b0 + (eH y).1)) - (a0 - b0) = (eH (x - y)).1 := by
    rw [map_sub]; simp only [Submodule.coe_sub]; abel
  have hu_val : u (a0 + (eH x).1) = aH x * ZMod.stdAddChar (-B (a0 + (eH x).1) b0 + B a0 b0) := by
    have hmem : (a0 + (eH x).1) - a0 ∈ H := by rw [hxH]; exact (eH x).2
    simp only [u, dif_pos hmem]
    congr 2; apply eH.injective; rw [eH.apply_symm_apply]; exact Subtype.ext hxH
  have hv_val : v (b0 + (eH y).1) = bH y * ZMod.stdAddChar (-B a0 (b0 + (eH y).1)) := by
    have hmem : (b0 + (eH y).1) - b0 ∈ H := by rw [hyH]; exact (eH y).2
    simp only [v, dif_pos hmem]
    congr 2; apply eH.injective; rw [eH.apply_symm_apply]; exact Subtype.ext hyH
  have hw_val : w ((a0 + (eH x).1) - (b0 + (eH y).1)) = cH (x - y) := by
    have hmem : ((a0 + (eH x).1) - (b0 + (eH y).1)) - (a0 - b0) ∈ H := by
      rw [hdH]; exact (eH (x - y)).2
    simp only [w, dif_pos hmem]
    congr 1; apply eH.injective; rw [eH.apply_symm_apply]; exact Subtype.ext hdH
  have hB_val : (-B (a0 + (eH x).1) b0 + B a0 b0) + (-B a0 (b0 + (eH y).1)) +
      B (a0 + (eH x).1) (b0 + (eH y).1) = BH x y := by
    have hBxy : B (eH x).1 (eH y).1 = BH x y := by
      simp [B, hπ_mem]
    rw [← hBxy]
    simp only [map_add, LinearMap.add_apply]; ring
  have hchi : ZMod.stdAddChar (-B (a0 + (eH x).1) b0 + B a0 b0) *
      ZMod.stdAddChar (-B a0 (b0 + (eH y).1)) *
      ZMod.stdAddChar (B (a0 + (eH x).1) (b0 + (eH y).1)) = ZMod.stdAddChar (BH x y) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hB_val]
  simp only [e2, Equiv.prodCongr_apply, Prod.map_apply, LinearEquiv.coe_toEquiv, g']
  rw [hu_val, hv_val, hw_val]
  have hprod : aH x * ZMod.stdAddChar (-B (a0 + (eH x).1) b0 + B a0 b0) *
      (bH y * ZMod.stdAddChar (-B a0 (b0 + (eH y).1))) * cH (x - y) *
      ZMod.stdAddChar (B (a0 + (eH x).1) (b0 + (eH y).1)) =
      aH x * bH y * cH (x - y) * ZMod.stdAddChar (BH x y) := by
    rw [← hchi]; ring
  rw [hprod]

end NearEqualityStability

end Green55

namespace OMA.R_Green55_green_55_R2

open Green55

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∃ C_δ : ℝ, 0 < C_δ ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n)
        (f : (𝔽 p n) × (𝔽 p n) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1)
        (_hcube : Green55.cubeAvg f ≥ δ),
        ∃ (a b c : 𝔽 p n → ℂ)
          (B : 𝔽 p n →ₗ[ZMod p] (𝔽 p n) →ₗ[ZMod p] ZMod p),
          (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖c x‖ ≤ 1) ∧
          C_δ ≤ ‖Green55.avg (fun z : (𝔽 p n) × (𝔽 p n) =>
            f z * star (a z.1 * b z.2 * c (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2)))‖

def H2 : Prop := ∀ (p n : ℕ) [Fact p.Prime], Fintype.card (𝔽 p n) = p ^ n

lemma green_55_assembly (hfix : H1) (hcardφ : H2) : type_of% @Green55.green_55 := by
  classical
  intro p _ hp
  refine ⟨fun δ => if h : 0 < δ ∧ δ ≤ 1 then (hfix p hp δ h.1 h.2).choose else 1, ?_, ?_⟩
  · intro δ hδ
    dsimp only
    by_cases h1 : δ ≤ 1
    · rw [dif_pos ⟨hδ, h1⟩]
      exact (hfix p hp δ hδ h1).choose_spec.1
    · rw [dif_neg (fun h => h1 h.2)]; exact zero_lt_one
  · intro δ hδ n hn f hf hδ_le h_bound
    have hcard : Fintype.card (Fin n → ZMod p) = p ^ n := hcardφ p n
    have hcube : cubeAvg f ≥ δ := by
      have heq : cubeAvg f =
          (1 / (p ^ n : ℝ)) *
            ∑ h : Fin n → ZMod p, boxNorm4 (multiplicativeDerivative (h, h) f) := by
        unfold cubeAvg ravg
        rw [hcard, one_div]; push_cast; rfl
      rw [heq]; exact h_bound
    obtain ⟨a, b, c, B, ha, hb, hc, hcorr⟩ :=
      (hfix p hp δ hδ hδ_le).choose_spec.2 n hn f hf hcube
    refine ⟨a, b, c, B, ha, hb, hc, ?_⟩
    dsimp only
    rw [dif_pos ⟨hδ, hδ_le⟩]
    have heq_avg :
        (1 / ((p ^ (2 * n) : ℝ) : ℂ)) * ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
          f (x, y) * star (a x * b y * c (x - y) * ZMod.stdAddChar (B x y)) =
        avg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
          f z * star (a z.1 * b z.2 * c (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2))) := by
      unfold avg
      rw [Fintype.card_prod, hcard, Fintype.sum_prod_type]
      congr 1
      have hpow : (p ^ (2 * n) : ℝ) = (p ^ n : ℝ) * (p ^ n : ℝ) := by
        rw [two_mul, pow_add]
      rw [one_div, hpow]; push_cast; rfl
    rw [← heq_avg] at hcorr
    exact hcorr


theorem main : H1 → H2 → type_of% @Green55.green_55 := green_55_assembly

end OMA.R_Green55_green_55_R2
